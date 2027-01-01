"""Stage-13 guards against the residue product module that is already shipped.

The loader executes the pure functions from that file. It does not import the
GPU stack those functions sit above, and it does not rewrite the modulus table.
"""

from __future__ import annotations

import ast
import hashlib
import math
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))


RESIDUE_SHA256 = "abed2cbbc414926dd67afe7dc1d95f9b92c461a9421a1e5008829b1083be71fc"
KEEP_FUNCTIONS = {
    "ceil_div",
    "coprime_descending",
    "has_root_of_minus_one",
    "prefix_product",
    "choose_moduli",
}
KEEP_PREFIXES = (
    "MAX_",
    "DIGIT",
    "REDUNDANT",
    "K_BLOCK",
    "TILE_",
    "SUPER_",
    "REAL_",
    "SPLIT_",
    "INERT_",
)

STAGE_N = 152642
BETA_BITS = 53
SLICE_BUDGET = 102
INT32_MAX = (1 << 31) - 1
INT8_CORNER = 128 * 128
BLOCK_OVERFLOW = 1 << 17

DEMO_ROWS = (
    ((1 << 101) + 7, -(1 << 90) + 3, (1 << 17) - 1),
    ((1 << 100) - 9, (1 << 80) + 11, -((1 << 70) + 5)),
)


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


STANDALONE_RESIDUE_SOURCE = """
import math

MAX_MODULI = 48
MAX_DIGITS = 7
DIGIT_BITS = 38
REDUNDANT_BITS = 9
K_BLOCK_MAX = 131056
TILE_M, TILE_N, TILE_K = 128, 256, 128
SUPER_TILE = (4096, 8192)


def ceil_div(a, b):
    return -(-a // b)


def coprime_descending(candidates, count, avoid=()):
    kept = []
    for n in candidates:
        if len(kept) == count:
            break
        if all(math.gcd(n, q) == 1 for q in avoid) and all(math.gcd(n, q) == 1 for q in kept):
            kept.append(n)
    return kept


def has_root_of_minus_one(n):
    return any((x * x + 1) % n == 0 for x in range(n))


REAL_MODULI = coprime_descending(range(256, 1, -1), 40)
SPLIT_MODULI = coprime_descending([n for n in range(255, 2, -2) if has_root_of_minus_one(n)], 22)
INERT_MODULI = coprime_descending(range(256, 1, -1), 18, avoid=SPLIT_MODULI)


def prefix_product(moduli, count):
    P = 1
    for p in moduli[:count]:
        P *= p
    return P


def choose_moduli(bits, complex):
    need = 2 ** (bits + REDUNDANT_BITS) + 2 ** (bits + REDUNDANT_BITS - 20)
    if not complex:
        for count in range(len(REAL_MODULI) + 1):
            if prefix_product(REAL_MODULI, count) >= need:
                return [(p, 0) for p in REAL_MODULI[:count]]
    else:
        admissible = [(2 * a + 3 * b, a, b)
                      for a in range(len(SPLIT_MODULI) + 1)
                      for b in range(len(INERT_MODULI) + 1)
                      if prefix_product(SPLIT_MODULI, a) * prefix_product(INERT_MODULI, b) >= need]
        if admissible:
            _, a, b = min(admissible)
            return [(p, 1) for p in SPLIT_MODULI[:a]] + [(p, 2) for p in INERT_MODULI[:b]]
    raise ValueError('the product needs more moduli than the tables hold')
"""


def locate_residue_product():
    here = Path(__file__).resolve()
    found = []
    for parent in here.parents:
        matches = parent.glob("*/repos/navier-stokes/certificate/nsorbit/arith/residue_product.py")
        for candidate in matches:
            digest = hashlib.sha256(candidate.read_bytes()).hexdigest()
            if digest == RESIDUE_SHA256:
                found.append(candidate)
        if found:
            break
    return sorted(found)[0] if found else None


def load_standalone_residue_namespace():
    namespace = {"math": math}
    exec(compile(STANDALONE_RESIDUE_SOURCE, "<residue_product_standalone>", "exec"), namespace)
    check(namespace["K_BLOCK_MAX"] == 131056, "standalone block max")
    return namespace


def load_residue_namespace(path=None):
    standalone = load_standalone_residue_namespace()
    if path is None:
        return standalone
    source = path.read_text(encoding="utf-8")
    check("K_BLOCK_MAX = 131056" in source, "block max literal missing")
    tree = ast.parse(source)
    parts = ["import math"]
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and node.name in KEEP_FUNCTIONS:
            segment = ast.get_source_segment(source, node)
            check(segment is not None, "function source missing")
            parts.append(segment)
        elif isinstance(node, ast.Assign):
            segment = ast.get_source_segment(source, node)
            if segment and any(token in segment for token in KEEP_PREFIXES):
                parts.append(segment)
    namespace = {"math": math}
    exec(compile("\n\n".join(parts), "<residue_product>", "exec"), namespace)
    check(namespace["K_BLOCK_MAX"] == 131056, "loaded block max")
    for key in ("K_BLOCK_MAX", "TILE_K", "REDUNDANT_BITS", "REAL_MODULI", "SPLIT_MODULI", "INERT_MODULI"):
        check(namespace[key] == standalone[key], "standalone constant drifted from pinned file: " + key)
    for bits, is_complex in ((180, True), (256, True), (131, False), (122, False)):
        check(
            namespace["choose_moduli"](bits, is_complex) == standalone["choose_moduli"](bits, is_complex),
            "standalone choose_moduli drifted from pinned file",
        )
    for modulus in range(2, 256):
        check(
            namespace["has_root_of_minus_one"](modulus) == standalone["has_root_of_minus_one"](modulus),
            "standalone root predicate drifted from pinned file",
        )
    return namespace


def ceil_log2(number):
    check(number >= 1, "log of a non-positive integer")
    if number == 1:
        return 0
    return (number - 1).bit_length()


def slice_matrix(rows, beta, slices):
    mask = (1 << beta) - 1
    parts = [[[0 for _ in row] for row in rows] for _ in range(slices)]
    for i, row in enumerate(rows):
        for j, entry in enumerate(row):
            sign = 1 if entry >= 0 else -1
            magnitude = abs(int(entry))
            for index in range(slices):
                parts[index][i][j] = sign * (magnitude & mask)
                magnitude >>= beta
            check(magnitude == 0, "entry does not fit in the slice budget")
    return parts


def transpose(rows):
    return [[rows[i][j] for i in range(len(rows))] for j in range(len(rows[0]))]


def gemm_int(left, right):
    out = [[0 for _ in range(len(right[0]))] for _ in range(len(left))]
    for i in range(len(left)):
        for j in range(len(right[0])):
            acc = 0
            for t in range(len(left[0])):
                acc += left[i][t] * right[t][j]
            out[i][j] = acc
    return out


def gemm_float_exact(left, right):
    out = [[0 for _ in range(len(right[0]))] for _ in range(len(left))]
    for i in range(len(left)):
        for j in range(len(right[0])):
            acc = 0.0
            for t in range(len(left[0])):
                acc += float(left[i][t]) * float(right[t][j])
            rounded = int(acc)
            check(float(rounded) == acc, "binary64 slice product is not an integer")
            out[i][j] = rounded
    return out


def add_scaled(acc, mat, scale):
    for i in range(len(mat)):
        for j in range(len(mat[0])):
            acc[i][j] += scale * mat[i][j]


def symmetric_ozaki(rows, beta, slices, use_float=False):
    parts = slice_matrix(rows, beta, slices)
    width = len(rows)
    acc = [[0 for _ in range(width)] for _ in range(width)]
    calls = 0
    multiply = gemm_float_exact if use_float else gemm_int
    for i in range(slices):
        for j in range(i, slices):
            product = multiply(parts[i], transpose(parts[j]))
            calls += 1
            scale = 1 << (beta * (i + j))
            add_scaled(acc, product, scale)
            if i != j:
                add_scaled(acc, transpose(product), scale)
    return acc, calls


def exact_gram(rows):
    return gemm_int(rows, transpose(rows))


def gram_checksum(rows):
    total = 0
    for i, row in enumerate(rows):
        for j, value in enumerate(row):
            total += (i + 1) * (j + 1) * value
    return total


def balanced(value, modulus):
    residue = value % modulus
    if residue > modulus // 2:
        residue -= modulus
    return residue


def crt_signed(residues, moduli):
    modulus = 1
    for prime in moduli:
        modulus *= prime
    total = 0
    for residue, prime in zip(residues, moduli):
        cofactor = modulus // prime
        total += int(residue) * cofactor * pow(int(cofactor % prime), -1, prime)
    value = total % modulus
    if value > modulus // 2:
        value -= modulus
    return value, modulus


def crt_dot(xs, ys, moduli):
    residues = []
    for prime in moduli:
        acc = 0
        for left, right in zip(xs, ys):
            acc = (acc + (int(left) % prime) * (int(right) % prime)) % prime
        residues.append(acc)
    return crt_signed(residues, moduli)


def cauchy_inside(xs, ys, modulus):
    left = sum(int(term) * int(term) for term in xs)
    right = sum(int(term) * int(term) for term in ys)
    half = modulus // 2
    return left * right < half * half


def deletion_dot(namespace, xs, ys, bits):
    check(bits >= 131, "deletion plan requires 131 bits")
    moduli = [prime for prime, _kind in namespace["choose_moduli"](bits, False)]
    value, modulus = crt_dot(xs, ys, moduli)
    if not cauchy_inside(xs, ys, modulus):
        raise ValueError("Cauchy bound is outside the balanced range")
    exact = sum(int(left) * int(right) for left, right in zip(xs, ys))
    check(value == exact, "Cauchy gate passed but the residue dot is not exact")
    return value


def entry_from_float(value):
    """Accept a binary64 value only when it is an integer below 2^53.

    Values past that point are not sliced through float. A 102-bit stage
    entry has to arrive as an integer.
    """
    check(isinstance(value, float), "float entry required")
    check(math.isfinite(value), "non-finite float entry")
    check(abs(value) < (1 << 53), "float entry is outside the exact integer range")
    rounded = int(value)
    check(float(rounded) == value, "float entry is not an integer")
    return rounded


def certify_lines():
    from algebraic_reference import gaussian_split

    pinned = locate_residue_product()
    namespace = load_residue_namespace(pinned)
    plan = namespace["choose_moduli"](180, True)
    split_count = sum(1 for _prime, kind in plan if kind == 1)
    inert_count = sum(1 for _prime, kind in plan if kind == 2)
    channels = sum(kind + 1 for _prime, kind in plan)
    check(split_count == 20 and inert_count == 6 and channels == 58, "shipped 180-bit table")
    check(namespace["K_BLOCK_MAX"] == 131056, "block max")
    check(namespace["TILE_K"] == 128, "tile K")
    wide = namespace["choose_moduli"](256, True)
    wide_channels = sum(kind + 1 for _prime, kind in wide)
    check(wide_channels == 89, "256-bit prefix channels")

    odd_disagreements = 0
    for modulus in range(3, 256, 2):
        rooted = bool(namespace["has_root_of_minus_one"](modulus))
        if rooted != gaussian_split(modulus):
            odd_disagreements += 1
    check(odd_disagreements == 0, "odd split predicate drifted from the shipped root test")
    check(namespace["has_root_of_minus_one"](2), "2 has no root of -1")
    check(not gaussian_split(2), "2 was treated as a split modulus")
    inverse_failed = False
    try:
        pow(2, -1, 2)
    except ValueError:
        inverse_failed = True
    check(inverse_failed, "2 has an inverse mod 2")

    beta = (BETA_BITS - ceil_log2(STAGE_N)) // 2
    check(beta == 17, "stage beta")
    slices = (SLICE_BUDGET + beta - 1) // beta
    check(slices == 6, "slice count")
    check(slices * (slices + 1) // 2 == 21, "symmetric product count")
    one_slice = STAGE_N * ((1 << beta) - 1) ** 2
    check(one_slice == 2622329577952322, "saturated slice dot")
    check(one_slice < (1 << 52), "slice dot is not below 2^52")
    paired = STAGE_N * ((1 << (beta + 1)) - 2) ** 2
    check(paired == (1 << 53) + 1482119057068296, "paired overflow")
    check(paired > (1 << 53), "paired slices fit in binary64")

    gram, calls = symmetric_ozaki(DEMO_ROWS, beta, slices, use_float=False)
    check(calls == 21, "demo symmetric calls")
    check(gram == exact_gram(DEMO_ROWS), "symmetric gram")
    # Slice digits are at most 17 bits, so the slice products themselves are
    # exact binary64 integers. The refusal is on the unsliced 102-bit entry.
    sliced_float, sliced_calls = symmetric_ozaki(DEMO_ROWS, beta, slices, use_float=True)
    check(sliced_calls == 21 and sliced_float == gram, "sliced float gram")
    refused_float = False
    try:
        entry_from_float(float(DEMO_ROWS[0][0]))
    except RuntimeError:
        refused_float = True
    check(refused_float, "binary64 accepted a 102-bit entry")
    small = (
        ((1 << 85) + 3, -((1 << 40) + 1), 5, -7),
        (11, (1 << 85) - 9, -(1 << 20), 13),
        (-4, 8, (1 << 85) + 15, -((1 << 10) + 3)),
    )
    small_gram, small_calls = symmetric_ozaki(small, beta, slices, use_float=False)
    small_float, small_float_calls = symmetric_ozaki(small, beta, slices, use_float=True)
    check(small_calls == 21 and small_float_calls == 21, "small symmetric calls")
    check(small_gram == exact_gram(small) == small_float, "small float slices")
    wide_entry = DEMO_ROWS[0][0]
    check(wide_entry.bit_length() >= 102, "demo entry is below 102 bits")
    check(wide_entry > (1 << 63) - 1, "demo entry fits in int64")
    check(int(round(float(wide_entry))) != wide_entry, "float round trip preserved the entry")

    block = namespace["K_BLOCK_MAX"]
    tile_k = namespace["TILE_K"]
    tile_step = (block // tile_k) * tile_k
    check(tile_step == 130944, "tile step")
    check(block * INT8_CORNER == 2147221504, "block corner product")
    check(INT32_MAX - block * INT8_CORNER == 262143, "block slack")
    check(BLOCK_OVERFLOW * INT8_CORNER == (1 << 31), "131072 corner")
    check(127 * 127 * block < INT32_MAX, "interior corner")

    accepted = deletion_dot(namespace, [100, -4, 20], [3, 5, -6], 131)
    check(accepted == 160, "aligned deletion dot")
    rejected_bits = False
    try:
        deletion_dot(namespace, [1, 1], [1, 1], 130)
    except RuntimeError:
        rejected_bits = True
    check(rejected_bits, "130-bit deletion was accepted")
    rejected_cauchy = False
    try:
        deletion_dot(namespace, [1 << 80, 1 << 80], [1 << 80, 1 << 80], 131)
    except ValueError:
        rejected_cauchy = True
    check(rejected_cauchy, "Cauchy gate accepted the saturated row")

    stage_value = STAGE_N * (10 ** 21)
    check(stage_value.bit_length() == 87, "stage-13 bit length")
    check(balanced(stage_value, (1 << 62) - 1) != stage_value, "62-bit residue reconstructed the scale")
    check(balanced(stage_value, (1 << 84) - 1) != stage_value, "84-bit residue reconstructed the scale")
    narrow = [prime for prime, _kind in namespace["choose_moduli"](122, False)]
    wrapped, _modulus = crt_dot([(1 << 800) + 1], [1], narrow)
    check(wrapped != (1 << 800) + 1, "122-bit plan reconstructed 2^800 + 1")
    moduli_131 = [prime for prime, _kind in namespace["choose_moduli"](131, False)]
    product_131 = 1
    for prime in moduli_131:
        product_131 *= prime
    need_131 = (1 << (131 + 9)) + (1 << (131 - 11))
    check(product_131 >= need_131, "131-bit plan misses the redundant product")
    check(len(moduli_131) == 18, "131-bit modulus count")

    lines = [
        "residue_pinned_source_loaded %d" % (pinned is not None),
        "residue_standalone_spec_checked 1",
        "k_block_max 131056",
        "complex_180_split 20",
        "complex_180_inert 6",
        "complex_180_channels 58",
        "complex_256_prefix_channels 89",
        "odd_split_matches_%s_root_test 1" % ("pinned" if pinned is not None else "standalone"),
        "modulus_2_not_a_split_channel 1",
        "ozaki_beta 17",
        "ozaki_slices 6",
        "ozaki_n 152642",
        "ozaki_symmetric_products 21",
        "ozaki_slice_dot 2622329577952322",
        "ozaki_slice_dot_below_2_52 1",
        "ozaki_paired_above_2_53 1",
        "ozaki_gram_exact 1",
        "ozaki_float_entry_rejected_on_102_bit 1",
        "ozaki_sliced_float_exact 1",
        "ozaki_small_float_exact 1",
        "demo_entry_bit_length %d" % wide_entry.bit_length(),
        "demo_gram_checksum %d" % gram_checksum(gram),
        "amx_block_product 2147221504",
        "amx_block_fits_int32 1",
        "amx_131072_overflows_int32 1",
        "amx_tile_step 130944",
        "aligned_131_modulus_count 18",
        "aligned_131_covers_need 1",
        "aligned_deletion_accepts 1",
        "aligned_deletion_rejects_130 1",
        "aligned_cauchy_rejects 1",
        "rns62_reconstructs_stage13 0",
        "rns84_reconstructs_stage13 0",
        "unaligned_122_reconstructs_2_800 0",
        "stage13_bits 87",
    ]
    return lines


def main():
    print("\n".join(certify_lines()))
    print("STAGE13_GUARDS_PASS")


if __name__ == "__main__":
    main()
