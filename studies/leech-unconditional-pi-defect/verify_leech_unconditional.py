#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent pure-Z/Q verifier for the unconditional Leech minimal-shell pi-defect.

Zero floating-point arithmetic, zero bare assert statements, zero external dependencies.
Emits a deterministic canonical JSON payload and SHA-256 digest that matches the clean-room
C11 oracle byte-for-byte.
"""

from __future__ import annotations

import hashlib
import json
import sys
from fractions import Fraction
from typing import Any


class VerificationError(RuntimeError):
    """Raised when any mathematical invariant or certificate check fails."""


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


# Systematic RREF parity rows of the extended binary Golay code G_24.
PARITY_ROWS: tuple[int, ...] = (
    0xAE3,
    0xDC6,
    0x16F,
    0x2DE,
    0x5BC,
    0x99B,
    0xB36,
    0xE6C,
    0x63B,
    0xE95,
    0x7C9,
    0xD71,
)

# M_24 involution i <-> -i^(-1) mod 23, 0 <-> 23.
PERM_INV_TABLE: tuple[int, ...] = (
    23, 22, 11, 15, 17, 9, 19, 13, 20, 5, 16, 2,
    21, 7, 18, 3, 10, 4, 14, 6, 8, 12, 1, 0,
)

# Conway sextet: 6 disjoint tetrads partitioning {0..23}.
SEXTET_TETRADS: tuple[tuple[int, int, int, int], ...] = (
    (0, 1, 2, 3),
    (5, 6, 8, 13),
    (7, 10, 11, 18),
    (4, 15, 17, 20),
    (9, 12, 21, 23),
    (14, 16, 19, 22),
)

CERT_EVEN_G_COEFFS: tuple[int, int, int, int] = (560, -232, 27, -1)
CERT_POLY_ODD_COEFFS: tuple[int, int, int] = (800, -272, 18)
CERT_EVEN_G_DENOM = 524160
CERT_EVEN_G_NUM = 600
MOMENT_L = 1118208
CERT_POLY_EXPECTATION_SCALED = 1280


def popcount24(x: int) -> int:
    return (x & 0xFFFFFF).bit_count()


def golay_rows_from_parity(parity_rows: tuple[int, ...]) -> tuple[int, ...]:
    check(len(parity_rows) == 12, "Expected 12 Golay parity rows")
    return tuple(((parity_rows[k] & 0xFFF) << 12) | (1 << k) for k in range(12))


def build_golay_code(parity_rows: tuple[int, ...]) -> tuple[list[int], set[int]]:
    rows = golay_rows_from_parity(parity_rows)
    codewords: list[int] = [0] * 4096
    for x in range(4096):
        c = x
        p = 0
        for k in range(12):
            if (x >> k) & 1:
                p ^= parity_rows[k]
        codewords[x] = (p << 12) | c
    cw_set = set(codewords)
    check(len(cw_set) == 4096, "Golay code must have 4096 distinct codewords")
    for r in rows:
        check(r in cw_set, "Generator row missing from Golay code")
    return codewords, cw_set


def in_leech(v: tuple[int, ...], golay_set: set[int]) -> bool:
    if len(v) != 24:
        return False
    m = v[0] & 1
    total = 0
    mask = 0
    target_mod4 = 2 + m
    for i in range(24):
        vi = v[i]
        if (vi & 1) != m:
            return False
        total += vi
        if (vi & 3) == target_mod4:
            mask |= 1 << i
    if (total & 7) != (4 * m):
        return False
    return mask in golay_set


def dot_i(u: tuple[int, ...], v: tuple[int, ...]) -> int:
    s = 0
    for i in range(24):
        s += u[i] * v[i]
    return s


def norm_sq_i(v: tuple[int, ...]) -> int:
    return dot_i(v, v)


def build_leech_basis_37(rows: tuple[int, ...]) -> list[tuple[int, ...]]:
    basis: list[tuple[int, ...]] = []
    basis.append((-3,) + (1,) * 23)
    for k in range(12):
        r = rows[k]
        basis.append(tuple(2 if ((r >> i) & 1) else 0 for i in range(24)))
    for j in range(1, 24):
        vec = [0] * 24
        vec[0] = 4
        vec[j] = -4
        basis.append(tuple(vec))
    basis.append((8,) + (0,) * 23)
    check(len(basis) == 37, "Leech generating basis must have 37 vectors")
    return basis


def enumerate_leech_shell(
    codewords: list[int],
    octads: list[int],
) -> tuple[list[tuple[int, ...]], int, int, int]:
    shell: list[tuple[int, ...]] = []

    # Shape A: (±4^2, 0^22), 276 * 4 = 1104 vectors.
    shape_a_start = len(shell)
    for i in range(24):
        for j in range(i + 1, 24):
            for si in (4, -4):
                for sj in (4, -4):
                    vec = [0] * 24
                    vec[i] = si
                    vec[j] = sj
                    shell.append(tuple(vec))
    shape_a_count = len(shell) - shape_a_start

    # Shape B: (±2^8, 0^16) on each octad with even number of minus signs, 759 * 128 = 97152 vectors.
    shape_b_start = len(shell)
    for c in octads:
        pos = [i for i in range(24) if (c >> i) & 1]
        check(len(pos) == 8, "Octad must have Hamming weight 8")
        p0, p1, p2, p3, p4, p5, p6, p7 = pos
        for s in range(128):
            vec = [0] * 24
            vec[p0] = -2 if (s & 1) else 2
            vec[p1] = -2 if (s & 2) else 2
            vec[p2] = -2 if (s & 4) else 2
            vec[p3] = -2 if (s & 8) else 2
            vec[p4] = -2 if (s & 16) else 2
            vec[p5] = -2 if (s & 32) else 2
            vec[p6] = -2 if (s & 64) else 2
            vec[p7] = -2 if (s.bit_count() & 1) else 2
            shell.append(tuple(vec))
    shape_b_count = len(shell) - shape_b_start

    # Shape C: (±3, ±1^23) for k in 0..23 and c in G_24, 24 * 4096 = 98304 vectors.
    shape_c_start = len(shell)
    for k in range(24):
        for c in codewords:
            vec = [-1 if ((c >> i) & 1) else 1 for i in range(24)]
            vec[k] = 3 if ((c >> k) & 1) else -3
            shell.append(tuple(vec))
    shape_c_count = len(shell) - shape_c_start

    return shell, shape_a_count, shape_b_count, shape_c_count


def perm_shift_vec(v: tuple[int, ...]) -> tuple[int, ...]:
    # permShiftInv(0)=22, permShiftInv(i)=i-1 for 1<=i<23, permShiftInv(23)=23
    return (v[22],) + v[0:22] + (v[23],)


def perm_inv_vec(v: tuple[int, ...], perm_table: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(v[perm_table[i]] for i in range(24))


def sign_vec(c: int, v: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(-v[i] if ((c >> i) & 1) else v[i] for i in range(24))


def make_tetrad_lookup(
    tetrads: tuple[tuple[int, int, int, int], ...],
) -> tuple[list[int], list[tuple[int, int, int, int]]]:
    check(len(tetrads) == 6, "Sextet must have 6 tetrads")
    seen = [False] * 24
    tet_of = [0] * 24
    for b, tet in enumerate(tetrads):
        check(len(tet) == 4, "Each tetrad must have size 4")
        for idx in tet:
            check(0 <= idx < 24 and not seen[idx], "Sextet tetrads must partition {0..23}")
            seen[idx] = True
            tet_of[idx] = b
    check(all(seen), "Sextet must cover all 24 coordinates")
    return tet_of, list(tetrads)


def zeta_vec(
    v: tuple[int, ...],
    tet_of: list[int],
    tetrads: list[tuple[int, int, int, int]],
    block0_sign: int = -1,
) -> tuple[int, ...]:
    half_sums = [0] * 6
    for b in range(6):
        a0, a1, a2, a3 = tetrads[b]
        s = v[a0] + v[a1] + v[a2] + v[a3]
        check((s & 1) == 0, "Tetrad sum must be even for Leech vectors")
        half_sums[b] = s // 2
    out = [0] * 24
    for i in range(24):
        b = tet_of[i]
        sgn = block0_sign if b == 0 else 1
        out[i] = sgn * (v[i] - half_sums[b])
    return tuple(out)


def perm_shift_coord(i: int) -> int:
    if i < 22:
        return i + 1
    if i == 22:
        return 0
    return 23


def perm_shift_bits(mask: int) -> int:
    out = 0
    for i in range(24):
        if (mask >> i) & 1:
            out |= 1 << perm_shift_coord(i)
    return out


def perm_inv_bits(mask: int, perm_table: tuple[int, ...]) -> int:
    out = 0
    for i in range(24):
        if (mask >> i) & 1:
            out |= 1 << perm_table[i]
    return out


def verify_m24_orbits(
    perm_table: tuple[int, ...],
    golay_row0: int,
    octads_set: set[int],
) -> tuple[int, int, int]:
    # 1. Coordinate orbit of 0
    coord_seen = {0}
    queue = [0]
    while queue:
        cur = queue.pop()
        for nxt in (perm_shift_coord(cur), perm_table[cur]):
            if nxt not in coord_seen:
                coord_seen.add(nxt)
                queue.append(nxt)

    # 2. Unordered pair orbit of (0, 1)
    pair0 = (0, 1)
    pair_seen = {pair0}
    pqueue = [pair0]
    while pqueue:
        a, b = pqueue.pop()
        for na, nb in (
            (perm_shift_coord(a), perm_shift_coord(b)),
            (perm_table[a], perm_table[b]),
        ):
            p = (na, nb) if na < nb else (nb, na)
            if p not in pair_seen:
                pair_seen.add(p)
                pqueue.append(p)

    # 3. Octad orbit of golay_row0
    oct_seen = {golay_row0}
    oqueue = [golay_row0]
    while oqueue:
        cur = oqueue.pop()
        for nxt in (perm_shift_bits(cur), perm_inv_bits(cur, perm_table)):
            if nxt not in oct_seen:
                check(nxt in octads_set, "M_24 generator mapped octad outside G_24 octads")
                oct_seen.add(nxt)
                oqueue.append(nxt)

    return len(coord_seen), len(pair_seen), len(oct_seen)


def cert_even_g(a: int, b_sq: int, coeffs: tuple[int, int, int, int]) -> int:
    c4, c3, c2, c1 = coeffs
    a2 = a * a
    a3 = a2 * a
    a4 = a3 * a
    b2 = b_sq * b_sq
    b3 = b2 * b_sq
    return c4 * a4 + c3 * a3 * b_sq + c2 * a2 * b2 + c1 * a * b3


def cert_poly_expanded(
    a: int,
    b: int,
    odd_coeffs: tuple[int, int, int],
    even_coeffs: tuple[int, int, int, int],
) -> int:
    o9, o7, o5 = odd_coeffs
    a2 = a * a
    a5 = a2 * a2 * a
    a7 = a5 * a2
    a9 = a7 * a2
    b2 = b * b
    b4 = b2 * b2
    return (o9 * a9 + o7 * a7 * b2 + o5 * a5 * b4) + b * cert_even_g(a2, b2, even_coeffs)


def build_cramer_deep_hole() -> tuple[list[tuple[int, ...]], list[list[int]]]:
    a_mat: list[tuple[int, ...]] = []
    for k in range(24):
        vec = [0] * 24
        vec[0] = 4
        if k == 0:
            vec[1] = 4
        elif k == 1:
            vec[1] = -4
        else:
            vec[k] = 4
        a_mat.append(tuple(vec))

    b_mat: list[list[int]] = [[0] * 24 for _ in range(24)]
    for i in range(24):
        for k in range(24):
            if i == 0:
                b_mat[i][k] = 1 if (k == 0 or k == 1) else 0
            elif i == 1:
                b_mat[i][k] = 1 if k == 0 else (-1 if k == 1 else 0)
            else:
                b_mat[i][k] = -1 if (k == 0 or k == 1) else (2 if k == i else 0)
    return a_mat, b_mat


def build_cramer_type3(golay_row0: int) -> tuple[list[tuple[int, ...]], list[list[int]]]:
    a_mat: list[tuple[int, ...]] = []
    row0 = [-1 if ((golay_row0 >> i) & 1) else 1 for i in range(24)]
    row0[0] = 3 if (golay_row0 & 1) else -3
    a_mat.append(tuple(row0))
    for k in range(1, 24):
        vec = [0] * 24
        vec[0] = 4
        vec[k] = 4
        a_mat.append(tuple(vec))

    b0 = [-4 if j == 0 else (-1 if ((golay_row0 >> j) & 1) else 1) for j in range(24)]
    b_mat: list[list[int]] = [[0] * 24 for _ in range(24)]
    for i in range(24):
        for k in range(24):
            if i == 0:
                b_mat[i][k] = b0[k]
            else:
                b_mat[i][k] = (6 if k == i else 0) - b0[k]
    return a_mat, b_mat


def verify_all(overrides: dict[str, Any] | None = None) -> dict[str, Any]:
    ov = overrides or {}
    parity_rows: tuple[int, ...] = ov.get("parity_rows", PARITY_ROWS)
    perm_table: tuple[int, ...] = ov.get("perm_inv_table", PERM_INV_TABLE)
    tetrads: tuple[tuple[int, int, int, int], ...] = ov.get("sextet_tetrads", SEXTET_TETRADS)
    zeta_block0_sign: int = ov.get("zeta_block0_sign", -1)
    even_coeffs: tuple[int, int, int, int] = ov.get("cert_even_g_coeffs", CERT_EVEN_G_COEFFS)
    odd_coeffs: tuple[int, int, int] = ov.get("cert_poly_odd_coeffs", CERT_POLY_ODD_COEFFS)
    even_denom: int = ov.get("cert_even_g_denom", CERT_EVEN_G_DENOM)
    even_num: int = ov.get("cert_even_g_num", CERT_EVEN_G_NUM)
    moment_l: int = ov.get("moment_l", MOMENT_L)
    exp_scaled: int = ov.get("cert_poly_expectation_scaled", CERT_POLY_EXPECTATION_SCALED)
    check_full_shell_co0: bool = ov.get("check_full_shell_co0", True)

    # 1. Extended binary Golay code G_24
    rows = golay_rows_from_parity(parity_rows)
    for i in range(12):
        check(popcount24(rows[i]) % 4 == 0, f"Golay generator row {i} not doubly-even")
        for j in range(12):
            check(popcount24(rows[i] & rows[j]) % 2 == 0, f"Golay rows {i},{j} not orthogonal")

    codewords, golay_set = build_golay_code(parity_rows)
    weight_counts: dict[int, int] = {}
    octads: list[int] = []
    oct_01 = {"00": 0, "01": 0, "10": 0, "11": 0}
    for c in codewords:
        w = popcount24(c)
        weight_counts[w] = weight_counts.get(w, 0) + 1
        if w == 8:
            octads.append(c)
            key = f"{c & 1}{(c >> 1) & 1}"
            oct_01[key] += 1

    expected_weights = {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}
    check(weight_counts == expected_weights, f"Golay weight enumerator mismatch: {weight_counts}")
    expected_oct_01 = {"00": 330, "01": 176, "10": 176, "11": 77}
    check(oct_01 == expected_oct_01, f"Octad (bit0, bit1) counts mismatch: {oct_01}")

    # 2. Full 196,560-vector Leech minimal shell
    shell, count_a, count_b, count_c = enumerate_leech_shell(codewords, octads)
    if "mutate_shell_vec" in ov:
        idx_m, vec_m = ov["mutate_shell_vec"]
        shell[idx_m] = vec_m

    check(count_a == 1104, f"Shape A count mismatch: {count_a}")
    check(count_b == 97152, f"Shape B count mismatch: {count_b}")
    check(count_c == 98304, f"Shape C count mismatch: {count_c}")
    check(len(shell) == 196560, f"Total shell count mismatch: {len(shell)}")

    shell_set = set(shell)
    check(len(shell_set) == 196560, "Minimal shell vectors are not pairwise distinct")

    for v in shell:
        check(in_leech(v, golay_set), "Shell vector failed InLeech predicate")
        check(norm_sq_i(v) == 32, "Shell vector norm^2 != 32")

    for v in shell:
        neg_v = tuple(-x for x in v)
        check(neg_v in shell_set, "Minimal shell is not antipodal")

    # 3. Exact u0 = (4, 4, 0^22) histogram and Sidelnikov moments k = 1..6
    hist: dict[int, int] = {}
    for v in shell:
        d = 4 * v[0] + 4 * v[1]
        hist[d] = hist.get(d, 0) + 1

    expected_hist = {-32: 1, -16: 4600, -8: 47104, 0: 93150, 8: 47104, 16: 4600, 32: 1}
    check(hist == expected_hist, f"u0 dot histogram mismatch: {hist}")

    for m in range(6):
        p = 2 * m + 1
        s_odd = sum(cnt * (val ** p) for val, cnt in hist.items())
        check(s_odd == 0, f"Odd moment {p} failed to vanish: {s_odd}")

    # S^23 even moment targets: (2k-1)!! / prod_{j=0}^{k-1} (24 + 2j) * 196560 * 32^(2k)
    even_moment_rows: list[dict[str, Any]] = []
    double_fact = 1
    rising_den = 1
    for k in range(1, 7):
        double_fact *= 2 * k - 1
        rising_den *= 24 + 2 * (k - 1)
        f_ratio = Fraction(double_fact, rising_den)
        num_k = f_ratio.numerator
        den_k = f_ratio.denominator
        s_2k = sum(cnt * (val ** (2 * k)) for val, cnt in hist.items())
        lhs_k = den_k * s_2k
        rhs_k = num_k * 196560 * (32 ** (2 * k))
        exact_match = (lhs_k == rhs_k)
        if k <= 5:
            check(exact_match, f"Sidelnikov moment k={k} mismatch: {lhs_k} != {rhs_k}")
        else:
            expect_k6_match = ov.get("expect_k6_match", False)
            check(exact_match == expect_k6_match, f"Sidelnikov k=6 sharpness failed: match={exact_match}")
        even_moment_rows.append(
            {
                "denom": den_k,
                "exact_match": exact_match,
                "k": k,
                "lhs": str(lhs_k),
                "num": num_k,
                "rhs": str(rhs_k),
                "sum_2k": str(s_2k),
            }
        )

    # 4. Co_0 generator preservation (37 basis vectors + full shell) & M_24 transitivity orbits
    basis37 = build_leech_basis_37(rows)
    for bvec in basis37:
        check(in_leech(bvec, golay_set), "Leech basis vector failed InLeech")

    tet_of, tet_list = make_tetrad_lookup(tetrads)

    def check_generator_on_basis(name: str, fn: Any) -> None:
        imgs = [fn(b) for b in basis37]
        for idx, img in enumerate(imgs):
            check(in_leech(img, golay_set), f"Generator {name} broke InLeech on basis[{idx}]")
        for i in range(37):
            for j in range(i, 37):
                check(
                    dot_i(imgs[i], imgs[j]) == dot_i(basis37[i], basis37[j]),
                    f"Generator {name} broke inner product on basis({i},{j})",
                )

    check_generator_on_basis("permShift", perm_shift_vec)
    check_generator_on_basis("permInv", lambda x: perm_inv_vec(x, perm_table))
    check_generator_on_basis("zeta", lambda x: zeta_vec(x, tet_of, tet_list, zeta_block0_sign))
    sign_masks = list(rows) + [0xFFFFFF]
    for idx_s, smask in enumerate(sign_masks):
        check_generator_on_basis(f"sign_{idx_s}", lambda x, m=smask: sign_vec(m, x))

    # Verify permInv involution and zeta involution + full-shell preservation
    for i in range(24):
        check(perm_table[perm_table[i]] == i, "permInvTable is not an involution")
    for bvec in basis37:
        z1 = zeta_vec(bvec, tet_of, tet_list, zeta_block0_sign)
        z2 = zeta_vec(z1, tet_of, tet_list, zeta_block0_sign)
        check(z2 == bvec, "zeta is not an involution on basis37")

    if check_full_shell_co0:
        for v in shell:
            check(perm_shift_vec(v) in shell_set, "permShift left minimal shell")
            check(perm_inv_vec(v, perm_table) in shell_set, "permInv left minimal shell")
            check(sign_vec(rows[0], v) in shell_set, "sign(golayRow0) left minimal shell")
            zv = zeta_vec(v, tet_of, tet_list, zeta_block0_sign)
            check(zv in shell_set, "zeta left minimal shell")
            check(
                zeta_vec(zv, tet_of, tet_list, zeta_block0_sign) == v,
                "zeta failed involution on minimal shell",
            )

    octads_set = set(octads)
    c_orb, p_orb, o_orb = verify_m24_orbits(perm_table, rows[0], octads_set)
    check(c_orb == 24, f"M_24 coordinate orbit size mismatch: {c_orb}")
    check(p_orb == 276, f"M_24 unordered pair orbit size mismatch: {p_orb}")
    check(o_orb == 759, f"M_24 octad orbit size mismatch: {o_orb}")

    # 5. Degree-8 certEvenG & degree-9 certPolyExpanded direct full-shell checks
    even_test_dirs: list[tuple[str, tuple[int, ...]]] = [
        ("deep_hole_4_0x23", (4,) + (0,) * 23),
        ("type3_5_1x23", (5,) + (1,) * 23),
        ("u0_4_4_0x22", (4, 4) + (0,) * 22),
        ("w_2_1x4_0x19", (2, 1, 1, 1, 1) + (0,) * 19),
    ]
    even_cases_out: list[dict[str, Any]] = []
    for label, w in even_test_dirs:
        nw = norm_sq_i(w)
        b_sq = 32 * nw
        total_g = 0
        for v in shell:
            d = dot_i(w, v)
            total_g += cert_even_g(d * d, b_sq, even_coeffs)
        lhs = even_denom * total_g
        rhs = even_num * 196560 * (b_sq ** 4)
        check(lhs == rhs, f"certEvenG sum mismatch for {label}: {lhs} != {rhs}")
        even_cases_out.append(
            {
                "B": b_sq,
                "norm_sq": nw,
                "scaled_lhs": str(lhs),
                "scaled_rhs": str(rhs),
                "sum_g": str(total_g),
                "w_label": label,
            }
        )

    poly_test_dirs: list[tuple[str, tuple[int, ...], int]] = [
        ("u0_4_4_0x22", (4, 4) + (0,) * 22, 32),
        ("w_1_1_0x22", (1, 1) + (0,) * 22, 8),
        ("w_1x8_0x16", (1,) * 8 + (0,) * 16, 16),
        ("w_2_1x4_0x19", (2, 1, 1, 1, 1) + (0,) * 19, 16),
        ("w_3_1x9_0x14", (3,) + (1,) * 9 + (0,) * 14, 24),
    ]
    poly_cases_out: list[dict[str, Any]] = []
    for label, w, b_val in poly_test_dirs:
        nw = norm_sq_i(w)
        check(b_val * b_val == 32 * nw, f"b^2 != 32*normSq for {label}")
        total_cert = 0
        for v in shell:
            d = dot_i(w, v)
            total_cert += cert_poly_expanded(d, b_val, odd_coeffs, even_coeffs)
        lhs = moment_l * total_cert
        rhs = 196560 * (b_val ** 9) * exp_scaled
        check(lhs == rhs, f"certPolyExpanded sum mismatch for {label}: {lhs} != {rhs}")
        poly_cases_out.append(
            {
                "b": b_val,
                "lhs": str(lhs),
                "norm_sq": nw,
                "rhs": str(rhs),
                "sum_cert": str(total_cert),
                "w_label": label,
            }
        )

    # 6. Exact full-shell polar witnesses & 24x24 integral Cramer certificates
    w_deep = ov.get("w_deep", (4,) + (0,) * 23)
    w_type3 = ov.get("w_type3", (5,) + (1,) * 23)
    deep_denom_expected = ov.get("deep_max_dot_expected", 16)
    type3_denom_expected = ov.get("type3_max_dot_expected", 24)

    max_abs_deep = 0
    hits_deep_pos = 0
    max_abs_type3 = 0
    hits_type3_pos = 0
    for v in shell:
        dd = dot_i(w_deep, v)
        ad = -dd if dd < 0 else dd
        if ad > max_abs_deep:
            max_abs_deep = ad
        if dd == deep_denom_expected:
            hits_deep_pos += 1

        dt = dot_i(w_type3, v)
        at = -dt if dt < 0 else dt
        if at > max_abs_type3:
            max_abs_type3 = at
        if dt == type3_denom_expected:
            hits_type3_pos += 1

    check(
        max_abs_deep == deep_denom_expected,
        f"Deep-hole max |dot| mismatch: {max_abs_deep} != {deep_denom_expected}",
    )
    check(
        max_abs_type3 == type3_denom_expected,
        f"Type-3 max |dot| mismatch: {max_abs_type3} != {type3_denom_expected}",
    )
    check(hits_deep_pos == 46, f"Deep-hole positive tight hit count mismatch: {hits_deep_pos}")
    check(hits_type3_pos == 552, f"Type-3 positive tight hit count mismatch: {hits_type3_pos}")

    q_deep_norm_sq = Fraction(norm_sq_i(w_deep), deep_denom_expected * deep_denom_expected)
    q_type3_norm_sq = Fraction(norm_sq_i(w_type3), type3_denom_expected * type3_denom_expected)
    check(q_deep_norm_sq == Fraction(1, 16), f"qDeepHole norm^2 != 1/16: {q_deep_norm_sq}")
    check(q_type3_norm_sq == Fraction(1, 12), f"qType3 norm^2 != 1/12: {q_type3_norm_sq}")

    t_deep_sq = Fraction(1, 8) / q_deep_norm_sq
    t_type3_sq = Fraction(1, 8) / q_type3_norm_sq
    check(t_deep_sq == Fraction(2, 1), f"4*cos^2(theta_deep) != 2: {t_deep_sq}")
    check(t_type3_sq == Fraction(3, 2), f"4*cos^2(theta_type3) != 3/2: {t_type3_sq}")
    check(Fraction(1, 16) < q_type3_norm_sq < Fraction(1, 8), "Polar norm^2 strict chain failed")
    check(Fraction(1, 1) < t_type3_sq < t_deep_sq, "4*cos^2 strict chain failed")

    # 24x24 Cramer certificates: B_deep * A_deep = 8*I and B_type3 * A_type3 = 24*I
    a_deep, b_deep = build_cramer_deep_hole()
    if "mutate_b_deep" in ov:
        ri, ci, val = ov["mutate_b_deep"]
        b_deep[ri][ci] = val
    if "mutate_a_deep" in ov:
        ri, vec_m = ov["mutate_a_deep"]
        a_deep[ri] = vec_m

    for k in range(24):
        check(a_deep[k] in shell_set, f"A_deep row {k} not in minimal shell")
    for i in range(24):
        for j in range(24):
            s = sum(b_deep[i][k] * a_deep[k][j] for k in range(24))
            exp_ij = 8 if i == j else 0
            check(s == exp_ij, f"(B_deep * A_deep)[{i},{j}] = {s} != {exp_ij}")
    b_deep_ones = [sum(b_deep[i][k] for k in range(24)) for i in range(24)]
    check(b_deep_ones[0] == 2 and all(x == 0 for x in b_deep_ones[1:]), "B_deep * 1 mismatch")
    for k in range(24):
        lhs_q = sum(Fraction(b_deep_ones[i], 8) * a_deep[k][i] for i in range(24))
        check(lhs_q == Fraction(1, 1), f"A_deep[{k}] * qDeepHole != 1")

    a_type3, b_type3 = build_cramer_type3(rows[0])
    if "mutate_b_type3" in ov:
        ri, ci, val = ov["mutate_b_type3"]
        b_type3[ri][ci] = val
    if "mutate_a_type3" in ov:
        ri, vec_m = ov["mutate_a_type3"]
        a_type3[ri] = vec_m

    for k in range(24):
        check(a_type3[k] in shell_set, f"A_type3 row {k} not in minimal shell")
    for i in range(24):
        for j in range(24):
            s = sum(b_type3[i][k] * a_type3[k][j] for k in range(24))
            exp_ij = 24 if i == j else 0
            check(s == exp_ij, f"(B_type3 * A_type3)[{i},{j}] = {s} != {exp_ij}")
    b_type3_ones = [sum(b_type3[i][k] for k in range(24)) for i in range(24)]
    check(b_type3_ones[0] == 5 and all(x == 1 for x in b_type3_ones[1:]), "B_type3 * 1 mismatch")
    for k in range(24):
        lhs_q = sum(Fraction(b_type3_ones[i], 24) * a_type3[k][i] for i in range(24))
        check(lhs_q == Fraction(1, 1), f"A_type3[{k}] * qType3 != 1")

    # Exact polar-angle rational inequalities (cos^2 = 1/(32*normSq))
    cos_sq_deep = Fraction(1, 32) / q_deep_norm_sq
    cos_sq_type3 = Fraction(1, 32) / q_type3_norm_sq
    cos_sq_strict_inf = Fraction(1, 4)
    check(cos_sq_deep == Fraction(1, 2), "cos^2(theta_deep) != 1/2")
    check(cos_sq_type3 == Fraction(3, 8), "cos^2(theta_type3) != 3/8")
    check(cos_sq_strict_inf < cos_sq_type3 < cos_sq_deep, "cos^2 strict chain failed")

    # Canonical deterministic payload (sorted keys at every level, byte-identical to C11)
    payload: dict[str, Any] = {
        "cert_even_g": {
            "cases": even_cases_out,
            "denom": even_denom,
            "num": even_num,
        },
        "cert_poly_expanded": {
            "cases": poly_cases_out,
            "expectation_scaled": exp_scaled,
            "moment_l": moment_l,
        },
        "co0_transitivity": {
            "generators_preserve_basis_37": True,
            "generators_preserve_dot_basis_37": True,
            "generators_preserve_shell_196560": check_full_shell_co0,
            "m24_coord_orbit": c_orb,
            "m24_octad_orbit": o_orb,
            "m24_pair_orbit": p_orb,
            "sign_gens_checked": len(sign_masks),
            "zeta_involution_shell_verified": check_full_shell_co0,
        },
        "cramer_certificates": {
            "deep_hole": {
                "all_rows_in_shell": True,
                "b_mul_a_diag": 8,
                "b_mul_ones_coord0": b_deep_ones[0],
                "b_mul_ones_other": b_deep_ones[1],
                "four_cos_sq_den": t_deep_sq.denominator,
                "four_cos_sq_num": t_deep_sq.numerator,
                "max_abs_dot_shell": max_abs_deep,
                "norm_sq_den": q_deep_norm_sq.denominator,
                "norm_sq_num": q_deep_norm_sq.numerator,
                "tight_shell_hits_pos": hits_deep_pos,
            },
            "type3": {
                "all_rows_in_shell": True,
                "b_mul_a_diag": 24,
                "b_mul_ones_coord0": b_type3_ones[0],
                "b_mul_ones_other": b_type3_ones[1],
                "four_cos_sq_den": t_type3_sq.denominator,
                "four_cos_sq_num": t_type3_sq.numerator,
                "max_abs_dot_shell": max_abs_type3,
                "norm_sq_den": q_type3_norm_sq.denominator,
                "norm_sq_num": q_type3_norm_sq.numerator,
                "tight_shell_hits_pos": hits_type3_pos,
            },
        },
        "golay_g24": {
            "codeword_count": len(codewords),
            "octad_bit01_counts": oct_01,
            "self_orthogonal_12x12": True,
            "weights": {str(k): weight_counts[k] for k in sorted(weight_counts)},
        },
        "leech_shell": {
            "all_in_leech": True,
            "all_norm_sq_32": True,
            "all_unique": True,
            "antipodal": True,
            "shape_a_count": count_a,
            "shape_b_count": count_b,
            "shape_c_count": count_c,
            "total_count": len(shell),
        },
        "polar_bounds": {
            "cos_sq_deep_hole": f"{cos_sq_deep.numerator}/{cos_sq_deep.denominator}",
            "cos_sq_strict_lower": f"{cos_sq_strict_inf.numerator}/{cos_sq_strict_inf.denominator}",
            "cos_sq_type3": f"{cos_sq_type3.numerator}/{cos_sq_type3.denominator}",
            "deep_hole_norm_sq": f"{q_deep_norm_sq.numerator}/{q_deep_norm_sq.denominator}",
            "four_cos_sq_deep": f"{t_deep_sq.numerator}/{t_deep_sq.denominator}",
            "four_cos_sq_strict_lower": "1",
            "four_cos_sq_upper_inclusive": f"{t_type3_sq.numerator}/{t_type3_sq.denominator}",
            "strict_upper_norm_sq": "1/8",
            "type3_norm_sq": f"{q_type3_norm_sq.numerator}/{q_type3_norm_sq.denominator}",
        },
        "sidelnikov_moments_u0": {
            "even_moments": even_moment_rows,
            "histogram": {str(k): hist[k] for k in sorted(hist)},
            "odd_moments_zero_1_to_11": True,
        },
    }
    return payload


def canonical_payload_bytes(payload: dict[str, Any]) -> bytes:
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")


def build_report(overrides: dict[str, Any] | None = None) -> tuple[bytes, str, bytes]:
    payload = verify_all(overrides)
    p_bytes = canonical_payload_bytes(payload)
    digest = hashlib.sha256(p_bytes).hexdigest()
    wrapper = {
        "payload": payload,
        "payload_sha256": digest,
        "status": "PASS",
    }
    report_bytes = (
        json.dumps(wrapper, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n"
    ).encode("ascii")
    return p_bytes, digest, report_bytes


def main(argv: list[str]) -> int:
    if len(argv) > 2 or (len(argv) == 2 and argv[1] not in ("--check", "--digest-only")):
        sys.stderr.write("Usage: verify_leech_unconditional.py [--check | --digest-only]\n")
        return 2
    _, digest, report_bytes = build_report()
    if len(argv) == 2 and argv[1] == "--digest-only":
        sys.stdout.write(digest + "\n")
    else:
        sys.stdout.buffer.write(report_bytes)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
