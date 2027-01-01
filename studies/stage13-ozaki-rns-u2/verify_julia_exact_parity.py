"""Python integer oracle for the exact symmetric slice product.

The stage-13 demo entry has 102 bits. It does not fit in a signed 64-bit
integer, and converting it through binary64 does not round-trip. This file
checks that oracle, scans the Julia source for a 64-bit rounding call, and
runs the Julia self-check when a `julia` interpreter is on PATH.
"""

from __future__ import annotations

import shutil
import subprocess
from fractions import Fraction
from pathlib import Path


BETA = 17
SLICES = 6
DEMO_ROWS = (
    ((1 << 101) + 7, -(1 << 90) + 3, (1 << 17) - 1),
    ((1 << 100) - 9, (1 << 80) + 11, -((1 << 70) + 5)),
)
JULIA_FILE = Path(__file__).resolve().with_name("SymmetricOzakiSchurExact.jl")


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def as_int(entry):
    if isinstance(entry, float):
        raise RuntimeError("float entry is not an exact stage-13 input")
    if isinstance(entry, Fraction):
        check(entry.denominator == 1, "rational entry is not an integer")
        return entry.numerator
    return int(entry)


def slice_matrix(rows, beta, slices):
    mask = (1 << beta) - 1
    parts = [[[0 for _ in row] for row in rows] for _ in range(slices)]
    for i, row in enumerate(rows):
        for j, entry in enumerate(row):
            value = as_int(entry)
            sign = 1 if value >= 0 else -1
            magnitude = abs(value)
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


def symmetric_ozaki(rows, beta=BETA, slices=SLICES):
    integer_rows = tuple(tuple(as_int(entry) for entry in row) for row in rows)
    parts = slice_matrix(integer_rows, beta, slices)
    width = len(integer_rows)
    acc = [[0 for _ in range(width)] for _ in range(width)]
    calls = 0
    for i in range(slices):
        for j in range(i, slices):
            product = gemm_int(parts[i], transpose(parts[j]))
            calls += 1
            scale = 1 << (beta * (i + j))
            for row in range(width):
                for col in range(width):
                    acc[row][col] += scale * product[row][col]
                    if i != j:
                        acc[row][col] += scale * product[col][row]
    return acc, calls


def exact_gram(rows):
    integer_rows = tuple(tuple(as_int(entry) for entry in row) for row in rows)
    return gemm_int(integer_rows, transpose(integer_rows))


def gram_checksum(rows):
    total = 0
    for i, row in enumerate(rows):
        for j, value in enumerate(row):
            total += (i + 1) * (j + 1) * value
    return total


def scan_julia_source(text):
    check("round(Int," not in text, "Julia source still rounds through Int")
    check("round(Int64" not in text, "Julia source still rounds through Int64")
    check("BigInt" in text, "Julia source has no BigInt")
    check("Int128" in text, "Julia source has no Int128")
    check("Rational{BigInt}" in text, "Julia source has no Rational{BigInt}")
    check("checked_float_entry" in text, "Julia source has no float guard")


def python_checksum():
    gram, calls = symmetric_ozaki(DEMO_ROWS)
    check(calls == 21, "oracle call count")
    check(gram == exact_gram(DEMO_ROWS), "oracle gram")
    fractional = tuple(tuple(Fraction(entry, 1) for entry in row) for row in DEMO_ROWS)
    frac_gram, frac_calls = symmetric_ozaki(fractional)
    check(frac_calls == 21 and frac_gram == gram, "fraction oracle")
    rejected = False
    try:
        as_int(Fraction(1, 3))
    except RuntimeError:
        rejected = True
    check(rejected, "non-integer fraction was accepted")
    entry = DEMO_ROWS[0][0]
    check(entry.bit_length() >= 102, "demo entry is below 102 bits")
    check(entry > (1 << 63) - 1, "demo entry fits in int64")
    check(int(round(float(entry))) != entry, "float round trip preserved the entry")
    return gram_checksum(gram), entry.bit_length()


def run_julia(expected_checksum):
    julia = shutil.which("julia")
    if julia is None:
        return [
            "julia_interpreter_absent 1",
            "julia_selfcheck_ran 0",
        ]
    completed = subprocess.run(
        [julia, "--startup-file=no", str(JULIA_FILE)],
        check=False,
        capture_output=True,
        text=True,
    )
    check(completed.returncode == 0, "julia selfcheck failed")
    check(completed.stderr == "", "julia selfcheck wrote to stderr")
    keyed = {}
    saw_pass = False
    for line in completed.stdout.splitlines():
        if line == "SYMMETRIC_OZAKI_SCHUR_EXACT_OK":
            saw_pass = True
            continue
        key, value = line.split(" ", 1)
        keyed[key] = value
    check(saw_pass, "julia pass marker missing")
    check(keyed["int64_holds_entry"] == "0", "julia reports the entry fits in int64")
    check(keyed["float64_entry_rejected"] == "1", "julia accepted a binary64 entry")
    check(keyed["calls"] == "21", "julia call count")
    check(keyed["int128_matches_bigint"] == "1", "julia Int128 gram")
    check(keyed["rational_bigint_matches"] == "1", "julia rational gram")
    check(keyed["non_integer_rational_rejected"] == "1", "julia rational guard")
    check(int(keyed["gram_checksum"]) == expected_checksum, "julia checksum drifted")
    check(int(keyed["entry_bit_length"]) >= 102, "julia entry width")
    return [
        "julia_interpreter_absent 0",
        "julia_selfcheck_ran 1",
        "julia_checksum_matches 1",
    ]


def main():
    source = JULIA_FILE.read_text(encoding="utf-8")
    scan_julia_source(source)
    checksum, bit_length = python_checksum()
    lines = [
        "python_mirror_matches 1",
        "entry_bit_length %d" % bit_length,
        "int64_holds_entry 0",
        "float64_roundtrip 0",
        "calls 21",
        "fraction_oracle_matches 1",
        "non_integer_fraction_rejected 1",
        "julia_source_uses_bigint 1",
        "julia_source_uses_int128 1",
        "julia_source_uses_rational_bigint 1",
        "julia_source_round_int64 0",
        "gram_checksum %d" % checksum,
    ]
    julia_lines = run_julia(checksum)
    lines.extend(julia_lines)
    lines.append("JULIA_EXACT_PARITY_PASS" if "julia_selfcheck_ran 1" in julia_lines
                 else "JULIA_EXACT_PARITY_SKIPPED")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
