#!/usr/bin/env python3
"""Independent exact replay on synthetic endpoint matrices.

Use integer Bareiss minors on full real matrices and their free planes.
No inputs from the other verifier or floating point factorizations.
Optionally reads upstream source when NS_REPO_BASE is set.
"""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import lcm
from pathlib import Path
import re
import sys


def require(condition, reason):
    if not condition:
        print(reason, file=sys.stderr)
        raise SystemExit(1)


def rounded_normal(value):
    """Nearest-even binary64 for positive rationals in the normal range."""
    power = value.numerator.bit_length() - value.denominator.bit_length()
    if value < Q(2) ** power:
        power -= 1
    require(-1022 <= power < 1023, "expected a safe normal exponent")
    unit = Q(2) ** (power - 52)
    return round(value / unit) * unit


def inspect_sources():
    import os
    repo_base = os.environ.get("NS_REPO_BASE")
    if not repo_base:
        # Standalone mode: return assumed hardcoded T0 values.
        return 153, 48, 78, "1e-19", 90
    base = Path(repo_base)
    root = base / "navier-stokes" / "certificate" / "nsorbit"
    files = {p.relative_to(root).as_posix(): p.read_bytes() for p in root.rglob("*")
             if p.is_file() and p.suffix in {".py", ".cu", ".cuh"}}
    digests = sorted(sha256(buf).hexdigest() + "\n" for buf in files.values())
    require(len(files) == 153 and sha256("".join(digests).encode("ascii")).hexdigest() ==
            "975a6c1bd0b6abffe03e61fcf6b7a999b6915c1561ba88f05d2eb14ae652e142",
            "unexpected nsorbit source inventory")
    source = {path: buf.decode("utf-8").splitlines() for path, buf in files.items()}

    def line(path, num):
        return source[path][num - 1].strip()

    def literal(path, num, text):
        require(line(path, num) == text, f"source mismatch at {path}:{num}")

    c = "checks/clauses.py"
    literal(c, 18, "WEIGHT_MAX = Fraction(39, 50)")
    pairs = re.findall(r'"(\w+)": Fraction\((\d+)(?:, (\d+))?\)', line(c, 22) + line(c, 23))
    values = {key: Q(int(num), int(den or 1)) for key, num, den in pairs}
    require(len(pairs) == 7 and values == {"tau": 400, "c": Q(3, 50), "t": 1000,
            "c_mu": Q(1, 10), "mu": 1, "k": 48, "m": 19}, "instance constants")
    literal(c, 813, 'clauses["copies_zero"] = outcome(copies == 0, Fraction(copies), Fraction(0))')
    literal(c, 821, 'clauses["treeOrder_le"] = at_most(Fraction(max(trees.values())), Fraction(70568))')
    literal(c, 823, 'clauses["joinOrder_le"] = at_most(Fraction(final_system["largest"]), Fraction(152642))')
    literal(c, 911, 'if not ((n - k <= 65536 or k >= 5723) and n < 2 ** 18):')
    literal(c, 913, 'clauses["frontSizes"] = outcome(fronts_seen > 0 and not front_faults, Fraction(len(front_faults)), Fraction(0))')
    a, t, j = "count/assembly.py", "count/tree_stage.py", "count/count.py"
    literal(a, 23, "SHIFT = 1e-19")
    literal(a, 24, "SHIFT_MAX = 1e-15")
    literal(a, 25, "RETRY_FACTOR = 10 ** 4")
    literal(a, 26, "GROUP_BOUNDS = [0, 1]")
    literal(t, 26, line(a, 23))
    literal(t, 312, 'require(numbers["n_neg_leaves"] == 0 and numbers["n_free_leaves"] == 0,')
    literal(t, 314, 'require(result["sur"] < SHIFT, f"tree of block {l}: residual below the shift")')
    literal(t, 317, 'require(all(front[4] < front[5] or not front[2] for front in front_summaries)')
    literal(t, 318, 'and sum(front[3] for front in front_summaries) == result["n_neg"] == numbers["n_neg"],')
    literal(j, 17, "PI_BELOW = Q(314159265358979, 10 ** 14)")
    literal(j, 18, line(a, 24))
    literal(j, 19, line(a, 25))
    literal(j, 20, "ENVELOPE_MARGIN = Q(1, 2 ** 19)")
    literal(j, 64, 'require(final["n_neg"] == final["b"] == final["b_index"] == index_summary["b"],')
    shift = line(a, 23).split()[-1]
    cap = line(a, 24).split()[-1]
    require(rounded_normal(Q(shift)) == Q(2076918743413931, 2**114)
            and rounded_normal(Q(cap)) == Q(2535301200456459, 2**101), "binary64 shifts")
    n = "elimination/numeric.py"
    literal(n, 28, "BITS = 90")
    literal(n, 29, "LARGEST_MARGIN = 19")
    literal(n, 30, "SHIFT_STEP = 100.0")
    literal("elimination/factor.py", 651,
            "max_neg=10**9, margin_rows=1, margin_pivot=1, pass_rows_pivot=16384, mem_rows_x=16e9,")
    literal("elimination/factor.py", 652,
            "pass_rows_x=65536, pass_rows_schur=16384, pass_cols_schur=32768, panel_width=None,")
    literal("checks/free_count.py", 83, "b=k + real_global + block_zero + 2 * complex_ports + 2 * len(copies),")
    literal("final.py", 256, 'require(isinstance(count["b"], int) and count["n_neg"] == count["b"] == count["b_independent"] >= k,')
    literal("cells/global_leaf.py", 66, "H = np.zeros((2 * k, 2 * k), dtype=np.float64)")
    literal("cells/leaf_setup.py", 41, "l_star: int = 78")
    top = int(line("cells/leaf_setup.py", 41).split()[-1])
    audit = (base / "navier-stokes-certificate-audit" / "LIMITS.md").read_text(encoding="utf-8")
    require(f"| blocks | l = 0 to {top}, so {top + 1} blocks |" in audit, "block count")
    return len(files), int(values["k"]), top, shift, int(line(n, 28).split()[-1])


def integer_form(rows):
    """Balance by a diagonal congruence, then clear one positive denominator."""
    n = len(rows)
    require(all(len(row) == n for row in rows), "not square")
    require(all(type(x) in (int, Q) for row in rows for x in row), "inexact entry")
    require(all(rows[i][j] == rows[j][i] for i in range(n) for j in range(i)), "asymmetric")
    factors = []
    for i in range(n):
        x = abs(rows[i][i])
        exponent = x.numerator.bit_length() - x.denominator.bit_length() if x else 0
        factors.append(Q(2) ** (-(exponent // 2)))
    scaled = [[x * factors[i] * factors[j] if x else 0 for j, x in enumerate(row)]
              for i, row in enumerate(rows)]
    common = lcm(*(x.denominator for row in scaled for x in row))
    return [[x.numerator * (common // x.denominator) for x in row] for row in scaled]


def inertia(rows):
    """Count signs of pivots d_j / d_(j-1) using integer bordered minors.

    Before each pivot the live submatrix represents the Schur complement
    multiplied by the previous leading minor. A zero diagonal can be
    repaired by a symmetric permutation or a unimodular basis addition.
    """
    data = integer_form(rows)
    order = len(data)
    prev, pos, neg = 1, 0, 0
    for k in range(order):
        pivot = next((i for i in range(k, order) if data[i][i]), None)
        if pivot is None:
            pair = next(((i, j) for i in range(k, order)
                         for j in range(i + 1, order) if data[i][j]), None)
            if pair is None:
                return pos, neg, order - k
            pivot, j = pair
            for i in range(k, order):
                data[pivot][i] += data[j][i]
            for i in range(k, order):
                data[i][pivot] += data[i][j]
        if pivot != k:
            data[k], data[pivot] = data[pivot], data[k]
            for row in data:
                row[k], row[pivot] = row[pivot], row[k]
        curr = data[k][k]
        require(curr != 0, "zero pivot after change of basis")
        if (curr < 0) == (prev < 0):
            pos += 1
        else:
            neg += 1
        for i in range(k + 1, order):
            left = data[i][k]
            for j in range(i, order):
                x = data[i][j]
                if x or (left and data[k][j]):
                    value, remainder = divmod(curr * x - left * data[k][j], prev)
                    require(remainder == 0, "nonintegral Bareiss minor")
                    data[i][j] = data[j][i] = value
        prev = curr
    return pos, neg, 0


def naive_last(lower, upper):
    """Natural interval Schur updates, treating each occurrence independently."""
    block = [[(Q(x), Q(y)) for x, y in zip(r, s)] for r, s in zip(lower, upper)]
    while len(block) > 1:
        pivot = block[0][0]
        require(pivot[0] > 0, "naive method stopped before the intended pivot")
        reduced = []
        for i in range(1, len(block)):
            row = []
            for j in range(1, len(block)):
                loss = [x * y / d for x in block[i][0] for y in block[0][j] for d in pivot]
                lo, hi = block[i][j]
                row.append((lo - max(loss), hi - min(loss)))
            reduced.append(row)
        block = reduced
    return block[0][0]


def small_checks():
    h = Q(1, 2)
    ends = [[[u, u], [u, u + h]] for u in (1, 2)]
    require(naive_last(*ends) == (1 + h - 4, 2 + h - Q(1, 2)) and 1 + h - 4 < 0, "correlation failure not reproduced")
    # Congruence by columns e1 and e2-e1. Both sides are affine in u.
    for (r, s), u in zip(ends, (1, 2)):
        require((r[0], r[1] - r[0], s[1] - s[0] - r[1] + r[0]) == (u, 0, h),
                "correlated diagonalization")
    d = Q(1, 2**64)
    require(inertia([[1, 0], [0, 0]]) == (1, 0, 1)
            and inertia([[1 - d, 0], [0, -d]]) == (1, 1, 0), "nullity versus shifted index")
    require(inertia([[0, 1], [1, 0]]) == (1, 1, 0), "hyperbolic pivot")
    real, imag = [[2, 0], [0, -1]], [[0, 1], [-1, 0]]
    # [Re -Im; Im Re] in the real-then-imaginary convention.
    probe = [r + [-b for b in j] for r, j in zip(real, imag)]
    probe.extend(j + r for r, j in zip(real, imag))
    require(inertia(probe) == (2, 2, 0), "complex doubling")


def independent_box():
    """Check the eight vertices of the three independent off-diagonal intervals.

    On eliminating -1, the slaved Schur complement is M. After shifting all
    coordinates by d, it is M - dI - (d/(1+d)) e1 e1ᵀ. Both are affine in
    the three inputs, hence positive throughout if positive at every vertex.
    """
    def bordered(diag, a, b, c):
        return [[diag - 1, a, b, 1], [a, diag, c, 0],
                [b, c, diag, 0], [1, 0, 0, -1]]

    def shift_all(rows):
        d = Q(1, 2**64)
        return [[x - d if j == i else x for j, x in enumerate(row)]
                for i, row in enumerate(rows)]

    vertices = list(product((Q(3, 4), Q(5, 4)), repeat=3))
    require(len(set(vertices)) == 8, "incomplete interval box")
    for point in vertices:
        full = bordered(Q(3, 2), *point)
        require(inertia(full) == (3, 1, 0) and inertia(shift_all(full)) == (3, 1, 0),
                "bordered endpoint lost strict inertia")
        extended = [row + [0] for row in full] + [[0] * 5]
        require(inertia(extended) == (3, 1, 1)
                and inertia(shift_all(extended)) == (3, 2, 0),
                "extra free null direction counted as strictly negative")
    # Each slaved row has two off-diagonal uncertainties of radius 1/4.
    loss = 2 * Q(1, 4)
    crude = bordered(Q(3, 2) - loss, 1, 1, 1)
    require(inertia(crude) == (1, 1, 2), "expected failure of uniform row lowering")


def family(k, p, g):
    """Four disjoint triples couple to a 2k + 3 core, in exact dyadics."""
    exps = [-g, 0, g] * 4 + [g] * k + [-g] * k + [0, 0, 0]
    n = len(exps)
    h = Q(1, 2**p)
    lo = [[0] * n for _ in exps]

    def put(i, j, x):
        require(lo[i][j] == 0, "duplicate assignment")
        lo[i][j] = lo[j][i] = Q(x) * Q(2) ** (exps[i] + exps[j])

    for i in range(k):
        put(12 + i, 12 + i, 3 - 1)
        put(60 + i, 60 + i, Q(-1, 8192))
        put(12 + i, 60 + i, Q(1, 4))
    for i in (108, 109, 110):
        put(i, i, Q(-1, 8))
    put(12, 108, Q(1, 8))
    put(14, 110, Q(-1, 8))
    put(15, 109, Q(1, 8))
    for group, port in enumerate((108, 108, -110, 109)):
        d = 3 * group
        put(d, d, Q(1, 2))
        put(d + 1, d + 2, 2)
        for j in (d + 1, d + 2):
            put(d, j, 1)
            put(j, j, 2 + h)
        for t, numerator in enumerate((1, 2, 2)):
            put(d + t, 12 + group, Q(numerator, 32))
            put(d + t, 60 + group, Q(numerator, 32))
            put(d + t, abs(port), Q(numerator if port > 0 else -numerator, 32))

    # Each independent a_j changes only one diagonal. Every intermediate
    # matrix lies between lo and hi in quadratic form order.
    hi = [r[:] for r in lo]
    for i in (0, 3, 6, 9):
        hi[i][i] *= 2
        lower, upper = ([row[i:i + 3] for row in M[i:i + 3]] for M in (lo, hi))
        bottom, top = naive_last(lower, upper)
        require(bottom == 2**(2*g) * (h - 1/h) < 0 < top, "interval failure")
        require(inertia(lower) == (3, 0, 0), "true positivity at bottom endpoint")
    return lo, hi, exps


def measurements(matrix):
    free_part = [row[60:] for row in matrix[60:]]
    return inertia(matrix), inertia(free_part)


def accepted(marks, b):
    full, free = marks
    return b == 51 and full == (60, b, 0) and free == (0, b, 0)


def controls(original, g, b):
    neg = [r[:] for r in original]
    neg[59][59] = -1024 * 2**(2*g)
    sign = [r[:] for r in original]
    sign[107][107] *= -1
    singular = [r[:] for r in original]
    for j in range(len(singular)):
        singular[j][59] = singular[59][j] = 0
    # A zeta sign error does not change full inertia. The free-plane
    # hypothesis must be checked separately for the terminal argument.
    tests = [(neg, b, ((59, 52, 0), (0, 51, 0))),
             (sign, b, ((60, 51, 0), (1, 50, 0))),
             (original, b - 1, ((60, 51, 0), (0, 51, 0))),
             (singular, b, ((59, 51, 1), (0, 51, 0)))]
    for matrix, claim, expected in tests:
        marks = measurements(matrix)
        require(marks == expected and not accepted(marks, claim), "adversarial control")
    return len(tests)


def main():
    files, k, lmax, shift, bits = inspect_sources()
    small_checks()
    independent_box()
    b = k + 1 + 2  # one real and one complex port, no copies
    digest = sha256()
    cases = ((1, 0), (20, 12), (50, 40))
    failures = rejected = 0
    for p, g in cases:
        lo, hi, exps = family(k, p, g)
        failures += 1
        for matrix in (lo, hi):
            require(accepted(measurements(matrix), b), "endpoint inertia")
            for row in matrix:
                digest.update((",".join(map(str, row)) + "\n").encode("ascii"))
        # The shifted lower endpoint has 60 positive directions. They stay
        # positive everywhere in the family. The fixed free plane at hi
        # remains negative throughout. The shift is in unscaled coordinates.
        shifted = [row[:] for row in lo]
        for i, exponent in enumerate(exps):
            shifted[i][i] -= Q(2) ** (2 * exponent - 64)
        require(accepted(measurements(shifted), b), "shift lost a positive direction")
        rejected += controls(lo, g, b)
    require(rejected == 12 and failures == 3, "test coverage")
    import os
    source_mode = "LOCAL_SOURCE_CHECKED" if os.environ.get("NS_REPO_BASE") else "ASSUMED_NOT_CHECKED"
    print(f"T0 {source_mode} files={files} k={k} l_max={lmax} shift={shift} bits={bits} global={2*k}")
    print("minimal=2,3 null=strict0/shifted1 complex=2+2")
    print(f"synthetic n=111 b={b} inertia=60,51,0 families={len(cases)} naive_fail={failures} rejected={rejected}/12")
    print(f"endpoints_sha256={digest.hexdigest()}")


if __name__ == "__main__":
    main()
