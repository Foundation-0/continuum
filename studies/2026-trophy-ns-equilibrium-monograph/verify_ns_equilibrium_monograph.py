#!/usr/bin/env python3
"""Exact arithmetic companion. The only required input is the adjacent Lean source."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import comb
from pathlib import Path
import re


def check(condition, name):
    if not condition:
        raise ValueError(name)


def same(actual, expected, name):
    if actual != expected:
        raise ValueError(f"{name}: {actual!r} != {expected!r}")


def lean_hygiene():
    data = Path(__file__).with_name("ResolutionHorizonEquilibrium.lean").read_bytes()
    source = data.decode("utf-8")
    forbidden = "sorry admit axiom native_decide unsafe sorryAx run_tac implemented_by".split()
    for token in forbidden:
        check(not re.search(r"(?<!\w)" + token + r"(?!\w)", source), "Lean token " + token)
    imports = re.findall(r"(?m)^import (.+)$", source)
    expected = ["Mathlib.Data.Rat.Floor", "Mathlib.Data.ZMod.Basic"] + [
        "Mathlib.Tactic." + t for t in "FieldSimp GCongr Linarith NormNum Positivity Ring".split()
    ]
    same(imports, expected, "reviewed imports")
    names = re.findall(r"(?m)^theorem (\w+)", source)
    same(len(set(names)), 26, "public theorem count")
    required = """dwell_threshold early_gain weight_five ratio_infimum ratio_approach
    ratio_witness endpoint_ceiling unique_radius endpoint_invariant path_monotone
    horizon_monotonicity information_conservation shear_invariant exact_horizon
    valuation_spec signed_balance transfer_conservation""".split()
    check(set(required) <= set(names), "missing formal statement")
    check("uncompiled_source" in source, "source status")
    same(sha256(data).hexdigest(),
         "7cf74b0f9bf0c6657161c1643c084542ab39d0d0dfb80ce278fcdd97f588aa05",
         "reviewed Lean bytes")


def transpose(a):
    return list(zip(*a))


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in transpose(b)] for row in a]


def determinant(a):
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j * entry * determinant([row[:j] + row[j+1:] for row in a[1:]])
               for j, entry in enumerate(a[0]))


def defect(a, weight):
    return [[int(i == j) - weight*v for j, v in enumerate(row)]
            for i, row in enumerate(mm(transpose(a), a))]


def triangle(z):
    s = Q(7, 3)
    m = [[z**22, s*(z**15-z**8), s*s/2*(z**2-2*z**5+z**12)],
         [0, z**8, s*(z**5-z**2)], [0, 0, z**2]]
    u = [[1, s, s*s/2], [0, 1, s], [0, 0, 1]]
    ui = [[1, -s, s*s/2], [0, 1, -s], [0, 0, 1]]
    d = [[z**11, 0, 0], [0, z**4, 0], [0, 0, z]]
    same(m, mm(ui, mm(d, mm(u, d))), "inverse, damping, shear, damping")
    return m


# Sparse polynomials in z. Build the characteristic determinant from squared minors.
def multiply(p, q):
    out = Counter()
    for i, a in p.items():
        for j, b in q.items():
            out[i+j] += a*b
    return out


def linear(*terms):
    coefficients = Counter()
    for scale, p in terms:
        for i, x in p.items():
            coefficients[i] += scale*x
    return {i: x for i, x in coefficients.items() if x}


def continuous_certificate():
    s = Q(7, 3)
    m = [[{22: 1}, {15: s, 8: -s}, {2: s*s/2, 5: -s*s, 12: s*s/2}],
         [{}, {8: 1}, {5: s, 2: -s}], [{}, {}, {2: 1}]]
    parts = [(1, {0: 1}), (-64, {64: 1})]
    for row in m:
        for entry in row:
            parts.append((-4, multiply(entry, entry)))
    for (i, j), (k, l) in product(combinations(range(3), 2), repeat=2):
        minor = linear((1, multiply(m[i][k], m[j][l])),
                       (-1, multiply(m[i][l], m[j][k])))
        parts.append((16, multiply(minor, minor)))
    p = linear(*parts)
    same(max(p), 64, "degree")
    b = [sum(v*comb(64-i, j-i) for i, v in p.items() if i <= j) for j in range(65)]
    same("".join("+" if v > 0 else "-" if v < 0 else "0" for v in b),
         "+"*26 + "-"*30 + "+"*8 + "-", "Descartes coefficients")
    for z in [Q(0), Q(1, 2), Q(3, 8), Q(48, 125), Q(1)]:
        same(sum(v*z**i for i, v in p.items()), determinant(defect(triangle(z), 4)),
             "squared minors versus direct Gram determinant")


def dwell():
    continuous_certificate()
    base, s, u, t = Q(32, 33), Q(7, 3), Q(48, 125), Q(3, 8)
    check(base**32 < t < u < base**31, "integer straddle")
    check(5*2*Q(1, 2)**3 <= 2 and 5*Q(5, 7)**3 <= 2, "monotonicity intervals")
    # Homogeneous part of the shape identity, after dividing by d*y^5 and setting X=x/y.
    residual = multiply({0: 1, 1: -2, 2: 1}, {0: 3, 1: 6, 2: 4, 3: 2})
    same(linear((1, residual), (-5, {0: 1, 2: -1})), {0: -2, 5: 2}, "shape factor")
    lower = (s*s/2*(u**2-2*u**5))**2 + (s*(u**2-u**5))**2 + u**4
    upper = t**44+(s*t**8)**2+t**16 + sum(row[2]**2 for row in triangle(t))
    check(4*upper < 1 < 4*lower, "Frobenius and column bounds")
    same(s*(Q(1, 2)**2-Q(1, 2)**5), Q(49, 96), "middle range")
    check(Q(49, 96) > Q(1, 2) and Q(5, 7)**2 > Q(1, 2), "late ranges")
    leads = {0: "-+-", 1: "--+", 10: "++-", 31: "++-", 32: "+++"}
    for n in range(33):
        m = triangle(base**n)
        last = sum(row[2]**2 for row in m)
        total = sum(x*x for row in m for x in row)
        if n in leads:
            g = defect(m, 4)
            minors = [determinant([row[:k] for row in g[:k]]) for k in (1, 2, 3)]
            same("".join("+" if a > 0 else "-" if a < 0 else "0" for a in minors),
                 leads[n], "weighted leading minors")
        if n < 32:
            check(4*last > 1, "early gain")
        else:
            check(230515 < 10**6*last < 230516 < 10**6*total < 230517, "dwell 32")
            check(4*total < 1 < 5*last, "counterexample 1")


def planar():
    for r, t, s in product((Q(1, 2), Q(3, 5)), (Q(1, 4), Q(5, 13)), (4, -2, 0)):
        ui = [[1, -s], [0, 1]]
        u = [[1, s], [0, 1]]
        d = [[r, 0], [0, t]]
        retrace = mm(ui, mm(d, u))
        h = mm(transpose(ui), ui)
        dhd = mm(d, mm(h, d))
        delta = [[h[i][j]-dhd[i][j] for j in range(2)] for i in range(2)]
        same(defect(retrace, 1), mm(transpose(u), mm(delta, u)), "metric defect")
        m = mm(retrace, d)
        same(determinant(defect(m, 1)), (1-r**4)*(1-t**4)-s*s*t*t*(r-t)**2,
             "planar threshold")
    # A scalar critical link alternates with its own transpose.
    for k in range(9):
        same(4**k*Q(1, 2)**(2*k), 1, "critical escaping packet")


def gaps():
    r, t, s = Q(1, 2), Q(1, 4), 4
    m = [[r*r, s*t*(r-t)], [0, t*t]]
    same(m, [[Q(4, 16), Q(4, 16)], [0, Q(1, 16)]], "planar return")
    gram = mm(m, transpose(m))
    trace = gram[0][0]+gram[1][1]
    same((trace, determinant(gram), trace**2-4*determinant(gram)),
         (Q(33, 256), Q(1, 4096), Q(1025, 256**2)), "planar spectrum")
    for n, g0, det0, lo in ((2, Q(10, 21), Q(925, 112896), 12548),
                            (3, Q(42, 85), Q(-1891, 1849600), -1569)):
        for shift in [0, lo, lo+1]:
            xi, g = Q(shift, 10**6), Q(0)
            for _ in range(n):
                pivot = Q(5, 2)-xi-g
                check(pivot > 0, "tail pivot")
                g = 1/pivot
            d = 1-xi-g
            head = [[d*int(i == j)-4*v for j, v in enumerate(row)]
                    for i, row in enumerate(gram)]
            det = determinant(head)
            same(det, d*d-Q(33, 64)*d+Q(1, 256), "shifted head formula")
            same(head[0][0], d-Q(1, 2), "first pivot")
            if shift == 0:
                same((g, det), (g0, det0), "Schur data")
                same(g, Q(2*(4**n-1), 4**(n+1)-1), "closed recurrence")
            elif shift == lo:
                check(head[0][0] > 0 and det > 0, "full gap lower")
            else:
                check(det < 0, "full gap upper")
    same([determinant([[Q(1, 2), a], [a, Q(5, 2)]]) for a in (-1, -Q(9, 8))],
         [Q(1, 4), -Q(1, 64)], "counterexample 2")


def ratios():
    for m in range(2, 65):
        for x in (Q(1, m), Q(64, 17), Q(m*m), Q(m, 2), Q(3*m, 2)):
            full = 16*x*(x+m)/m
            pair = [16*m*(x+j)*(x+j+1)/((j+1)*(m-j)) for j in range(m)]
            scores = [Q((j+1)*(m-j), m*m)*x*(x+m)/((x+j)*(x+j+1)) for j in range(m)]
            same([full/v for v in pair], scores, "adjacent squares")
            t = m*x/(m+2*x)
            j = t.numerator//t.denominator
            check(0 <= j < m and (j+1)/(x+j+1) > m/(2*(x+m))
                  and (m-j)/(x+j) >= m/(2*x) and 4*scores[j] > 1, "floor witness")
            if x == m*m:
                check(max(scores) <= Q((m+1)**3, 4*m**3) < (Q(1, 2)+Q(1, m))**2,
                      "approach from above")
            if m == 2 and x == Q(64, 17):
                same((full, min(pair), max(scores)),
                     (Q(224, 17)**2, Q(288, 17)**2, Q(7, 9)**2), "calibration")


def endpoint():
    radius, peak, cap = Q(10, 81), Q(2, 9), Q(4, 81)
    # Equality of quadratic coefficients proves the identity for arbitrary radii.
    same(linear((1, {0: cap}), (-1, multiply({1: Q(9, 5), 0: -peak},
                                             {1: Q(9, 5), 0: -peak}))),
         {1: Q(4, 5), 2: -Q(81, 25)}, "budget square")
    same(radius+cap, peak-peak**2, "peak root")
    check(radius+cap == Q(14, 81) < Q(1, 4), "strict branch")
    for excess in (Q(0), Q(1, 81), Q(8, 81), Q(1, 10**6)):
        y = radius+excess
        # The minimum prefix slack is attained at the peak, since peak < 1/2.
        check(radius <= y <= peak < Q(1, 2), "continuous tent")
        same(radius+cap+excess+peak**2-peak, excess, "prefix minimum")
        same(radius/5+cap+excess+peak**2, y, "end saturation")
        if excess == Q(1, 81):
            same(y, Q(11, 81), "counterexample 3")


LETTERS = ((Q(8, 3), Q(5, 3)), (Q(24, 5), Q(13, 5)))


def cascade():
    for i, (s, gain) in enumerate(LETTERS):
        g = s/2
        rot = [[1/gain, g/gain], [-g/gain, 1/gain]]
        same(mm(rot, transpose(rot)), [[1, 0], [0, 1]], "isometry")
        same(mm(rot, [[Q(1, 2), -g], [0, 1]]),
             [[1/(2*gain), 0], [-g/(2*gain), gain]], "handoff")
        same((gain**2-1, gain/2, 1/(1-1/gain**2)),
             [(Q(16, 9), Q(5, 6), Q(25, 16)), (Q(144, 25), Q(13, 10), Q(169, 144))][i],
             "pulse, dual and clock")
    for length in range(8):
        for bits in product(range(2), repeat=length):
            a, j, clock, shear, stack = Q(1), Q(1), Q(0), Q(0), Q(0)
            for bit in bits:
                s, gain = LETTERS[bit]
                clock += 1/a**2
                a, j, shear = gain*a, j/gain, shear+s
                same((a*j, a**2-1/j**2), (1, 0), "signed invariant")
                stack = (1+2*bit+stack)/4
            k = sum(bits)
            same((a, shear), (Q(5, 3)**(length-k)*Q(13, 5)**k,
                              Q(8*(5*length+4*k), 15)), "count formulas")
            check(Q(169, 144) <= clock+Q(169, 144)/a**2
                  <= clock+Q(25, 16)/a**2 <= Q(25, 16), "clock tails")
            for bit in reversed(bits):
                check(Q(1, 4) <= stack < Q(1, 2) if bit == 0 else Q(3, 4) <= stack < 1,
                      "tape classification")
                stack = 4*stack-(1+2*bit)
            same(stack, 0, "stack recovery")
    # Two stacks with blanks beyond their ends. Compare edits with list operations.
    def encode(digits):
        return sum((Q(d, 4**k) for k, d in enumerate(digits, 1)), Q(0))

    def pop(z):
        top = 3 if z > Q(5, 8) else 1
        return top, 4*z-top if z else Q(0)

    samples = [list(d) for n in range(4) for d in product((1, 3), repeat=n)]
    for left, right, digit in product(samples, samples, (1, 3)):
        l, r = encode(left), encode(right)
        old_left, rest_left = pop(l)
        _, rest_right = pop(r)
        written = (digit+rest_right)/4
        same(((l+digit)/4, rest_right), (encode([digit]+left), encode(right[1:])), "move right")
        same((rest_left, (old_left+written)/4),
             (encode(left[1:]), encode((left or [1])[:1]+[digit]+right[1:])), "move left")


def width(s, m):
    modulus = 2**m
    return next(r for r in range(m+1) if s*2**r % modulus == 0)


def horizon():
    for m in range(1, 7):
        modulus = 2**m
        codes = [s.numerator*pow(s.denominator, -1, modulus) % modulus for s, _ in LETTERS]
        same([width(s, m) for s in codes], [max(0, m-3)]*2, "letter valuations")
        if m == 5:
            same([width(k*codes[0], m) for k in range(1, 5)], [2, 1, 2, 0], "echo")
        for s in range(modulus):
            for t in (0, s, -s, 1, *codes):
                path = max(width(s, m), width(s+t, m))
                same(path, max(width(s, m), width(t, m)), "prefix difference")
                for r in range(m+1):
                    cell = range(0, modulus, 2**r)
                    counts = Counter((s*y % modulus, (s+t)*y % modulus) for y in cell)
                    loss, residual = max(0, path-r), m-max(r, path)
                    same((len(counts), set(counts.values()), residual+loss),
                         (2**loss, {2**residual}, m-r), "path fibre balance")
                    same(len({(s+t)*y % modulus for y in cell}),
                         2**max(0, width(s+t, m)-r), "snapshot")
                    same(len(counts) == 1, r >= path, "closure")
            for y in range(modulus):
                images = [(x+s*y) % modulus for x in range(modulus)]
                same(sorted(images), list(range(modulus)), "counting volume")
                same([(u-s*y) % modulus for u in images], list(range(modulus)), "inverse shear")
            for r in range(m+1):
                h = {s*y % modulus for y in range(0, modulus, 2**r)}
                same(Counter((a+b) % modulus for a in h for b in h),
                     Counter({a: len(h) for a in h}), "idempotent averaging")
    cap = Q(4, 81)
    for path, background, price in product(range(16), (Q(0), cap/2, cap, Q(5, 81)),
                                           (Q(1, 81), Q(2, 81), Q(1, 11), Q(3, 200))):
        predicted = None if background > cap else max(0, path-(cap-background)//price)
        feasible = [r for r in range(path+1) if background+price*max(0, path-r) <= cap]
        same(min(feasible, default=None), predicted, "precision budget")
    same([Q(2, 81)*(1+max(0, 2-r)) for r in range(3)],
         [Q(6, 81), cap, Q(2, 81)], "joint example")


def main():
    lean_hygiene()
    dwell()
    planar()
    gaps()
    ratios()
    endpoint()
    cascade()
    horizon()
    print("PASS  dwell 32 | gap +2 -3 | ratio infimum 1/2 | noise 4/81")
    print("PASS  three minimal failures | transfer | path balance | averaging | precision")
    print("PASS  Lean source integrity and imports | uncompiled_source | NO_FORCED_LINK")


if __name__ == "__main__":
    main()
