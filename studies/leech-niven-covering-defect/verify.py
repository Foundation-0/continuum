"""Rational checks for the Leech shell, cyclotomic traces and a signed triangle."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, gcd, prod
import json


counts = Counter()


def check(section, ok, label):
    if not ok:
        raise ValueError(f"{section} failed at {label}")
    counts[section] += 1


# Polynomials in increasing degree. The zero polynomial is ().
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def add(p, q):
    out = list(p) + [0]*max(0, len(q)-len(p))
    for j, a in enumerate(q):
        out[j] += a
    return trim(out)


def scale(c, p):
    return trim(c*x for x in p)


def mul(p, q):
    out = [0]*(len(p)+len(q))
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return trim(out)


def ev(p, x):
    y = 0
    for c in reversed(p):
        y = x*y+c
    return y


def divide(p, q):
    if not q:
        raise ZeroDivisionError
    out = [0]*max(0, len(p)-len(q)+1)
    while p and len(p) >= len(q):
        k = len(p)-len(q)
        a = p[-1] if q[-1] == 1 else Q(p[-1], q[-1])
        out[k] = a
        p = add(p, (0,)*k+scale(-a, q))
    return trim(out), p


def sphere(exponents, squared_radius=32):
    """Average of a monomial with exponents 2*exponents on the 23-sphere."""
    k = sum(exponents)
    return Q(squared_radius**k * prod(prod(range(1, 2*a, 2)) for a in exponents),
             prod(24+2*i for i in range(k)))


def partitions(n, largest):
    if not n:
        yield ()
    for i in range(min(n, largest), 0, -1):
        for rest in partitions(n-i, i):
            yield (i, *rest)


SIZE = 196560


def design():
    def test(ok, label):
        check("design", ok, label)

    # Systematic binary generator [I|P] in the neighbouring shell study.
    parity = (0xAE3, 0xDC6, 0x16F, 0x2DE, 0x5BC, 0x99B,
              0xB36, 0xE6C, 0x63B, 0xE95, 0x7C9, 0xD71)
    rows = [(1 << i) | (x << 12) for i, x in enumerate(parity)]
    code = [0]
    for r in rows:
        code += [x ^ r for x in code]
    weights = Counter(x.bit_count() for x in code)
    test(len(set(code)) == 4096 and max(code) < 2**24, "dimension")
    test(all((r & s).bit_count() % 2 == 0 for r in rows for s in rows), "self dual")
    test(weights == {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}, "weights")
    test(weights[8]*comb(8, 5) == comb(24, 5), "Steiner count")

    def even(parts):
        k, m = sum(parts), len(parts)
        pair = 4*comb(24-m, 2-m)*4**(2*k) if m <= 2 else 0
        incidence = Q(comb(24-m, 5-m), comb(8-m, 5-m))
        octad = 128*incidence*2**(2*k)
        odd = len(code)*(24-m+sum(9**a for a in parts))
        return pair+octad+odd

    for k in range(6):
        for parts in partitions(k, k):
            test(even(parts) == SIZE*sphere(parts), parts)
    # Nonempty odd support can survive the sign averages only on one octad.
    for inside, outside in (([1]*8, []), ([3]+[1]*7, []), ([1]*8, [2])):
        exps = inside+outside+[0]*(24-len(inside)-len(outside))
        octad = 0 if outside else 128*2**sum(exps)
        odd = len(code)*sum((-3)**a for a in exps)
        test(odd == -octad, ("octad character", inside, outside))
    defect = even((6,))-SIZE*sphere((6,))
    test(defect != 0, "degree twelve")
    test(even((1,))-2*4**2 != (SIZE-2)*sphere((1,)), "deleted antipodal pair")

    # X is the squared projection of a UNIT shell point on a unit direction.
    g = mul((0, -1, 4), (1, -23, 140))
    test(g == (0, -1, 27, -232, 560) and 23**2 < 4*140, "degree eight sign")
    mean = sum(c*sphere((j,), 1) for j, c in enumerate(g))
    test(mean == Q(600, 524160) > 0, "strict endpoint")
    # Stream the two projections as a separate check on the combinatorial sums.
    deep, type3 = Counter(), Counter()
    for first, total in projections(code):
        deep[first] += 1
        type3[4*first+total] += 1
    for hist, top, contacts in ((deep, 4, 46), (type3, 24, 552)):
        test(sum(hist.values()) == SIZE, ("population", top))
        test(max(hist) == top and hist[top] == contacts, ("support", top))
        test(all(hist[x] == hist[-x] for x in hist), ("antipodes", top))
    for k in range(6):
        test(sum(v*x**(2*k) for x, v in deep.items()) == even((k,) if k else ()),
             ("axis", k))
        test(sum(v*x**(2*k) for x, v in type3.items()) == SIZE*48**k*sphere((k,)),
             ("type three", k))
    return {"weights": dict(weights), "shell_size": int(even(())),
            "dot_counts_e1": dict(deep), "dot_counts_5_1s": dict(type3),
            "degree_12_coordinate_defect": str(defect), "mean_g": str(mean)}


def projections(code):
    """Yield (first coordinate, sum of coordinates) in norm-32 scaling."""
    for i, j in combinations(range(24), 2):
        for x, y in product((-4, 4), repeat=2):
            yield (x if i == 0 else 0), x+y
    for word in code:
        wt = word.bit_count()
        if wt == 8:
            # Assign the first seven signs in increasing coordinate order.
            for mask in range(128):
                minus = mask.bit_count()
                first = (2-4*(mask & 1)) if word & 1 else 0
                yield first, 16-4*(minus+minus % 2)
        for k in range(24):
            first = (1-2*(word & 1))*(-3 if k == 0 else 1)
            yield first, 24-2*wt-4*(1-2*((word >> k) & 1))


def slices():
    def test(ok, label):
        check("slices", ok, label)

    def totals(n):
        # Polynomial in t^2 selecting |u.v|=n/2. Halve even moments for +n/2.
        top = n//2
        selector = (1,)
        for k in range(top):
            selector = mul(selector, (-k*k, 1))
        selector = scale(Q(1, ev(selector, top**2)), selector)
        for j in range(-top, top+1):
            test(ev(selector, j*j) == int(abs(j) == top), (n, j))
        return [SIZE*sum(c*n**k*sphere((k, j), 4)
                         for k, c in enumerate(selector))/2
                for j in range(6-top)]

    six, eight = totals(6), totals(8)
    test(six == [552, 60, 18], "norm six")
    test(eight == [46, 4], "norm eight")
    s = Q(8, 3)
    test(s > 2 and 10-2-s > 0 and (10-2-s)**2 > 4*2*s, "nearest norm < 10")
    lo = {n: (s+n-2)/2 for n in (4, 6, 8)}
    test(lo[4] > 2 and lo[8] > 4 and lo[6] == Q(10, 3), "nearest projections")
    ratio = six[2]/six[1]
    transverse = (s, 0, -Q(1, 6))
    cap = mul((2, -Q(1, 2)), (2, -Q(1, 2)))
    margin = add(scale(ratio, transverse), scale(-1, cap))
    test(margin == scale(Q(1, 10), mul((4, -1), (-8, 3))), "factored margin")
    test(3*lo[6]-8 > 0 and ev(margin, 4) == 0, "strict until equality")
    weak = add(scale(six[1]/six[0], transverse), scale(-1, cap))
    test(ev(weak, lo[6]) < 0 < ev(margin, lo[6]), "second moment alone")

    # Slack in the projection cap, used in the stability estimate.
    cutoff = Q(1, 6)
    test(lo[4] == 2+2*cutoff and lo[8] == 4+2*cutoff, "neighbouring lengths")
    slope = (3*lo[6]-8)/10
    test(slope == Q(1, 5) > cutoff, "stability denominator")
    test(scale(2, (2, -Q(1, 2))) == (4, -1), "linear term in slack")
    test((s+Q(2, 3)**2*6, -2*Q(2, 3)) == scale(Q(4, 3), (4, -1)),
         "distance from extremiser")
    test(six[1]/ratio == 200, "necessary support for equality")

    # Integer coordinates divided by sqrt(8). h=4e1/sqrt(8), v=(5,1,...)/sqrt(8).
    test(4**2 == 2*8 and 8**2 == 8*8, "deep direction")
    test(7**2 > 6*8 and 8**2 == 8*8, "first coordinate cutoffs")
    test(5**2+23 == 6*8 and (5+23) % 8 == 4 and 5 % 4 == 1, "norm six witness")
    for num, den, expected, polar_sq in ((1, 4, 2, Q(1, 16)),
                                         (5, 24, Q(3, 2), Q(1, 12))):
        tail = int(num == 5)
        norm = Q(num**2+23*tail**2, den**2)
        test(norm == polar_sq and 1/(8*norm) == expected, ("polar", den))
    test(Q(1, 16) < Q(1, 12) < Q(1, 8), "deep vs spherical")
    test(4/s == Q(3, 2) and Q(2, 3)**2*6 == s, "attainment")
    return {"slice_moments_6": list(map(int, six)), "slice_moments_8": list(map(int, eight)),
            "margin_coefficients": list(map(str, margin)),
            "second_only_at_10_over_3": str(ev(weak, lo[6])),
            "fourth_at_10_over_3": str(ev(margin, lo[6])),
            "deep_4cos2": 2, "covering_4cos2": str(4/s),
            "input": "Euclidean covering radius squared 2 (Conway, Parker and Sloane)"}


def sturm(p, lo, hi):
    seq = [p, trim(i*c for i, c in enumerate(p) if i)]
    while seq[-1]:
        seq.append(scale(-1, divide(seq[-2], seq[-1])[1]))

    def changes(x):
        signs = [v > 0 for f in seq if (v := ev(f, x))]
        return sum(a != b for a, b in zip(signs, signs[1:]))

    return changes(lo)-changes(hi)


def cyclotomic():
    def test(ok, label):
        check("cyclotomic", ok, label)

    # C_j(Y) = z^j+z^(-j), Y=z+1/z=X-2.
    traces = [(2,), (-2, 1)]
    phi, minimal, hits = {}, {}, {}
    for n in range(1, 49):
        if n > 1:
            traces.append(add(mul(traces[1], traces[-1]), scale(-1, traces[-2])))
        p = (-1,) + (0,)*(n-1) + (1,)
        for d in range(1, n):
            if n % d == 0:
                p, rem = divide(p, phi[d])
                test(not rem, ("exact division", n, d))
        phi[n] = p
        units = sum(gcd(k, n) == 1 for k in range(1, n+1))
        test(len(p)-1 == units and p[-1] == 1, ("totient", n))
        if n <= 2:
            f = (-4, 1) if n == 1 else (0, 1)
        else:
            m = units//2
            test(p == p[::-1] and units == 2*m, ("reciprocal", n))
            f = (p[m],)
            for j in range(1, m+1):
                f = add(f, scale(p[m+j], traces[j]))
            test(len(f)-1 == m and f[-1] == 1, ("degree", n))
            test(ev(f, 0) == (-1)**m*ev(p, -1), ("norm", n))
        minimal[n] = f
        product = (1,)
        for d in minimal:
            if n % d == 0:
                for _ in range(1 if d <= 2 else 2):
                    product = mul(product, minimal[d])
        test(product == add(traces[n], (-2,)), ("trace factorisation", n))
        test(ev(f, Q(3, 2))*2**(len(f)-1) % 2 == 1, ("odd numerator", n))
        count = sturm(f, 1, Q(3, 2))
        if count:
            test(len(f) > 2, ("irrational", n))
            hits[n] = count
    rational = {n: -p[0] for n, p in minimal.items() if len(p) == 2}
    test(rational == {1: 4, 2: 0, 3: 1, 4: 2, 6: 3}, "rational traces")
    f = minimal[10]
    test(f == (5, -5, 1) and ev(f, 1) > 0 > ev(f, Q(3, 2)), "3 pi/10")
    test(min(hits) == 10 and hits[10] == 1, "first denominator")
    return {"n_inclusive": [1, 48], "rational_by_order": rational,
            "root_counts_in_gap_nonzero": hits, "order_10_polynomial": f}


def triangle():
    # c_01 = c, c_02 = c_12 = 1. Ground vertex 2 for the inverse.
    rows = {}
    for c in (Q(1, 4), Q(-1, 4)):
        lap = ((1+c, -c, -1), (-c, 1+c, -1), (-1, -1, 2))
        det = lap[0][0]*lap[1][1]-lap[0][1]**2
        check("network", 1+c > 0 and det > 0, "grounded positive definite")
        terms = []
        for i, j, k in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
            x, y = int(i == 0)-int(j == 0), int(i == 1)-int(j == 1)
            R = ((1+c)*(x*x+y*y)+2*c*x*y)/det
            for a in (i, j):
                for b in (i, j):
                    entry = lap[a][b]-Q(lap[a][k]*lap[k][b], lap[k][k])
                    check("network", R*entry == (1 if a == b else -1), (c, a, b))
            terms.append(-lap[i][j]*R)
        check("network", sum(terms) == 2, "Foster")
        check("network", (min(terms) < 0 and max(terms) > 1) if c < 0
              else all(0 < t <= 1 for t in terms), "leverage")
        rows[str(c)] = list(map(str, terms))
    return rows


def main():
    result = {"design": design(), "geometry": slices(), "cyclotomic": cyclotomic(),
              "triangle_leverages": triangle()}
    result.update(checks=dict(counts), total=sum(counts.values()))
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
