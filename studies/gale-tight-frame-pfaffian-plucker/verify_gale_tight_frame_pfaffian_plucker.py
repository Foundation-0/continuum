"""Emit the sorted exact certificate on stdout. All indices start at zero."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import json

checks = {}


def check(name, condition):
    if not condition:
        raise ValueError(name)
    checks[name] = checks.get(name, 0) + 1


def transpose(a):
    return list(zip(*a))


def mul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in transpose(b)] for row in a]


def parity(p):
    return (-1)**sum(i > j for i, j in combinations(p, 2))


def det(a):
    total = 0
    for p in permutations(range(len(a))):
        term = parity(p)
        for i, j in enumerate(p):
            term *= a[i][j]
        total += term
    return total


def exterior(a):
    return {s: det([[row[i] for i in s] for row in a])
            for s in combinations(range(len(a[0])), len(a))}


def gale(d, seed):
    # Scale the identity block and append two rational columns.
    n = d+2
    scale = Q(seed+1, 3)
    rows = [[Q((i*7+seed*3) % 9-4, i+1), Q((i*i+seed) % 7-3, seed+1)]
            for i in range(d)]
    if seed == 0:
        rows[0] = [Q(0), Q(0)]
    if seed == 1:
        rows[1] = rows[0]
    a = [[scale*int(i == j) for j in range(d)] + [-scale*x for x in rows[i]]
         for i in range(d)]
    g = rows + [[1, 0], [0, 1]]
    check("kernel", mul(a, g) == [[0, 0]]*d)
    p, q = exterior(a), exterior(transpose(g))
    for (i, j), v in q.items():
        comp = tuple(k for k in range(n) if k not in (i, j))
        check("hodge", p[comp] == scale**d * (-1)**(i+j+1) * v)
    check("cauchy_binet", det(mul(a, transpose(a))) ==
          scale**(2*d)*det(mul(transpose(g), g)))
    order = sorted(range(n), key=lambda i: (not g[i][0],
                   Q(g[i][1], g[i][0]) if g[i][0] else 0))
    signs = [1 if (g[i][0] or g[i][1]) >= 0 else -1 for i in order]
    sorted_g = [[s*x for x in g[i]] for i, s in zip(order, signs)]
    check("planar_order", min(exterior(transpose(sorted_g)).values()) >= 0)
    b = [[row[i]*signs[k]*(-1)**k for k, i in enumerate(order)] for row in a]
    orientation = parity(order)*(-1)**(signs.count(-1)+n*(n-1)//2+1)
    b[0] = [orientation*x for x in b[0]]
    check("signed_order", min(exterior(b).values()) >= 0)
    frame(a)


def frame(v):
    d = len(v)
    f, g = mul(v, transpose(v)), mul(transpose(v), v)

    def trace(a):
        return sum(row[i] for i, row in enumerate(a))

    t = trace(f)
    gap = d*trace(mul(f, f))-t*t
    r = [d*x-t*(i == j) for i, row in enumerate(f) for j, x in enumerate(row)]
    check("gram_trace", t == trace(g) and gap == d*trace(mul(g, g))-t*t)
    check("sos", d*gap == sum(x*x for x in r) and gap >= 0)
    check("tight_iff", (gap == 0) == (not any(r)))
    return gap


def pf(a):
    if not a:
        return 1
    return sum((-1)**(j+1)*a[0][j]*pf([[x for k, x in enumerate(row[1:], 1) if k != j]
               for i, row in enumerate(a[1:], 1) if i != j])
               for j in range(1, len(a)))


def quad(a, b, c, d, e, f):
    return a*f-b*e+c*d


def test_skew():
    for n in (2, 4, 6):
        for seed in range(8):
            a = [[0]*n for _ in range(n)]
            for i, j in combinations(range(n), 2):
                a[i][j] = Q(i+j+1+seed*(i*j-3), seed+1)
                a[j][i] = -a[i][j]
            check(f"pf{n}", det(a) == pf(a)**2)
            if n == 4:
                check("closed_pf", pf(a) == quad(*(a[i][j] for i, j in combinations(range(n), 2))))


def plucker(k, n):
    for seed in range(5):
        a = [[Q((i+seed+1)**r, i+1) for i in range(n)] for r in range(k)]
        p = exterior(a)
        check("full_rank", all(p.values()))
        for core in combinations(range(n), k-2):
            for four in combinations([i for i in range(n) if i not in core], 4):
                vals = [p[tuple(sorted(core+pair))] for pair in combinations(four, 2)]
                check(f"gr{k}{n}", quad(*vals) == 0)
                check("wrong_sign_detected", quad(*vals)+2*vals[1]*vals[4] != 0)


def main():
    for d in range(2, 6):
        for seed in range(8):
            gale(d, seed)
    check("tight", frame([[Q(3, 5), Q(4, 5)], [-Q(4, 5), Q(3, 5)]]) == 0)
    check("strict", frame([[1, 0], [0, 2]]) == 9)
    check("singular", frame([[1, 0], [0, 0]]) == 1)
    test_skew()
    plucker(2, 4)
    plucker(4, 7)
    check("obstruction", quad(1, 0, 0, 0, 0, 1) == 1)
    for signs in product((-1, 1), repeat=3):
        possible = any(sum(x*y for x, y in zip(signs, weights)) == 0
                       for weights in product((1, 2), repeat=3))
        check("exclude", possible == (len(set(signs)) == 2))
    print(json.dumps(dict(checks=sum(checks.values()), counts=checks, failures=0,
                          strict_gap=9, obstruction=[1, 0, 0, 0, 0, 1]),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
