"""Independent exact verifier for the Kirchhoff, Schur and Foster study (int / Fraction only, no floats, no assert)."""
import sys
from fractions import Fraction as F
from itertools import combinations

CHECKS = [0]


def check(ok, label):
    CHECKS[0] += 1
    if not ok:
        sys.stdout.write("FAIL " + label + "\n")
        sys.exit(1)


def bareiss(a):
    """Fraction-free determinant over int."""
    a = [list(r) for r in a]
    n, sign, prev = len(a), 1, 1
    for k in range(n - 1):
        if a[k][k] == 0:
            p = next((i for i in range(k + 1, n) if a[i][k] != 0), None)
            if p is None:
                return 0
            a[k], a[p], sign = a[p], a[k], -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                q, r = divmod(a[i][j] * a[k][k] - a[i][k] * a[k][j], prev)
                check(r == 0, "bareiss exact division")
                a[i][j] = q
        prev = a[k][k]
    return sign * a[-1][-1] if n else 1


def inverse(a):
    n = len(a)
    m = [[F(x) for x in r] + [F(int(i == j)) for j in range(n)] for i, r in enumerate(a)]
    for k in range(n):
        p = next(i for i in range(k, n) if m[i][k] != 0)
        m[k], m[p] = m[p], m[k]
        c = m[k][k]
        m[k] = [x / c for x in m[k]]
        for i in range(n):
            if i != k and m[i][k] != 0:
                f = m[i][k]
                m[i] = [x - f * y for x, y in zip(m[i], m[k])]
    return [r[n:] for r in m]


def lap(n, edges):
    a = [[0] * n for _ in range(n)]
    for u, v, w in edges:
        a[u][u] += w
        a[v][v] += w
        a[u][v] -= w
        a[v][u] -= w
    return a


def reduced(a, d):
    return [[x for j, x in enumerate(r) if j != d] for i, r in enumerate(a) if i != d]


def vec(n, u, v):
    """Incidence row of edge (u, v) with the last vertex grounded."""
    x = [0] * n
    x[u] += 1
    x[v] -= 1
    return x[:n - 1]


def bil(x, g, y):
    return sum((x[i] * g[i][j] * y[j] for i in range(len(x)) if x[i]
                for j in range(len(y)) if y[j]), F(0))


def kron(a, k):
    """Eliminate the first k vertices."""
    n = len(a)
    g = inverse([r[:k] for r in a[:k]])
    return [[a[i][j] - sum((a[i][p] * g[p][q] * a[q][j] for p in range(k) for q in range(k)), F(0))
             for j in range(k, n)] for i in range(k, n)]


def fdet(a):
    a = [[F(x) for x in r] for r in a]
    n, d = len(a), F(1)
    for k in range(n):
        p = next((i for i in range(k, n) if a[i][k] != 0), None)
        if p is None:
            return F(0)
        if p != k:
            a[k], a[p], d = a[p], a[k], -d
        d *= a[k][k]
        for i in range(k + 1, n):
            f = a[i][k] / a[k][k]
            a[i] = [x - f * y for x, y in zip(a[i], a[k])]
    return d


def analyse(name, n, edges, trees=None):
    """All cofactors, Kron, Foster, Sherman-Morrison, Rayleigh for one graph."""
    a = lap(n, edges)
    tau = bareiss(reduced(a, n - 1))
    check(tau > 0, name + " connected")
    check(all(bareiss(reduced(a, d)) == tau for d in range(n)), name + " cofactors agree")
    if trees is not None:
        check(tau == trees, name + " tree count")
    g = inverse(reduced(a, n - 1))
    res = [bil(vec(n, u, v), g, vec(n, u, v)) for u, v, _ in edges]
    fsum = sum((w * r for (_, _, w), r in zip(edges, res)), F(0))
    check(fsum == n - 1, name + " Foster")
    for k in sorted({1, n // 2, n - 2} - {0}):
        if k > n - 2:
            continue
        s = kron(a, k)
        m = len(s)
        check(all(sum(r, F(0)) == 0 for r in s), name + " Kron row sums")
        check(all(s[i][j] == s[j][i] for i in range(m) for j in range(m)), name + " Kron symmetry")
        check(all(s[i][j] <= 0 for i in range(m) for j in range(m) if i != j), name + " Kron Laplacian")
        akk = bareiss([r[:k] for r in a[:k]])
        check(akk * fdet(reduced(s, m - 1)) == tau, name + " Schur determinant")
        h = inverse(reduced(s, m - 1))
        check(all(bil(vec(m, i, j), h, vec(m, i, j)) == bil(vec(n, k + i, k + j), g, vec(n, k + i, k + j))
                  for i, j in combinations(range(m), 2)), name + " Kron keeps R_eff")
    strict = 0
    probes = [(u, v) for u, v in combinations(range(n), 2)][:3] + [(0, n - 1)]
    for p, q in probes:
        v = vec(n, p, q)
        gv = [sum((g[i][j] * v[j] for j in range(n - 1)), F(0)) for i in range(n - 1)]
        rho = sum((x * y for x, y in zip(v, gv)), F(0))
        for dw in (1, 3):
            g2 = inverse(reduced(lap(n, edges + [(p, q, dw)]), n - 1))
            for (x, y, _), old in zip(edges, res):
                u = vec(n, x, y)
                c = sum((s * t for s, t in zip(u, gv)), F(0))
                new = bil(u, g2, u)
                check(new == old - dw * c * c / (1 + dw * rho), name + " Sherman-Morrison")
                check(new <= old and (new < old) == (c != 0), name + " Rayleigh")
                strict += new < old
    rs = sorted(set(res))
    shown = ",".join(str(r) for r in rs) if len(rs) <= 3 else "%d values" % len(rs)
    print("%-14s n=%-2d m=%-2d trees=%-12d Foster=%-3s R_eff={%s} strict_drops=%d"
          % (name, n, len(edges), tau, fsum, shown, strict))
    return res


def unit(pairs):
    return [(u, v, 1) for u, v in pairs]


def complete(n):
    return unit(combinations(range(n), 2))


def dodecahedron():
    e = []
    for i in range(5):
        j = (i + 1) % 5
        e += [(i, j), (i, 5 + i), (5 + i, 10 + i), (5 + j, 10 + i), (10 + i, 15 + i), (15 + i, 15 + j)]
    return unit(e)


def icosahedron():
    e = []
    for i in range(5):
        j = (i + 1) % 5
        e += [(10, i), (11, 5 + i), (i, j), (5 + i, 5 + j), (i, 5 + i), (i, 5 + j)]
    return unit(e)


def lucas(k):
    a, b = 2, 1
    for _ in range(k):
        a, b = b, a + b
    return a


def main():
    print("Kirchhoff, Schur and Foster exact verifier: int and Fraction only")
    print("== complete graphs ==")
    for n in range(2, 9):
        r = analyse("K_%d" % n, n, complete(n), n ** (n - 2))
        check(set(r) == {F(2, n)}, "K_n resistance")
    print("== complete bipartite graphs ==")
    for a in range(1, 6):
        for b in range(1, 6):
            r = analyse("K_%d,%d" % (a, b), a + b, unit((i, a + j) for i in range(a) for j in range(b)),
                        a ** (b - 1) * b ** (a - 1))
            check(set(r) == {F(a + b - 1, a * b)}, "K_a,b resistance")
    print("== wheels ==")
    t = [1, 3]
    for n in range(3, 11):
        while len(t) < n:
            t.append(3 * t[-1] - t[-2])
        want = lucas(2 * n) - 2
        check(want == 3 * t[n - 1] - 2 * t[n - 2] - 2, "wheel tridiagonal form")
        analyse("W_%d" % n, n + 1, unit([(i, (i + 1) % n) for i in range(n)] + [(i, n) for i in range(n)]), want)
    print("== Platonic solids ==")
    cube = unit((x, x | b) for x in range(8) for b in (1, 2, 4) if not x & b)
    octa = unit((i, j) for i, j in combinations(range(6), 2) if i + j != 5)
    for name, n, e, tau, res in (
            ("Tetrahedron", 4, complete(4), 16, F(1, 2)), ("Cube", 8, cube, 384, F(7, 12)),
            ("Octahedron", 6, octa, 384, F(5, 12)), ("Dodecahedron", 20, dodecahedron(), 5184000, F(19, 30)),
            ("Icosahedron", 12, icosahedron(), 5184000, F(11, 30))):
        r = analyse(name, n, e, tau)
        check(set(r) == {res}, name + " resistance")
    print("== weighted pseudo-random integer graphs ==")
    state = 272
    for idx in range(12):
        n = 4 + idx % 5
        e = []
        for v in range(1, n):
            state = (state * 1103515245 + 12345) % 2 ** 31
            e.append(((state >> 8) % v, v, 1 + (state >> 16) % 9))
        for u, v in combinations(range(n), 2):
            state = (state * 1103515245 + 12345) % 2 ** 31
            if (state >> 12) % 2:
                e.append((u, v, 1 + (state >> 16) % 9))
        analyse("rand_%d" % idx, n, e)
    print("ALL PASS checks=%d" % CHECKS[0])


main()
