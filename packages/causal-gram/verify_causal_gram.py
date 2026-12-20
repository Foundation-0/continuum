"""Independent exact-rational tests for the signed interval construction.

The decoder sees only D, weights and an orientation bit. The reference uses
the time coordinate and Euclidean lengths in the original frame.
Run with Python 3.11+ in isolated mode. No project imports or fixture files.
"""

import json
from collections import Counter
from fractions import Fraction as F
from itertools import product


def dot(x, y):
    return sum((a * b for a, b in zip(x, y, strict=True)), F())


def eta(x, y):
    return x[0] * y[0] - dot(x[1:], y[1:])


def difference(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def matrix(xs, metric=eta):
    def squared(x, y):
        v = difference(y, x)
        return metric(v, v)

    return tuple(tuple(squared(x, y) for y in xs) for x in xs)


def moment(xs, w):
    return tuple(dot(w, column) for column in zip(*xs, strict=True))


def reduce_intervals(d, w):
    dw = tuple(dot(row, w) for row in d)
    return -dot(w, dw), tuple(tuple(a - b for b in dw) for a in dw)


def causal(interval, delta, positive):
    return interval >= 0 and (delta if positive else -delta) > 0


def direct(v):
    return v[0] > 0 and v[0] * v[0] >= dot(v[1:], v[1:])


def probe(d, a, b):
    """Choose weights from the matrix and a known future arrow with distinct rows."""
    w = [0] * len(d)
    w[b] = 1
    if d[a][b] == 0:
        k = next(i for i in range(len(d)) if d[a][i] != d[b][i])
        w[b] -= d[a][k]
        w[k] = d[a][k] - d[b][k]
    w[a] = -sum(w)
    return tuple(w)


class Mismatch(Exception):
    def __init__(self, site, want, got):
        super().__init__(f"{site} expected {want}, got {got}")
        self.site = site


def check(site, want, got):
    if want != got:
        raise Mismatch(site, want, got)


def certify(xs, w, d, tau, delta, positive, decoder=causal):
    check("weight sum", 0, sum(w))
    p = moment(xs, w)
    check("mass", 2 * eta(p, p), tau)
    for i, j in product(range(len(xs)), repeat=2):
        v = difference(xs[j], xs[i])
        check("pairing", 2 * eta(p, v), delta[i][j])
        if tau > 0:
            check("direction", direct(v), decoder(d[i][j], delta[i][j], positive))


def check_probe(xs, d, i, j):
    check("distinguishing row", True, d[i] != d[j])
    u = probe(d, i, j)
    mass, gaps = reduce_intervals(d, u)
    p = moment(xs, u)
    check("probe balance", 0, sum(u))
    check("probe mass", 2 * eta(p, p), mass)
    check("future probe", True, mass > 0 and p[0] > 0 and gaps[i][j] > 0)


def exercise(count, xs, w, d):
    tau, delta = reduce_intervals(d, w)
    positive = moment(xs, w)[0] > 0
    bit = None
    count["moments"] += 1
    if tau > 0:
        count["positive_time" if positive else "negative_time"] += 1
        for i, j in product(range(len(xs)), repeat=2):
            if direct(difference(xs[j], xs[i])):
                check_probe(xs, d, i, j)
                bit = delta[i][j] > 0
                check("arrow orientation", positive, bit)
                count["anchor_bits"] += 1
            if xs[i] == xs[j]:
                count["coincident"] += 1
            elif d[i][j] == 0:
                count["null"] += 1
            else:
                count["timelike" if d[i][j] > 0 else "spacelike"] += 1
        check("fixture has an arrow", True, bit is not None)
    # Every known arrow gave the same bit. Use it for the whole graph.
    certify(xs, w, d, tau, delta, bit)


def check_synthetic(xs, d, w):
    c = d[0][2] - d[1][2]
    p = moment(xs, w)
    check("synthetic mass", c * c, eta(p, p))


def triples(count):
    # Exhaustive ordered triples, including repetitions and both time sheets.
    grid = tuple(product(map(F, (-1, 0, 1)), repeat=2))
    for xs in product(grid, repeat=3):
        d = matrix(xs)
        exercise(count, xs, (-1, 1, 0), d)
        exercise(count, xs, (-2, 1, 1), d)
        if d[0][1] != 0:
            continue
        if d[0] == d[1]:
            collapsed = (xs[0], xs[0], xs[2])
            check("collapse", d, matrix(collapsed))
            if xs[0] != xs[1]:
                count["null_aliases"] += 1
        else:
            w = probe(d, 0, 1)
            check_synthetic(xs, d, w)
            exercise(count, xs, w, d)
            count["synthetic"] += 1


def boost(x):
    # Rational Lorentz boosts in successive spatial directions.
    y = list(x)
    for k in range(1, len(x)):
        n = k + 2
        g, h = F(n * n + 1, n * n - 1), F(2 * n, n * n - 1)
        t, u = y[0], y[k]
        y[0], y[k] = g * t + h * u, h * t + g * u
    return tuple(y)


def ambiguous_pairs(count):
    # Two transverse classes in a null plane. Keep vertices 0 and 1 fixed.
    xs = tuple((F(t), F(t), F(y)) for y in (0, 1) for t in (0, 2, 1))
    shift = (F(2, 3), F(-3, 4), F(5, 7))
    for cloud in (xs, tuple(difference(boost(x), shift) for x in xs)):
        d = matrix(cloud)
        r = difference(cloud[1], cloud[0])
        check("null anchor", True, direct(r) and d[0] == d[1])
        check("transverse separation", True, d[0][3] < 0)
        for i, j in product(range(len(cloud)), repeat=2):
            if d[i][j] < 0:
                continue
            check("nonspacelike twins", d[i], d[j])
            if i < 2 or i == j:
                continue
            for sign in (-1, 1):
                point = tuple(x + sign * u for x, u in zip(cloud[j], r, strict=True))
                trial = (*cloud[:i], point, *cloud[i + 1:])
                check("null slide", d, matrix(trial))
                check("fixed anchor", cloud[:2], trial[:2])
                check("slide direction", sign > 0, direct(difference(trial[i], trial[j])))
            count["ambiguous_pairs"] += 1


def reverse_time(xs):
    return tuple((-x[0], *x[1:]) for x in xs)


def frames(count):
    for dim in (1, 2, 3, 5):
        points = ((0, 0), (1, 1), (2, 0), (0, 1), (0, 0), (-1, 1))
        xs = tuple(tuple(map(F, (*p, *([0] * (dim - 1))))) for p in points)
        # Span the remaining spatial axes with nonzero signed weights.
        xs += tuple((F(1, 5), *(F(k + 1, k + 2) if j == k else F() for j in range(dim)))
                    for k in range(1, dim))
        tail = tuple(F((-1) ** k, 2 * k + 1) for k in range(1, dim))
        w = (F(-2, 3) - sum(tail), F(-1, 3), F(4, 3), F(), F(), F(-1, 3), *tail)
        d = matrix(xs)
        check("timelike frame", True, reduce_intervals(d, w)[0] > 0)
        shift = tuple(F(k - 3, k + 2) for k in range(dim + 1))
        ys = tuple(difference(boost(x), shift) for x in xs)
        check("boost and translation", d, matrix(ys))
        check("time orientation", True, moment(ys, w)[0] > 0)
        zs = reverse_time(ys)
        check("time reversal", d, matrix(zs))
        check("reversed orientation", True, moment(zs, w)[0] < 0)
        for cloud in (xs, ys, zs):
            exercise(count, cloud, w, d)
            exercise(count, cloud, tuple(-v for v in w), d)
        perm = tuple((i + 3) % len(xs) for i in range(len(xs)))
        permuted = tuple(ys[i] for i in perm)
        dp = tuple(tuple(d[i][j] for j in perm) for i in perm)
        check("permutation", dp, matrix(permuted))
        exercise(count, permuted, tuple(w[i] for i in perm), dp)


def mutations():
    killed = {}

    def reject(name, site, test):
        try:
            test()
        except Mismatch as exc:
            if exc.site != site:
                raise
            killed[name] = site
        else:
            raise RuntimeError(f"surviving mutation {name}")

    # All three intervals are nonpositive, but the signed moment is timelike.
    xs = tuple(tuple(map(F, p)) for p in ((0, 0, 0), (1, 1, 0), (0, 1, 2)))
    d = matrix(xs)
    w = probe(d, 0, 1)
    tau, delta = reduce_intervals(d, w)
    check_synthetic(xs, d, w)
    check("synthetic timelike", True, tau > 0)
    certify(xs, w, d, tau, delta, True)

    reject("euclidean", "signature", lambda: check("signature", d, matrix(xs, dot)))
    shifted = tuple((t + x, x, y) for t, x, y in xs)
    reject("shear", "boost and translation",
           lambda: check("boost and translation", d, matrix(shifted)))
    unbalanced = (0, *w[1:])
    reject("unbalanced", "weight sum",
           lambda: certify(xs, unbalanced, d, *reduce_intervals(d, unbalanced), True))
    reject("missing_factor_two", "mass", lambda: certify(xs, w, d, tau * F(1, 2), delta, True))
    transposed = tuple(zip(*delta, strict=True))
    reject("delta_reversed", "pairing", lambda: certify(xs, w, d, tau, transposed, True))
    wrong = (w[0] + 2 * w[2], w[1], -w[2])
    reject("synthetic_sign", "synthetic mass", lambda: check_synthetic(xs, d, wrong))

    reflected = reverse_time(xs)
    certify(reflected, w, d, tau, delta, False)
    reject("ignored_time_reversal", "direction",
           lambda: certify(reflected, w, d, tau, delta, True))
    reject("reversed_arrow", "direction",
           lambda: certify(xs, w, d, tau, delta, delta[1][0] > 0))
    for name, decoder in (
        ("null_excluded", lambda q, z, bit: q > 0 and (z if bit else -z) > 0),
        ("coincidence_included", lambda q, z, bit: q >= 0 and (z if bit else -z) >= 0),
        ("spacelike_included", lambda q, z, bit: (z if bit else -z) > 0),
    ):
        reject(name, "direction", lambda: certify(xs, w, d, tau, delta, True, decoder))

    # Forcing the decoder past the timelike gate loses a genuine null edge.
    mass, bad_delta = reduce_intervals(d, (-1, 1, 0))
    check("null mass", 0, mass)
    v = difference(xs[1], xs[0])
    reject("null_anchor", "direction",
           lambda: check("direction", direct(v), causal(d[0][1], bad_delta[0][1], True)))
    reject("collapse_unequal_rows", "collapse",
           lambda: check("collapse", d, matrix((xs[0], xs[0], xs[2]))))
    null_line = matrix(xs[:2])
    check("null alias", null_line, matrix((xs[0], xs[0])))
    reject("equal_rows_imply_identical", "identity",
           lambda: check("identity", xs[0] == xs[1], null_line[0] == null_line[1]))

    # Two points on a null line fix a known arrow, but not a third point's order.
    near, far = (tuple((F(t), F(t)) for t in (0, 2, k)) for k in (1, 3))
    check("same intervals", matrix(near), matrix(far))
    for cloud in (near, far):
        check("known arrow", True, direct(difference(cloud[1], cloud[0])))
    reject("arrow_alone", "third point order",
           lambda: check("third point order", direct(difference(near[1], near[2])),
                         direct(difference(far[1], far[2]))))
    perturbed = (*near[:2], (F(2), F(1)))
    reject("timelike_slide", "null slide",
           lambda: check("null slide", matrix(near), matrix(perturbed)))
    return killed


def main():
    count = Counter()
    triples(count)
    frames(count)
    ambiguous_pairs(count)
    for kind in ("positive_time", "negative_time", "timelike", "spacelike", "null",
                 "coincident", "synthetic", "null_aliases", "anchor_bits", "ambiguous_pairs"):
        check(f"coverage {kind}", True, count[kind] > 0)
    print(json.dumps({"R4": count, "R5": mutations(), "result": "PASS"}, sort_keys=True))


if __name__ == "__main__":
    main()
