#!/usr/bin/env python3
"""Exact Schur traces, marked restrictions and grounded network controls.

Edges are (vertex, vertex, conductance). Vertex zero is ground.
All computations use integers and fractions.
"""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

ZERO, ONE = Q(0), Q(1)


def check(ok, label):
    if not ok:
        raise ValueError(label)


def table(m, n, f):
    return [[Q(f(i, j)) for j in range(n)] for i in range(m)]


def eye(n):
    return table(n, n, lambda i, j: int(i == j))


def tr(a):
    return [list(row) for row in zip(*a, strict=True)]


def dot(x, y):
    return sum((s * t for s, t in zip(x, y, strict=True)), ZERO)


def mv(a, x):
    return [dot(row, x) for row in a]


def quad(a, x):
    return dot(x, mv(a, x))


def mul(a, b):
    cols = tr(b)
    return [[dot(row, col) for col in cols] for row in a]


def block(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def sub(a, b):
    return [[x - y for x, y in zip(u, v, strict=True)] for u, v in zip(a, b, strict=True)]


def scale(a, c):
    return [[x * c for x in row] for row in a]


def inverse(a):
    n = len(a)
    b = [row + unit for row, unit in zip(a, eye(n), strict=True)]
    for j in range(n):
        p = next((i for i in range(j, n) if b[i][j]), None)
        check(p is not None, "singular inverse")
        b[p], b[j] = b[j], b[p]
        b[j] = [x / b[j][j] for x in b[j]]
        for i in range(n):
            if i != j and b[i][j]:
                b[i] = [x - b[i][j] * y for x, y in zip(b[i], b[j], strict=True)]
    return [row[n:] for row in b]


def det(a):
    b = [row[:] for row in a]
    d = ONE
    for j in range(len(b)):
        p = next((i for i in range(j, len(b)) if b[i][j]), None)
        if p is None:
            return ZERO
        if p != j:
            b[p], b[j] = b[j], b[p]
            d = -d
        d *= b[j][j]
        for i in range(j + 1, len(b)):
            if b[i][j]:
                c = b[i][j] / b[j][j]
                b[i] = [x - c * y for x, y in zip(b[i], b[j], strict=True)]
    return d


def inertia(a):
    """Symmetric congruences. A hollow block needs a hyperbolic pair pivot."""
    check(a == tr(a), "nonsymmetric inertia input")
    plus = minus = 0
    while a:
        ids = range(len(a))
        p = next((i for i in ids if a[i][i]), None)
        if p is not None:
            d = a[p][p]
            plus += int(d > 0)
            minus += int(d < 0)
            rest = [i for i in ids if i != p]
            a = [[a[i][j] - a[i][p] * a[p][j] / d for j in rest] for i in rest]
        else:
            pair = next(((i, j) for i, j in combinations(ids, 2) if a[i][j]), None)
            if pair is None:
                break
            p, q = pair
            plus += 1
            minus += 1
            rest = [i for i in ids if i not in pair]
            a = [
                [a[i][j] - (a[i][p] * a[q][j] + a[i][q] * a[p][j]) / a[p][q] for j in rest]
                for i in rest
            ]
    return plus, minus, len(a)


def border(g, v, h):
    return [row + [x] for row, x in zip(g, v, strict=True)] + [v + [h]]


def subsets(n):
    for size in range(1, n + 1):
        yield from combinations(range(n), size)


def schur(a, keep):
    hidden = [i for i in range(len(a)) if i not in keep]
    d = block(a, hidden, hidden)
    b = block(a, keep, hidden)
    s = block(a, keep, keep)
    if hidden and keep:
        s = sub(s, mul(mul(b, inverse(d)), tr(b)))
    return s


def laplacian(n, edges):
    a = table(n, n, lambda i, j: 0)
    for u, v, c in edges:
        check(c > 0 and 0 <= u < n and 0 <= v < n and u != v, "bad edge")
        for i, j in ((u, v), (v, u)):
            a[i][i] += c
            a[i][j] -= c
    return a


def shortest(n, edges):
    cap = ONE + sum(ONE / c for _, _, c in edges)
    d = table(n, n, lambda i, j: 0 if i == j else cap)
    for i, j, c in edges:
        d[i][j] = d[j][i] = min(d[i][j], ONE / c)
    for k, i, j in product(range(n), repeat=3):
        d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    check(max(map(max, d)) < cap, "disconnected")
    return d


def anchored(d):
    n = len(d) - 1
    return table(n, n, lambda i, j: (d[0][i + 1] + d[0][j + 1] - d[i + 1][j + 1]) / 2)


def forest_data(n, edges):
    """Enumerate without determinants. Aggregate equal floating components."""
    tau = ZERO
    deg = [ZERO] * n
    cuts = {}
    for size in (n - 1, n - 2):
        for forest in combinations(edges, size):
            labels = list(range(n))
            for i, j, _ in forest:
                if labels[i] == labels[j]:
                    break
                labels = [labels[i] if x == labels[j] else x for x in labels]
            else:
                w = prod((c for _, _, c in forest), start=ONE)
                if size == n - 1:
                    tau += w
                    for i, j, _ in forest:
                        deg[i] += w
                        deg[j] += w
                else:
                    s = tuple(i - 1 for i in range(1, n) if labels[i] != labels[0])
                    cuts[s] = cuts.get(s, ZERO) + w
    check(tau > 0, "no tree")
    return tau, [x / tau for x in deg[1:]], {s: w / tau for s, w in cuts.items()}


def tree_check(n, edges, g):
    # Compute root paths without G, then intersect edge lists to get LCA depths.
    paths = {0: {}}
    while len(paths) < n:
        old = len(paths)
        for a, b, c in edges:
            for u, v in ((a, b), (b, a)):
                if u in paths and v not in paths:
                    paths[v] = {**paths[u], v: ONE / c}
        check(old < len(paths), "missing path")
    lca = table(
        n - 1,
        n - 1,
        lambda i, j: sum((r for u, r in paths[i + 1].items() if u in paths[j + 1]), ZERO),
    )
    check(g == lca, "LCA Gram")


def geometry(name, edges, l, g, tree):
    n = len(l)
    d = shortest(n, edges)
    j = table(n, n, lambda a, b: Q(1, n))
    lp = sub(inverse(sub(l, scale(j, -1))), j)
    check(mul(mul(l, lp), l) == l, name + " pseudoinverse")
    r = table(n, n, lambda a, b: lp[a][a] + lp[b][b] - 2 * lp[a][b])
    check(anchored(r) == g, name + " resistance polarization")
    # P is the projection onto circulations in the resistance inner product.
    b = table(len(edges), n - 1, lambda e, i: int(edges[e][0] == i + 1) - int(edges[e][1] == i + 1))
    wb = [[c * z for z in row] for row, (_, _, c) in zip(b, edges, strict=True)]
    p = sub(eye(len(edges)), mul(mul(wb, g), tr(b)))
    rp = [[z / c for z in row] for row, (_, _, c) in zip(p, edges, strict=True)]
    check(
        mul(p, p) == p and rp == tr(rp) and inertia(rp) == (len(edges) - n + 1, 0, n - 1),
        name + " cycle projection",
    )
    for e, (i, j, c) in enumerate(edges):
        check(rp[e][e] == ONE / c - r[i][j], name + " edge excess")
    # Follow a shortest path by strictly decreasing the remaining length.
    # Its circulation component accounts for the full resistance gap.
    for source, target in combinations(range(n), 2):
        flow = [ZERO] * len(edges)
        u = source
        while u != target:
            for e, (a, z, c) in enumerate(edges):
                if u not in (a, z):
                    continue
                v = z if a == u else a
                if d[u][target] == ONE / c + d[v][target]:
                    flow[e] = ONE if a == u else -ONE
                    u = v
                    break
            else:
                raise ValueError(name + " shortest path")
        demand = [int(i == source) - int(i == target) for i in range(1, n)]
        circulation = mv(p, flow)
        check(
            mv(tr(b), flow) == demand and mv(tr(b), circulation) == [0] * (n - 1),
            name + " divergence",
        )
        gap = sum(t * t / c for t, (_, _, c) in zip(circulation, edges, strict=True))
        check(
            quad(g, demand) == r[source][target] and gap == d[source][target] - r[source][target],
            name + " path excess",
        )
    x = sub(d, r)
    ix = inertia(x)
    check(all(z >= 0 for row in x for z in row), name + " Rayleigh")
    check((ix == (0, 0, n)) == tree, name + " tree iff no excess")
    if tree:
        tree_check(n, edges, g)
    else:
        check(min(ix[:2]) > 0, name + " hollow discrepancy")
    d2 = [[z * z for z in row] for row in d]
    c = anchored(d2)
    check(sub(c, g) == anchored(sub(d2, r)), name + " split")
    if name == "tripod":
        ones = [ONE] * 3
        check(
            g == eye(3)
            and d == r
            and quad(c, ones) == -3
            and det(c) == -4
            and inertia(c) == (2, 1, 0),
            "tripod sign",
        )
        check(
            det(border(r, [ONE] * 4, ZERO)) == 8 and det(border(d2, [ONE] * 4, ZERO)) == -32,
            "Cayley-Menger",
        )
        check(schur(c, (1, 2)) == [[0, -2], [-2, 0]], "indefinite Schur pivot")
    if name == "square":
        check(
            inertia(anchored(d)) == (2, 0, 1) and quad(c, [1, -1, 1]) == -4,
            "square singularity and negative direction",
        )
    if name in ("square", "triangle"):
        check(x == scale(d2, Q(1, n)), name + " arc excess")
    if name == "binary":
        for a, b in product(range(4), repeat=2):
            depth = sum((a - b) % (2**k) == 0 for k in (1, 2))
            check(g[2 + a][2 + b] == depth, "truncated 2-adic valuation")
    if name == "K23":
        check(inertia(anchored(d))[1] > 0, "path itself may fail negative type")
    if name in ("triangle", "K4"):
        check(inertia(c) == (n - 1, 0, 0), "simplex control")
    if name in ("tripod", "triangle", "square", "K4", "K23", "binary", "ladder"):
        print(name, "In(D-R), In(P(D)), In(P(D^2))", ix, inertia(anchored(d)), inertia(c))


def test_trace(name, l, k, g, t):
    n = len(g)
    m = len(t)
    ids = range(n)
    h = [i for i in ids if i not in t]
    gtt = block(g, t, t)
    s = schur(k, t)
    j = [0] + [a + 1 for a in t]
    ungrounded = schur(l, j)
    check(
        all(sum(row) == 0 for row in ungrounded) and [row[1:] for row in ungrounded[1:]] == s,
        name + " grounding order",
    )
    check(s == inverse(gtt) and mul(s, gtt) == mul(gtt, s) == eye(m), name + " inverse")
    check(
        inertia(s) == (m, 0, 0)
        and all(sum(row) >= 0 for row in s)
        and all(s[i][j] <= 0 for i, j in combinations(range(m), 2)),
        name + " DtN",
    )
    ext = mul(block(g, ids, t), s)
    check(
        block(ext, t, range(m)) == eye(m) and mul(tr(ext), mul(k, ext)) == s,
        name + " extension isometric",
    )
    d = block(k, h, h)
    if h:
        check(
            inertia(d) == (len(h), 0, 0)
            and block(ext, h, range(m)) == scale(mul(inverse(d), block(k, h, t)), -1),
            name + " harmonic",
        )
        check(schur(schur(k, list(t) + [h[0]]), range(m)) == s, name + " trace tower")
    v = [Q((-1) ** i * (a + 1), i + 1) for i, a in enumerate(t)]
    u = mv(ext, v)
    e = quad(s, v)
    check(quad(k, u) == e and all(mv(k, u)[a] == 0 for a in h), name + " minimum")
    perturbation = [Q(i + 1, 3) if i in h else ZERO for i in ids]
    perturbed = [x + y for x, y in zip(u, perturbation, strict=True)]
    check(
        quad(k, perturbed) - e == quad(d, [perturbation[i] for i in h])
        and (quad(k, perturbed) > e) == bool(h),
        name + " strict loss",
    )
    for slack in (-e / 2, ZERO, Q(2, 3)):
        aug = border(gtt, v, e + slack)
        check(
            inertia(aug) == (m + int(slack > 0), int(slack < 0), int(slack == 0))
            and det(aug) == det(gtt) * slack,
            name + " budget",
        )
        budget = e + slack
        outer = mul(tr([v]), [v])
        residual = sub(gtt, scale(outer, ONE / budget))
        check(
            det(residual) * budget == det(gtt) * slack
            and (inertia(residual)[1] == 0) == (slack >= 0),
            name + " second pivot",
        )
        for i, j in combinations(range(m), 2):
            distance = gtt[i][i] + gtt[j][j] - 2 * gtt[i][j]
            q = residual[i][i] + residual[j][j] - 2 * residual[i][j]
            delta = v[i] - v[j]
            check(q == distance - delta**2 / budget, name + " rigidity gain")
            for shift in (-delta / budget, ONE):
                check(
                    distance + 2 * shift * delta + shift * shift * budget
                    == q + budget * (shift + delta / budget) ** 2,
                    name + " translation minimum",
                )
    coeff = mv(s, v)
    check(mv(border(gtt, v, e), coeff + [-ONE]) == [ZERO] * (m + 1), name + " null relation")
    # Hilbert target Y in (Q^n,K): its pairings with columns G_t are its tap values.
    check(mv(block(g, t, ids), mv(k, perturbed)) == v, name + " Riesz")
    if name == "square" and t == (0, 2):
        check(
            s == [[Q(3, 2), Q(-1, 2)], [Q(-1, 2), Q(3, 2)]] and u[1] == Q(-1, 4) and e == Q(51, 8),
            "square sample",
        )
        dets = [det(border(gtt, v, e + b)) for b in (-1, 0, 1)]
        check(dets == [Q(-1, 2), 0, Q(1, 2)], "square border signs")
        print("square taps 1,3: v=1,-3/2  u2=", u[1], "E=", e, "dets", *dets)
    return s, h, d


def run_graph(name, n, raw):
    edges = [(i, j, Q(c)) for i, j, c in raw]
    l = laplacian(n, edges)
    ids = range(n - 1)
    k = [row[1:] for row in l[1:]]
    check(inertia(l) == (n - 1, 0, 1) and inertia(k) == (n - 1, 0, 0), name + " SPD")
    g = inverse(k)
    check(inertia(g) == (n - 1, 0, 0), name + " Green inertia")
    tree = len(edges) == n - 1
    geometry(name, edges, l, g, tree)
    tau, deg, bands = forest_data(n, edges)
    total = sum(bands.values(), ZERO)
    diag = [g[i][i] for i in ids]
    q = mv(k, diag)
    check(tau == det(k) and q == [2 - z for z in deg], name + " tree degrees")
    check(
        table(n - 1, n - 1, lambda i, j: sum(w for a, w in bands.items() if i in a and j in a))
        == g,
        name + " forest Gram",
    )
    fine = quad(k, diag)
    simple_tree = len({tuple(sorted((i, j))) for i, j, _ in edges}) == n - 1
    check((fine == total) == simple_tree, name + " forest equality")
    check(schur(l, [0]) == [[0]] and schur(k, []) == [], name + " empty boundary")
    if name in ("triangle", "square", "K4", "binary", "parallel", "branch"):
        print(name, "tau, forest/tau, E, normalized slack", tau, total, fine, 1 - fine / total)
    # All restrictions use the same indicator presentation and mark.
    fits = {(): (ZERO, [ZERO] * (n - 1))}
    for taps in subsets(n - 1):
        s, hidden, d = test_trace(name, l, k, g, taps)
        v = [diag[i] for i in taps]
        w = mv(s, v)
        e = dot(w, v)
        lifted = [ZERO] * (n - 1)
        for i, coef in zip(taps, w, strict=True):
            lifted[i] = coef
        fits[taps] = (e, lifted)
        for size in range(len(taps)):
            for coarse in combinations(taps, size):
                small, coeff = fits[coarse]
                delta = [a - b for a, b in zip(lifted, coeff, strict=True)]
                check(
                    (total - small) - (total - e) == e - small == quad(g, delta) >= 0,
                    name + " nested Gram loss",
                )
        loss = quad(inverse(d), [q[i] for i in hidden])
        check(fine - e == loss >= 0, name + " degree loss")
        # Squared error of the fitted mark on the floating components.
        residual = sum(
            weight * (1 - sum(w[j] for j, i in enumerate(taps) if i in a)) ** 2
            for a, weight in bands.items()
        )
        check(
            total - e == residual
            and (residual == 0) == (simple_tree and all(deg[i] == 2 for i in hidden)),
            name + " exact saturation",
        )
        check((loss == 0) == all(deg[i] == 2 for i in hidden), name + " hidden test")
        gt = block(g, taps, taps)
        transverse = sub(gt, scale(mul(tr([v]), [v]), ONE / total))
        check(
            det(transverse) == det(gt) * residual / total
            and inertia(transverse) == (len(taps) - int(residual == 0), 0, int(residual == 0)),
            name + " height determinant",
        )
        if name == "branch" and taps == (1, 2, 3):
            check(e == 3 and loss == 1 and q == [-2, 1, 1, 1], "hidden fork loss")
        if name == "K4":
            check(total == Q(15, 16) and fine == Q(3, 4), "K4 forest")
    return 2 ** (n - 1) - 1


def unit(pairs):
    return [(i, j, ONE) for i, j in pairs]


def cycle(n):
    return unit((i, (i + 1) % n) for i in range(n))


def grid(rows, cols, a, b):
    return [(i, i + cols, a) for i in range((rows - 1) * cols)] + [
        (i, i + 1, b) for i in range(rows * cols) if (i + 1) % cols
    ]


def graph_suite():
    named = [
        ("chain", 5, [(0, 1, 2), (1, 2, Q(3, 2)), (2, 3, Q(2, 3)), (3, 4, 5)]),
        ("tripod", 4, unit([(0, 1), (0, 2), (0, 3)])),
        ("branch", 5, unit([(0, 1), (1, 2), (1, 3), (1, 4)])),
        ("binary", 7, unit([(0, 1), (0, 2), (1, 3), (1, 5), (2, 4), (2, 6)])),
        ("weighted tree", 6, [(0, 1, 2), (1, 2, 3), (1, 3, 4), (3, 4, Q(2, 5)), (3, 5, 7)]),
        ("triangle", 3, cycle(3)),
        ("square", 4, cycle(4)),
        ("pentagon", 5, cycle(5)),
        ("K4", 4, unit(combinations(range(4), 2))),
        (
            "weighted K4",
            4,
            [
                (i, j, Q(c, 2))
                for (i, j), c in zip(combinations(range(4), 2), (1, 3, 4, 5, 6, 7), strict=True)
            ],
        ),
        ("K23", 5, unit(product(range(2), range(2, 5)))),
        ("ladder", 6, grid(2, 3, ONE, ONE)),
        ("2,3 product", 6, grid(2, 3, Q(1, 2), Q(1, 3))),
        ("parallel", 2, [(0, 1, 1), (0, 1, 2)]),
        ("cycle+tail", 6, cycle(4) + [(0, 4, 2), (4, 5, 3)]),
    ]
    trials = sum(run_graph(*case) for case in named)
    graphs = 0
    for n in range(2, 5):
        pairs = list(combinations(range(n), 2))
        for size in range(n - 1, len(pairs) + 1):
            for chosen in combinations(pairs, size):
                seen = {0}
                for _ in range(n):
                    for u, v in chosen:
                        if u in seen or v in seen:
                            seen.update((u, v))
                if len(seen) < n:
                    continue
                graphs += 1
                trials += run_graph(str(chosen), n, [(u, v, Q(u + 2, v + 1)) for u, v in chosen])
    check(graphs == 43, "connected graph count")
    check(trials == 558, "tap count")
    print("networks", len(named), "named +", graphs, "labelled, nonempty tap sets", trials)


def controls():
    # The Gram of three nonnegative features can violate the conductance signs.
    f = [[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [ONE, ONE, ONE]]
    check(inverse(mul(f, tr(f)))[0][1] == 1, "positive cross precision")
    # Independent coordinate features on 00,10,01,11 vs a resistor square.
    f = [[ONE, ZERO], [ZERO, ONE], [ONE, ONE]]
    check(inertia(mul(f, tr(f))) == (2, 0, 1), "product feature nullspace")
    # K4 has a second indicator presentation with the same G and v but smaller budget.
    pairs = [[ONE, ONE, ZERO], [ONE, ZERO, ONE], [ZERO, ONE, ONE]]
    kg = inverse([row[1:] for row in laplacian(4, unit(combinations(range(4), 2)))[1:]])
    check(
        scale(mul(pairs, tr(pairs)), Q(1, 4)) == kg and quad(inverse(kg), [Q(1, 2)] * 3) == Q(3, 4),
        "presentation dependence",
    )
    tau, _, bands = forest_data(4, unit(combinations(range(4), 2)))
    check(
        tau == 16
        and tau * sum(bands.values()) == 15
        and [sum(tau * w for a, w in bands.items() if i in a) for i in range(3)]
        == mv(pairs, [Q(4)] * 3)
        == [8] * 3
        and quad(inverse(scale(kg, 16)), [Q(8)] * 3) == 12,
        "scaled budgets",
    )
    for weights, budget in (
        (bands, Q(15, 16)),
        ({a: Q(1, 4) for a in combinations(range(3), 2)}, Q(3, 4)),
    ):
        features = [[Q(i in a) for a in weights] for i in range(3)] + [[ONE] * len(weights)]
        weighted = [[x * w for x, w in zip(row, weights.values(), strict=True)] for row in features]
        joint = mul(weighted, tr(features))
        check(
            joint == border(kg, [Q(1, 2)] * 3, budget) and inertia(joint)[1] == 0,
            "K4 marked presentation",
        )
    print("K4 matched data, H=15/16 or 3/4, energy=3/4")
    check(inertia([[ONE, Q(2)], [Q(2), ONE]]) == (1, 1, 0), "false entropy budget")
    check(inertia([[ONE, Q(2)], [Q(2), Q(4)]]) == (1, 0, 1), "ordered pair singular")
    print("controls passed")


if __name__ == "__main__":
    graph_suite()
    controls()
    print("PASS")
