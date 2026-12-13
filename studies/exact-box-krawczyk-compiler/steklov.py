"""Exact patch-to-boundary compliance on a six-site periodic slab."""

from fractions import Fraction as Q
from itertools import combinations

N = 6


def require(ok, message):
    if not ok:
        raise ValueError(message)


def zeros(n):
    return [[Q(0)] * n for _ in range(n)]


def combine(*terms):
    n = len(terms[0][1])
    return [[sum(a * b[i][j] for a, b in terms) for j in range(n)] for i in range(n)]


def product(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def eliminate(a, k):
    """Schur elimination without pivoting. A zero diagonal in a PSD matrix
    forces its entire remaining row to vanish. Count the nonzero pivots.
    """
    d = a[k][k]
    require(d >= 0, "negative pivot")
    if not d:
        require(not any(a[k]), "null diagonal with nonzero coupling")
        return 0
    active = [i for i, x in enumerate(a[k]) if x]
    for i in active:
        if i != k:
            ratio = Q(a[i][k], d)
            for j in active:
                if j != k:
                    a[i][j] -= ratio * a[k][j]
    for i in active:
        a[i][k] = a[k][i] = Q(0)
    return 1


def rank_psd(matrix):
    require(matrix == list(map(list, zip(*matrix))), "asymmetric matrix")
    a = [row[:] for row in matrix]
    return sum(eliminate(a, k) for k in range(len(a)))


def projector(sites):
    p = zeros(N)
    for i in sites:
        for j in sites:
            p[i][j] = Q(i == j) - Q(1, len(sites))
    return p


def patch(i, h, layered):
    """Interior labels are private to a patch. Only the boundary is shared."""
    left, right = (i - 1) % N, (i + 1) % N
    hub = N + 4 * i
    edges = [(left, right, Q(h - 1, 2))]
    for k, site in enumerate((left, i, right), 1):
        if layered:
            edges += [(site, hub + k, Q(3)), (hub + k, hub, Q(3, 2))]
        else:
            edges.append((site, hub, Q(1)))
    return edges, projector([left, i, right]), projector([left, right])


def laplacian(edges):
    interior = sorted({v for i, j, _ in edges for v in (i, j) if v >= N})
    loc = {v: k for k, v in enumerate([*range(N), *interior])}
    a = zeros(len(loc))
    for u, v, w in edges:
        require(type(w) in (int, Q) and w > 0 and u != v, "invalid conductance")
        i, j = loc[u], loc[v]
        a[i][i] += w
        a[j][j] += w
        a[i][j] -= w
        a[j][i] -= w
    return a


def schur(matrix, boundary=N):
    a = [row[:] for row in matrix]
    for k in reversed(range(boundary, len(a))):
        require(eliminate(a, k), "singular Dirichlet block")
    return [row[:boundary] for row in a[:boundary]]


def cheeger(a):
    # Counting measure, so the denominator in h is the smaller cardinality.
    vertices = range(N)
    require(all(a[i][j] <= 0 for i in vertices for j in vertices if i != j),
            "signed boundary graph")
    h = min(-sum(a[i][j] for i in cut for j in vertices if j not in cut) / size
            for size in range(1, 1 + N // 2) for cut in combinations(vertices, size))
    return h * h / (2 * max(a[i][i] for i in vertices))


def tensor(a, b):
    return [[x * y for x in row for y in v] for row in a for v in b]


def check_elastic(network, a, gap, p):
    # Coupled two-component spring law K = I + (3,4)(3,4)^T/25.
    k = [[Q(34, 25), Q(12, 25)], [Q(12, 25), Q(41, 25)]]
    basis = [[Q(4, 5), Q(3, 5)], [Q(-3, 5), Q(4, 5)]]
    t = list(map(list, zip(*basis)))
    eye = [[1, 0], [0, 1]]
    require(product(t, basis) == eye and product(product(t, k), basis) == [[1, 0], [0, 2]],
            "spring polarisations")
    elastic = schur(tensor(network, k), 2 * N)
    require(elastic == tensor(a, k), "elastic Schur factorisation")
    require(rank_psd(elastic) == 2 * N - 2, "elastic translation kernel")
    residual = combine((1, elastic), (-gap, tensor(p, eye)))
    require(rank_psd(residual) < 2 * N - 2, "elastic gap not attained")


def moments(low):
    """The soft eigenvalue g is one. q,r are the two cyclic projector sums."""
    modes = [(Q(5, 3), Q(3, 2)), (Q(3), Q(3, 2)), (Q(8, 3), Q(0))]
    return [(1 / q, (q + (low - 1) * r) / (q * q)) for q, r in modes]


def threshold(low, upper, compliance):
    thresholds = []
    for m, t in moments(low):
        require(upper * compliance > m, "singular endpoint threshold")
        thresholds.append((m * upper - t) / (upper * compliance - m))
    return max(thresholds)


def certify(heights, upper):
    require(len(heights) == N and all(type(x) in (int, Q) for x in [*heights, upper]),
            "expected six rational patch heights and one rational ceiling")
    layered = len(set(heights)) > 1
    f, total, edges = zeros(N), zeros(N), []
    for i, h in enumerate(heights):
        links, g, r = patch(i, h, layered)
        d = schur(laplacian(links))
        require(d == combine((1, g), (h - 1, r)), "local Schur formula")
        require(product(g, g) == g and product(r, r) == r and product(g, r) == r,
                "nested projectors")
        require(rank_psd(d) == 2 and rank_psd(combine((1, d), (-1, g))) == 1,
                "patch gap")
        ceiling = combine((upper, g), (-1, d))
        rank_psd(ceiling)
        rank_psd(product(combine((1, d), (-1, g)), ceiling))
        total = combine((1, total), (1, d))
        f = combine((1, f), (1, g))
        edges.extend(links)

    network = laplacian(edges)
    a = schur(network)
    require(a == total and rank_psd(a) == N - 1 and not any(map(sum, a)),
            "global Schur assembly or kernel")
    require((product(f, a) != product(a, f)) == layered, "layer mixing")
    p = projector(range(N))
    low = min(heights)
    compliance = max(((1 + upper) * m - t) / upper for m, t in moments(low))
    floor = 1 / compliance
    local = threshold(low, upper, compliance)
    require(local == 1, "local gap threshold")
    # x = Fz, y_c = G_c z. Check the whole comparison in physical coordinates.
    require(rank_psd(combine((1, f), (-Q(5, 3), p))) < N - 1, "frame minimum")
    # The Schur complement of A in this block is the inverse secant
    # minus the true compliance F A^+ F (the coupling kills constants).
    secant = combine((Q(upper + 1, upper), f), (-Q(1, upper), a))
    rank_psd([x + y for x, y in zip(secant + f, f + a)])
    rank_psd(combine((1 / floor, product(f, f)), (-1, secant)))
    gap = Q(8, 3)
    if not layered:
        gap = min(gap, Q(5, 3) + Q(3, 2) * (min(heights) - 1))
    require(rank_psd(combine((1, a), (-gap, p))) < N - 1, "Steklov gap not attained")
    check_elastic(network, a, gap, p)
    cut = cheeger(a)
    require(0 < cut < Q(5, 3) < floor <= gap, "boundary comparisons")
    return {key: str(value) for key, value in {
        "M": upper, "C": local, "Weyl": 0, "Cheeger": cut, "frame": Q(5, 3),
        "floor": floor, "gap": gap, "elastic_gap": gap
    }.items()}


def run():
    cases = {
        "periodic": ([Q(3, 2)] * N, Q(3, 2), Q(50, 21)),
        "transition": ([Q(12, 7)] * N, Q(12, 7), Q(8, 3)),
        "stiff": ([Q(2)] * N, Q(2), Q(8, 3)),
        "ceiling": ([Q(2)] * N, Q(12, 5), Q(8, 3)),
        "loose": ([Q(2)] * N, Q(3), Q(50, 21)),
        "layered": ([Q(3, 2), Q(2)] * 3, Q(2), Q(200, 93)),
    }
    results = {}
    for name, (heights, upper, expected) in cases.items():
        results[name] = certify(heights, upper)
        results[name]["heights"] = list(map(str, heights))
        require(results[name]["floor"] == str(expected), "endpoint sharpness")
    for name, expected in (("ceiling", Q(1)), ("loose", Q(44, 35))):
        c = threshold(Q(2), cases[name][1], Q(3, 8))
        require(c == expected, "fixed target threshold")
        results[name]["C_for_8_over_3"] = str(c)

    # Below h = 3/2 the invalid ceiling would even exceed the true gap.
    false_floor = Q(4, 3) * Q(5, 3) ** 2 / (Q(4, 3) * Q(5, 3) - Q(3, 4))
    require(Q(29, 12) < false_floor < Q(8, 3), "ineffective negative control")
    try:
        certify([Q(3, 2)] * N, Q(4, 3))
    except ValueError as error:
        require(str(error) == "negative pivot", "wrong refusal")
    else:
        raise ValueError("underestimated patch ceiling accepted")
    return results
