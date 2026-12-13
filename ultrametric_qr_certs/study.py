"""Paired tests of a prefix code against two codes on a circular embedding.

Each trial orders 256 distinct rational points by angle. Rank gives the binary
address. Fit once and change only the payoff table. Test the paired differences
in mean gamma and response variance for each of Lloyd and spherical routing on
all three tables. The pure tree gives a structural calibration.
Its row differences in sup norm equal the tree distance, so no 16-cell
partition can improve on the prefix diameter. Adding a smooth component
with equal weight can enlarge the spread within a prefix or cancel across
a split. This removes the diameter argument from the actual gate.

The permutations assume within-trial exchangeability and independent
signs across trials under the null. Apply Holm to all twelve
two-sided tests. Equal-width rank bins, nested 2-adic discs and Lloyd on the
depth features are checked separately as alignment controls. A descriptive
phase sweep checks how the choice of angular origin affects these scores.
A single cell crossing rank 255 to rank 0 forces the tree gamma to one.

Kill the tree advantage claim if either competitor has strictly lower mean
gamma on both mixed and circle tables, even without significance. Report a crossover only if
both competitors lose on the mixture and win on the circle in mean gamma and
all four corresponding adjusted p-values are at most 1/20.
"""

from fractions import Fraction as Q
from hashlib import sha256
from math import lcm, prod

from quantisation import Tree, gamma


N, K, TRIALS = 256, 16, 16
METHODS = ("prefix", "lloyd", "sphere")
# Each triple gives a rational rotation. Keep the common denominator
# throughout to evaluate distances, centroid comparisons and payoffs in Z.
ROTATIONS = ((3, 4, 5), (5, 12, 13), (8, 15, 17),
             (20, 21, 29), (12, 35, 37), (9, 40, 41))
RADIUS = prod(r for _, _, r in ROTATIONS)
CIRCLE_SCALE = 2 * 169 * RADIUS
MIXED_SCALE = 2 * N * CIRCLE_SCALE


def rotate(point, direction):
    a, b = point
    c, d = direction
    return a*c - b*d, a*d + b*c


def quadrants(arc):
    return tuple(rotate(z, unit) for unit in ((1, 0), (0, 1), (-1, 0), (0, -1))
                 for z in arc)


# Approximate angular spacing, exact unit vectors with denominator 169.
RAYS = quadrants(((169, 0), (156, 65), (119, 120), (65, 156)))
# Primary phase has cosine 24/25. Sweep 2 atan(j/20), j = 0, ..., 3,
# spanning most of one sector and including a near-seam boundary.
PHASES = [(400 - j*j, 40*j) for j in range(4)]


def circle():
    pool = {(1, 0)}
    for a, b, r in ROTATIONS:
        pool = {rotate(z, step) for z in pool for step in ((a, b), (a, -b), (r, 0))}
    arc = sorted(((x, y) for x, y in quadrants(pool) if x > 0 and y >= 0), key=lambda z: z[1])
    return quadrants(arc)


def sample(pool, trial):
    """Sample without replacement by hash rank, retaining circular order."""
    def key(i):
        return sha256(f"{trial},{i}".encode("ascii")).digest()

    indices = sorted(range(len(pool)), key=key)[:N]
    return tuple(pool[i] for i in sorted(indices))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def nearest(points, centres):
    """Centres are (numerator vector, denominator). First wins exact ties."""
    terms = [(s, n, dot(s, s), n*n) for s, n in centres]
    cells = [[] for _ in terms]
    for i, x in enumerate(points):
        best = None
        for j, (s, n, norm, den) in enumerate(terms):
            # ||x - s/n||^2 with the common term ||x||^2 removed.
            cost = norm - 2*n*dot(x, s)
            if best is None or cost * best_den < best_cost * den:
                best, best_cost, best_den = j, cost, den
        cells[best].append(i)
    if len(cells) != K or not all(cells):
        raise ArithmeticError("cell budget changed")
    return tuple(tuple(c) for c in cells)


def lloyd(points, cells):
    """Update all centroids until the assignment is unchanged."""
    while True:
        centres = [(tuple(map(sum, zip(*(points[i] for i in c)))), len(c)) for c in cells]
        updated = nearest(points, centres)
        if updated == cells:
            return cells
        cells = updated


def controls(tree_rows, balls):
    """Check exact ties. The least significant 2-adic digit is the first split."""
    grid = tuple(tuple(range(x, x + N//K)) for x in range(0, N, N//K))
    address = [int(f"{i:08b}"[::-1], 2) for i in range(N)]
    discs = (tuple(range(N)),)
    for bit in range(4):
        discs = tuple(tuple(i for i in c if (address[i] >> bit) & 1 == b)
                      for c in discs for b in (0, 1))

    # Farthest-first on the actual depth features, starting from leaf zero.
    seeds = [tree_rows[0]]
    distances = [N*N*8] * N
    for _ in range(1, K):
        for i, x in enumerate(tree_rows):
            d = sum((a-b)**2 for a, b in zip(x, seeds[-1], strict=True))
            distances[i] = min(distances[i], d)
        seeds.append(tree_rows[distances.index(max(distances))])
    aligned = lloyd(tree_rows, nearest(tree_rows, [(s, 1) for s in seeds]))
    if grid != balls or discs != balls or tuple(sorted(aligned)) != balls:
        raise ArithmeticError("aligned control did not recover the prefix cut")


def score(rows, scale, cells):
    """Gamma and average squared error from each within-cell response mean."""
    scatter = Q(0)
    for c in cells:
        for col in zip(*(rows[i] for i in c)):
            scatter += sum(x*x for x in col) - Q(sum(col)**2, len(col))
    return Q(gamma(rows, cells), scale), scatter / (scale**2 * N * len(rows[0]))


def permutation(deltas):
    """Exact two-sided paired test of the mean, counting ties in the tail."""
    scale = lcm(*(d.denominator for d in deltas))
    values = [int(d*scale) for d in deltas]
    total = sum(values)
    subsets = [0]
    for x in values:
        subsets += [s+x for s in subsets]
    return Q(sum(abs(total - 2*s) >= abs(total) for s in subsets), len(subsets))


def holm(tests):
    adjusted = {}
    running = Q(0)
    for i, name in enumerate(sorted(tests, key=tests.get)):
        running = max(running, (len(tests) - i)*tests[name])
        adjusted[name] = min(Q(1), running)
    return adjusted


def fit(points, phase):
    # All rays have equal norm, so nearest is maximum cosine. The same
    # partition seeds Lloyd to isolate the effect of adapting the centres.
    sphere = nearest(points, [(rotate(z, phase), 1) for z in RAYS])
    return {"lloyd": lloyd(points, sphere), "sphere": sphere}


def phase_sweep(trials, tree_rows):
    """Range of trial means over the four phases. No significance tests."""
    ranges = {}
    for phase in PHASES:
        totals = {}
        for points, smooth, mixed in trials:
            for method, cells in fit(points, phase).items():
                wraps = any(0 in c and N-1 in c for c in cells)
                values = {
                    "wrap_rate": int(wraps),
                    "pure_tree": Q(gamma(tree_rows, cells), N),
                    "mixed": Q(gamma(mixed, cells), MIXED_SCALE),
                    "circle": Q(gamma(smooth, cells), CIRCLE_SCALE),
                }
                for name, value in values.items():
                    key = method + "." + name
                    totals[key] = totals.get(key, Q(0)) + value
        for key, total in totals.items():
            ranges.setdefault(key, []).append(total / len(trials))
    return {name: (min(v), max(v)) for name, v in ranges.items()}


def decision(effects, corrected):
    for m in METHODS[1:]:
        if effects["mixed.gamma." + m] < 0 and effects["circle.gamma." + m] < 0:
            return "kill"
    for m in METHODS[1:]:
        a, b = "mixed.gamma." + m, "circle.gamma." + m
        if not (effects[a] > 0 > effects[b] and max(corrected[a], corrected[b]) <= Q(1, 20)):
            return "inconclusive"
    return "crossover"


def test_inference():
    if permutation([Q(1), Q(1), Q(0)]) != Q(1, 2):
        raise ArithmeticError("permutation tail must include ties and zero pairs")
    # Unsorted p-values, cumulative maximum, ties and clipping.
    raw = dict(a=Q(9, 10), b=Q(1, 25), c=Q(9, 10), d=Q(1, 20))
    if holm(raw) != dict(a=1, b=Q(4, 25), c=1, d=Q(4, 25)):
        raise ArithmeticError("incorrect Holm adjustment")


def responses(points, tree_rows):
    smooth = tuple(tuple(dot(x, y) for y in RAYS[:8]) for x in points)
    # Average the two normalised payoffs entry by entry.
    mixed = tuple(tuple(a*CIRCLE_SCALE + b*N for a, b in zip(u, v, strict=True))
                  for u, v in zip(tree_rows, smooth, strict=True))
    return smooth, mixed


def clustered_control(pool, tree_rows, balls):
    """Concentrate the same 256 leaves around the rays in groups of 17 and 15.

    This deliberate counterexample is outside the permutation panel. A
    constant-width cut must split each large group and span an angular gap.
    """
    indices = []
    for j, ray in enumerate(RAYS):
        centre = rotate(ray, (24, 7))
        nearest_indices = sorted(range(len(pool)), key=lambda i: -dot(pool[i], centre))
        indices.extend(nearest_indices[:17 - 2*(j % 2)])
    if len(set(indices)) != N:
        raise ArithmeticError("overlapping groups")
    points = [pool[i] for i in sorted(indices)]
    smooth, mixed = responses(points, tree_rows)
    codes = {"prefix": balls, **fit(points, (24, 7))}
    values, effects = {}, {}
    for geometry, rows, scale in (("mixed", mixed, MIXED_SCALE), ("circle", smooth, CIRCLE_SCALE)):
        values[geometry] = {m: Q(gamma(rows, cells), scale) for m, cells in codes.items()}
        for m in METHODS[1:]:
            effects[geometry + ".gamma." + m] = values[geometry][m] - values[geometry]["prefix"]
    verdict = decision(effects, dict.fromkeys(effects, Q(1)))
    if verdict != "kill" or max(effects.values()) >= 0:
        raise ArithmeticError("clustered counterexample failed")
    return dict(gamma=values, verdict=verdict)


def study():
    test_inference()
    pool = circle()
    if len(set(pool)) != 2916 or any(dot(x, x) != RADIUS**2 for x in pool):
        raise ArithmeticError("invalid rational circle")
    balls = Tree(2, 8).cells(Q(1, 8))
    tree_rows = tuple(tuple((1 if i & (1 << b) else -1) * (1 << b)
                            for b in range(8)) for i in range(N))
    controls(tree_rows, balls)
    trials = []
    series = {}
    for trial in range(TRIALS):
        points = sample(pool, trial)
        codes = {"prefix": balls, **fit(points, (24, 7))}
        smooth, mixed = responses(points, tree_rows)
        trials.append((points, smooth, mixed))
        tables = (("pure_tree", tree_rows, N), ("mixed", mixed, MIXED_SCALE),
                  ("circle", smooth, CIRCLE_SCALE))
        for geometry, rows, scale in tables:
            for method, cells in codes.items():
                for metric, value in zip(("gamma", "mse"), score(rows, scale, cells), strict=True):
                    series.setdefault(f"{geometry}.{metric}.{method}", []).append(value)

    means = {k: sum(v)/TRIALS for k, v in series.items()}
    effects, raw = {}, {}
    for name, values in series.items():
        base, method = name.rsplit(".", 1)
        if method != "prefix":
            reference = series[base + ".prefix"]
            deltas = [x-y for x, y in zip(values, reference, strict=True)]
            effects[name] = sum(deltas)/TRIALS
            raw[name] = permutation(deltas)
    corrected = holm(raw)
    return dict(leaves=N, cells=K, trials=TRIALS, means=means, p=raw, holm=corrected,
                ties=["rank_grid", "nested_discs", "tree_lloyd"],
                clustered_control=clustered_control(pool, tree_rows, balls),
                phase_gamma=phase_sweep(trials, tree_rows), verdict=decision(effects, corrected))
