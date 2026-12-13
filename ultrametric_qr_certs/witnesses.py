"""Independent small-space oracles, boundary cases and exact game certificates."""

from fractions import Fraction as Q
from itertools import combinations, product
from random import Random
from sys import float_info

from quantisation import Game, Tree, exact, expectation, gamma, validate_cut


def check(condition, description):
    if not condition:
        raise ArithmeticError(description)


def reject(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise ArithmeticError(f"{function.__name__} accepted a corrupt witness")


def dirac(n, x):
    return tuple(int(i == x) for i in range(n))


def normalise(weights):
    total = sum(weights)
    return tuple(Q(a, total) for a in weights)


def finite_trees():
    cases = {}
    for p, depth in ((2, 4), (3, 3), (5, 2)):
        tree = Tree(p, depth)
        n = tree.size
        points = range(n)
        d = [[tree.distance(x, y) for y in points] for x in points]
        levels = sorted({a for row in d for a in row})
        check(levels == [0] + [Q(1, p**k) for k in reversed(range(depth))],
              "unexpected distance spectrum")
        radii = levels[1:] + [(a+b)/2 for a, b in zip(levels, levels[1:])] + [Q(2)]
        measures = [dirac(n, 0), dirac(n, n-1), normalise([1]*n),
                    normalise(range(1, n+1)), normalise(range(n, 0, -1))]
        # Include a pair separated at each branching depth.
        measures.extend(dirac(n, p**k) for k in range(depth))
        for r in radii:
            cells = tree.cells(r)
            validate_cut(d, cells, r)
            tree.validate(cells, r)
            for mu in measures:
                lifted = tree.quantise(mu, r)
                check(sum(lifted) == 1 and tree.hat(mu, lifted) < r, "contraction")
                for s in radii:
                    if s >= r:
                        check(tree.quantise(lifted, s) == tree.quantise(mu, s),
                              "idempotence or nesting")
        hats = {}
        for i, j in product(range(len(measures)), repeat=2):
            mu, nu = measures[i], measures[j]
            # Dual oracle: least CLOSED cut at which all masses agree.
            least = next(a for a in levels if all(
                sum(mu[y] - nu[y] for y in points if d[x][y] <= a) == 0 for x in points))
            hats[i, j] = tree.hat(mu, nu)
            check(hats[i, j] == least and (least == 0) == (mu == nu), "metric infimum")
        for i, j, k in product(range(len(measures)), repeat=3):
            check(hats[i, k] <= max(hats[i, j], hats[j, k]), "measure triangle")
        cases[str(p)] = dict(depth=depth, radii=len(radii), triples=n**3, pairs=len(hats))
    one = Tree(2, 0)
    check(one.hat((1,), (1,)) == 0 and one.cells(1) == ((0,),), "singleton")
    return cases


def equilateral():
    tree = Tree(2, 1)
    family = [(Q(1, 2**m), 1-Q(1, 2**m)) for m in range(1, 65)]
    for mu, nu in combinations(family, 2):
        check(tree.hat(mu, nu) == 1, "equilateral family")
    # For cost d(0,1)=1 the only transport to delta_1 moves mass mu[0].
    return dict(size=len(family), separation=1, final_wasserstein=family[-1][0])


def rounding():
    tree = Tree(2, 5)
    half, eps = Q(1, 2), Q(1, 2**55)
    check(float_info.radix == 2 and float_info.mant_dig == 53, "requires binary64")
    mu = [0]*32
    mu[0], mu[1], mu[16], mu[17] = half - 2*eps, eps, half, eps
    nu = mu[16:] + mu[:16]
    check(all(Q(float(x)) == x for x in mu), "all input masses must be exact")

    def rounded(mu, r):
        def accumulate(cell):
            total = 0.0
            for x in cell:
                total += float(mu[x])
            return total
        return tuple(accumulate(c) for c in tree.cells(r))

    a, b = tree.quantise(mu, 1)[::16]
    check((a, b) == (half-eps, half+eps), "opposite sides of half")
    da = tree.hat(mu, nu)
    cuts = [Q(1, 2**k) for k in range(tree.depth)]
    db = max((r for r in cuts if rounded(mu, r) != rounded(nu, r)), default=0)
    check(da == 1 and db == Q(1, 16), "alias hides four levels")

    # The first player guesses a subtree. The second player is indifferent.
    # Playing leaf 0 loses to leaf 16 against mu; both guesses tie after rounding.
    payoff = {(x, y): int(x//16 == y//16) for x, y in product(range(32), repeat=2)}
    current = expectation(payoff, (dirac(32, 0), mu))
    other = expectation(payoff, (dirac(32, 16), mu))
    check(other-current == 2*eps and rounded(mu, 1) == (0.5, 0.5), "false equilibrium")

    # A distinct error: rounding the radius splits a genuine open ball.
    small = Tree(2, 2)
    radius = half + eps
    d = small.distance(0, 1)
    exact_cut = small.cells(radius)
    float_cut = small.cells(Q(float(radius)))
    # Reward a different leaf in the open ball of 0. At 0 the rounded
    # game reports no deviation, whereas action 1 gives payoff one.
    rows = [[int(0 < small.distance(0, x) < radius)] for x in range(4)]
    approximate = [int(0 < float(small.distance(0, x)) < float(radius)) for x in range(4)]
    exact_gain = max(row[0] for row in rows) - rows[0][0]
    check(exact_gain == 1 and max(approximate) == approximate[0], "false radius equilibrium")
    check(d < radius and not float(d) < float(radius), "rounded radius")
    check(gamma(rows, exact_cut) == 1 and gamma(rows, float_cut) == 0,
          "rounded cut erases oscillation")
    return dict(masses=[a, b], exact_hat=da, rounded_hat=db, missed_gain=other-current,
                radius=radius, rounded_radius=Q(float(radius)), exact_cells=len(exact_cut),
                rounded_cells=len(float_cut), radius_missed_gain=exact_gain)


def adversaries():
    tree = Tree(2, 4)
    d = [[tree.distance(x, y) for y in range(16)] for x in range(16)]
    r = Q(1, 2)
    cells = tree.cells(r)
    rng = Random(179)
    for _ in range(32):
        valid = [rng.sample(c, len(c)) for c in rng.sample(cells, len(cells))]
        tree.validate(valid, r)
        validate_cut(d, valid, r)
    for i in range(32):
        x, y = divmod(i, 8)
        swapped = [list(c) for c in cells]
        swapped[0][x], swapped[1+y//4][y%4] = 4+y, x
        overlap = [list(c) for c in cells]
        overlap[1+y//4].insert(y%4, x)
        for corrupt in (swapped, overlap):
            reject(tree.validate, corrupt, r)
            reject(validate_cut, d, corrupt, r)
        # Cross-root edge shortened to 1/2. The strict cut is unchanged,
        # so only the strong triangle test can detect this corruption.
        broken = [row[:] for row in d]
        broken[x][8+y] = broken[8+y][x] = r
        reject(validate_cut, broken, cells, r)

    for radius in [0, -1, True, 0.5]:
        reject(tree.cells, radius)
    for bad in ((0, 0), (2, -1), (0.5, 0.5), (True, False), (1,)):
        reject(Tree(2, 1).quantise, bad, 1)
    reject(gamma, [[1], [1, 2]], ((0, 1),))
    reject(gamma, [[1], [0.5]], ((0, 1),))
    return dict(valid=32, overlap=32, wrong_cells=32, non_ultrametric=32, rejected=96)


def bank():
    """Prune a binary tree to 10,240 active leaves and route by seven bits."""
    tree = Tree(2, 14)
    active = 10240
    mu = normalise([1 + (13*x % 37) if x < active else 0 for x in range(tree.size)])
    r = Q(1, 64)
    pushed = tree.quantise(mu, r)
    cells = [c for c in tree.cells(r) if c[0] < active]
    check(len(cells) == 80 and all(pushed[c[0]] == sum(mu[x] for x in c) for c in cells)
          and sum(pushed) == 1 and tree.hat(mu, pushed) < r, "bank routing")
    # Bit k is the right branch at level 13-k and pays 2^(k-13) after scaling.
    rows = [[x & (1 << k) for k in range(tree.depth)] for x in range(active)]
    bound = Q(gamma(rows, cells), 2**(tree.depth-1))
    check(bound == Q(1, 128), "bank response bound")
    return dict(active=active, cells=len(cells), gamma=bound)


def reconstruct(payoff, profile):
    """Apply the separate affinity identity on each simplex, one atom at a time."""
    for i, mu in enumerate(profile):
        support = [x for x, mass in enumerate(mu) if mass]
        if len(support) <= 1:
            continue
        x = support[0]
        t = mu[x]

        def replace(nu):
            return profile[:i] + (nu,) + profile[i+1:]

        atom = replace(dirac(len(mu), x))
        rest = replace(tuple(0 if j == x else Q(m)/(1-t) for j, m in enumerate(mu)))
        value = t * reconstruct(payoff, atom) + (1-t) * reconstruct(payoff, rest)
        if value != payoff(profile):
            raise ValueError("separate affinity failed at this split")
        return value
    return payoff(profile)


def rigidity():
    # Independent oracle in marginal moments, including a third-order interaction.
    def oracle(profile):
        a, b, c = (sum(x*m for x, m in enumerate(mu)) for mu in profile)
        return Q(3, 7)*a - b*c + Q(2, 5)*a*b*c

    profile = (normalise([1, 4, 2]), normalise([1, 0, 7]), normalise([5, 1, 3]))
    table = {point: oracle(tuple(dirac(3, x) for x in point))
             for point in product(range(3), repeat=3)}
    value = reconstruct(oracle, profile)
    check(value == expectation(table, profile), "Dirac interpolation")
    game = Game(Tree(3, 1), [table]*3)
    # Compare range computation with brute force on all pairs of pure tuples.
    for i in range(3):
        direct = max(abs(table[x]-table[y]) for x, y in product(table, repeat=2)
                     if x[:i]+x[i+1:] == y[:i]+y[i+1:])
        check(gamma(game.responses(i), game.tree.cells(2)) == direct, "response matrix")
    return dict(dirac_tuples=len(table), value=value)


def restricted_game():
    # Matching pennies on first digits. The second digit gives an own-action
    # bonus and also changes the opponent's payoff by a different amount.
    tree = Tree(2, 2)
    first, second = {}, {}
    for x, y in product(range(4), repeat=2):
        sign = 1 if x//2 == y//2 else -1
        first[x, y] = sign + Q(x%2, 3) - Q(y%2, 2)
        second[x, y] = -sign + Q(y%2, 5) + Q(x%2, 4)
    game = Game(tree, [first, second])
    mu = normalise([1, 0, 1, 0])
    result = game.certify((mu, mu), 1)
    for i, bonus in enumerate([Q(1, 3), Q(1, 5)]):
        check(result[i]["gain"] == result[i]["gamma"] == bonus, "sharp mixed bound")
        check(result[i]["omega"] == max(game.tables[i].values()) - min(game.tables[i].values()),
              "closed product oscillation")
        check(game.omega(i, Q(1, 2)) == bonus + [Q(1, 2), Q(1, 4)][i],
              "closed equality at radius")
        check(gamma(game.responses(i), tree.cells(Q(1, 2))) == 0, "strict cut")
    reject(game.certify, (dirac(4, 0), dirac(4, 0)), 1)
    reject(game.certify, (mu, dirac(4, 1)), 1)
    return result


def threshold(p, q):
    """The two own-affine payoffs in Osipov, Theorem 6.1."""
    if not 0 <= exact(p) <= 1 or not 0 <= exact(q) <= 1:
        raise ValueError("expected two probabilities")
    return (p if 2*q < 1 else -p, -q if 2*p < 1 else q)


def obstruction():
    half = Q(1, 2)

    def gains(p, q):
        a, b = threshold(p, q)
        g = max(threshold(x, q)[0] for x in (0, 1)) - a
        h = max(threshold(p, y)[1] for y in (0, 1)) - b
        # Each branch selects a gain bounded below throughout its rectangle.
        if p < half:
            witness = 1-p if q < half else q
        else:
            witness = 1-q if q < half else p
        check(witness in (g, h) and witness >= half, "missing guaranteed gain")
        return g, h

    grid = [Q(i, 32) for i in range(33)] + [half-Q(1, 2**90), half+Q(1, 2**90)]
    for p, q in product(grid, repeat=2):
        a, b = threshold(p, q)
        check(a == p*threshold(1, q)[0] and b == q*threshold(p, 1)[1], "own affinity")
        gains(p, q)
    check(gains(half, half) == (half, half), "attainment")
    reject(reconstruct, lambda s: threshold(s[0][0], s[1][0])[0],
           ((1, 0), (half, half)))
    return dict(min_max_gain=half, at=[half, half], profiles_checked=len(grid)**2)
