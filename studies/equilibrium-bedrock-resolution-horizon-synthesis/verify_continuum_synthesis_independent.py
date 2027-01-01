"""Independent finite certificates. Run with python3 -I -B, with or without refs."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path


class Discrepancy(Exception):
    """A specific mathematical check failed."""


def check(condition, test):
    if not condition:
        raise Discrepancy(test)


def reject(test, operation, *args):
    """A mutant must fail for the intended reason, even with optimization."""
    try:
        operation(*args)
    except Discrepancy as error:
        if error.args == (test,):
            return
        raise
    raise Discrepancy("undetected mutation: " + test)


def require_permutation(step):
    check(bool(step) and sorted(step) == list(range(len(step))), "permutation")


def equal_atoms(step, labels, weights):
    """Replace integer weights by copies, transporting copy indices within orbits."""
    require_permutation(step)
    check(len(step) == len(weights) == len(labels), "atom counts")
    check(all(type(k) is int and k > 0 for k in weights), "full support")
    check(all(weights[x] == weights[y] for x, y in enumerate(step)), "invariant weights")
    copies = [(x, i) for x, count in enumerate(weights) for i in range(count)]
    move = tuple(copies.index((step[x], i)) for x, i in copies)
    require_permutation(move)
    return move, tuple(labels[x] for x, i in copies)


def readable(observation, target):
    # Construct a partial decoder, stopping at the first contradictory state.
    check(len(observation) == len(target), "state space")
    decoder = {}
    for index, cell in enumerate(observation):
        symbol = target[index]
        if decoder.setdefault(cell, symbol) != symbol:
            return False
    return True


def defects(step, observation):
    """Count ordered disagreements. Minimize wrong predecessors cell by cell."""
    require_permutation(step)
    size = len(step)
    check(len(observation) == size, "observation length")
    future = tuple(observation[y] for y in step)
    entropy, errors = Q(0), 0
    for label in set(observation):
        here = [x for x in range(size) if observation[x] == label]
        incoming = [observation[x] for x in range(size) if future[x] == label]
        check(len(here) == len(incoming), "stationarity")
        different = sum(future[x] != future[y] for x in here for y in here)
        entropy += Q(different, size * len(here))
        errors += min(sum(value != guess for value in incoming) for guess in set(incoming))
    return entropy, Q(errors, size)


def powers(step):
    require_permutation(step)
    identity = tuple(range(len(step)))
    orbit = [identity]
    while True:
        nxt = tuple(step[x] for x in orbit[-1])
        if nxt == identity:
            return orbit
        check(nxt not in orbit, "permutation order")
        orbit.append(nxt)


def phase_test(group, labels):
    """Construct the permutation on all clock fibers and test its invariant."""
    n, period = len(labels), len(group)
    move, seen, conserved = [], [], []
    for t in range(period):
        for x in range(n):
            move.append((t + 1) % period * n + group[1 % period][x])
            seen.append((t, labels[x]))
            conserved.append(labels[group[-t][x]])
    require_permutation(move)
    check([conserved[y] for y in move] == conserved, "lifted conservation")
    return readable(seen, conserved)


def partitions(size):
    # Choose the block of the least remaining state, then recurse on its complement.
    def blocks(remaining):
        if not remaining:
            yield ()
            return
        first, *others = remaining
        for count in range(len(others) + 1):
            for rest in combinations(others, count):
                block = (first,) + rest
                unused = [x for x in others if x not in block]
                for suffix in blocks(unused):
                    yield (block,) + suffix

    for groups in blocks(range(size)):
        labels = [None] * size
        for number, group in enumerate(groups):
            for state in group:
                labels[state] = number
        yield tuple(labels)


def marginal_chi(group, view, density):
    """Push each starting mass along its orbit and measure the visible deviations."""
    n = len(view)
    check(sum(density) == n and min(density) >= 0, "density")
    scores = []
    for g in group:
        totals = dict.fromkeys(view, 0)
        for x in range(n):
            totals[view[g[x]]] += density[x] - 1
        scores.append(sum(Q(delta ** 2, n * view.count(y)) for y, delta in totals.items()))
    return tuple(scores)


def law_separation(group, view):
    # Unit transfers span the kernel of the marginal map. Each one perturbs
    # equilibrium to a genuine density and all terms in its score are nonnegative.
    for left, right in combinations(range(len(view)), 2):
        if view[left] == view[right]:
            rho = [1] * len(view)
            rho[left], rho[right] = 2, 0
            scores = marginal_chi(group, view, rho)
            check(scores[0] == 0, "initial marginal")
            if sum(scores) > 0:
                return True
    return False


def current(step, view):
    require_permutation(step)
    edges = [(view[i], view[j]) for i, j in enumerate(step)]
    return Q(sum(abs(edges.count((a, b)) - edges.count((b, a)))
                 for a, b in combinations(set(view), 2)), len(step))


def window_test(group, view):
    """The last pair to separate determines the first faithful length."""
    n = len(view)
    paths = [tuple(view[g[x]] for g in group) for x in range(n)]
    end = 1
    for a, b in combinations(paths, 2):
        if a != b:
            end = max(end, next(k for k, pair in enumerate(zip(a, b), 1)
                                if pair[0] != pair[1]))
    check(end <= n - len(set(view)) + 1, "window bound")
    words = [()] * n
    for width in range(1, end + 2):
        g = group[(width-1) % len(group)]
        words = [words[x] + (view[g[x]],) for x in range(n)]
        next_words = [words[x] for x in group[1 % len(group)]]
        check(readable(words, next_words) == (width >= end), "window closure")


def split_probe(step, view, direction):
    """Compute the density 1 + Bf using the indicator of label 1."""
    bins = set(view)
    f = tuple(int(view[x] == 1) for x in step)
    averages = {y: Q(sum(t for t, tag in zip(f, view) if tag == y), view.count(y))
                for y in bins}
    rho = tuple(1 + t - averages[y] for t, y in zip(f, view))
    group = powers(step)
    scores = marginal_chi(group, view, rho)
    check(scores[0] == 0 and scores[1] > 0, "indicator separation")
    check(sum(scores) == sum(marginal_chi(group, view, tuple(rho[x] for x in group[-1]))),
          "law conservation")
    # Compute Df = (I - P* P)f by applying the reverse conditional probabilities.
    reverse = {y: [view[i] for i, x in enumerate(step) if view[x] == y] for y in bins}
    for y in bins:
        df = int(y == 1) - Q(sum(averages[t] for t in reverse[y]), view.count(y))
        mass = sum(rho[x] - 1 for x in range(len(view)) if view[direction[x]] == y)
        check(Q(mass, view.count(y)) == df, "density transport")
    return scores


def exhaustive():
    for size, totals in enumerate(((1, 1), (4, 4), (30, 18), (360, 120), (6240, 840)), 1):
        cases = closed = 0
        for step in permutations(range(size)):
            group = powers(step)
            # Binary invariants include the characteristic function of every orbit.
            tests = [f for f in product(range(2), repeat=size)
                     if tuple(f[x] for x in step) == f]
            orbits = tuple(min(g[x] for g in group) for x in range(size))
            for view in partitions(size):
                cases += 1
                future = tuple(view[y] for y in step)
                descends = readable(view, future)
                inverse = tuple(view[y] for y in group[-1])
                h, loss = defects(step, view)
                check((h == 0) == descends == readable(view, inverse) == (loss == 0),
                      "forward and reverse")
                check((h > 0) == (loss > 0) == (not descends), "strict defects")
                check(phase_test(group, view) == descends, "phase iff")
                check(all(readable(view, f) for f in tests) == readable(view, orbits),
                      "all invariants iff")
                for f in tests:
                    joint = tuple(zip(f, future))
                    check(readable(view, joint) == (descends and readable(view, f)), "joint iff")
                check(law_separation(group, view) != descends, "law iff")
                window_test(group, view)
                if size < 4 and not descends:
                    check(current(step, view) == 0, "minimum for split with current")
                closed += descends
        check((cases, closed) == totals, "exhaustion by cardinality")


def verify_cutoff(values, threshold):
    check(1 <= threshold <= len(values), "threshold range")
    for resolution, pair in enumerate(values, 1):
        expected = (Q(1, 2),) * 2 if resolution < threshold else (Q(0),) * 2
        check(pair == expected, "sharp prefix threshold")


WORDS = range(16)
# Encode a,b,c,d in descending bit order. Rotate the upper three bits.
CYCLE = tuple(((x & 6) << 1) | ((x & 8) >> 2) | (x & 1) for x in WORDS)


def prefix_view(width):
    return tuple(x >> (4 - width) for x in WORDS)


def finite_witnesses():
    group = powers(CYCLE)
    check(len(group) == 3 and group[2] != group[1], "three-cycle")
    for x in WORDS:
        a, b, c, d = (x >> i & 1 for i in (3, 2, 1, 0))
        check(CYCLE[x] == 8*b + 4*c + 2*a + d and group[-1][x] == 8*c + 4*a + 2*b + d,
              "coordinate maps")
    spectrum = []
    for width in range(5):
        view = prefix_view(width)
        check(len(set(view)) == 1 << width, "resolution")
        for y in set(view):
            cells = [x for x in WORDS if view[x] == y]
            targets = [view[CYCLE[x]] for x in cells]
            sources = [view[group[-1][x]] for x in cells]
            count = 2 if width in (1, 2) else 1
            check(len(cells) == 2**(4-width) and len(set(targets)) == len(set(sources)) == count,
                  "prefix multiplicities")
            for row in (targets, sources):
                check(all(row.count(z)*count == len(cells) for z in row), "equiprobable labels")
        check(phase_test(group, view) == (width in (0, 3, 4)), "prefix phase")
        pair = defects(CYCLE, view)
        if width:
            spectrum.append(pair)
            if width <= 2:
                rho = tuple(2 - 2 * ((x >> (3 - width)) & 1) for x in WORDS)
                scores = marginal_chi(group, view, rho)
                check(scores[0] == 0 and scores[1] == 1 and Q(sum(scores), 3) == Q(width, 3),
                      "conserved average")
                pushed = tuple(rho[x] for x in group[-1])
                check(marginal_chi(group, view, pushed) == scores[1:] + scores[:1],
                      "time translation")
                check(not any(marginal_chi(group, view, (1,) * 16)), "uniform baseline")
        else:
            check(pair == (0, 0), "trivial observation")
    verify_cutoff(spectrum, 3)
    for wrong in (2, 4):
        reject("sharp prefix threshold", verify_cutoff, spectrum, wrong)
    reject("permutation", defects, CYCLE[:-1] + (CYCLE[0],), tuple(WORDS))
    reject("permutation", defects, (0, 0, 1), (0, 0, 1))

    last = tuple(x & 1 for x in WORDS)
    mixed = tuple(x & 9 for x in WORDS)
    check(tuple(last[y] for y in CYCLE) == last and readable(mixed, last), "readable d")
    check(not readable(prefix_view(3), last), "hidden d")
    check(defects(CYCLE, mixed) == (Q(1, 2), Q(1, 2)), "unpredictable a")
    check(defects(CYCLE, last) == (0, 0), "invariant label")
    for bit in (0, 1):
        states = range(bit, 16, 2)
        reduced = tuple(CYCLE[x] >> 1 for x in states)
        group_on_slice = powers(reduced)
        for width in (2, 3):
            view = tuple(x >> (4-width) for x in states)
            check(phase_test(group_on_slice, view) == (width == 3), "slice phase")
            check(defects(reduced, view) == spectrum[width-1], "slice threshold")
    merged = (0, 0)
    check(defects((0, 1), merged) == (0, 0) and not readable(merged, (0, 1)),
          "hidden invariant")
    three = (1, 2, 0)
    binary = (0, 0, 1)
    check(defects(three, binary) == (Q(1, 3), Q(1, 3)), "minimal obstruction")
    check(defects(three, (1, 1, 0)) == defects(three, binary), "label permutation")
    check(not phase_test(powers(three), binary), "phase ambiguity")
    check(split_probe(three, binary, three) == (0, Q(1, 8), Q(1, 8)), "three-state probe")
    reject("density transport", split_probe, three, binary, powers(three)[-1])
    # A three-cycle of weights 1/5 and a fixed state of weight 2/5,
    # represented by splitting the fixed atom into equal copies.
    unequal, coarse = equal_atoms((1, 2, 0, 3), (0, 0, 1, 0), (1, 1, 1, 2))
    split_probe(unequal, coarse, unequal)
    reject("full support", equal_atoms, (0, 1), (0, 1), (1, 0))
    reject("invariant weights", equal_atoms, (1, 0), (0, 1), (1, 2))
    edges = [(binary[x], binary[y]) for x, y in enumerate(three)]
    check(sorted(edges) == [(0, 0), (0, 1), (1, 0)], "detailed balance")
    check(defects((1, 2, 3, 0), (0, 0, 0, 1)) == (Q(1, 3), Q(1, 4)),
          "distinct defect measures")
    seven = tuple((i + 1) % 7 for i in range(7))
    asymmetric = tuple(map(int, "0001012"))
    direct = defects(seven, asymmetric)
    opposite = defects(powers(seven)[-1], asymmetric)
    counts = tuple(tuple(sum(asymmetric[x] == a and asymmetric[y] == b
                             for x, y in enumerate(seven)) for b in range(3)) for a in range(3))
    check(counts == ((2, 2, 0), (1, 0, 1), (1, 0, 0)), "asymmetric edge counts")
    check(direct == (Q(3, 7), Q(2, 7)) and opposite == (Q(5, 14), Q(3, 7)),
          "predecessor direction")
    four = (1, 2, 3, 0)
    split = (0, 0, 1, 2)
    check(defects(four, split) == (Q(1, 4),) * 2 and current(four, split) == Q(3, 4),
          "split and current")
    split_probe(four, split, four)
    exhaustive()
    print("C1/C3  R*=3, minimum 3 states, 6635 partitions with dynamics, 983 closed")


def dot(v, w):
    return sum(a * b for a, b in zip(v, w, strict=True))


def transpose(matrix):
    return tuple(tuple(row[i] for row in matrix) for i in range(len(matrix[0])))


def multiply(left, right):
    columns = transpose(right)
    return tuple(tuple(dot(row, col) for col in columns) for row in left)


def matvec(matrix, vector):
    return tuple(map(dot, matrix, (vector,) * len(matrix)))


def restrict(matrix, rows, columns):
    return tuple(tuple(matrix[i][j] for j in columns) for i in rows)


def volume(matrix):
    """Alternating multilinearity, tracking occupied columns by a bit mask."""
    partial = {0: 1}
    for row in matrix:
        check(len(row) == len(matrix), "square minor")
        new = {}
        for used, coefficient in partial.items():
            for index, value in enumerate(row):
                bit = 1 << index
                if value and not (used & bit):
                    term = value * coefficient
                    if (used >> index).bit_count() % 2:
                        term = -term
                    new[used | bit] = new.get(used | bit, 0) + term
        partial = new
    return partial.get((1 << len(matrix)) - 1, 0)


def inertia_samples(matrix):
    check(matrix == transpose(matrix), "symmetric matrix")
    signs = ""
    for n in range(1, len(matrix) + 1):
        v = volume(restrict(matrix, range(n), range(n)))
        signs += "+" if v > 0 else "-" if v < 0 else "0"
    return signs


def diagonal_minus(alpha, scale, gram):
    return tuple(tuple((alpha if i == j else 0) - scale * entry
                       for j, entry in enumerate(row)) for i, row in enumerate(gram))


def jacobi(n, diagonal=Q(5, 2)):
    return tuple(tuple(diagonal if i == j else -int(abs(i - j) == 1)
                       for i in range(n)) for j in range(n))


def response(tail):
    """First column of the inverse from signed complementary volumes."""
    size = len(tail)
    det = volume(tail)
    check(det > 0, "tail volume")
    result = tuple(Q((-1)**k * volume(restrict(tail, range(1, size),
                                                [j for j in range(size) if j != k])), det)
                   for k in range(size))
    check(matvec(tail, result) == (1,) + (0,) * (size - 1), "tail equation")
    return result


def chain(head, depth, shift=0):
    """Assemble both coordinates at every site before any elimination."""
    size = 2 * (depth + 1)
    matrix = [[0] * size for _ in range(size)]
    for i, row in enumerate(matrix):
        for j in range(len(row)):
            if i < 2 and j < 2:
                row[j] = head[i][j]
            else:
                row[j] = Q(5, 2) if i == j else -int(abs(i - j) == 2)
        row[i] -= shift
    return tuple(map(tuple, matrix))


def check_bracket(builder, lo, hi):
    lower = builder(Q(lo, 10**6))
    upper = builder(Q(hi, 10**6))
    check(hi == lo + 1 and inertia_samples(lower) == "+" * len(lower)
          and volume(upper) < 0, "spectral bracket")


def signed_reduction(head, n, correction):
    full = chain(head, n)
    tail = jacobi(n)
    candidate = tuple(tuple(x - (correction if i == j else 0)
                            for j, x in enumerate(row)) for i, row in enumerate(head))
    check(volume(candidate) * volume(tail)**2 == volume(full), "Schur sign")


def planar():
    # Form the single pass by the two changes of frame, then damp on the right.
    shear = ((1, 4), (0, 1))
    inverse = ((1, -4), (0, 1))
    damp = ((Q(1, 2), 0), (0, Q(1, 4)))
    single = multiply(inverse, multiply(damp, shear))
    plane = multiply(single, damp)
    check(plane == ((Q(1, 4), Q(1, 4)), (0, Q(1, 16))), "ordered product")
    check(plane != multiply(damp, single), "damping order")
    gram = multiply(plane, transpose(plane))
    check(gram != multiply(transpose(plane), plane), "non-normality")
    head = diagonal_minus(1, 4, gram)
    check(inertia_samples(head) == "++", "bare head")
    check(inertia_samples(chain(diagonal_minus(1, 1, gram), 3)) == "++++++++",
          "unweighted plane")
    for n, g, det, limit, gap in (
            (2, Q(10, 21), Q(925, 112896), 4125015, 12548),
            (3, Q(42, 85), -Q(1891, 1849600), 3983838, -1569)):
        tail = jacobi(n)
        check(response(tail)[0] == g, "tail response")
        signed_reduction(head, n, g)
        reject("Schur sign", signed_reduction, head, n, -g)
        full = chain(head, n)
        reduced = diagonal_minus(1 - g, 4, gram)
        check(volume(reduced) == det == Q(volume(full), volume(tail)**2), "Schur volume")
        check(inertia_samples(full) == ("++++++" if n == 2 else "++++++--"),
              "full signature")
        check_bracket(lambda t: chain(diagonal_minus(1, t, gram), n), limit, limit + 1)
        check_bracket(lambda t: chain(head, n, t), gap, gap + 1)
        reject("spectral bracket", check_bracket,
               lambda t: diagonal_minus(1 - g - t, 4, gram), gap, gap + 1)
    for diagonal, expected in ((Q(1, 2), -1), (1, 0), (2, Q(1, 2))):
        check(1 - response(jacobi(1, diagonal))[0] == expected, "scalar margin")
        check(volume(((1, -1), (-1, diagonal))) == diagonal * expected, "scalar volume")
    for n in range(1, 10):
        column = response(jacobi(n))
        a = column[0]
        check(a == Q(2 * (4**n - 1), 4**(n+1) - 1) < Q(1, 2), "tail bound")
        check(all(x == Q(2**i * (4**(n+1-i) - 1), 4**(n+1) - 1)
                  for i, x in enumerate(column, 1)), "all tail entries")
    print("C2     whole gaps in (12548,12549) and (-1569,-1568) millionths")
    return plane


def coupled(plane):
    """Work on microstates throughout, without constructing a coarse matrix."""
    inverse = powers(CYCLE)[-1]
    for width in range(1, 5):
        view = prefix_view(width)

        def project(values):
            result = []
            for y in view:
                cell = [values[x] for x in WORDS if view[x] == y]
                result.append(Q(sum(cell), len(cell)))
            return tuple(result)

        def residual(visible):
            shifted = tuple(visible[y] for y in CYCLE)
            return tuple(a - b for a, b in zip(shifted, project(shifted)))

        def back(hidden):
            check(not any(project(hidden)), "hidden domain")
            return project(tuple(hidden[y] for y in inverse))

        impurity = 0
        for label in set(view):
            marker = tuple(int(y == label) for y in view)
            remainder = residual(marker)
            impurity += Q(dot(remainder, remainder), 16)
            prediction = marker
            for time in range(1, 4):
                prediction = project(tuple(prediction[y] for y in CYCLE))
                if time == 1:
                    returned = project(tuple(prediction[y] for y in inverse))
                    check(tuple(a - b for a, b in zip(marker, returned)) == back(remainder),
                          "orthogonal decomposition")
                if width < 3 and time >= width:
                    check(set(prediction) == {Q(1, 2**width)}, "Markov washout")
            check((prediction == marker) == (width >= 3), "three-step comparison")
        check(impurity == defects(CYCLE, view)[0], "indicator sum")
        v = tuple((-1)**(label % 2) for label in view)
        hidden = residual(v)
        check(back(hidden) == (v if width < 3 else (0,) * 16), "extreme defect")
        if width >= 3:
            continue

        # Feed the adjoint packet through the original row map. Evaluate both norms
        # by summing the coordinate energies at all 16 microstates.
        direction = (8, 1)
        initial = tuple(2 * x for x in matvec(transpose(plane), direction))
        for n, margin, change in ((2, Q(1387, 1344), -Q(1834423, 1806336)),
                                  (3, -Q(145, 1088), Q(790773, 5918720))):
            metric = jacobi(n)
            weights = response(metric)
            tails = [tuple(tuple(w * c * h for h in hidden) for w in weights)
                     for c in direction]
            feedback = [back(tail[0]) for tail in tails]
            before = after = 0
            for x in WORDS:
                head = tuple(c * v[x] for c in initial)
                before += dot(head, head)
                for coordinate in tails:
                    profile = tuple(layer[x] for layer in coordinate)
                    before += dot(profile, matvec(metric, profile))
                out = tuple(2 * y + feed[x] for y, feed in zip(matvec(plane, head), feedback))
                after += dot(out, out)
            check(dot(direction, direction) - Q(before, 16) == margin, "dual witness")
            check(Q(after - before, 16) == change, "actual energy change")
    print("C2     direct changes -1834423/1806336 and 790773/5918720")


RATES = (11, 4, 1)
FRAME = ((1, Q(7, 3), Q(49, 18)), (0, 1, Q(7, 3)), (0, 0, 1))
UNDO = ((1, -Q(7, 3), Q(49, 18)), (0, 1, -Q(7, 3)), (0, 0, 1))


def triple(z):
    scaled = tuple(tuple(entry * z**(RATES[i] + RATES[j]) for j, entry in enumerate(row))
                   for i, row in enumerate(FRAME))
    return multiply(UNDO, scaled)


def coefficients(weight):
    """Expand det(I - weight M^t M) as a signed sum of squared minors.

    Each minor of U^-1 D U D is a sum indexed by the intermediate set K.
    The two damping factors supply the exponents on K and the column set.
    """
    degree = 4 * sum(RATES)
    result = [0] * (degree + 1)
    for rank in range(4):
        choices = tuple(combinations(range(3), rank))
        for rows, cols in product(choices, repeat=2):
            terms = []
            for via in choices:
                a = volume(restrict(UNDO, rows, via)) * volume(restrict(FRAME, via, cols))
                if a:
                    terms.append((sum(RATES[i] for i in via + cols), a))
            for (i, u), (j, v) in product(terms, repeat=2):
                result[i+j] += (-weight)**rank * u * v
    return result


def transformed_signs(coeffs):
    degree = len(coeffs) - 1
    signs = ""
    for k in range(degree + 1):
        value = sum(coeffs[j] * comb(degree-j, k-j) for j in range(k+1))
        signs += "+" if value > 0 else "-" if value < 0 else "0"
    return signs


def dwell_test(weight, signs, samples):
    poly = coefficients(weight)
    check(len(poly) == 65 and transformed_signs(poly) == signs, "polynomial signs")
    for time, expected in samples:
        z = Q(32, 33)**time
        matrix = triple(z)
        defect = diagonal_minus(1, weight, multiply(transpose(matrix), matrix))
        check(inertia_samples(defect) == expected, "dwell pivots")
        value = 0
        for coeff in reversed(poly):
            value = value * z + coeff
        check(value == volume(defect), "minor expansion")


def dwell():
    check(triple(1) == ((1, 0, 0), (0, 1, 0), (0, 0, 1)), "frame inverse")
    unweighted = "+" * 41 + "-" * 9 + "+" * 8 + "---+000"
    windows = (2, 8, 9, 10, 11, 12, 13)
    dwell_test(1, unweighted, [(k, "++-" if k in windows else "+++") for k in range(1, 15)])
    dwell_test(1, unweighted, [(31, "+++")])
    samples = ((0, "-+-"), (1, "--+"), (10, "++-"), (31, "++-"), (32, "+++"))
    for b, start in ((4, 26), (Q(128, 31), 25)):
        signs = "+" * start + "-" * (56-start) + "+" * 8 + "-"
        dwell_test(b, signs, samples)
        reject("polynomial signs", dwell_test, 1, signs, samples)
    reject("dwell pivots", dwell_test, 4, transformed_signs(coefficients(4)), [(31, "+++")])

    # Separate integer-only certificate: test the last column until dwell 31.
    for k in range(1, 32):
        column = transpose(triple(Q(32, 33)**k))[-1]
        check(4 * dot(column, column) > 1, "early gain")
    # On [0,3/8] the three off-diagonal magnitudes increase. After removing
    # positive monomials, the derivative factors are 8-15z^7, 2-5z^3 and
    # 2-10z^3+12z^10. Bound the entire later tail by the Frobenius norm.
    z = Q(3, 8)
    check(Q(32, 33)**32 < z and min(8-15*z**7, 2-5*z**3, 2-10*z**3) > 0, "tail domain")
    check(Q(128, 31) * sum(dot(row, row) for row in triple(z)) < 1, "uniform tail")
    print("C2     dwell 32, both weights, coefficient signs and uniform tail")


def combined(plane):
    for depth, time, passes in ((2, 32, True), (3, 32, False), (2, 31, False)):
        g = response(jacobi(depth))[0]
        three = triple(Q(32, 33)**time)
        blocks = [diagonal_minus(1 - g, 4, multiply(plane, transpose(plane))),
                  diagonal_minus(1 - Q(g, 16), 4, multiply(three, transpose(three)))]
        five = tuple(row + (0, 0, 0) for row in blocks[0]) + tuple((0, 0) + row for row in blocks[1])
        check((inertia_samples(five) == "+++++") == passes, "direct sum")
        check((volume(five) < 0) != passes, "direct sum determinant")


def calibrations():
    hit = miss = 1
    check(Q(hit, hit+miss) == Q(1, 2) and 1 - Q(2*miss, hit+miss) == 0, "counting unit")
    for q, r in product(range(32), repeat=2):
        perm = tuple((x - (q << 3) - q - r) & 31 for x in range(32))
        require_permutation(perm)
        check(all(y == (x + 23*q + 31*r) % 32 for x, y in enumerate(perm)), "bank translation")
    e = ((1, 0), (0, 0))
    a = ((0, 1), (0, 0))
    check(multiply(a, e) == multiply(multiply(e, a), e) == ((0, 0), (0, 0))
          and multiply(e, a) == a,
          "one-block closure")


def anchors():
    """When available, check one-based locations without using them as data."""
    directory = Path(__file__).resolve().parent / "refs"
    locations = {
        "continuum_pr101/pr101.diff": [
            (74, "local artifact of the equilibrium principle"),
            (96, "the boundary between what a system or observer can resolve")],
        "continuum_pr101/pr101_files/README.md": [
            (3, "exploratory source"), (17, "the strongest proved statement")],
        "continuum_pr101/sync4_verify/continuum_REPORT.md": [
            (208, "the even lift"), (222, "If it is monotone, it is constant.")],
        "continuum_pr101/ship_work/physics0_draft/studies/finite-resolution-equilibrium/REPORT.md": [
            (37, "the initial hidden part")],
        "orda_aska_portal/raw/sense_22_full.diff": [(78, "1 - (2*M_13) / (H_13 + M_13)")],
        "orda_aska_portal/raw/kernels_51_full.diff": [(3690, "(xs - (q << 3) - q - r) & 31")],
        "twopass_analytic/TWOPASS_ANALYTIC_THEOREMS.md": [
            (4, "$R=U^{-1}DU$ and $M=RD$"), (213, "$J=KC+y^2AB$"), (324, "(11,4,1)")],
        "ns388_gr390_frontier/NS388_GR390_ANALYTIC_FRONTIER.md": [
            (33, "Commutation **also** requires"), (44, "transposed **whole** two-pass map"),
            (74, "The integer threshold is **32**."), (105, "925/112896"),
            (106, "-1891/1849600"), (191, "26, 30, 8, 1")],
    }
    for name, items in locations.items():
        path = directory / name
        if path.is_file():
            lines = path.read_text(encoding="utf-8").splitlines()
            for number, snippet in items:
                check(number <= len(lines) and snippet in lines[number-1], (name, number))


if __name__ == "__main__":
    calibrations()
    finite_witnesses()
    matrix = planar()
    coupled(matrix)
    dwell()
    combined(matrix)
    anchors()
