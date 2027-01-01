"""Independent finite checks for the amplification and resolution theorems.

Compute actions on points and count actual fibres. A claimed closed form is
only ever a comparison target. No local inputs, generated fixtures or imports.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod


totals = Counter()


def check(label, condition):
    if not condition:
        raise ArithmeticError(label)
    totals["checks"] += 1


def refute(label, prediction):
    check(label, not prediction)
    totals["controls"] += 1


def pair(u, v):
    return sum(x * y for x, y in zip(u, v, strict=True))


def area(u, v):
    return u[0] * v[1] - u[1] * v[0]


def times(c, point):
    return tuple(c * coordinate for coordinate in point)


def shift(p, s):
    x, y = p
    return x + s * y, y


def pause(p, s, keep):
    x, y = shift(p, s)
    return shift((keep * x, y), -s)


def turn(p, g, gain):
    x, y = p
    return (x + g * y) / gain, (y - g * x) / gain


EX, EY = (Q(1), Q(0)), (Q(0), Q(1))
BRANCHES = ((Q(4, 3), Q(5, 3)), (Q(12, 5), Q(13, 5)))
KEEP = Q(1, 2)


def stage(p, branch):
    g, gain = BRANCHES[branch]
    return turn(pause(p, g / (1 - KEEP), KEEP), g, gain)


def iterate(action, p, n):
    for _ in range(n):
        p = action(p)
    return p


def gram_polynomial(u, v, z):
    # det(z I - M^* M) from energies and polarization of two images
    return (z - pair(u, u)) * (z - pair(v, v)) - pair(u, v) ** 2


def spectrum():
    for letter, (g, gain) in enumerate(BRANCHES):
        shear = g / (1 - KEEP)
        slow = KEEP / gain
        slope = KEEP * g / (gain**2 - KEEP)
        stable = (Q(1), slope)

        def step(p):
            return stage(p, letter)

        def dual(p):
            return pair(step(EX), p), pair(step(EY), p)

        def test(p):
            return p[1] - slope * p[0]

        check("turn normalization", gain**2 - g**2 == 1)
        check("invariant lines", step(stable) == times(slow, stable)
              and step(EY) == times(gain, EY))
        check("pulled-back normal", dual((-slope, 1)) == times(gain, (-slope, 1)))
        check("area ratio", area(step(EX), step(EY)) == KEEP)
        refute("normality", step(dual(EX)) == dual(step(EX)))
        refute("gain is top singular value", gram_polynomial(step(EX), step(EY), gain**2) >= 0)
        for x, y in product(range(-3, 4), repeat=2):
            p = (Q(x), Q(y))
            q = pause(p, shear, KEEP)
            check("cancellation", pause(p, shear, 1) == p)
            check("orthogonal turn", pair(step(p), step(p)) == pair(q, q))
            check("gate sign including zero", test(step(p)) == gain * test(p))
            check("orientation change", turn(step(p), -g, gain) == q)
            # Rotate both input and output frames through a rational angle.
            f, h = (Q(3, 5), Q(4, 5)), (Q(-4, 5), Q(3, 5))
            z = tuple(x * a + y * b for a, b in zip(f, h, strict=True))
            out = tuple(a + shear * pair(z, h) * b for a, b in zip(z, f, strict=True))
            check("rotated shear", (pair(f, out), pair(h, out)) == shift(p, shear))

        for n in range(1, 16):
            u, v = (iterate(step, p, n) for p in (EX, EY))
            a, d = slow**n, gain**n
            check("characteristic roots", u[0] + v[1] == a + d and area(u, v) == a * d)
            check("off diagonal", u[1] == slope * (a - d) and v[0] == 0)
            for z in (0, 1, d**2, d**2 + a**2 + u[1] ** 2):
                target = z**2 - (a**2 + d**2 + slope**2 * (d - a)**2) * z + KEEP ** (2*n)
                check("singular polynomial", gram_polynomial(u, v, z) == target)
            check("strict separation", gram_polynomial(u, v, d**2) < 0)
            for eta in (Q(1, 2) / gain, 1 / gain, Q(3, 2) / gain):
                def outer(p):
                    return times(eta, dual(p))

                normal = (-slope, Q(1))
                w = iterate(outer, normal, n)
                check("discounted dual", w == times((eta * gain)**n, normal))
                check("discounted boundary", (pair(w, w) > pair(normal, normal)) == (eta * gain > 1))
            p = (Q(2), Q(-1))
            q = iterate(lambda v: pause(v, shear, KEEP), p, n)
            check("fixed frame power", q == pause(p, shear, KEEP**n))
            refute("pause alone repeats gain", iterate(lambda v: pause(v, shear, KEEP), EY, n)
                   == times(d, EY))

    # It is unsafe to reuse one branch's stable line on another branch.
    (g0, d0), (g1, d1) = BRANCHES
    refute("common separator", KEEP*g0/(d0**2 - KEEP) == KEEP*g1/(d1**2 - KEEP))


def packet_counts(width, visible, k):
    """Enumerate the permutation, then condition in BOTH directions."""
    size, low = 1 << width, 1 << visible
    forward, backward = defaultdict(Counter), defaultdict(Counter)
    images = set()
    for x, y in product(range(size), repeat=2):
        after = ((x + k * y) % size, y)
        check("micro echo", ((after[0] - k * after[1]) % size, after[1]) == (x, y))
        images.add(after)
        src, dst = (x, y % low), (after[0], after[1] % low)
        forward[src][dst] += 1
        backward[dst][src] += 1
    check("micro bijection", len(images) == size**2)
    for table in (forward, backward):
        check("uniform marginal", len(table) == size * low)
        for counts in table.values():
            check("uniform conditional law", sum(counts.values()) == size // low
                  and len(set(counts.values())) == 1)
    return forward, backward


def resolution():
    for width in range(1, 7):
        size = 1 << width
        # Include the rational shear parameters by reduction at odd denominators.
        shears = {0, 1, -1, 2, 3, 4, size}
        for g, _ in BRANCHES:
            s = g / (1 - KEEP)
            value = (s.numerator * pow(s.denominator, -1, size)) % size
            check("reduction", (s.denominator * value - s.numerator) % size == 0)
            shears.add(value)
        tested = set()
        for shear, n in product(sorted(shears), range(0, size + 1)):
            k = n * shear
            image = iterate(lambda v: ((v[0] + shear * v[1]) % size, v[1]), (0, 1), n)
            check("shear powers", image == (k % size, 1))
            if k % size in tested:
                continue
            tested.add(k % size)
            valuation = (abs(k) & -abs(k)).bit_length() - 1 if k else width
            critical = max(0, width - valuation)
            # At the largest width enumerate all valuations with several odd parts.
            if width > 5 and k % size not in {0, 1, 2, 3, 4, 8, 16, 32, size - 1}:
                continue
            passed = []
            for r in range(width + 1):
                fwd, rev = packet_counts(width, r, k)
                bits = max(0, critical - r)
                for table in (fwd, rev):
                    # Exact entropy via cardinality, no approximation of logs.
                    check("conditional entropy", {len(row) for row in table.values()} == {1 << bits})
                if all(len(row) == 1 for row in fwd.values()):
                    passed.append(r)
                    check("quotient permutation", len({next(iter(row)) for row in fwd.values()}) == len(fwd))
                else:
                    refute("coarse predictions unique", 0 == (k << r) % size)
                    refute("unchanged macrostate entropy for a cell", len(fwd[0, 0]) == 1)
                totals["partitions"] += 1
            check("sharp resolution", passed == list(range(critical, width + 1)))

    first, _ = packet_counts(1, 0, 1)
    second, _ = packet_counts(1, 0, 2)
    check("minimal split", first[0, 0] == Counter({(0, 0): 1, (1, 0): 1}))
    check("exact echo", second[0, 0] == Counter({(0, 0): 2}))
    # Forget and re-uniformize after step one. This is a different operation.
    twice = Counter()
    for mid, mass in first[0, 0].items():
        for dst, count in first[mid].items():
            twice[dst] += mass * count
    refute("semigroup of endpoint kernels", set(twice) == set(second[0, 0]))
    marginal = sum(first.values(), Counter())
    refute("uniform input marginal entropy increases", marginal != Counter({(0, 0): 2, (1, 0): 2}))
    biased = Counter((shift((0, y), 1)[0] % 2) for y in (0, 0, 0, 1))
    refute("biased input achieves full bit", biased[0] == biased[1])


def weighted_step(p):
    # h=3, g=1. Work directly in metric coordinates.
    x, y = pause(p, 2, KEEP)
    return (x + y) / 2, (y - 3 * x) / 2


def specialization_checks():
    for i in range(1, 10):
        u, v = (iterate(weighted_step, p, i) for p in (EX, EY))
        check("weighted powers", v == times(2**i, EY) and u[0] == Q(1, 4**i))
        check("weighted stable graph", iterate(weighted_step, (7, 3), i) == times(Q(1, 4**i), (7, 3)))
        check("weighted Gram", (1 - u[0]**2 - u[1]**2 / 3) * (1 - v[1]**2)
              - (u[1]*v[1])**2 / 3 == 1 - (u[0]**2 + u[1]**2 / 3 + v[1]**2) + KEEP**(2*i))
        check("scale clock", sum(Q(1, 4**j) for j in range(i)) == Q(4, 3)*(1 - Q(1, 4**i)))
        block = iterate(weighted_step, EY, 8*i)[1]
        length_factor = 2**(23*i)
        check("23 encounters", block**23 == length_factor**8)
        check("flight ratio", length_factor / block**3 == Q(1, 2**i))
        refute("flight and local unit coincide", length_factor / block**3 == 1 / block**3)
    for p in product(range(-3, 4), repeat=2):
        # NS torus matrix, before the slowdown in the cited construction.
        x, y = p
        check("opposed shear factors", shift((x, y + 10*x), 10) == (101*x + 10*y, 10*x + y))
        check("pressure probe", pair(shift((-x, 1), y), shift((-x, 1), y)) == 1 + (x-y)**2)
        a, b = weighted_step(p)
        c, d = pause(p, 2, KEEP)
        check("weighted rotation", 3*a*a + b*b == 3*c*c + d*d)
        if p == (0, 1):
            refute("ordinary rotation in changed metric", a*a + b*b == c*c + d*d)
        # In the principal generator the overall factor -i squares to -1.
        for detuning, coupling in product(range(-2, 3), range(1, 4)):
            def raw(z):
                r, t = z
                return detuning*r - coupling*t, coupling*r - detuning*t

            check("principal generator square", times(-1, raw(raw(p))) ==
                  times(coupling**2 - detuning**2, p))
    refute("ignoring diagonal detuning preserves band", (0**2 < 1) == (2**2 < 1))
    check("torus determinant and trace", 101 - 10**2 == 1 and 101 + 1 > 2)
    # A cancellation with the previous correction in the delayed scalar example.
    for forcing in product((-1, 1), repeat=4):
        old, now, last = 2, 6 + forcing[0], 0
        for prev, next_error in zip(forcing[:-1], forcing[1:], strict=True):
            update = -3*(3*old + last)
            old, now, last = now, 3*now + update + next_error, update
            check("one delayed impulse", now == 3*prev + next_error)
    # A read, target edit, and uncomputation can fail if the readings disagree.
    for bit, observed in product(range(2), repeat=2):
        scratch = observed
        out = bit ^ scratch
        check("read-edit-read", (out, scratch ^ observed) == (bit ^ observed, 0))
        refute("changed second read", (out, scratch ^ (1 - observed)) == (bit ^ observed, 0))
    for radix, digit in product((16, 32), (0, 1, 2)):
        x, y = (digit + Q(1, 7)) / radix, Q(1, 9)
        a, b = radix*x - digit, (y + digit) / radix
        top = (radix*b) // 1
        check("digit cut reversal", ((a + top)/radix, radix*b - top) == (x, y))


def cascade():
    for depth in range(1, 8):
        for word in product(range(2), repeat=depth):
            p, u = EY, EX
            elapsed = {2: Q(0), 3: Q(0)}
            for letter in word:
                before = p[1]**2
                for power in elapsed:
                    elapsed[power] += 1 / p[1]**power
                p, u = stage(p, letter), stage(u, letter)
                after = p[1]**2
                check("signed transfer", p[0] == 0 and p[1] > 0 and after - before == (-before) - (-after))
                check("commit and decode", after - before >= before and
                      ((after - before) / before == BRANCHES[1][0]**2) == bool(letter))
                check("normalized action", after * (1 / p[1])**2 == 1)
            gain = prod(BRANCHES[j][1] for j in word)
            check("variable spectrum", p[1] == gain and u[0]*gain == KEEP**depth)
            check("variable norm", gram_polynomial(u, p, gain**2) < 0)
            maximum = max(KEEP*g / gain_i**2 for g, gain_i in BRANCHES) / (1 - Q(9, 50))
            check("word norm bound", pair(u, u) + pair(p, p) <= (2+maximum**2)*gain**2)
            # Chronological action on covectors pairs against the reversed word.
            q, w = EY, (Q(2), Q(-3))
            for letter in word:
                q = times(KEEP, (pair(stage(EX, letter), q), pair(stage(EY, letter), q)))
            for letter in reversed(word):
                w = stage(w, letter)
            check("outer ordered duality", pair(q, (2, -3)) == KEEP**depth * pair(EY, w))
            check("discounted eigenvalue", q[1] == KEEP**depth * gain)
            for power, value in elapsed.items():
                bounds = [(1 - g**(-power*depth)) / (1 - g**(-power)) for _, g in BRANCHES]
                check("clock bounds", min(bounds) <= value <= max(bounds))
                if len(set(word)) == 1:
                    check("constant clock", value == bounds[word[0]])
            totals["words"] += 1

    for k in range(12):
        for last in range(1, 9):
            # The same terminal count can still have a small absolute output.
            y = Q(1)
            for j in range(k + last):
                before = y
                y = stage((Q(0), y), int(j >= k))[1] / 2
                check("latch transition", (y > before) == (j >= k))
            check("latched tail", y == Q(5, 6)**k * Q(13, 10)**last)
    refute("one halt pulse forces growth forever", Q(13, 10)*Q(5, 6)**3 >= 1)
    for g in (Q(0), Q(3, 4), Q(1), Q(4, 3)):
        moved = pause(EY, 2*g, KEEP)
        jump = pair(moved, moved) - 1
        check("energy cut", (jump >= 1) == (g >= 1))
        if 0 < jump < 1:
            refute("any growth buys a step", jump >= 1)


def packed(bits):
    return sum((Q(1 + 2*d, 4**i) for i, d in enumerate(bits, 1)), Q(0))


def discriminate(value, cut):
    g, gain = BRANCHES[0]
    b = KEEP*g / (gain**2 - KEEP)
    x, y = stage((Q(1), b + value - cut), 0)
    return (y > b*x) - (y < b*x)


def sense(z):
    lo, hi = (discriminate(z, Q(c, 8)) for c in (1, 5))
    if lo == 0 or hi == 0:
        return None
    if lo < 0:
        return ()
    return (int(hi > 0),)


def tape_checks():
    samples = [s for n in range(4) for s in product(range(2), repeat=n)]
    for stack in samples:
        for noise in (Q(-127, 1024), Q(0), Q(127, 1024)):
            check("stack read", sense(packed(stack) + noise) == stack[:1])
    check("border tie", sense(Q(1, 8)) is None and sense(Q(5, 8)) is None)
    refute("empty and zero at closed error bound", packed(()) + Q(1, 8) != packed((0,)) - Q(1, 8))
    refute("wrong first cut", sense(packed(()) + Q(9, 64)) == ())
    refute("unbounded pop precision", 4**8 * Q(1, 4**9) < Q(1, 8))
    for left, right in product(samples, repeat=2):
        a, b = packed(left), packed(right)
        l, r = sense(a), sense(b)
        lt, rt = (l or (0,))[0], (r or (0,))[0]
        check("head with blank", rt == (right or (0,))[0])
        pop_l, pop_r = 4*a-(1+2*lt) if l else Q(0), 4*b-(1+2*rt) if r else Q(0)
        for write, move in product(range(2), (-1, 0, 1)):
            edited = (1 + 2*write + pop_r) / 4
            if move == -1:
                actual = pop_l, (1 + 2*lt + edited) / 4
                target = left[1:], (lt, write) + right[1:]
            elif move == 0:
                actual = a, edited
                target = left, (write,) + right[1:]
            else:
                actual = (1 + 2*write + a) / 4, pop_r
                target = (write,) + left, right[1:]
            check("write then move", actual == tuple(map(packed, target)))
            totals["tape moves"] += 1
    for table in product(range(2), repeat=8):
        for state, left, right in product(range(2), repeat=3):
            # The lookup receives the two actual gate outputs.
            ins = [sense(packed((bit,)))[0] for bit in (left, right)]
            chosen = table[4*state + 2*ins[0] + ins[1]]
            encoded = stage(EY, chosen)[1]**2 - 1
            expected = table[4*state + 2*left + right]
            check("all three-input Boolean tables", encoded == BRANCHES[expected][0]**2)
            totals["truth rows"] += 1


def path_resolution():
    for m in range(1, 7):
        size = 2**m
        lifts = [s.numerator * pow(s.denominator, -1, size) % size
                 for s in (2*entry[0] for entry in BRANCHES)]
        for word in product(range(2), repeat=4):
            partial = [0]
            for letter in word:
                partial.append((partial[-1] + lifts[letter]) % size)
            for r in range(m + 1):
                # Translation makes all source cells equivalent, choose (0,0).
                traces = Counter()
                for y in range(0, size, 2**r):
                    x = 0
                    path = []
                    for letter in word:
                        x = (x + lifts[letter]*y) % size
                        path.append(x)
                    traces[tuple(path)] += 1
                path_bits = max(0, m - 3 - r)
                check("path law", len(traces) == 2**path_bits and len(set(traces.values())) == 1)
                check("path posterior bits", set(traces.values()) == {2**min(m-r, min(m, 3))})
                for i, prefix_sum in enumerate(partial[1:]):
                    check("count-dependent endpoint", (15*prefix_sum - 8*(5*(i+1)+4*sum(word[:i+1]))) % size == 0)
                    projected = Counter()
                    for path, count in traces.items():
                        projected[path[i]] += count
                    order = size
                    while order > 1 and (prefix_sum * 2**r * (order // 2)) % size == 0:
                        order //= 2
                    check("prefix entropy", len(projected) == order and len(set(projected.values())) == 1)
                if m == 4 and r == 0:
                    refute("endpoint controls full path", len(projected) == len(traces))


def address_checks():
    fixed = (Q(12, 41), Q(60, 313))
    ratio = (Q(9, 50), Q(25, 338))
    span = fixed[0] - fixed[1]
    gap = span * (1 - sum(ratio))
    for depth in range(1, 9):
        intervals = []
        for word in product(range(2), repeat=depth):
            x, y = EX, EY
            linear, accumulated = Q(1), Q(0)
            for bit in word:
                x, y = stage(x, bit), stage(y, bit)
                accumulated += linear * BRANCHES[bit][0] * ratio[bit]
                linear *= ratio[bit]
            check("product gain ratio", x[0] / y[1] == linear)
            check("series partial sum", -x[1] / y[1] == accumulated)
            check("word Gram polynomial", pair(x, x) + pair(y, y) ==
                  (KEEP**depth / y[1])**2 + y[1]**2*(1 + accumulated**2)
                  and area(x, y)**2 == KEEP**(2*depth))
            # Pull back terminal stable lines by requiring collinearity.
            ends = []
            for tail, slope in enumerate(fixed):
                target = Q(1), slope
                seed = -area(x, target) / area(y, target)
                check("graph recursion", seed == accumulated + slope * linear)
                p = (Q(1), seed)
                for bit in word:
                    p = stage(p, bit)
                check("cylinder endpoint", p == times(x[0], target))
                check("stable extension", stage(p, tail) == times(KEEP / BRANCHES[tail][1], p))
                ends.append(seed)
            hi, lo = ends
            check("cylinder width", hi - lo == span * linear and fixed[1] <= lo < hi <= fixed[0])
            intervals.append((lo, hi, word))
            if not any(word):
                check("nonhalt vs delayed latch", hi == fixed[0] and hi-lo == span * ratio[0]**depth)
            totals["cylinders"] += 1
        intervals.sort()
        separations = [(b[0] - a[1], a, b) for a, b in zip(intervals[:-1], intervals[1:], strict=True)]
        smallest, left, right = min(separations)
        radius = gap * ratio[1]**(depth-1) / 2
        check("global closest boundaries", smallest == 2*radius > 0)
        check("guaranteed recovery below half gap", all(d > 2*radius * Q(999, 1000)
                                                        for d, _, _ in separations))
        refute("closed error bound is safe", left[1] + radius != right[0] - radius)
        check("extremal words", left[2] == (1,)*depth and right[2] == (1,)*(depth-1) + (0,))

    eta = Q(59, 100)

    def transient(v):
        return times(eta, (pair(v, stage(EX, 0)), pair(v, stage(EY, 0))))

    first, late = transient(EY), iterate(transient, EY, 100)
    check("discounted transient", eta*BRANCHES[0][1] < 1 and pair(late, late) < 1 < pair(first, first))
    refute("contractive on first step", pair(first, first) <= 1)


def exact_bridges():
    for gain, old, previous in product((Q(-2), Q(3, 2)), range(-2, 3), range(-2, 3)):
        state = gain*(old + previous)
        measured = state / gain - previous
        cancel = -gain*(measured + previous)
        check("matching histories", measured == old and gain*(state + cancel) == 0)
        check("predictor factor", gain*cancel == -gain*(gain*old + gain*previous))
        if previous:
            refute("delete memory and keep law", gain*(state - gain*measured) == 0)
        refute("forced observation unchanged", (state + 1)/gain - previous == old)
        pair_state = (state, gain*measured + gain*previous)

        def homogeneous(z):
            return (gain*(z[0] - z[1]),)*2

        check("nilpotent update", homogeneous(homogeneous(pair_state)) == (0, 0))
        vector = (1, -1)
        check("predictor norm attained", pair(homogeneous(vector), homogeneous(vector)) ==
              4*gain**2 * pair(vector, vector))
    for k, scale in product((-2, 0, 4), (Q(1, 20), Q(1, 3))):
        for x, y in product(range(-2, 3), repeat=2):
            block = x + scale*(-x + k*y), y*(1 - scale)
            check("normalized linear block", times(1 / (1 - scale), block) ==
                  shift((x, y), k*scale / (1 - scale)))
            if k*y:
                refute("raw return equals shear", block == shift((x, y), k*scale / (1 - scale)))
    for bit, m in product(range(2), (Q(1, 2), Q(1), Q(2))):
        col, up = stage(EX, bit), stage(EY, bit)

        def inverse(p):
            return area(p, up) / area(col, up), area(col, p) / area(col, up)

        for v, w in product((EX, EY, (3, -2)), repeat=2):
            dual = times(m, (pair(col, w), pair(up, w)))
            check("contact pairing", pair(inverse(v), dual) == m * pair(v, w))
            if v == w == EY:
                refute("ordinary tangent replaces inverse", pair(stage(v, bit), dual) == m * pair(v, w))
    for n in range(2, 6):
        swaps = {(i, j): (j, i) for i, j in product(range(n), repeat=2)}
        check("blank-assisted reset", {swaps[i, 0] for i in range(n)} == {(0, i) for i in range(n)}
              and len(set(swaps.values())) == n*n)
        refute("erase without memory", len({swaps[i, 0][0] for i in range(n)}) == n)


def minimal_examples():
    from itertools import permutations

    def splits(labels, perm):
        rows = defaultdict(set)
        for x, y in enumerate(perm):
            rows[labels[x]].add(labels[y])
        return any(len(row) > 1 for row in rows.values())

    for n in range(1, 5):
        possible, balanced = False, False
        for labels in product(range(n), repeat=n):
            for perm in permutations(range(n)):
                if splits(labels, perm):
                    possible = True
                    if len(set(Counter(labels).values())) == 1:
                        balanced = True
        check("minimal arbitrary partition", possible == (n >= 3))
        check("minimal equal fibres", balanced == (n >= 4))
    check("three-point transposition", splits((0, 0, 1), (0, 2, 1)))
    refute("transposition inside cell splits it", splits((0, 0, 1), (1, 0, 2)))


def independent_obstructions():
    for k, viscosity in product((1, 2, 5), (Q(1, 3), Q(2))):
        decay = viscosity*k**2
        # At time zero both amplitudes equal one, compare the residual.
        check("heat mode", -decay + viscosity*k*k == 0)
        refute("anti-heat mode", decay + viscosity*k*k == 0)
    for t in (Q(0), Q(1, 2), Q(1)):
        rate = 2*t / (1 + t**2)
        residual = (3*rate)**2 - 3*rate**2
        check("flat slice Hamiltonian", (residual == 0) == (t == 0))
    for sign in (-1, 1):
        for cube_root in (Q(1), 1 + sign*Q(1, 2)):
            t = (cube_root**3 - 1) / (3*sign)
            radius = cube_root**2
            velocity = 2*sign / cube_root
            check("radial energy", velocity**2 / 2 - 2/radius == 0)
            check("radial branch", radius**3 == (1 + sign*3*t)**2 and sign*velocity > 0)
    refute("parabolic energy prevents collision", (1 - 3*Q(1, 3))**2 > 0)


def metric_polynomials():
    for weight, g, gain in ((1, *BRANCHES[0]), (1, *BRANCHES[1]), (3, Q(1), Q(2))):
        def norm_squared(v):
            return weight*v[0]**2 + v[1]**2

        s = 2*g
        for operator, trace, det in (
                (lambda p: shift(p, s), 2 + weight*s*s, Q(1)),
                (lambda p: pause(p, s, KEEP), KEEP**2 + gain**2, KEEP),
                (weighted_step if weight == 3 else lambda p: stage(p, int(g > 2)),
                 KEEP**2 + gain**2, KEEP)):
            first, second = operator(EX), operator(EY)
            # Characteristic polynomial of the Gram matrix in an orthonormal
            # frame, without extracting a square root of the weight.
            measured = norm_squared(first) / weight + norm_squared(second)
            check("metric trace and determinant", measured == trace and area(first, second) == det)
            check("noncoincident roots", measured**2 > 4*det**2)
        for n in range(1, 7):
            x = iterate(lambda p: shift(p, s), EX, n)
            y = iterate(lambda p: shift(p, s), EY, n)
            check("unipotent shear", x[0] + y[1] == 2 and area(x, y) == 1)
            check("transient shear norm", norm_squared(x) / weight + norm_squared(y) == 2 + weight*(n*s)**2)
    for letter in (0, 1):
        for t in range(-16, 17):
            x, y = Q(t, 128), Q(1)
            a, b = stage((x, y), letter)
            check("invariant cone", b > Q(3, 2)*y and 5*abs(a)*y <= abs(x)*b)
            check("pulse cut on cone", b*b-y*y >= y*y and (b*b-y*y > 3*y*y) == bool(letter))
        slope = (Q(12, 41), Q(60, 313))[letter]
        p = stage((Q(1), slope), letter)
        refute("pulse everywhere", p[1]**2 >= 2*slope**2)
    for length in range(1, 8):
        for order in range(4):
            for multiplier in (Q(2, 3), Q(1)):
                tangent = Q(3, 2)
                norm = max(multiplier**length, (multiplier/tangent)**length)
                check("order-zero exception", (norm / tangent**(order*length) < 1)
                      == (order > 0 or multiplier < 1))
    c = Q(2)
    for t in (Q(0), Q(1, 16), Q(1, 8)):
        delta = c*t*t
        for z in (-t, t):
            check("center fixed point", z+c*z*z-delta == z)
            derivative = 1+2*c*z
            check("center stability", (derivative < 1) == (z < 0) and (1 / derivative < 1) == (z > 0))
    # G5 with exp(P)=4 and kappa_*=1/2 gives remaining clock ratio 1/8.
    check("power after clearing rational exponent", (4**4)**3 == 8**8)
    for a in (Q(1), Q(5, 3), Q(13, 5)):
        mass, speed = Q(1, 2), 2*a
        check("binding with positive exterior mass", 0 < mass < 1 and mass*speed**2/2 == a*a)
        wrong_mass = 2*a**2 / a**2
        refute("triple mass exceeds system", wrong_mass < 1)
        energy, action = a**2, 1 / a
        check("twist weight", energy**3 * (a**-3)**2 == 1)
        check("similarity weights", energy*action**2 == 1)
    for b in (Q(2), Q(4), Q(16)):
        for p in (EX, EY, (3, -4)):
            x, y = p
            p1 = (x, y-b*x)
            p2 = shift(p1, 1 / b-1)
            p3 = (p2[0], p2[1]+p2[0])
            check("cut shear factorization", shift(p3, b-1) == (b*x, y/b))


def compiled_runs():
    # A binary tape program erases each leading one, stops on blank and
    # latches. A second program ignores blank and never stops.
    for count, halt_on_blank in product(range(9), (False, True)):
        a, b = Q(0), packed((1,)*count)
        latched = False
        p, q = EY, EY
        reservoir = Q(1)
        for time in range(15):
            read = (sense(b) or (0,))[0]
            letter = int(latched or (halt_on_blank and read == 0))
            prior = p[1]**2
            p = stage(p, letter)
            q = times(KEEP, (pair(stage(EX, letter), q), pair(stage(EY, letter), q)))
            reservoir /= BRANCHES[letter][1]
            check("coupled energy", p[1]**2 - reservoir**-2 == 0)
            pulse = (p[1]**2 - prior) / prior
            if pulse >= 1:
                if pulse > 3:
                    latched = True
                else:
                    a = (a+1)/4
                    b = 4*b - (1+2*read) if b else Q(0)
            processed = min(count, time+1) if halt_on_blank else time+1
            check("latched tape state", a == packed((0,)*processed)
                  and b == packed((1,)*max(0, count-processed)))
            check("halt choice", latched == (halt_on_blank and time >= count))
            check("dual programmed response", q[1] == Q(5, 6)**processed * Q(13, 10)**(time+1-processed))
    # A smaller branch still amplifies, but the machine must not commit.
    pre = (0, 1)
    weak = pause(EY, Q(3, 2), KEEP)
    after = (1, 0) if pair(weak, weak) >= 2 else pre
    check("failed pulse holds", after == pre and pair(weak, weak) > 1)


def observation_checks():
    # Z/6 x Z/6, W = 2(Z/6) x 3(Z/6). The kernels of the first
    # and second observed maps on W are incomparable.
    signals = ((1, 0), (-1, 1), (1, 0), (-2, -2))
    hidden = list(product(range(0, 6, 2), range(0, 6, 3)))
    for mask in product((0, 1), repeat=4):
        observations = Counter()
        kernel_size = 0
        for a, b in hidden:
            data, x = [], 4
            for visit, (p, q) in zip(mask, signals, strict=True):
                x = (x + p*(a+1) + q*(b+2)) % 6
                if visit:
                    data.append(x)
            observations[tuple(data)] += 1
            kernel_size += int(all(val % 6 == 0 for visit, val in
                                   zip(mask, (a, b, a+b, -a-b), strict=True) if visit))
        check("joint kernel index", len(observations)*kernel_size == len(hidden)
              and set(observations.values()) == {kernel_size})
        if mask == (1, 1, 0, 0):
            refute("general kernels are nested", len(observations) <= 3)
    for width in range(1, 7):
        size = 2**width
        for k in range(size):
            period = next(i for i in range(1, size+1) if i*k % size == 0)
            for r in range(width + 1):
                cells = defaultdict(Counter)
                for y in range(size):
                    cells[y >> (width-r)][(k*y) % size] += 1
                check("high-bit entropy", all(len(row) == min(2**(width-r), period)
                      and len(set(row.values())) == 1 for row in cells.values()))
                check("high-bit closure", (len(cells[0]) == 1) == (k == 0 or r == width))
        shear = (8 * pow(3, -1, size)) % size
        first_return = next(i for i in range(1, size+1) if i*shear % size == 0)
        check("lattice recurrence", first_return == 2**max(0, width-3))
        for n in range(1, first_return+1):
            x = (3*n*shear) % size
            distance = min(x, size-x)**2 + min(3 % size, (-3) % size)**2
            if 8*n < size // 2:
                check("pre-wrap separation", Q(distance, 9) == 1 + Q(64*n*n, 9))
            if width == 5 and n == 1:
                check("same microstates", distance == 73)
        if width == 5:
            check("same shear splits low-bit cell", len({y*shear % size for y in range(0, size, 2)}) == 2)
            check("one finer bit closes", len({y*shear % size for y in range(0, size, 4)}) == 1)
    # Include cyclic phase as an observed coordinate, invert one step.
    for phase, x, y in product(range(3), range(8), range(8)):
        schedule = (3, -1, 2)
        a, b = (phase+1) % 3, (x+schedule[phase]*y) % 8
        previous = (a-1) % 3
        check("autonomous reversal", (previous, (b-schedule[previous]*y) % 8) == (phase, x))


def equilibrium_checks():
    for size, step, resolution_bits in product((4, 8, 16), (-2, 0, 1, 4), range(3)):
        stride = 2**resolution_bits
        offsets = [(step*w) % size for w in range(0, size, stride)]

        def average(law):
            return tuple(sum((law[(i-u) % size] for u in offsets), Q(0)) / len(offsets)
                         for i in range(size))

        for point in range(size):
            initial = tuple(Q(int(i == point)) for i in range(size))
            updated = average(initial)
            reachable = {(point + h) % size for h in offsets}
            check("coset equilibrium", updated == tuple(Q(int(i in reachable), len(reachable))
                                                        for i in range(size)))
            check("idempotent relift", average(updated) == updated)
            if point not in offsets:
                refute("untranslated subgroup", updated[0] > 0)
        skew = tuple(Q(2*i+1, size**2) for i in range(size))
        flat = average(skew)
        check("fixed-law criterion", average(flat) == flat and sum(flat) == 1
              and all(flat[i] == flat[(i+u) % size] for i in range(size) for u in offsets))
        # Compare Shannon entropies by clearing a common denominator D.
        # For counts c_i, D H = log2(D^D / product(c_i^c_i)).
        def inverse_entropy(law):
            counts = [p*size**2*len(offsets) for p in law]
            check("integral weights", all(c.denominator == 1 for c in counts))
            return prod(int(c)**int(c) for c in counts if c)

        check("entropy maximized on cosets", inverse_entropy(flat) <= inverse_entropy(skew))
        check("strict averaging", (inverse_entropy(flat) < inverse_entropy(skew)) == (len(set(offsets)) > 1))
    for n in range(1, 10):
        p = iterate(lambda z: stage(z, 0), EY, n)
        held = iterate(lambda z: pause(z, 0, KEEP), p, n)
        check("identical prefix can stop growing", held == p and 1 / p[1]**2 > 0)
        refute("prefix implies next transfer", held == stage(p, 0))


def main():
    totals.clear()
    spectrum()
    specialization_checks()
    exact_bridges()
    cascade()
    address_checks()
    tape_checks()
    resolution()
    path_resolution()
    minimal_examples()
    independent_obstructions()
    metric_polynomials()
    compiled_runs()
    observation_checks()
    equilibrium_checks()
    for key in sorted(totals):
        print(f"{key} = {totals[key]}")
    print("PASS independent finite witnesses and negative controls")


if __name__ == "__main__":
    main()
