"""Real-root certificates by interval Newton sums over Q."""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product

CENTRES = ((Q(43, 128), Q(73, 128)), (Q(91, 128), Q(21, 128)))
GAIN = Q(1, 1024)


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


@dataclass(frozen=True)
class Interval:
    lo: Q
    hi: Q

    def __post_init__(self):
        check(all(type(v) in (int, Q) for v in (self.lo, self.hi)), "inexact endpoint")
        check(self.lo <= self.hi, "reversed interval")

    def __add__(self, other):
        b = interval(other)
        return Interval(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __mul__(self, other):
        b = interval(other)
        values = [x * y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Interval(min(values), max(values))

    __rmul__ = __mul__

    def square(self):
        low = 0 if self.lo <= 0 <= self.hi else min(self.lo**2, self.hi**2)
        return Interval(low, max(self.lo**2, self.hi**2))


def interval(x):
    return x if isinstance(x, Interval) else Interval(x, x)


def det(matrix):
    if len(matrix) == 1:
        return matrix[0][0]
    return sum((-1)**j * entry * det([r[:j] + r[j+1:] for r in matrix[1:]])
               for j, entry in enumerate(matrix[0]))


def hermite_matrix(coefficients):
    """Monic input in descending order without its leading 1."""
    n = len(coefficients)
    check(1 <= n <= 5, "degree outside verifier range")
    c = [interval(x) for x in coefficients]
    s = [interval(n)]
    for k in range(1, 2*n-1):
        value = k * c[k-1] if k <= n else interval(0)
        s.append(-value + sum(-c[j-1] * s[k-j] for j in range(1, min(n, k-1)+1)))
    return [s[i:i+n] for i in range(n)]


def hermite(coefficients):
    matrix = hermite_matrix(coefficients)
    return [det([row[:r] for row in matrix[:r]]) for r in range(1, len(matrix)+1)]


def inertia(coefficients):
    """Point inertia (+, -, 0) by symmetric congruence, including zero pivots."""
    check(all(type(t) in (int, Q) for t in coefficients), "expected point polynomial")
    a = [[Q(v.lo) for v in row] for row in hermite_matrix(coefficients)]
    pos = neg = 0
    while a:
        n = len(a)
        pivot = next((i for i in range(n) if a[i][i]), None)
        if pivot is None:
            # All diagonals vanish. A nonzero off-diagonal supplies a
            # nonisotropic basis vector e_i + e_j by one congruence.
            pair = next(((i, j) for i in range(n) for j in range(i) if a[i][j]), None)
            if pair is None:
                break
            pivot, j = pair
            a[pivot] = [x+y for x, y in zip(a[pivot], a[j])]
            for row in a:
                row[pivot] += row[j]
        d = a[pivot][pivot]
        pos += int(d > 0)
        neg += int(d < 0)
        rest = [i for i in range(n) if i != pivot]
        a = [[a[i][j] - a[i][pivot]*a[pivot][j]/d for j in rest] for i in rest]
    return [pos, neg, len(a)]


def dimer(box, centre):
    x, y = (interval(t) + (-c) for t, c in zip(box, centre, strict=True))
    return hermite([0, GAIN**2 + (-x.square()) + (-y.square())])


def trimer(box):
    g, k, z = map(interval, box)
    return hermite([0, -2*g*k, -z])


def classify(minors):
    if all(t.lo > 0 for t in minors):
        return 1
    return -1 if any(t.hi < 0 for t in minors) else 0


def bisect(evaluate, box, depth, path=1):
    """Yield the DFS leaves. A single negative point ends the search."""
    check(type(depth) is int and depth >= 0, "invalid depth")
    middle = [Q(t.lo + t.hi, 2) for t in box]
    enclosure, point = evaluate(box), evaluate(middle)
    sign = 1 if classify(enclosure) == 1 else min(0, classify(point))
    if sign or not depth or all(t.lo == t.hi for t in box):
        yield path, sign, enclosure[-1].lo, point[-1].lo
        return
    j = max(range(len(box)), key=lambda k: box[k].hi - box[k].lo)
    cut = middle[j]
    for side, half in enumerate((Interval(box[j].lo, cut), Interval(cut, box[j].hi))):
        child = [*box]
        child[j] = half
        for leaf in bisect(evaluate, child, depth-1, 2*path + side):
            yield leaf
            if leaf[1] < 0:
                return


def crosscheck():
    unit = Interval(0, 1)
    quarter = Interval(0, Q(1, 4))
    cases = [
        (lambda b: dimer(b, CENTRES[0]), [unit]*2, 24),
        (lambda b: dimer(b, CENTRES[1]), [unit]*2, 24),
        (lambda b: dimer(b, CENTRES[0]), [quarter]*2, 24),
        (trimer, [Interval(1, Q(5, 4))]*2 + [quarter], 24),
        (trimer, [unit]*3, 24),
        (trimer, [quarter]*2 + [interval(0)], 4),
    ]
    rows = []
    for index, (evaluate, box, depth) in enumerate(cases):
        for path, sign, low, mid in bisect(evaluate, box, depth):
            rows.append((index, path, sign, Q(low), Q(mid)))
    return rows


@dataclass(frozen=True)
class Gaussian:
    real: Q
    imag: Q = Q(0)

    def __post_init__(self):
        check(all(type(v) in (int, Q) for v in (self.real, self.imag)), "inexact component")

    def __add__(self, other):
        z = gaussian(other)
        return Gaussian(self.real + z.real, self.imag + z.imag)

    __radd__ = __add__

    def __mul__(self, other):
        z = gaussian(other)
        return Gaussian(self.real*z.real - self.imag*z.imag,
                        self.imag*z.real + self.real*z.imag)

    __rmul__ = __mul__

    def bar(self):
        return Gaussian(self.real, -self.imag)


def gaussian(x):
    return x if isinstance(x, Gaussian) else Gaussian(x)


def matmul(a, b):
    return [[sum(x*y for x, y in zip(row, col, strict=True))
             for col in zip(*b, strict=True)] for row in a]


def check_model(h, eta, characteristic):
    # P is coordinate reversal. Check PT and self-adjointness for the Krein form.
    check(h == [[x.bar() for x in reversed(row)] for row in reversed(h)], "PT")
    check(gaussian(det(eta)) != Gaussian(0), "degenerate form")
    eh = matmul(eta, h)
    check(eh == [[x.bar() for x in col] for col in zip(*eh)], "Krein form")
    for t in range(len(h)+1):
        m = [[t * int(i == j) + (-1)*x for j, x in enumerate(row)]
             for i, row in enumerate(h)]
        check(det(m) == Gaussian(characteristic(t)), "characteristic polynomial")


def verify_models():
    # Interpolation on a tensor grid. Degrees in each parameter are at most
    # the matrix order (entries affine separately and form products quadratic).
    gain = Gaussian(0, GAIN)
    for x, y in [*product((-1, 1, 2), repeat=2), (0, 0)]:
        z = Gaussian(x, y)
        h = [[gain, z], [z.bar(), gain.bar()]]
        w = z if x or y else Gaussian(1)
        check_model(h, [[0, w], [w.bar(), 0]], lambda t: t*t + GAIN**2 - x*x - y*y)

    # Change basis by V = (I+J+i(I-J))/2. The real companion's reversal J
    # becomes both the parity and the Krein form in this basis.
    j = [[0, 0, 1], [0, 1, 0], [1, 0, 0]]
    u = Gaussian(Q(1, 2), Q(1, 2))
    v = [[u, 0, u.bar()], [0, Gaussian(1), 0], [u.bar(), 0, u]]
    adjoint = [[gaussian(x).bar() for x in row] for row in v]
    check(matmul(v, adjoint) == [[Gaussian(int(i == k)) for k in range(3)]
                                 for i in range(3)], "basis change")
    for a, b in product(range(4), repeat=2):
        h = [[0, 1, 0], [a, 0, 1], [b, a, 0]]
        check_model(matmul(matmul(v, h), adjoint), j, lambda t: t**3 - 2*a*t - b)


def grid_certificate(centre):
    results = {}
    for n in (16, 32, 64):
        grid = [Q(i, n-1) for i in range(n)]
        x2, y2 = [[(t-c)**2 for t in grid] for c in centre]
        minor = 4 * (min(x + y for x, y in product(x2, y2)) - GAIN**2)
        check(minor > 0, "grid intersects the broken phase")
        results[str(n)] = str(minor)
    return results


def run():
    verify_models()
    # Two conjugate pairs have positive discriminant. Sylvester needs all
    # leading minors, and repeated real roots must remain undecided.
    pairs = hermite([0, 5, 0, 4])
    check(pairs[-1].lo > 0 and classify(pairs) == -1, "two conjugate pairs")
    check(inertia([0, 5, 0, 4]) == [2, 2, 0], "quartic inertia")
    check(inertia([0, 0, -1]) == [2, 1, 0], "isotropic pivot")
    check(inertia([0, 0]) == [1, 0, 1], "singular inertia")
    check(classify(hermite([0, 0])) == 0, "double root")
    check(classify(hermite([0, -5, 0, 4])) == 1, "four real roots")
    records = []
    for centre in CENTRES:
        witness = dimer(centre, centre)[-1]
        check(witness.hi == -4*GAIN**2, "centre")
        signature = inertia([0, GAIN**2])
        check(signature == [1, 1, 0], "broken dimer inertia")
        coupled = [Interval(c+Q(1, 4096), c+Q(1, 2048)) for c in centre]
        minor = dimer(coupled, centre)[-1]
        check(minor.hi == -2*GAIN**2, "coupled subrectangle")
        records.append({"centre": list(map(str, centre)), "minor": str(witness.hi),
                        "inertia": signature,
                        "coupled_minor_upper": str(minor.hi),
                        "grid_minima": grid_certificate(centre)})

    leaves = crosscheck()
    cases = []
    for i, expected in enumerate((-1, -1, 1, 1, -1, 0)):
        rows = [row for row in leaves if row[0] == i]
        outcome = min(row[2] for row in rows)
        check(outcome == expected, "unexpected box classification")
        record = {"sign": outcome, "leaves": len(rows)}
        if outcome == -1:
            record.update(path=rows[-1][1], minor=str(rows[-1][4]))
        else:
            # Each level halves the cell, including on the z=0 face.
            check(sum(Q(1, 1 << (r[1].bit_length()-1)) for r in rows) == 1, "coverage")
            if outcome == 1:
                record.update(lower=str(min(row[3] for row in rows)))
        cases.append(record)
    return {"dimers": records, "boxes": cases}
