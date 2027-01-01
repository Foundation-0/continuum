"""Exact finite-operator certificates derived from mathematical data alone.

No other scripts or output files are read. All checks run in optimized mode.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, lcm


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def sign(a):
    return int(a > 0) - int(a < 0)


def form(a, x):
    return sum(s * t * v for s, row in zip(x, a) for t, v in zip(x, row))


def classify(a):
    """1 = PD, 0 = PSD singular, -1 = a negative direction, by congruence."""
    require(all(len(row) == len(a) for row in a) and
            all(tuple(row) == col for row, col in zip(a, zip(*a))), "symmetry")
    result = 1
    while a:
        p, *v = a[0]
        if p < 0 or (not p and any(v)):
            return -1
        if not p:
            result = 0
            a = [row[1:] for row in a[1:]]
        else:
            a = [[x - F(s * t, p) for t, x in zip(v, row[1:])]
                 for s, row in zip(v, a[1:])]
    return result


def congruent(u, d, scale=1):
    """U(scale I - MM*)U* = scale UU* - (DUD)(DUD)*, no inversion."""
    return [[sum(v * w * (scale - x * y * t**2)
                 for v, w, t in zip(left, right, d))
             for y, right in zip(d, u)] for x, left in zip(d, u)]


def transport(edges):
    """Integrate U'(t) = N U(t) backward in row index, evaluated at t=1."""
    n = len(edges)+1
    u = diag([F(1)]*n)
    for i in reversed(range(n-1)):
        for j in range(i+1, n):
            # The next row entry is a monomial of degree j-i-1.
            u[i][j] = F(edges[i]*u[i+1][j], j-i)
    return u


def pencil(u, rates, factor=1, bridge=False):
    """Leibniz expansion in z of the preceding congruence at d_i=z^rates_i."""
    n = len(u)
    # Store the bivariate monomial z^i w^j at i+8192j. In the bridge test
    # a path crossing the middle edge contributes one power of w.
    require(4*n*max(rates) < 8192, "monomial packing")
    def code(i, j, k):
        return 8192*(int(i < 3 <= k)+int(j < 3 <= k)) if bridge else 0

    # Sum over partial column matchings. Scale first to use integer arithmetic.
    h = lcm(*(x.denominator for row in u for x in row))
    a = [[int(x*h) for x in row] for row in u]
    partial = {0: {0: 1}}
    for i, left in enumerate(a):
        layer = {}
        for j, right in enumerate(a):
            weights = [(code(i, j, k), rates[i] + rates[j] + 2*rates[k], x*y)
                       for k, (x, y) in enumerate(zip(left, right)) if x*y]
            for mask, old in partial.items():
                if mask & (1 << j):
                    continue
                parity = (-1)**((mask >> (j+1)).bit_count())
                acc = layer.setdefault(mask | (1 << j), {})
                for tag, shift, mass in weights:
                    for exp, value in old.items():
                        exp += tag
                        inc = parity * mass * value
                        acc[exp] = acc.get(exp, 0) + inc
                        acc[exp+shift] = acc.get(exp+shift, 0) - factor*inc
        partial = layer
    coeff = partial[(1 << n)-1]
    return {i: F(c, h**(2*n)) for i, c in coeff.items() if c}


def transformed(coeff, n, scale):
    # Horner in (1+h), evaluating (1+h)^n P(1/(1+h)) in ascending powers.
    a = [int(scale * coeff.get(0, 0))]
    for i in range(1, n+1):
        a = [a[0] + int(scale * coeff.get(i, 0)),
             *(x+y for x, y in zip(a, a[1:])), a[-1]]
    return a[::-1]


def variations(coeff):
    scale = lcm(*(x.denominator for x in coeff.values()))
    row = [sign(c) for c in transformed(coeff, max(coeff), scale)]
    nz = [s for s in row if s]
    return sum(a != b for a, b in zip(nz, nz[1:])), row


def check_bands(u, rates, base, last, gain, expected=None):
    poly = pencil(u, rates)
    count, row = variations(poly)
    if expected is not None:
        require(row == expected, "all transformed signs")
    require(max(poly) == 4 * sum(rates) and poly[0] == 1, "end coefficients")
    decisions = []
    for k in range(1, last+1):
        z = base**k
        damping = [z**r for r in rates]
        result = classify(congruent(u, damping))
        value = sum(c * z**i for i, c in poly.items())
        if len(rates) == 3:
            x, y, t = damping
            a = u[0][1]*y*(x-y)
            b = u[1][2]*t*(y-t)
            c = t*(u[0][2]*(x-t)-u[0][1]*u[1][2]*(y-t))
            h, j, l = (1-d**4 for d in damping)
            left, right, cross = h*j-a*a, j*l-b*b, j*c+y*y*a*b
            require(j*value == left*right-cross**2, "three-mode Schur coupling")
            require((result >= 0) == (min(left, right) >= 0 and left*right >= cross**2),
                    "adjacent slacks and cross term")
        s = sign(value)
        require(result == s == (-1 if k in gain else 1), ("dwell", rates, k))
        decisions.append(s)
    # Each change costs >= 1 root. Equality forces all roots simple,
    # no unseen contacts or extra windows, even beyond the final sample.
    require(count == sum(x != y for x, y in zip(decisions, decisions[1:])),
            "Descartes budget must be exhausted")
    require(decisions[0] == decisions[-1] == 1, "safe outer components")
    return poly


def controls():
    check_bands(transport([F(4, 3)]), (9, 1), F(99, 100), 18, set(range(4, 18)))
    # At the descending small-time threshold the endpoint root is triple.
    boundary = pencil(transport([F(3, 2)]), (9, 1))
    require([sum(c*comb(i, k) for i, c in boundary.items()) == 0
             for k in range(4)] == [True, True, True, False], "endpoint multiplicity")
    p = check_bands(transport([F(7, 3)]*2), (11, 4, 1),
                    F(32, 33), 14, {2, *range(8, 14)},
                    [1]*41 + [-1]*9 + [1]*8 + [-1]*3 + [1] + [0]*3)
    check_bands(((1, 4, 7), (0, 1, 5), (0, 0, 1)), (5, 2, 1), F(24, 25),
                22, {2, *range(5, 22)},
                [1]*13 + [-1]*11 + [1]*3 + [-1]*2 + [1] + [0]*3)
    require(variations(p)[0] == 4, "unequal gaps defeat a single band")
    # P A (I-P)=0 does not give AP=PA.
    x = ((1, 0), (1, 1))
    p = diag([1, 0])
    require(mm(mm(p, x), diag([0, 1])) == diag([0, 0]) and
            mm(p, x) != mm(x, p), "invisible lower block")
    # Without a tail hypothesis, one measured coordinate is consistent
    # with two incompatible full-space stability decisions.
    for last in (F(1, 2), 2):
        op = diag([F(1, 2), last])
        require(mm(p, op) == diag([F(1, 2), 0]) and
                classify(diag([1-v*v for v in (F(1, 2), last)])) == sign(1-last),
                "hidden mode")
    # A delayed rank-one excursion returns after two steps only.
    swap = [[0, 1], [1, 0]]
    require(mm(p, mm(swap, p)) == diag([0, 0]) and
            mm(p, mm(mm(swap, swap), p)) == p, "intermediate localization")
    # The sign in the real part of (I-ihA)(I-ihA)^t is minus. Represent
    # complex entries by two rational matrices, with A a square-zero shear.
    shear = [[0, 2], [0, 0]]
    gram = mm(shear, transpose(shear))
    require(mm(shear, shear) == diag([0, 0]) and gram == diag([4, 0]) and
            1-gram[0][0] < 0 < 1+gram[0][0], "transpose versus adjoint")
    for n in (2, 8, 32):
        eps = F(1, n)
        require((1 - eps * n)**2 == 0 < F(1, 4) == (1 - eps * n/2)**2,
                "high frequency cancellation versus cutoff contact")
    print("Controls PASS | 1,2,2 bands | noncommutation | high frequency")


def inertia(a):
    """Count negative squares when elimination encounters no zero pivot."""
    neg = 0
    while a:
        p, *v = a[0]
        require(p != 0, "inertia requires nonzero pivots")
        neg += int(p < 0)
        a = [[x - F(s * t, p) for t, x in zip(v, row[1:])]
             for s, row in zip(v, a[1:])]
    return neg


def bracket(u, rates, base, k, scale=1, bits=128):
    """Rigorous dyadic bracket for the shifted defect, even at huge powers.

    Each of four damping factors changes by at most 1/L. On [0,1]
    the error in each product is <=4/L. The row-sum bound below
    sandwiches the true symmetric matrix in Loewner order.
    """
    L = 1 << bits
    z = base**k
    d = [F((L * z.numerator**r) // z.denominator**r, L) for r in rates]
    A = congruent(u, d, scale)
    bound = F(4, L) * len(u) * max(sum(x*x for x in row) for row in u)
    if bits == 80:
        bound = F(4, L)*sum(x*x for row in u for x in row)
    counts = [inertia([[x + (shift if i == j else 0) for j, x in enumerate(row)]
                       for i, row in enumerate(A)]) for shift in (-bound, bound)]
    require(counts[0] == counts[1], ("inconclusive interval", k))
    return counts[0]


def connected():
    rates = (176, 64, 16, 11, 4, 1)
    s = F(7, 3)
    u = transport((s, s, F(1, 1024), s, s))
    ks = (1, 2, 3, 10, 15, 32, 48, 160, 240)
    counts = [bracket(u, rates, F(511, 512), k) for k in ks]
    poly = pencil(u, rates)
    count, row = variations(poly)
    require(counts == [0, 1, 0, 1, 0, 1, 0, 1, 0], "witness inertia")
    edges = [i for i in range(1, len(row)) if row[i] != row[i-1]]
    require(row[0] == 1 and row[-1] == 0 and count == 8 and max(poly) == 1088
            and len(poly) == 901
            and edges == [724, 857, 996, 1047, 1059, 1070, 1078, 1082, 1083],
            "connected Descartes signs")
    # Recover exact bridge dependence by computing the bivariate determinant.
    packed = pencil(u, rates, bridge=True)
    require({key//8192 for key in packed} == {0, 2, 4, 6}, "even sextic")
    parts = [{key % 8192: c for key, c in packed.items() if key//8192 == 2*i}
             for i in range(4)]
    require(all(max(p) <= 1088 for p in parts), "partial degrees")
    require(all(sum(p.get(i, 0) for p in parts) == poly.get(i, 0)
                for i in range(1089)), "specialization at w=1")
    denom = lcm(*(x.denominator for x in packed.values()))
    rows = [transformed(p, 1088, denom) for p in parts]
    for i, (a, b, c, d) in enumerate(zip(*rows)):
        # x=w^2=t/(1+t), multiply the cubic by (1+t)^3.
        require([sign(x) for x in (a, 3*a+b, 3*a+2*b+c, a+b+c+d)] == [row[i]]*4,
                ("bridge interval", i))
    sensitivity = [(F(abs(b)+abs(c)+abs(d), abs(a)), i)
                   for i, (a, b, c, d) in enumerate(zip(*rows)) if a]
    largest, runner_up = sorted(sensitivity, reverse=True)[:2]
    require(largest[1] == 1059 and largest[0] > runner_up[0] and
            F(1, 100) < largest[0] < F(1, 64), "bridge coefficient sensitivity")
    # Separate all eight simple contacts into open unit intervals.
    cuts = (1, 2, 7, 12, 17, 44, 121, 207)
    uncoupled = transport([s, s, 0, s, s])
    for i, k in enumerate(cuts):
        for j in (0, 1):
            for endpoint in (u, uncoupled):
                for bits in (80, 128):
                    require(bracket(endpoint, rates, F(511, 512), k+j, bits=bits) == (i+j) % 2,
                            ("unit root enclosure", k, j))
    # Direct conjugation at 1/2, checked against the entire sparse polynomial.
    d = diag([F(1, 2**r) for r in rates])
    inverse = transport([-s, -s, -F(1, 1024), -s, -s])
    explicit = mm(mm(inverse, d), mm(u, d))
    gram = mm(transpose(explicit), explicit)
    work = [[int(i == j)-x for j, x in enumerate(row)] for i, row in enumerate(gram)]
    value = F(1)
    while work:
        pivot, *first = work[0]
        value *= pivot
        work = [[x-r[0]*y/pivot for y, x in zip(first, r[1:])] for r in work[1:]]
    require(value == sum(v*F(1, 2**i) for i, v in poly.items()), "direct determinant")
    # Geometric block placement: 14/16 < 1, and no shared rates.
    require(14 < 16 and min(rates[:3]) > max(rates[3:]) and
            all(u[i][i+1] != 0 for i in range(5)), "distinct and connected")
    # An unrestricted connector destroys safety at dwell one. The two
    # adjacent coordinates alone already witness the full-chain gain.
    z = F(511, 512)
    require(128*z**11*(z**11-z**16) > 1 and
            classify(congruent(transport([128]), (z**16, z**11))) == -1,
            "large connector spoils the first safe sample")
    # Coincident time scales instead give just the two original bands.
    twin = transport([s, s, 0, s, s])
    for k in (1, 2, 3, 7, 8, 13, 14):
        require(bracket(twin, (11, 4, 1)*2, F(32, 33), k) ==
                (2 if k in (2, 8, 13) else 0), "overlap and even determinant")
    print("Connected PASS | degree 1088 | integer gain 2, 8-12, 18-44, 122-207")


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def diag(d):
    return [[x if i == j else 0 for j in range(len(d))] for i, x in enumerate(d)]


def transpose(a):
    return list(zip(*a))


def binomial_lift(m, r, t, q):
    # Work in sums of binary words of Hamming weight i. Absorb the shear
    # into coordinate i by multiplying it by alpha^i, alpha^2=q.
    idx = range(m+1)
    u = [[comb(m-i, j-i) if i <= j else 0 for j in idx] for i in idx]
    v = [[(-1)**(j-i)*u[i][j] if i <= j else 0 for j in idx] for i in idx]
    d = diag([r**(m-i)*t**i for i in idx])
    mat = mm(mm(v, d), mm(u, d))
    expected = [[u[i][j] * (r*r)**(m-j) * (t*(r-t))**(j-i) * (t*t)**i
                 if i <= j else 0 for j in idx] for i in idx]
    require(mat == expected, "symmetric power product")
    weight = diag([F(comb(m, i), q**i) for i in idx])
    gram = mm(mm(transpose(mat), weight), mat)
    return classify([[x-y for x, y in zip(a, b)] for a, b in zip(weight, gram)])


def ratio(m, x, j):
    # Squared ratio for edge j, after keeping the generator normalization fixed.
    return F(x*(x+m)*(j+1)*(m-j), m*m*(x+j)*(x+j+1))


def defect_derivative(u, inverse, rates, weights):
    """Differentiate W - M^t W M at D = I using both damping factors."""
    require(mm(inverse, u) == diag([1]*len(u)), "inverse at zero dwell")
    conjugate = mm(inverse, mm(diag(rates), u))
    # -M'(0) = U^{-1} diag(rates) U + diag(rates).
    for j, rate in enumerate(rates):
        conjugate[j][j] += rate
    half = mm(diag(weights), conjugate)
    return [[x+y for x, y in zip(row, col)] for row, col in zip(half, zip(*half))]


def symmetric():
    for r, t in ((F(1, 2), F(1, 4)), (F(3, 5), F(5, 13)), (F(1, 4), F(1, 2))):
        q0 = (1-r**4)*(1-t**4)/(t*(r-t))**2
        for m in range(1, 9):
            for i in (-1, 0, 1):
                require(binomial_lift(m, r, t, q0*(1+F(i, 32))) == -i,
                        ("lift norm boundary", m, i))
    # In the positive Pascal basis, the defect derivative has negative links.
    for m in range(1, 13):
        a, h = 64, 17
        rates = [a+j*h for j in range(m+1)]
        edges = list(range(m, 0, -1))
        u, inverse = transport(edges), transport([-x for x in edges])
        critical = F(16*a*(a+m*h), m*h*h)
        for off in (-1, 0, 1):
            q = (critical + F(off, 1000))/m
            w = [F(comb(m, j), q**j) for j in range(m+1)]
            g = diag([4*(a+j*h)*v for j, v in enumerate(w)])
            for j in range(m):
                g[j][j+1] = g[j+1][j] = -h*(m-j)*w[j]
            require(g == defect_derivative(u, inverse, rates, w), "signed Pascal derivative")
            require(classify(g) == -off, "sharp small-time obstruction")
            if off == 0:
                t0 = F(4*a, m*h)
                null = [t0**j for j in range(m+1)]
                require(q == t0*(t0+4) and mm(g, transpose([null])) == [[0]]*(m+1),
                        "positive kernel at critical shear")
        if m in (2, 3):
            edge = min(F(16*m*(a+j*h)*(a+(j+1)*h), h*h*(j+1)*(m-j))
                       for j in range(m))
            require(critical/edge == {2: F(7, 9)**2, 3: F(115, 243)}[m],
                    "two distinct ratios")
            if m == 2:
                require((critical, edge) == (F(224, 17)**2, F(288, 17)**2),
                        "absolute scales")
    for m in range(2, 65):
        t = m//2
        endpoint = F((t+1)*(m-t+1), 2*(2*t*(m-t)+m))
        require(endpoint > F(1, 4), "strict universal bound")
        if m % 2 == 0:
            require(max(F((j+1)*(m-j), m*m) for j in range(m)) == endpoint,
                    "even limit")
        for i in range(1, (m+1)//2):
            x = F(m*(i+1), m-2*i)
            peak = F((i+1)*(m-i+1), 2*(2*i*(m-i)+m))
            require(peak >= endpoint and (peak == endpoint) == (i == t),
                    "successive switch values")
            for offset in (-1, 0, 1):
                y = x + F(offset, 100)
                n, d = y.numerator, y.denominator
                v = [F(n*(n+m*d)*(j+1)*(m-j), m*m*(n+d*j)*(n+d*(j+1)))
                     for j in range(m)]
                highest = max(v)
                winners = {j for j, a in enumerate(v) if a == highest}
                require(winners == {-1: {i-1}, 0: {i-1, i}, 1: {i}}[offset],
                        "adjacent bottleneck")
                if offset == 0:
                    require(max(v) == peak, "switch evaluation")
    require(ratio(3, 6, 1) == F(3, 7), "odd minimum")
    # At the critical shear for the weighted m=3 generator, replacing its
    # middle coefficient 2/sqrt(3) by 1 makes the tangent strictly PD.
    s2 = F(16*64*115, 3*17**2)
    flat = diag([4*(64+17*j)/s2**j for j in range(4)])
    for j in range(3):
        flat[j][j+1] = flat[j+1][j] = -17/s2**j
    require(flat == defect_derivative(transport([1]*3), transport([-1]*3),
                                      [64, 81, 98, 115], [1/s2**i for i in range(4)]),
            "signed flat derivative")
    require(classify(flat) == 1, "flat generator counterexample")
    # A reversed rate pair gains below the formula for ascending rates.
    rb = F(99, 100)**4
    require(F(4, 3)**2 < F(16*9, 8**2) and
            classify(congruent(transport([F(4, 3)]), (rb**9, rb))) < 0 and
            classify(congruent(transport([F(4, 3)]), (rb, rb**9))) > 0,
            "direction of progression")
    require(F(224, 17) < 14 < F(288, 17) and 4*81*98 < 224**2,
            "adjacent miss and wrong generator")
    require(classify(congruent(transport([2, 2]), (F(1, 2),)*3)) == 1 and
            classify(congruent(transport([2, 2]), (1, F(1, 2), F(1, 4)))) < 0,
            "repeated rates versus zero first rate")
    for k in (2, 8):
        t = F(32, 33)**k
        x, y, z = t**11, t**4, t
        for pair in ((x, y), (y, z)):
            require(classify(congruent(transport([F(7, 3)]), pair)) == 1,
                    "strict adjacent contraction inside a gain band")
    print("Symmetric PASS | powers 1-8 | tangent 1-12 | all switches m=2..64")


def planar():
    # Solve UT = DUD by back substitution, with the proposed data.
    u = transport([4])
    d = diag([F(1, 2), F(1, 4)])
    rhs = mm(d, mm(u, d))
    mat = [[x-4*y for x, y in zip(*rhs)], rhs[1]]
    require(mat == [[F(1, 4), F(1, 4)], [0, F(1, 16)]], "right damping")
    return mat


def det2(a):
    return a[0][0]*a[1][1] - a[0][1]*a[1][0]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def average(values, level):
    span = len(values) >> level
    return [F(sum(values[i:i+span]), span)
            for i in range(0, len(values), span) for _ in range(span)]


def horizon():
    m = planar()
    a = mm(m, transpose(m))
    tr, det = trace(a), det2(a)
    require(tr == F(33, 256) and tr*tr-4*det == F(1025, 256**2),
            "eigenvalue discriminant")
    require(classify(congruent(transport([4]), (F(1, 2), F(1, 4)), F(1, 4))) == 1,
            "weighted planar contraction")
    for shear in (6, 7):
        require(classify(congruent(transport([shear]), (F(1, 2), F(1, 4)), F(1, 4))) ==
                (1 if shear == 6 else -1), "weighted planar examples")
    for j in (0, 1):
        K = F(126983+j, 10**6)
        require(classify(congruent(transport([4]), (F(1, 2), F(1, 4)), K)) == 2*j-1,
                "K enclosure")
    square = mm(m, m)
    gram2 = mm(square, transpose(square))
    require(classify([[F(i == j, 64)-x for j, x in enumerate(row)]
                      for i, row in enumerate(gram2)]) == 1
            and F(1, 64) < F(126983, 10**6)**2, "fixed-link gap")
    # Critical s^2 computed on the cleared 16 M with norm cap 8.
    cap = F((64-16)*(64-1), 64)
    require(cap == F(189, 4), "critical weighted shear")
    for delta in (-1, 0, 1):
        q = cap+delta
        require(classify([[48, -4], [-4, F(63, q)-1]]) == -delta, "scaled pivot")
    # Cayley-Hamilton on the singular-value squares versus physical products.
    path = diag([1, 1])
    older, old = 2, tr
    for k in range(1, 10):
        path = mm(m if k % 2 else transpose(m), path)
        gram = mm(transpose(path), path)
        require((trace(gram), det2(gram)) == (old, det**k), "alternating sharpness")
        if k == 2:
            fixed = mm(m, m)
            require(trace(mm(fixed, transpose(fixed))) < old, "fixed links lose alignment")
        older, old = old, tr*old-det*older
    # Compare time-by-time errors on literal grid functions. Every location
    # at a given Haar level has the same energy, so one location suffices.
    cells = 32
    waves = [[1]*cells]
    for ell in range(1, 6):
        width = cells >> ell
        waves.append([1]*width + [-1]*width + [0]*(cells-2*width))
    for level in range(4):
        for ell, wave in enumerate(waves):
            require(average(wave, level) == (wave if ell <= level else [0]*cells),
                    "Haar shell cutoff")
    detail = [1, -1]
    require(average(detail, 0) == [0, 0] and
            average([a*b for a, b in zip(detail, detail)], 0) == [1, 1],
            "spatial sign destroys closure")
    require(average(list(map(abs, detail)), 0) != list(map(abs, average(detail, 0))),
            "a spatially constant nonlinear link can create a mean")
    require(4*F(3, 4)**2 == F(9, 4) > 4*F(1, 2)**2 == 1,
            "one scalar edge above the link cap defeats the claimed energy bound")
    for N, L, eta, theta in product(range(4), range(3), (1, 2, 4), (1, 3)):
        for link in (F(0), F(1, 4), F(1, 2), F(3, 4), F(1)):
            G = 4*link**2
            errors = []
            for k in range(N+4):
                # Push each initial shell independently, count discarded cells.
                retained = max((F(4**(j+k)*link**(2*k), 4**j) for j in range(N+1)
                                if j+k <= N), default=0)
                require(retained == (G**k if k <= N else 0), "finite shift extinction")
                observed = max(F(4**(j+k)*link**(2*k), (4*eta)**j * theta**ell)
                               for ell in range(6) for j in range(N+2)
                               if j+k > N or ell > L)
                exact = G**k * max(F(1, eta**max(0, N+1-k)), F(1, theta**(L+1)))
                require(exact == observed, "two cutoff directions")
                errors.append(observed)
            if G <= 1:
                require(max(errors) == max(max(G, F(1, eta))**(N+1), F(1, theta**(L+1))),
                        "horizon supremum")
            else:
                require(errors[-1] > errors[-2] > 1, "unbounded outward trajectory")
    # Extra weighted frontier for the three-mode dwell example.
    s = F(7, 3)
    u = transport([s, s])
    base = F(32, 33)
    counts = [bracket(u, (11, 4, 1), base, k, F(1, 4)) for k in range(1, 33)]
    require(counts == [2]*5 + [1]*26 + [0], "weighted dwell decisions")
    p4 = pencil(u, (11, 4, 1), factor=4)
    require(variations(p4) == (3, [1]*26 + [-1]*30 + [1]*8 + [-1]),
            "weighted continuous root count")
    for k, wanted in zip((0, 1, 10, 31, 32), ("-+-", "--+", "++-", "++-", "+++")):
        x, y, z = (base**(k*i) for i in (11, 4, 1))
        direct = [[x*x, s*y*(x-y), s*s*z*(x+z-2*y)/2],
                  [0, y*y, s*z*(y-z)], [0, 0, z*z]]
        gram = mm(transpose(direct), direct)
        h = [[int(i == j)-4*v for j, v in enumerate(row)] for i, row in enumerate(gram)]
        minors = (h[0][0], det2(h), sum((-1)**i * h[0][i] *
                  det2([row[:i]+row[i+1:] for row in h[1:]]) for i in range(3)))
        require("".join({-1: "-", 0: "0", 1: "+"}[sign(x)] for x in minors) == wanted,
                "original leading minors")
    require(sum(p4.values()) == -27 and
            [bracket(u, (11, 4, 1), base, k, F(1, 4))
             for k in (0, 1, 10, 31, 32)] == [3, 2, 1, 1, 0], "weighted inertia")
    for k in (32, 33):
        x, y, z = (base**(k*i) for i in (11, 4, 1))
        upper = x**4+(1+s*s)*y**4+(1+s*s+s**4/4)*z**4
        require((4*upper < 1) == (k == 33), "Frobenius tail onset")
    print("H PASS | b=4 critical squared shear 189/4 | three-mode safe k>=32")


def chain(n, h2, shift=0, e=0):
    # Construct the full extremal chain, including both head coordinates.
    g = mm(planar(), transpose(planar()))
    rows = diag([1-shift-e]*2 + [F(5, 2)-shift]*(2*n))
    for i, j in product(range(2), repeat=2):
        rows[i][j] -= h2*g[i][j]
    for i in range(2*n):
        rows[i][i+2] = rows[i+2][i] = -1
    return rows


def continuant(n, d):
    # Determinant of the scalar tail and its first cofactor by matching size.
    return sum((-1)**j*comb(n-j, j)*d**(n-2*j) for j in range(n//2+1))


def barrier_chain():
    for n in range(1, 17):
        den = continuant(n, F(5, 2))
        g = continuant(n-1, F(5, 2))/den
        require(g == F(2*(4**n-1), 4**(n+1)-1) < F(1, 2), "finite tail cost")
        for head in (F(-1), F(0), F(1, 4), F(7, 16), g-F(1, 10**8), g, g+F(1, 10**8)):
            require((head <= g) == (4**n*(2-4*head) >= 2-head),
                    "first failed depth inequality")
        require(den == F(4**(n+1)-1, 3*2**n), "matching count")
        # At infinite contact every finite scalar chain is PD, yet the
        # vector with geometric entries has energy precisely 2^(-2n-1).
        test = [F(1, 2**j) for j in range(n+1)]
        sharp = diag([F(1, 2)]+[F(5, 2)]*n)
        for i in range(n):
            sharp[i][i+1] = sharp[i+1][i] = -1
        require(classify(sharp) == 1 and form(sharp, test) == F(1, 2**(2*n+1)),
                "no positive uniform gap at limiting contact")
    for n, floor_h2, floor_gap, det_head in (
            (2, 4125015, 12548, F(925, 112896)), (3, 3983838, -1569, F(-1891, 1849600))):
        A = chain(n, 4)
        require(classify(A) == (1 if n == 2 else -1), "first failing length")
        cost = continuant(n-1, F(5, 2))/continuant(n, F(5, 2))
        require(det2([[A[0][0]-cost, A[0][1]], [A[1][0], A[1][1]-cost]]) == det_head,
                "compressed determinant")
        for j in (0, 1):
            h2, lam = F(floor_h2+j, 10**6), F(floor_gap+j, 10**6)
            for rows in (chain(n, h2), chain(n, 4, lam)):
                require(inertia(rows) == j, "full matrix millionth enclosure")
    for j in (0, 1):
        require(classify(chain(0, F(3937515+j, 10**6), e=F(1, 2))) == 1-2*j,
                "infinite h^2 enclosure")
    require(classify(chain(2, 4, e=F(1, 100))) == 1, "interval error and shear")
    # Test shifted compression against full matrices including singular cases.
    for n, lam, h2, e in product(range(6), (F(-1, 3), F(0), F(2, 5)),
                                 (0, F(9, 4), 4, 5), (0, F(1, 10))):
        d = F(5, 2)-lam
        g = continuant(n-1, d)/continuant(n, d) if n else 0
        require(classify(chain(n, h2, lam, e)) == classify(chain(0, h2, lam+g, e)),
                "all diagonal shifts must include the tail")
    # Explicit scalar block attacks, each changing one budget or structural rule.
    for delta in (-1, 0, 1):
        require(classify([[F(2, 5)+F(delta, 100), -1], [-1, F(5, 2)]]) == delta,
                "scalar head margin including equality")
    require(classify([[F(1, 2), -1], [-1, F(5, 2)]]) == 1 and
            classify([[F(1, 2), -1], [-1, 1]]) == -1 and
            classify([[F(1, 2), -2], [-2, F(5, 2)]]) == -1,
            "tail floor and link cap")
    require(classify([[1, -1, -1], [-1, F(5, 2), -1], [-1, -1, F(5, 2)]]) == -1
            and classify([[1, -1, 0], [-1, F(5, 2), -1], [0, -1, F(5, 2)]]) == 1,
            "long edge bypass")
    half, d = F(1, 2), F(5, 2)
    require(classify([[half, -1], [-1, 2]]) == 0 and
            classify([[half-F(1, 10), -1], [-1, d]]) == 0 and
            det2([[half, -F(9, 8)], [-F(9, 8), d]]) == -F(1, 64), "scalar nulls")
    corner = [[half, -1, -F(1, 4)], [-1, d, -1], [-F(1, 4), -1, d]]
    reduced = [[x-y*z/half for x, y in zip(row[1:], corner[0][1:])]
               for row, z in zip(corner[1:], corner[0][1:])]
    require(half*det2(reduced) == -F(17, 32), "weak corner bypass")
    oblique = [[1, -3], [0, 0]]
    head = [[half, F(1, 4)], [F(1, 4), half]]
    require(classify(head) == 1 and mm(oblique, oblique) == oblique and
            mm(oblique, head)[0][0] == -F(1, 4), "oblique projection")
    # If the return coupling is independent, the symmetric part sees
    # an average of both links. Bounding only the forward one fails.
    nonsym = [[1, -1], [-3, F(5, 2)]]
    require(form(nonsym, [1, 1]) < 0 and
            classify([[1, -1], [-1, F(5, 2)]]) == 1, "one-sided link bound")
    require(classify(chain(0, 0, e=2)) == -1 and classify(chain(0, 0)) == 1,
            "head error bound")
    # Positive compression can conceal a negative complementary eigenvalue.
    require(classify([[F(1, 2)]]) == 1 and classify(diag([F(1, 2), -1])) < 0,
            "omitted tail")
    require(classify([[0, 1], [1, 0]]) == -1 and classify([[0, 0], [0, 1]]) == 0,
            "singular compression requires kernel compatibility")
    print("B PASS | Schur n=2,3 | full gaps and h^2 in open millionth intervals")


def window(c, p, noise, start, peak, end):
    """A continuous triangular path traverses every prefix peak in [start,peak]."""
    if not 0 <= start <= peak or not 0 <= end <= peak:
        return False
    z = max(start, min(peak, F(1, 2*c)))
    return (z <= c*(start+noise+z*z) and end <= p*start + c*(noise+peak*peak))


def trapped(c, p, noise, r):
    # If the parabola has no forbidden interval any high peak can be reached.
    # Otherwise compare its first root with the largest allowed peak, using
    # a signed square-root comparison rather than floating point roots.
    disc = 1-4*c*c*(r+noise)
    if disc <= 0:
        return False
    target = 1-2*c*(c+1-p)*r
    return target <= 0 or disc >= target**2


def nonlinear():
    for c, p in product((1, F(3, 2), 3), (0, F(1, 5), F(2, 3), F(9, 10))):
        t = c+1-p
        peak = F(1-p, 2*c*t)
        r = peak/t
        budget = peak**2
        require(window(c, p, budget, r, peak, r), "sharp triangular window")
        require(c*(r+budget+peak**2) == peak and p*r+c*(budget+peak**2) == r,
                "both constraints active")
        for j in range(1, 41):
            a = r*F(j, 10)
            limit = F(1-p, c)*a - t*t*a*a
            require(limit == budget-(t*(a-r))**2, "noise optimum")
            for noise in (0, budget/2, budget, budget*F(101, 100), max(F(0), limit)):
                corner = (c, p, noise, a) == (1, 0, 0, F(1, 4))
                require(trapped(c, p, noise, a) == (noise <= limit and not corner),
                        "admissible radii")
                if noise > budget:
                    # Concrete escape beyond the optimal budget at every tested radius.
                    inc = (noise-budget)/4
                    if 2*c*(t*a+inc) >= 1:
                        top = 2+a
                    else:
                        top = t*a+inc
                    require(window(c, p, noise, a, top, a+inc), "continuous escape")
    p, r, peak, noise = F(1, 5), F(10, 81), F(2, 9), F(4, 81)
    require(trapped(1, p, noise, r) and window(1, p, noise, r, peak, r),
            "canonical contact")
    require(window(1, p, F(5, 81), r, peak, F(11, 81)), "one-step escape")
    jump = (0, 1)
    require(not window(1, p, 0, 0, 1, 1) and
            all(z <= z*z for z in jump) and jump[-1] <= p*jump[0] + max(jump)**2,
            "a jump passes both isolated checks at zero noise")
    require(window(1, 0, 0, F(1, 4), 1, 1), "double root gives no obstruction")
    require(window(1, 1, 0, r, r+r*r, r+r*r), "loss of endpoint damping")
    require(peak > r and not window(1, p, noise, r, peak, peak),
            "peak control alone does not trap the endpoint")
    # Counterexamples outside the parameter range.
    require(F(3, 16) > F(1, 9) and
            window(F(1, 2), F(3, 4), F(3, 16), F(1, 4), F(1, 4), F(1, 4))
            and not window(F(1, 2), F(3, 4), F(3, 16), F(1, 4), F(1, 3), 0),
            "C below one, peak alone traps")
    require(window(1, -3, F(4, 25), 0, F(1, 5), F(1, 5))
            and window(1, -3, F(4, 25), F(1, 5), 2, 2), "negative p escape")
    print("D PASS | radius 10/81 | peak 2/9 | noise 4/81 | double root escapes")



def rank_certificate():
    """Rebuild the three manuscript matrices directly from their symbols."""
    prime = 10007
    require(all(prime % j for j in range(2, 101)), "field modulus")
    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))

    def basis(a, b):
        return (((a*a, a*b, 0), (a*b, b*b, 0), (0, 0, -a*a-b*b)),
                ((0, 0, a), (0, 0, b), (a, b, 0)))

    def triples(d):
        return [(i, j, d-i-j) for i in range(d+1) for j in range(d+1-i)]

    hub = basis(0, 1)
    def cubic(x):
        rho = dot(x, x)
        for a, b in product(hub, basis(4, 3)):
            ax, bx = ([dot(row, x) for row in t] for t in (a, b))
            pol = (105*dot(x, ax)*dot(x, bx) - 60*rho*dot(ax, bx)
                   + 6*rho*rho*sum(dot(r, s) for r, s in zip(a, b)))
            for i, j, k in triples(3):
                yield pol * x[0]**i * x[1]**j * x[2]**k

    e3 = (0, 0, 1)
    dirs = [(1, 0, 0), (0, 1, 0), e3, (1, 1, 0), (1, 0, 1), (0, 1, 1)]

    def taylor(x, a, b, v):
        # Invert the quadratic denominator by coefficient division over Q.
        den = [dot(x, x), 2*dot(v, x), dot(v, v)]
        left, right = ([form(t, x), 2*sum(xi*dot(row, v) for xi, row in zip(x, t)),
                        form(t, v)] for t in (a, b))
        quot = []
        for k in range(3):
            target = dot(left[:k+1], right[k::-1])
            quot.append(F(target-dot(den[1:k+1], quot[::-1]), den[0]))
        return quot[2]

    def gates(x, pair):
        for a, b, v in product(hub, pair, dirs):
            val = dot(x, x)**3*(taylor(x, a, b, v)-taylor(e3, a, b, v))
            require(val.denominator == 1, "integral cleared symbol")
            yield val.numerator

    def evaluate(x, kind):
        if kind == 0:
            return list(cubic(x))
        cols = list(gates(x, basis(2, 1)))
        direct = [dot(x, x)**3*b for b in gates(x, hub)] if kind == 2 else []
        return direct + [a*b for i, a in enumerate(cols) for b in cols[i:]]

    for kind, (d, width, bound, residue) in enumerate(((7, 40, 36, 4785),
                                                      (12, 300, 88, 2802),
                                                      (12, 324, 90, 5721))):
        rows = [evaluate((1, i, j), kind) for i, j, _ in triples(d)]
        require(all(len(row) == width for row in rows), "symbol count")
        # Take the first nonzero entry in row-major order of each successive
        # rectangular Schur complement. Keep the original surviving order.
        rank, minor = 0, 1
        while rows:
            lead = rows.pop(0)
            j = next((j for j, v in enumerate(lead) if v % prime), None)
            if j is None:
                continue
            pivot = lead.pop(j)
            minor = minor*pivot % prime
            rank += 1
            inv = pow(pivot, -1, prime)
            for i, row in enumerate(rows):
                multiplier = row.pop(j)*inv % prime
                rows[i] = [(a - multiplier*b) % prime for a, b in zip(row, lead)]
        require((rank, minor) == (bound, residue), ("rank and minor", kind, rank, minor))
    require(all(v == 0 for v in gates(e3, hub)), "normal-direction subtraction")
    print("Source rank PASS | 36,88,90 | residues 4785,2802,5721")


if __name__ == "__main__":
    rank_certificate()
    controls()
    horizon()
    barrier_chain()
    symmetric()
    connected()
    nonlinear()
    print("NO_FORCED_LINK | finite and model estimates only")
