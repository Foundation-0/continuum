"""Five finite algebraic checks, with exact arithmetic for every comparison."""

import ctypes as ct
from fractions import Fraction as Q
from itertools import permutations, product
from math import isqrt
from pathlib import Path


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def equal(actual, expected, label):
    if actual != expected:
        raise ArithmeticError(f"{label}: {actual!r} != {expected!r}")


def dot(u, v):
    return sum((a*b for a, b in zip(u, v, strict=True)), Q(0))


def multiply(a, b):
    return [[dot(row, col) for col in zip(*b)] for row in a]


def identity(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def determinant(matrix):
    """Leibniz determinant over Q[lambda] for entries (constant, slope)."""
    n = len(matrix)
    result = [Q(0)] * (n+1)
    for perm in permutations(range(n)):
        inversions = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
        term = [Q((-1)**inversions)]
        for i, j in enumerate(perm):
            a, b = matrix[i][j]
            term = [a*x + b*y for x, y in zip(term + [0], [0] + term)]
        result = [x+y for x, y in zip(result, term)]
    return result


def thomson():
    # Integer hypotenuses make the radial lift rational at epsilon = 1.
    points = [(1, 1, 1), (4, -2, 2), (2, 4, -2), (-1, 1, -1)]
    cloud = []
    for x in points:
        scale = isqrt(1 + sum(t*t for t in x))
        equal(scale**2, 1 + dot(x, x), "radial norm")
        cloud.append([Q(t, scale) for t in x])
    for rows in (cloud, cloud[:2]):  # includes a singular covariance
        s = [[v/len(rows) for v in row] for row in multiply(zip(*rows), rows)]
        d = len(s)
        pencil = [[(Q(i == j), s[i][j]) for j in range(d)] for i in range(d)]
        tower, volumes = [identity(d)], [Q(1)]
        for m in range(1, d+1):
            sb = multiply(s, tower[-1])
            e = sum(sb[i][i] for i in range(d))/m
            volumes.append(e)
            tower.append([[e*(i == j) - sb[i][j] for j in range(d)] for i in range(d)])
        equal(volumes, determinant(pencil), "elementary volumes")
        equal(tower[-1], [[0]*d for _ in range(d)], "terminal adjugate")
        for u in rows:
            # Schur complement of this bordered pencil gives det(M) u^T M^-1 u.
            border = [row + [(v, 0)] for row, v in zip(pencil, u)]
            border.append([(-v, 0) for v in u] + [(0, 0)])
            marginals = [dot(u, [dot(row, u) for row in b]) for b in tower[:-1]]
            equal(determinant(border), marginals + [0, 0], "Thomson coefficients")


def resolvent(a, p):
    """Solve (I-(1-p)A)G = pI by rational elimination."""
    n = len(a)
    aug = [[Q(i == j)-(1-p)*a[i][j] for j in range(n)] +
           [p*(i == j) for j in range(n)] for i in range(n)]
    for j in range(n):
        row = [v/aug[j][j] for v in aug[j]]
        aug[j] = row
        for i in range(n):
            if i != j:
                aug[i] = [x-aug[i][j]*y for x, y in zip(aug[i], row)]
    return [row[n:] for row in aug]


def cubic(h):
    return 3*h*h-2*h**3


def quadratic(h):
    return 2*h*h if 2*h <= 1 else 1-2*(1-h)**2


def cuts(col, weights):
    levels = sorted(set(col))
    for a, b in zip(levels, levels[1:]):
        yield b-a, sum(w for w, v in zip(weights, col) if v >= b)


def smooth(x, g, phi):
    return [[min(col) + sum(w*phi(h) for w, h in cuts(col, row))
             for col in zip(*x)] for row in g]


def median(x, g):
    result = []
    for row in g:
        choices = list(product(range(len(row)), repeat=3))
        result.append([sum(row[i]*row[j]*row[k]*sorted((col[i], col[j], col[k]))[1]
                           for i, j, k in choices) for col in zip(*x)])
    return result


def distance2(u, v):
    return sum(abs(x-y) for x, y in zip(u, v))**2


def energy(x, a):
    return sum(a[i][j]*distance2(u, v) for i, u in enumerate(x)
               for j, v in enumerate(x)) / len(x)


def flatness(u, v, z, weights):
    left = sum(w*abs(quadratic(a)-quadratic(b)) for w, a, b in zip(weights, u, v))**2
    norm_u = sum(w*(a-e)**2 for w, a, e in zip(weights, u, z))
    norm_v = sum(w*(b-e)**2 for w, b, e in zip(weights, v, z))
    inner = sum(w*(a-e)*(b-a) for w, a, b, e in zip(weights, u, v, z))
    remainder = norm_v**2 - norm_u**2 - 4*norm_u*inner
    check(left <= 8*remainder, "quartic flatness")
    return 8*remainder-left


def markov():
    # A tangential increment near (1/4, 1/4) approaches the flat constant.
    r = Q(1, 4)
    for h in (Q(1, 16), Q(1, 256)):
        equal(flatness([r, r], [r-h, r+h], [0, 0], [1, 1]), 32*h**4, "flat slack")
    x = [[Q(i), Q(j)] for i, j in [(-3, 1), (0, 5), (2, 1), (7, 0), (2, -2)]]
    n = len(x)
    for stay in (Q(0), Q(1, 3)):
        a = [[stay*(i == j) + (1-stay)/2*((i-j) % n in (1, n-1))
              for j in range(n)] for i in range(n)]
        for t in (1, 3, 6):
            power, average = identity(n), Q(0)
            for _ in range(t):
                power = multiply(power, a)
                average += energy(x, power)/t
            for k, phi, flat, comparison in ((1, cubic, 108, 28), (2, quadratic, 8, 2)):
                g = resolvent(a, Q(k, t+k))
                hollow = [[v/(1-row[i]) if i != j else Q(0) for j, v in enumerate(row)]
                          for i, row in enumerate(g)]
                for kernel in (g, hollow):
                    equal([sum(row) for row in kernel], [1]*n, "stochastic rows")
                    equal(kernel, [list(row) for row in zip(*kernel)], "symmetry")
                    equal(smooth(x, kernel, cubic), median(x, kernel), "median identity")
                # The killed-walk inequalities use G with its diagonal intact.
                y = smooth(x, g, phi)
                drift = sum(distance2(u, v) for u, v in zip(x, y))/n
                jumps = t*energy(y, a)
                check(energy(x, g) <= comparison*average, "geometric comparison")
                check(drift + jumps/k <= flat*energy(x, g), "stopped energy")
                check(drift + jumps <= k*flat*comparison*average, "cotype bound")
                if k == 2:
                    lifts = [[pair for col in zip(*x) for pair in cuts(col, row)]
                             for row in g + identity(n)]
                    weights = [w for w, _ in lifts[0]]
                    states = [[h for _, h in lift] for lift in lifts]
                    for i in range(n):
                        for v in (states[(i+1) % n], states[i+n]):
                            for z in states[n:]:
                                flatness(states[i], v, z, weights)

    # Dyadic masses let the C evaluations be compared exactly as rationals.
    g = [[Q(i != j, n-1) for j in range(n)] for i in range(n)]
    outputs = [(ct.c_double * (2*n))() for _ in range(3)]
    equal(lib.cw_smooth(n, 2, buffer(x, ct.c_double), buffer(g, ct.c_double),
                        *outputs), 0, "C smoother")
    for out, phi in zip(outputs, (cubic, quadratic, lambda h: h)):
        equal([Q(v) for v in out], flatten(smooth(x, g, phi)), "dyadic smoother")


def flatten(matrix):
    return [entry for row in matrix for entry in row]


def buffer(matrix, kind=ct.c_int64):
    values = flatten(matrix)
    return (kind * len(values))(*values)


def wrap():
    f, b, q = 5, 2, 2
    scale, modulus = 2**f, 2**(f+q)
    # I_4 is a shared-index cut. Two omitted directions give epsilon^2=1/2,
    # so the logarithmic correction in the rank bound is exactly log2(2).
    shared = [[scale*int(i == j) for j in range(4)] for i in range(4)]
    examples = [
        (shared, [[-3, -3], [1, -1], [0, 0], [0, 0]], [[2, 2, 0, 0], [2, -2, 0, 0]]),
        ([[120, -212, -6], [37, 64, -64]], [[2], [0]], [[-1, 2, 3]]),
    ]
    for y, u, v in examples:
        n, d, r = len(y), len(y[0]), len(v)
        z, g, e = [(ct.c_int64 * (n*d))() for _ in range(3)]
        stats = (ct.c_uint64 * 4)()
        equal(lib.cw_wrap(n, d, r, f, b, q, buffer(y), buffer(u), buffer(v),
                          z, g, e, stats), 0, "C wrap")
        equal(list(z), [t*2**(f-b) for t in flatten(multiply(u, v))], "factor product")
        errors = [a-c for a, c in zip(flatten(y), z)]
        indices = [(1 if a >= 0 else -1)*((abs(a)+modulus//2)//modulus) for a in errors]
        equal(list(g), [modulus*k for k in indices], "nearest wrap")
        equal(list(e), [a-c for a, c in zip(errors, g)], "reconstruction")
        count = sum(k != 0 for k in indices)
        width = 1 + max(map(abs, indices)).bit_length()
        price = 23 + count*((n*d-1).bit_length() + width) if count else 0
        equal(list(stats), [dot(errors, errors), dot(e, e), count, price], "wrap accounting")
        plain = Q(stats[0], scale**2)
        equal(plain, Q(stats[1], scale**2) + (dot(g, g)+2*dot(g, e))/scale**2,
              "signed energy cross term")
        if y is shared:
            eps2 = dot(e, e)/dot(flatten(y), flatten(y))
            equal(eps2/(1-eps2), 1, "rank correction")
            bound = (1-eps2)*n*(q-1)/(q+b)
            equal(bound, Q(1, 2), "shared-index rank bound")
            equal(Q(lib.cw_rank_bound(n, b, q, float(eps2))), bound, "C rank bound")
            check(bound <= 2 and z[0]*z[5]-z[1]*z[4] != 0, "rank witness")


def mean(values):
    return sum(values, Q(0))/len(values)


def lattice():
    # Coordinates are rational log-heights in a common commuting basis.
    a = [Q(3, 2), Q(-4, 3), Q(1), Q(5, 7)]
    for c in (a, a[::-1], [Q(3, 2), Q(1, 3), Q(1, 2), Q(-2)]):
        xi = [y-x for x, y in zip(a, c)]
        knots = sorted(set(xi + [Q(-5), Q(0), Q(5)]))

        def tail(s, sign=1):
            return mean([max(0, sign*v-s) for v in xi])

        for s in knots + [(l+h)/2 for l, h in zip(knots, knots[1:])]:
            join = [max(x, y-s) for x, y in zip(a, c)]
            meet = [min(x, y-s) for x, y in zip(a, c)]
            equal(mean(join)+mean(meet), mean(a)+mean(c)-s, "valuation")
            equal(mean(join)-mean(a), tail(s), "join gain")
            equal(tail(s)-tail(-s, -1), mean(c)-mean(a)-s, "reflection")
        # Each affine segment integrates by its exact endpoint trapezoid.
        knots = sorted(set(map(abs, knots)))
        integral2 = sum((h-l)*(tail(l, sign)+tail(h, sign))
                        for l, h in zip(knots, knots[1:]) for sign in (1, -1))
        equal(integral2, mean([v*v for v in xi]), "tail integral")


def ldl(matrix):
    a = [list(map(Q, row)) for row in matrix]
    for k, row in enumerate(a):
        if row[k] < 0:
            return False
        if row[k] == 0:
            if any(row[k+1:]):
                return False
            continue
        for i in range(k+1, len(a)):
            factor = a[i][k]/row[k]
            for j in range(k+1, len(a)):
                a[i][j] -= factor*row[j]
    return True


def spectral():
    for x, m in (([[1], [0], [1], [-2], [2]], 4),
                 ([[1, 1], [0, 1], [-1, 0], [-2, 1]], 3),
                 ([[1, 1], [2, 2], [1, 1]], 2)):
        n, d = len(x), len(x[0])
        order = d*m
        gram = (ct.c_int64 * order**2)()
        coeff = (ct.c_int64 * (m*d*d))()
        equal(lib.wave_matrix_spectrum(buffer(x), n, d, m-1, gram, coeff), 0, "C lift")
        # Explicit full-span shifts, independent of the C lag loop.
        columns = [[x[t+h][j] if 0 <= t+h < n else 0 for t in range(1-m, n)]
                   for h in range(m) for j in range(d)]
        expected = [[int(dot(a, b)) for b in columns] for a in columns]
        equal(list(gram), flatten(expected), "shifted Gram")
        harmonics = [sum(expected[k*d+i][(k+h)*d+j] for k in range(m-h))
                     for h in range(m) for i in range(d) for j in range(d)]
        equal(list(coeff), harmonics, "diagonal sums")
        scalar = (ct.c_int64 * m)()
        trace = (ct.c_int64 * (m*m))()
        stats = (ct.c_double * 4)()
        equal(lib.wave_spectrum(buffer(x), n, d, m-1, trace, scalar, stats), 0, "trace lift")
        equal(list(trace), [sum(expected[s*d+i][t*d+i] for i in range(d))
                            for s in range(m) for t in range(m)], "trace Gram")
        equal(list(scalar), [sum(harmonics[(k*d+i)*d+i] for i in range(d))
                             for k in range(m)], "trace coefficients")
        for shift in range(2 + max(expected[i][i] for i in range(order))):
            test = [[v-shift*(i == j) for j, v in enumerate(row)]
                    for i, row in enumerate(expected)]
            accepted = ldl(test)
            equal(lib.wave_ldl(buffer(test), order), int(accepted), "LDL parity")
            check(shift or accepted, "unshifted positivity")


if __name__ == "__main__":
    lib = ct.CDLL(str(Path(__file__).resolve().parents[1] / "build" / "libwave.so"))
    integers, doubles = ct.POINTER(ct.c_int64), ct.POINTER(ct.c_double)
    lib.cw_smooth.argtypes = [ct.c_int]*2 + [doubles]*5
    lib.cw_wrap.argtypes = [ct.c_int]*6 + [integers]*6 + [ct.POINTER(ct.c_uint64)]
    lib.cw_rank_bound.argtypes = [ct.c_int]*3 + [ct.c_double]
    lib.cw_rank_bound.restype = ct.c_double
    lib.wave_ldl.argtypes = [integers, ct.c_int]
    lib.wave_matrix_spectrum.argtypes = [integers] + [ct.c_int]*3 + [integers]*2
    lib.wave_spectrum.argtypes = lib.wave_matrix_spectrum.argtypes + [doubles]
    for case in (thomson, markov, wrap, lattice, spectral):
        case()
        print(f"{case.__name__} discrepancy 0/1")
