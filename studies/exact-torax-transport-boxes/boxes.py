"""Independent rational oracle for the three spatial modes and the box tree."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, floor

DOMAIN = ((0, 4096), (0, 4096), (32, 64), (32, 64), (64, 96), (16, 32), (192, 384))
PEAKS = ((1024, 3072, 512), (736, 3488, 384))
RAW, SAFE = Q(3, 4), Q(64, 231)
MODES = (0, 1, 3)


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def integer(q):
    require(q.denominator == 1, "uncleared denominator")
    return int(q)


def det(a):
    return a[0][0]*a[1][1] - a[0][1]*a[1][0]


def pencil(a, c, b, d):
    return [[c*x + d*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def verify_basis():
    laplacian = ((1, -1, 0), (-1, 2, -1), (0, -1, 1))
    basis = ((1, 1, 1), (1, 0, -1), (1, -2, 1))
    for k, v in zip(MODES, basis):
        image = [sum(x*y for x, y in zip(row, v)) for row in laplacian]
        require(image == [k*x for x in v], "radial mode")
    for theta, e, i, g, beta in product(*DOMAIN[2:]):
        for boost in (0, beta):
            for mode in MODES:
                a = operator(mode, e+boost, i+boost, g)
                require(a[1][0] == 2*a[0][1] and det(a) > 0, "weighted positivity")
            diagonal = Q(32 + 2*(i+boost) + 2*g, 256)
            require((1-Q(theta, 256))*diagonal*SAFE <= 1, "explicit side")
    worst = Q(1, 8) + 2*(Q(3, 8) + Q(3, 2)) + 2*Q(1, 8)
    require(SAFE*(1-Q(1, 8))*worst == 1, "sharp diagonal threshold")
    require(Q(31, 32) < 1-Q(1, 2**24), "target margin")


def operator(k, e, i, g):
    loss = 32
    return [[loss+k*e+g, -g], [-2*g, loss+k*i+2*g]]


def factors(a, theta, dt):
    eye = ((1, 0), (0, 1))
    # Clear entries before matrix arithmetic. Rates and theta have scale 256.
    scale = 256**2*dt.denominator
    m = pencil(eye, scale, a, theta*dt.numerator)
    n = pencil(eye, scale, a, (theta-256)*dt.numerator)
    r, s = (1, 1) if dt == RAW else (31, 32)

    def evaluate(z):
        return det(pencil(m, z*r, n, -s))

    # Recover coefficients by interpolation, then form the Schur matrix.
    plus, minus, c = (evaluate(z) for z in (1, -1, 0))
    lead = integer(Q(plus+minus, 2)) - c
    linear = integer(Q(plus-minus, 2))
    top = lead**2-c**2
    off = linear*(lead-c)
    last = det([[top, off], [off, top]])
    require(lead > 0 and last == (lead-c)**2*plus*minus, "Schur identity")

    # Newton sums of the generator give the Hermite determinant.
    trace = a[0][0]+a[1][1]
    power2 = sum(a[i][j]*a[j][i] for i, j in product(range(2), repeat=2))
    h = det([[2, trace], [trace, power2]])
    require(h > 0, "real simple pair")
    return (h, lead-c, lead+c, plus, minus), top > 0 and last > 0


@lru_cache(maxsize=2048)
def endpoint(dt, theta, e, i, g, boost):
    e, i = e+boost, i+boost
    centre = operator(2, e, i, g)
    diagonal = min(1 - dt*Q(256-theta, 256)*Q(centre[j][j], 256) for j in range(2))
    out = [integer(diagonal*256**2*dt.denominator)]
    passed = diagonal >= 0
    for mode in MODES:
        terms, ok = factors(operator(mode, e, i, g), theta, dt)
        out.extend(terms)
        passed &= ok
    return tuple(out), passed


@lru_cache(maxsize=4096)
def attenuation(rectangle, peak, upper):
    distance = 0
    for (lo, hi), c in zip(rectangle, peak[:2]):
        points = (lo, hi, min(max(lo, c), hi))
        distance += (min if upper else max)(Q(x-c, 4096)**2 for x in points)
    return Q(1, 1 + peak[2]**2*distance)


def screen(box, peak, dt):
    ends = []
    for upper in (0, 1):
        extra = box[6][upper]*attenuation(box[:2], peak, upper)
        ends.append(endpoint(dt, box[2][1-upper], *(a[upper] for a in box[3:6]),
                             (ceil if upper else floor)(extra)))
    (lo, ok1), (hi, ok2) = ends
    fails = dt == RAW and max(lo[-1], hi[-1]) < 0
    return ('S' if ok1 and ok2 else 'F' if fails else '?', *lo, *hi)


def around(box, radius):
    return tuple(((a+b)//2-radius, (a+b)//2+radius) for a, b in box)


def explore(peak):
    found = []
    areas = {'S': 0, '?': 0, 'F': 0}
    leaves = dict(areas)

    def visit(box, path, depth):
        result = screen(box, peak, RAW)
        if result[0] != '?' or depth == 12:
            leaves[result[0]] += 1
            areas[result[0]] += 4**(12-depth)
            print("leaf", path, *result)
            return
        if not found:
            point = around(box, 0)
            mid = screen(point, peak, RAW)
            if mid[0] == 'F':
                found.append((point[0][0], point[1][0]))
                scale = RAW.denominator*256**2
                factors_at_peak = tuple(Q(x, scale**2) for x in mid[13:17])
                require(Q(mid[1], scale) == -Q(965, 1024), "negative diagonal")
                require(factors_at_peak == (-Q(10869, 65536), Q(5657225, 1048576),
                                            Q(88497, 8192), -Q(6583, 524288)),
                        "witness factors")
                print("witness", *found[0], *mid)
                small = around(box, 1)
                require(all(l < x < y < h for (l, h), (x, y) in zip(DOMAIN, small)),
                        "strict interior")
                neighbourhood = screen(small, peak, RAW)
                require(neighbourhood[0] == 'F' and neighbourhood[1] < 0, "open pocket")
                print("neighbourhood", *neighbourhood)
        for j in range(4):
            child = list(box)
            for k in range(2):
                a, b = box[k]
                m = (a+b)//2
                require(a+b == 2*m, "non-dyadic split")
                child[k] = (m, b) if j & (1 << k) else (a, m)
            visit(tuple(child), 4*path+j, depth+1)

    visit(DOMAIN, 1, 0)
    expected = (279, 1396) if peak == PEAKS[0] else (250, 2448)
    require((leaves['S'], leaves['?']) == expected, "tree changed")
    require(found == [peak[:2]] and sum(areas.values()) == 4**12 and
            areas['S'] and areas['?'], "incomplete tree")


def exact_grids(peak):
    # Separable squared distance. The nearest node maximises both losses.
    for n in (16, 32, 64):
        d = sum(min((Q(i, n-1)-Q(c, 4096))**2 for i in range(n)) for c in peak[:2])
        upper = Q(384, 1+peak[2]**2*d)
        _, ok = endpoint(RAW, 32, 64, 96, 32, ceil(upper))
        require(ok, "a grid contains a failing slice")
    _, ok = endpoint(RAW, 64, 32, 64, 16, 0)
    require(ok and screen(around(DOMAIN, 0), peak, RAW)[0] == 'S', "centre or lower end")


def sample(j, peak):
    z, k = divmod(j, 4096)
    y, x = divmod(k, 64)
    x += peak[0]-32
    y += peak[1]-32
    if z % 8:
        params = ((32+z%16, 64-z%15), (32+z%29, 64), (64, 96-z%23),
                  (16+z%16, 32), (192+2*z, 258+2*z))
    else:
        params = ((47, 49), (47, 49), (79, 81), (23, 25), (287-z//8, 289+z//8))
    return ((x, x+1), (y, y+1), *params)


def checksum(end):
    value = end[0]
    for k in range(1, 16, 5):
        value = 37*value + sum(x*w for x, w in zip(end[k:k+5], (1, 3, 5, 7, 11)))
    return value


def sweep():
    # On each slice, reflection and interchange of detunings preserve distance.
    # Reuse identical enclosures but replay every verdict in the native order.
    safe = fail = digest = 0
    for peak, step in product(PEAKS, (RAW, SAFE)):
        for z in range(64):
            cache = {}
            row = []
            for j in range(4096):
                y, x = divmod(j, 64)
                key = tuple(sorted((abs(2*x-63), abs(2*y-63))))
                if key not in cache:
                    result = screen(sample(z*4096+j, peak), peak, step)
                    value = checksum(result[1:17]) + 13*checksum(result[17:])
                    cache[key] = result[0], value
                tag, value = cache[key]
                digest = (31*digest + value) % (1 << 64)
                row.append(tag)
            safe += row.count("S")
            fail += row.count("F")
            require(step == RAW or row.count("S") == 4096, "repaired sweep")
            print("".join(row))
    require((safe, fail) == (911804, 224), "sweep changed")
    print("sweep", 1048576, "safe", safe, "outside", fail, "checksum", digest)


def main():
    verify_basis()
    for label, peak in zip("AB", PEAKS):
        exact_grids(peak)
        safe = screen(DOMAIN, peak, SAFE)
        require(safe[0] == 'S' and safe[17] == 0, "safe box")
        print(label, "safe", *safe)
        explore(peak)
        for j in range(0, 262144, 1021):
            b = sample(j, peak)
            require(all(l <= a < c <= h for (l, h), (a, c) in zip(DOMAIN, b)), "sample")
            print("sample", j, *screen(b, peak, SAFE if j % 2 else RAW))
    sweep()


if __name__ == "__main__":
    main()
