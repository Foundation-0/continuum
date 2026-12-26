"""Exact arithmetic. Stdout is the canonical certificate including its LF."""
import json
from fractions import Fraction as Q
from itertools import product
from math import factorial, gcd, isqrt, lcm
from pathlib import Path


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def dot(x, y):
    return sum((a*b for a, b in zip(x, y, strict=True)), Q(0))


def transpose(a):
    return list(zip(*a, strict=True))


def mm(a, b):
    return [[dot(row, col) for col in transpose(b)] for row in a]


def minus(a, b):
    return [[x-y for x, y in zip(r, s, strict=True)] for r, s in zip(a, b, strict=True)]


def outer(u):
    return [[Q(x*y, dot(u, u)) for y in u] for x in u]


def norm2(a):
    return sum(dot(r, r) for r in a)


def hinge():
    # Protect a rank-two router subspace in four coordinates.
    identity = [[int(i == j) for j in range(4)] for i in range(4)]
    rows = []
    for n in (1, 2, 5, 13):
        u, v = [1, n, 2, 0], [-n, 1, 0, 1]
        require(dot(u, v) == 0, "router basis")
        r = minus(minus(identity, outer(u)), outer(v))
        p = minus(identity, r)
        w = [[Q((i+2)*(j+1)**2 % 11-5, n+3) for j in range(4)] for i in range(4)]
        leak = mm(mm(r, w), p)
        safe = minus(w, leak)
        after = mm(mm(r, safe), p)
        require(mm(p, p) == p == [list(t) for t in transpose(p)], "orthogonal projector")
        require(norm2(leak) > 0 == norm2(after), "off-block leak")
        require(mm(p, safe) == mm(p, w) and mm(safe, r) == mm(w, r), "other blocks")
        rows.append([n, norm2(leak), norm2(after)])
    return rows


def blocks():
    # A dense 2+2 SPD family with prescribed Schur block S.
    count = 0
    for n in (2, 11, 101):
        a = [[n*n+1, n], [n, 1]]
        inv = [[1, -n], [-n, n*n+1]]
        b = [[n, 1], [2, -3]]
        s = [[2, 1], [1, 3]]
        t = mm(inv, b)
        drop = mm(transpose(b), t)
        c = minus(s, minus([[0, 0], [0, 0]], drop))
        require(mm(a, inv) == [[1, 0], [0, 1]] and minus(c, drop) == s, "block solve")
        for x1, x2, y1, y2 in product(range(-2, 3), repeat=4):
            x, y = [x1, x2], [y1, y2]
            z = [x[i]+dot(t[i], y) for i in range(2)]
            def form(m, u, v):
                return dot(u, [dot(r, v) for r in m])
            q = form(a, x, x)+2*form(b, x, y)+form(c, y, y)
            require(q == form(a, z, z)+form(s, y, y), "block completion")
            require((form(c, y, y) > form(s, y, y)) == any(y), "full rank drop")
            count += 1
    return count


def collapse():
    examples, orders = [], []
    for n in (2, 10, 100, 1000):
        for sign in (-1, 1):
            a, b, c = Q(n*n+1), Q(sign*n), Q(1)
            sp, sc = c-b*b/a, a-b*b/c
            require(a*c-b*b == 1 and 0 < sp < c and 0 < sc < a, "SPD")
            def energy(x, y):
                return a*x*x+2*b*x*y+c*y*y
            require(energy(-b/a, 1) == sp and energy(1, -b/c) == sc, "opposite solves")
            examples.append([n, sign, sp, sc, energy(1, 1)])
            # Actual sequential rounding. Freeze first coordinate, update the free one.
            totals = [Q(0)]*3
            wins = [0]*3
            for i, j in product(range(-8, 9), repeat=2):
                x, y = Q(i, 17), Q(j, 17)
                dx, dy = round(x)-x, round(y)-y
                errors = [(dx, round(y-b*dx/c)-y), (round(x-b*dy/a)-x, dy), (dx, dy)]
                scores = [energy(*pair) for pair in errors]
                require(min(scores) >= 0 and max(scores[:2]) <= scores[2], "grid costs")
                for k, score in enumerate(scores):
                    totals[k] += score
                    wins[k] += int(score < scores[2])
                    u, v = errors[k]
                    require(score == a*(u+b*v/a)**2+sp*v*v, "scalar completion")
            orders.append([n, sign, totals, wins])
    for r, s in ((Q(2, 3), Q(3)), (Q(4), Q(9, 2))):
        for load, expected in zip([r/2, r, (r+s)/2, s, s+1], [1, 0, -1, 0, 1], strict=True):
            det = (3*r-3*load)*(7*s-7*load)
            require((det > 0)-(det < 0) == expected, "two simple roots")
    require(5-Q(2**2, 4) == 4, "atlas scalar example")
    return dict(unit_errors=examples, grid_totals_strict_wins=orders,
                block_checks=blocks(), router_leak_squared=hinge())


def moments(e):
    return sum(e), sum(i*x for i, x in enumerate(e))


def chains():
    rows = []
    for n in (4, 7, 16, 33):
        for channel in (1, 2, 5):
            e = [Q(((i+3)**2*channel) % 19-9, 31) for i in range(n)]
            f, m = moments(e)
            for z, w in ((0, n-1), (n-2, 1)):
                static = e.copy()
                static[z] -= f
                pair = static.copy()
                v = (z*f-m)/(w-z)
                pair[z] -= v
                pair[w] += v
                require(moments(static) == (0, m-z*f) and moments(pair) == (0, 0), "moments")
                # Terminal response of a linear chain with an accumulator of the prefix.
                def terminal(xs):
                    bias = drift = Q(0)
                    for x in xs:
                        bias += x
                        drift += bias
                    require(drift == n*sum(xs)-moments(xs)[1], "linear response")
                    return drift
                rows.append([n, channel, z, w, terminal(e), terminal(static), terminal(pair)])
    require(any(r[-2] for r in rows) and all(r[-1] == 0 for r in rows), "depth fiber")
    for mass, radius, z in product(range(1, 5), repeat=3):
        a = mass*radius
        require(a+(-a) == 0 and a*z+(-a)*(-z) == 2*mass*radius*z > 0, "couple")
    return rows


# A pair (a,b) denotes a+b sqrt(5). Sign follows by squaring opposite signs.
def positive(a, b):
    if b == 0:
        return a > 0
    if b < 0:
        return a > 0 and a*a > 5*b*b
    return a >= 0 or a*a < 5*b*b


def above(x, y):
    return positive(x[0]-y[0], x[1]-y[1])


def peak(powers):
    top = powers[0]
    for x in powers:
        if above(x, top):
            top = x
    require(all(not above(x, top) for x in powers), "peak order")
    total = sum(x[0] for x in powers)
    require(total > 0 and sum(x[1] for x in powers) == 0, "real rational band sum")
    return [v*len(powers)/total for v in top]


def pitch():
    # Four marks. Use the same 20-point grid and bins 1..9 for both
    # trains. Even Fibonacci positions reduce to tenth roots and uniform
    # positions to fourth roots. No DC or Nyquist in the comparison.
    cos10 = [(4, 0), (1, 1), (-1, 1), (1, -1), (-1, -1), (-4, 0),
             (-1, -1), (1, -1), (-1, 1), (1, 1)]  # four times cosine
    def power(mark, k):
        pairs = [(k*(x-y)) % 20 for x in mark for y in mark]
        def cosine(t):
            if t % 2 == 0:
                return cos10[t//2]
            require(t % 5 == 0, "unsupported root")
            return (0, 0)
        return tuple(Q(sum(cosine(t)[i] for t in pairs), 4) for i in (0, 1))
    def spectrum(mark):
        p = [power(mark, k) for k in range(20)]
        require(tuple(map(sum, zip(*p))) == (80, 0) and p[0] == (16, 0), "Parseval")
        require(all(p[k] == p[-k] and not above((0, 0), p[k]) for k in range(20)), "powers")
        return dict(positions=mark, powers=p, ac_band_par=peak(p[1:10]),
                    full_ac_par=peak(p[1:]))
    word = "0"
    for _ in range(10):
        word = "".join("01" if c == "0" else "0" for c in word)
    require("11" not in word, "Fibonacci substitution")
    periodic = spectrum([0, 5, 10, 15])
    cases = {}
    for window in sorted({word[i:i+10] for i in range(len(word)-9)}):
        if window.count("1") == 4:
            result = spectrum([2*i for i, v in enumerate(window) if v == "1"])
            require(above(periodic["ac_band_par"], result["ac_band_par"]), "band comparison")
            cases[window] = result
    require("0100101001" in cases, "prefix coverage")
    require(all(r["full_ac_par"] == periodic["full_ac_par"] for r in cases.values()),
            "full-band equality")
    return dict(uniform=periodic, fibonacci=cases)


def banks():
    rows = []
    for n in (8, 16, 31, 32, 48, 64):
        for stride in range(1, 2*n+1):
            addresses = [(5+i*stride) % n for i in range(n)]
            period = next(i for i in range(1, n+1) if i*stride % n == 0)
            g = gcd(n, stride)
            require(period == len(set(addresses)) == n//g, "first bank return")
            require(all(addresses.count(x) == g for x in set(addresses)), "bank multiplicity")
            require((period == n) == (g == 1) == (lcm(n, stride) == n*stride), "coprime")
            if stride in (1, 8, 16, 31, 32, 33):
                rows.append([n, stride, g, period, lcm(n, stride)])
    return rows


def windows():
    rows = []
    for target in (16, 64, 128, 256):
        grid = []
        for m in range(1, 65):
            u = Q(m, 16)
            g = target*u*u
            gap = 4*u**5+1-5*u**4
            require(gap == (u-1)**2*(4*u**3+3*u*u+2*u+1) >= 0, "Hall polynomial")
            cost = 4*u+1/u**4
            require((cost == 5) == (g == target) and cost >= 5, "unique optimum")
            if g.denominator == 1:
                grid.append((cost, g))
        require(min(grid) == (5, target), "feasible optimum")
        rows.append([target, len(grid), sorted(grid)[:3]])
    # Sample exponential at multiples of a half-life. On a finite grid
    # the forward difference is B-A/2^(j+1), strictly increasing.
    endpoints = []
    for a, b in ((1, 1), (10, 1), (8, 1), (1024, 1)):
        cost = [Q(a, 2**j)+b*j for j in range(8)]
        delta = [cost[j+1]-cost[j] for j in range(7)]
        require(delta == [b-Q(a, 2**(j+1)) for j in range(7)], "exponential differences")
        opts = [j for j, c in enumerate(cost) if c == min(cost)]
        require(opts == [j for j in range(8) if (j == 0 or delta[j-1] <= 0)
                         and (j == 7 or delta[j] >= 0)], "endpoints")
        endpoints.append([a, b, opts])
    return dict(hall=rows, sampled_stribeck=endpoints)


def crowning():
    # Equally spaced levels of -log(1-x^2), with a hard endpoint.
    # Floor inverse levels to an exact 20-fractional-bit coordinate.
    ticks = 2**20
    tail = [s*(1-Q(i, 200)) for i in range(1, 12) for s in (-1, 1)]
    middle = [Q(i, 100) for i in range(-50, 51)]
    rows = []
    for bits, ratio in product((3, 4), (Q(1, 2), Q(2, 3), Q(3, 4))):
        n = 2**(bits-1)
        levels = []
        for j in range(1, n):
            u = (1-ratio**j)*ticks*ticks
            k = isqrt(u.numerator//u.denominator)
            require(k*k <= u < (k+1)**2, "inverse level bound")
            levels.append(Q(k, ticks))
        crown = [s*x for x in levels+[Q(1)] for s in (-1, 1)]
        uniform = [Q(2*i+1, 2*n-1)*s for i in range(n) for s in (-1, 1)]
        require(len(set(crown)) == len(set(uniform)) == 2**bits, "level budget")
        def mse(data, grid):
            return sum(min((x-y)**2 for y in grid) for x in data)/len(data)
        pair = [[mse(xs, g) for g in (uniform, crown)] for xs in (tail, middle)]
        rows.append([bits, ratio, levels, pair])
    require(any(t < u for _, _, _, ((u, t), _) in rows), "tail improvement witness")
    require(any(t > u for _, _, _, (_, (u, t)) in rows), "central penalty witness")
    return rows


def cross(a, b):
    return [a[i]*b[j]-a[j]*b[i] for i, j in ((1, 2), (2, 0), (0, 1))]


def metric():
    # g = gradient of T. Test the tangent generator separately from the
    # discrete Cayley control law, including non-minimizing equilibria.
    checks = stationary = 0
    for inertia in ((1, 2, 4), (2, 5, 7), (3, 4, 11)):
        for v in product(range(-2, 3), repeat=3):
            if not any(v):
                continue
            g = [Q(x, i) for x, i in zip(v, inertia, strict=True)]
            euler = cross(v, g)
            loss = cross(v, euler)
            require(dot(v, euler) == dot(g, euler) == dot(v, loss) == 0, "tangent")
            require(dot(g, loss) == -dot(euler, euler), "metric energy derivative")
            require((not any(loss)) == (sum(x != 0 for x in v) == 1), "axis equilibria")
            stationary += int(not any(loss))
            checks += 1
    return dict(derivatives=checks, stationary=stationary)


def dynamics():
    rows = []
    for inertia, initial in product(((1, 2, 4), (2, 5, 7), (3, 4, 11)), (Q(1, 2), Q(3, 4), Q(1, 3))):
        # Stay inside a major-axis hemisphere, away from the equatorial maximum.
        t = initial
        direction = (Q(3, 5), Q(4, 5))
        def point(v):
            return [2*v*u/(1+v*v) for u in direction]+[(1-v*v)/(1+v*v)]
        i, j, k = inertia
        state = point(t)
        history = []
        for step in range(17):
            x, y, z = state
            norm = dot(state, state)
            energy = (x*x/i+y*y/j+z*z/k)/2
            gap = energy-norm/(2*k)
            require(norm == 1 and state == point(t), "Cayley norm and target")
            require(2*i*j*k*gap == j*(k-i)*x*x+i*(k-j)*y*y > 0, "major gap")
            require(2*i*j*k*(norm/(2*i)-energy) == k*(j-i)*y*y+j*(k-i)*z*z, "minor gap")
            if history:
                require(gap < history[-1][1] and z > history[-1][0], "strict descent")
            history.append([z, gap])
            nxt = t/2
            s = (nxt-t)/(1+t*nxt)
            co, si = (1-s*s)/(1+s*s), 2*s/(1+s*s)
            require(co*co+si*si == 1, "orthogonal Cayley block")
            rho = dot(state[:2], direction)
            change = (co-1)*rho+si*z
            state = [state[l]+direction[l]*change for l in (0, 1)]+[co*z-si*rho]
            t = nxt
        require(history[-1][1]*10**8 < history[0][1], "terminal gap")
        rows.append([inertia, point(initial), history[0], history[8], history[16]])
    for n, gain in product(range(1, 7), (Q(1, 8), Q(1), Q(13, 3))):
        angle = sum([Q(1, 3), -Q(4, 5), Q(7, 9)])
        rate = Q(-2, n*n+1)
        require(rate*angle*gain/gain == rate*angle and (n != 2 or rate == Q(-2, 5)), "ring")
    return rows


# Z[zeta_p]. Multiply as cyclic exponent polynomials, then remove
# the last coefficient with 1+z+...+z^(p-1)=0. Keep a zero last slot.
def reduce_prime(c):
    return [u-c[-1] for u in c]


def multiply(a, b):
    p = len(a)
    c = [0]*p
    for i, j in product(range(p), repeat=2):
        c[(i+j) % p] += a[i]*b[j]
    return reduce_prime(c)


def conjugate(a):
    return reduce_prime([a[-i] for i in range(len(a))])


def qr_spectra():
    rows = []
    for p in (3, 5, 7, 11, 13):
        require(all(p % n for n in range(2, isqrt(p)+1)), "prime")
        def root(j):
            return reduce_prime([int(i == j % p) for i in range(p)])
        def add(items):
            return reduce_prime(list(map(sum, zip(*items, strict=True))))
        psi = [root(i*i) for i in range(p)]
        corr, power, dft = [], [], []
        for d in range(p):
            exponents = [((m+d)**2-m*m) % p for m in range(p)]
            require(sorted(exponents) == (list(range(p)) if d else [0]*p), "residue fiber")
            r = add(multiply(psi[(m+d) % p], conjugate(psi[m])) for m in range(p))
            require(r == [p*int(d == 0)]+[0]*(p-1), "autocorrelation")
            corr.append(r)
        for k in range(p):
            a = add(multiply(psi[m], root(-k*m)) for m in range(p))
            b = multiply(a, conjugate(a))
            via_corr = add(multiply(corr[d], root(-k*d)) for d in range(p))
            require(b == via_corr == [p]+[0]*(p-1), "Gauss power")
            power.append(b[0])
            dft.append(a[:-1])
        rows.append(dict(p=p, correlation=[c[0] for c in corr], power=power, dft=dft))
    return rows


def clocks():
    orbits = 0
    for n in range(1, 33):
        for k in range(3*n+1):
            order = n//gcd(n, k)
            # Powers of the character's own primitive root of order 'order'.
            c = [0]*order
            for j in range(n):
                c[(k//gcd(n, k)*j) % order] += 1
            if k % n:
                require(order > 1 and c == [n//order]*order, "complete cycles")
            else:
                require(c == [n], "trivial mode")
            orbits += 1
    kicks = 0
    for i, j in product(range(-7, 8), repeat=2):
        a, b = Q(i, 3), Q(j, 5)
        re, im = a*a-b*(-b), a*(-b)+b*a
        require(im == 0 and re == a*a+b*b and (re > 0) == bool(i or j), "conjugate")
        kicks += 1
    # Two shear kicks do not cancel in a commutator.
    a, b = [[1, 1], [0, 1]], [[1, 0], [1, 1]]
    require(mm(a, b) != mm(b, a), "noncommutation")
    return dict(orbits=orbits, conjugate_pairs=kicks, ab=mm(a, b), ba=mm(b, a))


def mounts():
    def mean(xs):
        if len(xs) == 1:
            return xs[0]
        h = len(xs)//2
        return (mean(xs[:h])+mean(xs[h:]))/2
    rows = []
    for k in range(1, 8):
        n = 2**k
        weights = [mean([Q(int(j == i)) for j in range(n)]) for i in range(n)]
        require(weights == [Q(1, n)]*n and sum(weights) == 1, "support weights")
        xs = [Q(i*i-3*i+1, n) for i in range(n)]
        center = mean(xs)
        require(dot(weights, [x-center for x in xs]) == 0, "centered moment")
        for a, b in product((Q(-1, 3), Q(0), Q(7)), repeat=2):
            angles = [a+b*x for x in xs]
            require(mean(angles) == a+b*center == dot(weights, angles), "affine response")
            require(mean([v-(a+b*center) for v in angles]) == 0, "tilt residual")
        for i in range(n):
            damaged = weights.copy()
            damaged[i] = 0
            require(sum(damaged) == 1-Q(1, n) and damaged[i] != damaged[i ^ 1], "lost leaf")
        rows.append([k, weights[0], center, 1-weights[0]])
    return rows


def gyroid():
    # Rational points on the unit circle stand in for (sin, cos).
    points = []
    for t in (Q(-2), Q(-1), Q(-1, 3), Q(0), Q(1, 2), Q(1), Q(3)):
        sine, cosine = 2*t/(1+t*t), (1-t*t)/(1+t*t)
        require(sine*sine+cosine*cosine == 1, "unit circle")
        points.append((sine, cosine))
    for triple in product(points, repeat=3):
        sines, cosines = zip(*triple, strict=True)
        s = dot(sines, sines)
        g = dot(sines, cosines[1:]+cosines[:1])
        require(g*g <= s*(3-s), "Cauchy-Schwarz ceiling")
        require(9-4*s*(3-s) == (2*s-3)**2 >= 0, "Gyroid cleared square")
    # At pi/4 each matched sine-cosine product is 1/2.
    require(9-4*Q(3, 2)*(3-Q(3, 2)) == 0, "Gyroid sharp at diagonal")
    return dict(triples=len(points)**3, sharp_ceiling=Q(3, 2))


def rvachev():
    count = 0
    for a, b, sx, sy in product(range(1, 7), range(7), (-1, 1), (-1, 1)):
        x, y, r = Q(sx*(a*a-b*b), 3), Q(sy*2*a*b, 3), Q(a*a+b*b, 3)
        meet, join = x+y-r, x+y+r
        require(r*r == x*x+y*y and meet*join == 2*x*y, "Rvachev product")
        require((meet > 0) == (x > 0 and y > 0), "Rvachev intersection sign")
        count += 1
    # Pairs represent a+b*sqrt(2). The diagonal gradient is (1-sqrt(2)/2) twice.
    def square_pair(a, b):
        return a*a+2*b*b, 2*a*b
    one_component = square_pair(Q(1), Q(-1, 2))
    value = tuple(2*c for c in one_component)
    require(value == (3, -2) and square_pair(value[0]-3, value[1]) == (8, 0),
            "diagonal squared gradient and cleared polynomial")
    low, high = Q(1414213, 10**6), Q(1414214, 10**6)
    require(0 < low < high and low*low < 2 < high*high, "sqrt(2) bracket")
    require(0 < 3-2*high < 3-2*low < 1, "diagonal is subunit")
    return dict(product_cases=count, gradient_squared=value,
                gradient_squared_bounds=[3-2*high, 3-2*low])


def helmholtz():
    rows = []
    for d, expected in ((1, Q(1, 5)), (2, Q(1, 9))):
        for site in product(range(4), repeat=d):
            neighbors = [site[:i]+((site[i]+step) % 4,)+site[i+1:]
                         for i in range(d) for step in (-1, 1)]
            center = 1-2*(sum(site) % 2)
            laplacian = sum(1-2*(sum(v) % 2) for v in neighbors)-2*d*center
            require(laplacian == -4*d*center, "checkerboard eigenvalue")
            require(expected*(center-laplacian) == center, "Helmholtz response")
            require(len(neighbors)-2*d == 0, "constant mode")
        require(expected == Q(1, 1+4*d), "unit-length Nyquist attenuation")
        rows.append([d, expected])
    return rows


def alternating_bounds(term, n=10):
    """Bound an alternating series with positive, decreasing terms."""
    total = sum((-1)**k*term(k) for k in range(n))
    return total, total+term(n)


def spin_four():
    def atan_bounds(x):
        return alternating_bounds(lambda k: x**(2*k+1)/(2*k+1))

    # Machin's identity gives pi = 16 atan(1/5) - 4 atan(1/239).
    a, b = atan_bounds(Q(1, 5)), atan_bounds(Q(1, 239))
    pi_low, pi_high = 16*a[0]-4*b[1], 16*a[1]-4*b[0]
    require(3 < pi_low < pi_high < Q(22, 7), "pi bracket")

    def sine_bounds(low, high):
        # The inputs are fractions of pi, reduced by sine's absolute symmetry.
        require(0 < low <= high and pi_high*high < pi_low/2, "sine reduction")
        def at(x):
            return alternating_bounds(lambda k: x**(2*k+1)/factorial(2*k+1))
        return at(pi_low*low)[0], at(pi_high*high)[1]

    def ratio(numer, denom):
        nlow, nhigh = sine_bounds(*numer)
        dlow, dhigh = sine_bounds(*denom)
        require(0 < dlow <= dhigh, "spin-four denominator")
        return nlow/(18*dhigh), nhigh/(18*dlow)

    # For spin four the geometric sum is |sin(36 theta)/sin(2 theta)| / 18.
    # At 90 degrees the common ratio is exactly 1, so use the sum directly.
    right_angle = Q(1, 2)
    require(gcd(67, 180) == 1 and all((2*k*right_angle) % 1 == 0 for k in range(18)),
            "right-angle spin-four resonance")
    angle = Q(67, 180)
    partial = ((36*angle) % 1, 1-2*angle)
    fixed = ratio((partial[0],)*2, (partial[1],)*2)

    # theta/pi = phi^-2 = (3-sqrt(5))/2. Both intervals stay in one sine quadrant.
    root_low, root_high = Q(2236067977499, 10**12), Q(2236067977500, 10**12)
    require(0 < root_low < root_high and root_low**2 < 5 < root_high**2, "sqrt(5) bracket")
    angle_low, angle_high = (3-root_high)/2, (3-root_low)/2
    gold = ratio((14-36*angle_high, 14-36*angle_low), (1-2*angle_high, 1-2*angle_low))

    fixed_bounds, gold_bounds = (Q(73, 1000), Q(74, 1000)), (Q(57, 1000), Q(59, 1000))
    require(0 < fixed_bounds[0] < fixed[0] <= fixed[1] < fixed_bounds[1] < 1,
            "67-degree spin-four suppression")
    require(0 < gold_bounds[0] < gold[0] <= gold[1] < gold_bounds[1] < fixed_bounds[0],
            "golden-angle spin-four suppression")
    return dict(layers=18, right_angle=1, degrees_67_bounds=fixed_bounds,
                golden_angle_bounds=gold_bounds)


def minkowski():
    # A cyclic group makes complementation exact without a cropped boundary.
    modulus = 6
    universe = set(range(modulus))
    subsets = [{x for x in universe if mask & (1 << x)} for mask in range(1 << len(universe))]

    def dilate(s, b):
        return {(x+y) % modulus for x in s for y in b}

    def erode(s, b):
        return {x for x in universe if all((x+y) % modulus in s for y in b)}

    def opening(s, b):
        return dilate(erode(s, b), b)

    def closing(s, b):
        return erode(dilate(s, b), b)

    asymmetric_witnesses = 0
    for s, b in product(subsets, repeat=2):
        opened, closed = opening(s, b), closing(s, b)
        require(opened <= s <= closed, "opening and closing inclusions")
        require(opening(opened, b) == opened and closing(closed, b) == closed,
                "morphology idempotence")
        dual = universe-opening(universe-s, b)
        require(dual == closing(s, {(-x) % modulus for x in b}), "reflected complement duality")
        asymmetric_witnesses += int(dual != closed)
    require(asymmetric_witnesses > 0, "reflection can change closing")

    stock, cutter = {0, 1, 2, 3, 6}, {-1, 0, 1}
    centers = {x for x in stock if all(x+y in stock for y in cutter)}
    residual = stock-{x+y for x in centers for y in cutter}
    require(residual == {6}, "integer spike left for finishing")
    return dict(modulus=modulus, cyclic_cases=len(subsets)**2, reflection_witnesses=asymmetric_witnesses,
                residual=sorted(residual))


def chatter():
    def transfer(t):
        return (1-t)/((1-t)**2+t/4)

    zeta, sharp, floor = Q(1, 4), Q(3, 2), Q(-4, 5)
    samples = {Q(i, d) for i, d in product(range(33), range(1, 9))}
    for t in samples:
        den = (1-t)**2+t/4
        require(den > 0 and den == (1-t)**2+(2*zeta)**2*t, "chatter denominator")
        square = (2*t-3)**2
        require(5*(1-t)+4*den == square >= 0, "chatter square")
        response = transfer(t)
        require(response-floor == square/(5*den) and (response == floor) == (t == sharp),
                "transfer floor and equality")
        if response < 0:
            require(1/(-2*response) >= Q(5, 8), "normalized critical depth")
    require(transfer(sharp) == floor and transfer(sharp**2) == Q(-10, 17),
            "squared frequency and frequency ratio")
    for ks in (Q(1, 7), Q(1), Q(13, 3)):
        require(1/(-2*ks*transfer(sharp)) == Q(5, 8)/ks == 2*zeta*(1+zeta)/ks,
                "sharp critical depth")
    return dict(cases=len(samples), sharp_squared_frequency=sharp, real_floor=floor,
                real_at_frequency_ratio_3_over_2=transfer(sharp**2),
                critical_depth_times_ks=Q(5, 8))


def scallop():
    cases = 0
    for m in range(1, 8):
        for n, scale in product(range(m+1), (Q(1, 3), Q(1), Q(5, 2))):
            radius, step, height = scale*(m*m+n*n), scale*4*m*n, scale*2*n*n
            require(0 <= height <= radius and (radius-height)**2 == radius**2-(step/2)**2,
                    "ball chord")
            require(8*radius*height == step**2+4*height**2 and
                    height == step**2/(8*radius)+height**2/(2*radius), "scallop defect")
            wall = 1/radius
            for factor in (Q(0), Q(1, 2), Q(1), Q(3, 2)):
                curvature = factor*wall
                convex, concave = wall+curvature, wall-curvature
                require(convex >= wall > 0 and (concave > 0) == (curvature < wall) and
                        (concave == 0) == (curvature == wall), "gouge wall")
            cases += 1
    return dict(cases=cases, radius_step_height=[5, 6, 1], height_defect=Q(1, 10))


def skinning():
    # Coefficients are in order of ascending power.
    stress = (-1, 0, 3)
    force_primitive = (0, -1, 0, 1)
    moment_primitive = (0, 0, Q(-1, 2), 0, Q(3, 4))
    for primitive, density in ((force_primitive, stress), (moment_primitive, (0,)+stress)):
        require(tuple(k*c for k, c in enumerate(primitive) if k) == density,
                "skinning primitive derivative")

    def integrate(lo, hi):
        return [sum(c*(hi**k-lo**k) for k, c in enumerate(p))
                for p in (force_primitive, moment_primitive)]

    edge, half = Q(1), Q(1, 2)
    full = integrate(-edge, edge)
    bilateral = integrate(-half, half)
    one_sided = integrate(-edge, half)
    require(full == [0, 0], "full plate balance")
    require(bilateral == [Q(-3, 4), 0], "bilateral moment balance and force shift")
    force, moment = one_sided
    require(8*force == -3 and 64*moment == -21 and moment != 0, "one-sided resultants")
    for remaining, removed in (
        (bilateral, (integrate(-edge, -half), integrate(half, edge))),
        (one_sided, (integrate(half, edge),)),
    ):
        require([sum(row) for row in zip(remaining, *removed, strict=True)] == full,
                "skinning interval accounting")
    return dict(full=full, bilateral_remaining=bilateral, one_sided_remaining=one_sided)


def taylor_tool_life():
    speeds = {Q(i, d) for i, d in product(range(1, 33), range(1, 9))}
    for v in speeds:
        cleared = 2+v**3-3*v
        require(cleared == (v-1)**2*(v+2) >= 0, "Taylor factorization")
        require((cleared == 0) == (v == 1) and (2/v+v*v)-3 == cleared/v,
                "Taylor minimum and equality")
    return dict(cases=len(speeds), exponent=Q(1, 3), minimizing_speed=1, minimum_cost=3)


def encode(x):
    if isinstance(x, Q):
        return str(x)
    if type(x) in (int, str):
        return x
    if isinstance(x, (list, tuple)):
        return [encode(v) for v in x]
    if isinstance(x, dict):
        return {k: encode(v) for k, v in x.items()}
    raise TypeError(type(x))


def main():
    report = dict(scope="Industrial operators exact finite checks",
                  D1=collapse(), D2=dict(chains=chains(), pitch=pitch()),
                  D3=dict(banks=banks(), windows=windows(), crown=crowning()),
                  D4=dict(cayley=dynamics(), metric=metric()), D5=qr_spectra(),
                  D6=dict(clock=clocks(), mounts=mounts()),
                  D7=dict(gyroid=gyroid(), rvachev=rvachev(), helmholtz=helmholtz(), spin_four=spin_four()),
                  D8=dict(minkowski=minkowski(), chatter=chatter(), scallop=scallop(),
                          skinning=skinning(), taylor_tool_life=taylor_tool_life()))
    data = json.dumps(encode(report), sort_keys=True, separators=(",", ":"), allow_nan=False)
    Path(__file__).resolve().with_name("INDUSTRIAL_OPERATORS_CERT.json").write_bytes(
        (data+"\n").encode("ascii"))
    print(data)


if __name__ == "__main__":
    main()
