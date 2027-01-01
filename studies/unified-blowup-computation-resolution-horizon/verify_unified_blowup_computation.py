"""Exact finite witnesses for the three theorems. No input files required."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product


COUNTS = Counter()
UNIT = (1, 0, 0, 1)
HALF = Q(1, 2)
DATA = ((Q(4, 3), Q(5, 3)), (Q(12, 5), Q(13, 5)))
SHEARS = tuple(2 * g for g, gain in DATA)
FIX = (Q(12, 41), Q(60, 313))
RATES = (Q(9, 50), Q(25, 338))


def check(category, condition, *case):
    if not condition:
        raise ArithmeticError((category, case))
    COUNTS[category] += 1


def mul(a, b):
    u, v, w, z = a
    e, f, g, h = b
    return (u*e + v*g, u*f + v*h, w*e + z*g, w*f + z*h)


def mv(a, x):
    return a[0]*x[0] + a[1]*x[1], a[2]*x[0] + a[3]*x[1]


def tr(a):
    return a[0], a[2], a[1], a[3]


def det(a):
    return a[0]*a[3] - a[1]*a[2]


def scale(r, a):
    return tuple(r*z for z in a)


def power(a, n):
    out = UNIT
    for _ in range(n):
        out = mul(a, out)
    return out


def shear(s):
    return 1, s, 0, 1


def gram(a, h=1):
    adj = mul((Q(1, h), 0, 0, 1), mul(tr(a), (h, 0, 0, 1)))
    return mul(adj, a)


def spectrum(a):
    return a[0] + a[3], det(a)


def make_block(s, gain, h=1, rho=HALF):
    g = (1-rho)*s
    rot = scale(Q(1, gain), (1, g, -h*g, 1))
    k = mul(shear(-s), mul((rho, 0, 0, 1), shear(s)))
    b = mul(rot, k)
    check("factor", gram(rot, h) == UNIT and det(rot) == 1, s, h)
    check("factor", k == (rho, -g, 0, 1))
    check("factor", b == scale(Q(1, gain), (rho, 0, -rho*h*g, gain**2)))
    check("factor", spectrum(k) == (1+rho, rho))
    check("factor", spectrum(b) == (gain + Q(rho, gain), rho))
    check("factor", gram(k, h) == gram(b, h))
    check("factor", spectrum(gram(k, h)) == (rho**2+gain**2, rho**2))
    check("factor", spectrum(gram(shear(s), h)) == (2+h*s**2, 1))
    return b, k


def compose(word, blocks):
    out = UNIT
    for bit in word:
        out = mul(blocks[bit], out)
    return out


def source_checks():
    check("source", mul(shear(10), tr(shear(10))) == (101, 10, 10, 1))
    for b, s in product(range(-3, 4), repeat=2):
        x, y = mv(shear(s), (-b, 1))
        check("source", x*x+y*y == 1+(s-b)**2)
        check("source", mul(shear(-s), shear(s)) == UNIT)
    for e, d in product(range(1, 5), range(-5, 6)):
        principal = (0, e+d, e-d, 0)
        check("source", power(principal, 2) == scale(e**2-d**2, UNIT))
        if d == e:
            check("source", principal == (0, 2*e, 0, 0))
    for gain in (-3, 2, 5):
        predictor = (gain, -gain, gain, -gain)
        check("source", power(predictor, 2) == (0,)*4)
        check("source", spectrum(gram(predictor)) == (4*gain**2, 0))
        for old, emission, forcing in product(range(-1, 2), repeat=3):
            x = gain*(old+emission)+forcing
            reading = Q(x, gain)-emission
            control = -gain*(reading+emission)
            check("source", gain*(x+control) == 0)
            check("source", (reading == old) == (forcing == 0))
            check("source", gain*(x-gain*(old+emission)) == gain*forcing)
    for b in (2, 4, Q(5, 3)):
        cut = mul(mul(shear(b-1), tr(shear(1))),
                  mul(shear(Q(1, b)-1), tr(shear(-b))))
        check("source", cut == (b, 0, 0, Q(1, b)))
    for sigma in (Q(1, 8), Q(1, 16)):
        check("source", scale(1-sigma, shear(3*sigma/(1-sigma)))
              == (1-sigma, 3*sigma, 0, 1-sigma))
    for center in (-Q(1, 8), Q(1, 8)):
        check("source", center+center**2-Q(1, 64) == center)
        check("source", (1+2*center > 1) == (center > 0))


def fixed_blocks():
    blocks = []
    for i, (g, gain) in enumerate(DATA):
        b, k = make_block(SHEARS[i], gain)
        blocks.append(b)
        for a in (k, b, shear(SHEARS[i])):
            check("factor", gram(a) != mul(a, tr(a)), i)
        check("factor", mv(b, (1, FIX[i])) == scale(HALF/gain, (1, FIX[i])))
        check("factor", RATES[i] == HALF/gain**2)
        for n in range(1, 10):
            unchanged = mul(shear(-SHEARS[i]), mul((HALF**n, 0, 0, 1),
                                                   shear(SHEARS[i])))
            check("controls", power(k, n) == unchanged and unchanged[3] == 1)
        for x in (Q(-1, 8), 0, Q(1, 8)):
            u, v = mv(b, (x, 1))
            check("cone", v > Q(3, 2) and 5*abs(u) <= abs(x)*v)
            check("cone", v*v-1 >= 1 and (v*v-1 > 3) == bool(i))
        check("controls", make_block(SHEARS[i], 1, rho=1)[0] == UNIT)
    check("controls", make_block(0, 1)[0] == (HALF, 0, 0, 1))
    return tuple(blocks)


def itinerary(words, blocks):
    for word in words:
        n = len(word)
        p = compose(word, blocks)
        h = Q(1)
        beta = Q(0)
        q = Q(7, 5)
        reservoir = 1/q
        times = {exponent: Q(0) for exponent in (2, 3)}
        for j, i in enumerate(word):
            g, gain = DATA[i]
            beta += HALF**(j+1)*g/(h*gain)**2
            h *= gain
            for exponent in times:
                times[exponent] += q**(-exponent)
            before = q*q
            q = mv(blocks[i], (0, q))[1]
            reservoir /= gain
            check("transfer", q*reservoir == 1 and q*q-reservoir**(-2) == 0)
            check("transfer", q*q-before == g*g*before)
            check("transfer", Q(1, 2)*HALF*(2*q)**2 == q*q)
        d = HALF**n/h
        check("products", p == (d, 0, -h*beta, h), word)
        check("products", spectrum(gram(p)) ==
              (d*d+h*h*(1+beta*beta), HALF**(2*n)))
        check("products", h == DATA[0][1]**word.count(0)*DATA[1][1]**word.count(1))
        for tail in FIX:
            slope = beta + d*tail/h
            check("products", mv(p, (1, slope)) == (d, d*tail))
            check("products", mv(p, (1, slope+1))[1]-d*tail == h)
        for eta in (HALF, Q(3, 5), Q(5, 13)):
            dual = compose(word, tuple(scale(eta, tr(b)) for b in blocks))
            check("dual", dual == scale(eta**n, tr(compose(reversed(word), blocks))))
            check("dual", mv(dual, (0, 1))[1] == eta**n*h)
            check("dual", spectrum(gram(dual))[0] <= 3*(eta**n*h)**2)
        for exponent, elapsed in times.items():
            for _, gain in DATA:
                remaining = q**(-exponent)/(1-gain**(-exponent))
                total = (elapsed+remaining)*Q(7, 5)**exponent
                check("clock", 1/(1-DATA[1][1]**(-exponent)) <= total
                      <= 1/(1-DATA[0][1]**(-exponent)))
    check("controls", mul(*blocks) != mul(*reversed(blocks)))


def slope_separation(blocks):
    gap = (FIX[0]-FIX[1])*(1-sum(RATES))
    check("slope", gap > 0)
    for n in range(1, 9):
        cylinders = []
        for word in product((0, 1), repeat=n):
            # Solve the two pullback equations directly from the product.
            a, _, c, g = compose(word, blocks)
            left, right = ((a*t-c)/g for t in reversed(FIX))
            check("slope", right-left == (FIX[0]-FIX[1])*HALF**n/g**2)
            cylinders.append((left, right))
        cylinders.sort()
        pairs = list(zip(cylinders, cylinders[1:]))
        width, end, start = min((u-y, y, u) for (_, y), (u, _) in pairs)
        check("slope", width == gap*RATES[1]**(n-1))
        eps = width/2
        check("controls", end+eps == start-eps and end+eps/2 < start-eps/2)


def gains_and_clocks(blocks):
    for b in blocks:
        a, e, f, g = b
        inv = scale(1/det(b), (g, -e, -f, a))
        check("dual", mul(b, inv) == UNIT)
        check("dual", mul(tr(inv), scale(HALF, tr(b))) == scale(HALF, UNIT))
    damped = scale(Q(59, 100), tr(blocks[0]))
    check("dual", sum(t*t for t in mv(damped, (0, 1))) > 1)
    check("dual", sum(t*t for t in mv(power(damped, 60), (0, 1))) < 1)
    for delay in range(10):
        word = (0,)*delay + (1,)*(delay+1)
        dual = compose(word, tuple(scale(HALF, tr(b)) for b in blocks))
        check("dual", dual[3] == Q(5, 6)**delay * Q(13, 10)**(delay+1) > 1)
        check("controls", mv(dual, (1, 0))[1] == 0)
    for m in (Q(1), HALF):
        check("dual", (m**8 < HALF) == (m < 1))
        check("dual", all((m*HALF**j)**8 < HALF for j in range(1, 6)))
    doubling, _ = make_block(2, 2, h=3)
    for k in (1, 2, 3, 5):
        n = 2**k
        check("clock", power(doubling, k)[3] == n)
        period = 1/(1-Q(1, n*n))
        check("clock", period == 1+period/(n*n))
        ell = Q(1, n)
        check("clock", ell**3*n*n == ell and n**4 == (ell**2)**(-2))
        velocity = power(doubling, 8*k)[3]
        length = 2**(23*k)
        check("clock", velocity**23 == length**8)
        check("clock", length/velocity**3 == HALF**k)
        check("clock", length/velocity**2 == 2**(7*k))
        check("controls", velocity**(-3) == HALF**(24*k) != HALF**k)
    check("controls", (7, 7) == mv(make_block(0, 1)[0], (14, 7)))


def encode(stack):
    return sum((Q(d, 4**j) for j, d in enumerate(stack, 1)), Q(0))


def top(z, probe):
    def test(cut):
        x, y = mv(probe, (1, FIX[0]+z-cut))
        return y-FIX[0]*x > 0
    if test(Q(5, 8)):
        return 3
    return 1 if test(Q(1, 8)) else 0


def pulse(block, amplitude):
    new = mv(block, (0, amplitude))[1]
    ratio = Q(new**2-amplitude**2, amplitude**2)
    return int(ratio > 3) if ratio >= 1 else None


def tape_checks(blocks):
    strings = [w for n in range(4) for w in product((1, 3), repeat=n)]
    entries = {}
    for w in strings:
        z = encode(w)
        for error in (-Q(7, 64), 0, Q(7, 64)):
            check("tape", top(z+error, blocks[0]) == (w[0] if w else 0))
        digit = top(z, blocks[0])
        entries[w] = (z, digit or 1, 4*z-digit)
    check("controls", encode(())+Q(1, 8) == encode((1,))-Q(1, 8))
    for left, right, d in product(strings, strings, (1, 3)):
        l, dl, lt = entries[left]
        r, _, rt = entries[right]
        write = (rt+d)/4
        moves = (((l+d)/4, rt), (lt, (write+dl)/4), (l, write))
        expected = (((d,)+left, right[1:]),
                    (left[1:], (dl, d)+right[1:]), (left, (d,)+right[1:]))
        for actual, (ls, rs) in zip(moves, expected):
            check("tape", actual == (encode(ls), encode(rs)), left, right, d)
        if right:
            check("tape", ((l+right[0])/4, 4*r-right[0]) ==
                  (encode((right[0],)+left), encode(right[1:])))
    for k in range(9):
        u, v = (encode((1,)*k+(d,)) for d in (1, 3))
        check("controls", v-u == Q(2, 4**(k+1)))
        for _ in range(k):
            u, v = 4*u-1, 4*v-1
        check("controls", v-u == HALF)
    # Every two-state binary transition table on every four-bit input.
    for table, tape in product(product((0, 1), repeat=4), product((0, 1), repeat=4)):
        q = ref = 0
        amplitude = Q(1)
        for bit in tape:
            symbol = int(top(encode((1+2*bit,)), blocks[0]) == 3)
            i = table[2*q+symbol]
            q = pulse(blocks[i], amplitude)
            amplitude *= DATA[i][1]
            ref = table[2*ref+bit]
            check("tape", q == ref)
    check("controls", pulse(UNIT, 1) is None)
    check("controls", pulse(make_block(0, 1)[0], 2) is None)


def valuation(value, m):
    if not value:
        return m
    v = 0
    while v < m and value % 2 == 0:
        value //= 2
        v += 1
    return v


def residue(q, modulus):
    value = Q(q)
    for x in range(modulus):
        if (x*value.denominator-value.numerator) % modulus == 0:
            return x
    raise ValueError("nonunit denominator")


def uniform_bits(counts, bits):
    return len(counts) == 2**bits and len(set(counts.values())) == 1


def finite_cells():
    for m in range(1, 6):
        z = 2**m
        for s in range(z):
            # Enumerate the actual permutation and inverse, including wrap.
            inverse = {}
            for x, y in product(range(z), repeat=2):
                image = ((x+s*y) % z, y)
                inverse[image] = ((image[0]-s*y) % z, y)
            check("micro", len(inverse) == z*z and len(set(inverse.values())) == z*z)
            check("micro", all((u+s*v) % z == x and y == v
                               for (x, y), (u, v) in inverse.items()))
            threshold = m-valuation(s, m)
            for r in range(m+1):
                size = 2**(m-r)
                for j in range(2**r):
                    low = range(j, z, 2**r)
                    high = range(j*size, (j+1)*size)
                    step = Counter((s*y) % z for y in low)
                    undo = Counter(inverse[0, y][0] for y in low)
                    upper = Counter((s*y) % z for y in high)
                    check("entropy", uniform_bits(step, max(0, threshold-r)))
                    check("entropy", uniform_bits(undo, max(0, threshold-r)))
                    check("entropy", uniform_bits(upper, min(m-r, threshold)))
                    check("entropy", (len(step) == 1) == (r >= threshold))
                    # Remove the known drift, compose two independent lifts.
                    x0 = 1
                    h = {(i-s*j) % z for i in step}
                    mixed = Counter((x0+u+v) % z for u, v in product(h, repeat=2))
                    check("equilibrium", set(mixed) == {(x0+u) % z for u in h}
                          and set(mixed.values()) == {len(h)})
        unit = residue(SHEARS[0], z)
        check("micro", (unit * 2**max(0, m-3)) % z == 0)
        if m >= 5:
            for n in range(1, (z//2-1)//8+1):
                dx = (unit*3*n) % z
                check("micro", dx*dx+9 == 64*n*n+9)
    check("controls", set((x, (x+y) % 2) for x, y in product(range(2), repeat=2))
          == set(product(range(2), repeat=2)))
    check("controls", {2*y % 4 for y in (0, 2)} == {0})
    check("controls", {(y+y) % 2 for y in (0, 1)} == {0})
    swap = (0, 2, 1)
    check("controls", Counter(int(swap[i] == 2) for i in (0, 1)) == {0: 1, 1: 1})


def observation_paths():
    for m in range(1, 7):
        z = 2**m
        scalars = [residue(s, z) for s in SHEARS]
        for n in range(1, 6):
            for word in product((0, 1), repeat=n):
                prefixes = []
                s = 0
                for bit in word:
                    s = (s+scalars[bit]) % z
                    prefixes.append(s)
                check("path", (15*s-8*(5*n+4*word.count(1))) % z == 0)
                horizon = max(0, m-3)
                check("path", horizon == max(m-valuation(t, m) for t in prefixes))
                for r in range(m+1):
                    outputs = Counter(tuple(t*y % z for t in prefixes)
                                      for y in range(0, z, 2**r))
                    check("path", uniform_bits(outputs, max(0, horizon-r)))
                    check("path", set(outputs.values()) == {2**min(m-r, m-horizon)})
        for r in range(m+1):
            for n in range(1, 2*z+1):
                actual = Counter(n*y % z for y in range(0, z, 2**r))
                check("path", uniform_bits(actual, max(0, m-valuation(n, m)-r)))
    # A noncyclic hidden group and two incomparable kernels.
    observations = Counter((a, b) for a, b in product((0, 1), repeat=2))
    check("path", uniform_bits(observations, 2))
    check("path", uniform_bits(Counter(a for a, _ in observations), 1))
    unit = residue(SHEARS[0], 32)
    check("micro", (3*unit) % 32 == 8)
    for r, bits in ((1, 1), (2, 0)):
        check("micro", uniform_bits(Counter(unit*y % 32 for y in range(0, 32, 2**r)), bits))


def obstructions(blocks):
    patterns = set()
    for decay, flat, outgoing in product((False, True), repeat=3):
        nu, k = Q(2, 3), 3
        rate = (-1 if decay else 1)*nu*k*k
        check("obstruction", (rate+nu*k*k == 0) == decay)
        for t in (Q(0), Q(1, 3), Q(1)):
            a, da = (1, 0) if flat else (1+t*t, 2*t)
            curvature = Q(-da, a)
            residual = (3*curvature)**2-3*curvature**2
            check("obstruction", (residual == 0) == (flat or t == 0))
        sign = 1 if outgoing else -1
        for u in (Q(1), Q(3, 2) if outgoing else HALF):
            t = sign*(u**3-1)/3
            r, dr, ddr = u*u, sign*2/u, -2/u**4
            check("obstruction", 1+sign*3*t == u**3 and t >= 0)
            check("obstruction", dr*dr/2 == 2/r and ddr*r*r == -2)
        patterns.add((rate < 0, residual == 0, 1+sign > 0))
    check("obstruction", len(patterns) == 8)
    zero = make_block(0, 1)[0]
    for n in range(8):
        for prefix in product((0, 1), repeat=n):
            p = compose(prefix, blocks)
            x = mv(p, (0, 1))
            check("controls", mv(power(zero, 8), x) == x)
            check("controls", mv(power(blocks[0], 8), x)[1] > x[1])
            check("controls", Q(8, x[1]**2) > 0)


def main():
    source_checks()
    blocks = fixed_blocks()
    itinerary((w for n in range(8) for w in product((0, 1), repeat=n)), blocks)
    slope_separation(blocks)
    gains_and_clocks(blocks)
    tape_checks(blocks)
    finite_cells()
    observation_paths()
    obstructions(blocks)
    for name, count in sorted(COUNTS.items()):
        print(name, count)
    print("PASS", sum(COUNTS.values()), "exact checks")
    print("NO_FORCED_LINK")


if __name__ == "__main__":
    main()
