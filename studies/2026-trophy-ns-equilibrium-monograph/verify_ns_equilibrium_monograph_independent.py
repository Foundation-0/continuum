#!/usr/bin/env python3
"""Independent exact checks for the finite resolution and return certificates."""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import factorial, gcd
from pathlib import Path
import re


def require(condition, label):
    if not condition:
        raise ValueError(label)


def sign(x):
    return (x > 0) - (x < 0)


def inner(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def leading(matrix):
    """Leading determinants from rational symmetric elimination, without pivoting."""
    a = [list(map(Q, row)) for row in matrix]
    minors = []
    det = 1
    while a:
        pivot = a[0][0]
        det *= pivot
        minors.append(det)
        if len(a) > 1:
            require(pivot != 0, 'zero interior pivot')
            a = [[x - row[0] * y / pivot for x, y in zip(row[1:], a[0][1:])]
                 for row in a[1:]]
        else:
            break
    return minors


def column_data(z):
    """Compute 18 times each output column by two dampings and triangular solves."""
    powers = z**11, z**4, z
    images = []
    for basis in range(3):
        x, y, t = (18 * d * (basis == j) for j, d in enumerate(powers))
        s = Q(7, 3)
        x, y = x + s * y + s**2 * t / 2, y + s * t
        x, y, t = (v * d for v, d in zip((x, y, t), powers))
        y -= s * t
        x -= s * y + s**2 * t / 2
        images.append((x, y, t))
    return images


def defect(z, weight=4):
    c = column_data(z)
    return [[324 * (i == j) - weight * inner(u, v) for j, v in enumerate(c)]
            for i, u in enumerate(c)]


def homogeneous_value(w):
    # The degree bound is four times the sum of the three damping exponents.
    a, b, c = defect(Q(w, 1 + w))
    det = (a[0] * (b[1] * c[2] - b[2]**2)
           - a[1] * (a[1] * c[2] - a[2] * b[2])
           + a[2] * (a[1] * b[2] - a[2] * b[1]))
    result = det * (1 + w)**64
    require(result.denominator == 1, 'integral homogenisation')
    return result.numerator


def dwell():
    # Interpolate directly in w using Newton forward differences. No symbolic
    # determinant expansion or change of basis for the original polynomial.
    samples = [homogeneous_value(w) for w in range(65)]
    poly = [0] * 65
    basis = [1]
    for n in range(65):
        coefficient, rem = divmod(samples[0], factorial(n))
        require(rem == 0, 'integral Newton coefficient')
        for j, x in enumerate(basis):
            poly[j] += x * coefficient
        samples = [v - u for u, v in zip(samples, samples[1:])]
        basis = [x - n * y for x, y in zip([0] + basis, basis + [0])]
    require([sign(t) for t in poly] == [1]*26 + [-1]*30 + [1]*8 + [-1],
            'Descartes signs')
    require((poly[0], poly[-1]) == (324**3, (-972)**3), 'end coefficients')
    for w in (-3, 87):
        require(sum(c * w**j for j, c in enumerate(poly)) == homogeneous_value(w),
                'extra interpolation node')
    base = Q(32, 33)
    for k, expected in ((0, '-+-'), (1, '--+'), (10, '++-'),
                        (31, '++-'), (32, '+++')):
        got = leading(defect(base**k))
        require([sign(t) for t in got] == [1 if c == '+' else -1 for c in expected],
                'leading signs')
    for k in range(33):
        z = base**k
        sizes = [inner(v, v) / 324 for v in column_data(z)]
        last = z**4 * (1 + Q(49, 9)*(1-z**3)**2
                       + Q(2401, 324)*(1 - 2*z**3 + z**10)**2)
        require(last == sizes[2], 'column identity')
        if k < 32:
            require(4 * last > 1, 'earlier expanding column')
        else:
            require(230515 < 10**6 * last < 230516 < 10**6 * sum(sizes) < 230517,
                    'dwell 32 enclosures')
            require(4 * sum(sizes) < 1 < 5 * last, 'integral weight transition')
            require(leading(defect(z, 5))[-1] < 0, 'weight counterexample')
    # Verify the exact split points and the rational majorants used in Lean.
    a, b = Q(48, 125), Q(3, 8)
    require(base**32 < b < a < base**31, 'squeeze locations')
    low = (a*a, Q(7, 3)*(a**2-a**5), Q(49, 18)*(a**2-2*a**5))
    top = (b**22, Q(7, 3)*b**8, b**8, b*b, Q(7, 3)*(b*b-b**5),
           Q(49, 18)*(b**12-2*b**5+b*b))
    require(4*inner(top, top) < 1 < 4*inner(low, low), 'rational squeeze')
    require(10*Q(1, 2)**3 < 2 and 5*Q(5, 7)**3 < 2
            and 2*Q(49, 96) > 1 and 2*Q(5, 7)**2 > 1, 'remaining pieces')
    q = Q(4, 11)
    bounds = (q**22, q**8, q**2, Q(7, 3)*q**8, Q(7, 3)*q**2, Q(49, 18)*q**2)
    require(base**33 < q and 2*q**3 < 1 and 4*inner(bounds, bounds) < 1,
            'uniform Frobenius majorant from 33')


def retrace():
    # Verify the trace metric and the gain criterion from the columns.
    for r, t in ((Q(3, 5), Q(1, 5)), (Q(3, 10), Q(1, 10)),
                 (Q(1, 2), Q(1, 4)), (Q(3, 5), Q(5, 13))):
        for s, power in product((Q(0), Q(3), Q(4), Q(24, 7)), (0, 1)):
            u, v = (r**(power+1), 0), (s*(r-t)*t**power, t**(power+1))
            det = (1-inner(u, u))*(1-inner(v, v))-inner(u, v)**2
            require(det == (1-u[0]**2)*(1-v[1]**2)-v[0]**2, 'planar test')
            if power == 0:
                require((u[0], v[0]+s*v[1]) == (r, s*r), 'conjugacy')
                if s == 3 and r == Q(3, 5) and t == Q(1, 5):
                    require(inner(v, v) == Q(37, 25) and det < 0, 'transient gain')
                if s == 3 and r == Q(3, 10):
                    require(det > 0, 'smaller damping entries')
                if s == Q(24, 7) and t == Q(5, 13):
                    require(det == 0, 'unit gain')
    # Calibration K of the planar two-pass map at s=4, b=4.
    def characteristic(t):
        return t*t - Q(33, 256)*t + Q(1, 4096)
    require(characteristic(Q(126983, 10**6)) < 0 < characteristic(Q(126984, 10**6)),
            'planar bracket')
    require(characteristic(Q(1, 2*Q(3937515, 10**6))) > 0 >
            characteristic(Q(1, 2*Q(3937516, 10**6))), 'uniform shear bracket')


def full_chain(depth, shift=0, h2=4):
    """Construct every entry of the two-component extremal matrix."""
    vectors = ((Q(1, 4), Q(1, 4)), (0, Q(1, 16)))
    size = 2 * (depth + 1)
    a = [[0] * size for _ in range(size)]
    for i in range(size):
        a[i][i] = (1 if i < 2 else Q(5, 2)) - shift
        if i >= 2:
            a[i-2][i] = a[i][i-2] = -1
    for i, j in product(range(2), repeat=2):
        a[i][j] -= h2 * inner(vectors[i], vectors[j])
    return leading(a)


def tails():
    # Scalar continuants are the determinants of the isolated tail.
    prev, curr = 0, 1
    for n in range(31):
        g = Q(prev, curr)
        require(g == Q(2*(4**n - 1), 4**(n+1) - 1) < Q(1, 2), 'tail continuant')
        v = [Q(1, 2**i) for i in range(n+1)]
        energy = Q(1, 2) + Q(5, 2)*inner(v[1:], v[1:]) - 2*inner(v[:-1], v[1:])
        require(energy == Q(1, 2*4**n), 'critical ray')
        if n in (2, 3):
            target, lo, shear = ((Q(925, 112896), 12548, 4125015) if n == 2
                                 else (Q(-1891, 1849600), -1569, 3983838))
            require(full_chain(n)[-1] == curr**2 * target, 'whole determinant')
            for test, start in (('shift', lo), ('h2', shear)):
                left = full_chain(n, **{test: Q(start, 10**6)})
                right = full_chain(n, **{test: Q(start+1, 10**6)})
                require(min(left) > 0 and right[-1] < 0, 'whole eigenvalue bracket')
        prev, curr = curr, Q(5, 2)*curr - prev
    for edge, target in ((-1, Q(1, 4)), (Q(-9, 8), Q(-1, 64))):
        require(leading(((Q(1, 2), edge), (edge, Q(5, 2))))[-1] == target,
                'single edge')
    u = Q(9, 4)
    require(u*u/2 - 2*Q(9, 8)*u + Q(5, 2) == Q(-1, 32),
            'single edge negative direction')


def ratio_square(m, x):
    full = 16*x*(x+m)/m
    pairs = [16*m*(x+j)*(x+j+1)/((j+1)*(m-j)) for j in range(m)]
    return full/min(pairs), [j for j, t in enumerate(pairs) if t == min(pairs)]


def ratios():
    for m in range(2, 42):
        q = m//2
        low = Q((q+1)*(m-q+1), 2*(2*q*(m-q)+m))
        limit = max(Q((j+1)*(m-j), m*m) for j in range(m))
        require(Q(1, 4) < low <= limit < 1 and (low == limit) == (m % 2 == 0),
                'dimension bound')
        require((1+Q(1, m))**3 < 4*(Q(1, 2)+Q(1, m))**2, 'approach')
        cuts = [Q(m*(j+1), m-2*j) for j in range(1, (m+1)//2)]
        previous = Q(0)
        for j, x in enumerate(cuts, 1):
            value, winners = ratio_square(m, x)
            require(winners == [j-1, j] and (value == low) == (j == q)
                    and low <= value < 1, 'adjacent tie')
            require(ratio_square(m, (previous+x)/2)[1] == [j-1], 'active link')
            previous = x
        for x in (previous+1, Q(1, 81), Q(m*m), Q(64, 17)):
            f, links = ratio_square(m, x)
            # An independent lower bound from the link straddling the real
            # contact y. The two factors move in opposite directions.
            y = m*x/(2*x+m)
            j = y // 1
            require(0 <= j < m and (j+1)/(x+j+1) > y/(x+y)
                    and (m-j)/(x+j) >= (m-y)/(x+y), 'straddling link')
            require(4*y*(m-y)*x*(x+m) == m*m*(x+y)**2, 'real contact')
            require(4*f <= (1+Q(1, m))**2 * (1+m/x), 'upper envelope')
            require(low <= f < 1, 'threshold range')
            for j in links:
                require(f*m*m*(x+j)*(x+j+1) == (j+1)*(m-j)*x*(x+m),
                        'normalisation')
    require(ratio_square(2, Q(64, 17))[0] == Q(7, 9)**2, 'symmetric square')
    require(ratio_square(3, Q(64, 17))[0] == Q(115, 243), 'symmetric cube')
    require(ratio_square(3, Q(6))[0] == Q(3, 7), 'odd minimum')
    for q in (1, 2, 17, 10**8):
        require(Q(q*(q+1), (2*q)**2) - Q(1, 4) == Q(1, 4*q), 'even limit')


def barrier():
    # Work backwards from a peak t on the small branch. The start at a
    # saturated prefix is t/C - t^2 - delta, so the endpoint excess is a
    # quadratic in t, with its own double root at the critical peak.
    for c, p in product((Q(1), Q(4, 3), Q(3)), (Q(0), Q(1, 5), Q(80, 81))):
        a = 1-p
        b = c+a
        star = (a/(2*c*b))**2
        peak = a/(2*c*b)
        radius = peak/b
        require(radius+star < 1/(4*c*c) and peak == c*(radius+star+peak**2),
                'strict small branch')
        require(p*radius+c*(star+peak**2) == radius, 'joint saturation')
        for t, noise in product((Q(0), peak, 1/(2*c)), (Q(0), star, star+Q(1, 81))):
            start = t/c-t*t-noise
            end = p*start+c*(noise+t*t)
            require(end-start == b*((t-peak)**2 + noise-star), 'peak square')
            require(a*start/c-b*b*start**2 == star-(b*start-peak)**2,
                    'radius square')
    x, t = Q(10, 81), Q(2, 9)
    for units in (4, 5):
        delta = Q(units, 81)
        y = x/5 + delta + t*t
        # z-z^2 increases up to 1/2, hence this tests every prefix of the rise.
        require(x <= y <= t < Q(1, 2) and x+delta >= t-t*t,
                'continuous witness')
        require(y == Q(units+6, 81) and (y > x) == (units > 4),
                'endpoint leakage')
    require(x/5 + Q(5, 81) < x-x*x, 'straight rise cannot escape at this noise')
    # A rise to one passes the prefix parabola even at its double root.
    r = Q(1, 4)
    require(r == Q(1, 2) - Q(1, 2)**2 and r < 1 <= r/5+1,
            'discriminant boundary')


def residue(s, order):
    return s.numerator * pow(s.denominator, -1, order) % order


def bits(count):
    require(count > 0 and count & (count-1) == 0, 'non-dyadic multiplicity')
    return count.bit_length()-1


def observe(m, letters):
    """Count projected paths, including multiplicities, before predicting them."""
    order = 1 << m
    # Translation removes the initial visible x and the chosen low-bit residue.
    # Rows indexed by y retain exactly the same hidden variable at every step.
    tracks = [()] * order
    scale = 0
    total = 0
    single = []
    for s in letters:
        total += s
        for y, past in enumerate(tracks):
            old = past[-1] if past else 0
            new = (old + s*y) % order
            require((new - s*y) % order == old, 'fine inverse')
            tracks[y] = past + (new,)
        horizon = bits(order // gcd(total, order))
        single.append(horizon)
        scale = max(scale, bits(order // gcd(s, order)))
        require(scale == max(single), 'prefix horizon')
        for r in range(m+1):
            rows = tracks[::1 << r]
            events = Counter(row[-1] for row in rows)
            histories = Counter(rows)
            for law, threshold in ((events, horizon), (histories, scale)):
                require(len(set(law.values())) == 1, 'uniform fibres')
                ambiguity = bits(next(iter(law.values())))
                loss = bits(len(law))
                require(loss == max(0, threshold-r) and loss+ambiguity == m-r
                        and ambiguity == min(m-r, m-threshold), 'information balance')
                require((len(law) == 1) == (r >= threshold), 'quotient closure')
    return single, scale


def averaging():
    for m in range(1, 6):
        n = 1 << m
        for s in range(n):
            # A direct permutation test and inverse conditional counts.
            pairs = set()
            for x, y in product(range(n), repeat=2):
                pairs.add(((x+s*y) % n, y))
            require(len(pairs) == n*n, 'counting measure')
            for r in range(m+1):
                image = Counter(s*y % n for y in range(0, n, 1 << r))
                twice = Counter()
                for a, b in product(image, repeat=2):
                    twice[(a+b) % n] += image[a]*image[b]
                require(twice == {a: count*image.total() for a, count in image.items()},
                        'uniform refill idempotence')
                require(Counter((-s*y) % n for y in range(0, n, 1 << r)) == image,
                        'inverse under uniform prior')
                require({(n*s*y) % n for y in range(0, n, 1 << r)} == {0},
                        'retained register recurrence')


def cascade():
    shears = (Q(8, 3), Q(24, 5))
    gains = (Q(5, 3), Q(13, 5))
    for i, s in enumerate(shears):
        g, factor = s/2, gains[i]
        require(1+g*g == factor**2 and factor**2-1 == (Q(16, 9), Q(144, 25))[i],
                'handoff and pulse')
        for x, y in ((1, 0), (0, 1), (-1, 2)):
            u = (x+s*y)/Q(2)-s*y
            a, b = (u+g*y)/factor, (y-g*u)/factor
            require(a*a+b*b == u*u+y*y and a == x/(2*factor)
                    and b == factor*y-g*x/(2*factor), 'rotation')
    require(gains[0]/2 == Q(5, 6) < 1 < Q(13, 10) == gains[1]/2, 'discount')
    lo, hi = Q(169, 144), Q(25, 16)
    require(lo == 1+lo/gains[1]**2 and hi == 1+hi/gains[0]**2, 'clock extrema')
    for word in product(range(2), repeat=5):
        amplitude = reservoir = output = Q(1)
        time = cumulative = Q(0)
        for length, i in enumerate(word, 1):
            old_time = time
            time += 1/amplitude**2
            output *= gains[i]/2
            cumulative += shears[i]
            amplitude *= gains[i]
            reservoir /= gains[i]
            ones = sum(word[:length])
            require(cumulative == Q(8*(5*length+4*ones), 15), 'letter sum')
            require(amplitude == gains[0]**(length-ones)*gains[1]**ones
                    and amplitude*reservoir == 1 and amplitude**2-reservoir**-2 == 0,
                    'signed balance')
            require(old_time < time and lo <= time+lo/amplitude**2
                    and time+hi/amplitude**2 <= hi, 'geometric time bounds')
            require(output == amplitude/2**length, 'discounted output')
        for m in range(1, 8):
            sequence = [residue(shears[i], 1 << m) for i in word]
            require(observe(m, sequence)[1] == max(0, m-3), 'binary threshold')
    require(observe(5, [residue(shears[0], 32)]*4) == ([2, 1, 2, 0], 2),
            'cancellation without path recovery')
    require(observe(1, [1, 1]) == ([1, 0], 1), 'smallest split and return')
    for m in range(1, 5):
        for pair in product(range(1 << m), repeat=2):
            observe(m, pair)


def tape():
    # Use an ordinary sequence of digits as the reference for each move.
    def encode(digits):
        return sum((Q(d, 4**i) for i, d in enumerate(digits, 1)), Q(0))

    def read(z):
        if not z:
            return 1, Q(0)
        top = int(4*z)
        require(top in (1, 3) and 0 <= 4*z-top < 1, 'top interval')
        return top, 4*z-top

    stacks = [d for k in range(5) for d in product((1, 3), repeat=k)]
    for left, right, write in product(stacks, stacks, (1, 3)):
        l, r = encode(left), encode(right)
        previous, shorter = read(l)
        head, rest = read(r)
        require(head == (right or (1,))[0], 'blank or symbol')
        require(((l+write)/4, rest) ==
                (encode((write,)+left), encode(right[1:])), 'right move')
        expected = ((left or (1,))[0], write) + right[1:]
        require((shorter, (previous+(write+rest)/4)/4) ==
                (encode(left[1:]), encode(expected)), 'left move')


def allowance():
    # Recover the first acceptable width from counts of observed paths.
    cap = Q(4, 81)
    for m in range(9):
        order = 1 << m
        for p in range(m+1):
            step = 1 << (m-p)
            # Two opposite shears have zero final loss at every width.
            # This exercises the need to charge for the entire history.
            events = [(step*y % order, 0) for y in range(order)]
            costs = [bits(len(set(events[::1 << r]))) for r in range(m+1)]
            for base, unit in product((Q(0), Q(1, 81), Q(2, 81), cap, Q(5, 81)),
                                      (Q(1, 1000), Q(1, 81), Q(2, 81), Q(1, 9))):
                valid = [r for r, loss in enumerate(costs) if base + unit*loss <= cap]
                first = max(0, p - (cap-base)//unit)
                require(valid == (list(range(first, m+1)) if base <= cap else []),
                        'integer noise allowance')
    p = observe(5, [residue(Q(8, 3), 32)])[1]
    require([2+2*max(p-r, 0) for r in range(3)] == [6, 4, 2],
            'joint calibration in units of 1/81')
    require(observe(0, [0]) == ([0], 0), 'trivial register')


def lean_source():
    # Freeze the exact text independently elaborated under Lean 4.34.1.
    raw = Path(__file__).resolve().with_name('ResolutionHorizonEquilibrium.lean').read_bytes()
    src = raw.decode('utf-8')
    exclusions = ('sorry', 'admit', 'axiom', 'native_decide', 'unsafe',
                  'implemented_by', 'extern', 'run_tac', 'set_option', '#eval')
    require(all(word not in src for word in exclusions), 'source exclusions')
    imports = ['Data.Rat.Floor', 'Data.ZMod.Basic', 'Tactic.FieldSimp', 'Tactic.GCongr',
               'Tactic.Linarith', 'Tactic.NormNum', 'Tactic.Positivity', 'Tactic.Ring']
    require(re.findall(r'^import (.*)$', src, re.M) == ['Mathlib.'+p for p in imports],
            'import list')
    names = """energy_bound early_gain dwell_threshold weight_five
               ratio_witness ratio_approach ratio_infimum budget_identity
               endpoint_ceiling unique_radius endpoint_invariant noise_escape
               path_le path_monotone horizon_monotonicity path_resolution
               information_conservation shear_invariant tracks_iff tracks_refine
               path_kernel reversible_path valuation_spec exact_horizon
               transfer_conservation signed_balance"""
    require(re.findall(r'^theorem (\w+)', src, re.M) == names.split(), 'proof inventory')
    require(sha256(raw).hexdigest() ==
            '7cf74b0f9bf0c6657161c1643c084542ab39d0d0dfb80ce278fcdd97f588aa05',
            'Lean text changed since independent review')


def main():
    lean_source()
    dwell()
    retrace()
    tails()
    ratios()
    barrier()
    cascade()
    averaging()
    allowance()
    tape()
    print('PASS  weighted dwell 32, full gaps +/-, ratio infimum 1/2, noise 4/81')
    print('PASS  three failures, signed balance, snapshot recurrence, path horizon, refill')
    print('PASS  reviewed Lean source, 8 imports, 26 public theorems')
    print('NO_FORCED_LINK')


if __name__ == '__main__':
    main()
