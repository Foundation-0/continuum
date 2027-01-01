"""Independent exact tests. Run with -I -B. Add --bundle to check the release."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import gcd, prod
from pathlib import Path
import re
import sys

HALF = F(1, 2)
ROOT = Path(__file__).resolve().parent
SOURCE = 'CertifiedInferenceContinuum.lean'
REVIEWED = '27d68c16feac66c7b56ca2479eb58ae8957fea7173d483abdff4866c09bf6543'
FILES = frozenset((
    SOURCE,
    'README.md',
    'HEADLINER_2026_CERTIFIED_INFERENCE_CONTINUUM.md',
    'RECURSIVE_WHY_PEEL_HEADLINER_2026.md',
    'verify_headliner_2026.py',
    'verify_headliner_2026_independent.py',
    'HEADLINER_2026_RECEIPT.md',
    'HEADLINER_2026_ADVERSARIAL_AUDIT.md',
))


def check(test, detail):
    if not test:
        raise ValueError(detail)


def scores():
    # Determine successive values on (1/q) Z from second differences.
    for scale, q in product((F(2, 3), 1, F(15, 4)), range(1, 13)):
        step = F(scale, q*q)
        samples = [0, step]
        for k in range(1, 2*q):
            samples.append(2*(samples[k]+step) - samples[k-1])
        check(samples[q] == scale, 'unit calibration')
        for i, j in product(range(-q, q+1), repeat=2):
            check(samples[abs(i)] == scale * F(i, q)**2, 'rational score')
            check(samples[abs(i+j)] + samples[abs(i-j)] ==
                  2*(samples[abs(i)]+samples[abs(j)]), 'parallelogram')
    # Preserving the even part does not identify the individual loss.
    def loss(x):
        return x*x + x**3/(1+x*x)
    t = F(2, 3)
    check(loss(t)+loss(-t) == 2*t*t and loss(t) != loss(-t), 'odd perturbation')
    # Uniform signed readings recover a squared norm, with all mixed terms gone.
    for d in range(3, 8):
        z = tuple(F(i-2, 3) for i in range(d))
        for j in range(d):
            residual = [v - (i == j) for i, v in enumerate(z)]
            total = sum(sum(a*b for a, b in zip(residual, signs))**2
                        for signs in product((-1, 1), repeat=d))
            check(total == 2**d * sum(x*x for x in residual), 'sign average')


def radius(stages):
    return sum(b * prod(a for a, _ in stages[i+1:])
               for i, (_, b) in enumerate(stages))


def margins():
    # Enumerate signed endpoint histories, allowing each gain to reverse sign.
    # Compare the reachable set to the sum of source errors times suffix gains.
    alphabet = ((0, 0), (0, HALF), (2, 0), (HALF, 1), (F(3, 2), F(1, 3)))
    traces = 0
    radii = set()
    for length in range(5):
        for stages in product(alphabet, repeat=length):
            values = {0}
            for a, b in stages:
                values = {s*a*x+t*b for s, t, x in product((-1, 1), (-1, 1), values)}
            limit = radius(stages)
            check((min(values), max(values)) == (-limit, limit), 'endpoint error')
            radii.add(limit)
            traces += 1
    boxes = 0
    for eta, defect, left, right in product(sorted(radii), (0, HALF, 2), (-1, 0, 1), (-1, 0, 1)):
        margin = eta + left*HALF
        gap = eta + defect + right*HALF
        extrema = []
        for report in (margin+defect, gap):
            # Independent box. The worst allowed report is its lower endpoint.
            extremes = [report-e+d for e, d in product((-eta, eta), (-defect, defect))]
            extrema.append(min(extremes))
        check(min(extrema) == min(margin, gap-defect)-eta, 'sharp constant')
        check((min(extrema) > 0) == (margin > eta and gap > eta+defect),
              'strict boundary')
        boxes += 1
    return traces, boxes


def drops():
    # Each row lists the oriented report, ideal, projection and fine value.
    good = (3, 2, 2, 2)
    cases = (
        (2, good, good, 3, 1),
        (4, good, good, 3, 1),
        (2, (3, -1, -1, -1), good, 3, 1),
        (2, good, (HALF, -HALF, -HALF, -HALF), HALF, 1),
        (2, (3, 2, 2, -1), good, 3, 0),
    )
    eta = radius(((1, 1),))
    for index, (power, plus, minus, gap, resolution) in enumerate(cases):
        pair = plus, minus
        m, delta = 2, 1
        floor = min(m, gap-delta)-eta
        def score(x):
            return x**power
        # A single refutation suffices for the non-quadratic case.
        h1 = (score(0) == 0 and score(1) > 0 and score(-1) == score(1)
              and score(2)+score(0) == 4*score(1))
        h2 = all(abs(rep-ideal) <= eta for rep, ideal, _, _ in pair)
        h3 = (gap > eta+delta and plus[0] >= m+delta and minus[0] >= gap
              and all(abs(proj-ideal) <= delta for _, ideal, proj, _ in pair))
        h4 = resolution >= 1 and all(proj == fine for _, _, proj, fine in pair)
        failed = [k for k, ok in enumerate((h1, h2, h3, h4), 1) if not ok]
        check(failed == ([index] if index else []) and m > eta, 'drop isolation')
        weighted = all(score(HALF)*row[-1] >= floor*score(1)*HALF**2 for row in pair)
        if index == 1:
            check(not weighted and score(HALF) != HALF**2, 'quartic leak')
        elif index:
            check(min(plus[-1], minus[-1]) < 0, 'silent sign error')
        else:
            check(weighted and min(plus[-1], minus[-1]) >= floor > 0, 'base case')
    # A trace which changes twice can pass an endpoint comparison.
    excursion = (2, -1, 2)
    check(excursion[0] == excursion[-1] and len(set(excursion)) > 1,
          'endpoint-only test misses local change')
    # An oriented negative row represents the opposite physical sign.
    check(-cases[3][2][0] < 0 < -cases[3][2][-1], 'eliminated direction')


def shear():
    # Enumerate actual images of entire observation cells, including cancellation.
    count = 0
    for m in range(1, 6):
        size = 1 << m
        for first, second in product(range(size), repeat=2):
            final = first+second
            def threshold(s):
                return (size // gcd(size, s)).bit_length()-1
            for r in range(m+1):
                y = range(0, size, 1 << r)
                path = {(first*w % size, final*w % size) for w in y}
                terminal = {v for _, v in path}
                check(len(terminal) == 1 << max(0, threshold(final)-r), 'terminal fibre')
                check(len(path) == 1 << max(0, threshold(first)-r, threshold(second)-r),
                      'path fibre')
                count += 1
    # For shear 2 modulo 8, kernel and label equivalences coincide.
    for r in range(4):
        for y, z in product(range(8), repeat=2):
            if (y-z) % (1 << r):
                continue
            if r >= 2:
                check((2*y-2*z) % 8 == 0 and y % 4 == z % 4, 'guard label')
            gain = (1, HALF)[y % 4 == 0]
            initial = F(y-3, 5)
            final = gain*initial
            check(final/gain == initial and
                  initial**2-final**2 == (1-gain**2)*initial**2 >= 0, 'recovery')
    check(2 % 2 == 0 and 2*2 % 8 != 0, 'coarse collision')
    # A two-bit state can lose a projected bit on step one and recover it on two.
    check({(2*w % 2, w % 2) for w in range(2)} == {(0, 0), (0, 1)}, 'return')
    return count


def cycle():
    # A quadratic sequence has two vanishing third differences. Correct one
    # lane by solving these two equations without fitting any triples.
    prime = 65521
    rows = ((-1, 3, -3, 1, 0), (0, -1, 3, -3, 1))
    def correct(word):
        residual = [sum(x*y for x, y in zip(word, r)) % prime for r in rows]
        answers = set()
        for j in range(5):
            i = int(rows[0][j] == 0)
            amount = residual[i]*pow(rows[i][j], -1, prime) % prime
            if all((d-amount*r[j]) % prime == 0 for r, d in zip(rows, residual)):
                a, b, c = [word[q]-amount*(q == j) for q in range(3)]
                answers.add((3*a-3*b+c) % prime)
        return answers
    for k, err in product(range(5), (0, 1, -7, 91)):
        chord = [11+i+2*i*i+i**4+err*(i == k+1) for i in range(1, 6)]
        path = [7-i+3*i*i+i**4 for i in range(1, 6)]
        check(correct([u-v for u, v in zip(chord, path)]) == {4}, 'cycle residual')
    for lane in range(5):
        message = [504+17*k+5*k*k for k in range(1, 6)]
        message[lane] -= 257
        check(correct(message) == {504}, 'matrix coefficient')
    check(correct((0, 0, 2, 6, 0)) == {2}, 'two errors can imitate one')


def arithmetic():
    # Alternate upper and lower truncations for exp(-1/2), in Horner form.
    # Reciprocation reverses the order because both bounds are positive.
    def inverse_series(n):
        h = F(1)
        for j in reversed(range(1, n+1)):
            h = 1-h/(2*j)
        return 1/h
    lower, upper = inverse_series(10), inverse_series(9)
    reading, spacing = F(211, 128), F(1, 2048)
    check(1 < reading < lower < upper < reading+spacing < 2, 'local spacing')
    check(lower-reading > spacing/2, 'nearest rounding would be a stronger claim')
    check((upper-reading)*2048 < 1, 'amplified enclosure')
    # Multiply by a known column and round the product to a coarser grid.
    # Finite interval endpoints suffice because this map is affine.
    gain = F(-5, 2)
    final = F(-33, 8)
    steps = ((0, spacing), (abs(gain), F(1, 32)))
    check(abs(final-gain*reading) <= steps[1][1], 'second rounding')
    check(max(abs(final-gain*x) for x in (lower, upper)) <= radius(steps),
          'propagated absolute error')
    # Signed radix decomposition. Every partial sum of products of the
    # small digits fits the declared accumulator, recombination is unbounded.
    radix = 16
    def digit(n, j):
        return (-1 if n < 0 else 1) * (abs(n)//(radix**j) % radix)
    def dot(xs, ys, bits):
        check(len(xs) == len(ys) and max(map(abs, xs+ys)) < radix**3, 'digit range')
        total = 0
        for j, k in product(range(3), repeat=2):
            acc = 0
            for x, y in zip(xs, ys):
                acc += digit(x, j)*digit(y, k)
                check(-(1 << (bits-1)) <= acc < (1 << (bits-1)), 'partial overflow')
            total += acc * radix**(j+k)
        return total
    rows = ((-257, 1023, 39), (4095, -1024, -128))
    columns = ((-1007, -5, 256), (273, 77, -257))
    for x, y in product(rows, columns):
        check(dot(x, y, 16) == sum(a*b for a, b in zip(x, y)), 'limb product')
    reject(lambda: dot((15, 15), (15, -15), 8), 'partial overflow')


def product_bounds():
    # A bilinear operation cannot generally be charged at the ideal inputs
    # alone. Exhaust the independent corners for one small matrix product.
    left = ((1, -2), (3, 0))
    right = ((0, 4), (5, -1))
    r, s = F(1, 3), F(1, 5)
    for corner in product((-1, 1), repeat=8):
        for i, j in product(range(2), repeat=2):
            exact = noisy = budget = 0
            for k in range(2):
                a, b = left[i][k], right[k][j]
                exact += a*b
                noisy += (a+r*corner[2*i+k])*(b+s*corner[4+2*k+j])
                budget += r*abs(b)+abs(a)*s+r*s
            check(abs(noisy-exact) <= budget, 'product envelope')
    check((0+r)*(0+s) > 0*r+0*s, 'mixed error is essential')
    # A symmetric entry error can increase the quadratic error by dimension.
    check(sum(r for _ in range(4)) == 2*r*2 > r*2, 'entry versus form')


def inertia():
    # A non-diagonal change of basis. Opposite definite restrictions force
    # one sign each, irrespective of the cross term. The constrained form
    # uses the actual positive subspace, not an arbitrary line.
    for positive, negative, cross in product((HALF, 3), (1, F(2, 3)), (-13, 0, 9)):
        a = positive+2*cross-negative
        b = 2*positive+3*cross-negative
        c = 4*positive+4*cross-negative
        check(a*c-b*b == -positive*negative-cross**2 < 0, 'split inertia')
        check(a-2*b+c == positive and 4*a-4*b+c == -negative, 'restriction')
        for x, y in product(range(-3, 4), repeat=2):
            u, v = x+2*y, x+y
            check(a*x*x+2*b*x*y+c*y*y ==
                  positive*(u+F(cross, positive)*v)**2 -
                  (negative+F(cross*cross, positive))*v*v, 'Schur identity')
    # Restricting the wrong coordinate leaves a negative vector.
    constrained = [(x, y) for x, y in product((-1, 0, 1), repeat=2) if x == 0]
    check(min(x*x-y*y for x, y in constrained) == -1, 'wrong side constraint')


def worked_forms():
    # Work in mean and difference coordinates to test the heat step.
    for m, d in product((F(4, 3), -2, 0), (F(-7, 5), 0, 3)):
        before = m+d, m-d
        after = m+HALF*d, m-HALF*d
        check(sum(after) == sum(before), 'conserved mean')
        dissipated = sum(v*v for v in before)-sum(w*w for w in after)
        check(dissipated == F(3, 8)*(before[0]-before[1])**2, 'heat dissipation')
    # Recover the Gram entries by polarisation of the scalar form.
    for k in (2, 3):
        def form(a, b):
            return k*(a+12*b)*(a+14*b)
        x, y = form(1, 0), form(0, 1)
        z = HALF*(form(1, 1)-x-y)
        check((x, z, y) == (k, 13*k, 168*k), 'sheared form')
        check(x*y-z*z == -k*k and form(-13, 1) == -k, 'negative line')
        for length in range(6):
            tail = sum(F(j+1, 7)**2 for j in range(length))
            check(form(1, 0)+k*tail == k*(1+tail), 'positive tail')


def joined_example():
    # Rebuild the partial sum from its highest term, then derive the tail
    # cap from its ratio to the eighth term.
    value = F(1)
    for j in range(8, 0, -1):
        value = 1 + value/(2*j)
    eighth = F(1, prod(range(2, 17, 2)))
    width = eighth * F(10, 171)
    check(value == F(17017969, 10321920) and 2048*width == F(1, 86184),
          'calibration interval')
    report_input = F(211, 128)
    check(report_input < value < value+width < report_input+F(1, 2048),
          'report outside the reference interval')
    report = 3378-2048*value
    check(report == F(7151, 5040) and report-2 == F(-2929, 5040), 'reported score')
    delta, margin, gap = F(1, 32), F(5, 4), F(4, 3)
    check((report-margin-delta, report-gap) == (F(1387, 10080), F(431, 5040)),
          'floor surpluses')
    path = ((1, F(1, 2048)), (2048, 0), (1, 0))
    signed = (0, report_input-value, report-2, report-2)
    for i, (gain, allowance) in enumerate(path):
        check(abs(signed[i+1]) <= gain*abs(signed[i])+allowance, 'stage witness')
    floor = min(margin, gap-delta)-radius(path)
    check(radius(path) == 1 and floor == F(1, 4), 'joined bound')
    # Test all fine states, including iteration of the guarded update.
    for x, y in product(range(8), repeat=2):
        label = y % 4
        fine = 2+2048*width*label/3
        check(floor <= fine and 0 <= fine-2 <= delta, 'fine defect')
        amplitude = F(x-y, 5)
        start = fine*amplitude**2
        charged = 0
        for _ in range(4):
            before = amplitude
            if label == 0:
                amplitude *= HALF
            charged += fine*(before-amplitude)*(before+amplitude)
            x = (x+2*y) % 8
            check((x-2*label) % 8 == (x-2*y) % 8, 'guarded inverse')
            check(start == charged+fine*amplitude**2 and
                  start >= charged+floor*amplitude**2, 'weighted account')
    # The second chart product has entries of magnitude at most 39 as
    # inputs, even though its output contains 504. Check each place value.
    check(2*7**2 <= 127 and 2*7**2 > 63, 'uniform accumulator width')
    for a, b in product(range(-39, 40), repeat=2):
        ha, la = divmod(abs(a), 8)
        hb, lb = divmod(abs(b), 8)
        check(la*lb+8*(ha*lb+hb*la)+64*ha*hb == abs(a*b), 'two-limb expansion')


def reject(operation, reason):
    try:
        operation()
    except ValueError as exc:
        check(str(exc) == reason, 'unexpected rejection')
        return
    raise ValueError('missed mutation '+reason)


def manifest(raw):
    entries = {}
    for line in raw.splitlines():
        match = re.fullmatch(r'([0-9a-f]{64})  ([-A-Za-z0-9_.]+)', line)
        check(match is not None, 'manifest syntax')
        digest, name = match.groups()
        check(name not in entries, 'duplicate entry')
        entries[name] = digest
    check(entries.keys() == FILES, 'manifest coverage')
    return entries


def lean_bytes(content):
    body = content.decode('utf-8')
    for token in ('sorry', 'admit', 'axiom', 'native_decide', 'unsafe'):
        check(token not in body, 'forbidden token')
    check(sha256(content).hexdigest() == REVIEWED, 'unreviewed source')


def bundle():
    listing = ROOT / 'SHA256SUMS.txt'
    check(listing.is_file() and not listing.is_symlink(), 'manifest path')
    raw = listing.read_text(encoding='ascii')
    entries = manifest(raw)
    for name in sorted(entries):
        path = ROOT / name
        check(path.is_file() and not path.is_symlink(), 'file type '+name)
        content = path.read_bytes()
        check(sha256(content).hexdigest() == entries[name], 'checksum '+name)
        if name.endswith('.md'):
            doc = content.decode('utf-8')
            check(all(x not in doc for x in ('\u2013', '\u2014')), 'typography')
    source = (ROOT / SOURCE).read_bytes()
    lean_bytes(source)
    reject(lambda: lean_bytes(source+b'\n'), 'unreviewed source')
    reject(lambda: lean_bytes(source+b'\n-- sorry'), 'forbidden token')
    lines = raw.splitlines()
    reject(lambda: manifest('\n'.join(lines[1:])), 'manifest coverage')
    reject(lambda: manifest('\n'.join(lines+lines[:1])), 'duplicate entry')
    reject(lambda: manifest(raw.replace(SOURCE, '../'+SOURCE)), 'manifest syntax')


def main(args):
    check(args in ([], ['--bundle']), 'use no argument or --bundle')
    scores()
    traces, boxes = margins()
    drops()
    arithmetic()
    product_bounds()
    inertia()
    worked_forms()
    joined_example()
    cycle()
    fibres = shear()
    if args:
        bundle()
    print('Exact tests passed | score | arithmetic | inertia | cycle | horizon')
    print(f'{traces} stage lists | {boxes} margin boxes | {fibres} shear cases | 4 isolated drops')
    if args:
        print('Reviewed Lean source and eight manifest entries matched')


if __name__ == '__main__':
    try:
        main(sys.argv[1:])
    except (ValueError, OSError) as error:
        print('FAIL', error)
        sys.exit(1)
