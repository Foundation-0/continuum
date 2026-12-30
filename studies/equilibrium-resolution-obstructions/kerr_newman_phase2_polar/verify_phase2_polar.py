"""Checks for README.md: charged, spinning interiors past phase 1.99, the critical curve c1 = 0 and the third-bounce registration.

python3 -I -B verify_phase2_polar.py          checks, live runs and planted errors; about half a minute on 4 cores
python3 -I -B verify_phase2_polar.py --write  recomputes results.json; about 5 minutes on 8 cores
Needs NumPy.  Shares no code with the scripts of PR 102.
"""
import hashlib
import json
import math
import os
import sys
import types
from decimal import Decimal as D, getcontext
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import interior_solver as solver  # noqa: E402
import numpy as np  # noqa: E402

getcontext().prec = 50
CASES = ((.9, .1, 30.), (.9, .1, 100.), (.5, .5, 30.), (.5, .5, 100.), (.5, .5, 300.), (.2, .9, 30.), (.2, .9, 100.), (0., .6, 30.), (0., .6, 100.))
A_MIN = (.4046, .3758, .4517, .3980, .3709, 1.2615, 1.2274, .5382, .4742)     # published in CHARGE_AND_SPIN.md
REGISTRATION = "482fcbf7976d5bda459cbf31006949013e253abe7c4877fc1e25eb6847d79810"
KS = (1.5, 2, 2.5, 3, 3.5, 4, 4.5, 5, 5.5, 6, 6.5, 7)


# ---------------------------------------------------------------- c1, c2 and the critical curve
def atan(x):
    n = 0
    while x > D('0.1'):
        x, n = x / (1 + (1 + x * x).sqrt()), n + 1
    s = t = x
    k = 1
    while abs(t) > D(10)**-48:
        t, k = -t * x * x, k + 2
        s += t / k
    return s * 2**n


def c1(a, d, sign=1, last=16):
    """second-order area coefficient of the constant-K slices; d = sqrt(1 - a^2 - Q^2)"""
    r = 1 - d
    A = r * r + a * a
    B = atan(a / r) / (a * r)
    return sign * (B * ((1 - r * r) / (2 * A) + D(1) / 4 - A / (16 * r * r)) - d * d / (2 * A * A) - 1 / (8 * A) - 1 / (last * r * r))


def c2(a, d):
    """fourth-order coefficient, closed form from ../kerr_newman_kappa_spin"""
    r = 1 - d
    A, B = r * r + a * a, atan(a / r) / (a * r)

    def q(n, m):
        return D(n) / m
    U = (q(377, 2048) * A / r**6 - q(25, 256) / r**5 - q(15, 64) / (r**4 * A) - q(361, 3072) / r**4 + q(3, 16) / (r**3 * A * A) + q(35, 384) / (r**3 * A)
         - q(1, 16) / (r * r * A**3) + q(7, 32) / (r * r * A * A) + q(109, 480) / (r * r * A) - q(1, 8) / (r * A**3) - q(67, 96) / (r * A * A) - q(1, 8) / A**4
         + q(9, 8) / A**3 - q(287, 1920) / A**2 + q(1, 2) * r / A**4 - q(113, 48) * r / A**3 - q(3, 4) * r * r / A**4 + q(839, 480) * r * r / A**3
         + q(1, 2) * r**3 / A**4 - q(1, 8) * r**4 / A**4)
    V = (q(377, 2048) * A * A / r**6 - q(25, 256) * A / r**5 - q(15, 64) / r**4 - q(123, 512) * A / r**4 + q(3, 16) / (r**3 * A) + q(5, 32) / r**3
         - q(1, 16) / (r * r * A * A) + q(3, 8) / (r * r * A) + q(37, 128) / r**2 - q(1, 4) / (r * A * A) - q(3, 4) / (r * A) + q(1, 4) / A**3
         + q(3, 4) / A**2 + q(3, 16) / A - q(1, 2) * r / A**3 - q(1, 2) * r / A**2 + q(1, 16) * r * r / A**2 + q(1, 2) * r**3 / A**3 - q(1, 4) * r**4 / A**3)
    return U + V * B - c1(a, d)**2 / 2


def c1_average(a, d, n=200):
    """the same coefficient as the angular average in CHARGE_AND_SPIN.md, section 3"""
    x, w = np.polynomial.legendre.leggauss(n)
    r = 1 - d
    A, q, S = r * r + a * a, 1 - x * x, r * r + a * a * x * x
    return float(np.sum(w / 2 * ((2 * r + d * a * a * q / A) * d / (2 * S * A) - a**4 * q * x * x / (2 * S**3))))


def root(f, lo, hi, steps=150):
    for _ in range(steps):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) < 0 else (lo, mid)
    return (lo + hi) / 2


def critical_d(a):
    return root(lambda d: c1(a, d), D(0), a**4 / 5)


def critical_spin(Q=D(0)):
    """a on the curve for a given charge"""
    return root(lambda a: -c1(a, (1 - a * a - Q * Q).sqrt()), (1 - Q * Q).sqrt() * D('.9'), (1 - Q * Q).sqrt() * (1 - D(10)**-20))


def crossover(lam):
    """min over y of lam/y + 1/y^2 + y/9"""
    y = np.exp(np.linspace(-1.5, 8, 200001))
    F = lam / y + 1 / y**2 + y / 9
    i = int(np.argmin(F))
    return float(F[i]), float(y[i])


# ---------------------------------------------------------------- runs of the full equations
def interior(job, mod=solver):
    """one of the nine cases, from the exact start through two bounces towards phase 2"""
    Q, a, Ec, n1, n2, tol, kmax = job
    I = mod.Interior(n1, a, Q, Ec)
    R = mod.Run(I, tol)
    peak = dict(slice=0., point=0., phase=0., angle=0., share=1.)
    out, off, smallest = dict(Q=Q, a=a, Ec=Ec, grids=[n1, n2], tol=tol), [0], [1e99]

    def watch(R, d):
        if R.steps % 3 == 0:
            h, mo, size, _ = I.constraints(d, R.Y)
            e = np.maximum(abs(h), abs(mo))
            i = int(np.argmax(e / size))
            peak['slice'] = max(peak['slice'], float(e.max() / size.max()))
            if e[i] / size[i] > peak['point']:
                peak.update(point=float(e[i] / size[i]), phase=off[0] + d, angle=float(I.Th[i]), share=float(size[i] / size.max()))
            if off[0] == 0:
                smallest[0] = min(smallest[0], I.area(R.Y))
        return False

    def lengths(Y):
        return np.array([Y[2], Y[0] / 2, Y[1] - Y[0] / 2])
    R.go('phase', 0, .99, watch)
    off[0] = 1
    R.go('phase', -.01, .4, watch)
    R.remap = False
    before = lengths(R.Y)
    R.go('phase', .4, .5, watch)
    k = np.array([-R.Y[5], R.Y[4] / 2, R.Y[5] - R.Y[4] / 2]) / math.sqrt(Ec)
    x = I.measure(.5, R.Y)
    R.go('phase', .5, .6, watch)
    grow = lengths(R.Y) - before
    R.remap = True
    T = math.sqrt(2 / 3) * math.log(math.tan(.3 * math.pi) / math.tan(.2 * math.pi))
    out['bounce2'] = dict(sigma2=x['sigma2'] / Ec, twist=x['twist'], pole=k[:, 0].tolist(), growth=np.exp(grow[:, 0]).tolist(), worst=float(abs(grow - T * k).max()))
    R.go('phase', .6, .9, watch)
    x = I.measure(-.1, R.Y)
    out.update(area_min=smallest[0], until_1_9=dict(peak), late=[dict(k=1., peak=max(x['ham'], x['mom']), **x)])
    R.finer(n2)
    R.waves, R.smooth, R.modes, R.every = .3, .12, .2, 5
    peak['point'] = 0.
    last = 1.
    for k in KS:
        if k > kmax or not R.go('late', last * math.log(10), k * math.log(10), lambda R, d: watch(R, d) or peak['point'] > .01):
            break
        last = k
        x = I.measure(-10.**-k, R.Y)
        out['late'].append(dict(k=k, peak=peak['point'], **x))
    return out


def smallest_area(job, mod=solver):
    """ln(A_min/A_-) at the first bounce; phi0 is a first guess for its place"""
    a, Q, Ec, phi, n, tol = job
    r = (a * a + Q * Q) / (1 + math.sqrt(1 - a * a - Q * Q))
    R, last = None, 0.
    for _ in range(8):
        t, u = phi * np.linspace(.88, 1.12, 7), []
        if R is None or t[0] * I.w / math.pi < last:
            I = mod.Interior(n, a, Q, Ec)
            R, last = mod.Run(I, tol, remap=False, cfl=1.), 0.
        for x in t * I.w / math.pi:
            R.go('phase', last, x)
            last = x
            u.append(math.log(I.area(R.Y) / (r * r + a * a)))
        co = np.polyfit(np.linspace(-1, 1, 7), u, 6)
        z = np.linspace(-1, 1, 20001)
        val = np.polyval(co, z)
        i = int(np.argmin(val))
        phi *= 1 + .12 * z[i]
        if abs(z[i]) < .6:
            break
    x = I.measure(last, R.Y)
    return dict(a=a, Q=Q, Ec=Ec, u=float(val[i]), phi=float(phi), error=max(x['ham'], x['mom']))


def slice_minimum(job, mod=solver):
    """smallest ln(area/A_-) over the constant-K slices of general relativity"""
    a, Q, lo, hi, n = job
    r = (a * a + Q * Q) / (1 + math.sqrt(1 - a * a - Q * Q))
    I = mod.Interior(n, a, Q, 0.)
    R, t, u, last = mod.Run(I, 1e-11, remap=False, cfl=1.), np.linspace(lo, hi, 9), [], 0.
    for x in t:
        R.go('gr', last, x)
        last = x
        u.append(math.log(I.area(R.Y) / (r * r + a * a)))
    co = np.polyfit(np.linspace(-1, 1, 9), u, 8)
    z = np.linspace(-1, 1, 20001)
    val = np.polyval(co, z)
    i = int(np.argmin(val))
    return dict(a=a, Q=Q, u=float(val[i]), phi=float(lo + (hi - lo) * (z[i] + 1) / 2))


def point_for(lam, Ec, Q):
    """spin with c1 = lam c2^(2/3) E_c^(-1/3) at charge Q"""
    Q = D(repr(Q))

    def f(d):
        a = (1 - d * d - Q * Q).sqrt()
        return float(c1(a, d)) - lam * float(c2(a, d))**(2 / 3) * Ec**(-1 / 3)
    d = root(f, D('1e-6'), D('0.3'), 100)
    a = (1 - d * d - Q * Q).sqrt()
    return float(a), float(c1(a, d)), float(c2(a, d))


def do(job):
    return dict(interior=interior, area=smallest_area, minimum=slice_minimum)[job[0]](job[1])


def compute():
    jobs, where = [], []
    for c in sorted(CASES, key=lambda c: -(c[1] > .4)):
        for grids in ((256, 384), (192, 256)):
            jobs.append(('interior', (*c, *grids, 1e-9, 7)))
            where.append(('interior', None))
    a0 = float(critical_spin())
    d9 = critical_d(D('.9'))
    curve = ((a0, 0., float(c2(D(repr(a0)), (1 - D(repr(a0))**2).sqrt()))), (.9, float((1 - D('.81') - d9 * d9).sqrt()), float(c2(D('.9'), d9))))
    for a, Q, cc in curve:
        for Ec in (1e4, 1e5, 1e6, 1e7, 1e8):
            jobs.append(('area', (a, Q, Ec, (18 * cc * Ec)**(1 / 6), 48, 1e-11)))
            where.append(('critical', dict(c2=cc)))
    for Ec in (1e5, 1e6, 1e7, 1e8):
        for a, Q, phi in ((.999, 0., 6.29), (.9, .4355, 4.65)):
            jobs.append(('area', (a, Q, Ec, phi, 48, 1e-11)))
            where.append(('beyond', {}))
    for lam, Q in ((-1., 0.), (-1., .6), (1., 0.), (3., 0.), (3., .6), (5., 0.)):
        for Ec in (1e6, 1e8):
            a, x1, x2 = point_for(lam, Ec, Q)
            jobs.append(('area', (a, Q, Ec, math.sqrt(crossover(lam)[1] * (x2 * Ec)**(1 / 3)), 48, 1e-11)))
            where.append(('crossover', dict(lam=lam, c1=x1, c2=x2)))
    for j in ((.999, 0., 5., 8., 64), (.9, .4355, 3.7, 5.9, 64)):
        jobs.append(('minimum', j))
        where.append(('minimum', {}))
    out = dict(interior=[], critical=[], beyond=[], crossover=[], minimum=[])
    with Pool(8) as pool:
        for r, (key, extra) in zip(pool.imap(do, jobs, chunksize=1), where):
            r.update(extra or {})
            out[key].append(r)
    out['interior'].sort(key=lambda r: (CASES.index((r['Q'], r['a'], r['Ec'])), r['grids'][1]))
    return out


# ---------------------------------------------------------------- checks
def reissner_nordstroem(Q, Ec, phase, n=4000):
    """ln(area/4 pi) without spin: two ordinary equations, by fourth-order steps"""
    w = math.sqrt(2 / (3 * Ec))
    r = (3 + math.sqrt(9 - 8 * Q * Q)) / 4

    def f(t, z):
        u, y = z
        s, e = math.sin(w * t), math.exp(-u)
        E, K, W = Ec * s * s, -math.sin(2 * w * t) / (2 * w), -e + 2 * Q * Q * e * e
        N = 1 / (E / 2 + y * y + Q * Q * e * e)
        return 2 * N * (K / 3 + y / math.sqrt(6)), N * (-K * y + 2 * W / math.sqrt(6))
    z, h = (2 * math.log(r), -math.sqrt(2 / r**2 - 2 * Q * Q / r**4)), phase * math.pi / w / n
    for i in range(n):
        t = i * h
        k = [f(t, z)]
        for s in (h / 2, h / 2, h):
            k.append(f(t + s, tuple(x + s * v for x, v in zip(z, k[-1]))))
        z = tuple(x + h / 6 * (p + 2 * q + 2 * r_ + s) for x, p, q, r_, s in zip(z, *k))
    return z[0]


def solver_checks(mod):
    """name of the first check that a version of the solver fails, or nothing; for the shipped one and the planted errors"""
    I = mod.Interior(48, .5, .5, 30.)
    h, mo, size, _ = I.constraints(0., I.y)
    C = I.charges(I.y)
    if not max((abs(h) / size).max(), (abs(mo) / size).max()) < 1e-9:
        return 'start'
    if not (abs(C[0] - .5) < 1e-10 and abs(abs(C[1]) - .5) < 1e-5):
        return 'charges'
    G = mod.Interior(32, .5, .5, 0.)
    R = mod.Run(G, 1e-9, remap=False, cfl=1.)
    B = solver.Basis(32)
    r = solver.slice_radius(B, .5, .5, -1.5)                                  # exact slice K = -1.5, by a separate Newton solution
    Dl, sn = 2 * r - r * r - .5, np.sin(B.s)
    P = ((r * r + .25)**2 + Dl * .25 * sn**2) * (1 - (B.D['EE'] @ r)**2 / Dl)
    exact = float((B.I['OE'] @ (np.sqrt(np.maximum(P, 0)) * sn)) @ (1 / (2 * np.arange(32) + 1)))
    if not (R.go('gr', 0, 1.5, lambda R, d: R.steps > 2000) and abs(G.area(R.Y) / exact - 1) < 1e-7):
        return 'exact slice'
    R, seen = mod.Run(I, 1e-8), []
    ok = R.go('phase', 0, .85, lambda R, d: seen.append(I.area(R.Y)) or not np.isfinite(seen[-1]) or R.steps > 3000)
    x = I.measure(R.d, R.Y)
    if not (ok and max(x['ham'], x['mom']) < 1e-4):
        return 'wall run'
    if not abs(min(seen) / .451748 - 1) < 2e-4:
        return 'smallest area'
    N = mod.Interior(8, 0., .5, 30.)
    Z = mod.Run(N, 1e-10, remap=False, cfl=1.)
    if not (Z.go('phase', 0, .7, lambda R, d: R.steps > 3000) and abs(math.log(N.area(Z.Y)) - reissner_nordstroem(.5, 30., .7)) < 1e-6):
        return 'no spin'
    ok = R.go('phase', .85, .99) and R.go('phase', -.01, .3, lambda R, d: R.steps > 3000)     # the points move only after phase 1
    x = I.measure(R.d, R.Y)
    if not (ok and R.maps > 0 and max(x['ham'], x['mom']) < 2e-6 and abs(I.area(R.Y) / 183.156107 - 1) < 1e-6):     # area on 64 points
        return 'moved points'
    return ''


def curve_checks(c1=c1):
    bad = []

    def test(name, ok):
        if not ok:
            bad.append(name)
    test('average', all(abs(float(c1(D(str(a)), D(str(d)))) - c1_average(a, d)) < 1e-11 * (1 + abs(c1_average(a, d))) for a, d in ((.6, .8), (.5, .7), (.9, .1), (.3, .05))))
    d = D('.6')
    test('no spin', abs(c1(D('1e-6'), d) - d / (1 - d)**3) < D('1e-8'))
    test('extremal line', all(c1(D(i) / 50, D(0)) < 0 for i in range(1, 51)))
    changes = 0
    for i in range(1, 34):
        a = D(i) / 33 * D('.995')
        top = (1 - a * a).sqrt()
        s = [c1(a, top * j / 60) > 0 for j in range(60)]
        changes = max(changes, sum(x != y for x, y in zip(s, s[1:])))
        if s[0] or not s[-1]:
            changes = 99
    test('one crossing', changes == 1)
    if not bad:
        test('no charge', abs(critical_spin() - D('0.99621677')) < D('5e-9'))
        test('corner', abs(critical_d(D('.02')) / D('.02')**4 * 15 - 1) < D('1e-3'))
    return bad


def polynomial_identity():
    """derivative of a(3+a^2)/((1+a^2)(3-a^2)) minus 1/(1+a^2) equals 16 a^4/((1+a^2)^2 (3-a^2)^2), in x = a^2, exact integers"""
    def mul(p, q):
        r = [0] * (len(p) + len(q) - 1)
        for i, u in enumerate(p):
            for j, v in enumerate(q):
                r[i + j] += u * v
        return r
    den = mul([1, 1], [3, -1])                                                 # 3 + 2x - x^2
    left = mul([3, 3], den)                                                    # (3a + a^3)' den
    right = mul([0, 3, 1], [4, -4])                                            # (3a + a^3) den'
    top = [u - (right[i] if i < len(right) else 0) for i, u in enumerate(left)]
    other = mul([1, 1], mul([3, -1], [3, -1]))
    n = max(len(top), len(other))
    return [(top + [0] * n)[i] - (other + [0] * n)[i] for i in range(n)] == [0, 0, 16] + [0] * (n - 3)


def pairs(res):
    return [(res['interior'][2 * i], res['interior'][2 * i + 1]) for i in range(len(CASES))]


def data_checks(res, power=2 / 3, twist=10 / 3):
    bad = []

    def test(name, ok):
        if not ok:
            bad.append(name)
    for i, (coarse, fine) in enumerate(pairs(res)):
        name = str(CASES[i])
        at = {x['k']: x for x in fine['late']}
        both = [(at[x['k']], x) for x in coarse['late'] if x['k'] in at]
        test(name + ' area', abs(fine['area_min'] - A_MIN[i]) < 1e-4)
        test(name + ' reach', max(at) >= 4 and max(x['k'] for _, x in both) >= 3.5)
        test(name + ' constraints', all(max(x['ham'], x['mom'], x['peak']) < .01 for x in fine['late']) and fine['until_1_9']['slice'] < 1e-3)
        test(name + ' grids', all(abs(x[q] - y[q]) <= .02 * abs(x[q]) for x, y in both for q in ('sigma2', 'ric', 'area', 'light', 'twist')))
        test(name + ' below E_c', all(max(x['sigma2'], x['ric'], x['light']) < .1 * fine['Ec'] for x in fine['late']))
        test(name + ' twist', max(x['twist'] for x in fine['late']) > .5)
        b = fine['bounce2']
        test(name + ' second bounce', abs(b['sigma2'] - 1) < .01 and max(abs(u - v) for u, v in zip(b['pole'], (.408248, .408248, -.816497))) < .005
             and max(abs(u / v - 1) for u, v in zip(b['growth'], (1.23735, 1.23735, .65315))) < .002 and b['worst'] < .02)
        if i < 2:
            s = math.log10(at[2.5 - i * .5]['twist'] / at[2 - i * .5]['twist']) / .5
            test(name + ' twist growth', abs(s - twist) < .03)
            test(name + ' area growth', abs(math.log10(at[1.5]['area'] / at[1.]['area']) / .5 - 4 / 3) < .01)
    x = {z['k']: z for z in pairs(res)[0][1]['late']}
    test('stretch', abs(x[7]['ric'] / x[5]['ric'] - 1) < .05 and x[7]['area'] / x[5]['area'] > 100 and x[7]['ric_mid'] < 1e-10 and x[2]['ric'] * x[2]['area'] > 500)
    for r in res['critical']:
        law = (18 * r['c2'])**(1 / 3) / 6 * r['Ec']**-power
        test('critical law', abs(1 - r['u'] / law) < 5 * r['Ec']**(-1 / 3) and r['error'] < 1e-5)
    for r in res['crossover']:
        test('crossover', abs(r['u'] * r['Ec']**(2 / 3) / r['c2']**(1 / 3) - crossover(r['lam'])[0]) < 8 * r['Ec']**(-1 / 3))
    for m in res['minimum']:
        s = sorted((r['Ec'], (r['u'] - m['u']) * r['Ec']) for r in res['beyond'] if r['a'] == m['a'])
        test('beyond', m['u'] < 0 and len(s) == 4 and abs(s[-1][1] / s[-2][1] - 1) < .01)
    return bad


PLANTED = (
    ('twist term with the wrong sign', 'N * (tt - tn + 2', 'N * (tn - tt + 2'),
    ('polar map: Jacobian upside down', 'B.D[t] / I.Ts[:, None]', 'B.D[t] * I.Ts[:, None]'),
    ('lapse without the polar term', 'rhs = I.cot + De', 'rhs = 0 * I.cot + De'),
    ('wall term too small by half', 'wall = 4 * sh / 3', 'wall = 2 * sh / 3'),
    ('wall energy left out', '- N * E * sh', '- 0 * N * E * sh'),
    ('light term with the wrong sign', '2 * (es - en)) + wall', '2 * (en - es)) + wall'),
    ('momentum constraint, one coefficient', 'Lp * (K - 1.5 * Ln) - .5 * (vn - Ln) * (vp - Lp) - np', 'Lp * (K - 1.4 * Ln) - .5 * (vn - Ln) * (vp - Lp) - np'),
    ('twist and light coupled at half strength', '4 * N * (u * y - a * f)', '2 * N * (u * y - a * f)'),
    ('light potential, sign of the twist', 'dy = -N * (K - .5 * vn) * y + Ni * (fp + f * (n1 + Lp - h)) / sn + N', 'dy = -N * (K - .5 * vn) * y + Ni * (fp + f * (n1 + Lp - h)) / sn - N'),
    ('start without the charge in the dragging', 'N0 = -a * (2 * r - Q * Q)', 'N0 = -a * (2 * r)'),
    ('constraint violation of 1e-4 at the start', 'z = dict(v=v, L=L,', 'z = dict(v=v, L=L + 1e-4 * np.cos(2 * I.B.s),'),
    ('moved points: wrong mirror symmetry', 'P[PAR[k]] @ Y[j]', "P['EE'] @ Y[j]"),
    ('clock too fast by 0.1%', 'x = math.pi * d', 'x = 1.001 * math.pi * d'),
)


def planted(i):
    if i < 0:
        return solver_checks(solver)
    name, old, new = PLANTED[i]
    with open(os.path.join(HERE, 'interior_solver.py'), encoding='utf-8') as fh:
        text = fh.read()
    if text.count(old) != 1:
        return ''                                                              # not planted: counts as not caught
    mod = types.ModuleType('planted')
    with np.errstate(all='ignore'):
        exec(compile(text.replace(old, new), 'planted', 'exec'), mod.__dict__)
        try:
            return solver_checks(mod)
        except (ValueError, FloatingPointError, np.linalg.LinAlgError, OverflowError) as e:
            return type(e).__name__


def live(i):
    if i == 0:
        return interior((.2, .9, 100., 128, 192, 1e-8, 3.))
    if i == 1:
        return interior((0., .6, 100., 160, 256, 1e-8, 2.5))
    return smallest_area((float(critical_spin()), 0., 1e6, 14.7, 40, 1e-10))


def task(t):
    return (planted if t[0] == 'planted' else live)(t[1])


def main():
    path = os.path.join(HERE, 'results.json')
    if '--write' in sys.argv:
        text = json.dumps(compute(), indent=0, sort_keys=True)
        with open(path, 'w', encoding='utf-8') as fh:
            fh.write(text + '\n')
        print('written')
        return 0
    with open(path, encoding='utf-8') as fh:
        res = json.load(fh)
    passed, total = 0, 0

    def report(name, ok, note=''):
        nonlocal passed, total
        passed, total = passed + bool(ok), total + 1
        print(('PASS  ' if ok else 'FAIL  ') + name + ('  ' + note if note else ''))
    tasks = [('live', 1), ('live', 0), ('live', 2)] + [('planted', i) for i in range(-1, len(PLANTED))]
    with Pool(4) as pool:
        got = dict(zip(tasks, pool.map(task, tasks, chunksize=1)))
    report('solver: start, exact slices, wall run, published area, moved points, no spin', got['planted', -1] == '', got['planted', -1])
    for i, c in ((0, 6), (1, 8)):
        a, b = got['live', i]['late'][-1], pairs(res)[c][1]
        s = next(x for x in b['late'] if x['k'] == a['k'])
        off = max(abs(a[q] / s[q] - 1) for q in ('sigma2', 'ric', 'area'))
        report('live run %s to phase 2 - 10^-%g: constraints below 1%%, stored values within 5%%' % (CASES[c], a['k']), a['k'] >= 2.5 and a['peak'] < .01 and off < .05)
    s = next(r for r in res['critical'] if r['Q'] == 0 and r['Ec'] == 1e6)
    report('live run on the critical curve reproduces the stored size', abs(got['live', 2]['u'] / s['u'] - 1) < 1e-4)
    bad = data_checks(res)
    report('stored runs: nine cases, critical curve, crossover, beyond', bad == [], ' '.join(bad))
    bad = curve_checks()
    report('critical curve: two forms of c1, limits, one crossing for each spin', bad == [], ' '.join(bad))
    report('c1 < 0 on the whole extremal line: exact identity', polynomial_identity())
    with open(os.path.join(HERE, 'THIRD_BOUNCE_PREREGISTRATION.md'), 'rb') as fh:
        text = fh.read()
    report('registration unchanged', hashlib.sha256(text).hexdigest() == REGISTRATION)

    print('\nNine cases, finest grid (Q, a, E_c): last phase kept 2 - 10^-k, largest constraint error since phase 1.9, largest twist share')
    for _, f in pairs(res):
        x = f['late'][-1]
        print('  (%g, %g, %g)  k = %g  %.1e  %.2f' % (f['Q'], f['a'], f['Ec'], x['k'], x['peak'], max(z['twist'] for z in f['late'])))
    print('Critical curve: a, Q, d')
    for a in ('.2', '.4', '.6', '.8', '.9', '.95', '.99'):
        d = critical_d(D(a))
        print('  %s  %.10f  %.6e' % (a, (1 - D(a)**2 - d * d).sqrt(), d))
    a = critical_spin()
    print('  %.12f  0  %.6e\n' % (a, (1 - a * a).sqrt()))

    print('Planted errors')
    for i, p in enumerate(PLANTED):
        report('caught: ' + p[0], got['planted', i] != '', '(' + got['planted', i] + ')')
    report('caught: c1 with the wrong sign', curve_checks(lambda a, d: c1(a, d, sign=-1)) != [])
    report('caught: c1 with a wrong last term', curve_checks(lambda a, d: c1(a, d, last=8)) != [])
    report('caught: exponent 1/3 on the critical curve', data_checks(res, power=1 / 3) != [])
    report('caught: exponent 1/4 on the critical curve', data_checks(res, power=1 / 4) != [])
    report('caught: twist growth with exponent 8/3', data_checks(res, twist=8 / 3) != [])
    forged = json.loads(json.dumps(res))
    forged['interior'][-1]['late'][-1]['ham'] = .02
    report('caught: constraint error put into the stored data', data_checks(forged) != [])
    forged = json.loads(json.dumps(res))
    forged['interior'][13]['late'][4]['area'] *= 1.05
    report('caught: stored area changed by 5%', data_checks(forged) != [])
    report('caught: registration edited', hashlib.sha256(text.replace(b'0.01 |', b'0.02 |', 1)).hexdigest() != REGISTRATION and b'0.01 |' in text)
    print('\n%d of %d pass' % (passed, total))
    return 0 if passed == total else 1


if __name__ == '__main__':
    sys.exit(main())
