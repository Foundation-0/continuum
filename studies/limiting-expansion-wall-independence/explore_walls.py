"""Numerical illustrations for the limiting-expansion wall-independence study.

Standard library only, double precision.  These runs are COMPUTED evidence:
they illustrate the theorems of REPORT.md on five wall functions of the class
and test one wall outside it, which the proofs do not cover.  They are not part of any proof.

    python3 -I -B explore_walls.py            # print the table as JSON
    python3 -I -B explore_walls.py --check    # recompute and compare with computed.json
    python3 -I -B explore_walls.py --write    # rewrite computed.json

Comparison uses a relative tolerance, because the last digits of a double
precision integration may depend on the platform's sin, cos and exp.
"""
import argparse
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent
RTOL = 1e-10
ATOL = 1e-13
CHECK_RTOL = 2e-4


# --------------------------------------------------------------------------
# Walls: each returns (E, k, kprime) with k = -(3/4) E', kprime = -(3/4) E''.
# --------------------------------------------------------------------------
def wall(name, Ec):
    if name == 'zero':
        return (lambda p: 0.0), (lambda p: 0.0), (lambda p: 0.0)
    if name in ('sin2', 'super'):
        w = math.sqrt(2.0 / (3.0 * Ec)) * (2.0 if name == 'super' else 1.0)
        return ((lambda p: Ec * math.sin(w * p) ** 2),
                (lambda p: -0.75 * Ec * w * math.sin(2.0 * w * p)),
                (lambda p: -1.5 * Ec * w * w * math.cos(2.0 * w * p)))
    if name == 'mixed':
        w = math.sqrt(16.0 / (21.0 * Ec))

        def u(p):
            return math.sin(w * p) ** 2

        return ((lambda p: Ec * (7.0 * u(p) + u(p) ** 2) / 8.0),
                (lambda p: -0.75 * Ec * (7.0 + 2.0 * u(p)) / 8.0 * w * math.sin(2.0 * w * p)),
                (lambda p: -1.0 + (8.0 / 7.0) * (u(p) + u(p) ** 2)))
    if name == 'tanh2':
        ps = math.sqrt(1.5 * Ec)

        def sech2(x):
            return 0.0 if abs(x) > 300.0 else 1.0 / math.cosh(x) ** 2

        return ((lambda p: Ec * math.tanh(p / ps) ** 2),
                (lambda p: -1.5 * Ec * math.tanh(p / ps) * sech2(p / ps) / ps),
                (lambda p: -1.5 * Ec / ps ** 2 * (sech2(p / ps) ** 2
                                                   - 2.0 * math.tanh(p / ps) ** 2 * sech2(p / ps))))
    if name == 'rational':
        def E(p):
            u = (2.0 / 3.0) * p * p / Ec
            return (2.0 / 3.0) * p * p / (1.0 + u)

        def k(p):
            u = (2.0 / 3.0) * p * p / Ec
            return -p / (1.0 + u) ** 2

        def kp(p):
            u = (2.0 / 3.0) * p * p / Ec
            return -(1.0 - 3.0 * u) / (1.0 + u) ** 3

        return E, k, kp
    raise ValueError(name)


# --------------------------------------------------------------------------
# Dormand-Prince 5(4) with a cubic Hermite interpolant for event location.
# --------------------------------------------------------------------------
C2, C3, C4, C5 = 1 / 5, 3 / 10, 4 / 5, 8 / 9
A = ((1 / 5,),
     (3 / 40, 9 / 40),
     (44 / 45, -56 / 15, 32 / 9),
     (19372 / 6561, -25360 / 2187, 64448 / 6561, -212 / 729),
     (9017 / 3168, -355 / 33, 46732 / 5247, 49 / 176, -5103 / 18656),
     (35 / 384, 0.0, 500 / 1113, 125 / 192, -2187 / 6784, 11 / 84))
B5 = A[5]
B4 = (5179 / 57600, 0.0, 7571 / 16695, 393 / 640, -92097 / 339200, 187 / 2100, 1 / 40)
CS = (0.0, C2, C3, C4, C5, 1.0, 1.0)


def integrate(rhs, y0, t_end, stop):
    """Yield (t, y, f) after each accepted step until t_end or stop(t, y)."""
    t, y = 0.0, list(y0)
    f = rhs(t, y)
    n = len(y)
    h = 1e-4
    yield t, y, f
    while t < t_end:
        h = min(h, t_end - t, 0.25)
        ks = [f]
        for i in range(6):
            yi = [y[j] + h * sum(A[i][m] * ks[m][j] for m in range(i + 1)) for j in range(n)]
            ks.append(rhs(t + CS[i + 1] * h, yi))
        y5 = [y[j] + h * sum(B5[m] * ks[m][j] for m in range(6)) for j in range(n)]
        err = 0.0
        for j in range(n):
            e = h * sum((B5[m] if m < 6 else 0.0) * ks[m][j] - B4[m] * ks[m][j] for m in range(7))
            sc = ATOL + RTOL * max(abs(y[j]), abs(y5[j]))
            err = max(err, abs(e) / sc)
        if err <= 1.0:
            t += h
            y = y5
            f = ks[6]
            yield t, y, f
            if stop(t, y):
                return
        h *= min(5.0, max(0.2, 0.9 * (err + 1e-300) ** -0.2))


def hermite(t0, y0, f0, t1, y1, f1, th):
    h = t1 - t0
    h00 = (1 + 2 * th) * (1 - th) ** 2
    h10 = th * (1 - th) ** 2
    h01 = th * th * (3 - 2 * th)
    h11 = th * th * (th - 1)
    return [h00 * a + h * h10 * fa + h01 * b + h * h11 * fb
            for a, fa, b, fb in zip(y0, f0, y1, f1)]


def locate(prev, cur, g):
    """Root of g along the Hermite interpolant between two accepted steps."""
    (t0, y0, f0), (t1, y1, f1) = prev, cur
    lo, hi = 0.0, 1.0
    glo = g(y0)
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        gm = g(hermite(t0, y0, f0, t1, y1, f1, mid))
        if (gm > 0) == (glo > 0):
            lo, glo = mid, gm
        else:
            hi = mid
    th = 0.5 * (lo + hi)
    return t0 + th * (t1 - t0), hermite(t0, y0, f0, t1, y1, f1, th)


def sig(x, digits=6):
    if x == 0 or not math.isfinite(x):
        return x
    return float(f'{x:.{digits - 1}e}')


# --------------------------------------------------------------------------
# Charged, stream-free interior from the K = 0 slice of Reissner-Nordstrom.
# State: ln r, ln a, s, phi, affine = int a dt, budget = int a^2 Ric(k,k)/p^2 dt.
# --------------------------------------------------------------------------
def charged(name, Q, Ec, M=1.0, t_end=80.0):
    E, k, kp = wall(name, Ec)
    r0 = (3.0 * M + math.sqrt(9.0 * M * M - 8.0 * Q * Q)) / 4.0
    s0 = math.sqrt((1.0 / r0 ** 2 - Q * Q / r0 ** 4) / 3.0)

    def rhs(t, y):
        lr, la, s, p, _, _ = y
        u = math.exp(-2.0 * lr)
        K = k(p)
        pd = u + 3.0 * s * s + E(p)
        return [K / 3.0 - s, K / 3.0 + 2.0 * s, -K * s + (u - 2.0 * Q * Q * u * u) / 3.0,
                pd, math.exp(la), -(2.0 / 3.0) * pd * (1.0 + kp(p))]

    y0 = [math.log(r0), 0.0, s0, 0.0, 0.0, 0.0]
    lnQ, ln2Q = math.log(abs(Q)), math.log(2.0 * abs(Q))
    out = {'wall': name, 'Q': Q, 'E_c': Ec}
    rmin = r0
    sign_changes = 0
    t_flip = t_in = t_three = None
    W3 = A3 = None
    resid = 0.0
    sub_gr_excess = 0.0
    min_rate_after = math.inf
    ric_max = 0.0
    prev = None
    for step in integrate(rhs, y0, t_end, lambda t, y: y[0] > 40.0):
        t, y, f = step
        lr, la, s, p, aff, bud = y
        u = math.exp(-2.0 * lr)
        rmin = min(rmin, math.exp(lr))
        resid = max(resid, abs(6.0 * s * s - 2.0 * u + 2.0 * Q * Q * u * u - E(p)))
        sub_gr_excess = max(sub_gr_excess, (2.0 / 3.0) * k(p) ** 2 - E(p))
        ric_max = max(ric_max, abs(f[5]) * math.exp(-2.0 * la))
        if prev is not None:
            if (prev[1][2] > 0) != (s > 0):
                sign_changes += 1
                if t_flip is None:
                    t_flip, _ = locate(prev, step, lambda yy: yy[2])
            if t_flip is not None and t_in is None and lr >= lnQ and s < 0:
                t_in = t
            if t_flip is not None and t_three is None and lr >= ln2Q and s < 0:
                if prev[1][0] < ln2Q:
                    t_three, y3 = locate(prev, step, lambda yy: yy[0] - ln2Q)
                else:
                    t_three, y3 = t, y
                W3 = abs(y3[2]) * math.exp(y3[1] + 2.0 * y3[0])
                A3 = y3[4]
        if t_in is not None and t > t_in:
            min_rate_after = min(min_rate_after, f[0])
        prev = step
    t, y, f = prev
    lr, la, s, p, aff, bud = y
    out.update({
        'r_min': sig(rmin),
        'floor': sig(math.sqrt((math.sqrt(1.0 + 2.0 * Ec * Q * Q) - 1.0) / Ec)) if name != 'zero' else abs(Q),
        'sign_changes_of_s': sign_changes,
        't_flip': sig(t_flip),
        't_three': sig(t_three),
        'affine_proved_bound': sig(A3 + 6.0 * W3),
        'affine_at_end': sig(aff),
        't_end': sig(t),
        'ln_r_end': sig(lr, 4),
        'ln_a_end': sig(la, 4),
        'r_nondecreasing_after_entry': bool(min_rate_after >= -1e-9),
        'log10_max_ricci_null': sig(math.log10(ric_max), 4),
        'budget_identity_error': sig(abs(bud + (2.0 / 3.0) * (p + k(p) - k(0.0))) / max(1.0, abs(bud)), 2),
        'constraint_residual_ok': bool(resid < 1e-6),
        'in_class_W': bool(sub_gr_excess <= 1e-12),
    })
    if name == 'zero':
        t0 = math.sqrt(3.0 * (r0 * r0 - Q * Q))
        V = r0 * r0
        scale = V * math.sqrt(3.0) / abs(Q)
        root = math.sqrt(3.0) * abs(Q)
        out['exact_t_flip'] = sig(t0)
        out['exact_affine_at_end'] = sig(scale * (math.atan((t - t0) / root) + math.atan(t0 / root)))
        out['exact_affine_total'] = sig(scale * (math.pi / 2.0 + math.atan(t0 / root)))
    return out


# --------------------------------------------------------------------------
# Neutral interior from the K = 0 slice r = 3M/2 of Schwarzschild.
# State: ln r, ln V, s, phi.
# --------------------------------------------------------------------------
def neutral(name, M, Ec, r_stop=1e-3, dolls=0):
    E, k, _ = wall(name, Ec)
    r0 = 1.5 * M
    s0 = 1.0 / (math.sqrt(3.0) * r0)
    w = math.sqrt(2.0 / (3.0 * Ec)) if Ec > 0 else 0.0

    def rhs(t, y):
        lr, lv, s, p = y
        u = math.exp(-2.0 * lr)
        K = k(p)
        return [K / 3.0 - s, K, -K * s + u / 3.0, u + 3.0 * s * s + E(p)]

    ln_stop = math.log(r_stop)
    lvmin = lvmax = 0.0
    monotone = True
    masses = []
    prev = before = None
    for step in integrate(rhs, [math.log(r0), 0.0, s0, 0.0], 1e12, lambda t, y: y[0] < ln_stop):
        t, y, f = step
        lvmin, lvmax = min(lvmin, y[1]), max(lvmax, y[1])
        if f[0] > 1e-12:
            monotone = False
        if prev is not None and dolls and len(masses) < dolls:
            target = (len(masses) + 1) * math.pi / w
            if prev[1][3] < target <= y[3]:
                _, yd = locate(prev, step, lambda yy: yy[3] - target)
                masses.append(2.0 * math.exp(yd[0]) / 3.0)
        before, prev = prev, step
    t_hit, _ = locate(before, prev, lambda yy: yy[0] - ln_stop)
    out = {'wall': name, 'M': M, 'E_c': Ec,
           't_at_r_stop': sig(t_hit),
           'lifetime_bound': sig(r0 * math.sqrt(6.0 * Ec * r0 * r0 + 12.0)),
           'r_strictly_decreasing': monotone,
           'ln_volume_range': [sig(lvmin, 4), sig(lvmax, 4)],
           'ln_a_at_stop': sig(prev[1][1] - 2.0 * prev[1][0], 4)}
    if name == 'zero':
        out['exact_t_at_r_stop'] = sig(math.sqrt(3.0) * (r0 - r_stop))
    if dolls:
        seq = [M] + masses
        out['nested_masses'] = [sig(x) for x in masses]
        out['ratio_to_cube_root_law'] = [sig(seq[i + 1] / (3.0 * seq[i] / (32.0 * Ec)) ** (1.0 / 3.0), 5)
                                         for i in range(len(masses))]
    return out


def table():
    rows = {'charged': [], 'neutral': [], 'nested': []}
    cases = ((0.9, 30.0), (0.2, 300.0), (0.5, 3.0))
    for name in ('sin2', 'tanh2', 'rational', 'mixed', 'zero', 'super'):
        for Q, Ec in cases:
            rows['charged'].append(charged(name, Q, Ec))
    for name in ('sin2', 'tanh2', 'rational', 'mixed', 'zero'):
        for Ec in (3.0, 30.0):
            rows['neutral'].append(neutral(name, 1.0, Ec))
    for M in (1.0e2, 1.0e4):
        rows['nested'].append(neutral('sin2', M, 1.0, r_stop=0.2, dolls=3))
    return rows


def close(x, y):
    if isinstance(x, dict):
        return set(x) == set(y) and all(close(x[key], y[key]) for key in x)
    if isinstance(x, list):
        return len(x) == len(y) and all(close(p, q) for p, q in zip(x, y))
    if isinstance(x, bool) or isinstance(x, str) or x is None:
        return x == y
    return abs(x - y) <= CHECK_RTOL * max(1.0, abs(x), abs(y))


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    rows = table()
    text = json.dumps(rows, indent=1, sort_keys=True) + '\n'
    dest = ROOT / 'computed.json'
    if args.write:
        dest.write_text(text)
    if args.check:
        if not close(rows, json.loads(dest.read_text())):
            raise SystemExit('computed.json mismatch')
        print('computed.json reproduced within relative tolerance', CHECK_RTOL)
        return
    print(text, end='')


if __name__ == '__main__':
    main()
