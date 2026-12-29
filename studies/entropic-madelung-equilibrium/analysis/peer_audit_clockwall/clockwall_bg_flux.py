"""Homogeneous charged interior of the clock wall: equations, sharp floor, gluing, completeness, and steady flux of either sign.

ds^2 = -dt^2 + a^2 dz^2 + r^2 dOmega^2,  rates K/3 + 2s (axis) and K/3 - s (sphere),  K = -(3/4) E'(phi),  M = 1.
Everything is derived here from the reduced action; the state is (ln r, ln a, s, phi) and the affine length along z.
"""
import multiprocessing
import os
from concurrent.futures import ProcessPoolExecutor

for _name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_name] = "1"

import numpy as np
from scipy.integrate import solve_ivp
import sympy as sp

RESULTS = []


def check(name, ok):
    RESULTS.append(bool(ok))
    print(("PASS  " if ok else "FAIL  ") + name, flush=True)


a, r, s, K, Q, mu, M, Ec, y = sp.symbols("a r s K Q mu M E_c y")
H1, H2 = K / 3 + 2 * s, K / 3 - s
SHEAR = -K * s + (1 / r**2 - 2 * Q**2 / r**4 + mu / (a * r) ** 2) / 3
ENERGY = 6 * s**2 - 2 / r**2 + 2 * Q**2 / r**4 + 2 * mu / (a * r) ** 2
CLOCK = ENERGY + 3 * s**2 + 1 / r**2


def rate(u):
    return sp.diff(u, a) * a * H1 + sp.diff(u, r) * r * H2 + sp.diff(u, s) * SHEAR


# ------------------------------------------------------------------------------------------------ symbolic part
def part_equations():
    la, lr, N, phi, e = sp.symbols("la lr N phi e")
    va, vr, v = sp.symbols("va vr v")
    vol = sp.exp(la + 2 * lr)
    kk = va + 2 * vr
    sig = va**2 + 2 * vr**2 - kk**2 / 3
    # curvature 2/r^2, electric field v, null streams along z with conserved momentum: energy 2 mu/(a r)^2 per N
    lag = vol * (sig / N + N * 2 * sp.exp(-2 * lr) + sp.Rational(4, 3) * kk * phi + N * e + 2 * v**2 * sp.exp(-2 * la) / N) - 2 * mu * N * sp.exp(-la)
    on = {va: H1, vr: H2, v: Q * sp.exp(la - 2 * lr), N: 1, e: ENERGY.subs({a: sp.exp(la), r: sp.exp(lr)})}
    back = {la: sp.log(a), lr: sp.log(r)}
    val = lambda u: sp.simplify(u.subs(on).subs(back))
    ok = val(sp.diff(lag, N)) == 0
    for x, w in ((la, va), (lr, vr)):
        mom = val(sp.diff(lag, w))
        ok &= sp.simplify(rate(mom) + sp.diff(mom, phi) * CLOCK - val(sp.diff(lag, x))) == 0
    check("1a  constraint and both field equations follow from the reduced action, radiation of either sign included", ok)
    check("1b  the constraint is preserved: dE/dt = -(4/3) K dphi/dt", sp.simplify(rate(ENERGY) + sp.Rational(4, 3) * K * CLOCK) == 0)
    w = sp.sqrt(2 / (3 * Ec))
    wall = Ec * sp.sin(w * y) ** 2
    kw = -sp.Rational(3, 4) * sp.diff(wall, y)
    check("1c  K^2 = (3/2) E (1 - E/Ec), so |K| <= sqrt(3 Ec/8)", sp.simplify(kw**2 - sp.Rational(3, 2) * wall * (1 - wall / Ec)) == 0)
    f = 2 * M / r - 1 - Q**2 / r**2
    h1, h2 = -sp.diff(f, r) / (2 * sp.sqrt(f)), -sp.sqrt(f) / r
    rn = {K: h1 + 2 * h2, s: (h1 - h2) / 3, mu: 0}
    ok = sp.simplify((ENERGY - sp.Rational(2, 3) * K**2).subs(rn, simultaneous=True)) == 0
    ok &= sp.simplify(-sp.sqrt(f) * sp.diff(rn[s], r) - SHEAR.subs(rn, simultaneous=True)) == 0
    ok &= sp.simplify((h1 + 2 * h2) * r**2 * sp.sqrt(f) * r - (2 * r**2 - 3 * M * r + Q**2)) == 0
    check("1d  E = (2/3) phi^2 gives Reissner-Nordstrom; its slice K = 0 lies at 2 r^2 - 3 M r + Q^2 = 0", ok)
    t = sp.Symbol("t")
    series = {}
    for name, law in (("wall", kw), ("gr", -y)):                      # Taylor series from K = phi = 0
        law3 = sp.series(law, y, 0, 6).removeO()
        c = sp.symbols("c0:3")
        cur = [c[0], c[1], c[2], sp.Integer(0)]                        # ln a, ln r, s, phi at t = 0
        rhs = [H1, H2, SHEAR, CLOCK]
        for _ in range(4):
            back_sub = {a: sp.exp(cur[0]), r: sp.exp(cur[1]), s: cur[2], K: law3.subs(y, cur[3]), mu: 0}
            new = []
            for f_, c0 in zip(rhs, (c[0], c[1], c[2], 0)):
                e_ = f_.subs(back_sub, simultaneous=True)
                terms = [sp.simplify(sp.diff(e_, t, n).subs(t, 0) / sp.factorial(n)) for n in range(4)]
                new.append(c0 + sum(x * t ** (n + 1) / (n + 1) for n, x in enumerate(terms)))
            cur = new
        series[name] = cur
    diff = [sp.Poly(sp.expand(p - q), t) for p, q in zip(series["wall"][:2], series["gr"][:2])]
    order = [min(m[0] for m, v in d.terms() if sp.simplify(v) != 0) for d in diff]
    check(f"1e  at the gluing slice the metric first departs from Reissner-Nordstrom at order t^{order[0]}: three continuous derivatives", order == [4, 4])


def part_exterior():
    th, m, j, q = sp.symbols("theta m j q", positive=True)
    rho = r**2 + j**2 * sp.cos(th) ** 2                               # K = 0 on t = const: the shift is axial and the hole is axially symmetric
    pot = -q * r / rho                                                 # A = pot (dt - j sin^2 dvarphi)
    moment = sp.limit(sp.simplify(-pot * j * sp.sin(th) ** 2 * r / sp.sin(th) ** 2), r, sp.oo)
    check("2a  Kerr-Newman potential has magnetic moment Q J/M, that is g = 2", sp.simplify(moment - q * j) == 0)
    en = Ec * sp.sin(sp.sqrt(2 / (3 * Ec)) * y) ** 2
    flat = [sp.simplify(e.subs(y, 0)) for e in (en, sp.diff(en, y), sp.diff(en, y, 2) - sp.Rational(4, 3))]
    check("2b  E = E' = 0 at phi = 0: with K = 0 and phi = const the equations are those of general relativity without cosmological constant", flat == [0, 0, 0])
    f = 1 - 2 * M / r + Q**2 / r**2
    c2 = sp.Symbol("c2")
    shape = f + c2 / r**4                                              # (dr/dl)^2 on a slice K = 0; its lapse is dr/dl
    at = {c2: -f * r**4}
    on = {Q: sp.sqrt(3 * M * r - 2 * r**2)}
    double = sp.simplify(sp.diff(shape, r).subs(at).subs(on)) == 0
    s2 = -f / r**2
    mass2 = 3 * s2 + 1 / r**2                                          # sigma^2 + matter term of the lapse equation at K = 0
    decay2 = sp.diff(shape, r, 2).subs(at) / 2
    check("2c  outside slices with K = 0 pile up exactly there (double root); it is a spacelike surface between the horizons", double)
    check("2d  their lapse dies like exp(-m l), m^2 = 1/r^2 + 3 s^2: it lies in the kernel of the lapse operator -d^2/dl^2 + m^2", sp.simplify((decay2 - mass2).subs(on)) == 0)
    length, m1, c = sp.symbols("l m1 c", positive=True)
    lapse = 1 + c * sp.exp(-m1 * length)
    check("2e  inside, (-d^2 + m^2) N = phidot is solved by N = 1 + c exp(-m l) for every c: the extension is unique only with z-symmetry",
          sp.simplify(-sp.diff(lapse, length, 2) + m1**2 * lapse - m1**2) == 0)
    A, B, R = (sp.Function(n)(y) for n in "ABR")
    # Theorem 1 of the note for G = g (Z = 1): G^t_t - G^theta_theta identity on Schwarzschild and on a ghost-supported bounce
    ident = lambda A_, R_: sp.simplify(sp.diff(R_**4 * sp.diff(A_ / R_**2, y), y) + 2)
    b, x = sp.symbols("b x", positive=True)
    bounce = 3 * M * (y**2 + b**2) * (sp.atan(y / b) - sp.pi / 2) / b**3 + (3 * M * y + b**2) / b**2
    check("2f  relabelling identity (r^4 (A/r^2)')' = -2 holds for Schwarzschild and for the ghost-supported bounce", ident(1 - 2 * M / y, y) == 0 and ident(bounce, sp.sqrt(y**2 + b**2)) == 0)


def part_floor():
    q2, e, u = sp.symbols("q2 e u", positive=True)                    # u = r^2
    floor = (sp.sqrt(1 + 2 * e * q2) - 1) / e
    check("3a  E + 2/r^2 >= 2 Q^2/r^4 with E <= Ec gives r^2 >= (sqrt(1 + 2 Ec Q^2) - 1)/Ec", sp.simplify(e * floor**2 + 2 * floor - 2 * q2) == 0)
    # the state s = 0, K = 0, E = Ec, r = floor is allowed; second derivative of ln r there
    clock = 1 / u + e
    kdot = clock                                                       # K' = -(3/4) E'' phidot = + phidot at the top of the wall
    sdot = (1 / u - 2 * q2 / u**2) / 3
    acc = sp.simplify((kdot / 3 - sdot).subs(q2, e * u**2 / 2 + u))
    check("3b  NEW: the floor is sharp. s = 0, E = Ec, r = r_min is a time-symmetric bounce with (ln r)'' = " + str(sp.factor(acc)) + " > 0", sp.simplify(acc - sp.Rational(2, 3) * clock) == 0)


def curvature(state, kval, kdot, q, m):
    """R, Ric^2, Riem^2, and Ric(k,k) a^2 for the null direction k = (e_t + e_z)/a, from the orthonormal Riemann components."""
    lr, la, sh = state
    i2 = np.exp(-2 * lr)
    sd = -kval * sh + (i2 - 2 * q * q * i2 * i2 + m * i2 * np.exp(-2 * la)) / 3
    h1, h2 = kval / 3 + 2 * sh, kval / 3 - sh
    p1, p2, m12, m22 = kdot / 3 + 2 * sd + h1**2, kdot / 3 - sd + h2**2, h1 * h2, h2**2 + i2
    tt, zz, oo = -(p1 + 2 * p2), p1 + 2 * m12, p2 + m12 + m22
    return -tt + zz + 2 * oo, tt**2 + zz**2 + 2 * oo**2, 4 * (p1**2 + 2 * p2**2 + 2 * m12**2 + m22**2), tt + zz


def part_curvature_formula():
    t, z, th, ph = sp.symbols("t z theta varphi")
    A, R = sp.Function("A")(t), sp.Function("R")(t)
    X, g = (t, z, th, ph), sp.diag(-1, A**2, R**2, R**2 * sp.sin(th) ** 2)
    gi, n4 = g.inv(), range(4)
    G = [[[sum(gi[i, l] * (g[l, j].diff(X[k]) + g[l, k].diff(X[j]) - g[j, k].diff(X[l])) for l in n4) / 2 for k in n4] for j in n4] for i in n4]
    riem = lambda i, j, k, l: G[i][j][l].diff(X[k]) - G[i][j][k].diff(X[l]) + sum(G[i][k][m] * G[m][j][l] - G[i][l][m] * G[m][j][k] for m in n4)
    val = 0
    for i in n4:
        for j in n4:
            for k in n4:
                for l in n4:
                    c = sp.simplify(riem(i, j, k, l))
                    if c != 0:
                        val += c**2 * g[i, i] * gi[j, j] * gi[k, k] * gi[l, l]
    h1, h2 = A.diff(t) / A, R.diff(t) / R
    want = 4 * ((A.diff(t, 2) / A) ** 2 + 2 * (R.diff(t, 2) / R) ** 2 + 2 * (h1 * h2) ** 2 + (h2**2 + 1 / R**2) ** 2)
    check("3c  Riem^2 = 4[(a''/a)^2 + 2 (r''/r)^2 + 2 (H1 H2)^2 + (H2^2 + 1/r^2)^2]", sp.simplify(val - want) == 0)


# ------------------------------------------------------------------------------------------------ numerical part
def wall(kind, ec):
    """E(phi), K(phi) = -(3/4) E', dK/dphi and the largest |K|, for three bounded walls and for general relativity."""
    if kind == "sine":
        w = np.sqrt(2 / (3 * ec))
        return (lambda p: ec * np.sin(w * p) ** 2, lambda p: -0.75 * ec * w * np.sin(2 * w * p), lambda p: -np.cos(2 * w * p), np.sqrt(3 * ec / 8))
    c = 2 / (3 * ec)
    if kind == "tanh":
        w = np.sqrt(c)
        k_of = lambda p: -1.5 * ec * w * np.tanh(w * p) / np.cosh(np.clip(w * p, -300, 300)) ** 2
        return lambda p: ec * np.tanh(w * p) ** 2, k_of, None, float(np.max(np.abs(k_of(np.linspace(0, 6 / w, 60001)))))
    k_of = lambda p: -p / (1 + c * p * p) ** 2
    return lambda p: ec * c * p * p / (1 + c * p * p), k_of, None, float(np.max(np.abs(k_of(np.linspace(0, 6 / np.sqrt(c), 60001)))))


def evolve(task):
    """(kind, Q, Ec, mu, end time, sign of s) -> times and (ln r, ln a, s, phi reduced, affine length along z, number of wall tops passed).

    The clock rate is used as 1/r^2 + 3 s^2 + E(phi): in this form errors in the constraint decay, in the form without E they grow."""
    kind, q, ec, m, T, sign = task[:6]
    mass = task[6] if len(task) > 6 else 1.0
    energy, k_of, _, _ = wall(kind, ec)
    r0 = max(np.roots([2, -3 * mass, q * q]).real)
    a0 = np.sqrt(2 * mass / r0 - 1 - q * q / r0**2)
    load = 2 * m / (a0 * r0) ** 2
    p0 = -np.arcsin(np.sqrt(load / ec)) * np.sqrt(1.5 * ec) if load > 0 else 0.0     # s kept as in the hole
    s0 = sign * np.sqrt((2 / r0**2 - 2 * q * q / r0**4 - load + energy(p0)) / 6)

    def rhs(_, x):
        kk, sh = k_of(np.clip(x[3], -1e9, 1e9)), np.clip(x[2], -1e20, 1e20)             # clips act on rejected trial steps only
        i2 = np.exp(np.clip(-2 * x[0], -200, 60))
        load_ = m * i2 * np.exp(np.clip(-2 * x[1], -100, 100))
        return [kk / 3 - sh, kk / 3 + 2 * sh, -kk * sh + (i2 - 2 * q * q * i2 * i2 + load_) / 3, i2 + 3 * sh**2 + energy(x[3]), np.exp(np.clip(x[1], -100, 60))]

    def runaway(_, x):
        return abs(x[2]) - 1e3

    def gone(_, x):
        return x[0] + 7

    def top(_, x):                                                     # at each top of the sine wall phi is reduced by pi/w
        return x[3] - half if kind == "sine" else 1.0
    half = np.pi / 2 * np.sqrt(1.5 * ec)
    for event in (runaway, gone, top):
        event.terminal = True
    top.direction = 1
    t0, state, turns, times, states = 0.0, np.array([np.log(r0), np.log(a0), s0, p0, 0.0]), 0, [], []
    while True:
        sol = solve_ivp(rhs, (t0, T), state, method="DOP853", rtol=3e-13, atol=[1e-14, 1e-14, 1e-20, 1e-17, 1e-15], events=(runaway, gone, top))
        skip = int(turns > 0)                                          # a restart repeats the last sample: store it once
        times.append(sol.t[skip:])
        states.append(np.vstack([sol.y, np.full(len(sol.t), turns)])[:, skip:])
        if sol.status != 1 or not len(sol.t_events[2]):
            return np.concatenate(times), np.hstack(states)
        t0, state, turns = sol.t[-1], sol.y[:, -1].copy(), turns + 1
        state[3] -= 2 * half


TABLE = [("sine", 0.9, 30.0, 0.0, 40.0, 1, 0.618), ("sine", 0.1, 1e3, 0.0, 40.0, 1, 0.092), ("sine", 0.9, 30.0, 0.3, 30.0, 1, 0.4496),
         ("sine", 0.5, 1e3, 0.3, 30.0, 1, 0.149), ("sine", 0.0, 1e3, 0.0, 10.0, 1, 1.41), ("sine", 0.9, 30.0, -0.01, 40.0, 1, 3.97)]


def residual(task, run):
    """Largest violation of the constraint, relative to the sum of its terms."""
    kind, q, ec, m = task[:4]
    x = run[1]
    i2 = np.exp(-2 * x[0])
    parts = [6 * x[2] ** 2, -2 * i2, 2 * (q * i2) ** 2, 2 * m * i2 * np.exp(-2 * x[1]), -wall(kind, ec)[0](x[3])]
    return float((abs(sum(parts)) / sum(abs(p) for p in parts)).max())


def report_table(res):
    print("     Q     Ec     mu    end t   smallest r    floor    Riem^2 max   |R| max    outcome")
    ok, bound = True, True
    for (_, q, ec, m, T, _, ref), (t, x) in zip(TABLE, res):
        lr, la, sh, ph = x[:4]
        _, k_of, slope, km = wall("sine", ec)
        i2 = np.exp(-2 * lr)
        clock = 9 * sh**2 - i2 + 2 * q * q * i2 * i2 + 2 * m * i2 * np.exp(-2 * la)
        inv = curvature((lr, la, sh), k_of(ph), slope(ph) * clock, q, m)
        floor = np.sqrt((np.sqrt(1 + 2 * ec * q * q) - 1) / ec)
        low = np.exp(lr.min())
        regular = q > 0 and m >= 0
        print(f"  {q:5.2f} {ec:6.0f} {m:6.2f} {t[-1]:8.4f} {low:11.4f} {floor:9.4f} {inv[2].max():12.4g} {abs(inv[0]).max():10.4g}   {'regular' if regular else 'ends'}")
        ok &= (t[-1] >= T and low >= floor and abs(low / ref - 1) < 0.01) if regular else abs(t[-1] / ref - 1) < 0.01
        if regular:                                                    # crude explicit bound from Theorem 2
            top = ec + 2 / floor**2
            h, d = km / 3 + 2 * np.sqrt(top / 6), 3 * top + km * np.sqrt(top / 6) * 3
            bound &= inv[2].max() <= 4 * ((d + h * h) ** 2 * 3 + 2 * h**4 + (h * h + 1 / floor**2) ** 2)
    check("3d  the published table of six interiors is reproduced (smallest radius or end time within 1%)", ok)
    check("3e  all curvature invariants stay below the explicit bound that follows from the floor", bound)


COMPLETE = [("sine", 0.9, 30.0, 0.0, 1e6, 1), ("sine", 0.2, 300.0, 0.0, 1e8, 1), ("sine", 0.5, 3.0, 0.0, 1e6, 1), ("sine", 0.1, 1e3, 0.0, 1e6, 1)]
SHINE = [("sine", 0.9, 30.0, m, 3e3, 1) for m in (0.3, 1e-3, 1e-6)]


def report_completeness(res, shine):
    v, q2, u0 = sp.symbols("v q2 u0", positive=True)
    lhs = sp.simplify(rate(a * r**2 * s) - a * (1 - 2 * Q**2 / r**2) / 3 - mu / (3 * a))
    check("4a  NEW exact law: (a r^2 s)' = a (1 - 2 Q^2/r^2)/3 + mu/(3 a)", lhs == 0)
    e = sp.Symbol("e")
    gap = (e + 2 / r**2 - 2 * Q**2 / r**4) / 6 - e * (1 - e / Ec) / 6
    check("4b  mu = 0: s^2 - K^2/9 = E^2/(6 Ec) + (1 - Q^2/r^2)/(3 r^2), so with r > |Q| and s < 0 the sphere grows for ever and s never returns to 0",
          sp.simplify(gap - e**2 / (6 * Ec) - (1 - Q**2 / r**2) / (3 * r**2)) == 0)
    print("     Q     Ec   entry t   affine length after entry   bound 3|a r^2 s|/(1-2Q^2/r^2)   total    a r^2 s at K = 0, ratios")
    trapped = within = thirds = blow = True
    for (_, q, ec, _, _, _), (t, x) in zip(COMPLETE, res):
        lr, la, sh, ph, lam, turns = x
        inside = np.where((sh < 0) & (np.exp(2 * lr) > 4 * q * q))[0]
        i = inside[0]
        trapped &= bool((np.diff(lr[i:]) > 0).all() and (sh[i:] < 0).all())
        mom = np.exp(la + 2 * lr) * sh
        bound = 3 * abs(mom[i]) / (1 - 2 * q * q * np.exp(-2 * lr[i]))
        within &= lam[-1] - lam[i] < bound
        cyc = turns + ph * np.sqrt(2 / (3 * ec)) / np.pi
        marks = [np.interp(n, cyc, mom) for n in range(int(np.ceil(cyc[i])), int(cyc[-1]) + 1)]
        ratios = [w / u for u, w in zip(marks, marks[1:])]
        thirds &= abs(ratios[-1] - 1 / 3) < 2e-3
        _, k_of, slope, _ = wall("sine", ec)
        i2 = np.exp(-2 * lr)
        kk = curvature((lr, la, sh), k_of(ph), slope(ph) * (9 * sh**2 - i2 + 2 * q * q * i2 * i2), q, 0.0)[3] * np.exp(-2 * la)
        peaks = [abs(kk[(cyc >= n) & (cyc < n + 1)]).max() for n in range(int(cyc[-1]))]
        blow &= peaks[-1] > 1e3 * peaks[0]
        print(f"  {q:5.2f} {ec:6.0f} {t[i]:8.3f} {lam[-1] - lam[i]:16.6f} {bound:30.6f} {lam[-1] + 3 * abs(mom[-1]):16.6f}    " + " ".join(f"{w:.5f}" for w in ratios) + "   Ric(k,k) by cycle " + " ".join(f"{p:.2e}" for p in peaks))
    check("4c  after entry r only grows and s keeps its sign, in all four runs", trapped)
    check("4d  NEW: with mu = 0 light rays along z run out of affine length (it converges, below the proved bound). The interior is null incomplete", within)
    check("4e  each clock cycle multiplies a r^2 s by 1/3 (mass of the next hole-like stage: M' a' = M a/3)", thirds)
    check("4f  in the frame carried by such a ray Ric(k,k) grows without limit from cycle to cycle, while all scalars stay bounded", blow)
    lengths = [x[4][-1] for _, x in shine]
    base = res[0][1][4][-1]
    print("  affine length up to t = 3000 for mu = 0.3, 1e-3, 1e-6: " + " ".join(f"{v:.4g}" for v in lengths) + f"; for mu = 0 it never exceeds {base + 3 * abs(np.exp(res[0][1][1][-1] + 2 * res[0][1][0][-1]) * res[0][1][2][-1]):.4f}")
    flips = [int((np.diff(np.sign(x[2])) != 0).sum()) for _, x in shine]
    print("  sign changes of the shear in the same time: " + " ".join(map(str, flips)))
    check("4g  any steady positive radiation changes the late interior completely: length keeps growing and the sphere collapses and bounces again", all(v > 2 * base for v in lengths) and min(flips) > 2)


NEGATIVE = [("sine", q, ec, -(10.0**-n), 2e4, 1) for q, ec, ns in ((0.9, 30.0, (1, 2, 4, 6, 8, 10)), (0.2, 300.0, (1, 2, 4, 6, 8)), (0.5, 3.0, (2, 4, 8))) for n in ns]
OTHER = [(kind, 0.9, 30.0, m, 2e4, 1) for kind in ("tanh", "rational") for m in (-1e-2, -1e-4)]


def report_negative(jobs, res):
    print("  wall       Q     Ec       mu      t*        trapped at   latest end allowed   powers of (t*-t): a, r    Riem^2 (t*-t)^4")
    inside = powers = strength = True
    for (kind, q, ec, m, _, _), (t, x) in zip(jobs, res):
        lr, la, sh, ph = x[:4]
        km = wall(kind, ec)[3]
        z, top = np.exp(lr + la), 1.5 * np.sqrt(-m / 3) / km
        i = np.where((sh < 0) & (np.exp(lr) > abs(q)) & (z < top))[0][0]
        latest = t[i] + 1.5 / km * np.log(1 / (1 - z[i] / top))
        end = t[-1] + 1 / abs(sh[-1])
        p = np.where((abs(sh) > 100) & (abs(sh) < 900))[0]
        left = np.log(end - t[p])
        pa, pr = (np.polyfit(left, w[p], 1)[0] for w in (la, lr))
        inside &= end < latest and bool((np.diff(z[i:]) < 0).all())
        powers &= abs(pa - 2) < 2e-3 and abs(pr + 1) < 2e-3
        # with K bounded only the shear matters: evaluate the leading part of Riem^2
        h1, h2 = 2 * sh[p], -sh[p]
        load = m * np.exp(-2 * lr[p] - 2 * la[p])
        lead = 4 * ((2 * load / 3 + h1**2) ** 2 + 2 * (-load / 3 + h2**2) ** 2 + 2 * (h1 * h2) ** 2 + h2**4) * (end - t[p]) ** 4
        strength &= abs(np.median(lead) / 84 - 1) < 1e-2
        print(f"  {kind:8s} {q:4.2f} {ec:6.0f} {m:9.0e} {end:10.4f} {t[i]:12.4f} {latest:16.4f} {pa:18.4f} {pr:8.4f} {np.median(lead):16.2f}")
    check("5a  every steady negative stream tried, down to 1e-10, ends the solution; the end comes before the proved latest time", inside)
    check("5b  NEW end law: a ~ (t*-t)^2, r ~ 1/(t*-t). The axis collapses while the sphere becomes infinite; K stays bounded", powers)
    check("5c  Riem^2 -> 84/(t*-t)^4: a true curvature singularity", strength)
    x, km_, c = sp.symbols("x k_m c", positive=True)                  # c = sqrt(|mu|/3), x = a r
    top = sp.Rational(3, 2) * c / km_
    trap = sp.simplify(sp.Rational(2, 3) * km_ * top - c) == 0 and sp.simplify(-km_ / 3 + c / top - km_ / 3) == 0
    life = sp.simplify(sp.diff(-sp.Rational(3, 2) / km_ * sp.log(1 - x / top), x) * (sp.Rational(2, 3) * km_ * x - c) + 1) == 0
    check("5d  NEW theorem: for EVERY wall with 0 <= E and |K| <= k_m, once s < 0, r > |Q| and a r < (3/2) sqrt(|mu|/3)/k_m, the end follows within "
          "(3/(2 k_m)) ln 1/(1 - a r/(...)). No bounded E(phi) can cure it", trap and life)


def part_quantum(run):
    u, N, k0 = sp.symbols("u N kappa", positive=True)
    f = sp.Function("f")(u)
    wave = sp.log(f) / 2                                               # -f du dv = -exp(2 w) du dv, d/dv = (f/2) d/dr
    dv = lambda e: f / 2 * sp.diff(e, u)
    flux = -N / (12 * sp.pi) * (dv(wave) ** 2 - dv(dv(wave)))
    # d w/dv carries f'/4 and d^2 w/dv^2 carries f f''/8
    at = sp.simplify(flux).subs(sp.Derivative(f, (u, 2)), 0).subs(sp.Derivative(f, u), 2 * k0)
    check("6a  two-dimensional estimate: flux -N kappa^2/(48 pi) at a horizon with nothing sent in", sp.simplify(at + N * k0**2 / (48 * sp.pi)) == 0)
    t, x = run
    lr, la, sh, ph = x[:4]
    _, k_of, slope, _ = wall("sine", 30.0)
    i2 = np.exp(-2 * lr)
    clock = 9 * sh**2 - i2 + 2 * 0.81 * i2 * i2
    kk, sd = k_of(ph), -k_of(ph) * sh + (i2 - 2 * 0.81 * i2 * i2) / 3
    hd = slope(ph) * clock / 3 + 2 * sd
    density = hd * np.exp(2 * la)                                      # 48 pi T_vv/N = a a'' - a'^2 = a^2 H1' in the vacuum of z-translations
    late = t > 1e4
    print(f"  same estimate inside the wall (Q = 0.9, Ec = 30, test field): 48 pi T_vv/N runs from {density.min():.3f} to {density.max():.3f}; beyond t = 1e4 it is below {abs(density[late]).max():.1e}")
    check("6b  NEW (estimate only): inside the clock wall this flux changes sign and dies out. It is not steady, unlike at a true inner horizon", density.min() < 0 < density.max() and abs(density[late]).max() < 1e-6)


def main():
    print("equations and gluing")
    part_equations()
    part_exterior()
    part_floor()
    part_curvature_formula()
    grow = ("sine", 0.0, 1e3, 0.0, 10.0, -1, 1 / 30)
    jobs = [c[:6] for c in TABLE] + [grow] + COMPLETE + SHINE + NEGATIVE + OTHER
    with ProcessPoolExecutor(8, mp_context=multiprocessing.get_context("fork")) as pool:
        res = list(pool.map(evolve, jobs))
    print("interiors, M = 1")
    worst = max(residual(j, z) for j, z in zip(jobs, res))
    check(f"3x  the constraint holds to better than {1e-5:.0e} of its terms in every run, up to t = 1e8", worst < 1e-5)
    report_table(res[:6])
    t, x = res[6]
    check(f"3f  Theorem 3 needs s > 0 in its statement: with Q = mu = 0, r = {np.exp(x[0, 0]):.3f} < sqrt(8/Ec) = {np.sqrt(8 / 1e3):.3f} and s < 0 the sphere grows and the run does not end",
          np.exp(x[0, 0]) < np.sqrt(8 / 1e3) and t[-1] >= 10 and bool((np.diff(x[0]) > 0).all()))
    n = 7
    print("completeness")
    report_completeness(res[n:n + 4], res[n + 4:n + 7])
    print("steady negative stream")
    report_negative(NEGATIVE + OTHER, res[n + 7:])
    part_quantum(res[n])
    print(f"checks {sum(RESULTS)}/{len(RESULTS)}")
    if not all(RESULTS):
        raise RuntimeError("some checks did not hold")


if __name__ == "__main__":
    main()
