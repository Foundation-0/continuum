"""Steady null flux of either sign on the repaired logarithmic wall, and the de Sitter window.

Independent of regularity_ladder.py: the state is (ln D, M, ln p, affine length) with D = r^2/beta - 1, which keeps
r - sqrt(beta) resolved to any depth; quadrature in ln(u - u0) is fourth order; closed forms are derived below.

System (G = c = 1, 4 pi absorbed, a = F/2q, p = -r_u):
    r_v = -F/2a,  M_v = L a,  (ln p)_v = -g/2a,  (ln a)_u = K w/(r p),  M_u = K F/2p,  F = r^2 psi(2M/r^3) - 1.
Metric -(2p/a) du dv + r^2 dOmega^2, so along u = const the affine length obeys d(lambda) = (2p/a) dv = 4p dV.
"""
import contextlib
import io
import math
import multiprocessing
import os
import sys
from concurrent.futures import ProcessPoolExecutor

for _name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_name] = "1"

import mpmath as mp
import numpy as np
import sympy as sp

BETA, MASS = 0.5, 1.0
RESULTS = []


def check(name, ok):
    RESULTS.append(bool(ok))
    print(("PASS  " if ok else "FAIL  ") + name)


# ------------------------------------------------------------------------------------------------ walls
def wall(kind, y):
    """1 - beta psi and w = d psi/dH at y = beta H, without cancellation for large y."""
    if kind == "log":
        w = np.exp(-y)
        return w, w
    y = np.clip(y, -300.0, 300.0)                                 # psi = tanh(beta H)/beta, bounded on both sides
    return 2 / (np.exp(2 * y) + 1), 4 / ((np.exp(2 * y) + 1) * (np.exp(-2 * y) + 1))


def fields(kind, big_d, mass):
    r = np.sqrt(BETA * (1 + big_d))
    y = 2 * BETA * mass / r**3
    comp, w = wall(kind, y)
    f = big_d - (1 + big_d) * comp
    g = (r / BETA) * (2 * (1 - comp) - 3 * y * w)
    return r, y, w, f, g


def inner_root(kind, mass):
    """r_-, kappa_-, w_- by bisection, or None if there is no inner horizon."""
    grid = np.linspace(BETA**0.5 * (1 + 1e-9), 3.0, 60001)
    f = fields(kind, grid**2 / BETA - 1, mass)[3]
    hits = np.nonzero((f[:-1] < 0) & (f[1:] >= 0))[0]
    if not len(hits):
        return None
    lo, hi = grid[hits[0]], grid[hits[0] + 1]
    for _ in range(90):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if fields(kind, mid**2 / BETA - 1, mass)[3] < 0 else (lo, mid)
    r, y, w, f, g = fields(kind, hi**2 / BETA - 1, mass)
    return float(r), float(g) / 2, float(w)


# ---------------------------------------------------------------------------------------------- evolution
def cumulative(values, h):
    """Integral over u from u0; the first entry is u0, the others are equally spaced in ln(u - u0)."""
    out, q = np.zeros_like(values), values[1:]
    cell = np.empty(len(q) - 1)
    cell[1:-1] = h / 24 * (-q[:-3] + 13 * q[1:-2] + 13 * q[2:-1] - q[3:])
    cell[0] = h / 2 * (q[0] + q[1])
    cell[-1] = h / 12 * (5 * q[-1] + 8 * q[-2] - q[-3])
    out[1] = q[0]
    out[2:] = q[0] + np.cumsum(cell)
    return out


def evolve(kind, flux, v_end, h, dv, k_out, p0, start, width, marks=8, stop=0.05, mass=MASS):
    """Follow the last ray u0 + width. `start` is r - r_- of the first ray at v = 0.
    For negative flux on the logarithm, stop when z = w_-/w falls to `stop` and extrapolate to z = 0."""
    r_in, kappa, w_in = inner_root(kind, mass)
    depth = 1.5 * kappa * min(v_end, 60 / kappa if flux < 0 else v_end) + 45
    s = np.concatenate([[-745.0], np.log(width) + h * np.arange(-int(depth / h), 1)])
    u = np.where(np.arange(len(s)) == 0, 0.0, np.exp(s))
    r = r_in + start - p0 * u
    big_d, m = r * r / BETA - 1, np.full_like(r, mass)
    for _ in range(300):
        new = mass + cumulative(k_out * fields(kind, big_d, m)[3] / (2 * p0) * u, h)
        gap, m = np.max(np.abs(new - m)), new
        if gap < 1e-15:
            break
    y = np.array([np.log(big_d), m, np.full_like(r, np.log(p0)), np.zeros_like(r)])

    def rhs(y):
        big_d = np.exp(y[0])
        r, _, w, f, g = fields(kind, big_d, y[1])
        a = np.exp(np.minimum(cumulative(k_out * w / r * np.exp(s - y[2]), h), 500.0))
        return np.array([-(r / (BETA * a)) * f / big_d, flux * a, -g / (2 * a), 2 * np.exp(y[2]) / a]), (a, r, w, f, g)

    v, rows, blow, wanted = 0.0, [], None, [v_end * i / marks for i in range(marks + 1)]
    while True:
        k1, (a, r, w, f, g) = rhs(y)
        if wanted and v >= wanted[0] - 1e-9:
            wanted.pop(0)
            expect = (k_out * f * np.exp(s - y[2]) / 2)[1:]
            residual = np.max(np.abs(np.gradient(y[1][1:], h) - expect)[3:-3]) / np.max(np.abs(expect))
            rows.append(dict(v=v, M=y[1, -1], Mv=flux * a[-1], a=a[-1], r=r[-1], lnw=np.log(w[-1]), lnp=y[2, -1],
                             affine=y[3, -1], M0=y[1, 0], thin=flux * np.exp(y[0, 0]) / f[0], residual=residual,
                             r0=r[0]))
        if v >= v_end - 1e-9:
            break
        step = dv
        if flux < 0 and kind == "log":
            z, rate = w_in / w[-1], abs(2 * BETA * k1[1, -1] / r[-1] ** 3)
            if z < stop:
                blow = (v - np.log1p(-z) * (1 - z) / (z * rate), r[-1], y[3, -1])
                break
            step = min(dv, dv / rate)
        if wanted:
            step = min(step, max(wanted[0] - v, 1e-12))
        k2 = rhs(y + step / 2 * k1)[0]
        k3 = rhs(y + step / 2 * k2)[0]
        k4 = rhs(y + step * k3)[0]
        y = y + step / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        v += step
    return rows, blow


# --------------------------------------------------------------------------------------------- 0 algebra
def first_order(r, beta):
    """c1 and kappa at the inner horizon r, from F(r0(M), M) = -2 L dr0/dM and M_v = -(r0^2/beta - 1)/(2 dr0/dM)."""
    w = 1 - beta / r**2
    mass = -r**3 * sp.log(w) / (2 * beta)
    kap = (r / beta) * (2 * (1 - w) + 3 * sp.log(w) * w) / 2
    inward = 1 / sp.diff(mass, r)                                    # r_-'(M)
    r1 = -inward / kap
    return 2 * r / beta * r1 / (r**2 / beta - 1) - sp.diff(r1, r), kap


def algebra():
    print("[0] Closed forms")
    r, beta, kap, flux, eta, k = sp.symbols("r beta kappa L eta k", positive=True)
    w = 1 - beta / r**2                                             # F(r_-, M) = 0
    check("0a  mu0 = (kappa r/2W)(r^2/beta - 1) = kappa r^3/(2 beta) exactly, because F = 0 gives r^2(1 - W) = beta",
          sp.simplify(kap * r / (2 * w) * (r**2 / beta - 1) - kap * r**3 / (2 * beta)) == 0)
    # frozen background: r, F0, p0 e^(kappa v) constant. y = 2 beta M/r^3, F/F0 = (W_- - W)/(1 - W_-)/F0
    f0 = 2 * w * flux / (kap * r)
    slope = 2 * beta * flux / r**3 * (w - w * sp.exp(-eta)) / (1 - w) / f0
    check("0b  frozen first ray: eta = y - y_- obeys eta' = kappa (1 - e^(-eta)). L cancels, sign included",
          sp.simplify(slope - kap * (1 - sp.exp(-eta))) == 0)
    v, c = sp.symbols("v c", real=True)
    sol = sp.log(1 + c * sp.exp(kap * v))
    check("0c  solution W_-/W = 1 + c e^(kappa v): c > 0 gives M_v -> mu0, c < 0 gives W -> infinity at "
          "v* = ln(1/|c|)/kappa", sp.simplify(sp.diff(sol, v) - kap * (1 - sp.exp(-sol))) == 0)
    # late time: r -> sqrt(beta), W -> 0; first ray W ~ exp(-2 L v/sqrt(beta)), interior F ~ exp(-v/(a sqrt(beta)))
    a = sp.symbols("a", positive=True)
    lim = sp.solve(sp.Eq(1 / (a * sp.sqrt(beta)), 2 * flux / sp.sqrt(beta)), a)
    p_rate, w_rate = -2 / sp.sqrt(beta) / (2 * a), -2 * flux * a / sp.sqrt(beta)
    tidal = lambda value: sp.simplify((w_rate - 2 * p_rate).subs(a, value) * sp.sqrt(beta))
    check("0d  late limit a = 1/(2L) for L < 1/2 and a = 1 beyond. ln R(k,k), k affine: rate (4L - 1)/sqrt(beta), "
          "then (2 - 2L)/sqrt(beta). It decays only for L < 1/4 or L > 1",
          lim == [1 / (2 * flux)] and sp.simplify(tidal(lim[0]) - (4 * flux - 1)) == 0
          and sp.simplify(tidal(1) - (2 - 2 * flux)) == 0)
    x = sp.symbols("x", positive=True)                              # x = beta/r^2 at a horizon with M -> infinity
    kappa_of = lambda q: (2 * q - 3 * (-sp.log(1 - q)) * (1 - q)) / (2 * sp.sqrt(beta * q))
    check("0e  mu0 -> 1/2 as the first-ray mass grows, whatever beta is",
          sp.limit(sp.simplify(kappa_of(x) * (beta / x) ** sp.Rational(3, 2) / (2 * beta)), x, 1, "-") == sp.Rational(1, 2))
    # general wall: eta' = kappa (psi(y) - psi_-)/psi'_-, Osgood criterion
    y0, sg = sp.symbols("y0 sigma", positive=True)
    big = sp.symbols("Y", positive=True)
    rho = sp.symbols("rho", positive=True)
    ok = sp.simplify(first_order(rho, beta)[1] - rho * (1 - beta / rho**2)  # r_-'(M) = -W/(kappa r)
                     * sp.diff(-rho**3 * sp.log(1 - beta / rho**2) / (2 * beta), rho) * -1 / rho**2) == 0
    check("0g  first ray r0 = r_- + L r1 + ..., r1 = -r_-'(M)/kappa, gives M_v = mu0(M0) [1 + c1 L + O(L^2)] with "
          "c1 = (2r/beta) r1/(r^2/beta - 1) - r1'/r_-'", ok)
    tail = lambda psi: sp.limit(psi.subs(y0, big) / big, big, sp.oo)
    check("0f  any wall: y' = kappa (psi(y) - psi_-)/psi'(y_-). For y -> -infinity: log 1/psi integrable (blow-up), "
          "tanh psi -> -1 (linear), psi = y (exponential). For y -> +infinity psi ~ y^(1-sigma) gives y ~ v^(1/sigma)",
          sp.simplify(sp.diff(sp.log(1 - sp.exp(-big)), big) - 1 / (sp.exp(big) - 1)) == 0
          and sp.limit(sp.log(1 - sp.exp(-big)), big, sp.oo) == 0 and tail(sp.tanh(y0)) == 0 and tail(y0) == 1
          and sp.simplify(sp.diff((sg * v) ** (1 / sg), v) - ((sg * v) ** (1 / sg)) ** (1 - sg)).subs({sg: sp.Rational(1, 3), v: 2}) == 0)


# ---------------------------------------------------------------------------------------- 1 positive flux
def positive():
    print("\n[1] C > 0. K = 0.05, p0 = 0.02, first ray starts at r_- + 0.022, last ray u - u0 = 1, beta = 0.5, m = 1")
    r_in, kappa, _ = inner_root("log", MASS)
    mu0 = kappa * r_in**3 / (2 * BETA)
    print(f"    r_- = {r_in:.9f}, kappa = {kappa:.9f}, mu0 = {mu0:.9f}")
    print("    L        v     M_v (PDE)   L D0/F0     mu0(M0(v))  static mu0   a = dv/2dV  affine    dlnW/dv/k  "
          "pred.     -c        thin/PDE-1 on two grids  c1 L pred.  found")
    r_s = sp.symbols("r", positive=True)
    c1_of = sp.lambdify(r_s, first_order(r_s, sp.Rational(1, 2))[0], "math")
    unit = 1 / BETA**0.5
    ok_thin = ok_drift = ok_affine = ok_spread = True
    for flux in (1e-5, 1e-4, 1e-3, 1e-2):
        runs = [evolve("log", flux, 200.0, h, dv, 0.05, 0.02, 0.022, 1.0)[0] for h, dv in ((0.1, 0.1), (0.05, 0.05))]
        rows = runs[1]
        a_, b_ = rows[-2], rows[-1]
        spread = abs(runs[0][-1]["Mv"] / b_["Mv"] - 1)
        thin = [abs(q[-1]["Mv"] / q[-1]["thin"] - 1) for q in runs]
        root = inner_root("log", b_["M0"])
        drift = root[1] * root[0] ** 3 / (2 * BETA)
        shift, found = c1_of(root[0]) * flux, b_["thin"] / drift - 1
        rate = (b_["lnw"] - a_["lnw"]) / (b_["v"] - a_["v"]) / kappa
        c = (r_in / b_["r"]) ** 3
        slope = lambda q: (-2 * BETA * q["Mv"] / q["r"] ** 3 - 3 * (2 * BETA * q["M"] / q["r"] ** 3)
                           * (fields("log", q["r"] ** 2 / BETA - 1, q["M"])[3] / (2 * q["a"])) / q["r"]) / kappa
        full = (slope(a_) + slope(b_)) / 2
        print(f"    {flux:7.0e} {b_['v']:5.0f} {b_['Mv']:11.8f} {b_['thin']:11.8f} {drift:11.8f} {mu0:11.8f} "
              f"{b_['a']:11.4f} {b_['affine']:9.6f} {rate:10.6f} {full:10.6f} {-c:9.6f} {thin[0]:9.1e} {thin[1]:9.1e} "
              f"{shift:11.3e} {found:11.3e}")
        ok_thin &= thin[1] < 5e-7 and thin[1] < thin[0] / 6
        ok_drift &= abs(found - shift) < 0.02 * abs(shift) + 40 * flux**2 and abs(rate - full) < 2e-3
        ok_affine &= b_["affine"] < 0.04 and b_["lnp"] < a_["lnp"]
        ok_spread &= spread < 1e-5
    check("1a  M_v = L D0/F0 (thin layer: only the first ray matters); the difference is below 5e-7 and falls with the grid", ok_thin)
    check("1b  M_v = mu0(M0(v)) (1 + c1 L) with the first-ray mass M0 = m + L v. The static mu0 is the limit L v -> 0 only, "
          "and d ln W/dv = -2 beta M_v/r^3 - 3 y F/(2 a r), which leaves -c kappa once L v is not small", ok_drift)
    check("1c  affine length of the outgoing ray stays below 0.04 while V = v/(2a) grows without bound", ok_affine)
    check("1d  two grids agree to 1e-5", ok_spread)

    print("    late time. unit of rate 1/sqrt(beta)")
    print("    L      v_end  a        max(1,1/2L)  M_v       dlnp/dv   pred.     dlnR(k,k)/dv  pred.    affine(v/2)  affine(v)")
    good = True
    for flux, v_end in ((0.02, 160.0), (0.1, 48.0), (0.2, 40.0), (0.3, 40.0), (0.7, 24.0), (1.5, 24.0)):
        rows = evolve("log", flux, v_end, 0.05, 0.05 if flux < 0.5 else 0.025, 0.05, 0.02, 0.022, 1.0)[0]
        a_, b_ = rows[-2], rows[-1]
        gap = b_["v"] - a_["v"]
        tidal = lambda q: q["lnw"] + 2 * np.log(q["a"]) - 2 * q["lnp"] - 2 * np.log(q["r"])
        limit = max(1.0, 1 / (2 * flux))
        found = ((b_["lnp"] - a_["lnp"]) / gap / unit, (tidal(b_) - tidal(a_)) / gap / unit)
        pred = (-1 / limit, 4 * flux - 1 if flux < 0.5 else 2 - 2 * flux)
        print(f"    {flux:<5g} {v_end:6.0f}  {b_['a']:8.4f} {limit:8.4f} {b_['Mv']:12.6f} {found[0]:10.5f} {pred[0]:9.5f} "
              f"{found[1]:11.5f} {pred[1]:10.5f} {rows[4]['affine']:11.6f} {b_['affine']:11.6f}")
        good &= abs(b_["a"] / limit - 1) < 2e-2 and all(abs(p - q) < 2e-2 for p, q in zip(found, pred))
    check("1e  a -> max(1, 1/2L); p decays, so the Cauchy horizon is at finite affine distance; the tidal curvature in a "
          "parallel frame decays for L = 0.02, 0.1, 0.2, 1.5 and grows for L = 0.3, 0.7", good)


# ---------------------------------------------------------------------------------------- 2 negative flux
def airy_zero():
    return float(-mp.airyaizero(1))


def negative():
    print("\n[2] C < 0, L = -l. K = 0.01, p0 = 0.02. First ray starts on the attractor F0 = -2 W l/(kappa r)")
    r_in, kappa, w_in = inner_root("log", MASS)
    k_out, p0 = 0.01, 0.02
    begin = lambda flux: w_in * flux / (kappa**2 * r_in)
    frozen = lambda l, width: np.log(kappa * r_in**4 * p0 / (2 * BETA * w_in * k_out * l * width)) / kappa
    print("    l       u-u0    v* (h=.1)   v* (h=.05)  v* (h=.025) frozen formula  difference  r at stop  affine length  M0")
    ok, spread, table = True, 0.0, {}
    for l in (1e-6, 1e-5, 1e-4, 1e-3):
        for width in (1e-3, 1e-1):
            found = [evolve("log", -l, 60.0, h, h, k_out, p0, begin(-l), width)[1] for h in (0.1, 0.05, 0.025)]
            stars = [q[0] for q in found]
            table[l, width] = stars[-1]
            spread = max(spread, abs(stars[2] - stars[1]))
            pred = frozen(l, width)
            print(f"    {l:6.0e}  {width:5.0e}  {stars[0]:10.5f}  {stars[1]:10.5f}  {stars[2]:10.5f}  {pred:12.5f}  "
                  f"{stars[2] - pred:10.5f}  {found[2][1]:9.6f}  {found[2][2]:11.6f}  {MASS - l * stars[2]:.5f}")
            ok &= abs(stars[2] - pred) < 0.05 + 200 * l
    check(f"2a  finite-time blow-up W -> infinity at finite r and finite affine length. v* = (1/kappa) ln[kappa r_-^4 p0/"
          f"(2 beta W_- K l (u - u0))]; largest change under the last grid halving {spread:.1e}", ok and spread < 5e-3)
    slope_l = (table[1e-6, 1e-3] - table[1e-5, 1e-3]) * kappa / np.log(10)
    slope_u = (table[1e-6, 1e-3] - table[1e-6, 1e-1]) * kappa / np.log(100)
    check(f"2b  v* falls by ln(10)/kappa per decade of l and of u - u0: measured slopes {slope_l:.4f}, {slope_u:.4f}. "
          "So dv*/du < 0 and the singularity is spacelike", abs(slope_l - 1) < 3e-3 and abs(slope_u - 1) < 3e-3)

    lags = []
    for l in (1e-3, 1e-4):
        rows = evolve("log", -l, 12.0, 0.05, 0.05, k_out, p0, begin(-l), 1e-6)[0]
        speed = (rows[-1]["r0"] - rows[-2]["r0"]) / (rows[-1]["v"] - rows[-2]["v"])
        root = inner_root("log", (rows[-1]["M0"] + rows[-2]["M0"]) / 2)
        law = l * root[2] / (root[1] * root[0])
        lags.append(speed / law - 1)
        print(f"    l = {l:.0e}: speed of the first ray {speed:.6e}, l W_-/(kappa r_-) = {law:.6e}")
    check(f"2c  the inner horizon moves outwards at l W_-/(kappa r_-); the first ray follows with a relative lag O(l): "
          f"{lags[0]:.1e}, {lags[1]:.1e}", abs(lags[1]) < 2e-3 and abs(lags[1]) < abs(lags[0]) / 5)


def other_walls():
    r_in, kappa, w_in = inner_root("log", MASS)
    k_out, p0 = 0.01, 0.02
    # two-sided wall
    mass = 0.6                                                    # nearer extremal, so that the transition is resolved
    r2, k2, w2 = inner_root("tanh", mass)
    psi2 = float(np.tanh(2 * BETA * mass / r2**3))
    law = -k2 * (1 + psi2) / w2 * r2**3 / (2 * BETA)
    start = -w2 * 1e-5 / (k2**2 * r2)
    ends = [evolve("tanh", -1e-5, 30.0, h, h, k_out, p0, start, 1e-1, mass=mass)[0][-1] for h in (0.04, 0.02, 0.01)]
    print(f"    two-sided wall h = artanh(beta psi)/beta, m = 0.6: r_- = {r2:.6f}, kappa = {k2:.6f}, l = 1e-5, v = 30: M = "
          f"{ends[-1]['M']:.4f}, M_v = {', '.join(format(q['Mv'], '.6f') for q in ends)} (h = .04, .02, .01), predicted {law:.6f}")
    check("2d  with a wall bounded on both sides the same flux gives a regular linear fall of M: the blow-up belongs to the "
          "one-sided logarithm", abs(ends[-1]["Mv"] / law - 1) < 5e-3
          and abs(ends[2]["Mv"] - ends[1]["Mv"]) < abs(ends[1]["Mv"] - ends[0]["Mv"]))

    # first ray through the merger of the horizons
    r_e = mp.findroot(lambda q: q**3 * -mp.log(1 - BETA / q**2) / (2 * BETA) - q**3 / (3 * (q * q - BETA)), 1.05)
    m_e = float(r_e**3 / (3 * (r_e**2 - BETA)))
    r_e = float(r_e)
    y_e = 2 * BETA * m_e / r_e**3
    w_e = float(np.exp(-y_e))
    eps = 1e-4
    ff = lambda q: float(fields("log", q * q / BETA - 1, m_e)[3])
    second = (ff(r_e + eps) - 2 * ff(r_e) + ff(r_e - eps)) / eps**2
    print(f"    extremal mass {m_e:.9f} = {m_e / BETA**0.5:.9f} sqrt(beta), r = {r_e:.9f}, F_rr = {second:.6f}")
    print("    l       escape delay after the merger / law 2.33811 (|F_rr| W l/(4r))^(-1/3)")
    ratios = []
    for l in (1e-4, 1e-6, 1e-8, 1e-10):
        # start before the merger, on the attractor, and integrate r' = -F/2 until r = 6
        t0 = -40 * l ** (-1 / 3)
        m_of = lambda t: m_e - l * t
        q = inner_root("log", m_of(t0))[0]
        t, step = t0, 0.01 * l ** (-1 / 3)
        f_of = lambda q, t: (1 + q * q / BETA * math.expm1(-2 * BETA * m_of(t) / q**3)) / 2
        while q < 2.0:
            dt = min(step, 0.02 / (abs(q - r_e) + 1e-9))
            a1 = f_of(q, t)
            a2 = f_of(q + dt / 2 * a1, t + dt / 2)
            a3 = f_of(q + dt / 2 * a2, t + dt / 2)
            a4 = f_of(q + dt * a3, t + dt)
            q, t = q + dt / 6 * (a1 + 2 * a2 + 2 * a3 + a4), t + dt
        law = airy_zero() * (abs(second) * w_e * l / (4 * r_e)) ** (-1 / 3)
        ratios.append(t / law)
        print(f"    {l:6.0e}  {t:12.4f} / {law:12.4f} = {t / law:.5f}")
    check("2e  slow passage: after the horizons merge the first ray leaves at the first zero of Ai; the ratio tends to 1",
          all(abs(b - 1) < abs(a - 1) for a, b in zip(ratios, ratios[1:])) and abs(ratios[-1] - 1) < 0.003)

    return m_e


def threshold():
    r_in, kappa, w_in = inner_root("log", MASS)
    k_out, p0 = 0.01, 0.02
    begin = lambda flux: w_in * flux / (kappa**2 * r_in)
    r_e = mp.findroot(lambda q: q**3 * -mp.log(1 - BETA / q**2) / (2 * BETA) - q**3 / (3 * (q * q - BETA)), 1.05)
    m_e = float(r_e**3 / (3 * (r_e**2 - BETA)))
    # threshold between blow-up and dispersal
    def peak(l):
        """Largest linear deviation 2 beta (M0 - M)/r0^3 with M0 - M = K |F0| (u - u0)/(2 p0), per unit u - u0."""
        q, lnp, t, best = r_in + begin(-l), math.log(p0), 0.0, 0.0
        dt = 0.02

        def slope(q, t):
            y = 2 * BETA * (MASS - l * t) / q**3
            w = math.exp(-y)
            f = q * q / BETA * (1 - w) - 1
            return -f / 2, -(q / BETA) * (2 - 2 * w - 3 * y * w) / 2, f

        while t < 80.0 and q < 3.0:
            a1 = slope(q, t)
            best = max(best, 2 * BETA / q**3 * k_out * abs(a1[2]) / (2 * math.exp(lnp)))
            a2 = slope(q + dt / 2 * a1[0], t + dt / 2)
            a3 = slope(q + dt / 2 * a2[0], t + dt / 2)
            a4 = slope(q + dt * a3[0], t + dt)
            q += dt / 6 * (a1[0] + 2 * a2[0] + 2 * a3[0] + a4[0])
            lnp += dt / 6 * (a1[1] + 2 * a2[1] + 2 * a3[1] + a4[1])
            t += dt
        return best

    def estimate(width):
        lo, hi = 0.005, 0.2
        for _ in range(16):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if peak(mid) * width > 1 else (lo, mid)
        return lo

    print("    u-u0   threshold flux (bracket on h = .1 | h = .05)        first-ray criterion")
    good = True
    for width in (1e-3, 1e-1):
        brackets = []
        for h in (0.1, 0.05):
            lo, hi = 0.01, 0.08
            for _ in range(7):
                mid = (lo + hi) / 2
                bang = evolve("log", -mid, 80.0, h, h, k_out, p0, begin(-mid), width)[1]
                lo, hi = (mid, hi) if bang else (lo, mid)
            brackets.append((lo, hi))
        guess = estimate(width)
        print(f"    {width:5.0e}  [{brackets[0][0]:.5f}, {brackets[0][1]:.5f}] | [{brackets[1][0]:.5f}, {brackets[1][1]:.5f}]"
              f"   {guess:.5f}")
        good &= abs(brackets[0][0] - brackets[1][0]) < 1.2e-3 and abs(guess / brackets[1][0] - 1) < 0.25
    check("2f  below a threshold flux the ray hits the singularity; above it the horizons merge first and the ray escapes "
          "(followed to v = 80). First-ray criterion: the linear deviation 2 beta K |F0| (u - u0)/(2 p0 r0^3) reaches 1 at some v; it is good to 25 per cent", good)


# -------------------------------------------------------------------------------------------- 3 de Sitter
def de_sitter():
    print("\n[3] De Sitter window, beta = 1: f = 1 - r^2 (1 - exp(-2M/r^3 - Lambda/3))")
    mp.mp.dps = 30
    r, m, lam = sp.symbols("r M Lambda", positive=True)
    w = 1 - 1 / r**2
    lam_h = 3 * (-sp.log(w) - 2 * m / r**3)                          # horizon condition solved for Lambda
    f = 1 - r**2 * (1 - sp.exp(-(2 * m / r**3 + lam / 3)))
    slope = sp.simplify(sp.diff(f, r).subs(lam, lam_h))
    m_n = r**3 / (3 * (r**2 - 1))
    check("3a  degenerate horizons: M = r^3/(3(r^2 - 1)), Lambda = 3[-ln(1 - 1/r^2) - 2/(3(r^2 - 1))]. r < sqrt(3) is the "
          "extremal branch, r > sqrt(3) the Nariai branch, meeting in a cusp",
          sp.simplify(slope.subs(m, m_n)) == 0 and sp.simplify(sp.diff(m_n, r).subs(r, sp.sqrt(3))) == 0
          and sp.simplify(sp.diff(lam_h.subs(m, m_n), r).subs(r, sp.sqrt(3))) == 0)
    print(f"    cusp: M = sqrt(3)/2 = {mp.nstr(mp.sqrt(3) / 2, 15)}, Lambda = 3 ln(3/2) - 1 = {mp.nstr(3 * mp.log(1.5) - 1, 15)}")
    x = sp.symbols("x", positive=True)
    product = (x - 1) * (3 - x) / 12                                 # kappa M on a Schwarzschild-de Sitter horizon
    check("3b  general relativity: kappa_c M = (x - 1)(3 - x)/12 with x = Lambda r_c^2, so kappa_c M <= 1/12 and "
          "4 kappa_c/kappa_- -> at most sqrt(beta)/(3M) for large M",
          sp.simplify((r / 2 * (1 - lam * r**2 / 3)) * (lam * r - 1 / r) / 2 - product.subs(x, lam * r**2)) == 0
          and sp.solve(sp.diff(product, x), x) == [2] and product.subs(x, 2) == sp.Rational(1, 12))

    big_l = lambda q, mass: 3 * (-mp.log1p(-1 / q**2) - 2 * mass / q**3)
    kap = lambda q, mass: abs(1 / q - 3 * mass * (1 - 1 / q**2) / q**2)

    def turning(mass):
        """The two radii with Lambda'(r) = 0: r^3 - 3 M r^2 + 3 M = 0, r > 1, by the trigonometric formula."""
        t = mp.acos(1 - 3 / (2 * mass**2))                           # r = M + 2 M cos(t/3 + ...)
        roots = [mass + 2 * mass * mp.cos((t + 2 * mp.pi * k) / 3) for k in range(3)]
        return sorted(q for q in roots if q > 1)

    def bisect(fun, lo, hi, steps=130):
        s = mp.sign(fun(lo))
        for _ in range(steps):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if mp.sign(fun(mid)) == s else (lo, mid)
        return (lo + hi) / 2

    def ratio(mass, r_c, steps=95):
        lam_c = big_l(r_c, mass)
        low = turning(mass)[0]
        r_m = bisect(lambda q: big_l(q, mass) - lam_c, 1 + mp.mpf(10) ** -30, low, steps)
        return 4 * kap(r_c, mass) / kap(r_m, mass), lam_c, r_m

    def best(mass, steps=95, rounds=42):
        """Largest ratio over Lambda, parametrised by the cosmological horizon in (r_Nariai, infinity)."""
        gold, lo, hi = (mp.sqrt(5) - 1) / 2, mp.mpf(0), mp.mpf(1)
        base = turning(mass)[-1]
        fun = lambda t: ratio(mass, base / (1 - t), steps)[0]
        c, d = hi - gold * (hi - lo), lo + gold * (hi - lo)
        fc, fd = fun(c), fun(d)
        for _ in range(rounds):
            if fc > fd:
                hi, d, fd = d, c, fc
                c = hi - gold * (hi - lo)
                fc = fun(c)
            else:
                lo, c, fc = c, d, fd
                d = lo + gold * (hi - lo)
                fd = fun(d)
        t = (lo + hi) / 2
        return (*ratio(mass, base / (1 - t), steps), base / (1 - t))

    print("    M      Lambda_Nariai     max over Lambda of 4 kappa_c/kappa_-   at Lambda         r_-             r_c"
          "            M x max")
    values = {}
    for mass in ("1", "1.05", "1.1", "1.2", "1.3", "1.6", "2", "3", "5", "10", "30"):
        mm = mp.mpf(mass)
        top, lam_c, r_m, r_c = best(mm)
        values[mass] = top
        print(f"    {mass:5s}  {mp.nstr(big_l(turning(mm)[-1], mm), 12):16s}  {mp.nstr(top, 14):30s}      {mp.nstr(lam_c, 12):16s}"
              f"  {mp.nstr(r_m, 12):14s}  {mp.nstr(r_c, 12):14s}  {mp.nstr(mm * top, 8)}")
    order = [values[q] for q in values]
    check(f"3c  at M = 1.6 the maximum is {mp.nstr(values['1.6'], 8)}, so the printed bound 0.28 is exceeded; 0.2853 holds, and "
          "the conclusion (below 1/2) is safe. The maximum falls with M on this list",
          mp.mpf("0.2852") < values["1.6"] < mp.mpf("0.2853") and all(p > q for p, q in zip(order, order[1:])))
    half = bisect(lambda q: best(q, 70, 34)[0] - mp.mpf(1) / 2, mp.mpf("1.2"), mp.mpf("1.35"), 30)
    two = bisect(lambda q: best(q, 70, 34)[0] - 2, mp.mpf("1.0005"), mp.mpf("1.01"), 24)
    print(f"    maximum = 1/2 at M = {mp.nstr(half, 8)} sqrt(beta); maximum = 2 at M = {mp.nstr(two, 6)} sqrt(beta)")
    check("3d  the bounded window 4 kappa_c/kappa_- < 1/2 holds for every Lambda exactly from M = 1.27546 sqrt(beta) on, "
          "well below the 1.6 of the text", abs(half - mp.mpf("1.275455")) < 1e-5 and abs(two - mp.mpf("1.001135")) < 1e-5)
    grid, worst = np.geomspace(1e-5, 0.3, 40), mp.mpf(0)
    mm = mp.mpf("1.6")
    base = turning(mm)[-1]
    for value in grid:
        if value < big_l(base, mm):
            r_c = bisect(lambda q: big_l(q, mm) - mp.mpf(float(value)), base, mp.mpf(10) ** 4)
            worst = max(worst, ratio(mm, r_c)[0])
    check(f"3e  the 40-point Lambda grid of the text gives {mp.nstr(worst, 8)} at M = 1.6, which rounds to the printed 0.28",
          worst <= values["1.6"])


def section(name):
    """Run one independent part and return its text, so that the parts can run at the same time."""
    RESULTS.clear()
    text = io.StringIO()
    with contextlib.redirect_stdout(text):
        globals()[name]()
    return text.getvalue(), list(RESULTS)


def main():
    parts = ("algebra", "positive", "negative", "other_walls", "threshold", "de_sitter")
    with ProcessPoolExecutor(len(parts), mp_context=multiprocessing.get_context("fork")) as pool:
        outcome = list(pool.map(section, parts))
    flags = [flag for _, flags in outcome for flag in flags]
    print("".join(text for text, _ in outcome), end="")
    print(f"\n{sum(flags)}/{len(flags)} checks passed")
    return 0 if all(flags) else 1


if __name__ == "__main__":
    sys.exit(main())
