#!/usr/bin/env python3
"""Checks for CLOCK_WALL.md section 6: spin inside the clock wall, exactly, in five dimensions.

Interior with two equal spins (homogeneous):
    ds^2 = -dt^2 + a^2 dz^2 + (r^2/4)(s1^2 + s2^2) + (b^2/4)(s3 + w dz)^2,   s1, s2, s3 left-invariant on the 3-sphere.
Clock wall: K = -(2/3) E'(phi), E = Ec sin^2(c phi), c^2 = 3/(4 Ec).  E = (3/4) phi^2 gives general relativity.

Run:  python3 -I -B verify_clock_spin.py      (sympy and numpy, a few seconds)
"""
from multiprocessing import Pool

import numpy as np
import sympy as sp

r, b, a, J, ha, hr, hb, x, M, A = sp.symbols("r b a J h_a h_r h_b x M A", positive=True)
K = ha + 2 * hr + hb
SIGMA2 = ha**2 + 2 * hr**2 + hb**2 - K**2 / 4                        # shear of the three stretching rates
CURV = 8 / r**2 - 2 * b**2 / r**4                                    # curvature of the squashed sphere
SPIN = 2 * J**2 / (r**4 * b**4)                                      # shear energy of the frame dragging
ENERGY = SIGMA2 + SPIN - CURV


def need(ok, what):
    if not ok:
        raise RuntimeError("FAILED: " + what)                        # not SystemExit: that would hang a worker pool


def accelerations(kd):
    """h_a', h_r', h_b' for a given rate of K."""
    p, q, s = sp.symbols("p q s")
    rest = CURV - SPIN
    return sp.solve([p - s + K * (ha - hb) + b * sp.diff(rest, b) / 2, q - p + K * (hr - ha) - r * sp.diff(rest, r) / 4,
                     p + 2 * q + s - kd], [p, q, s], dict=True)[0], (p, q, s)


def check_equations():
    th, ps, ph = sp.symbols("theta psi varphi")
    X = (th, ph, ps)
    g = sp.Matrix([[r**2, 0, 0], [0, r**2 * sp.sin(th) ** 2 + b**2 * sp.cos(th) ** 2, b**2 * sp.cos(th)], [0, b**2 * sp.cos(th), b**2]]) / 4
    gi, R3 = g.inv().applyfunc(sp.simplify), range(3)
    G = [[[sum(gi[i, n] * (g[n, j].diff(X[k]) + g[n, k].diff(X[j]) - g[j, k].diff(X[n])) for n in R3) / 2 for k in R3] for j in R3] for i in R3]
    ric = lambda j, k: sum(G[i][j][k].diff(X[i]) - G[i][j][i].diff(X[k]) + sum(G[i][i][n] * G[n][j][k] - G[i][k][n] * G[n][j][i] for n in R3) for i in R3)
    need(sp.simplify(sum(gi[j, k] * ric(j, k) for j in R3 for k in R3) - CURV) == 0, "curvature of the squashed sphere")

    N, P, e, ad, rd, bd, wd, kd = sp.symbols("N P e ad rd bd wd kd")  # e stands for E(phi)
    h = (ad / a, rd / r, bd / b)
    tr = h[0] + 2 * h[1] + h[2]
    vol = a * r**2 * b
    lag = vol * ((h[0]**2 + 2 * h[1]**2 + h[2]**2 - tr**2 / 4 + b**2 * wd**2 / (8 * a**2)) / N + N * CURV + sp.Rational(3, 2) * P * tr + N * e)
    turn = 4 * J * a / (r**2 * b**3)                                 # dw/dt from the conserved spin J
    need(sp.simplify(sp.diff(lag, wd).subs({N: 1, wd: turn}) - J) == 0, "J is the conserved momentum")
    acc, (p, q, s) = accelerations(kd)
    need(sp.simplify(sp.diff(lag, N).subs({N: 1, wd: turn, ad: a * ha, rd: r * hr, bd: b * hb}) - vol * (e - ENERGY)) == 0, "constraint")

    rate = lambda u: sum(sp.diff(u, v) * d for v, d in ((ha, acc[p]), (hr, acc[q]), (hb, acc[s]), (r, r * hr), (b, b * hb), (a, a * ha)))
    phidot = sp.simplify(rate(ENERGY) / (-sp.Rational(3, 2) * K))
    need(not phidot.has(kd), "the clock rate does not depend on K'")
    need(sp.simplify(phidot - (ENERGY / 3 + SIGMA2 + SPIN)) == 0, "clock rate = E/3 + sigma^2 + spin energy, a sum of positive terms")
    on = {N: 1, wd: turn, ad: a * ha, rd: r * hr, bd: b * hb, e: ENERGY}
    for v, d in ((a, ad), (r, rd), (b, bd)):
        mom = sp.diff(lag, d).subs(on)
        need(sp.simplify(sp.diff(lag, v).subs(on) - rate(mom) - sp.diff(mom, P) * phidot) == 0, f"field equation of {v}")
    c, y, Ec = sp.symbols("c y Ec", positive=True)
    en = Ec * sp.sin(c * y) ** 2
    need(sp.simplify(((sp.Rational(2, 3) * sp.diff(en, y)) ** 2 - sp.Rational(4, 3) * en * (1 - en / Ec)).subs(c, sp.sqrt(3 / (4 * Ec)))) == 0,
         "K^2 = (4/3) E (1 - E/Ec)")
    print("  equations follow from the action; dphi/dt = E/3 + sigma^2 + 2 J^2/(r b)^4")


def check_known_black_hole():
    """The spinning black hole of Myers and Perry, equal spins, solves the case E = (3/4) phi^2, phi = -K."""
    F = -(1 - 2 * M / x**2 + 2 * M * A**2 / x**4)
    h, q = x * sp.sqrt(1 + 2 * M * A**2 / x**4), sp.sqrt(F)
    axis = x * q / h
    rates = {ha: -q * sp.diff(sp.log(axis), x), hr: -q / x, hb: -q * sp.diff(sp.log(h), x), r: x, b: h, J: 4 * M * A}
    turn = -q * sp.diff(4 * M * A / (x**2 * h**2), x)
    need(sp.simplify(turn - 4 * rates[J] * axis / (x**2 * h**3)) == 0, "frame dragging")
    zero = lambda u: sp.simplify(u.subs(rates)) == 0
    need(zero(ENERGY - sp.Rational(3, 4) * K**2), "constraint of general relativity")
    rest = CURV - SPIN
    for diff, force in ((ha - hb, -b * sp.diff(rest, b) / 2), (hr - ha, r * sp.diff(rest, r) / 4)):
        need(sp.simplify(-q * sp.diff(diff.subs(rates), x) + (K * diff - force).subs(rates)) == 0, "shear equation of general relativity")
    print("  the known spinning black hole is recovered in the general-relativity case")


def floor2(spin, Ec):
    return (np.sqrt(16 + 2 * Ec * abs(spin) ** (2 / 3)) - 4) / Ec


def check_floor():
    """X = Ec + 8/r^2: b^2 <= X r^4/2 and 2 J^2/(r b)^4 <= X give X r^4 >= 2 J^(2/3)."""
    X, y, Ec, j = sp.symbols("X y Ec j", positive=True)              # j = J^(1/3), y = r^2
    need(sp.simplify((2 * j**6 / (r**4 * (X * r**4 / 2) ** 2) - X).subs(X, 2 * j**2 / r**4)) == 0, "the two bounds combine")
    root = (sp.sqrt(16 + 2 * Ec * j**2) - 4) / Ec
    need(sp.simplify(Ec * root**2 + 8 * root - 2 * j**2) == 0, "closed form of the floor")
    print("  spin alone sets a smallest size: r^2 >= (sqrt(16 + 2 Ec J^(2/3)) - 4)/Ec")


def interior(task):
    spin, Ec, T, fine = task                                          # M = 1, J = 4 A
    A_, c = spin / 4, np.sqrt(3 / (4 * Ec))
    y2 = (2 + np.sqrt(4 - 6 * A_**2)) / 3                             # the slice K = 0 between the horizons
    r0, h0 = np.sqrt(y2), np.sqrt(y2 + 2 * A_**2 / y2)
    q0 = np.sqrt(2 / y2 - 1 - 2 * A_**2 / y2**2)
    H_r = -q0 / r0
    H_b = -q0 * (r0 - 2 * A_**2 / r0**3) / h0**2
    H_a = -2 * H_r - H_b
    y = np.array([np.log(r0 * q0 / h0), np.log(r0), np.log(h0), H_a - H_b, H_r - H_a, 0.0])

    def F(y):
        rr, bb = np.exp(y[1]), np.exp(y[2])
        k = -(2 / 3) * Ec * c * np.sin(2 * c * y[5])
        p = (k - 2 * y[4] + y[3]) / 4
        q, s = p + y[4], p - y[3]
        w = 2 * spin**2 / (rr * bb) ** 4
        db, dr = -4 * bb**2 / rr**4 + 4 * w, -16 / rr**2 + 8 * bb**2 / rr**4 + 4 * w     # derivatives in ln b, ln r
        sig = p * p + 2 * q * q + s * s - k * k / 4
        en = sig + w - 8 / rr**2 + 2 * bb**2 / rr**4
        return np.array([p, q, s, -k * y[3] - db / 2, -k * y[4] + dr / 4, en / 3 + sig + w]), en, sig + w

    t, out = 0.0, []
    while t < T and len(out) < 60000 and y[1] > -6:
        k1, en, sh = F(y)
        out.append((t, np.exp(y[1]), np.exp(y[2]), sh, y[5] * c / np.pi, en - Ec * np.sin(c * y[5]) ** 2))
        dt = min(fine / (np.sqrt(sh) + 2 * np.exp(-y[1]) + np.exp(y[2] - 2 * y[1]) + np.sqrt(Ec) * abs(np.sin(2 * c * y[5])) + 0.05), T - t + 1e-13)
        k2 = F(y + dt / 2 * k1)[0]
        k3 = F(y + dt / 2 * k2)[0]
        k4 = F(y + dt * k3)[0]
        y, t = y + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4), t + dt
    return task, t, y[1], np.array(out)


def check_interiors():
    cases = [(2.0, 30.0, 40.0), (0.4, 1e3, 40.0), (0.04, 1e3, 40.0), (0.0, 1e3, 10.0)]
    with Pool(4) as pool:
        res = pool.map(interior, [c + (f,) for c in cases for f in (0.02, 0.01)], chunksize=1)
    print("     J     Ec    end t   smallest r   floor   shear max   ceiling   bounces")
    for lo, hi in zip(res[::2], res[1::2]):
        (spin, Ec, T, _), t, last, o = hi
        low, floor = o[:, 1].min(), np.sqrt(floor2(spin, Ec))
        ceiling = Ec + 8 / low**2
        print(f"  {spin:5.2f} {Ec:6.0f} {t:8.3f} {low:11.4g} {floor:8.4g} {o[:, 3].max():11.4g} {ceiling:9.4g} {o[-1, 4]:8.2f}")
        if spin:
            err = max(abs(np.exp(lo[2] - last) - 1), abs(o[:, 5]).max() / Ec)
            need(t >= T and low >= floor and o[:, 3].max() <= ceiling * (1 + 1e-6) and err < 1e-3, f"spinning interior stays regular ({err:.0e})")
        else:
            need(t < T and abs(lo[1] / t - 1) < 1e-3, "without spin or charge it ends in finite time")
    print("  with any spin: regular. Without: singular in finite time")


def check_average():
    """Four dimensions, slow spin: energy of the frame dragging averaged over the sphere, 12 J^2/r^6."""
    th = sp.Symbol("theta")
    drag = 6 * J / r**4                                              # (d omega/dt)/a for omega = 2 J/r^3
    local = r**2 * sp.sin(th) ** 2 * drag**2 / 2
    need(sp.simplify(sp.integrate(local * sp.sin(th), (th, 0, sp.pi)) / 2 - 12 * J**2 / r**6) == 0, "average")
    print("  four dimensions, second order in spin: average energy 12 J^2/r^6 (an estimate, not a solution)")


if __name__ == "__main__":
    check_equations()
    check_known_black_hole()
    check_floor()
    check_interiors()
    check_average()
    print("PASS")
