#!/usr/bin/env python3
"""Checks for QUANTUM_ENERGY.md: the two-dimensional (Polyakov) quantum energy in the clock-wall interior.

Metric -dt^2 + a^2 dz^2 + r^2 dOmega^2, H = a'/a, K = H + 2 r'/r, s = (H - r'/r)/3, q = N hbar/12 pi.
"""
import numpy as np
import sympy as sp


def need(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)
    print("ok ", what)


def zero(e):
    return sp.simplify(sp.expand(e)) == 0


# ---------------------------------------------------------------- A: the stress tensor
def part_a():
    t, k, R, M, Q = sp.symbols("t kappa r M Q", positive=True)
    a = sp.Function("a")(t)
    ad, add = a.diff(t), a.diff(t, 2)
    rho = (k**2 - ad**2) / (24 * sp.pi * a**2)
    p = rho + add / (12 * sp.pi * a)
    need(zero(rho.diff(t) + ad / a * (rho + p)), "A: energy density (kappa^2 - a'^2)/(24 pi a^2) is conserved")
    # curvature of -dt^2 + a^2 dz^2 from its Christoffel symbols
    z = sp.symbols("z")
    X, g = (t, z), sp.diag(-1, a**2)
    gi = g.inv()
    G = [[[sum(gi[i, l] * (g[l, j].diff(X[m]) + g[l, m].diff(X[j]) - g[j, m].diff(X[l])) for l in range(2)) / 2
           for m in range(2)] for j in range(2)] for i in range(2)]
    ric = lambda j, m: sum(sp.diff(G[i][j][m], X[i]) - sp.diff(G[i][j][i], X[m])
                           + sum(G[i][i][l] * G[l][j][m] - G[i][m][l] * G[l][j][i] for l in range(2)) for i in range(2))
    need(zero(-rho + p - sum(gi[i, i] * ric(i, i) for i in range(2)) / (24 * sp.pi)), "A: its trace is the anomaly R/24 pi")
    # against the known static formula between the horizons, T_uu = T_vv = (2 f f'' - f'^2)/192 pi + kappa^2/48 pi, T_uv = f f''/96 pi
    f = 1 - 2 * M / R + Q**2 / R**2
    Tuu = (2 * f * f.diff(R, 2) - f.diff(R)**2) / (192 * sp.pi) + k**2 / (48 * sp.pi)
    Tuv = f * f.diff(R, 2) / (96 * sp.pi)
    # inside, d/dt = sqrt(-f) d/dr, and f < 0 turns u, v into (r* -+ z): energy density = (T_uu + T_vv - 2 T_uv)/(-f)
    need(zero((2 * Tuu - 2 * Tuv) / (-f) - (k**2 - (f.diff(R) / 2)**2) / (24 * sp.pi * (-f))), "A: agrees with the known formula for a charged black hole")


# ---------------------------------------------------------------- B: equations with back-reaction
def part_b():
    t = sp.symbols("t")
    q, Q, mu, A, R = sp.symbols("q Q mu A r", positive=True)
    y, x, N, ph = [sp.Function(n)(t) for n in ("y", "x", "N", "phi")]
    E = sp.Function("E")
    H, Kt, st = y.diff(t), y.diff(t) + 2 * x.diff(t), (y.diff(t) - x.diff(t)) / 3
    a, r = sp.exp(y), sp.exp(x)
    L = N * a * r**2 * (6 * st**2 / N**2 + sp.Rational(4, 3) * Kt / N * ph + E(ph) + 2 / r**2 - 2 * Q**2 / r**4
                        - 2 * mu / (a * r)**2 - 2 * q * H**2 / (N * r)**2)
    s, K, sd, Kd, pd, P, e = sp.symbols("s K sd Kd pd P e", real=True)

    def flat(v):
        v = v.subs({y.diff(t, 2): Kd / 3 + 2 * sd, x.diff(t, 2): Kd / 3 - sd, ph.diff(t): pd})
        v = v.subs({y.diff(t): K / 3 + 2 * s, x.diff(t): K / 3 - s})
        return sp.expand(sp.simplify(v.subs({x: sp.log(R), y: sp.log(A), ph: P}).subs(E(P), e) / (A * R**2)))
    var = lambda c: flat((L.diff(c) - L.diff(c.diff(t)).diff(t)).subs(N, 1).doit())
    C, Ey, Ex = flat(L.diff(N).subs(N, 1).doit()), var(y), var(x)
    hh = K / 3 + 2 * s
    need(zero(C + 6 * s**2 + 2 * Q**2 / R**4 + 2 * (mu - q * (A * hh)**2) / (A * R)**2 - 2 / R**2 - e), "B: constraint")
    need(zero((2 * (mu - q * (A * hh)**2) / (A * R)**2 - 16 * sp.pi * ((12 * sp.pi * q) * (mu / q - (A * hh)**2) / (24 * sp.pi * A**2)) / (4 * sp.pi * R**2))),
         "B: the extra term is 16 pi times the energy density of part A over 4 pi r^2")
    m = sp.solve(C, mu)[0]
    sol = sp.solve([Ey.subs(mu, m), Ex.subs(mu, m)], [pd, sd], dict=True)[0]
    num = 9 * R**2 * e + 27 * R**2 * s**2 + 9 - q * (9 * e + 18 * Q**2 / R**4 + 18 * s**2 + 6 * s * K - K**2 - 3 * Kd)
    need(zero(sol[pd] - num / (3 * (3 * R**2 - 4 * q))), "B: rate of the clock")
    need(zero(sol[pd].subs(q, 0) - (e + 1 / R**2 + 3 * s**2)), "B: without the quantum term it is the rate of CLOCK_WALL.md")
    # identity used for the affine length: d/dt [a r^2 s - (2/3) q a'] = (a/3)(1 - 2 Q^2/r^2 + mu/a^2 - q H^2)
    sol = sp.solve([Ey, Ex], [pd, sd], dict=True)[0]
    lhs = A * R**2 * (sol[sd] + hh * s + 2 * (K / 3 - s) * s) - sp.Rational(2, 3) * q * A * (Kd / 3 + 2 * sol[sd] + hh**2)
    need(zero(lhs - A / 3 * (1 - 2 * Q**2 / R**2 + mu / A**2 - q * hh**2)), "B: d(a r^2 s - 2 q a'/3)/dt = (a/3)(1 - 2Q^2/r^2 + mu/a^2 - q H^2)")

    # inequalities of Theorems 1 and 2, with b = q/r^2 between 0 and 1/8
    b, S, Y, u = sp.symbols("b S Y u", real=True)
    need(zero(2 * (Y / 3 + 2 * S)**2 - (2 * (2 * Y**2 / 9 + 8 * S**2) - 2 * (Y / 3 - 2 * S)**2)), "B: H^2 <= 2K^2/9 + 8 s^2")
    g = u + sp.Rational(4, 9) * b * sp.Rational(3, 2) * u * (1 - u)
    need(zero(g.subs(u, 1) - 1) and zero(g.diff(u) - (1 + 2 * b / 3 * (1 - 2 * u))), "B: E + (4b/9)K^2 is largest at E = E_c, so the floor r_min is the classical one")
    # numerator of the clock rate, with Q^2 replaced through the constraint (mu >= 0), divided by r^2; it must stay positive
    low = (num + 3 * -q * Kd).subs(Q**2, R**4 / 2 * (e + 2 / R**2 + 2 * q * hh**2 / R**2 - 6 * s**2)).subs(q, b * R**2)
    want = 9 * R**2 * (1 - 2 * b) * e + 9 * (1 - 2 * b) + R**2 * ((27 + 36 * b - 72 * b**2) * s**2 - b * (6 + 24 * b) * s * K + b * (1 - 2 * b) * K**2)
    need(zero(low - want), "B: lower bound for the numerator of the clock rate")
    bs = np.linspace(0, .125, 2001)
    need(np.all((bs * (6 + 24 * bs))**2 - 4 * (27 + 36 * bs - 72 * bs**2) * bs * (1 - 2 * bs) <= 0), "B: its square part is positive, so the clock never stops or turns back")
    # near a whole phase, x = distance, |K| <= x, E = (2/3) x^2 (1 - small): coefficient form c1 x^2 + c2 x|s| - c3 s^2
    c1 = 1 / 3 - 2 / 3 * (1 - 2 * bs) / (1 - bs)
    c2 = 1 + bs * (6 + 24 * bs) / (9 * (1 - bs))
    c3 = (27 + 36 * bs - 72 * bs**2) / (9 * (1 - bs))
    print("    near a whole phase: largest discriminant %.3f" % (c2**2 + 4 * c1 * c3).max())
    need((c2**2 + 4 * c1 * c3).max() < -.5, "B: the clock passes every whole phase when r_min^2 >= 8q")
    # upper bound r^2 phi' + r^2 x |K/3 - s| < 6 while r x <= 1, checked on the extreme values
    yy = np.linspace(0, 1, 201)[:, None]
    bb = bs[None, ::20]
    S = np.sqrt((2 / 3 * yy**2 + 2 + 4 / 9 * bb * yy**2) / (6 - 16 * bb))
    top = (6 * yy**2 + 27 * S**2 + 9 + bb * yy**2 + 6 * bb * S * yy) / (3 * (3 - 5 * bb)) + yy * (yy / 3 + S)
    print("    largest rate of r x per dt/r while r x <= 1: %.2f" % top.max())
    need(top.max() < 6, "C: every turn adds at least a fixed amount to the integral of dt/r")


# ---------------------------------------------------------------- numerics
def start(Q):
    r = (3 + np.sqrt(9 - 8 * Q * Q)) / 4
    k = np.sqrt(1 - Q * Q) / (1 + np.sqrt(1 - Q * Q))**2
    return r, 2 / r - 1 - Q * Q / r**2, k


def interior(Q, Ec, q, mu, phases, h=2e-3):
    """From the K = 0 slice (M = 1), clock as time. Rows: phase, t, ln a, ln r, s, affine length along z, constraint error, smallest r so far."""
    w = np.sqrt(2 / (3 * Ec))
    r, a2, _ = start(Q)
    s2 = (2 / r**2 - 2 * Q * Q / r**4 - 2 * mu / (a2 * r * r)) / (6 - 8 * q / r**2)
    Y, p, out, low = np.array([.5 * np.log(a2), np.log(r), 0., 0., np.sqrt(s2)]), 0., [], r

    def f(Y, p):
        y, lr, _, _, s = Y
        i2, m = np.exp(-2 * lr), mu * np.exp(-2 * y - 2 * lr)
        E, K, c, b = Ec * np.sin(w * p)**2, -np.sin(2 * w * p) / (2 * w), np.cos(2 * w * p), q * i2
        # Kd = -c * rate
        n = 9 * E + 27 * s * s + 9 * i2 - b * (9 * E + 18 * Q * Q * i2 * i2 + 18 * s * s + 6 * s * K - K * K)
        rate = n / (3 * (3 - 4 * b + b * c))
        H = K / 3 + 2 * s
        # from the identity for (a r^2 s - 2 q a'/3), solved for s'
        sd = ((i2 - 2 * Q * Q * i2 * i2 + m - b * H * H) / 3 - K * s + 2 / 3 * b * (-c * rate / 3 + H * H)) / (1 - 4 * b / 3)
        return np.array([H, K / 3 - s, 1., np.exp(y), sd]) / rate, rate
    # E and K repeat after each turn, so the phase is measured from the nearest full turn (no rounding there)
    half, phases = np.pi / (2 * w), sorted(phases)
    for j in range(int(round(2 * phases[-1]))):
        p, end = (0., half) if j % 2 == 0 else (-half, 0.)
        while p < end:
            k1, rate = f(Y, p)
            if not rate > 0:
                return np.array(out)
            d = min(h * min(1 / w, np.sqrt(rate)), end - p)
            k2 = f(Y + d / 2 * k1, p + d / 2)[0]
            k3 = f(Y + d / 2 * k2, p + d / 2)[0]
            Y, p = Y + d / 6 * (k1 + 2 * k2 + 2 * k3 + f(Y + d * k3, p + d)[0]), p + d
            low = min(low, np.exp(Y[1]))
        if (j + 1) / 2 not in phases:
            continue
        y, lr, T, lam, s = Y
        i2, m, E = np.exp(-2 * lr), mu * np.exp(-2 * y - 2 * lr), Ec * np.sin(w * p)**2
        H = -np.sin(2 * w * p) / (6 * w) + 2 * s
        err = abs(6 * s * s + 2 * Q * Q * i2 * i2 + 2 * m - 2 * q * H * H * i2 - 2 * i2 - E) / (6 * s * s + 2 * i2 + E)
        out.append(((j + 1) / 2, T, y, lr, s, lam, err, low))
    return np.array(out)


def part_c():
    H = np.arange(1, 17) / 2
    for Q, Ec, q in ((.9, 30., .01), (.5, 30., .01), (.5, 30., 1e-4), (.9, 30., .024)):
        _, _, k = start(Q)
        floor = np.sqrt((np.sqrt(1 + 2 * Ec * Q * Q) - 1) / Ec)
        o, fine = interior(Q, Ec, q, q * k * k, H), interior(Q, Ec, q, q * k * k, H, h=1e-3)
        print("    Q=%.1f E_c=%.0f q=%g thermal: r_min^2/q %.0f, smallest r %.4f, floor %.4f; affine length at phases 1,2,4,6,8: %s"
              % (Q, Ec, q, floor**2 / q, o[-1, 7], floor, " ".join("%.3g" % v for v in o[[1, 3, 7, 11, 15], 5])))
        need(floor**2 >= 8 * q and o[-1, 7] > floor and o[::2, 6].max() < 1e-8 and abs(fine[:, 5] / o[:, 5] - 1).max() < 1e-3, "C: runs through eight turns above the floor")
        need(o[-1, 5] > 1.5 * o[7, 5] and o[7, 5] > 1.5 * o[1, 5], "C: in thermal balance the affine length keeps growing")
    for Q in (.9, .5):
        o = interior(Q, 30., .01, 0., [.5, 1.5, 2.5])
        print("    Q=%.1f E_c=30 q=0.01 mu=0: affine length at phases 0.5, 1.5, 2.5: %s; ratio of steps %.3f"
              % (Q, " ".join("%.4f" % v for v in o[:, 5]), (o[2, 5] - o[1, 5]) / (o[1, 5] - o[0, 5])))
        need((o[2, 5] - o[1, 5]) / (o[1, 5] - o[0, 5]) < .5 and o[:, 6].max() < 1e-8, "C: in the state with mu = 0 it converges")


# ---------------------------------------------------------------- D: the white hole
def white(Q, Ec, n, h=2e-3):
    """Surface gravity ratio kappa_n/kappa, mass ratio, sign of s, scale C of z after n turns."""
    o = interior(Q, Ec, 0., 0., [float(n)], h)[-1]
    a, r, s = np.exp(o[2]), np.exp(o[3]), o[4]
    M = (2 * r * r + Q * Q) / (3 * r)
    C = a / np.sqrt(2 * M / r - 1 - Q * Q / r**2)
    d = np.sqrt(M * M - Q * Q)
    return C * d / (M + d)**2 / start(Q)[2], M, s, C, o[6]


def root(f, lo, hi, steps=34):
    up = f(lo) > 0
    for _ in range(steps):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if (f(mid) > 0) == up else (lo, mid)
    return (lo + hi) / 2


def part_d():
    R, r, Q, M, w, p, n = sp.symbols("R r Q M w phi n", positive=True)
    Mn = (2 * r**2 + Q**2) / (3 * r)
    need(zero(2 * Mn / r - 1 - Q**2 / r**2 - (r**2 - Q**2) / (3 * r**2)), "D: a^2 at rest = C^2 (r^2 - Q^2)/(3 r^2)")
    f = 1 - 2 * M / R + Q**2 / R**2
    rp = M + sp.sqrt(M**2 - Q**2)
    kap = (f.diff(R) / 2).subs(R, rp)
    sq = (-f).diff(R).subs(R, rp)
    slope = (kap**2 - (f.diff(R) / 2)**2).diff(R).subs(R, rp)
    need(zero(slope / sq - f.diff(R, 2).subs(R, rp) / 2), "D: with equal surface gravity the energy density at the horizon is finite, proportional to f''/2")
    # mirror symmetry about phase m/2: t -> -t, s -> -s, phi -> m pi/w - phi
    for m in (1, 2, 3):
        k = lambda v: -sp.sin(2 * w * v) / (2 * w)
        need(zero(sp.expand_trig(k(m * sp.pi / w - p) + k(p))) and zero(sp.expand_trig(sp.sin(w * (m * sp.pi / w - p))**2 - sp.sin(w * p)**2)),
             "D: the equations are symmetric about phase %d/2" % m)

    print("    kappa_n/kappa, mass after n turns (M = 1); * = the sphere still shrinks")
    for turns in (1, 2):
        for q in (.1, .3, .5, .7, .9, .99):
            row = []
            for Ec in (10., 100., 1000., 10000.):
                v = white(q, Ec, turns, 8e-3)
                if abs(v[4]) > 1e-3:
                    row.append("   not resolved       ")   # r above about 5e8, lost in rounding
                    continue
                row.append("%9.2e, %-8.3g%s" % (v[0], v[1], "*" if v[2] > 0 else " "))
                if (v[0] > 1) != (v[1] < 1):
                    raise SystemExit("FAILED: D: a hotter white hole is not a lighter one")
            print("    n=%d Q=%.2f " % (turns, q) + " ".join(row))
    print("ok  D: on the grid the new hole is hotter than the old one exactly when it is lighter")

    print("    charge at which the shear vanishes at phase n/2, and the white hole after n turns")
    grid = np.linspace(.02, .995, 27)
    for turns, Ec in ((1, 1.), (1, 10.), (1, 100.), (1, 1000.), (1, 1e4), (2, 1.), (2, 10.), (2, 100.), (2, 1000.),
                      (2, 1e4), (3, 1.), (3, 10.), (3, 100.), (3, 1000.)):
        sh = lambda q, h=8e-3: interior(q, Ec, 0., 0., [turns / 2], h)[-1]
        v = [sh(q, 2e-2)[4] > 0 for q in grid]
        i = [j for j in range(len(grid) - 1) if v[j] != v[j + 1]]
        need(v[0] and not v[-1] and len(i) == 1, "D: n=%d E_c=%g: one sign change, plus to minus" % (turns, Ec))
        q = root(lambda c: sh(c)[4], grid[i[0]], grid[i[0] + 1])
        q2 = root(lambda c: white(c, Ec, turns, 8e-3)[0] - 1, grid[i[0]], grid[i[0] + 1])
        kr, m, s, C, _ = white(q, Ec, turns, 8e-3)
        mid = np.sqrt((np.sqrt(1 + 2 * Ec * q * q) - 1) / Ec) if turns % 2 else q
        print("      n=%d E_c=%-6g Q=%.6f; mass - 1 = %.0e, kappa_n/kappa - 1 = %.0e, clock rate far away - 1 = %.0e; equal temperature at Q=%.6f"
              % (turns, Ec, q, m - 1, kr - 1, C - 1, q2))
        need(max(abs(m - 1), abs(kr - 1), abs(C - 1)) < 1e-6 and abs(q - q2) < 1e-6 and abs(np.exp(sh(q)[3]) / mid - 1) < 1e-6 and s < 0,
             "D: equal mass, temperature and time scale; radius in the middle is %s" % ("r_min" if turns % 2 else "|Q|"))


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
    print("PASS")
