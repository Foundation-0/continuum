"""Checks for MATTER_CLOCK.md: can matter supply the clock of the clock wall?

    python3 -I -B verify_matter_clock.py

The Lagrangian is normalised as R + L_matter, so G_mu_nu = T_mu_nu / 2 with T from L_matter.
"""
import numpy as np
import sympy as sp

t, th, x, y, z = sp.symbols("t theta x y z")


def need(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)
    print("ok  " + what)


def zero(e):
    return sp.simplify(sp.expand_trig(sp.expand(e))) == 0


def einstein(g, X):
    n, hi = len(X), g.inv()
    G = [[[sum(hi[i, l] * (sp.diff(g[l, j], X[k]) + sp.diff(g[l, k], X[j]) - sp.diff(g[j, k], X[l]))
               for l in range(n)) / 2 for k in range(n)] for j in range(n)] for i in range(n)]
    Ric = sp.Matrix(n, n, lambda j, k: sum(
        sp.diff(G[i][j][k], X[i]) - sp.diff(G[i][j][i], X[k])
        + sum(G[i][i][l] * G[l][j][k] - G[i][k][l] * G[l][j][i] for l in range(n)) for i in range(n)))
    R = sum(hi[i, j] * Ric[i, j] for i in range(n) for j in range(n))
    return Ric, R, Ric - g * R / 2


# ---------------------------------------------------------------- A: covariant form
def part_a():
    p, K, Ec, N = sp.symbols("phi K E_c N", positive=True)
    E = sp.Function("E")(p)
    k = -sp.Rational(3, 4) * sp.diff(E, p)
    psi, V = p + k, sp.Rational(2, 3) * k**2 - E
    wall = sp.Rational(4, 3) * K * p + E
    cov = -sp.Rational(2, 3) * K**2 + sp.Rational(4, 3) * psi * K - V
    need(zero(cov - wall + sp.Rational(2, 3) * (K - k)**2), "A: covariant action = wall action - (2/3)(K - k)^2, any E")
    need(zero(sp.diff(cov, p) - sp.Rational(4, 3) * sp.diff(psi, p) * (K - k)), "A: clock equation is psi'(K - k) = 0")
    w = sp.sqrt(2 / (3 * Ec))
    sub = lambda e: e.subs(E, Ec * sp.sin(w * p)**2).doit()
    u = 2 * w * p
    need(zero(sub(psi) - (u - sp.sin(u)) / (2 * w)), "A: psi = (u - sin u)/2w with u = 2 w phi")
    need(zero(sub(V) + Ec * sp.sin(u / 2)**4), "A: V = -E_c sin^4(u/2), periodic in psi")
    need(zero(sub(sp.diff(psi, p)) - 2 * sp.sin(w * p)**2), "A: psi' = 2 sin^2(w phi)")
    gr = lambda e: e.subs(E, sp.Rational(2, 3) * p**2).doit()
    need(zero(gr(psi)) and zero(gr(V)), "A: for general relativity the clock field and V vanish")
    # K = k is forced locally: change of R + E - shear^2 when K is shifted by y/N at a point (3D conformal change y/3)
    Y, lapY, R, s2, e = sp.symbols("Y lapY R s2 e")
    change = -sp.Rational(2, 3) * Y * R - sp.Rational(4, 3) * lapY + 2 * Y * s2
    need(zero(change.subs(R, s2 - e) - sp.Rational(4, 3) * (-lapY + (s2 + e / 2) * Y)), "A: K - k obeys the lapse operator")
    # Einstein tensor of the interior of CLOCK_WALL.md section 3 against clock + electric field
    a, r, f = [sp.Function(n)(t) for n in ("a", "r", "phi")]
    s, Q, r0, a0, f0 = sp.symbols("s Q r a f")
    kf, Ef = k.subs(p, f0), E.subs(p, f0)
    fdot = 1 / r0**2 + 3 * s**2 + Ef
    sdot = -kf * s + (1 / r0**2 - 2 * Q**2 / r0**4) / 3
    g = sp.diag(-1, a**2, r**2, r**2 * sp.sin(th)**2)
    G = einstein(g, [t, z, th, sp.Symbol("ph")])[2]
    ka, kr = kf / 3 + 2 * s, kf / 3 - s
    kd = sp.diff(kf, f0) * fdot
    der = {sp.diff(a, t, 2): a0 * (kd / 3 + 2 * sdot + ka**2), sp.diff(r, t, 2): r0 * (kd / 3 - sdot + kr**2),
           sp.diff(a, t): a0 * ka, sp.diff(r, t): r0 * kr, a: a0, r: r0}
    mix = [sp.simplify((g.inv() * G)[i, i]).subs(der) for i in range(3)]
    psid = (1 + sp.diff(kf, f0)) * fdot
    Vf = sp.Rational(2, 3) * kf**2 - Ef
    pres = -sp.Rational(2, 3) * psid - Vf / 2
    el = Q**2 / r0**4
    con = {Q: sp.sqrt((Ef + 2 / r0**2 - 6 * s**2) * r0**4 / 2)}
    want = [-Vf / 2 - el, pres - el, pres + el]
    need(all(sp.simplify((m - v).subs(con)) == 0 for m, v in zip(mix, want)),
         "A: the bouncing interior solves Einstein's equations with this clock and an electric field")
    need(zero((pres + Vf / 2) + sp.Rational(2, 3) * psid), "A: energy density + pressure = -(2/3) d(psi)/dt")


# ---------------------------------------------------------------- B: ordinary matter
def part_b():
    u, v, ph = sp.symbols("u v varphi")
    om, r = sp.Function("omega")(u, v), sp.Function("r")(u, v)
    g = sp.Matrix([[0, -sp.exp(2 * om), 0, 0], [-sp.exp(2 * om), 0, 0, 0], [0, 0, r**2, 0], [0, 0, 0, r**2 * sp.sin(th)**2]])
    G = einstein(g, [u, v, th, ph])[2]
    # affine ray along u: d/dlambda = e^(-2 omega) d/du
    ddr = sp.exp(-2 * om) * sp.diff(sp.exp(-2 * om) * sp.diff(r, u), u)
    need(zero(G[0, 0] * sp.exp(-4 * om) + 2 * ddr / r), "B: G_kk = -2 r''/r along radial light rays, any spherical spacetime")
    # a set of fields with positive kinetic matrix: T_kk = 2 M_ab (k.dPsi_a)(k.dPsi_b)
    X = sp.symbols("x0:4")
    F = [sp.Function(n)(*X) for n in ("A", "B")]
    m = sp.Matrix(2, 2, sp.symbols("m0 m1 m1 m2"))
    U = sp.Function("U")(*F)
    eta = sp.diag(-1, 1, 1, 1)
    d = [[sp.diff(f, q) for q in X] for f in F]
    kin = sum(m[i, j] * eta[q, q] * d[i][q] * d[j][q] for i in range(2) for j in range(2) for q in range(4))
    L = -kin - U
    T = lambda p, q: 2 * sum(m[i, j] * d[i][p] * d[j][q] for i in range(2) for j in range(2)) + eta[p, q] * L
    c, s = sp.Rational(3, 5), sp.Rational(4, 5)
    k = [1, c, s, 0]
    kd = [sum(k[q] * d[i][q] for q in range(4)) for i in range(2)]
    need(zero(sum(k[p] * k[q] * T(p, q) for p in range(4) for q in range(4))
              - 2 * sum(m[i, j] * kd[i] * kd[j] for i in range(2) for j in range(2))),
         "B: for minimally coupled scalars the potential drops out of T_kk, which is a positive square")
    # Madelung fluid: P(X) = extremum over rho of rho X - U(rho), so P_X = rho
    Xs, mu = sp.symbols("X mu", positive=True)
    P = -mu**2 * sp.sqrt(2 * Xs)
    rho = sp.diff(P, Xs)
    dens = sp.symbols("rho", negative=True)
    Us = -mu**4 / (2 * dens)
    need(zero(Us.subs(dens, rho) - (rho * Xs - P)) and zero(sp.diff(Us, dens).subs(dens, rho) - Xs),
         "B: the clock is a phase fluid with density rho = -mu^2/sqrt(2X) < 0 and self-energy -mu^4/(2 rho)")


# ---------------------------------------------------------------- C: unusual matter
def part_c():
    e, H, a, k = sp.symbols("epsilon H a k", positive=True)
    # field P(X): short waves
    c = sp.symbols("c", positive=True)
    pt, px = sp.symbols("pi_t pi_x")
    X = ((c + e * pt)**2 - (e * px)**2) / 2
    X0, P1, P2 = sp.symbols("X0 P_X P_XX")
    dX = sp.expand(X - c**2 / 2)
    quad = sp.expand(P1 * dX + P2 * dX**2 / 2).coeff(e, 2)
    need(zero(quad - ((P1 + c**2 * P2) * pt**2 - P1 * px**2) / 2),
         "C: wave of P(X): kinetic P_X + 2X P_XX, gradient P_X; energy density + pressure = 2X P_X")
    q = sp.symbols("q", positive=True)
    f = sp.Function("f")
    sol = sp.dsolve(f(q) + 2 * q * sp.diff(f(q), q), f(q)).rhs
    need(zero(sp.diff(sol * sp.sqrt(q), q)), "C: no wave at all only for P_X ~ 1/sqrt(X), the cuscuton")
    # clock carried by a conserved dust-like current: lapse 1, L = R3 + shear^2 + F(K).  Scalar wave on a flat universe.
    Z, n = [sp.Function(s)(t) for s in ("Z", "n")]
    A = sp.Function("a")(t)
    zeta, shift = e * Z * sp.cos(k * x), e * n * sp.sin(k * x)               # shift with upper index
    h = A**2 * sp.exp(2 * zeta)
    hm = sp.diag(h, h, h)
    R3 = einstein(hm, [x, y, z])[1]
    diag = [(sp.diff(h, t) / 2 - shift * sp.diff(h, x) / 2) / h - (sp.diff(shift, x) if i == 0 else 0) for i in range(3)]
    K = sum(diag)
    s2 = sum(d**2 for d in diag) - K**2 / 3
    K0 = 3 * sp.diff(A, t) / A
    F0, F1, F2 = sp.symbols("F0 F1 F2")
    dK = sp.series(K - K0, e, 0, 3).removeO()
    L = sp.exp(3 * zeta) * (R3 + s2 + F0 + F1 * dK + F2 * dK**2 / 2)
    L2 = sp.expand(sp.series(L, e, 0, 3).removeO()).coeff(e, 2)
    av = sp.integrate(sp.expand(L2.doit()), (x, 0, 2 * sp.pi / k)) * k / (2 * sp.pi)
    Zd, Zs, ns, Hs = sp.symbols("Zd Zs ns Hs")
    # bring terms Z Z' to Z^2 by parts, using the background equation F1' = F0 - 3 H F1
    av = sp.expand(sp.expand(av.doit()).subs(sp.diff(Z, t), Zd).subs(sp.diff(A, t), Hs * A).subs({Z: Zs, n: ns}))
    mix = av.coeff(Zd, 1).coeff(Zs, 1).coeff(ns, 0)
    m1 = mix / F1
    need(zero(sp.diff(m1, F1)) and zero(m1 - sp.Rational(9, 2)), "C: only the term F'(K) Z Z' needs integration by parts")
    byparts = -m1 / 2 * ((F0 - 3 * Hs * F1) + 3 * Hs * F1) * Zs**2           # d/dt of (a^3 F1)/a^3
    av = sp.expand(av - mix * Zd * Zs + byparts)
    ns_ = sp.solve(sp.diff(av, ns), ns)[0]
    red = sp.simplify(av.subs(ns, ns_))
    want = (6 * F2 / (sp.Rational(4, 3) + F2) * Zd**2 + 2 * k**2 / A**2 * Zs**2) / 2
    need(sp.simplify(red - want) == 0, "C: dust-like clock: L2 = 6F''/(4/3 + F'') (dZ/dt)^2 + 2 (grad Z)^2, any F")
    U = sp.symbols("U")
    kin = sp.simplify((6 * F2 / (sp.Rational(4, 3) + F2)).subs(F2, -sp.Rational(4, 3) / sp.cos(U)))
    need(zero(kin - 6 / (1 - sp.cos(U))), "C: with the wall's F, kinetic 6/(1 - cos u) > 0, so speed^2 = -(2/3) sin^2(w phi)")


# ---------------------------------------------------------------- D: continuations of the same data
def interior(Q, Ec, mu, phases, wall=True, h=2e-3):
    """Homogeneous interior from the K = 0 slice of Reissner-Nordstrom (M = 1), clock phi as time.
    Returns rows (phase, t, ln a, ln r, s, affine length of light rays along z, constraint error) at the given phases."""
    w = np.sqrt(2 / (3 * Ec))
    r = (3 + np.sqrt(9 - 8 * Q * Q)) / 4
    a2 = 2 / r - 1 - Q * Q / r**2
    Y = np.array([.5 * np.log(a2), np.log(r), 0., 0., np.sqrt((2 / r**2 - 2 * Q * Q / r**4 - 2 * mu / (a2 * r * r)) / 6)])
    E = (lambda p: Ec * np.sin(w * p)**2) if wall else (lambda p: 2 / 3 * p * p)
    kk = (lambda p: -np.sin(2 * w * p) / (2 * w)) if wall else (lambda p: -p)

    def f(Y, p):
        y, lr, _, _, s = Y
        m, i2 = mu * np.exp(-2 * y - 2 * lr), np.exp(-2 * lr)
        K, rate = kk(p), i2 + 3 * s * s + E(p)
        return np.array([K / 3 + 2 * s, K / 3 - s, 1., np.exp(y), -K * s + (i2 - 2 * Q * Q * i2 * i2 + m) / 3]) / rate, rate

    p, out = 0., []
    for ph in phases:
        end = ph * np.pi / w
        while p < end * (1 - 1e-15):
            k1, rate = f(Y, p)
            d = min(h * min(1 / w, np.sqrt(rate)), end - p)
            k2 = f(Y + d / 2 * k1, p + d / 2)[0]
            k3 = f(Y + d / 2 * k2, p + d / 2)[0]
            Y, p = Y + d / 6 * (k1 + 2 * k2 + 2 * k3 + f(Y + d * k3, p + d)[0]), p + d
            if Y[0] < -12 and not wall:
                break
        y, lr, T, lam, s = Y
        i2, m = np.exp(-2 * lr), mu * np.exp(-2 * y - 2 * lr)
        err = abs(6 * s * s + 2 * Q * Q * i2 * i2 + 2 * m - 2 * i2 - E(p)) / (6 * s * s + 2 * i2 + E(p))
        out.append((p * w / np.pi, T, y, lr, s, lam, err))
    return np.array(out)


def part_d():
    p = sp.symbols("phi", positive=True)
    Ec = sp.symbols("E_c", positive=True)
    w = sp.sqrt(2 / (3 * Ec))
    psi, V = p - sp.sin(2 * w * p) / (2 * w), -Ec * sp.sin(w * p)**4
    for n in (0, 1, 2):
        at = lambda e: sp.simplify(e.subs(p, n * sp.pi / w))
        need(at(V) == 0 and at(sp.diff(psi, p)) == 0 and at(sp.diff(V, p)) == 0 and at(sp.sin(2 * w * p)) == 0,
             "D: after %d full turns V, the stress and the clock equation vanish, so the clock may rest there" % n)
    need(sp.limit(V**3 / psi**4, p, 0) == -sp.Rational(9, 4) * Ec, "D: V = -(9 E_c/4)^(1/3) psi^(4/3) near rest: infinite second derivative")
    for Q in (.9, .5):
        rm = 1 - np.sqrt(1 - Q * Q)
        off = interior(Q, 30., 0., [50.], wall=False)[-1]
        on = interior(Q, 30., 0., np.arange(1, 21) / 20)
        print("    Q=%.1f, same start: clock at rest -> a = %.0e at r=%.5f, inner horizon %.5f; clock running -> smallest r %.3f, r=%.3f after one turn"
              % (Q, np.exp(off[2]), np.exp(off[3]), rm, np.exp(on[:, 3].min()), np.exp(on[-1, 3])))
        need(abs(np.exp(off[3]) - rm) < 1e-4 and np.exp(on[:, 3].min()) > rm and on[:, 6].max() < 1e-8, "D: two continuations of the same slice, Q=%.1f" % Q)


# ---------------------------------------------------------------- E: the end of the endless interior (CLOCK_WALL.md section 4)
def five_dimensions(J, Ec, phases, h=4e-3):
    """Equal spins in five dimensions, equations of verify_clock_spin.py; affine length of light rays along z without spin."""
    A, c = J / 4, np.sqrt(3 / (4 * Ec))
    y2 = (2 + np.sqrt(4 - 6 * A**2)) / 3
    r, b, q = np.sqrt(y2), np.sqrt(y2 + 2 * A**2 / y2), np.sqrt(2 / y2 - 1 - 2 * A**2 / y2**2)
    Hr, Hb = -q / r, -q * (r - 2 * A**2 / r**3) / b**2
    Ha = -2 * Hr - Hb
    y = np.array([np.log(r * q / b), np.log(r), np.log(b), Ha - Hb, Hr - Ha, 0., 0.])

    def en(y, sig, w):
        return sig + w - 8 * np.exp(-2 * y[1]) + 2 * np.exp(2 * y[2] - 4 * y[1])

    def F(y):
        r, b, k = np.exp(y[1]), np.exp(y[2]), -(2 / 3) * Ec * c * np.sin(2 * c * y[5])
        p = (k - 2 * y[4] + y[3]) / 4
        q, s, w = p + y[4], p - y[3], 2 * J**2 / (r * b)**4
        db, dr = -4 * b**2 / r**4 + 4 * w, -16 / r**2 + 8 * b**2 / r**4 + 4 * w
        sig = p * p + 2 * q * q + s * s - k * k / 4
        return np.array([p, q, s, -k * y[3] - db / 2, -k * y[4] + dr / 4, en(y, sig, w) / 3 + sig + w, np.exp(y[0])]), abs(en(y, sig, w) / Ec - np.sin(c * y[5])**2)
    out = []
    for ph in phases:
        while y[5] * c / np.pi < ph:
            k1, err = F(y)
            d = h / np.sqrt(k1[5])
            k2 = F(y + d / 2 * k1)[0]
            k3 = F(y + d / 2 * k2)[0]
            y = y + d / 6 * (k1 + 2 * k2 + 2 * k3 + F(y + d * k3)[0])
        out.append((y[0], y[1], y[6], err))
    return np.array(out)


def part_e():
    a, r, s, Q, K, m, e, X, S = sp.symbols("a r s Q K mu E x S", positive=True)
    sd = -K * s + (1 / r**2 - 2 * Q**2 / r**4 + m / (a * r)**2) / 3
    ident = a * (K / 3 + 2 * s) * r**2 * s + 2 * a * r**2 * (K / 3 - s) * s + a * r**2 * sd
    need(zero(ident - a / 3 * (1 - 2 * Q**2 / r**2 + m / a**2)), "E: d(a r^2 s)/dt = (a/3)(1 - 2Q^2/r^2 + mu/a^2)")
    need(sp.discriminant(X**2 / 3 + X * S - 3 * S**2 - X**2 / 2, S) == -X**2, "E: square used in the lemma is negative")
    H = [.5, 1., 1.5, 2., 2.5]
    for q, Ec in ((.9, 30.), (.5, 30.), (.9, 300.), (.2, 300.)):
        o = interior(q, Ec, 0., H + ([3., 3.5] if q < .6 else []))
        i = next(j for j in range(len(o)) if o[j, 4] < 0 and np.exp(o[j, 3]) > 2 * q)
        bound = 6 * np.exp(o[i, 2] + 2 * o[i, 3]) * abs(o[i, 4])
        mid = abs(o[:, 0] % 1 - .5) < .1
        half = o[mid][-3:, 5]
        fine = interior(q, Ec, 0., o[:, 0], h=1e-3)[:, 5]
        step = (half[2] - half[1]) / (half[1] - half[0])
        print("    Q=%.1f E_c=%3.0f no radiation: affine length %s at phases %s; ratio of steps %.4f; rest after phase %.1f below %.3g"
              % (q, Ec, " ".join("%.4f" % v for v in o[:, 5]), " ".join("%.1f" % v for v in o[:, 0]), step, o[i, 0], bound))
        # at full turns the terms of the constraint are ~1/r^2, down to 1e-18, so it is tested in mid-bounce
        need(o[mid, 6].max() < 1e-8 and abs(fine / o[:, 5] - 1).max() < 1e-3, "E: accuracy")
        need(o[-1, 5] - o[i, 5] < bound and (q < .3 or abs(step - 1 / 3) < .01), "E: the affine length stays finite")
        w = [n for n in range(len(o)) if o[n, 0] % 1 < .01 or o[n, 0] % 1 > .99]
        R = [np.exp(o[n, 3]) for n in w]
        print("      clock stopped after n turns, mass of the remaining hole:", "  ".join(
            "n=%d %.4g%s" % (round(o[n, 0]), (2 * x * x + q * q) / (3 * x), "" if o[n, 4] < 0 else " (still shrinking)") for n, x in zip(w, R)))
        need(all(x >= q for x in R) and o[w[-1], 4] < 0, "E: at rest r >= |Q|, and it grows in the end")
        if q > .8:
            need(abs(R[-1] / (128 * Ec / 27 * R[-2]**3) - 1) < .02, "E: r at the next rest = (128/27) E_c r^3, so the mass grows as (32/3) E_c M^3")
    o = interior(.05, 1000., 0., [1., 2.])
    need(o[0, 4] > 0 > o[1, 4], "E: for small charge the first turn may not be enough (Q=0.05, E_c=1000: two turns)")
    for q, Ec, mu in ((.9, 30., .01), (.5, 30., .01), (.9, 30., 1e-4)):
        o = interior(q, Ec, mu, np.arange(1, 9) - .0, h=4e-3)
        c0 = np.sqrt(2 * mu / (Ec + 2 * Ec / (np.sqrt(1 + 2 * Ec * q * q) - 1)))
        print("    Q=%.1f E_c=%3.0f mu=%g: affine length at phases 1 to 8: %s; smallest a r there %.3g, floor %.3g"
              % (q, Ec, mu, " ".join("%.3g" % v for v in o[:, 5]), np.exp(o[:, 2] + o[:, 3]).min(), c0))
        need(np.exp(o[:, 2] + o[:, 3]).min() > c0 and o[-1, 5] > 8 * o[0, 5] and o[:, 6].max() < 1e-6, "E: with radiation the affine length keeps growing")
    o = five_dimensions(2., 30., [.5, 1.5, 2.5, 3.5])
    print("    five dimensions, J=2, E_c=30, no radiation: affine length", " ".join("%.5f" % v for v in o[:, 2]), " ln a", " ".join("%.1f" % v for v in o[:, 0]))
    need(o[:, 3].max() < 1e-6 and np.all(np.diff(np.diff(o[:, 2])) < 0) and np.diff(o[:, 2])[-1] < .1 * np.diff(o[:, 2])[0], "E: the same happens with spin in five dimensions")


if __name__ == "__main__":
    part_a()
    part_b()
    part_c()
    part_d()
    part_e()
    print("PASS")
