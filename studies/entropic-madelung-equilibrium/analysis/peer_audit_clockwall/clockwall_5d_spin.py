"""Five-dimensional interior with two equal spins inside the clock wall: background, floor, and all waves with j = 0.

    L = N sqrt(h) [R + sigma^2 + (3/2) K phi + E(phi)],   K = -(2/3) E',   E = Ec sin^2(c phi),  c^2 = 3/(4 Ec).

Method.  Slices are the group R x SU(2) with the constant frame X_0 = d/dz, X_1..3 of [X_a, X_b] = eps_abc X_c, and an
arbitrary 4 x 4 metric h_ij, so spin, squashing and triaxial deformation are entries of one matrix.  Waves along z are
obtained from the exact Lagrangian by second-order Taylor arithmetic; no perturbation formula is typed in by hand.
Reduced metric:  a^2 dz^2 + (r^2/4)(s1^2 + s2^2) + (b^2/4)(s3 + w dz)^2,  M = 1, J = 4 A.
"""
import contextlib
import io
import multiprocessing
import os
from concurrent.futures import ProcessPoolExecutor
from itertools import product

for _name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_name] = "1"

import numpy as np
from scipy.integrate import solve_ivp
import sympy as sp

RESULTS = []
R4 = range(4)
C = np.zeros((4, 4, 4))                                                # [X_i, X_j] = C[i, j, k] X_k
for _i, _j, _k in ((1, 2, 3), (2, 3, 1), (3, 1, 2)):
    C[_i, _j, _k], C[_j, _i, _k] = 1.0, -1.0
KILL = np.einsum("jki,mik->jm", C, C)
PAIR = [(j, k, i) for i, j, k in product(R4, R4, R4) if C[j, k, i]]


def check(name, ok):
    RESULTS.append(bool(ok))
    print(("PASS  " if ok else "FAIL  ") + name, flush=True)


# ------------------------------------------------------------------------------------------------ symbolic part
a, r, b = sp.symbols("a r b", positive=True)
w, J, ha, hr, hb, M, x, A = sp.symbols("w J h_a h_r h_b M x A")
CURV = 8 / r**2 - 2 * b**2 / r**4
SPIN = 2 * J**2 / (r * b) ** 4
KK = ha + 2 * hr + hb
SHEAR = ha**2 + 2 * hr**2 + hb**2 - KK**2 / 4
ENERGY = SHEAR + SPIN - CURV


def group_curvature(h):
    """Scalar curvature of a left-invariant metric on a unimodular group."""
    hi = h.inv()
    out = -sum(sp.Integer(int(KILL[j, m])) * hi[j, m] for j in R4 for m in R4) / 2
    for j, k, i in PAIR:
        for m, n, l in PAIR:
            out -= sp.Integer(int(C[j, k, i] * C[m, n, l])) * h[i, l] * hi[j, m] * hi[k, n] / 4
    return sp.simplify(out)


def part_background():
    X = lambda f: sp.Matrix(4, 4, f)
    g3 = b**2 / 4
    h = X(lambda i, j: {(0, 0): a**2 + g3 * w**2, (0, 3): g3 * w, (3, 0): g3 * w, (1, 1): r**2 / 4, (2, 2): r**2 / 4, (3, 3): g3}.get((i, j), 0))
    check("1a  curvature of the squashed sphere 8/r^2 - 2 b^2/r^4, independent of the frame dragging w", sp.simplify(group_curvature(h) - CURV) == 0)
    p = sp.symbols("p1:4", positive=True)
    tri = group_curvature(sp.diag(a**2, *[v / 4 for v in p]))
    want = 2 * (2 * (p[0] * p[1] + p[1] * p[2] + p[2] * p[0]) - p[0]**2 - p[1]**2 - p[2]**2) / (p[0] * p[1] * p[2])
    check("1b  three different axes: R = 2 [2(AB + BC + CA) - A^2 - B^2 - C^2]/(ABC)", sp.simplify(tri - want) == 0)
    # reduced Lagrangian built from the matrix, all velocities kept
    N, P, e, kd = sp.symbols("N P e Kd")
    v = sp.symbols("va vr vb vw")
    hd = sum((sp.diff(h, q) * u for q, u in zip((a, r, b, w), v)), sp.zeros(4))
    mix = (h.inv() * hd / 2).applyfunc(sp.simplify)
    tr = sp.simplify(mix.trace())
    sig = sp.simplify((mix * mix).trace() - tr**2 / 4)
    vol = a * r**2 * b
    lag = vol * (sig / N + N * CURV + sp.Rational(3, 2) * P * tr + N * e)
    turn = 4 * J * a / (r**2 * b**3)
    on = {v[0]: a * ha, v[1]: r * hr, v[2]: b * hb, v[3]: turn, N: 1, e: ENERGY}
    check("1c  J is the conserved momentum of w", sp.simplify(sp.diff(lag, v[3]).subs(on) - J) == 0 and sp.diff(lag, w) == 0)
    ok = sp.simplify(sp.diff(lag, N).subs(on)) == 0
    # unknown accelerations from the traceless equations; phi' from preservation of the constraint
    d = sp.symbols("da dr db")
    clock = ENERGY / 3 + SHEAR + SPIN
    flow = lambda u: sum(sp.diff(u, q) * z for q, z in ((a, a * ha), (r, r * hr), (b, b * hb), (ha, d[0]), (hr, d[1]), (hb, d[2]), (P, clock)))
    eqs = []
    for q, u in zip((a, r, b), v):
        eqs.append(sp.expand(sp.simplify((flow(sp.diff(lag, u).subs(on)) - sp.diff(lag, q).subs(on)) * q / vol)))
    sol = sp.solve([eqs[0] - eqs[2], eqs[1] - 2 * eqs[0], d[0] + 2 * d[1] + d[2] - kd], d, dict=True)[0]
    ok &= all(sp.simplify(q.subs(sol)) == 0 for q in eqs)
    check("1d  constraint and all field equations of the note; dphi/dt = E/3 + sigma^2 + 2 J^2/(r b)^4 for arbitrary K'", ok)
    check("1e  the constraint is preserved: dE/dt = -(3/2) K dphi/dt", sp.simplify(flow(ENERGY).subs(sol) + sp.Rational(3, 2) * KK * clock) == 0)
    axis = vol * (ha - KK / 4)
    check("1i  NEW exact law on the axis: (a r^2 b s_a)' = a r^2 b [2/r^2 - b^2/(2 r^4) - 2 J^2/(r b)^4]",
          sp.simplify(flow(axis).subs(sol) - vol * (2 / r**2 - b**2 / (2 * r**4) - 2 * J**2 / (r * b) ** 4)) == 0)
    r1, r2 = sp.symbols("r1 r2", positive=True)
    tri_h = X(lambda i, j: {(0, 0): a**2 + g3 * w**2, (0, 3): g3 * w, (3, 0): g3 * w, (1, 1): r1**2 / 4, (2, 2): r2**2 / 4, (3, 3): g3}.get((i, j), 0))
    torque = sp.factor(sp.simplify(a * r1 * r2 * b * sp.diff(group_curvature(tri_h), w)))
    check("1j  NEW: with unequal axes r1, r2 the spin is not conserved: dJ/dt = " + str(torque),
          sp.simplify(torque + b * w * (r1**2 - r2**2) ** 2 / (a * r1 * r2)) == 0)
    Ec, y = sp.symbols("E_c y", positive=True)
    wall = Ec * sp.sin(sp.sqrt(3 / (4 * Ec)) * y) ** 2
    check("1f  K^2 = (4/3) E (1 - E/Ec), so |K| <= sqrt(Ec/3)", sp.simplify(sp.Rational(4, 9) * sp.diff(wall, y)**2 - sp.Rational(4, 3) * wall * (1 - wall / Ec)) == 0)
    # Myers-Perry with general relativity: Lagrangian with lapse, phi eliminated, radius x as time, in log variables.
    # On the solution V/N, V N, a^2 and b^2 are rational in x, so the whole test is rational arithmetic.
    f = -(1 - 2 * M / x**2 + 2 * M * A**2 / x**4)
    size = x**2 + 2 * M * A**2 / x**2
    a2, spin_ = sp.cancel(f * x**2 / size), 4 * M * A / (x**2 * size)
    over, under = -x**3 * f, -x**3                                     # V/N and V N with N = -1/sqrt(f)
    la, lr, lb, lw = (sp.cancel(sp.diff(u, x) / (k_ * u)) for u, k_ in ((a2, 2), (x, 1), (size, 2), (sp.Integer(1), 1)))
    lw = sp.cancel(sp.diff(spin_, x))
    tr = la + 2 * lr + lb
    drag = size * lw**2 / (8 * a2)
    kin = la**2 + 2 * lr**2 + lb**2 - tr**2 + drag                     # sigma^2 - (3/4) K^2
    c0 = 8 / x**2 - 2 * size / x**4
    pot = lambda da, dr, db, own, mult: over * (kin * mult + own * drag) + under * (c0 * mult + dr + db)
    ok = sp.cancel(-over * kin + under * c0) == 0
    for speed, force in ((2 * (la - tr), pot(1, 0, 0, -2, 1)), (4 * (lr - tr), pot(0, -16 / x**2 + 8 * size / x**4, 0, 0, 2)), (2 * (lb - tr), pot(0, 0, -4 * size / x**4, 2, 1))):
        ok &= sp.cancel(sp.diff(sp.cancel(over * speed), x) - force) == 0
    mom = sp.cancel(over * size * lw / (4 * a2))
    check("1g  Myers-Perry with equal spins solves the case E = (3/4) phi^2, with conserved momentum J = 4 M A", ok and sp.cancel(mom**2 - (4 * M * A) ** 2) == 0)
    check("1h  there it has two horizons x^2 = M +- sqrt(M^2 - 2 M A^2)", sp.expand(-f * x**4 - ((x**2 - M) ** 2 - (M**2 - 2 * M * A**2))) == 0)


def part_floor():
    y, e, j = sp.symbols("y e j", positive=True)                      # y = r^2, j = |J|^(1/3), u = b^2
    u, X = sp.symbols("u X", positive=True)
    floor = (sp.sqrt(16 + 2 * e * j**2) - 4) / e
    ok = sp.simplify(e * floor**2 + 8 * floor - 2 * j**2) == 0
    ok &= sp.simplify((2 * j**6 / (y**2 * (X * y**2 / 2) ** 2) - X).subs(X, 2 * j**2 / y**2)) == 0
    check("2a  published floor: b^2 <= X r^4/2 and 2 J^2/(r b)^4 <= X give Ec r^4 + 8 r^2 >= 2 |J|^(2/3), coefficients 16, 2, 4 correct", ok)
    both = (2 * j**6 / u**2 + 2 * u) / y**2
    best = sp.cbrt(2) * j**2
    ok = sp.simplify(sp.diff(both, u).subs(u, best)) == 0 and sp.simplify(both.subs(u, best) * y**2 - 3 * sp.cbrt(2) * j**2) == 0 and sp.simplify(sp.diff(both, u, 2)).is_positive
    sharp = (sp.sqrt(16 + 3 * sp.cbrt(2) * e * j**2) - 4) / e
    check("2b  NEW: the two terms are bounded by their sum, so Ec r^4 + 8 r^2 >= 3 2^(1/3) |J|^(2/3) (3.78 instead of 2)", ok and sp.simplify(e * sharp**2 + 8 * sharp - 3 * sp.cbrt(2) * j**2) == 0)
    # state K = 0, all rates 0, E = Ec, u = best: symmetric bounce; accelerations from the traceless equations with K' = phi' (E'' = -(3/2))
    spin, curv = 2 * j**6 / (y * u) ** 2, 8 / y - 2 * u / y**2
    f_r, f_b = -2 * y * sp.diff(spin - curv, y) / 4, -2 * u * sp.diff(spin - curv, u) / 2  # force on ln r, ln b; none on ln a
    kdot = (spin - curv) / 3 + spin
    acc = sp.simplify((kdot / 4 + f_r - (2 * f_r + f_b) / 4).subs(u, best).subs(j, sp.sqrt((e * y**2 + 8 * y) / (3 * sp.cbrt(2)))))
    check("2c  NEW: this floor is sharp: with all rates zero and E = Ec it is a time-symmetric bounce, (ln r)'' = " + str(sp.factor(acc)) + " > 0", acc.is_positive)
    return sharp


def part_invariants():
    """Riemann tensor of the 5D metric from its frame, with all frame coefficients functions of t only."""
    t = sp.Symbol("t")
    fa, fr, fb, fw = (sp.Function(n)(t) for n in ("fa", "fr", "fb", "fw"))
    R5, half = range(5), sp.Rational(1, 2)
    c = [[[sp.Integer(0)] * 5 for _ in R5] for _ in R5]                # [E_i, E_j] = c_ij^k E_k; E_1 = (X0 - w X3)/a

    def put(i, j, k, v):
        c[i][j][k] += v
        c[j][i][k] -= v
    put(0, 1, 1, -fa.diff(t) / fa)
    put(0, 1, 4, -fw.diff(t) * fb / (2 * fa))
    for i, f in ((2, fr), (3, fr), (4, fb)):
        put(0, i, i, -f.diff(t) / f)
    for i, j, k, v in ((2, 3, 4, 2 * fb / fr**2), (3, 4, 2, 2 / fb), (4, 2, 3, 2 / fb), (1, 2, 3, -fw / fa), (1, 3, 2, fw / fa)):
        put(i, j, k, v)
    eta = [-1, 1, 1, 1, 1]
    low = lambda i, j, k: c[i][j][k] * eta[k]
    G = [[[half * (low(i, j, k) - low(j, k, i) + low(k, i, j)) * eta[k] for k in R5] for j in R5] for i in R5]  # D_i E_j = G_ij^k E_k
    der = lambda i, u: sp.diff(u, t) if i == 0 else 0
    d1, d2 = sp.symbols("ka kr kb", real=True), None
    names = {fa.diff(t, 2): a * (d1[0] + ha**2), fr.diff(t, 2): r * (d1[1] + hr**2), fb.diff(t, 2): b * (d1[2] + hb**2)}
    turn = 4 * J * a / (r**2 * b**3)
    wdd = turn * (ha - 2 * hr - 3 * hb)

    def value(u):
        u = u.subs({**names, fw.diff(t, 2): wdd}).subs({fa.diff(t): a * ha, fr.diff(t): r * hr, fb.diff(t): b * hb, fw.diff(t): turn})
        return u.subs({fa: a, fr: r, fb: b, fw: w})
    riem, ricci = {}, sp.zeros(5)
    for i, j in product(R5, R5):
        if i < j:
            for k, l in product(R5, R5):
                u = der(i, G[j][k][l]) - der(j, G[i][k][l]) + sum(G[j][k][m] * G[i][m][l] - G[i][k][m] * G[j][m][l] - c[i][j][m] * G[m][k][l] for m in R5)
                u = sp.expand(value(u))
                if u != 0:
                    riem[i, j, k, l] = u
                    riem[j, i, k, l] = -u
    for (i, j, k, l), u in riem.items():
        if l == i:
            ricci[j, k] += u
    s1, s2, s3 = sp.symbols("s1 s2 s3")                               # 1/r^2, b/r^2, J/(r^2 b^2)
    free = lambda u: sp.expand(sp.expand(u).subs(J, s3 * r**2 * b**2).subs(b, s2 * r**2).subs(r, 1 / sp.sqrt(s1)))
    fine = all(free(u).is_polynomial(s1, s2, s3, ha, hr, hb, *d1) and not free(u).free_symbols & {w, a, r, b} for u in riem.values())
    check("2d  every frame component of the 5D Riemann tensor is a polynomial in the rates, their derivatives, 1/r^2, b/r^2 and J/(r b)^2: bounded by Theorem 5", fine)
    # Ricci-flat on Myers-Perry: independent 5D test of the frame dragging normalisation
    f = -(1 - 2 * M / x**2 + 2 * M * A**2 / x**4)
    size = x**2 + 2 * M * A**2 / x**2
    q = sp.sqrt(f)
    rate = lambda u: -q * sp.diff(u, x)
    r_a, r_r, r_b = (rate(sp.log(z)) for z in (q * x / sp.sqrt(size), x, sp.sqrt(size)))
    sub = {ha: r_a, hr: r_r, hb: r_b, d1[0]: rate(r_a), d1[1]: rate(r_r), d1[2]: rate(r_b), J: 4 * M * A, r: x, b: sp.sqrt(size)}
    pts = [{M: 1, A: sp.Rational(3, 10), x: sp.Rational(9, 10)}, {M: 2, A: sp.Rational(1, 2), x: 1}]
    flat = all(abs(sp.N(u.subs(sub, simultaneous=True).subs(p).subs({w: 0, a: 1}), 40)) < 1e-30 for u in ricci if u != 0 for p in pts)
    check("2e  Myers-Perry is Ricci-flat in the same five-dimensional frame (40 digits)", flat)
    square = sum(riem[i, j, k, l] ** 2 * eta[i] * eta[j] * eta[k] * eta[l] for i, j, k, l in riem)
    scalar = sum(ricci[i, i] * eta[i] for i in R5)
    args = (r, b, J, ha, hr, hb, *d1)
    return sp.lambdify(args, [sp.expand(square), sp.expand(scalar)], "numpy", cse=True)


def part_estimate():
    th = sp.Symbol("theta")
    R0, spin = sp.symbols("R0 S", positive=True)
    # h = dz^2 (a^2) + R^2 (dtheta^2 + sin^2 (dvarphi - omega dz)^2): K_z-varphi from omega' alone; angular momentum fixes omega'
    drag = sp.Symbol("q")                                              # (d omega/dt)/a
    flux = sp.integrate(R0**4 * sp.sin(th) ** 3 * drag, (th, 0, sp.pi)) * 2 * sp.pi / (16 * sp.pi)
    q0 = sp.solve(flux - spin, drag)[0]
    local = sp.simplify(R0**2 * sp.sin(th) ** 2 * q0**2 / 2)
    mean = sp.simplify(sp.integrate(local * sp.sin(th), (th, 0, sp.pi)) / 2)
    check("6a  four dimensions, second order in spin: average shear energy 12 J^2/r^6", sp.simplify(mean - 12 * spin**2 / R0**6) == 0)
    check("6b  but locally it is 18 J^2 sin^2(theta)/r^6: zero on the axis. The floor argument is pointwise, so it gives nothing at the poles", sp.simplify(local - 18 * spin**2 * sp.sin(th)**2 / R0**6) == 0)
    n = sp.symbols("n1:4")
    turn = sp.Matrix([[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]])
    one = sp.Matrix([[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]])
    check("6c  two equal spins turn the 3-sphere without a fixed point; one spin (like Kerr) leaves an axis fixed", turn.det() == 1 and one.det() == 0 and len(n) == 3)


def part_theorem7():
    d, lam, S2, rc, eps, psi, n, s2, u = sp.symbols("d lambda S2 R eps psi n s2 u")
    # density with h = e^{2 psi} h0 and lapse 1 + n; averages of a scalar harmonic: <f^2> = 1, <(grad f)^2> = lam, <f lap f> = -lam
    f, g2, lap = sp.symbols("f g2 lap")
    energy, clock = S2 - rc, (d * S2 - rc) / (d - 1)
    grow = sp.exp(d * eps * psi * f)
    curved = sp.exp(-2 * eps * psi * f) * (rc - 2 * (d - 1) * eps * psi * lap - (d - 1) * (d - 2) * eps**2 * psi**2 * g2)
    dens = grow * ((1 + eps * n * f) * (curved + energy) - 2 * (1 - 1 / d) * clock)
    second = sp.expand(sp.diff(dens, eps, 2).subs(eps, 0) / 2)
    pot = second.subs(f * lap, -lam).subs(f**2, 1).subs(g2, lam)
    # shear part of a pure (psi, n) deformation: sqrt(h)/N |Sigma|^2 with N = 1 + n
    kin = sp.diff(sp.exp(d * eps * psi) * S2 / (1 + eps * n), eps, 2).subs(eps, 0) / 2
    total = sp.expand(pot + kin)
    # shift removes the longitudinal part of u Sigma, u = d psi - n: subtract (S2 - s2) u^2 of the square of the first-order shear n Sigma
    quad = sp.expand(total.subs(n, d * psi - u))
    L_ = lam + clock
    W = (d - 1) * ((3 * d - 2) * L_ - 2 * d * S2)
    # first-order shear of the undeformed velocities: h^-1 h' is unchanged, lapse gives -n Sigma; X' couples through u S after d psi is moved by parts
    want = W * psi**2 - 2 * (d - 1) * L_ * psi * u
    ok = sp.simplify(quad - want - S2 * u**2) == 0                    # the shift turns S2 u^2 into s2 u^2
    q = (d - 1) ** 2 * L_**2 / W - s2                                 # -q u^2 + u S.X' after psi is gone; then u
    eig = 1 / (1 + s2 / q)
    ok &= sp.simplify(eig - (1 - s2 * ((3 * d - 2) * L_ - 2 * d * S2) / ((d - 1) * L_**2))) == 0
    check("4a  Theorem 7 re-derived for any d: inverse kinetic eigenvalue 1 - s^2[(3d-2) Lam - 2d Sig^2]/((d-1) Lam^2)", ok)
    z = sp.Symbol("z")                                                 # z = Sig^2/Lam, between 0 and 1
    low = 1 - z * ((3 * d - 2) - 2 * d * z) / (d - 1)
    four = low.subs(d, 4)
    check("4b  d = 4: smallest possible value -1/24 at Sig^2/Lam = 5/8; negative only for 1/2 < Sig^2/Lam < 3/4, that is lambda + E/3 < Sig^2",
          sp.solve(sp.diff(four, z), z) == [sp.Rational(5, 8)] and four.subs(z, sp.Rational(5, 8)) == -sp.Rational(1, 24) and set(sp.solve(four, z)) == {sp.Rational(1, 2), sp.Rational(3, 4)})


# ------------------------------------------------------------------------------------------------ homogeneous evolution, any 4 x 4 metric
def curvature_gradient(h):
    """R and the mixed tensor h^{ik} dR/dh^{..}: returns (R, G^i_j) with G^i_j = (dR/dh_ik) h_kj."""
    hi = np.linalg.inv(h)
    up = np.einsum("jki,jm->mki", C, hi)                               # C^{m}_k^i
    t1 = np.einsum("jki,mnl,jm,kn->il", C, C, hi, hi)                  # |C|^2 = h_il t1^il
    low = np.einsum("jki,il->jkl", C, h)
    t2 = np.einsum("jkl,mni,li,kn->jm", low, low, hi, hi)
    R = -np.einsum("il,il", h, t1) / 4 - np.einsum("jm,jm", KILL, hi) / 2
    dR = -t1 / 4 + hi @ (t2 / 2 + (KILL + KILL.T) / 4) @ hi
    return R, dR @ h


def wall(Ec):
    c = np.sqrt(3 / (4 * Ec))
    return c, lambda p: Ec * np.sin(c * p) ** 2, lambda p: -2 / 3 * Ec * c * np.sin(2 * c * p)


def start(spin):
    """The slice K = 0 of the spinning black hole (M = 1): metric and mixed traceless extrinsic curvature in the frame X."""
    A_ = spin / 4
    y2 = (2 + np.sqrt(4 - 6 * A_**2)) / 3
    f = 2 / y2 - 1 - 2 * A_**2 / y2**2
    r0, b0 = np.sqrt(y2), np.sqrt(y2 + 2 * A_**2 / y2)
    a0 = np.sqrt(f) * r0 / b0
    h_r = -np.sqrt(f) / r0
    h_b = -np.sqrt(f) * (r0 - 2 * A_**2 / r0**3) / b0**2
    h0 = np.diag([a0**2, r0**2 / 4, r0**2 / 4, b0**2 / 4])
    S = np.diag([-2 * h_r - h_b, h_r, h_r, h_b])
    S[0, 3] = spin / (2 * a0 * r0**2 * b0)
    S[3, 0] = S[0, 3] * a0**2 / (b0**2 / 4)
    return h0, S


def flow_rates(h, S, phi, law):
    _, energy, rate = law
    R, G = curvature_gradient(h)
    K, sig = rate(phi), np.einsum("ij,ji", S, S)
    G = G - np.trace(G) / 4 * np.eye(4)
    return 2 * h @ S + K / 2 * h, -K * S + G, energy(phi) / 3 + sig, R, sig, K


def triaxial(task):
    """Full nonlinear homogeneous evolution with sphere axes r e^{+beta}, r e^{-beta}, b at the start."""
    spin, Ec, beta, T, cycles = task
    law = wall(Ec)
    h, S = start(spin)
    if beta:
        old = curvature_gradient(h)[0]
        h[1, 1] *= np.exp(2 * beta)
        h[2, 2] *= np.exp(-2 * beta)
        S0 = np.diag(np.diag(S))
        off = 2 * S[0, 3] * S[3, 0]
        S = S0 * np.sqrt((curvature_gradient(h)[0] - off) / (old - off)) + S - S0   # constraint at E = 0

    def rhs(_, y):
        dh, dS, dp, *_ = flow_rates(y[:16].reshape(4, 4), y[16:32].reshape(4, 4), y[32], law)
        return np.concatenate([dh.ravel(), dS.ravel(), [dp, np.sqrt(abs(y[0]))]])

    def full(_, y):
        return y[32] * law[0] / np.pi - cycles

    def small(_, y):
        return np.linalg.eigvalsh(y[:16].reshape(4, 4)[1:, 1:])[-1] - 1e-4
    full.terminal = small.terminal = True
    sol = solve_ivp(rhs, (0, T), np.concatenate([h.ravel(), S.ravel(), [0.0, 0.0]]), method="DOP853", rtol=1e-11, atol=1e-14, events=(full, small))
    hs, Ss = sol.y[:16].T.reshape(-1, 4, 4), sol.y[16:32].T.reshape(-1, 4, 4)
    axes = 2 * np.sqrt(np.linalg.eigvalsh(hs[:, 1:, 1:]))
    vol = 8 * np.sqrt(np.linalg.det(hs))
    spins = 2 * vol * np.linalg.norm(Ss[:, 0, 1:], axis=1)
    worst, clock = 0.0, []
    for h_, S_, p in zip(hs, Ss, sol.y[32]):
        _, _, dp, R, sig, _ = flow_rates(h_, S_, p, law)
        worst = max(worst, abs(sig - R - law[1](p)) / (sig + abs(R) + law[1](p)), abs(S_[1, 2] - S_[2, 1]) / np.sqrt(sig))
        clock.append(sig)
    squash = np.log(axes[:, 2] / axes[:, 0])
    return dict(t=sol.t[-1], ended=len(sol.t_events[1]) > 0, axes=axes, spins=spins, worst=worst, shear=max(clock), squash=squash, phase=sol.y[32] * law[0] / np.pi, time=sol.t, hs=hs, Ss=Ss, phi=sol.y[32])


# ------------------------------------------------------------------------------------------------ waves along z from the exact Lagrangian
class Jet:
    """m0 + eps m1 + eps^2 m2 with batches of matrices (or scalars) as coefficients."""

    def __init__(self, *c):
        self.c = [np.asarray(v, float) for v in c]

    def __add__(self, o):
        return Jet(*(p + q for p, q in zip(self.c, o.c))) if isinstance(o, Jet) else Jet(self.c[0] + o, *self.c[1:])

    def __mul__(self, o):
        return self._prod(o, np.multiply) if isinstance(o, Jet) else Jet(*(v * o for v in self.c))

    def __matmul__(self, o):
        return self._prod(o, np.matmul)

    def _prod(self, o, f):
        p, q = self.c, o.c
        return Jet(f(p[0], q[0]), f(p[0], q[1]) + f(p[1], q[0]), f(p[0], q[2]) + f(p[1], q[1]) + f(p[2], q[0]))

    def __neg__(self):
        return self * -1.0

    def __sub__(self, o):
        return self + (-o)

    def map(self, f):
        return Jet(*(f(v) for v in self.c))

    def tr(self):
        return self.map(lambda v: np.trace(v, axis1=-2, axis2=-1))

    def inv(self):
        i = np.linalg.inv(self.c[0])
        one = i @ self.c[1] @ i
        return Jet(i, -one, one @ self.c[1] @ i - i @ self.c[2] @ i)

    def power(self, n):
        x0 = self.c[0]
        u, v = self.c[1] / x0, self.c[2] / x0
        return Jet(x0**n, x0**n * n * u, x0**n * (n * v + n * (n - 1) / 2 * u * u))

    def det(self):
        d0 = np.linalg.det(self.c[0])
        i = np.linalg.inv(self.c[0])
        m, n = i @ self.c[1], i @ self.c[2]
        t = lambda z: np.trace(z, axis1=-2, axis2=-1)
        return Jet(d0, d0 * t(m), d0 * (t(n) + (t(m) ** 2 - t(m @ m)) / 2))


SHAPES = np.zeros((9, 4, 4))                                           # the last four are the directions removed by the choice of coordinates
for _n, _e in enumerate((((1, 1, 1.0), (2, 2, -1.0)), ((1, 2, 1.0),), ((1, 3, 1.0),), ((2, 3, 1.0),), ((3, 3, 1.0),), ((0, 0, 1.0),), ((0, 1, 1.0),), ((0, 2, 1.0),), ((0, 3, 1.0),))):
    for _i, _j, _v in _e:
        SHAPES[_n, _i, _j] = SHAPES[_n, _j, _i] = _v
AD = np.einsum("kil->kil", C)


def lagrangian(h0, dh0, E, clock, k, v):
    """Second-order coefficient of the exact Lagrangian, averaged over z.  v: batch x 2 (cos, sin) x 24 amplitudes:
    9 shapes, 9 shape velocities, psi, n, and the four shift components along X_0..X_3."""
    total = 0.0
    for m in range(3):
        cz, sz = np.cos(2 * np.pi * m / 3), np.sin(2 * np.pi * m / 3)
        f, df = v[:, 0] * cz + v[:, 1] * sz, k * (v[:, 1] * cz - v[:, 0] * sz)
        p, dp, pt = (np.einsum("bn,nij->bij", q, SHAPES) for q in (f[:, :9], df[:, :9], f[:, 9:18]))
        psi, dpsi, n, dn, N, dN = f[:, 18], df[:, 18], f[:, 19], df[:, 19], f[:, 20:24], df[:, 20:24]
        n4 = lambda q: q[:, None, None]
        zero, H0 = 0 * p, np.broadcast_to(h0, p.shape)
        lapse, dlapse = Jet(1 + 0 * n, n, 0 * n), Jet(0 * n, dn, 0 * n)
        conf = lambda: Jet(1 + 0 * psi, 2 * psi, 2 * psi**2)
        h = conf().map(n4) * Jet(H0, p, zero)
        hz = conf().map(n4) * Jet(zero, dp, zero) + Jet(0 * psi, 2 * dpsi, 4 * psi * dpsi).map(n4) * Jet(H0, p, zero)
        # shear: h^-1 (h' - L_N h)/2, trace removed; psi' drops out
        turn = -np.einsum("bk,kil->bil", N, C)                          # minus [N, X_i] = -N^k C_ki^l X_l + delta_i0 N'^k X_k
        turn[:, 0, :] += dN
        T = Jet(zero, turn, zero)
        lie = Jet(zero, n4(N[:, 0]) * 1.0 + zero, zero) * hz + T @ h
        lie = lie + (T @ h).map(lambda q: np.swapaxes(q, -1, -2))
        rate = conf().map(n4) * Jet(np.broadcast_to(dh0, p.shape), pt, zero) - lie
        mix = (h.inv() @ rate) * 0.5
        trace = mix.tr()
        shear = (mix @ mix).tr() - trace * trace * 0.25
        # curvature of the slice: evolution of the group metric g along z with lapse m and shift W;
        # R = R3 - tr(kap^2) - (tr kap)^2 - 2 d(tr kap)/dn, the last term moved by parts onto N sqrt(g)
        cut = lambda q: q[..., 1:, 1:]
        g, gz = h.map(cut), hz.map(cut)
        gi = g.inv()
        cross, corner = h.map(lambda q: q[..., 1:, :1]), h.map(lambda q: q[..., :1, :1])
        W = gi @ cross
        m2 = (corner - cross.map(lambda q: np.swapaxes(q, -1, -2)) @ W).map(lambda q: q[..., 0, 0])
        root = g.det().power(0.5)
        logz = (gi @ gz).tr() * 0.5
        rootz = root * logz
        ad = W.map(lambda q: -np.einsum("bc,cad->bad", q[..., 0], C[1:, 1:, 1:]))
        Lg = ad @ g
        Lg = Lg + Lg.map(lambda q: np.swapaxes(q, -1, -2))
        kap = (gi @ (gz - Lg)) * 0.5
        c3 = C[1:, 1:, 1:]
        # group curvature [tr(g)^2/2 - tr(g^2)]/det(g), the matrix form of check 1b
        trg = g.tr()
        R3 = (trg * trg * 0.5 - (g @ g).tr()) * g.det().power(-1)
        m1, mi = m2.power(0.5), m2.power(-0.5)
        geo = lapse * root * m1 * (R3 + Jet(E + 0 * n, 0 * n, 0 * n)) - lapse * root * mi * (logz * logz + (kap @ kap).tr())
        geo = geo + (dlapse * root + lapse * rootz) * rootz * mi * root.power(-1) * 2.0
        vol = root * m1
        total = total + (vol * lapse.power(-1) * shear + geo - vol * (1.5 * clock)).c[2] / 3
    return total


NV = 24
_I = np.eye(2 * NV).reshape(-1, 2, NV)
_P, _Q = np.triu_indices(2 * NV)


def forms(h0, S, E, clock, k, K):
    """Symmetric 48 x 48 matrix of the quadratic Lagrangian (index 24 x (cos, sin) + field)."""
    dh0 = 2 * h0 @ S + K / 2 * h0
    pairs = lagrangian(h0, dh0, E, clock, k, _I[_P] + _I[_Q])
    single = lagrangian(h0, dh0, E, clock, k, _I)
    out = np.zeros((2 * NV, 2 * NV))
    out[_P, _Q] = (pairs - single[_P] - single[_Q]) / 2
    out = out + out.T
    out[np.arange(2 * NV), np.arange(2 * NV)] = single
    return out


def index(fields):
    return np.array([c * NV + f for c in (0, 1) for f in fields])


VK = index(range(9, 14))                                               # velocities of the five shapes kept in the axial choice
X9, V9 = index(range(9)), index(range(9, 18))
PN, SHIFT = index((18, 19)), index(range(20, 24))
AUX = index(range(18, 24))
def batch(sectors):
    """Trial amplitudes for a quadratic form that is block diagonal in charge and invariant under translations along z."""
    ones = np.array(sorted(sum(sectors, ())))
    pairs = [(i, j) for sec in sectors for i in sec for j in sec if i < j]
    trial = np.concatenate([_I[ones], np.array([_I[i] + _I[j] for i, j in pairs]), np.array([_I[i] + _I[NV + j] for i, j in pairs])])
    return ones, *np.array(pairs).T, trial


AXIAL = batch(((4, 13, 18, 19, 20, 23), (2, 3, 11, 12, 21, 22), (0, 1, 9, 10)))            # charge 0, 1, 2; shapes 0-4 only
WHOLE = batch(((4, 5, 8, 13, 14, 17, 18, 19, 20, 23), (2, 3, 6, 7, 11, 12, 15, 16, 21, 22), (0, 1, 9, 10)))
NOSHIFT = batch(((4, 5, 8, 13, 14, 17, 18, 19), (2, 3, 6, 7, 11, 12, 15, 16), (0, 1, 9, 10)))


def reduced_forms(h0, S, E, clock, k, K, parts=AXIAL):
    """As `forms`, restricted to a list of fields (tested against `forms`)."""
    ones, left, right, trial = parts
    val = lagrangian(h0, 2 * h0 @ S + K / 2 * h0, E, clock, k, trial)
    one = np.zeros(NV)
    one[ones] = val[:len(ones)]
    same, cross = val[len(ones):].reshape(2, -1)
    even, odd = np.diag(one), np.zeros((NV, NV))
    even[left, right] = even[right, left] = (same - one[left] - one[right]) / 2
    odd[left, right] = (cross - one[left] - one[right]) / 2
    odd[right, left] = -odd[left, right]
    return np.block([[even, odd], [-odd, even]])


def kinetic(F):
    A, B, U = F[np.ix_(VK, VK)], F[np.ix_(VK, AUX)], F[np.ix_(AUX, AUX)]
    return A - B @ np.linalg.solve(U, B.T)


def transverse_gram(h0, k):
    """Quadratic form 2 |transverse trace-free part of h^-1 q / 2|^2 per volume on the nine shapes (cos and sin), from the shear term alone."""
    F = reduced_forms(h0, np.zeros((4, 4)), 0.0, 0.0, k, 0.0, WHOLE)
    V, N = index(range(9, 18)), index(range(20, 24))
    vn, nn = F[np.ix_(V, N)], F[np.ix_(N, N)]
    return (F[np.ix_(V, V)] - vn @ np.linalg.pinv(nn, rcond=1e-11, hermitian=True) @ vn.T) * 2 / np.sqrt(np.linalg.det(h0))


def slice_metric(a_, r_, b_, w_):
    g3 = b_**2 / 4
    h = np.diag([a_**2 + g3 * w_**2, r_**2 / 4, r_**2 / 4, g3])
    h[0, 3] = h[3, 0] = g3 * w_
    return h


def extrinsic(a_, r_, b_, w_, rates, spin):
    """Mixed traceless extrinsic curvature S^i_j in the frame X."""
    e = np.array([[1 / a_, 0, 0, 0], [0, 2 / r_, 0, 0], [0, 0, 2 / r_, 0], [-w_ / a_, 0, 0, 2 / b_]])  # columns E_A in the basis X
    hat = np.diag([rates[0], rates[1], rates[1], rates[2]]) - (rates[0] + 2 * rates[1] + rates[2]) / 4 * np.eye(4)
    hat[0, 3] = hat[3, 0] = spin / (r_ * b_) ** 2
    return e @ hat @ np.linalg.inv(e)


def kinetic_scan(seed):
    """Brute-force kinetic matrix against Theorem 7 on random spinning states; signs of the kinetic matrix."""
    rng, worst, flips, n, low = np.random.default_rng(seed), 0.0, 0, 0, 9.0
    while n < 60:
        a_, r_, b_ = np.exp(rng.uniform(-0.7, 0.7, 3))
        w_, spin, k = rng.normal(), np.exp(rng.uniform(-3, 1.5)) * (r_ * b_) ** 2, np.exp(rng.uniform(-2, 1.5))
        rates = rng.normal(size=3) * np.exp(rng.uniform(-1, 1.5))
        h0, S = slice_metric(a_, r_, b_, w_), extrinsic(a_, r_, b_, w_, rates, spin)
        R = 8 / r_**2 - 2 * b_**2 / r_**4
        sig = np.trace(S @ S)
        E = sig - R
        if E < 0:
            continue
        clock = E / 3 + sig
        A1, A0 = (kinetic(reduced_forms(h0, z, E, clock, k, 0.0)) for z in (S, 0 * S))
        q = 2 * h0 @ S
        q = q - q[1, 1] / h0[1, 1] * h0                                # the trace does not enter the shear
        vec = np.array([(q[1, 1] - q[2, 2]) / 2, q[1, 2], q[1, 3], q[2, 3], q[3, 3], q[0, 0], q[0, 1], q[0, 2], q[0, 3]])
        gram = transverse_gram(h0, k)[:9, :9]
        s2, lam = vec @ gram @ vec, (k / a_) ** 2
        big = lam + clock
        predicted = 1 - s2 * (10 * big - 8 * sig) / (3 * big**2)
        ratio = np.linalg.det(A0) / np.linalg.det(A1)                  # cos and sin give the same factor
        worst = max(worst, abs(ratio / predicted**2 - 1) if abs(predicted) > 1e-3 else 0.0)
        negative = int((np.linalg.eigvalsh(A1) < 0).sum())
        worst = max(worst, float(negative != 2 * (predicted < 0)))
        flips, n, low = flips + (negative > 0), n + 1, min(low, predicted)
    return worst, flips, n, low


def wave_rates(h, S, phi, k, law, X, P, shift=False):
    """Zero shift, all nine shapes; psi and the lapse are eliminated.  With `shift`, also the four momentum constraints."""
    dh, dS, dp, R, sig, K = flow_rates(h, S, phi, law)
    F = reduced_forms(h, S, sig - R, dp, k, K, WHOLE if shift else NOSHIFT)
    get = lambda p, q: F[np.ix_(p, q)]
    top = np.block([[get(V9, V9), get(V9, PN)], [get(PN, V9), get(PN, PN)]])
    size = np.sqrt(np.abs(np.diag(top)))
    size[size == 0] = 1
    sol = np.linalg.solve(top / np.outer(size, size), np.vstack([P - get(V9, X9) @ X, -get(PN, X9) @ X]) / size[:, None]) / size[:, None]
    v, u = sol[:len(V9)], sol[len(V9):]
    force = get(X9, V9) @ v + get(X9, X9) @ X + get(X9, PN) @ u
    if shift:
        terms = get(SHIFT, V9) @ v, get(SHIFT, X9) @ X, get(SHIFT, PN) @ u
        return abs(sum(terms)).max() / max(abs(t).max() for t in terms)
    return (dh, dS, dp), v, force


CHARGE = {0: (4, 5, 8), 1: (2, 3, 6, 7), 2: (0, 1)}


def follow(task):
    """All ten waves with j = 0 and wave number k: every initial datum of unit size in one charge sector.  The size is the norm
    of the transverse trace-free part, a coordinate-independent number."""
    spin, Ec, k, stop, T = task
    law = wall(Ec)
    h, S = start(spin)
    dh, _, dp, R, sig, K = flow_rates(h, S, 0.0, law)
    F = reduced_forms(h, S, sig - R, dp, k, K, WHOLE)
    keep = index(range(5))
    unit = np.diag(1 / np.sqrt(np.diag(transverse_gram(h, k)[np.ix_(np.r_[0:5, 9:14], np.r_[0:5, 9:14])])))
    freq = np.sqrt((k**2) / h[0, 0] + 8 / (4 * h[1, 1]))
    X0 = np.hstack([unit, 0 * unit])
    V0 = np.hstack([0 * unit, unit * freq])
    U = -np.linalg.solve(F[np.ix_(AUX, AUX)], F[np.ix_(AUX, VK)] @ V0 + F[np.ix_(AUX, keep)] @ X0)
    P = F[np.ix_(V9, VK)] @ V0 + F[np.ix_(V9, keep)] @ X0 + F[np.ix_(V9, AUX)] @ U
    X = np.zeros((18, 20))
    X[np.r_[0:5, 9:14]] = X0
    n = X.size

    def rhs(_, y):
        (d1, d2, d3), v, p = wave_rates(y[:16].reshape(4, 4), y[16:32].reshape(4, 4), y[32], k, law, y[33:33 + n].reshape(18, 20), y[33 + n:].reshape(18, 20))
        return np.concatenate([d1.ravel(), d2.ravel(), [d3], v.ravel(), p.ravel()])

    def full(_, y):
        return y[32] * law[0] / np.pi - stop
    full.terminal = True
    y0 = np.concatenate([h.ravel(), S.ravel(), [0.0], X.ravel(), P.ravel()])
    # without a shift the coordinates drift and the elimination is nearly singular; a smaller atol lies below its rounding noise and stalls the step
    sol = solve_ivp(rhs, (0, T), y0, method="DOP853", rtol=1e-8, atol=1e-8, events=full)
    size, bad = [], 0.0
    for m, y in enumerate(sol.y.T):
        h_, S_, Xt, Pt = y[:16].reshape(4, 4), y[16:32].reshape(4, 4), y[33:33 + n].reshape(18, 20), y[33 + n:].reshape(18, 20)
        gram, row = transverse_gram(h_, k), []
        for shapes in CHARGE.values():
            at = [z + 9 * q for q in (0, 1) for z in shapes]
            cols = [z + 5 * q for q in range(4) for z in shapes if z < 5]
            sub = Xt[np.ix_(at, cols)]
            row.append(np.sqrt(np.einsum("ij,ik,kj->j", sub, gram[np.ix_(at, at)], sub).max()))
        size.append(row)
        if m % 5 == 0 or m == len(sol.t) - 1:
            bad = max(bad, wave_rates(h_, S_, y[32], k, law, Xt, Pt, True))
    size = np.array(size)
    last = sol.y[33:33 + n, -1].reshape(18, 20)                        # both circular polarisations, position and velocity data
    grow = X0[0, 0] * sol.y[5, -1] / h[1, 1]
    handed = [[(last[0, z] + q * last[0, z + 6]) / grow for z in (0, 10)] for q in (1, -1)]
    handed = [[u + 2 * S[1, 1] / freq * z, z] for u, z in handed]      # first solution: orthonormal amplitude at rest
    return dict(freq=freq, handed=handed, top=size.max(axis=0), end=size[-1], phase=sol.y[32, -1] * law[0] / np.pi, t=sol.t[-1], bad=bad, steps=len(sol.t), size=size, time=sol.t)


def stationary(run, law):
    """Independent test of a triaxial run: the exact Lagrangian itself, differentiated numerically, along the stored path."""
    def lag(h, v):
        m = np.linalg.solve(h, v) / 2
        t = np.trace(m)
        hi = np.linalg.inv(h)
        low = np.einsum("jki,il->jkl", C, h)
        R = -np.einsum("jkl,mni,jm,kn,li->", low, low, hi, hi, hi) / 4 - np.einsum("jm,jm", KILL, hi) / 2
        return np.sqrt(np.linalg.det(h)), np.trace(m @ m) - t * t / 4 + R, 1.5 * t
    worst = 0.0
    for i in np.linspace(5, len(run["time"]) - 6, 12).astype(int):
        h, S, phi = run["hs"][i], run["Ss"][i], run["phi"][i]
        dh, dS, dp, _, sig, K = flow_rates(h, S, phi, law)
        acc = 2 * dh @ S + 2 * h @ dS + K / 2 * dh + (law[2](phi + 1e-6) - law[2](phi - 1e-6)) / 4e-6 * dp * h

        def total(h_, v_, p_):
            vol, a_, b_ = lag(h_, v_)
            return vol * (a_ + b_ * p_ + law[1](p_))
        chol = np.linalg.cholesky(h)                                   # perturbations of unit size in an orthonormal frame
        for p, q in ((0, 0), (0, 3), (1, 1), (1, 2), (2, 2), (3, 3)):
            U = np.zeros((4, 4))
            U[p, q] = U[q, p] = 1.0
            U = chol @ U @ chol.T
            e, tau = 1e-4, 1e-4 / np.sqrt(sig + 1)
            force = (total(h + e * U, dh, phi) - total(h - e * U, dh, phi)) / (2 * e)
            mom = lambda x_: (total(h + x_ * dh + x_**2 / 2 * acc, dh + x_ * acc + e * U, phi + x_ * dp) - total(h + x_ * dh + x_**2 / 2 * acc, dh + x_ * acc - e * U, phi + x_ * dp)) / (2 * e)
            worst = max(worst, abs((mom(tau) - mom(-tau)) / (2 * tau) - force) / (np.sqrt(np.linalg.det(h)) * (sig + abs(law[1](phi)))))
    return worst


def circular(task):
    """Reduced background, with one charge 2 wave alone:  (V x')' + V w2 x = 0,  w2 = (k + 2 w)^2/a^2 + 16/b^2 - 8/r^2,  V = a r^2 b.
    k = None: background only.  The last entry is the affine length of light rays along z."""
    spin, Ec, k, stop, T = task[:5]
    c, energy, rate = wall(Ec)
    h, S = start(spin)
    y0 = [np.log(h[0, 0]) / 2, np.log(4 * h[1, 1]) / 2, np.log(4 * h[3, 3]) / 2, S[0, 0], S[1, 1], 0.0, 0.0]

    def omega2(y):
        return 0.0 if k is None else (k + 2 * y[6]) ** 2 * np.exp(-2 * y[0]) + 16 * np.exp(-2 * y[2]) - 8 * np.exp(-2 * y[1])
    w0 = task[5] if len(task) > 5 else np.sqrt(abs(omega2(y0)))

    def rhs(_, y):
        a_, r_, b_, sa, sr = *np.exp(y[:3]), y[3], y[4]
        K = rate(y[5])
        sb = -sa - 2 * sr
        X, B, D = 1 / r_**2, b_**2 / r_**4, (spin / (r_ * b_) ** 2) ** 2
        fr, fb = (8 * D - 16 * X + 8 * B) / 4, (8 * D - 4 * B) / 2     # -d(2 D - 8 X + 2 B)/d ln r / 4 and /d ln b / 2
        mean = (2 * fr + fb) / 4
        v = a_ * r_**2 * b_
        w2 = omega2(y)
        return [K / 4 + sa, K / 4 + sr, K / 4 + sb, -K * sa - mean, -K * sr + fr - mean, energy(y[5]) / 3 + sa**2 + 2 * sr**2 + sb**2 + 2 * D,
                4 * spin * a_ / (r_**2 * b_**3), y[8] / v, -v * w2 * y[7], y[10] / v, -v * w2 * y[9], a_]

    def full(_, y):
        return y[5] * c / np.pi - stop

    def small(_, y):
        return y[1] + 7
    full.terminal = small.terminal = True
    V0 = np.exp(y0[0] + 2 * y0[1] + y0[2])
    sol = solve_ivp(rhs, (0, T), y0 + [1.0, 0.0, 0.0, w0 * V0, 0.0], method="DOP853", rtol=1e-11 if k is None else 1e-9, atol=1e-13, events=(full, small))
    y = sol.y
    top = np.maximum(abs(y[7]), abs(y[9]))
    return dict(top=top.max(), end=top[-1], last=(y[7, -1], y[9, -1]), phase=y[5, -1] * c / np.pi, t=sol.t[-1], r=np.exp(y[1].min()), w=y[6, -1], y=y,
                time=sol.t, neg=min(omega2(q) for q in y.T))


# ------------------------------------------------------------------------------------------------ report
TABLE = [(2.0, 30.0, None, 99, 40.0, 0.664), (0.4, 1e3, None, 99, 40.0, 0.234), (0.04, 1e3, None, 99, 40.0, 0.196), (0.0, 1e3, None, 99, 10.0, 0.885)]
FAR = [(2.0, 30.0, None, 99, 1e5), (0.4, 1e3, None, 99, 1e5), (1.0, 100.0, None, 99, 1e5)]
SHAPED = [(2.0, 30.0, beta, T, cyc) for beta, T, cyc in ((0.1, 20.0, 40), (0.15, 9.0, 25), (0.2, 9.0, 25), (0.3, 9.0, 25))]
SHAPED += [(0.4, 1e3, beta, T, 60) for beta, T in ((0.05, 12.0), (0.1, 4.0), (0.2, 4.0), (0.3, 4.0))] 
SHAPED += [(0.0, 1e3, 0.0, 4.0, 60)]
PUBLIC = [(spin, ec, k, 0.95, 40.0) for spin, ec in ((2.0, 30.0), (0.4, 1e3), (0.04, 1e3)) for k in (0.0, 1.0)]
WAVES = [(2.0, 30.0, 0.1, 0.95, 2.0), (2.0, 30.0, 1.0, 0.95, 2.0), (2.0, 30.0, 2.46, 0.95, 2.0), (2.0, 30.0, 4.92, 0.95, 2.0), (0.4, 1e3, 1.0, 0.8, 2.0), (0.4, 1e3, 20.7, 0.8, 2.0)]


def run(job):
    kind, task = job
    return {"scan": kinetic_scan, "far": circular, "tri": triaxial_checked, "wave": wave_checked, "circ": tuned, "sym": quiet}[kind](task)


def triaxial_checked(task):
    out = triaxial(task)
    action = stationary(out, wall(task[1]))
    keep = {q: out[q] for q in ("t", "ended", "worst", "phase", "axes", "spins")}
    return dict(keep, action=action)


def wave_checked(task):
    out = follow(task)
    spin, ec, k, _, _ = task
    pair = [circular((spin, ec, q * k, 99, out["t"], out["freq"])) for q in (1, -1)]
    gap = max(min(abs(np.array(z["last"]) - np.array(q)).max() for q in out["handed"]) for z in pair)
    return dict(out, gap=gap)


def tuned(task):
    """Charge 2 waves with k near -2 w at late times: the first run finds the final w."""
    spin, ec, stop = task
    w_end = circular((spin, ec, None, stop, 1e4))["w"]
    runs = [(q, circular((spin, ec, -2 * w_end * q, stop, 1e4))) for q in (0.9, 0.95, 1.0, 1.05)]
    q, best = max(runs, key=lambda z: z[1]["top"])
    return dict(k=-2 * w_end * q, w=w_end, top=best["top"], end=best["end"], phase=best["phase"], neg=best["neg"])


def quiet(name):
    RESULTS.clear()
    text = io.StringIO()
    with contextlib.redirect_stdout(text):
        globals()[name]()
    return text.getvalue(), list(RESULTS)


def report_background(res, far, invariants):
    print("interiors with exact squashed symmetry, M = 1")
    print("     J     Ec     end t   smallest r   floor (note)   sharp floor   Riem^2 max    |R| max   outcome")
    ok, bound = True, True
    for (spin, ec, *_, ref), q in zip(TABLE, res):
        y = q["y"]
        c, energy, rate = wall(ec)
        r_, b_, K = np.exp(y[1]), np.exp(y[2]), rate(y[5])
        old, new = (np.sqrt((np.sqrt(16 + z * ec * spin ** (2 / 3)) - 4) / ec) for z in (2, 3 * 2 ** (1 / 3)))
        sa, sr = y[3], y[4]
        sb = -sa - 2 * sr
        D, X, B = (spin / (r_ * b_) ** 2) ** 2, 1 / r_**2, b_**2 / r_**4
        fr, fb = 2 * D - 4 * X + 2 * B, 4 * D - 2 * B
        mean = (2 * fr + fb) / 4
        kd = -np.cos(2 * c * y[5]) * (energy(y[5]) / 3 + sa**2 + 2 * sr**2 + sb**2 + 2 * D)
        hd = [kd / 4 - K * z + f for z, f in ((sa, -mean), (sr, fr - mean), (sb, fb - mean))]
        square, scalar = invariants(r_, b_, spin, sa + K / 4, sr + K / 4, sb + K / 4, *hd)
        regular = spin > 0
        print(f"  {spin:5.2f} {ec:6.0f} {q['t']:9.4f} {r_.min():11.4f} {old:13.4f} {new:13.4f} {square.max():13.4g} {abs(scalar).max():10.4g}   {'regular' if regular else 'ends'}")
        ok &= (q["t"] >= 40 and r_.min() >= new > old and abs(r_.min() / ref - 1) < 5e-3) if regular else abs(q["t"] / ref - 1) < 5e-3
        resid = abs(sa**2 + 2 * sr**2 + sb**2 + 2 * D - 8 * X + 2 * B - energy(y[5])) / (sa**2 + 2 * sr**2 + sb**2 + 2 * D + 8 * X + 2 * B)
        bound &= bool(resid.max() < 1e-6)
    check("3a  the published table of four spinning interiors is reproduced, and r stays above the sharper floor", ok)
    check("3b  the constraint holds to 1e-6 of its terms in all four runs", bound)
    turns = True
    for (spin, ec, *_), q in zip(FAR, far):
        y = q["y"]
        r_, b_ = np.exp(y[1]), np.exp(y[2])
        gain = 2 - b_**2 / (2 * r_**2) - 2 * spin**2 / (r_**2 * b_**4)   # sign of the right side of law 1i
        i = np.where((y[3] < 0) & (r_ > 3 * r_.min()))[0][0]
        turns &= bool(gain[i:].min() < 0)
        print(f"  J = {spin}, Ec = {ec:.0f}: affine length along z up to t = 10, 1e3, 1e5: " + " ".join(f"{np.interp(z, q['time'], y[11]):.4f}" for z in (10, 1e3, 1e5))
              + f"; lowest value of the bracket of law 1i times r^2 after t = {q['time'][i]:.3f}: {gain[i:].min():.3g}")
    check("3c  the four-dimensional incompleteness proof does not carry over: the right side of law 1i turns negative after entry in all three runs. Null completeness is OPEN here", turns)


def report_shaped(res):
    print("the same black hole with sphere axes r e^beta, r e^-beta, b on the first slice (exact nonlinear equations)")
    print("     J     Ec   beta    end t    J at end   smallest and largest axis at end   clock cycles   constraint   action")
    lost = {}
    for (spin, ec, beta, T, cyc), q in zip(SHAPED, res):
        axes = q["axes"]
        small = q["ended"] or axes[-1].max() < np.sqrt((np.sqrt(16 + 2 * ec * spin ** (2 / 3)) - 4) / ec)
        lost[spin, beta] = small
        print(f"  {spin:5.2f} {ec:6.0f} {beta:6.2f} {q['t']:8.3f} {q['spins'][-1]:11.3e} {axes[-1].min():12.4f} {axes[-1].max():12.4f} {q['phase'][-1]:20.2f} {q['worst']:13.0e} {q['action']:9.0e}   {'below the floor' if small else 'open when stopped'}")
    check("5a  all runs keep the energy and momentum constraints (1e-7) and make the exact action stationary (1e-3, finite differences)", all(q["worst"] < 1e-7 and q["action"] < 1e-3 for q in res))
    floor = np.sqrt((np.sqrt(16 + 2 * 30 * 2 ** (2 / 3)) - 4) / 30)
    bad = [q for (spin, _, beta, *_), q in zip(SHAPED, res) if spin and beta >= 0.3]
    check("5b  NEW: spin is not a protected charge. At beta = 0.3 more than 99.9% of J is lost and all three axes shrink far below the floor of Theorem 5 "
          f"({floor:.3f} for J = 2)", all(q["spins"][-1] < 1e-3 * q["spins"][0] and lost[z] for q, z in zip(bad, ((2.0, 0.3), (0.4, 0.3)))) and len(bad) == 2)
    late = {(spin, beta): q for (spin, _, beta, *_), q in zip(SHAPED, res)}
    check("5c  NEW: a smaller deformation only delays this. J = 2, beta = 0.1 and J = 0.4, beta = 0.05 re-expand for several cycles, lose over 99% of J, and then all axes are below the floor",
          all(lost[z] and late[z]["spins"][-1] < 1e-2 * late[z]["spins"][0] for z in ((2.0, 0.1), (0.4, 0.05))))


def report_waves(scan, public, waves, resonant):
    worst, flips, n, low = max(z[0] for z in scan), sum(z[1] for z in scan), sum(z[2] for z in scan), min(z[3] for z in scan)
    check(f"4c  brute force: on {n} random spinning states exactly one kinetic eigenvalue per scalar harmonic is non-trivial and equals Theorem 7 to 1e-8", worst < 1e-8)
    print(f"  states with a negative kinetic eigenvalue: {flips} of {n}; smallest inverse eigenvalue {low:.4f} (bound -0.0417)")
    print("one clock cycle, charge 2 waves with j = 0 (P = 2) and small k")
    for (spin, ec, k, *_), q in zip(PUBLIC, public):
        print(f"  J = {spin:4.2f}  Ec = {ec:5.0f}  k = {k:3.1f}   largest {q['top']:7.3f}   at the end {q['end']:7.3f}")
    check("4d  'never doubled' holds for j = 0 with k = 0 (three of the nine runs of the note) and k = 1; its P = 5/2 and P = 4 runs were not repeated", all(q["top"] < 2 for q in public))
    print("the same waves with k tuned to the final frame dragging, k near -2 w")
    for (spin, ec, stop), q in zip(TUNED, resonant):
        print(f"  J = {spin:4.2f}  Ec = {ec:5.0f}  k = {q['k']:8.3f}  cycles {q['phase']:5.2f}   largest {q['top']:9.3f}   at the end {q['end']:9.3f}   lowest frequency^2 {q['neg']:.3g}")
    check("4e  NEW: these grow by more than 8 and do not fade in the first cycle, with frequency^2 < 0 on the way", all(q["top"] > 8 and q["end"] > 0.3 * q["top"] and q["neg"] < 0 for q, z in zip(resonant, TUNED) if z[2] < 1))
    print("all ten j = 0 waves at once, largest size by charge 0, 1, 2 and size at the end")
    for (spin, ec, k, *_), q in zip(WAVES, waves):
        print(f"  J = {spin:4.2f}  Ec = {ec:5.0f}  k = {k:5.2f}  cycles {q['phase']:.2f}   " + " ".join(f"{z:7.3f}" for z in q["top"]) + "   " + " ".join(f"{z:7.3f}" for z in q["end"]) + f"   momentum constraint {q['bad']:.0e}   charge 2 against its own equation {q['gap']:.0e}")
    check("4f  NEW: the four linear momentum constraints stay satisfied (1e-5) and charge 2 agrees with its decoupled equation (1e-4)", all(q["bad"] < 1e-5 and q["gap"] < 1e-4 for q in waves))
    check("4g  charge 0 and 1 stay finite through the first bounce, below 10 in these runs", all(max(q["top"][:2]) < 10 for q in waves))


TUNED = [(2.0, 30.0, 0.95), (0.4, 1e3, 0.95), (0.4, 1e4, 0.95), (0.04, 1e3, 0.95), (2.0, 30.0, 1.9), (0.4, 1e3, 1.9)]


def main():
    print("background, five dimensions")
    invariants = None
    groups = [("tri", SHAPED[::-1]), ("wave", WAVES[::-1]), ("sym", ["part_background", "part_floor", "part_estimate", "part_theorem7"]),
              ("scan", list(range(5))), ("circ", TUNED), ("far", [z[:5] for z in TABLE] + FAR + PUBLIC)]
    jobs = [(kind, z) for kind, tasks in groups for z in tasks]
    with ProcessPoolExecutor(8, mp_context=multiprocessing.get_context("fork")) as pool:
        pending = [(kind, pool.submit(run, (kind, z))) for kind, z in jobs]
        got = {kind: [f.result() for q, f in pending if q == kind] for kind, _ in groups}

    def show(n):
        text, res = got["sym"][n]
        print(text, end="")
        RESULTS.extend(res)
    show(0)
    show(1)
    invariants = part_invariants()
    far = got["far"]
    report_background(far[:4], far[4:7], invariants)
    print("waves")
    show(3)
    report_waves(got["scan"], far[7:], got["wave"][::-1], got["circ"])
    print("without the exact symmetry")
    report_shaped(got["tri"][::-1])
    print("four dimensions")
    show(2)
    print(f"checks {sum(RESULTS)}/{len(RESULTS)}")
    if not all(RESULTS):
        raise RuntimeError("some checks did not hold")


if __name__ == "__main__":
    main()
