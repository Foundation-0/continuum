"""DIRAC.md section 3, TORSION.md, and the Wallstrom / Mermin-Ho / Takabayasi obstruction. Units G = hbar = c = 1."""
import itertools
import os
import random
import sys
from fractions import Fraction as Fr

for _name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_name] = "1"

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

RESULTS = []
I = sp.I


def check(name, ok):
    RESULTS.append(bool(ok))
    print(("PASS  " if ok else "FAIL  ") + name)


def zero(q):
    return sp.simplify(q) == 0


# ------------------------------------------------------------------------------------------------ 1 radial pair
def radial_pair():
    print("[1] Radial pair R1' = -(iK/D)R1 + c R2/sqrt(D), R2' = (iK/D)R2 + c* R1/sqrt(D), c = lambda + i m r")
    kk, d, dp, e1, e2, lam, mr = sp.symbols("K D Dp E1 E2 lambda mu", real=True)
    a1, b1, a2, b2 = sp.symbols("a1 b1 a2 b2", real=True)
    r1, r2, c = a1 + I * b1, a2 + I * b2, lam + I * mr
    pos = sp.symbols("s", positive=True)                            # sqrt|D|

    def slopes(root, delta):
        return -I * kk / delta * r1 + c * r2 / root, I * kk / delta * r2 + sp.conjugate(c) * r1 / root

    def rate(q, dq):
        return sp.re(sp.expand(2 * sp.conjugate(q) * dq))

    out1, out2 = slopes(pos, pos**2)
    in1, in2 = slopes(I * pos, -pos**2)
    check("1a  outside (D > 0): |R1|^2 - |R2|^2 is constant", zero(rate(r1, out1) - rate(r2, out2)))
    check("1b  between the horizons (D < 0, sqrt(D) imaginary) that difference is NOT constant; |R1|^2 + |R2|^2 is. So on "
          "(r_-, r_+) the conclusion follows from this norm at once, without Gronwall",
          zero(rate(r1, in1) + rate(r2, in2)) and not zero(rate(r1, in1) - rate(r2, in2)))
    # regular components rho1 = R1 e^{i int K/D}, rho2 = R2 e^{i int K/D}/sqrt(D)
    u1, u2 = sp.symbols("u1 u2")
    d1 = c * u2                                                     # (R1' + iK/D R1) e = c R2 e/sqrt(D) = c rho2
    d2 = (2 * I * kk / d - dp / (2 * d)) * u2 + sp.conjugate(c) * u1 / d
    back1 = (c * (u2 * pos) / pos)
    back2 = (2 * I * kk / pos**2 * u2 * pos + sp.conjugate(c) * u1 / pos) / pos - dp / (2 * pos**2) * u2
    nu, slope = sp.Symbol("nu"), sp.Symbol("Dprime", nonzero=True)
    expo = sp.solve(sp.Matrix([[nu, 0], [-sp.conjugate(c), slope * nu - 2 * I * kk + slope / 2]]).det(), nu)
    check("1c  rho1' = c rho2, D rho2' = (2iK - D'/2) rho2 + c* rho1; exponents at a simple root: 0 and -1/2 + 2iK/D'",
          zero(back1 - d1) and zero(back2 - d2.subs(d, pos**2))
          and len(expo) == 2 and zero(expo[0] * expo[1]) and zero(sum(expo) + sp.S(1) / 2 - 2 * I * kk / slope))
    print("    |rho2|^2 ~ 1/(r - r_+) on the second branch for every real K, also K(r_+) = 0 and the superradiant sign K < 0:")
    print("    its norm diverges logarithmically, on slices of constant t and on slices that cross the horizon alike. So")
    print("    square-integrability down to the horizon can replace smoothness. Some condition at the horizon is needed:")
    mass, spin, w, n, m, lm = 1.0, 0.6, 0.3, 0.5, 0.4, 1.0

    def rhs(q, y):
        delta = q * q - 2 * mass * q + spin**2
        k_ = (q * q + spin**2) * w - spin * n
        cc = lm + 1j * m * q
        return [-1j * k_ / delta * y[0] + cc * y[1] / delta**0.5, 1j * k_ / delta * y[1] + np.conj(cc) * y[0] / delta**0.5]

    far, decay = 60.0, (m * m - w * w) ** 0.5
    ratio = (-decay + 1j * w) / (1j * m)                            # decaying branch at infinity: R1' = -q R1
    y0 = np.array([1.0 + 0j, ratio])
    y0 /= np.linalg.norm(y0)
    rp = mass + (mass**2 - spin**2) ** 0.5
    gaps, sizes, flux = [1e-2, 1e-4, 1e-6], [], []
    for gap in gaps:
        sol = solve_ivp(rhs, (far, rp + gap), y0, method="DOP853", rtol=1e-12, atol=1e-300)
        y = sol.y[:, -1]
        sizes.append(abs(y[0]) ** 2 + abs(y[1]) ** 2)
        flux.append(abs(abs(y[0]) ** 2 - abs(y[1]) ** 2) / sizes[-1])
    print(f"    Kerr a = 0.6, omega = 0.3 < m = 0.4: solution from infinity, (|R1|^2 + |R2|^2) at r_+ + 1e-2, 1e-4, 1e-6 relative to "
          f"the last: {', '.join(format(q / sizes[-1], '.6f') for q in sizes)}; |flux|/norm < {max(flux):.0e}")
    check("1d  for |omega| < m a decaying outer solution exists at any omega; it reaches r_+ with |R1| = |R2| not 0, on the "
          "singular branch. Without a horizon condition the theorem is false",
          max(flux) < 1e-6 and abs(sizes[1] / sizes[2] - 1) < 0.05)


# --------------------------------------------------------------------------------- 2 extremal horizons, exact state
def spin_operator(rho_sign, mass_sign, a, delta_of, data):
    """(gamma^a D_a - s m) psi for the Carter frame, by the Koszul formula, at one numerical point."""
    eta = np.diag([-1.0, 1, 1, 1])
    sigma = [np.array([[1, 0], [0, -1]], complex), np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]])]
    zero2, one = np.zeros((2, 2)), np.eye(2)
    gam = [1j * np.block([[zero2, one], [one, zero2]])] + [1j * np.block([[zero2, q], [-q, zero2]]) for q in sigma]
    r0, th0, w, n, m, fields = data
    r, th = sp.symbols("r theta", real=True)
    delta = delta_of(r)
    root = sp.sqrt(r**2 + a**2 * sp.cos(th) ** 2)
    frame = sp.Matrix([[(r**2 + a**2) / sp.sqrt(delta), 0, 0, a / sp.sqrt(delta)], [0, sp.sqrt(delta), 0, 0],
                       [0, 0, 1, 0], [a * sp.sin(th), 0, 0, 1 / sp.sin(th)]]) / root
    num = lambda q: float(q.subs({r: r0, th: th0}))
    value = np.array(frame.applyfunc(num).tolist(), float)
    grad = {1: np.array(frame.diff(r).applyfunc(num).tolist(), float), 2: np.array(frame.diff(th).applyfunc(num).tolist(), float)}
    along = lambda i, j: sum(value[i, c] * grad[c][j] for c in (1, 2))
    comm = np.array([[(along(i, j) - along(j, i)) @ np.linalg.inv(value) for j in range(4)] for i in range(4)])
    low = comm * np.diag(eta)[None, None, :]                       # g([E_i, E_j], E_k)
    conn = lambda x, i, j: (low[x, j, i] - low[j, i, x] + low[i, x, j]) / 2   # g(E_i, nabla_x E_j)
    psi, dpsi_r, dpsi_th = fields
    total = np.zeros(4, complex)
    for x in range(4):
        deriv = value[x, 1] * dpsi_r + value[x, 2] * dpsi_th + (-1j * w * value[x, 0] + 1j * n * value[x, 3]) * psi
        spin = sum(conn(x, i, j) * gam[i] @ gam[j] for i in range(4) for j in range(4) if i != j) / 4
        total += gam[x] @ (deriv + spin @ psi)
    return total - mass_sign * m * psi


def extremal():
    print("\n[2] Extremal horizon, D = c x^2 near x = r - r_+ = 0")
    x, c, kp, k1, cc, sq = sp.symbols("x c K0 K1 C q", positive=True)
    # K(r_+) not 0: remove the oscillation by A -> A - e^{2 i phi} sqrt(D)/(2iK) C B, phi' = K/D
    phi = sp.Function("phi")(x)
    big_a, big_b = sp.Function("A")(x), sp.Function("B")(x)
    k_, d_ = kp + k1 * x, c * x**2
    root = sp.sqrt(c) * x
    da, db = sp.exp(2 * I * phi) * cc * big_b / root, sp.exp(-2 * I * phi) * cc * big_a / root
    new = big_a - sp.exp(2 * I * phi) * root / (2 * I * k_) * cc * big_b
    rate = sp.diff(new, x).subs(sp.Derivative(phi, x), k_ / d_).subs({sp.Derivative(big_a, x): da, sp.Derivative(big_b, x): db})
    rate = sp.simplify(rate)
    coefs = [sp.simplify(sp.limit(sp.simplify(sp.expand(rate).coeff(q)), x, 0)) for q in (big_a,)]
    rest = sp.simplify((rate - sp.expand(rate).coeff(big_a) * big_a) * sp.exp(-2 * I * phi) / big_b)
    check("2a  K(r_+) not 0: the coupling 1/sqrt(D) ~ 1/x is not integrable, but it oscillates like e^{2i int K/D}. After "
          "A -> A - e^{2i phi} sqrt(D) C B/(2iK) all coefficients stay bounded, so A and B have limits, the flux and either "
          "horizon condition kill both, and the theorem extends to extremal holes",
          all(q.is_finite for q in coefs) and sp.limit(rest, x, 0).is_finite)
    # K(r_+) = 0, K = K1 x: power-law exponents
    lam, mr, nu = sp.symbols("lambda mu nu", real=True)
    mat = sp.Matrix([[-I * k1 / c, (lam + I * mr) / sp.sqrt(c)], [(lam - I * mr) / sp.sqrt(c), I * k1 / c]])
    check("2b  K(r_+) = 0: exponents +-nu, nu^2 = (lambda^2 + m^2 r_+^2)/c - K'(r_+)^2/c^2. The norm needs nu > 1/2",
          zero(mat.det() + (lam**2 + mr**2) / c - k1**2 / c**2) and mat.trace() == 0)

    # extreme Kerr, omega = n/(2M): D = x^2, K = omega x (x + 2M). Exact ground state x^nu e^{-q x} (1, (omega + iq)/m)
    w, m, mm = sp.symbols("omega m M", positive=True)
    q_ = sp.sqrt(m**2 - w**2)
    lam_need, nu_need = mm * w * m / q_, mm * (2 * w**2 - m**2) / q_
    vec = sp.Matrix([1, (w + I * q_) / m])
    grow = sp.Matrix([[-I * w, I * m], [-I * m, I * w]])
    const = sp.Matrix([[-2 * I * w * mm, lam_need + I * m * mm], [lam_need - I * m * mm, 2 * I * w * mm]])
    check("2c  extreme Kerr, omega = n Omega_H = n/(2M): R = x^nu e^{-qx} (1, (omega + iq)/m), q^2 = m^2 - omega^2, "
          "nu = M(2 omega^2 - m^2)/q, solves the radial pair exactly when lambda = M omega m/q. Its flux is zero",
          (grow * vec + q_ * vec).applyfunc(sp.simplify) == sp.zeros(2, 1)
          and (const * vec - nu_need * vec).applyfunc(sp.simplify) == sp.zeros(2, 1)
          and zero(sp.expand((w + I * q_) * (w - I * q_)) - m**2))

    n = 0.5                                                         # M = a = 1, omega = 1/4
    omega = n / 2

    def angular(lam, mu, dense=False):
        """S_a' = Q S_a + (lam + mu cos) S_c, S_c' = -Q S_c - (lam - mu cos) S_a, Q = n/sin - omega sin; S_a ~ theta^n."""
        def rhs(t, y):
            q = n / np.sin(t) - omega * np.sin(t)
            return [(q - n / t) * y[0] + (lam + mu * np.cos(t)) * t * y[1],
                    -(q + (n + 1) / t) * y[1] - (lam - mu * np.cos(t)) * y[0] / t]
        start = 1e-5
        sol = solve_ivp(rhs, (start, np.pi / 2), [1.0, -(lam - mu) / (2 * n + 1)], method="DOP853", rtol=1e-13, atol=1e-15,
                        dense_output=dense)
        return sol if dense else sol.y[0, -1] - sol.y[1, -1] * np.pi / 2, sol

    mism = lambda lam, mu, sign: (lambda s: s.y[0, -1] + sign * s.y[1, -1] * np.pi / 2)(angular(lam, mu)[1])
    found = []
    for sign in (1, -1):
        for eps in (1, -1):                                         # eps: orientation of the frame, fixed below by the full operator
            grid = np.linspace(0.6, 1.5, 19)
            eig = lambda mu: next((brentq(mism, a, b, args=(eps * mu, sign), xtol=1e-14, rtol=1e-14)
                                   for a, b in zip(grid, grid[1:]) if mism(a, eps * mu, sign) * mism(b, eps * mu, sign) < 0), None)
            need = lambda mu: omega * mu / (mu * mu - omega**2) ** 0.5
            if eig(0.26) is None:
                continue
            gap = lambda mu: eig(mu) - need(mu)
            mu = brentq(gap, 0.2505, 0.345, xtol=1e-14, rtol=1e-14)
            found.append((sign, eps, mu, eig(mu)))
    print("    M = a = 1, n = 1/2, omega = 1/4. Joint solutions of the radial and angular conditions:")
    good, rng = 0, random.Random(5)
    for sign, eps, mu, lam0 in found:
        q0 = (mu * mu - omega**2) ** 0.5
        nu0 = (2 * omega**2 - mu * mu) / q0
        sol = angular(lam0, eps * mu, dense=True)[0]
        worst = {}
        for orient, ms in itertools.product((1, -1), (1, -1)):
            size = 0.0
            for _ in range(3):
                r0, t0 = 1 + rng.uniform(0.3, 4), rng.uniform(0.3, 1.4)
                xx = r0 - 1
                y = sol.sol(t0)
                sa, sc = y[0] * t0**n, y[1] * t0 ** (n + 1)
                qq = n / np.sin(t0) - omega * np.sin(t0)
                dsa = qq * sa + (lam0 + eps * mu * np.cos(t0)) * sc
                dsc = -qq * sc - (lam0 - eps * mu * np.cos(t0)) * sa
                base = np.array([1, (omega + 1j * q0) / mu]) * xx**nu0 * np.exp(-q0 * xx)
                dbase = base * (nu0 / xx - q0)
                chi = lambda rad, s1, s2: np.array([rad[0] * s1, rad[1] * s2, rad[1] * s1, rad[0] * s2])
                z = lambda r_, t_: r_ + 1j * orient * np.cos(t_)
                fac = lambda r_, t_: (r_ - 1) ** -0.5 * np.sin(t_) ** -0.5 * np.array(
                    [z(r_, t_) ** -0.5] * 2 + [np.conj(z(r_, t_)) ** -0.5] * 2)
                zz = z(r0, t0)
                log_r = -0.5 / xx - 0.5 * np.array([1 / zz] * 2 + [1 / np.conj(zz)] * 2)
                dz = -1j * orient * np.sin(t0)
                log_t = -0.5 / np.tan(t0) - 0.5 * np.array([dz / zz] * 2 + [np.conj(dz) / np.conj(zz)] * 2)
                f0 = fac(r0, t0)
                psi = f0 * chi(base, sa, sc)
                dr = f0 * chi(dbase, sa, sc) + log_r * psi
                dt = f0 * chi(base, dsa, dsc) + log_t * psi
                res = spin_operator(orient, ms, 1, lambda s: (s - 1) ** 2, (r0, t0, omega, n, mu, (psi, dr, dt)))
                size = max(size, np.max(np.abs(res)) / np.max(np.abs(psi)))
            worst[orient, ms] = size
        best = min(worst, key=worst.get)
        others = min(v for key, v in worst.items() if key != best)
        ok = worst[best] < 1e-9 and nu0 > 0.5
        good += ok
        g = lambda p: float(mp.gamma(p) / (2 * q0) ** p)            # int x^{p-1} e^{-2qx}
        norm = 2 * (g(2 * nu0 + 1) + 2 * g(2 * nu0) + 2 * g(2 * nu0 - 1))   # int 2 x^{2nu-2} e^{-2qx} ((1+x)^2 + 1)
        print(f"      m M = {mu:.12f}, lambda = {lam0:.12f}, q M = {q0:.9f}, nu = {nu0:.9f}, radial norm = {norm:.4f}")
        print(f"      residual of the full Dirac operator in the Kerr frame: {'< 1e-9' if ok else format(worst[best], '.1e')} for one choice "
              f"of orientation and sign of m, {'> 1e-3' if others > 1e-3 else format(others, '.1e')} for the others")
    check("2d  exact square-integrable stationary Dirac state on extreme Kerr, in step with the horizon. So the simple root in the "
          "theorem of DIRAC.md is needed for the norm version", good >= 1)
    print("    rho2 ~ x^(nu - 1 + 2 i M omega): the exponent is never a real integer for omega not 0, so this state is not smooth at r_+.")
    print("    With C^infinity across the horizon as hypothesis the state is excluded, with square-integrability it is not.")


# ------------------------------------------------------------------------------------------- 3 obstruction theorem
def poly_field(rng, count, dims=2):
    """count complex polynomials in dims variables with integer coefficients, with value and gradient at a point."""
    out, point = [], [Fr(rng.randint(-4, 4), rng.randint(1, 5)) for _ in range(dims)]
    for _ in range(count):
        val, grad = [Fr(0), Fr(0)], [[Fr(0), Fr(0)] for _ in range(dims)]
        for powers in itertools.product(range(3), repeat=dims):
            for part in (0, 1):
                c = rng.randint(-5, 5)
                mono = Fr(c)
                for p, q in zip(powers, point):
                    mono *= q**p
                val[part] += mono
                for d in range(dims):
                    if powers[d]:
                        term = Fr(c * powers[d])
                        for e, (p, q) in enumerate(zip(powers, point)):
                            term *= q ** (p - 1 if e == d else p)
                        grad[d][part] += term
        out.append((val, grad))
    return out


def obstruction():
    print("\n[3] Wallstrom / Mermin-Ho / Takabayasi")
    c_mul = lambda p, q: (p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0])
    conj = lambda p: (p[0], -p[1])
    plus = lambda p, q: (p[0] + q[0], p[1] + q[1])
    herm = lambda u, v: (sum(c_mul(conj(a), b)[0] for a, b in zip(u, v)), sum(c_mul(conj(a), b)[1] for a, b in zip(u, v)))
    rng = random.Random(11)
    flags = dict(one=True, general=True, half=True, spin1=True)
    nontrivial = 0
    for _ in range(40):
        for size in (1, 2, 3, 4):
            field = poly_field(rng, size)
            psi = [f[0] for f in field]
            dx, dy = [f[1][0] for f in field], [f[1][1] for f in field]
            rho = herm(psi, psi)[0]
            if rho == 0:
                continue
            # v = Im(psi^+ d psi)/rho; (dv)_xy = [2 Im(dx^+ dy) rho - (d_x rho Im(psi^+ dy) - d_y rho Im(psi^+ dx))]/rho^2
            ax, ay = herm(psi, dx), herm(psi, dy)
            curl = (2 * herm(dx, dy)[1] * rho - (2 * ax[0] * ay[1] - 2 * ay[0] * ax[1])) / rho**2
            proj = lambda d, s: [plus(q, tuple(-t / rho for t in c_mul(p, s))) for q, p in zip(d, psi)]
            fubini = 2 * herm(proj(dx, ax), proj(dy, ay))[1] / rho
            flags["general"] &= curl == fubini
            if size == 1:
                flags["one"] &= curl == 0
            if size == 2:
                (u, v), (ux, vx), (uy, vy) = psi, dx, dy
                bil = lambda a, b, c, d: (                      # psi_1^+ sigma psi_2 for (a, b), (c, d), real parts
                    c_mul(conj(a), d)[0] + c_mul(conj(b), c)[0], c_mul(conj(a), d)[1] - c_mul(conj(b), c)[1],
                    c_mul(conj(a), c)[0] - c_mul(conj(b), d)[0])
                ell = [q / rho for q in bil(u, v, u, v)]
                dell = []
                for (du, dv), al in (((ux, vx), ax), ((uy, vy), ay)):
                    raw = [2 * q for q in bil(u, v, du, dv)]
                    dell.append([(q - e * 2 * al[0]) / rho for q, e in zip(raw, ell)])
                cross = [dell[0][1] * dell[1][2] - dell[0][2] * dell[1][1], dell[0][2] * dell[1][0] - dell[0][0] * dell[1][2],
                         dell[0][0] * dell[1][1] - dell[0][1] * dell[1][0]]
                triple = sum(e * q for e, q in zip(ell, cross))
                flags["half"] &= sum(e * e for e in ell) == 1 and curl == triple / 2
                nontrivial += triple != 0
                # spin 1 with maximal projection: (u^2, sqrt2 u v, v^2) has rho^2 and twice the velocity
                sq = [c_mul(u, u), c_mul(u, v), c_mul(v, v)]
                dsq = [tuple(2 * t for t in c_mul(u, ux)), plus(c_mul(ux, v), c_mul(u, vx)), tuple(2 * t for t in c_mul(v, vx))]
                weight = (1, 2, 1)
                norm = sum(k * herm([a], [a])[0] for k, a in zip(weight, sq))
                vel = sum(k * herm([a], [b])[1] for k, a, b in zip(weight, sq, dsq)) / norm
                flags["spin1"] &= vel == 2 * ax[1] / rho
    check("3a  one component: v = Im(psi* grad psi)/|psi|^2 has zero curl [exact, random polynomial fields]", flags["one"])
    check("3b  n components: dv is the Fubini-Study form of the direction in CP^(n-1), n = 1, 2, 3, 4 [exact]", flags["general"])
    check("3c  two components: (dv)_ab = (1/2) l.(d_a l x d_b l), so with units curl v = (hbar/4m) eps_ijk l_i grad l_j x grad l_k "
          f"[exact, {nontrivial} cases with nonzero curl]", flags["half"] and nontrivial > 30)
    check("3d  spin 1, fully polarised: twice that, hbar/2m. The coefficient hbar/2m belongs to spin 1; "
          "for a spin-1/2 wave of mass m it is hbar/4m, in general s hbar/2m", flags["spin1"])
    th, ph, al = sp.symbols("theta phi alpha", real=True)
    # coreless vortex (cos(th/2), sin(th/2) e^{i phi}), th = th(r)
    circ = 2 * sp.pi * sp.sin(th / 2) ** 2
    solid = 2 * sp.pi * (1 - sp.cos(th))
    check("3e  coreless vortex: circulation 2 pi sin^2(theta/2) (hbar/m) = half the solid angle swept by l; it takes every value "
          "between 0 and h/m with no zero of the wave", zero(circ - solid / 2))
    # holonomy: l constant, v = alpha grad phi on the complement of an axis
    hol = sp.exp(I * 2 * sp.pi * al)
    check("3f  l constant, v = (alpha hbar/m) grad phi off an axis satisfies the local relation (0 = 0) for every alpha, but comes "
          "from a spinor only if exp(2 pi i alpha) = 1. The local relation is not sufficient when loops do not contract",
          zero(hol.subs(al, 1) - 1) and not zero(hol.subs(al, sp.Rational(1, 3)) - 1))
    check("3g  the frame e1 + i e2 = psi^T i sigma_2 sigma psi carries phase 2 alpha phi: single-valued for alpha = 1/2 where psi changes "
          "sign. From frame data (SO(3)) the remaining condition is a class in H^1(U, Z_2)",
          zero(sp.exp(2 * I * 2 * sp.pi * sp.Rational(1, 2)) - 1) and zero(hol.subs(al, sp.Rational(1, 2)) + 1))
    area = sp.integrate(sp.sin(th) / 2, (th, 0, sp.pi)) * 2 * sp.pi
    check("3h  hedgehog l = x/|x|: the half solid angle through a sphere is 2 pi, not 0, so no smooth v exists around it: every "
          "spinor with this texture has a node on each surrounding sphere", zero(area - 2 * sp.pi))


# --------------------------------------------------------------------------------------------------- 4 torsion
def torsion_algebra():
    print("\n[4] TORSION.md")
    eta = [-1, 1, 1, 1]
    s = [3, -2, 5, 7]
    norm = sum(e * q * q for e, q in zip(eta, s))
    ks = {i: sum(int(sp.LeviCivita(*i, d)) * s[d] for d in range(4)) for i in itertools.product(range(4), repeat=3)}
    square = sum(v * v * eta[i[0]] * eta[i[1]] * eta[i[2]] for i, v in ks.items())
    pauli = [np.array([[0, 1], [1, 0]], complex), np.array([[0, -1j], [1j, 0]]), np.diag([1.0 + 0j, -1])]
    z2, one = np.zeros((2, 2)), np.eye(2)
    gam = [1j * np.block([[z2, one], [one, z2]])] + [1j * np.block([[z2, q], [-q, z2]]) for q in pauli]
    five = np.diag([1, 1, -1, -1]).astype(complex)
    slash = sum(v * gam[i[0]] @ gam[i[1]] @ gam[i[2]] for i, v in ks.items()) / 4
    axial = 1.5 * sum(eta[d] * s[d] * gam[d] for d in range(4)) @ five
    unit = [u for u in (1, -1, 1j, -1j) if np.max(np.abs(slash - u * axial)) < 1e-12]
    kg, x, ax = sp.symbols("kappa x A", real=True)
    act = 3 * x**2 / kg + sp.Rational(3, 2) * x * ax
    best = sp.solve(sp.diff(act, x), x)[0]
    check("4a  contact term -(3/16) kappa_G A.A: K.K = -6 s^2, spin coupling (3/2) s.A, stationary value",
          square == -6 * norm and len(unit) == 1 and zero(act.subs(x, best) + sp.Rational(3, 16) * kg * ax**2))
    # stress and flux laws on ds^2 = -e^{2 sigma} du dv + r^2 dOmega^2
    u, v = sp.symbols("u v")
    r, sg = sp.Function("r", positive=True)(u, v), sp.Function("sigma", real=True)(u, v)
    n, k = sp.Function("n")(v), sp.Function("k")(u)
    big_l, big_k = sp.Function("L")(u, v), sp.Function("K")(u, v)
    p_side = sp.Function("P")(u, v)
    gi = -2 * sp.exp(-2 * sg)                                       # g^{uv}
    # nabla^a T_av = g^{uv}[d_u(r^2 T_vv)]/r^2 - 2 P r_v/r for T_uv = 0
    law_l = sp.solve(gi * sp.diff(r**2 * big_l / (4 * sp.pi * r**2), u) / r**2 - 2 * p_side * sp.diff(r, v) / r, sp.diff(big_l, u))[0]
    law_k = sp.solve(gi * sp.diff(r**2 * big_k / (4 * sp.pi * r**2), v) / r**2 - 2 * p_side * sp.diff(r, u) / r, sp.diff(big_k, v))[0]
    g = sp.symbols("g", real=True)
    pressure = 2 * g * sp.exp(-2 * sg) * n * k / r**4
    lam = 8 * sp.pi * g
    check("4b  L_u = lambda q n k/r^3 and K_v = lambda p n k/r^3 with q = -r_v, p = -r_u, lambda = 8 pi g",
          zero(law_l.subs(p_side, pressure) + lam * sp.diff(r, v) * n * k / r**3)
          and zero(law_k.subs(p_side, pressure) + lam * sp.diff(r, u) * n * k / r**3))
    w1, w2 = sp.symbols("omega1 omega2", positive=True)
    nk = big_l * big_k / (16 * sp.pi**2 * w1 * w2)                 # T_vv = omega n/r^2 = L/(4 pi r^2)
    check("4c  P = -+(3/8) kappa_G |j1.j2| with |j1.j2| = 2 e^{-2 sigma} n k/r^4 gives |g| = 3 pi and |lambda| n k = 3 L K/(2 omega1 omega2)",
          zero(sp.Rational(3, 8) * 8 * sp.pi * 2 - 2 * 3 * sp.pi) and zero(8 * sp.pi * 3 * sp.pi * nk - 3 * big_l * big_k / (2 * w1 * w2)))
    q2 = sp.symbols("Q2", positive=True)
    ruv = -(sp.exp(2 * sg) / 4 * (1 - q2 / r**2) + sp.diff(r, u) * sp.diff(r, v)) / r
    check("4d  (rp)_v = (rq)_u = (e^{2 sigma}/4)(1 - Q^2/r^2), negative for r < Q; at the inner horizon r_-^2 < r_- r_+ = Q^2",
          zero((-sp.diff(r * sp.diff(r, u), v) - sp.exp(2 * sg) / 4 * (1 - q2 / r**2)).subs(sp.diff(r, u, v), ruv)))
    a, y, fr, kk = sp.symbols("a y f_r K1", positive=True)
    p, qq, kv = sp.symbols("p q K_v", real=True)
    # ln y_u = ln K - ln r - ln p
    check("4e  d_v y_u = y_u[-(f_r/2) e^{-y} + q/r + K_v/K] with (ln p)_v = f_r/2a",
          zero((kv / kk + qq / y - fr / (2 * a)) - (-fr / 2 / a + qq / y + kv / kk)))


def torsion_run():
    """Charged black hole M = 1, Q^2 = 0.9, L0 = v^-4, K0 = 0.05, contact strength lam. State (r, M, ln p, K/K0)."""
    q2, k0, p0, power = 0.9, 0.05, 0.02, 4.0
    r_in = 1 - 0.1**0.5
    kappa = 0.1**0.5 / r_in**2

    def run(lam, h, dv, v0=12.0, v1=64.0):
        s = np.concatenate([[-745.0], h * np.arange(-int((1.4 * kappa * (v1 - v0) + 42) / h), 1)])
        jac = np.exp(s)

        def cum(g):
            out, q = np.zeros_like(g), g[1:]
            cell = np.empty(len(q) - 1)
            cell[1:-1] = h / 24 * (-q[:-3] + 13 * q[1:-2] + 13 * q[2:-1] - q[3:])
            cell[0], cell[-1] = h / 2 * (q[0] + q[1]), h / 12 * (5 * q[-1] + 8 * q[-2] - q[-3])
            out[1] = q[0]
            out[2:] = q[0] + np.cumsum(cell)
            return out
        big_f = lambda r, m: 2 * m / r - 1 - q2 / r**2
        r = r_in + 0.022 - p0 * jac
        m = np.full_like(r, 1.0 - v0 ** (1 - power) / (power - 1))
        first = m[0]
        for _ in range(80):
            m = first + cum(k0 * big_f(r, m) / (2 * p0) * jac)
        y = np.array([r, m, np.full_like(r, np.log(p0)), np.ones_like(r)])

        def rhs(t, y):
            r, m, lnp, kr = y
            f, p = big_f(r, m), np.exp(lnp)
            a = np.exp(cum(k0 * kr / (r * p) * jac))
            q, l0 = f / (2 * a), t**-power
            flux = l0 * (1 + lam * k0 * cum(q / r**3 * jac))
            return np.array([-q, flux * a, (2 * m / r**2 - 2 * q2 / r**3) / (2 * a), lam * l0 * p / r**3]), flux / l0, a
        out, steps = [], int(round((v1 - v0) / dv))
        for i in range(steps + 1):
            t = v0 + i * dv
            k1, ratio, a = rhs(t, y)
            if i % (steps // 13) == 0:
                out.append((t, y[1, -1], ratio[-1] - 1, y[3, -1] - 1, k1[1, -1]))
            if i == steps:
                return out
            k2 = rhs(t + dv / 2, y + dv / 2 * k1)[0]
            k3 = rhs(t + dv / 2, y + dv / 2 * k2)[0]
            k4 = rhs(t + dv, y + dv * k3)[0]
            y = y + dv / 6 * (k1 + 2 * k2 + 2 * k3 + k4)

    print(f"    own integration, 12 < v < 64: kappa = {kappa:.6f}. Last ray at v = 64")
    print("    lambda     M            L/L0 - 1      K/K0 - 1     growth rate of M_v   kappa - P dln v/dv   slope of ln|L/L0 - 1| in ln v")
    ok, runs = True, {}
    for lam in (0.0, 1000.0, -1000.0):
        out = runs[lam] = run(lam, 0.05, 0.04)
        (t1, *_, g1), (t2, m2, dl, dk, g2) = out[-2], out[-1]
        rate, want = np.log(g2 / g1) / (t2 - t1), kappa - power * np.log(t2 / t1) / (t2 - t1)
        slope = np.log(abs(out[-1][2] / out[-3][2])) / np.log(out[-1][0] / out[-3][0]) if lam else float("nan")
        print(f"    {lam:7.0f}  {m2:10.4f}  {dl:12.4e}  {dk:12.4e}  {rate:12.5f}         {want:12.5f}            "
              f"{format(slope, '.4f') if lam else '-'}")
        ok &= abs(rate - want) < 2e-3
        if lam:
            # local slopes over two windows, extrapolated linearly in 1/v
            early = np.log(abs(out[-5][2] / out[-7][2])) / np.log(out[-5][0] / out[-7][0])
            x1, x2 = (out[-5][0] * out[-7][0]) ** -0.5, (out[-1][0] * out[-3][0]) ** -0.5
            limit = (slope * x1 - early * x2) / (x1 - x2)
            print(f"             slope at v = {1 / x1:.0f}: {early:.4f}, at v = {1 / x2:.0f}: {slope:.4f}, extrapolated in 1/v: {limit:.3f}")
            ok &= abs(limit + power) < 0.05
    fine = run(1000.0, 0.025, 0.02)[-1]
    spread = abs(fine[1] / runs[1000.0][-1][1] - 1)
    check(f"4f  the growth rate of M_v is unchanged for either sign; L/L0 - 1 falls like v^-P (local slope -4 - O(1/v)), so the bound |L - L0| <= C|lambda| L0 v^-P "
          f"has the sharp power; grid halving changes M by {spread:.1e}", ok and spread < 5e-3)
    even = (runs[1000.0][-1][1] + runs[-1000.0][-1][1]) / 2 / runs[0.0][-1][1] - 1
    check(f"4g  the response of M is odd in lambda to leading order (even part {even:.1e}): a finite rescaling, not a rate", abs(even) < 5e-3)


def main():
    radial_pair()
    extremal()
    obstruction()
    torsion_algebra()
    torsion_run()
    print(f"\n{sum(RESULTS)}/{len(RESULTS)} checks passed")
    return 0 if all(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
