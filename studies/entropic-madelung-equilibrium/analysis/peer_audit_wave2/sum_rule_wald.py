"""The horizon sum rule and the meaning of Z on a horizon (sympy, mpmath). Units G = c = 1, L = (1/16 pi)(...).

(++)   ( sqrt(B/A) Z r^4 (A/r^2)' )' = -2 sqrt(A/B) G^t_t          for ds^2 = -A dt^2 + dr^2/B + r^2 dOmega^2
sigma  = -8 pi E^{abcd} eps_ab eps_cd, E = dL/dR_abcd: the Wald entropy density, normalised to 1 in general relativity.
"""
import itertools
import sys

import mpmath as mp
import sympy as sp

RESULTS = []
r, th, k, lam = sp.symbols("r theta k lambda", positive=True)
R = sp.Rational


def check(name, ok):
    RESULTS.append(bool(ok))
    print(("PASS  " if ok else "FAIL  ") + name)


def zero(expr):
    return sp.simplify(sp.together(expr)) == 0


def einstein(metric, coords):
    """Christoffel symbols, Ricci tensor (lower) and scalar."""
    n, inv = 4, metric.inv().applyfunc(sp.simplify)
    gam = [[[sum(inv[a, d] * (sp.diff(metric[d, b], coords[c]) + sp.diff(metric[d, c], coords[b])
                              - sp.diff(metric[b, c], coords[d])) for d in range(n)) / 2
             for c in range(n)] for b in range(n)] for a in range(n)]
    ric = sp.zeros(n)
    for b in range(n):
        for c in range(b, n):
            ric[b, c] = ric[c, b] = sum(
                sp.diff(gam[a][b][c], coords[a]) - sp.diff(gam[a][b][a], coords[c])
                + sum(gam[a][a][d] * gam[d][b][c] - gam[a][c][d] * gam[d][b][a] for d in range(n)) for a in range(n))
    return inv, gam, ric


def nabla2(gam, scalar, coords):
    return sp.Matrix(4, 4, lambda b, c: sp.diff(scalar, coords[b], coords[c])
                     - sum(gam[d][b][c] * sp.diff(scalar, coords[d]) for d in range(4)))


# ------------------------------------------------------------------------------ 1 the identity from the field equations
def field_equations():
    print("[1] First principles: every theory F(phi, R) R-type, L = F R + (radial scalar terms) - V")
    t, ph, eps = sp.symbols("t phi epsilon")
    fa, fb, ff, tw = (sp.Function(q)(r) for q in ("A", "B", "F", "a"))
    ang = sp.Function("S")(th)
    coords = (t, r, th, ph)
    shift = eps * r**2 * sp.sin(th) ** 2 * tw * ang                 # twist field A_t = a(r) S(theta)
    metric = sp.Matrix([[-fa, 0, 0, shift], [0, 1 / fb, 0, 0], [0, 0, r**2, 0], [shift, 0, 0, r**2 * sp.sin(th) ** 2]])
    # inverse to first order in eps
    flat = sp.diag(-1 / fa, fb, 1 / r**2, 1 / (r**2 * sp.sin(th) ** 2))
    first = metric.applyfunc(lambda q: sp.diff(q, eps))
    inv = flat - eps * flat * first * flat
    cut = lambda q: sp.expand(q).coeff(eps, 0) + eps * sp.expand(q).coeff(eps, 1)
    gam = [[[cut(sum(inv[a, d] * (sp.diff(metric[d, b], coords[c]) + sp.diff(metric[d, c], coords[b])
                                  - sp.diff(metric[b, c], coords[d])) for d in range(4)) / 2)
             for c in range(4)] for b in range(4)] for a in range(4)]

    def ricci(b, c):
        return cut(sum(sp.diff(gam[a][b][c], coords[a]) - sp.diff(gam[a][b][a], coords[c])
                       + sum(gam[a][a][d] * gam[d][b][c] - gam[a][c][d] * gam[d][b][a] for d in range(4))
                       for a in range(4)))

    hess = lambda b, c: cut(sp.diff(ff, coords[b], coords[c]) - gam[1][b][c] * sp.diff(ff, r))
    zeroth = lambda q: sp.expand(q).coeff(eps, 0)
    # E_ab = F R_ab - nabla_a nabla_b F + g_ab (common scalar) - (radial stress); tt and theta-theta share the rest
    mixed = lambda b: sp.simplify(flat[b, b] * (ff * zeroth(ricci(b, b)) - zeroth(hess(b, b))))
    gap = mixed(2) - mixed(0)
    root = sp.sqrt(fb / fa)
    lhs = sp.diff(root * ff * r**4 * sp.diff(fa / r**2, r), r) + 2 * ff / root
    check("1a  off shell, (sqrt(B/A) F r^4 (A/r^2)')' + 2 sqrt(A/B) F = 2 r^2 sqrt(A/B) (E^theta_theta - E^t_t): (++) with "
          "Z = F, G^t_t = F is the difference of two background field equations",
          zero(lhs - 2 * r**2 / root * gap))
    # static twist equation: E_t phi at first order, with the angular equation used for the common scalar
    e_tp = sp.expand(ff * ricci(0, 3) - hess(0, 3)).coeff(eps, 1)
    common = -mixed(2)                                              # E^theta_theta = 0 fixes the coefficient of g_ab
    twist = e_tp + common * first[0, 3]
    s, c = sp.sin(th), sp.cos(th)
    ode = {sp.diff(ang, th, 2): -3 * c / s * sp.diff(ang, th) - lam * ang}   # d_x((1-x^2)^2 d_x S) = -lam (1-x^2) S
    target = -s**2 * ang / (2 * r**2) * root * fa * (sp.diff(root * ff * r**4 * sp.diff(tw, r), r)
                                                    - lam * ff * r**2 / (root * fa) * tw)
    check("1b  static twist modes: (sqrt(B/A) Z r^4 a')' = lambda r^2 F a/sqrt(AB), so the action is of the form (+) with "
          "Z = F and G^ab = F g^ab, for every angular eigenvalue lambda",
          zero(twist.subs(ode) - target))
    check("1c  the relabelling field S = 1/sin^2 has lambda = -2",
          zero(sp.diff(1 / s**2, th, 2) + 3 * c / s * sp.diff(1 / s**2, th) - 2 / s**2))


def boundary_terms():
    print("\n[2] Boundary terms, extremal limits, de Sitter side")
    x, al, b0, a1, b1, z0, z1, rh = sp.symbols("x alpha b a1 b1 Z0 Z1 r_H", positive=True)
    for power, label in ((1, "simple"), (2, "double"), (3, "triple")):
        a_ = al * x**power * (1 + a1 * x)
        b_ = b0 * x**power * (1 + b1 * x)
        bracket = sp.sqrt(sp.simplify(b_ / a_)) * (z0 + z1 * x) * (rh + x) ** 4 * sp.diff(a_ / (rh + x) ** 2, x)
        value = sp.simplify(sp.limit(bracket, x, 0))
        want = 2 * (sp.sqrt(al * b0) / 2) * z0 * rh**2 if power == 1 else 0
        check(f"2a  {label} zero: the bracket at the horizon is {'2 kappa Z r_H^2 sign(A_prime)' if power == 1 else '0'}",
              zero(value - want))
    print("    A < 0 on (r_-, r_+): A' < 0 at r_-, > 0 at r_+. Integral of -sqrt(A/B) G^t_t = kappa_+ Z_+ r_+^2 + kappa_- Z_- r_-^2")
    print("    A > 0 on (r_+, r_c): integral of +sqrt(A/B) G^t_t = kappa_+ Z_+ r_+^2 + kappa_c Z_c r_c^2")
    print("    added:               integral over (r_-, r_c) of sqrt(A/B) G^t_t = kappa_c Z_c r_c^2 - kappa_- Z_- r_-^2")
    mp.mp.dps = 30
    m, lm = mp.mpf(2), mp.mpf("0.02")                              # logarithmic wall, beta = 1
    f = lambda q: 1 + q * q * mp.expm1(-(2 * m / q**3 + lm / 3))
    hp = lambda q: mp.exp(2 * m / q**3 + lm / 3)                   # h' = 1/W
    coeff = lambda q: hp(q) * (1 - 6 * m / q**3)                   # T' with T = r h'
    roots = [mp.findroot(f, g) for g in (1.01, 4.5, 9.5)]
    kap = [abs(mp.diff(f, q)) / 2 for q in roots]
    terms = [a * hp(q) * q * q for a, q in zip(kap, roots)]
    inside = -mp.quad(coeff, mp.linspace(roots[0], roots[1], 12))
    outside = mp.quad(coeff, mp.linspace(roots[1], roots[2], 12))
    print(f"    logarithmic wall, M = 2, Lambda = 0.02: horizons {', '.join(mp.nstr(q, 12) for q in roots)}")
    print(f"    inner integral {mp.nstr(inside, 18)} against {mp.nstr(terms[0] + terms[1], 18)}")
    print(f"    outer integral {mp.nstr(outside, 18)} against {mp.nstr(terms[1] + terms[2], 18)}")
    check("2b  both sum rules and their sum hold to 1e-20 with a cosmological constant",
          abs(inside - terms[0] - terms[1]) < 1e-20 and abs(outside - terms[1] - terms[2]) < 1e-20)


# ----------------------------------------------------------------------------------- 3 what Z is on a horizon
def partial_derivative():
    print("\n[3] Z on a regular horizon = dS/d(A/4) with the other fields on the horizon held fixed")
    fa, fb, rad, phi = (sp.Function(q)(r) for q in ("A", "B", "rho", "varphi"))
    x, y = sp.symbols("x y")
    yy, p1, p2, p3, uu = (sp.Function(q) for q in ("Y", "P1", "P2", "P3", "U"))
    at = lambda f: f(rad, phi)
    root = sp.sqrt(fb / fa)
    lag = (-at(yy) * sp.diff(root * sp.diff(fa, r), r) + sp.sqrt(fa * fb)
           * (at(p1) * sp.diff(rad, r) ** 2 + at(p2) * sp.diff(rad, r) * sp.diff(phi, r) + at(p3) * sp.diff(phi, r) ** 2)
           + at(uu) / root)

    def euler(field):
        return sum((-1) ** n * sp.diff(sp.diff(lag, sp.diff(field, r, n) if n else field), r, n) for n in range(3))

    top = sp.diff(fa, r, 2)
    e_rad = sp.expand(euler(rad).doit())
    e_a = sp.expand(euler(fa).doit())
    y_rad = sp.diff(yy(x, y), x).subs({x: rad, y: phi}).doit()
    check("3a  general two-dimensional theory Y(rho, phi) R_2 + two-derivative terms + U: A'' enters the rho equation with "
          "coefficient -sqrt(B/A) dY/drho and does not enter the A equation",
          zero(e_rad.coeff(top) + root * y_rad) and zero(sp.simplify(e_a).coeff(top)))
    # E^theta_theta - E^t_t = r-equation minus A-equation, so Z = (2/r) dY/dr at fixed phi, and S = 4 pi Y
    s_fun = sp.Function("S")
    area = sp.symbols("a4", positive=True)
    y_of = s_fun(r) / (4 * sp.pi)
    check("3b  with S = 4 pi Y: Z = (2/r) dY/dr = dS/d(pi r^2) at fixed phi",
          zero(2 / r * sp.diff(y_of, r) - sp.diff(s_fun(r), r) / sp.diff(sp.pi * r**2, r)))
    f0 = sp.Function("F")
    ent = lambda q, p: f0(p) * sp.pi * q**2
    p = sp.Function("p")(r)
    drop = sp.diff(ent(r, p), r) / (2 * sp.pi * r) - f0(p)
    check("3c  scalar-tensor and f(R): S = pi r^2 F. Z = sigma = F, while dS/d(A/4) = F + (r/2) dF_H/dr_H",
          zero(drop - r / 2 * sp.diff(f0(p), r)))
    h = sp.Function("h")
    h1 = sp.Derivative(h(x), x)
    mass = r**3 * h(1 / r**2) / 2
    kappa = (3 * mass / r**2 / sp.Symbol("hp") - 1 / r)             # f'/2 at the horizon, f = 1 - r^2 psi, h(psi) = 2M/r^3
    dm = sp.expand(sp.diff(mass, r).doit().replace(lambda e: isinstance(e, sp.Subs), lambda e: sp.Symbol("hp")))
    check("3d  Lovelock-type walls: dM = T dS with dS/d(A/4) = h'(1/r_+^2) = Z",
          zero(dm - kappa * r * sp.Symbol("hp")))


# ------------------------------------------------------------------------------------------ 4 counterexamples
def solve_check(name, func, dfunc_of_r, f, stress):
    """F R_ab - nabla nabla F + g_ab box F - g_ab f_total/2 - stress = 0 for ds^2 = -f dt^2 + dr^2/f + r^2 dOmega^2."""
    t, ph = sp.symbols("t phi")
    coords = (t, r, th, ph)
    metric = sp.diag(-f, 1 / f, r**2, r**2 * sp.sin(th) ** 2)
    inv, gam, ric = einstein(metric, coords)
    scalar = sp.simplify(sum(inv[i, i] * ric[i, i] for i in range(4)))
    big_f = dfunc_of_r
    hess = nabla2(gam, big_f, coords)
    box = sum(inv[i, i] * hess[i, i] for i in range(4))
    res = (big_f * ric - hess + metric * box - metric * func(scalar) / 2 - stress(metric)).applyfunc(sp.simplify)
    return scalar, res == sp.zeros(4)


def counterexamples():
    print("\n[4] Exact counterexamples to Z_H = dS/d(A/4)")
    a0, al, q, ell, mu = sp.symbols("a alpha q ell M", positive=True)
    # (i) vacuum f(R) = 2 a sqrt(R - alpha)
    f = R(1, 2) * (1 - al * r**2 / 6 - 2 * q / r**2)
    scalar, ok = solve_check("sqrt", lambda s: 2 * a0 * sp.sqrt(sp.simplify(s - al)), a0 * r, f, lambda g: sp.zeros(4))
    check("4a  f(R) = 2a sqrt(R - alpha), pure metric, no matter: A = B = (1 - alpha r^2/6 - 2q/r^2)/2 solves all field equations, "
          "with R = alpha + 1/r^2 and f_R = a r", ok and zero(scalar - al - 1 / r**2))
    big_f = a0 * r
    check("4b  (++) holds with Z = G^t_t = a r > 0", zero(sp.diff(big_f * r**4 * sp.diff(f / r**2, r), r) + 2 * big_f))
    entropy = sp.pi * r**2 * big_f
    ratio = sp.simplify(sp.diff(entropy, r) / (2 * sp.pi * r) / big_f)
    check(f"4c  S = pi a r^3 along the family q at fixed (a, alpha): dS/d(A/4) = ({ratio}) Z_H on both horizons", ratio == R(3, 2))
    vals = {a0: 1, al: R(1, 10), q: R(2, 1)}
    hor = sorted(sp.nroots(sp.Poly(sp.expand(2 * r**2 * f.subs(vals)), r), n=30))[-2:]
    kap = [abs(sp.diff(f, r).subs(vals).subs(r, q_)) / 2 for q_ in hor]
    lhs = sp.integrate(big_f.subs(vals), (r, hor[0], hor[1]))
    rhs = sum(k_ * big_f.subs(vals).subs(r, q_) * q_**2 for k_, q_ in zip(kap, hor))
    print(f"    a = 1, alpha = 1/10, q = 2: r_+ = {sp.N(hor[0], 15)}, r_c = {sp.N(hor[1], 15)}, kappa = {sp.N(kap[0], 12)}, "
          f"{sp.N(kap[1], 12)}")
    print(f"    integral of G^t_t = {sp.N(lhs, 18)}, kappa_+ Z_+ r_+^2 + kappa_c Z_c r_c^2 = {sp.N(rhs, 18)}")
    check("4d  sum rule between the event and cosmological horizons with Z = f_R; it fails by the factor 3/2 if Z is replaced "
          "by dS/d(A/4)", abs(lhs - rhs) < 1e-22 and hor[0] > 0)
    # (ii) conformally coupled scalar in de Sitter space (Martinez, Troncoso, Zanelli)
    f2 = (1 - mu / r) ** 2 - r**2 / ell**2
    field = sp.sqrt(R(3, 4) / sp.pi) * mu / (r - mu)
    coup = 1 - 4 * sp.pi / 3 * field**2
    lam_c = 3 / ell**2
    quartic = -2 * sp.pi * lam_c / 9

    def stress(g):
        d = sp.Matrix([0, sp.diff(field, r), 0, 0])
        kinetic = f2 * sp.diff(field, r) ** 2
        return 8 * sp.pi * (d * d.T - g * (kinetic / 2 + quartic * field**4)) - lam_c * g
    _, ok = solve_check("mtz", lambda s: coup * s, coup, f2, stress)
    check("4e  conformally coupled scalar with quartic potential: f = (1 - M/r)^2 - r^2/l^2, phi = sqrt(3/4 pi) M/(r - M) solves "
          "all field equations", ok)
    check("4f  (++) holds with Z = F = 1 - (4 pi/3) phi^2",
          zero(sp.diff(coup * r**4 * sp.diff(f2 / r**2, r), r) + 2 * coup))
    m_h = r - r**2 / ell                                           # event and cosmological horizons
    z_h = sp.simplify(coup.subs(mu, m_h))
    s_h = sp.simplify(sp.pi * r**2 * z_h)
    ds = sp.simplify(sp.diff(s_h, r) / (2 * sp.pi * r))
    kappa = sp.simplify(sp.diff(f2, r).subs(mu, m_h) / 2)
    print(f"    on the horizon: Z_H = {sp.factor(z_h)},  S = {sp.factor(s_h)},  dS/d(A/4) = {ds}")
    check("4g  first law dM = T dS holds along the family, and dS/d(A/4) = l/r differs from Z_H = l(2r - l)/r^2 unless r = l",
          zero(sp.diff(m_h, r) - kappa / (2 * sp.pi) * sp.diff(s_h, r)) and zero(ds - z_h - ell * (ell - r) / r**2))
    print("    note: here Z_+ < 0 on the event horizon (r_+ < l/2) and Z_c > 0 on the cosmological one, so this case tests the "
          "identity only; 4a has Z > 0 throughout")


# ----------------------------------------------------------------------------- 5 Wald density, topological term, Kerr
def wald_density():
    print("\n[5] Wald density sigma against Z: quadratic terms (alpha R^2 + beta Ric^2 + gamma Riem^2)/16 pi")
    al, be, ga = sp.symbols("alpha beta gamma", real=True)
    eta = sp.diag(-1, 1, 1, 1)
    low = {(0, 1): 1, (1, 0): -1}
    # Riemann from sectional values: R^{01}_{01} = K1, R^{0i} = K2, R^{1i} = K3, R^{23} = K4
    k1, k2, k3, k4 = sp.symbols("K1:5")
    sec = lambda i, j: {(0, 1): k1, (0, 2): k2, (0, 3): k2, (1, 2): k3, (1, 3): k3, (2, 3): k4}[tuple(sorted((i, j)))]

    def riem(a, b, c, d):
        if a == b or c == d or {a, b} != {c, d}:
            return 0
        return sec(a, b) * eta[a, a] * eta[b, b] * (1 if (a, b) == (c, d) else -1)

    ric = lambda a, c: sum(eta[b, b] * riem(a, b, c, b) for b in range(4))
    scal = sum(eta[a, a] * ric(a, a) for a in range(4))

    def e_tensor(a, b, c, d):                                       # 16 pi dL/dR_abcd, lower indices, right symmetries
        g2 = (eta[a, c] * eta[b, d] - eta[a, d] * eta[b, c]) / R(2)
        rg = (eta[a, c] * ric(b, d) - eta[a, d] * ric(b, c) - eta[b, c] * ric(a, d) + eta[b, d] * ric(a, c)) / R(4)
        return (1 + 2 * al * scal) * g2 + 2 * be * rg + 2 * ga * riem(a, b, c, d)

    contraction = sum(e_tensor(a, b, c, d) * low[a, b] * low[c, d] * eta[a, a] * eta[b, b] * eta[c, c] * eta[d, d]
                      for (a, b), (c, d) in itertools.product(low, low))
    sigma = sp.expand(-8 * sp.pi * contraction / (16 * sp.pi))
    want = 1 + 2 * al * scal + be * (ric(1, 1) - ric(0, 0)) + 4 * ga * k1
    check("5a  sigma = 1 + 2 alpha R + beta (Ric on the normal plane) + 4 gamma R^{01}_{01}. In general relativity "
          "-2 pi E eps eps = 1/4: the factor needed for the normalisation dS/d(A/4) is 8 pi, not 2 pi",
          sp.expand(sigma - want) == 0 and sigma.subs({al: 0, be: 0, ga: 0}) == 1)
    gb = sp.expand(sigma.subs({al: ga, be: -4 * ga}))
    # on a static horizon K2 = K3 and K4 = 1/r^2, and the intrinsic curvature is R_H = 2 K4
    check("5b  Gauss-Bonnet combination on a horizon: sigma = 1 + 2 gamma R_H, R_H = 2/r^2, but the four-dimensional term is "
          "topological and leaves Z = 1. So Z is not the Wald density in general; dS/d(A/4) = 1 agrees with Z here",
          sp.expand(gb - 1 - 4 * ga * k4) == 0
          and zero(sp.diff(sp.pi * r**2 * (1 + 4 * ga / r**2), r) / (2 * sp.pi * r) - 1))

    # Kerr: exact curvature at rational points in the coordinates (t, r, x = cos theta, phi)
    m, a = R(1), R(3, 5)
    x = sp.Symbol("x", real=True)
    big_s, big_d = r**2 + a**2 * x**2, r**2 - 2 * m * r + a**2
    g = sp.Matrix([[-(1 - 2 * m * r / big_s), 0, 0, -2 * m * a * r * (1 - x**2) / big_s],
                   [0, big_s / big_d, 0, 0], [0, 0, big_s / (1 - x**2), 0],
                   [-2 * m * a * r * (1 - x**2) / big_s, 0, 0,
                    (1 - x**2) * (r**2 + a**2 + 2 * m * a**2 * r * (1 - x**2) / big_s)]])
    cs = (None, r, x, None)
    diff = lambda q, i: sp.diff(q, cs[i]) if cs[i] is not None else sp.S(0)

    def curvature(point):
        at = lambda q: sp.nsimplify(q.subs(point)) if hasattr(q, "subs") else q
        g0 = g.applyfunc(at)
        inv = g0.inv()
        d1 = [[[at(diff(g[i, j], c)) for c in range(4)] for j in range(4)] for i in range(4)]
        d2 = [[[[at(diff(diff(g[i, j], c), d)) for d in range(4)] for c in range(4)] for j in range(4)] for i in range(4)]
        gl = [[[(d1[a_][b][c] + d1[a_][c][b] - d1[b][c][a_]) / 2 for c in range(4)] for b in range(4)] for a_ in range(4)]

        def riemann(a_, b, c, d):
            lead = (d2[a_][d][b][c] + d2[b][c][a_][d] - d2[a_][c][b][d] - d2[b][d][a_][c]) / 2
            quad = sum(inv[e, f] * (gl[e][b][c] * gl[f][a_][d] - gl[e][b][d] * gl[f][a_][c])
                       for e in range(4) for f in range(4) if inv[e, f] != 0)
            return lead + quad
        return riemann

    ok = True
    for r0, x0 in ((R(5, 2), R(1, 3)), (R(3), R(-3, 4)), (R(7, 3), R(0))):
        riemann = curvature({r: r0, x: x0})
        s0, d0 = r0**2 + a**2 * x0**2, r0**2 - 2 * m * r0 + a**2
        e0 = (r0**2 + a**2, 0, 0, a)                                # E0 sqrt(Sigma Delta); E1 = sqrt(Delta/Sigma) d_r
        value = sum(e0[i] * e0[j] * riemann(i, 1, j, 1) for i in (0, 3) for j in (0, 3)) / s0**2
        z = m / (r0 - sp.I * a * x0) ** 3
        ok &= sp.expand(value + 2 * sp.re(sp.expand_complex(z))) == 0
    check("5c  Kerr (a = 3/5, exact arithmetic at three points): R(E0, E1, E0, E1) = -2 Re M/(r - i a x)^3 on the normal plane", ok)
    rp, aa = sp.symbols("r_p a", positive=True)
    mm = (rp**2 + aa**2) / (2 * rp)
    density = sp.simplify(4 * (2 * sp.re(sp.expand_complex(mm / (rp - sp.I * aa * x) ** 3))))   # 4 gamma K1, K1 = -R_0101
    s_h = rp**2 + aa**2 * x**2
    gpp = (rp**2 + aa**2) ** 2 * (1 - x**2) / s_h                   # horizon metric: Sigma/(1-x^2) dx^2 + gpp dphi^2
    r_h = -sp.diff(gpp, x, 2) / (rp**2 + aa**2) ** 2                # sqrt(g_xx gpp) = rp^2 + a^2 is constant
    closed = 2 * (rp**2 + aa**2) * (rp**2 - 3 * aa**2 * x**2) / s_h**3
    check("5d  on the Kerr horizon sigma = 1 + 2 gamma R_H(theta) with R_H = 2 (r_+^2 + a^2)(r_+^2 - 3 a^2 cos^2)/Sigma^3, which "
          "depends on the angle and is negative at the poles for r_+^2 < 3 a^2; the integral of R_H dA is 8 pi",
          zero(density - 2 * r_h) and zero(r_h - closed)
          and zero(sp.integrate(sp.cancel(sp.together(-sp.diff(gpp, x, 2))), (x, -1, 1)) * 2 * sp.pi
                   / (rp**2 + aa**2) - 8 * sp.pi))


# ------------------------------------------------------------------------------- 6 two sum rules valid in any theory
def universal():
    print("\n[6] Sum rules for any covariant L(g, Riemann, scalars), including higher derivatives")
    al, be, ga, s = sp.symbols("alpha beta gamma s", positive=True)
    fa, fb, rad = (sp.Function(q)(r) for q in ("A", "B", "rho"))

    def reduced(a_, b_, q, kk, al=al, be=be, ga=ga, cosm=0):
        """4 pi sqrt(A/B) rho^2 L for L = (R - 2 Lambda + alpha R^2 + beta Ric^2 + gamma Riem^2)/16 pi."""
        root = sp.sqrt(b_ / a_)
        k1 = -root * sp.diff(root * sp.diff(a_, r), r) / 2
        k2 = -b_ * sp.diff(a_, r) * sp.diff(q, r) / (2 * a_ * q)
        k3 = -(b_ * sp.diff(q, r, 2) + sp.diff(b_, r) * sp.diff(q, r) / 2) / q
        k4 = (kk - b_ * sp.diff(q, r) ** 2) / q**2
        scal = 2 * (k1 + 2 * k2 + 2 * k3 + k4)
        ric2 = (k1 + 2 * k2) ** 2 + (k1 + 2 * k3) ** 2 + 2 * (k2 + k3 + k4) ** 2
        riem2 = 4 * (k1**2 + 2 * k2**2 + 2 * k3**2 + k4**2)
        return q**2 / root / 4 * (scal - 2 * cosm + al * scal**2 + be * ric2 + ga * riem2)

    lag = reduced(fa, fb, rad, k)
    moved = reduced(fa / s**4, fb, s * rad, s**2 * k)
    check("6a  the reduced action is invariant under A -> s^-4 A, rho -> s rho, k -> s^2 k (k: curvature of the spheres)",
          zero(sp.expand(moved) - sp.expand(lag)))
    print("    Noether: Theta' = -2 k dL2/dk on shell, and Theta = 2 Y sqrt(B/A) A' = +-kappa S/pi on a bifurcate horizon, S = Wald.")
    print("    So  T_+ S_+ + T_c S_c = int k dL2/dk dr (A > 0),   T_+ S_+ + T_- S_- = -int k dL2/dk dr (A < 0).")
    # Schwarzschild-de Sitter solves alpha, beta, gamma theories in four dimensions
    mu, cosm = sp.symbols("M Lambda", positive=True)
    f = 1 - 2 * mu / r - cosm * r**2 / 3
    bulk = sp.diff(reduced(f, f, r, k, cosm=cosm), k).subs(k, 1)
    primitive = sp.integrate(sp.expand(sp.simplify(bulk)), r)
    mu_h = r / 2 * (1 - cosm * r**2 / 3)
    temp = lambda sign: sign * (1 / r - cosm * r) / (4 * sp.pi)
    sig = 1 + 2 * al * 4 * cosm + be * 2 * cosm + ga * 4 * (2 * mu_h / r**3 + cosm / 3)
    boundary = temp(1) * sp.pi * r**2 * sig                         # +T S at r_+, -T S at r_c
    r1, r2 = sp.symbols("r1 r2", positive=True)
    m12 = sp.solve([mu_h.subs(r, r1) - mu, mu_h.subs(r, r2) - mu], [mu, cosm], dict=True)[0]
    total = (primitive.subs(r, r2) - primitive.subs(r, r1)) + boundary.subs(r, r2) - boundary.subs(r, r1)
    check("6b  Schwarzschild-de Sitter in the full quadratic theory, exact in r_+, r_c, alpha, beta, gamma: T_+ S_+ + T_c S_c = "
          "int k dL2/dk dr with S = pi r^2 sigma", zero(sp.simplify(total.subs(m12))))
    # the exact f(R) solution of part 4
    a0, a1, q = sp.symbols("a a1 q", positive=True)
    f = R(1, 2) * (1 - a1 * r**2 / 6 - 2 * q / r**2)
    # L2 = r^2 f(R)/4 sqrt(A/B), dR/dk = 2/r^2, so k dL2/dk = f_R/2 = a r/2
    left = sp.integrate(a0 * r / 2, r)
    t_s = sp.diff(f, r) / (4 * sp.pi) * sp.pi * r**2 * a0 * r
    check("6c  the same for f(R) = 2a sqrt(R - alpha): a(r_c^2 - r_+^2)/4 = T_+ S_+ + T_c S_c (a = 1, alpha = 1/10, q = 2, to 1e-24)",
          sum_rule_sqrt(f, left, t_s, q, a1, a0))
    # rotating: Komar-Wald identity  T_+ S_+ + T_- S_- = (Omega_- - Omega_+) J - bulk
    rp, rm, x = sp.symbols("r_p r_m x", positive=True)
    aa, mm = sp.sqrt(rp * rm), (rp + rm) / 2
    ts = 2 * (rp - rm) / 4
    om = lambda q_: aa / (q_**2 + aa**2)
    check("6d  Kerr: T_+ S_+ + T_- S_- = (Omega_- - Omega_+) J = (r_+ - r_-)/2. Rotation supplies what (++) forbids without it",
          zero(ts - (om(rm) - om(rp)) * aa * mm))
    # gamma times the Gauss-Bonnet density: S shifts by 4 pi gamma, and the bulk term must supply 4 pi gamma (T_+ + T_-)
    m_, a_, r_, x_ = sp.symbols("m a r x", positive=True)
    inner = sp.expand_complex(1 / (r_ - sp.I * a_ * x_) ** 6)
    kret = 48 * m_**2 * sp.re(inner)
    dens = sp.factor(sp.together(sp.simplify(kret) * (r_**2 + a_**2 * x_**2)))
    check_pt = {m_: 1, a_: R(3, 5)}
    lo, hi = R(1, 5), R(9, 5)                                       # horizons of Kerr with M = 1, a = 3/5
    inside = sp.integrate(sp.apart(sp.cancel(dens.subs(check_pt)), x_), (x_, -1, 1))
    number = mp.quad(sp.lambdify(r_, inside, "mpmath"), mp.linspace(lo, hi, 9))
    bulk = -number / 8                                              # -(1/16 pi) 2 pi int int Riem^2 Sigma dx dr
    temps = sum((hi - lo) / (4 * sp.pi * (q_**2 + R(9, 25))) for q_ in (lo, hi))
    print(f"    Kerr M = 1, a = 3/5: -(1/16 pi) int Riem^2 = {mp.nstr(bulk, 16)}, 4 pi (T_+ + T_-) = "
          f"{mp.nstr(mp.mpf(sp.N(4 * sp.pi * temps, 25)), 16)}")
    check("6e  Gauss-Bonnet term on Kerr: the topological shift 4 pi gamma of S on both horizons is balanced by the bulk integral",
          abs(bulk - mp.mpf(sp.N(4 * sp.pi * temps, 25))) < 1e-15)


def sum_rule_sqrt(f, left, t_s, q, a1, a0):
    vals = {a0: 1, a1: R(1, 10), q: 2}
    hor = sorted(sp.nroots(sp.Poly(sp.expand(2 * r**2 * f.subs(vals)), r), n=30))[-2:]
    integral = (left.subs(vals).subs(r, hor[1]) - left.subs(vals).subs(r, hor[0]))
    return abs(integral - t_s.subs(vals).subs(r, hor[0]) + t_s.subs(vals).subs(r, hor[1])) < 1e-24


def main():
    for part in (field_equations, boundary_terms, partial_derivative, counterexamples, wald_density, universal):
        part()
    print(f"\n{sum(RESULTS)}/{len(RESULTS)} checks passed")
    return 0 if all(RESULTS) else 1


if __name__ == "__main__":
    sys.exit(main())
