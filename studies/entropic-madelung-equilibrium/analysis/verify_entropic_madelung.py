#!/usr/bin/env python3
"""Exact checks for the entropic Madelung equilibrium analysis. SymPy + fractions.Fraction; no floating point.

Run:  python -I -B verify_entropic_madelung.py            (all sections)
      python -I -B verify_entropic_madelung.py aux cone   (some sections)
Output is deterministic. A failed check raises, in every interpreter mode (no bare assert).
A check named "control: ..." confirms that a WRONG formula is rejected.
"""
import hashlib
import sys
from fractions import Fraction as F
from itertools import product

import sympy as sp

LINES = []


def ok(name, cond):
    if cond is not True and cond is not sp.true:
        raise SystemExit("FAIL " + name)
    LINES.append("PASS " + name)


def zero(name, expr):
    e = sp.simplify(sp.expand(expr))
    if e != 0:
        raise SystemExit("FAIL %s: residual %s" % (name, e))
    LINES.append("PASS " + name)


def nonzero(name, expr):
    ok("control: " + name, bool(sp.simplify(sp.expand(expr)) != 0))


# ---------------------------------------------------------------- differential geometry
def christ(g, x):
    gi, n = g.inv(), len(x)
    return [[[sum(gi[a, d] * (sp.diff(g[d, b], x[c]) + sp.diff(g[d, c], x[b]) - sp.diff(g[b, c], x[d]))
                  for d in range(n)) / 2 for c in range(n)] for b in range(n)] for a in range(n)]


def riem_up(G, x):
    n = len(x)
    return lambda a, b, c, d: (sp.diff(G[a][b][d], x[c]) - sp.diff(G[a][b][c], x[d])
                               + sum(G[a][c][e] * G[e][b][d] - G[a][d][e] * G[e][b][c] for e in range(n)))


def ricci(G, x):
    n, R = len(x), riem_up(G, x)
    return sp.Matrix(n, n, lambda b, d: sp.together(sum(R(a, b, a, d) for a in range(n))))


def metric_equation(g, x, H, N, ell, al, be, with_D=True):
    """E_ab with delta(sqrt(-g) L) = sqrt(-g) E_ab delta g^ab, for the repaired action."""
    n, gi, G = len(x), g.inv(), christ(g, x)
    Rc = ricci(G, x)
    P = (g * H).applyfunc(sp.simplify)
    D = [[[sp.diff(P[a, b], x[c]) - sum(G[d][c][a] * P[d, b] + G[d][c][b] * P[a, d] for d in range(n))
           for b in range(n)] for a in range(n)] for c in range(n)]

    def DD(e, c, a, b):
        return sp.diff(D[c][a][b], x[e]) - sum(
            G[d][e][c] * D[d][a][b] + G[d][e][a] * D[c][d][b] + G[d][e][b] * D[c][a][d] for d in range(n))
    nz = [(i, j) for i in range(n) for j in range(n) if gi[i, j] != 0]
    divdiv = sum(gi[a, c] * gi[b, d] * DD(c, d, a, b) for a, c in nz for b, d in nz)
    HN, HR = N * H, Rc * H

    def Eab(a, b):
        e = -g[a, b] * ell / 2 - al * (HN[a, b] + HN[b, a]) / 2 + be * (HR[a, b] + HR[b, a]) / 2
        if with_D:
            e += be / 2 * (g[a, b] * divdiv + sum(gi[c, d] * DD(c, d, a, b) for c, d in nz)
                           - sum(gi[l, s] * (DD(l, a, s, b) + DD(l, b, s, a)) for l, s in nz))
        return e
    return Eab, Rc


def EL(L, q, t):
    return sp.diff(L, q) - sp.diff(sp.diff(L, sp.diff(q, t)), t) + sp.diff(sp.diff(L, sp.diff(q, t, 2)), t, 2)


# ---------------------------------------------------------------- 1. auxiliary action
def sec_aux():
    h = sp.Matrix(2, 2, sp.symbols("h11 h12 h21 h22"))
    X = sp.Matrix(2, 2, sp.symbols("x11 x12 x21 x22"))
    I = sp.eye(2)
    # ln det H replaces Tr ln H (Jacobi: d ln det H = Tr H^-1 dH)
    rep = sp.log(h.det()) + (-h + I - h * X).trace()
    pri = sp.log(h.det()) + (-h + I - (h - I) * X).trace()
    grad = sp.Matrix(2, 2, lambda i, j: sp.diff(rep, h[j, i]))
    zero("aux: dL/dH = H^-1 - (I+X), generic non-symmetric 2x2", sum(
        sp.Symbol("w%d" % k) * e for k, e in enumerate((grad - (h.inv() - I - X)))))
    gradp = sp.Matrix(2, 2, lambda i, j: sp.diff(pri, h[j, i]))
    zero("aux: printed and repaired actions have the same H equation", sum(
        sp.Symbol("w%d" % k) * e for k, e in enumerate(gradp - grad)))
    Hs = (I + X).inv()
    lin = (-Hs + I - Hs * X).trace()
    zero("aux: repaired on shell, non-log part = 0, so L = -Tr ln(I+X)", lin)
    linp = (-Hs + I - (Hs - I) * X).trace()
    zero("aux: printed on shell, non-log part = Tr X, so L = Tr X - Tr ln(I+X)", linp - X.trace())
    nonzero("printed action equals -Tr ln(I+X) on shell", linp)
    e = sp.Symbol("e")
    ser = sp.series(-sp.log(sp.expand((I + e * X).det())), e, 0, 4).removeO()
    X2, X3 = X * X, X * X * X
    zero("aux: -Tr ln(I+eX) = -e TrX + e^2 TrX^2/2 - e^3 TrX^3/3 + O(e^4)",
         ser + e * X.trace() - e**2 * X2.trace() / 2 + e**3 * X3.trace() / 3)
    # Gaussian relative entropy identification, commuting frame
    y1, y2 = sp.symbols("y1 y2", positive=True)
    kl2 = y1 + y2 - 2 - sp.log(y1 * y2)
    zero("aux: printed on-shell value = 2 KL(N(0,Y)||N(0,I)) = Tr Y - n - ln det Y",
         kl2 - ((y1 - 1) + (y2 - 1) - sp.log(y1) - sp.log(y2)))
    # the only scalar substitution doing the job is not invertible at 0
    x = sp.Symbol("x", positive=True)
    y = (1 + x) * sp.exp(-x) - 1
    zero("aux: -ln(1+y(x)) = x - ln(1+x) for y=(1+x)exp(-x)-1", sp.expand_log(-sp.log(1 + y), force=True) - x + sp.log(1 + x))
    ok("aux: that substitution has y'(0)=0 and y''(0)=-1 (not invertible)",
       sp.diff(y, x).subs(x, 0) == 0 and sp.diff(y, x, 2).subs(x, 0) == -1)
    # GfE (50): -Tr ln Th - Tr G(Y-Th), eliminating Th = G^-1
    zero("aux: GfE eq.(50) with Th=G^-1 gives Tr[ln G - G + I - G X]",
         (-(h * (I + X - h.inv())).trace()) - (-h + I - h * X).trace())
    # scalar matter weight: Tr(m^2 rho I) = 4 m^2 rho in the 4x4 sector
    m, rho = sp.symbols("m rho")
    ok("aux: 4x4 sector mass term has weight 4", (m**2 * rho * sp.eye(4)).trace() == 4 * m**2 * rho)


# ---------------------------------------------------------------- 2. log domain
def sec_cone():
    A = sp.diag(-1, -2)
    ok("cone: det diag(-1,-2) = 2 > 0 and both eigenvalues negative", A.det() == 2 and all(v < 0 for v in A.eigenvals()))
    a, b, c, d = sp.symbols("a b c d", real=True)
    B = sp.Matrix([[a, b], [c, d]])
    S = B * B - A
    ok("cone: commutant of diag(-1,-2) is diagonal", sp.solve(list(A * B - B * A), [b, c], dict=True) == [{b: 0, c: 0}])
    zero("cone: square-root case a+d=0 forces -1 = -2", (S[0, 0] - S[1, 1]).subs(d, -a) - (1 - 2))
    ok("cone: square-root case b=c=0 forces a^2 = -1", sp.solveset(S[0, 0].subs({b: 0}), a, sp.S.Reals) == sp.S.EmptySet)
    J = sp.Matrix([[0, -1], [1, 0]])
    ok("cone: TRAP -I2 has a real logarithm pi*J", sp.simplify((sp.pi * J).exp()) == -sp.eye(2))
    ok("cone: TRAP -I2 has the real square root J", J * J == -sp.eye(2))
    A4 = sp.diag(-1, -2, 1, 1)
    ok("cone: 4x4 diag(-1,-2,1,1) has det 2 > 0", A4.det() == 2)
    eta = sp.diag(-1, 1)
    p = sp.Symbol("p", real=True)
    R = sp.Matrix([[sp.cos(p), -sp.sin(p)], [sp.sin(p), sp.cos(p)]])
    G = eta * R
    ok("cone: eta*R(p) is symmetric, so R(p)=eta^-1 G is an admissible Lorentzian Y", sp.simplify(G - G.T) == sp.zeros(2))
    zero("cone: det R(p) = 1 along the whole path, action density -ln det = 0", R.det() - 1)
    ok("cone: path joins I to -I2", R.subs(p, 0) == sp.eye(2) and R.subs(p, sp.pi) == -sp.eye(2))
    s = sp.Symbol("s", nonnegative=True)
    ok("cone: continues from -I2 to diag(-1,-2) with det 1+s > 0", sp.diag(-1, -1 - s).det() == 1 + s)
    ok("cone: det of a Lorentzian metric is negative, so det G>0 fails at G=g", sp.diag(-1, 1, 1, 1).det() == -1)
    # Legendre-Fenchel: sup over H>0 is +infinity as soon as v'Yv <= 0
    sp_ = sp.Symbol("s", positive=True)
    H = sp.diag(1 + sp_, 1)
    Y = sp.diag(-1, 1)
    val = sp.log(H.det()) - (H * Y).trace() + 2
    zero("cone: L(I+s vv') = ln(1+s) + s + 2 for Y=diag(-1,1), unbounded", val - sp.log(1 + sp_) - sp_ - 2)
    # second variation -Tr(H^-1 dH H^-1 dH) at H=I: Riemannian negative definite, Lorentzian indefinite
    u, v, w = sp.symbols("u v w", real=True)
    dS = sp.Matrix([[u, v], [v, w]])
    zero("cone: Riemannian second variation = -(u^2+2v^2+w^2)", -(dS * dS).trace() + u**2 + 2 * v**2 + w**2)
    dL = eta * dS
    zero("cone: Lorentzian second variation = -(u^2-2v^2+w^2), a saddle", -(dL * dL).trace() + u**2 - 2 * v**2 + w**2)
    z = sp.Symbol("z", positive=True)
    ok("cone: a logarithmic wall is integrable, int_0^1 -ln z dz = 1", sp.integrate(-sp.log(z), (z, 0, 1)) == 1)


# ---------------------------------------------------------------- 3. coupled equations
AL, BE, MM, LA, EN = sp.symbols("alpha beta m Lambda E")


def sec_flrw():
    t, X, Y, Z = x = sp.symbols("t x y z")
    n, a, u, th, h0, h1 = [sp.Function(s)(t) for s in ("N", "a", "u", "theta", "h0", "h1")]
    g = sp.diag(-n**2, a**2, a**2, a**2)
    H = sp.diag(h0, h1, h1, h1)
    N = sp.zeros(4)
    N[0, 0] = u**2 * sp.diff(th, t)**2 + sp.diff(u, t)**2
    Rc = ricci(christ(g, x), x)
    Xm = g.inv() * (AL * N - BE * Rc) + AL * MM**2 * u**2 * sp.eye(4)
    ell = sp.log(h0) + 3 * sp.log(h1) - h0 - 3 * h1 + 4 - (H * Xm).trace() - 2 * BE * LA
    sg = n * a**3
    L = sg * ell
    Eab, _ = metric_equation(g, x, H, N, ell, AL, BE)
    eN, ea, eu, et, e0, e1 = [EL(L, q, t) for q in (n, a, u, th, h0, h1)]
    zero("flrw: covariant tt equation = variation of the lapse", eN - sg * 2 * Eab(0, 0) / n**3)
    zero("flrw: covariant xx equation = variation of the scale factor", ea + sg * 6 * Eab(1, 1) / a**3)
    Bad, _ = metric_equation(g, x, H, N, ell, AL, BE, with_D=False)
    nonzero("flrw: dropping the second-derivative tensor D breaks the xx equation", ea + sg * 6 * Bad(1, 1) / a**3)
    zero("flrw: Noether identity, the five equations are dependent",
         n * sp.diff(eN, t) - (ea * sp.diff(a, t) + eu * sp.diff(u, t) + et * sp.diff(th, t)
                               + e0 * sp.diff(h0, t) + e1 * sp.diff(h1, t)))
    zero("flrw: phase equation is d/dt(2 alpha a^3 u^2 P^tt theta') = 0 (P^tt=-h0/N^2)",
         et - sp.diff(2 * AL * sg * u**2 * (-h0 / n**2) * sp.diff(th, t), t))
    zero("flrw: H equation, 1/h0 = 1 + X^t_t", e0 / sg - (1 / h0 - 1 - Xm[0, 0]))


def sec_sph():
    t, r, o, p = x = sp.symbols("t r vartheta varphi")
    A, B, C, u, h0, h1, h2 = [sp.Function(s)(r) for s in ("A", "B", "C", "u", "ht", "hr", "hs")]
    g = sp.diag(-A, B, C, C * sp.sin(o)**2)
    H = sp.diag(h0, h1, h2, h2)
    N = sp.zeros(4)
    N[0, 0], N[1, 1] = u**2 * EN**2, sp.diff(u, r)**2
    Rc = ricci(christ(g, x), x).applyfunc(sp.simplify)
    Xm = g.inv() * (AL * N - BE * Rc) + AL * MM**2 * u**2 * sp.eye(4)
    ell = sp.log(h0) + sp.log(h1) + 2 * sp.log(h2) - h0 - h1 - 2 * h2 + 4 - (H * Xm).trace() - 2 * BE * LA
    sg = sp.sqrt(A * B) * C
    L = sg * ell
    Eab, _ = metric_equation(g, x, H, N, ell, AL, BE)
    zero("sph: tt equation = variation of A", EL(L, A, r) / sg - Eab(0, 0) / A**2)
    zero("sph: rr equation = variation of B", EL(L, B, r) / sg + Eab(1, 1) / B**2)
    zero("sph: angular equation = variation of C", EL(L, C, r) / sg + 2 * Eab(2, 2) / C**2)
    # printed static Ricci components, areal gauge C = r^2
    ga = sp.diag(-A, B, r**2, r**2 * sp.sin(o)**2)
    mix = ga.inv() * ricci(christ(ga, x), x)
    A1, B1 = sp.diff(A, r), sp.diff(B, r)
    W = -sp.diff(A, r, 2) / (2 * A * B) + A1 / (4 * A * B) * (A1 / A + B1 / B)
    zero("sph: Ric^t_t = W - A'/(rAB)", mix[0, 0] - W + A1 / (r * A * B))
    zero("sph: Ric^r_r = W + B'/(rB^2)", mix[1, 1] - W - B1 / (r * B**2))
    zero("sph: Ric^v_v = (1-1/B)/r^2 - (A'/A - B'/B)/(2rB)", mix[2, 2] - (1 - 1 / B) / r**2 + (A1 / A - B1 / B) / (2 * r * B))
    # exact branch: Einstein metrics Ric = lam g
    lam, M = sp.symbols("lam M")
    f = 1 - 2 * M / r - lam * r**2 / 3
    gs = sp.diag(-f, 1 / f, r**2, r**2 * sp.sin(o)**2)
    Rs = ricci(christ(gs, x), x).applyfunc(sp.simplify)
    ok("sph: Schwarzschild-de Sitter has Ric = lam g", (Rs - lam * gs).applyfunc(sp.simplify) == sp.zeros(4))
    h = 1 / (1 - BE * lam)
    Lam = -lam * h - 2 / BE * sp.log(1 - BE * lam)
    ellE = 4 * (sp.log(h) - h + 1) + 4 * BE * lam * h - 2 * BE * Lam
    zero("sph: Einstein metrics solve the vacuum equations iff Lam = -lam/(1-b lam) - (2/b) ln(1-b lam)",
         sp.expand_log(-ellE / 2 + BE * lam * h, force=True))
    ok("sph: that relation is Lam = lam - b^2 lam^3/3 + O(b^3)",
       sp.expand(sp.series(Lam, BE, 0, 3).removeO() - lam + BE**2 * lam**3 / 3) == 0)


def sec_madelung():
    x, t, hb, m, al = sp.symbols("x t hbar m alpha", positive=True)
    u, th, G = sp.Function("u")(x), sp.Function("theta")(x), sp.Function("G")(x)
    trG = sp.Function("trG")(x)
    L = -al * (G * (u**2 * sp.diff(th, x)**2 / hb**2 + sp.diff(u, x)**2) + m**2 * u**2 * trG)
    eu = sp.diff(L, u) - sp.diff(sp.diff(L, sp.diff(u, x)), x)
    div = sp.diff(G * sp.diff(u, x), x)
    good = G * sp.diff(th, x)**2 / hb**2 + m**2 * trG - div / u
    zero("mad: density equation G th'th'/hbar^2 + m^2 trG - (1/sqrt rho) div(G grad sqrt rho) = 0, no remainder",
         eu / (-2 * al * u) - good)
    nonzero("mad: transcript coefficient 1/(2 sqrt rho)", eu / (-2 * al * u) - good - div / (2 * u))
    L2 = -al * ((G - 1) * (u**2 * sp.diff(th, x)**2 / hb**2 + sp.diff(u, x)**2))
    zero("mad: the PRINTED action weights matter by (G-1), so its phase and density equations vanish at G=1",
         L2.subs(G, 1))
    # single complex field, flat 1+1, signature (-,+)
    U, T = sp.Function("U")(t, x), sp.Function("T")(t, x)
    box = lambda f: -sp.diff(f, t, 2) + sp.diff(f, x, 2)
    dot = lambda f, h: -sp.diff(f, t) * sp.diff(h, t) + sp.diff(f, x) * sp.diff(h, x)
    ph = U * sp.exp(sp.I * T / hb)
    re = box(U) - U * dot(T, T) / hb**2 - 4 * m**2 * U
    im = (2 * dot(U, T) + U * box(T)) / hb
    zero("mad: at G=I the pair (density, continuity) is box phi = 4 m^2 phi, i.e. mass 2m, not m",
         (box(ph) - 4 * m**2 * ph) * sp.exp(-sp.I * T / hb) - re - sp.I * im)
    zero("mad: continuity is d(U^2 dT)/U", im * hb * U - (-sp.diff(U**2 * sp.diff(T, t), t) + sp.diff(U**2 * sp.diff(T, x), x)))
    # non-relativistic: Hamiltonian structure and quantum potential
    q, V = sp.Function("rho")(x), sp.Function("V")(x)
    e = q * sp.diff(th, x)**2 / (2 * m) + hb**2 / (8 * m) * sp.diff(q, x)**2 / q + V * q
    drho = sp.diff(e, q) - sp.diff(sp.diff(e, sp.diff(q, x)), x)
    Q = -hb**2 / (2 * m) * sp.diff(sp.sqrt(q), x, 2) / sp.sqrt(q)
    zero("mad: variation of Fisher term is the quantum potential Q", drho - sp.diff(th, x)**2 / (2 * m) - V - Q)
    dth = -sp.diff(sp.diff(e, sp.diff(th, x)), x)
    zero("mad: rho_t = dE/dtheta is the continuity equation", dth + sp.diff(q * sp.diff(th, x) / m, x))
    # Wallstrom: a non-integer winding is a stationary point of the hydrodynamic action
    r, k = sp.symbols("r k", positive=True)
    nu = sp.Rational(1, 2)
    w = sp.sin(k * r) / sp.sqrt(r)
    zero("mad: winding 1/2 solves the radial equation u''+u'/r-nu^2 u/r^2+k^2 u=0 exactly",
         sp.diff(w, r, 2) + sp.diff(w, r) / r - nu**2 * w / r**2 + k**2 * w)


# ---------------------------------------------------------------- 4. linear stability of flat space
def quad_action(g, x, e, full):
    t = x[0]
    n, G, gi = 4, christ(g, x), g.inv()
    Rc = ricci(G, x)
    X1 = -BE * gi * Rc
    f = -X1.trace() + (X1 * X1).trace() / 2
    if full:   # GfE (35): R + Ric + Riem blocks, 2-form block acts as V -> R_{mn}^{rs} V_{rs}
        R = sum(gi[i, i] * Rc[i, i] for i in range(n))
        Rm = riem_up(G, x)
        up = {(a, b, c, d): sp.simplify(gi[b, b] * Rm(a, b, c, d)) for a, b, c, d in product(range(n), repeat=4)
              if a != b and c != d}
        tr2 = sum(up.get((a, b, a, b), 0) for a in range(n) for b in range(n))
        sq2 = sum(v * up[(c, d, a, b)] for (a, b, c, d), v in up.items())
        f += BE * R + BE**2 * R**2 / 2 + BE * tr2 + BE**2 * sq2 / 2
    s = sp.simplify(sp.sqrt(-g.det()) * f)
    return sp.simplify(sp.series(s, e, 0, 3).removeO().coeff(e, 2))


def EL4(L, q, t):
    return sp.expand(sum((-1)**k * sp.diff(sp.diff(L, sp.diff(q, t, k) if k else q), t, k) for k in range(3)))


def sec_linear():
    t, X, Y, Z = x = sp.symbols("t x y z")
    e = sp.Symbol("epsilon")
    h = sp.Function("h")(t)
    d2, d4 = sp.diff(h, t, 2), sp.diff(h, t, 4)
    tt = sp.diag(-1, 1 + e * h, 1 - e * h, 1)
    cf = (1 + 2 * e * h) * sp.diag(-1, 1, 1, 1)
    zero("lin: Ricci model, spin-2: b h'''' = 2 h'' (growth exp(t sqrt(2/b)) for b>0)",
         EL4(quad_action(tt, x, e, False), h, t) + BE * d2 - BE**2 * d4 / 2)
    zero("lin: Ricci model, scalar: b h'''' = -h'' (growth for b<0)",
         EL4(quad_action(cf, x, e, False), h, t) - 12 * BE * (d2 + BE * d4))
    a = EL4(quad_action(tt, x, e, True), h, t)
    c = EL4(quad_action(cf, x, e, True), h, t)
    zero("lin: three-block GfE vacuum, spin-2: 5 b h'''' = 6 h''", a - sp.Rational(5, 2) * BE**2 * d4 + 3 * BE * d2)
    zero("lin: three-block GfE vacuum, scalar: 5 b h'''' = -3 h''", c - 12 * BE * (3 * d2 + 5 * BE * d4))
    # Stelle dictionary R + b2 Ric^2: spin-2 m^2=-1/b2, scalar m^2=1/(2 b2): opposite signs for every b2
    b2 = sp.Symbol("b2", nonzero=True, real=True)
    ok("lin: product of the two squared masses is -1/(2 b2^2) < 0", sp.simplify((-1 / b2) * (1 / (2 * b2)) + 1 / (2 * b2**2)) == 0)


# ---------------------------------------------------------------- 5. horizons
def sec_horizon():
    r, a, M, E, n, th = sp.symbols("r a M E n vartheta", positive=True)
    # implicit function expansion
    s, r0 = sp.symbols("s r0", positive=True)
    c1, c2, d0, d1 = sp.symbols("D0p D0pp D2 D2p", nonzero=True)
    dr = -s * d0 / c1
    Delta = c1 * dr + c2 * dr**2 / 2 + s * (d0 + d1 * dr)
    ok("hor: root r0 - s D2/D0' solves Delta = O(s^2)", sp.expand(Delta).coeff(s, 1) == 0 and sp.expand(Delta).coeff(s, 0) == 0)
    slope = sp.expand(c1 + c2 * dr + s * d1)
    zero("hor: Delta'(r_-) = D0' + s(D2' - D2 D0''/D0') + O(s^2)", slope - c1 - s * (d1 - d0 * c2 / c1))
    # Kerr-Newman like exact example (r-1)(r-3)+a^2
    rm = 2 - sp.sqrt(1 - s)
    zero("hor: example (r-1)(r-3)+s has r_-=2-sqrt(1-s)", (rm - 1) * (rm - 3) + s)
    ok("hor: example agrees with r0 - s/D0'(1) = 1 + s/2", sp.series(rm, s, 0, 2).removeO() == 1 + s / 2)
    # Kerr: base root sits at r0=0 where the area factor vanishes
    rK = M - sp.sqrt(M**2 - a**2)
    kap = sp.diff(r**2 - 2 * M * r + a**2, r).subs(r, rK) / (2 * (rK**2 + a**2))
    ok("hor: Kerr kappa_- a^2 -> -M as a->0 (it diverges, not vanishes)", sp.limit(kap * a**2, a, 0) == -M)
    zero("hor: Kerr kappa_- = 0 only at a = M", sp.numer(sp.together(kap)).subs(a, M))
    # degenerate base branches do not stay degenerate
    q = sp.Symbol("q", positive=True)
    c3 = sp.Symbol("c3", positive=True)
    dl = -q  # Delta = c3 dl^3/6 + s D2, s D2 = c3 q^3/6
    zero("hor: triple base root moves as (a^2)^(1/3)", c3 * dl**3 / 6 + c3 * q**3 / 6)
    ok("hor: and its slope becomes c3 q^2/2 > 0, so it is simple again", (c3 * dl**2 / 2) == c3 * q**2 / 2)
    # parity: one simple outer root + Delta(0)>0 + Delta(inf)>0 forbid a double inner root
    P = lambda d: sp.Poly((r - 3) * (r - 1)**d, r)
    ok("hor: (r-3)(r-1)^2 is negative at 0, (r-3)(r-1)^3 is positive", P(2).eval(0) == -3 and P(3).eval(0) == 3)
    # rotating ansatz: invariant |d theta|^2 on Kerr-type metrics with free m(r)
    m, S = sp.Function("m")(r), sp.Function("S")(r, th)
    Sg = r**2 + a**2 * sp.cos(th)**2
    D = r**2 - 2 * m * r + a**2
    A = (r**2 + a**2)**2 - D * a**2 * sp.sin(th)**2
    g = sp.Matrix([[-(1 - 2 * m * r / Sg), 0, 0, -2 * a * m * r * sp.sin(th)**2 / Sg], [0, Sg / D, 0, 0], [0, 0, Sg, 0],
                   [-2 * a * m * r * sp.sin(th)**2 / Sg, 0, 0, A * sp.sin(th)**2 / Sg]])
    k = sp.Matrix([-E, sp.diff(S, r), sp.diff(S, th), n])
    tp = sp.Matrix([[g[0, 0], g[0, 3]], [g[3, 0], g[3, 3]]])
    tpi = tp.adjugate() / sp.factor(sp.simplify(tp.det()))
    kk = (sp.Matrix([[-E, n]]) * tpi * sp.Matrix([-E, n]))[0] + D * k[1]**2 / Sg + k[2]**2 / Sg
    K = (r**2 + a**2) * E - a * n
    zero("hor: |d theta|^2 = [Delta S_r^2 + S_v^2 - K^2/Delta + (aE sin v - n/sin v)^2]/Sigma, K=(r^2+a^2)E-a n",
         sp.simplify(kk * Sg - (D * k[1]**2 + k[2]**2 - K**2 / D + (a * E * sp.sin(th) - n / sp.sin(th))**2)))
    # Frobenius exponents at a simple root of Delta
    x_, sig, Dp, K0 = sp.symbols("x sigma Dp K0", positive=True)
    f = x_**(sp.I * sig)
    ind = sp.simplify((sp.diff(Dp * x_ * sp.diff(f, x_), x_) + K0**2 / (Dp * x_) * f) * x_ / f)
    zero("hor: indicial exponents are +-i K/Delta'", ind.subs(sig, K0 / Dp))
    # synchronisation cannot hold at both horizons
    rp, rmm = sp.symbols("rp rm", positive=True)
    Om = lambda R: a / (R**2 + a**2)
    zero("hor: K(r_-) with E = n Omega_+ is a n (r_-^2 - r_+^2)/(r_+^2+a^2), nonzero",
         (rmm**2 + a**2) * n * Om(rp) - a * n - a * n * (rmm**2 - rp**2) / (rp**2 + a**2))


def fr(e):
    p, q = sp.Rational(e).as_numer_denom()
    return F(int(p), int(q))


def sec_kerr():
    t, r, x, p = X = sp.symbols("t r x p")
    M, a = sp.symbols("M a")
    S = r**2 + a**2 * x**2
    D = r**2 - 2 * M * r + a**2
    s2 = 1 - x**2
    g = sp.zeros(4)
    g[0, 0], g[1, 1], g[2, 2] = -(1 - 2 * M * r / S), S / D, S / s2
    g[0, 3] = g[3, 0] = -2 * M * a * r * s2 / S
    g[3, 3] = s2 * (r**2 + a**2 + 2 * M * r * a**2 * s2 / S)
    R4 = range(4)
    pts = [(1, "3/5", "1/2", "1/3"), (1, "3/5", 3, "-2/7"), (2, "1/2", "5/3", "1/5"), (1, "9/10", "-4/3", "3/4")]
    first = [[[sp.diff(g[i, j], X[k]) for k in R4] for j in R4] for i in R4]
    for idx, (Mv, av, rv, xv) in enumerate(pts):
        v = {M: sp.Rational(Mv), a: sp.Rational(av), r: sp.Rational(rv), x: sp.Rational(xv)}
        G0 = sp.Matrix(4, 4, lambda i, j: g[i, j].subs(v))
        gi = G0.inv()
        Gi = [[fr(gi[i, j]) for j in R4] for i in R4]
        d = [[[fr(first[i][j][k].subs(v)) for k in R4] for j in R4] for i in R4]
        dd = [[[[fr(sp.diff(first[i][j][k], X[l]).subs(v)) for l in R4] for k in R4] for j in R4] for i in R4]
        lo = [[[(d[e][b][c] + d[e][c][b] - d[b][c][e]) / 2 for c in R4] for b in R4] for e in R4]

        def rm(i, j, k, l):
            return ((dd[i][l][j][k] + dd[j][k][i][l] - dd[i][k][j][l] - dd[j][l][i][k]) / 2
                    + sum(Gi[e][f] * (lo[e][j][k] * lo[f][i][l] - lo[e][j][l] * lo[f][i][k]) for e in R4 for f in R4))
        Rm = [[[[rm(i, j, k, l) for l in R4] for k in R4] for j in R4] for i in R4]
        ok("kerr: Ricci = 0 exactly at rational point %d" % idx,
           all(sum(Gi[i][k] * Rm[i][j][k][l] for i in R4 for k in R4) == 0 for j in R4 for l in R4))
        if idx < 2:
            pr = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
            op = sp.Matrix(6, 6, lambda I, J: sp.Rational(*(lambda q: (q.numerator, q.denominator))(
                sum(Gi[pr[I][0]][c] * Gi[pr[I][1]][e] * Rm[c][e][pr[J][0]][pr[J][1]] for c in R4 for e in R4))))
            l = sp.Symbol("l")
            z = v[M] / (v[r] - sp.I * v[a] * v[x])**3
            zb = sp.conjugate(z)
            zero("kerr: curvature operator eigenvalues 2z, -z, -z and conjugates, z=M/(r-ia x)^3, point %d" % idx,
                 op.charpoly(l).as_expr() - sp.expand((l - 2 * z) * (l - 2 * zb) * (l + z)**2 * (l + zb)**2))
            ok("kerr: they are not real off the equator, point %d" % idx, sp.im(sp.expand_complex(z)) != 0)
    w = {M: 1, a: sp.Rational(3, 5), x: 0, r: sp.Rational(-1, 10)}
    ok("kerr: g_phiphi < 0 near the ring (closed timelike curves), g_phiphi = -683/100", g[3, 3].subs(w) == sp.Rational(-683, 100))


# ---------------------------------------------------------------- 6. entropy of finite resolution
def lcg(seed):
    s = seed
    while True:
        s = (s * 1103515245 + 12345) % 2147483648
        yield s >> 8


def perm(n, g):
    p = list(range(n))
    for i in range(n - 1, 0, -1):
        j = next(g) % (i + 1)
        p[i], p[j] = p[j], p[i]
    return p


def addlog(acc, coef, q):
    """acc += coef*ln(q) in the free Q-vector space on ln(primes); exact because these are independent."""
    for num, sg in ((q.numerator, 1), (q.denominator, -1)):
        for pr, k in sp.factorint(num).items():
            acc[pr] = acc.get(pr, F(0)) + sg * k * coef


def clean(acc):
    return {k: v for k, v in acc.items() if v}


def entropy(mu):
    acc = {}
    for p in mu:
        if p:
            addlog(acc, -p, p)
    return acc


def kl(mu, nu):
    acc = {}
    for p, q in zip(mu, nu):
        if p:
            addlog(acc, p, p / q)
    return acc


def sub(a, b):
    c = dict(a)
    for k, v in b.items():
        c[k] = c.get(k, F(0)) - v
    return clean(c)


def ln_low_high(p, terms=30):
    """Rational enclosure of ln p, integer p>=2, from ln p = m ln2 + 2 artanh z."""
    def art(z):
        s = sum((z**(2 * k + 1) / (2 * k + 1) for k in range(terms)), F(0))
        return 2 * s, 2 * (s + z**(2 * terms + 1) / ((2 * terms + 1) * (1 - z * z)))
    l2 = art(F(1, 3))
    m = p.bit_length() - 1
    y = F(p, 2**m)
    lo, hi = art((y - 1) / (y + 1)) if y != 1 else (F(0), F(0))
    return m * l2[0] + lo, m * l2[1] + hi


def bounds(acc):
    lo = hi = F(0)
    for p, c in acc.items():
        a, b = ln_low_high(p)
        lo += c * (a if c > 0 else b)
        hi += c * (b if c > 0 else a)
    return lo, hi


def coarse(mu, blocks):
    out = [F(0)] * len(mu)
    for b in blocks:
        s = sum((mu[i] for i in b), F(0)) / len(b)
        for i in b:
            out[i] = s
    return out


def push(mu, p):
    out = [F(0)] * len(mu)
    for i, v in enumerate(mu):
        out[p[i]] = v
    return out


def rand_case(g):
    n = 4 + next(g) % 5
    lab = [next(g) % 3 for _ in range(n)]
    blocks = [b for b in ([i for i in range(n) if lab[i] == c] for c in range(3)) if b]
    w = [next(g) % 5 for _ in range(n)]
    if sum(w) == 0:
        w[0] = 1
    return n, blocks, [F(v, sum(w)) for v in w], perm(n, g)


def sec_entropy():
    g = lcg(421)
    cnt = {"eq": 0, "strict": 0}
    for _ in range(300):
        n, bl, mu, ph = rand_case(g)
        nu = push(mu, ph)
        if clean(sub(entropy(nu), entropy(mu))):
            raise SystemExit("FAIL invariance")
        c = coarse(nu, bl)
        D = kl(nu, c)
        if sub(sub(entropy(c), entropy(nu)), D):
            raise SystemExit("FAIL KL identity")
        lo, hi = bounds(clean(D))
        if (nu == c) != (not clean(D)) or (nu != c and lo <= 0):
            raise SystemExit("FAIL sign / equality case")
        cnt["eq" if nu == c else "strict"] += 1
        # quadratic twin
        if sum(v * v for v in nu) - sum(v * v for v in c) != sum((v - w)**2 for v, w in zip(nu, c)):
            raise SystemExit("FAIL Pythagoras")
        # resolution chain rule: coarser partition = everything in one block
        one = coarse(nu, [list(range(n))])
        if sub(sub(kl(nu, one), D), kl(c, one)):
            raise SystemExit("FAIL chain rule")
        # P11 defect: R nu = pi Phi nu - Phi_macro pi nu = pi Phi (nu - Pi nu)
        dl = [v - w for v, w in zip(nu, c)]
        ph2 = perm(n, g)
        im = push(dl, ph2)
        R1 = sum(abs(sum((im[i] for i in b), F(0))) for b in bl)
        l1 = sum(abs(v) for v in dl)
        if R1 > l1 or l1 * l1 > 2 * lo and nu != c:
            raise SystemExit("FAIL defect <= l1 <= sqrt(2 KL)")
    ok("ent: H(Phi mu)=H(mu), 300 random exact cases", True)
    ok("ent: H(Pi mu)-H(mu) = KL(mu||Pi mu) as exact combinations of ln(prime), 300 cases", True)
    ok("ent: KL>0 iff mu != Pi mu (%d equal, %d strict)" % (cnt["eq"], cnt["strict"]), cnt["eq"] > 0 and cnt["strict"] > 0)
    ok("ent: quadratic twin |mu|^2-|Pi mu|^2 = |mu-Pi mu|^2, 300 cases", True)
    ok("ent: resolution chain rule KL(mu||P2)=KL(mu||P1)+KL(P1 mu||P2), 300 cases", True)
    ok("ent: P11 defect |R mu|_1 <= |mu-Pi mu|_1 <= sqrt(2 KL), 300 cases", True)
    # quotient entropy goes the other way
    mu = [F(1, 4)] * 4
    ok("ent: control: entropy of the QUOTIENT law can only fall (ln 4 -> ln 2)",
       sub(entropy(mu), entropy([F(1, 2), F(1, 2)])) == {2: F(1)})


def sec_arrow():
    # cat map on (Z/15)^2, cells 3x3 centred so that the quarter turn permutes them
    N = 15
    A = lambda x, y: ((2 * x + y) % N, (x + y) % N)
    Ai = lambda x, y: ((x - y) % N, (2 * y - x) % N)
    J = lambda x, y: (y, -x % N)
    ok("arrow: J A J^-1 = A^-1 on all 225 points", all(J(*A(*J(*J(*J(x, y))))) == Ai(x, y) for x in range(N) for y in range(N)))
    cell = lambda x, y: (((x + 1) % N) // 3, ((y + 1) % N) // 3)

    def series(step, T):
        pts = [(x, y) for x in range(N) for y in range(N) if cell(x, y) == (0, 0)]
        out = []
        for _ in range(T + 1):
            c = {}
            for q in pts:
                c[cell(*q)] = c.get(cell(*q), 0) + 1
            out.append(1 - sum(F(v * v, 81 * 9) for v in c.values()))   # 1 - |Pi mu_t|^2
            pts = [step(*q) for q in pts]
        return out
    f, b = series(A, 24), series(Ai, 24)
    ok("arrow: resolved entropy is identical forwards and backwards, t=0..24", f == b)
    ok("arrow: it never drops below its value at the resolved start", min(f) == f[0] and max(f) > f[0])
    per = next(k for k in range(1, 25) if f[k] == f[0])
    ok("arrow: it returns to the start value at t=%d, so it is not monotone" % per, per < 25 and max(f[:per]) > f[0])
    ok("arrow: values 1-|Pi mu|^2 at t=0..3 are " + " ".join(str(v) for v in f[:4]), True)
    # exact memory (Nakajima-Mori-Zwanzig) identity and re-averaged dynamics
    g = lcg(7)
    for _ in range(40):
        n, bl, mu, ph = rand_case(g)
        U = sp.zeros(n)
        for i in range(n):
            U[ph[i], i] = 1
        P = sp.zeros(n)
        for bb in bl:
            for i in bb:
                for j in bb:
                    P[i, j] = sp.Rational(1, len(bb))
        Q = sp.eye(n) - P
        T = 4
        Kq = [P * U * (Q * U)**s for s in range(T + 1)]
        for t_ in range(T):
            lhs = P * U**(t_ + 1)
            rhs = sum((Kq[s] * P * U**(t_ - s) for s in range(t_ + 1)), sp.zeros(n)) + Kq[t_] * Q
            if lhs != rhs:
                raise SystemExit("FAIL memory identity")
        # monotone when averaging is repeated: H_{t+1}-H_t = KL(Phi mu || Pi Phi mu)
        m0 = coarse(mu, bl)
        m1 = push(m0, ph)
        m2 = coarse(m1, bl)
        if sub(sub(entropy(m2), entropy(m0)), kl(m1, m2)):
            raise SystemExit("FAIL repeated averaging")
        back = [ph.index(i) for i in range(n)]
        b1 = push(m0, back)
        b2 = coarse(b1, bl)
        if sub(sub(entropy(b2), entropy(m0)), kl(b1, b2)):
            raise SystemExit("FAIL repeated averaging, reversed map")
    ok("arrow: exact memory identity P U^(t+1) = sum K_s P U^(t-s) + P U (Q U)^t Q, 40 cases, t<=3", True)
    ok("arrow: with re-averaging each step the gain is KL(Phi mu||Pi Phi mu), for Phi AND for Phi^-1", True)


def sec_current():
    # deterministic, uniform-measure-preserving permutation on 9 states whose 3-block image is V17's driven ring
    ph = lambda b, k: ((b + 1) % 3, k) if k < 2 else ((b - 1) % 3, 2)
    st = [(b, k) for b in range(3) for k in range(3)]
    ok("cur: the 9-state map is a permutation", sorted(ph(*s) for s in st) == st)
    flow = [[F(sum(1 for s in st if s[0] == i and ph(*s)[0] == j), 9) for j in range(3)] for i in range(3)]
    ok("cur: block flows are 2/9 forwards, 1/9 backwards", all(flow[i][(i + 1) % 3] == F(2, 9) and flow[i][(i - 1) % 3] == F(1, 9) for i in range(3)))
    J = [flow[i][(i + 1) % 3] - flow[(i + 1) % 3][i] for i in range(3)]
    ok("cur: uniform fine measure, yet block current J = 1/9 on each edge", J == [F(1, 9)] * 3)
    S = sum(2 * j * j / F(3, 9) for j in J)
    ok("cur: V17 dissipation 2J^2/A summed = 2/9 = (1/3)*(2/3)", S == F(2, 9))
    ent = {}
    for j in J:
        addlog(ent, j, F(2))
    lo, _ = bounds(ent)
    ok("cur: Schnakenberg production (ln 2)/3 is strictly larger than 2/9", ent == {2: F(1, 3)} and lo > S)
    # a block-preserving time reversal forces J=0: check on all permutations of 4 states commuting pattern
    cnt = 0
    from itertools import permutations
    bl = [0, 0, 1, 2]
    for p in permutations(range(4)):
        inv = [p.index(i) for i in range(4)]
        for th in permutations(range(4)):
            if all(th[th[i]] == i for i in range(4)) and all(bl[th[i]] == bl[i] for i in range(4)) \
                    and all(th[p[th[i]]] == inv[i] for i in range(4)):
                fl = [[sum(1 for i in range(4) if bl[i] == a and bl[p[i]] == b) for b in range(3)] for a in range(3)]
                if any(fl[a][b] != fl[b][a] for a in range(3) for b in range(3)):
                    raise SystemExit("FAIL reversal")
                cnt += 1
    ok("cur: a reversal that keeps every block gives symmetric flows (%d exhaustive cases)" % cnt, cnt > 0)


# ---------------------------------------------------------------- 7. gradient versus skew
def sec_generic():
    l1, l2, l3, h1, h2, h3, L = sp.symbols("l1 l2 l3 h1 h2 h3 lam", real=True)
    K = sp.Matrix([[l1, 0], [l2, l3]])
    H = sp.Matrix([[h1, h2], [h2, h3]])
    zero("gen: spectrum of M H with M=KK' is that of the symmetric K'HK", (K * K.T * H).charpoly(L).as_expr() - (K.T * H * K).charpoly(L).as_expr())
    J = sp.Matrix([[0, 1], [-1, 0]])
    ok("gen: oscillator matrix has eigenvalues +-i, so it is no M Hess S with M>=0", J.eigenvals() == {sp.I: 1, -sp.I: 1})
    x, p = sp.symbols("x p", real=True)
    S = x * p
    Mi = sp.diag(1, -1)
    ok("gen: with INDEFINITE M=diag(1,-1), S=xp the oscillator is a gradient flow",
       Mi * sp.Matrix([sp.diff(S, x), sp.diff(S, p)]) == sp.Matrix([p, -x]))
    q, s, k, m, T, c = sp.symbols("q s k m T gamma", positive=True)
    E = p**2 / (2 * m) + k * q**2 / 2 + T * s
    z = [q, p, s]
    dE = sp.Matrix([sp.diff(E, v) for v in z])
    dS = sp.Matrix([0, 0, 1])
    Lm = sp.Matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 0]])
    Mm = c * sp.Matrix([[0, 0, 0], [0, T, -p / m], [0, -p / m, p**2 / (m**2 * T)]])
    ok("gen: damped oscillator, L skew, L dS = 0, M dE = 0", Lm + Lm.T == sp.zeros(3) and Lm * dS == sp.zeros(3, 1) and sp.simplify(Mm * dE) == sp.zeros(3, 1))
    fl = Lm * dE + Mm * dS
    ok("gen: flow is q'=p/m, p'=-kq-gamma p/m", sp.simplify(fl[0] - p / m) == 0 and sp.simplify(fl[1] + k * q + c * p / m) == 0)
    zero("gen: E' = 0", (dE.T * fl)[0])
    zero("gen: S' = gamma p^2/(m^2 T)", (dS.T * fl)[0] - c * p**2 / (m**2 * T))
    w, TT, n = sp.symbols("w TT n", positive=True)
    t = sp.Symbol("t", real=True)
    f = sp.sin(sp.pi * t / TT)
    sv = sp.simplify(sp.integrate(sp.diff(f, t)**2 - w**2 * f**2, (t, 0, TT)))
    zero("gen: second variation of the oscillator action on sin(pi t/T) = (T/2)((pi/T)^2 - w^2), negative for T>pi/w",
         sv - TT / 2 * ((sp.pi / TT)**2 - w**2))
    vals = {}
    for amp in (1,):
        P = lambda k_: F(k_ * k_), lambda k_: F(k_**4)
        for nm, fn in zip(("born", "quartic"), P):
            vals[nm] = fn(3) - 3 * fn(2) + 3 * fn(1)
    ok("gen: third-order interference: 0 for |psi|^2, 36 for |psi|^4 at three unit amplitudes", vals == {"born": 0, "quartic": 36})


# ---------------------------------------------------------------- 8. squarefree words
def admissible(w):
    n = len(w)
    for p in (2, 3):
        if all(any(w[i] for i in range(c, n, p * p)) for c in range(p * p)):
            return False
    return True


def sec_squarefree():
    LIM, n = 400000, 6
    sq = bytearray([1]) * (LIM + 1)
    sq[0] = 0
    d = 2
    while d * d <= LIM:
        sq[d * d::d * d] = bytes(len(range(d * d, LIM + 1, d * d)))
        d += 1
    seen = {bytes(sq[i:i + n]) for i in range(1, LIM - n)}
    adm = {bytes(w) for w in product((0, 1), repeat=n) if admissible(w)}
    ok("sqf: length-6 words of mu^2(n), n<4*10^5, are exactly the admissible ones (%d of 64)" % len(adm), seen == adm)
    for N in (8, 10, 12):
        ws = [w for w in product((0, 1), repeat=N) if admissible(w)]
        top = max(sum(w) for w in ws)
        ok("sqf: N=%d: 2^%d <= %d words <= 36*2^%d" % (N, top, len(ws), top), 2**top <= len(ws) <= 36 * 2**top)
    ok("sqf: subsets of admissible words are admissible (N=8, exhaustive single deletions)", all(
        admissible(w[:i] + (0,) + w[i + 1:]) for w in product((0, 1), repeat=8) if admissible(w) for i in range(8)))


SECTIONS = {"aux": sec_aux, "cone": sec_cone, "flrw": sec_flrw, "sph": sec_sph, "madelung": sec_madelung,
            "linear": sec_linear, "horizon": sec_horizon, "kerr": sec_kerr, "entropy": sec_entropy,
            "arrow": sec_arrow, "current": sec_current, "generic": sec_generic, "squarefree": sec_squarefree}

if __name__ == "__main__":
    names = sys.argv[1:] or list(SECTIONS)
    for nm in names:
        SECTIONS[nm]()
    body = "\n".join(LINES)
    print(body)
    print("TOTAL %d checks passed" % len(LINES))
    print("DIGEST " + hashlib.sha256(body.encode()).hexdigest())
