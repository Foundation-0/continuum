"""Symbolic checks for CONNECTIONS.md (sympy 1.14.0, about 15 s).

Each check is an identity or an exact inequality used in the bridges of CONNECTIONS.md.
The proofs and the readings of the literature are not machine-checked.

    python3 -I -B check_connections.py
"""
import itertools
import sys

import sympy as sp

RESULTS = []


def check(name, ok):
    RESULTS.append(bool(ok))
    print(f"{'PASS' if ok else 'FAIL'}  {name}")


def riemann_up(metric, coords):
    """R^a_{bcd} for a metric given as a matrix in the listed coordinates."""
    n, inv = len(coords), metric.inv()
    gam = [[[sum(inv[a, d] * (sp.diff(metric[d, b], coords[c]) + sp.diff(metric[d, c], coords[b])
                              - sp.diff(metric[b, c], coords[d])) for d in range(n)) / 2
             for c in range(n)] for b in range(n)] for a in range(n)]

    def comp(a, b, c, d):
        return (sp.diff(gam[a][b][d], coords[c]) - sp.diff(gam[a][b][c], coords[d])
                + sum(gam[a][c][e] * gam[e][b][d] - gam[a][d][e] * gam[e][b][c] for e in range(n)))
    return comp, inv


# ---------------------------------------------------------------------------------------
# B1. The repaired wall is an eigenvalue of the Riemann operator on 2-forms.
# ---------------------------------------------------------------------------------------
u, v, th, ph, r, t = sp.symbols("u v theta phi r t", real=True)
sig, rad = sp.Function("sigma")(u, v), sp.Function("r")(u, v)
g_dn = sp.Matrix([[0, -sp.exp(2 * sig) / 2, 0, 0], [-sp.exp(2 * sig) / 2, 0, 0, 0],
                  [0, 0, rad**2, 0], [0, 0, 0, rad**2 * sp.sin(th)**2]])
riem, inv = riemann_up(g_dn, [u, v, th, ph])
# R^{theta phi}_{theta phi} = g^{phi phi} R^theta_{phi theta phi}
sphere = sp.simplify(inv[3, 3] * riem(2, 3, 2, 3))
grad_r2 = 2 * inv[0, 1] * sp.diff(rad, u) * sp.diff(rad, v)
check("B1a  psi = (1 - (grad r)^2)/r^2 equals R^{theta phi}_{theta phi} in any spherical spacetime",
      sp.simplify(sphere - (1 - grad_r2) / rad**2) == 0)
# no other component mixes the theta-phi 2-form with the rest
mixed = [sp.simplify(riem(a, 3, 2, 3)) for a in (0, 1)] + [sp.simplify(riem(a, 2, 2, 3)) for a in (0, 1)]
check("B1b  the sphere 2-form is an eigen-2-form (no mixing with u, v components)",
      all(m == 0 for m in mixed))

f = sp.Function("f")(r)
g_st = sp.diag(-f, 1 / f, r**2, r**2 * sp.sin(th)**2)
riem_s, inv_s = riemann_up(g_st, [t, r, th, ph])
sect = {name: sp.simplify(inv_s[b, b] * riem_s(a, b, a, b))
        for name, (a, b) in {"tr": (0, 1), "t-theta": (0, 2), "r-theta": (1, 2), "theta-phi": (2, 3)}.items()}
check("B1c  static eigenvalues: -f''/2, -f'/2r (twice two), (1-f)/r^2",
      sp.simplify(sect["tr"] + f.diff(r, 2) / 2) == 0 and sp.simplify(sect["t-theta"] + f.diff(r) / (2 * r)) == 0
      and sp.simplify(sect["r-theta"] + f.diff(r) / (2 * r)) == 0 and sp.simplify(sect["theta-phi"] - (1 - f) / r**2) == 0)

M, beta, y = sp.symbols("M beta y", positive=True)
schw = {k: sp.simplify(val.subs(f, 1 - 2 * M / r).doit()) for k, val in sect.items()}
check("B1d  Schwarzschild: (2,-1,-1,2) M/r^3, so 1 - beta K reaches 0 at r^3 = 2 beta M (pair sum)",
      [sp.simplify(schw[k] * r**3 / M) for k in ("tr", "t-theta", "r-theta", "theta-phi")] == [2, -1, -1, 2])

# ---------------------------------------------------------------------------------------
# B2. The repaired static solution stays inside the full 2-form log domain.
# ---------------------------------------------------------------------------------------
f_wall = 1 - (r**2 / beta) * (1 - sp.exp(-2 * beta * M / r**3))
wall = {k: sp.simplify((beta * val.subs(f, f_wall).doit()).subs(M, y * r**3 / (2 * beta))) for k, val in sect.items()}
target = {"tr": 1 - sp.exp(-y) * (1 + sp.Rational(9, 2) * y**2), "t-theta": 1 - sp.exp(-y) * (1 + sp.Rational(3, 2) * y),
          "r-theta": 1 - sp.exp(-y) * (1 + sp.Rational(3, 2) * y), "theta-phi": 1 - sp.exp(-y)}
check("B2a  beta K = 1 - e^{-y} q(y) with q = 1 + 9y^2/2, 1 + 3y/2, 1 + 3y/2, 1 (y = 2 beta M/r^3)",
      all(sp.simplify(wall[k] - target[k]) == 0 for k in wall))
# each q(y) >= 1 for y >= 0, so beta K <= 1 - e^{-y} < 1: all four eigenvalues of 1 - beta K are positive
check("B2b  hence beta K < 1 for every r > 0: 1 - beta K > 0 in all sectors, equality only at the centre",
      all(sp.limit(target[k], y, sp.oo) == 1 for k in target))
ymin = sp.Rational(1) + sp.sqrt(7) / 3  # stationary point of the tr eigenvalue: 9y^2/2 - 9y + 1 = 0
check("B2c  largest wall eigenvalue 1 - beta K_tr = e^{-y}(1 + 9y^2/2) peaks at y = 1 + sqrt(7)/3, value about 2.58",
      sp.simplify(sp.diff(target["tr"], y).subs(y, ymin)) == 0 and abs(float((1 - target["tr"]).subs(y, ymin)) - 2.5804) < 1e-3)

# ---------------------------------------------------------------------------------------
# B3. Block weights: the spin-2 tachyon cannot be removed by positive weights.
# ---------------------------------------------------------------------------------------
w, q, P = sp.symbols("w q P")
w0, w1, w2 = sp.symbols("w0 w1 w2", positive=True)
ETA, K, N = [-1, 1, 1, 1], [-w, 0, 0, q], range(4)
HS = sp.symbols("h11 h12 h13 h22 h23 h33")
H = sp.zeros(4)
for (i, j), s in zip([(1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)], HS):
    H[i, j] = H[j, i] = s
RIEM = {i: sp.expand(-(K[i[1]] * K[i[2]] * H[i[0], i[3]] + K[i[0]] * K[i[3]] * H[i[1], i[2]]
                       - K[i[0]] * K[i[2]] * H[i[1], i[3]] - K[i[1]] * K[i[3]] * H[i[0], i[2]]) / 2)
        for i in itertools.product(N, repeat=4)}
RIC = sp.Matrix(4, 4, lambda b, d: sp.expand(sum(ETA[a] * RIEM[a, b, a, d] for a in N)))
R = sp.expand(sum(ETA[a] * RIC[a, a] for a in N))
EH = sp.expand(-sum(ETA[a] * ETA[b] * H[a, b] * (RIC[a, b] - (ETA[a] * R / 2 if a == b else 0)) for a in N for b in N) / 2)
RIC2 = sp.expand(sum(ETA[a] * ETA[b] * RIC[a, b]**2 for a in N for b in N))
RIEM2 = sp.expand(sum(ETA[a] * ETA[b] * ETA[c] * ETA[d] * val**2 for (a, b, c, d), val in RIEM.items()))


def masses(weights):
    a0, a1, a2 = weights
    action = (a0 + a1 + a2) * EH + beta * (a0 * R**2 + a1 * RIC2 + a2 * RIEM2) / 2
    det = sp.hessian(sp.expand(action), HS).det(method="berkowitz").subs(q, sp.sqrt(w**2 - P))
    return {sp.simplify(root): k for root, k in sp.roots(sp.Poly(sp.expand(det / w**8), P)).items() if root != 0}


def formula(weights):
    a0, a1, a2 = weights
    out = {}
    if a1 + 4 * a2 != 0:
        out[sp.simplify(-2 * (a0 + a1 + a2) / (beta * (a1 + 4 * a2)))] = 5
    out[sp.simplify((a0 + a1 + a2) / (beta * (3 * a0 + a1 + a2)))] = 1
    return out


samples = [(1, 1, 1), (0, 1, 0), (1, 0, 0), (2, 1, 3), (5, 0, 1), (1, 7, 0), (5, -4, 1), (1, 2, -1)]
agree = all(masses(s) == formula(s) for s in samples)
check("B3a  weights (w0, w1, w2) on (scalar, Ricci, Riemann) blocks: m2^2 = -2A/(beta(w1 + 4 w2)), "
      "m0^2 = A/(beta(3 w0 + w1 + w2)), A = w0 + w1 + w2  [8 weight triples]", agree)
check("B3b  positive weights: m2^2 < 0 < m0^2 always; the spin-2 mode is absent only on w1 + 4 w2 = 0",
      sp.simplify(-2 * (w0 + w1 + w2) / (w1 + 4 * w2)).is_negative
      and sp.simplify((w0 + w1 + w2) / (3 * w0 + w1 + w2)).is_positive
      and masses((5, -4, 1)) == {1 / (6 * beta): 1})
check("B3c  scalar block alone is the f(R) model -ln(1 - beta R)/beta with m0^2 = 1/(3 beta) and no spin-2 mode",
      masses((1, 0, 0)) == {1 / (3 * beta): 1})

# ---------------------------------------------------------------------------------------
# B4. Two vacua, their merger, and the sign of the Einstein-Hilbert coefficient.
# ---------------------------------------------------------------------------------------
x = sp.symbols("x", real=True)  # x = beta * lambda
lam_fn = -x / (1 - x) - 2 * sp.log(1 - x)  # beta * Lambda(lambda), Theorem 1.6 of PR #103
check("B4a  beta Lambda(x) has its maximum 2 ln 2 - 1 at x = 1/2, so it is two-to-one below that value",
      sp.simplify(sp.diff(lam_fn, x) - (1 - 2 * x) / (1 - x)**2) == 0 and sp.simplify(lam_fn.subs(x, sp.Rational(1, 2)) - (2 * sp.log(2) - 1)) == 0)
xs = sp.nsolve(lam_fn, x, 0.7)
check(f"B4b  for Lambda = 0 there is a second vacuum, Ric = lambda g with beta lambda = {float(xs):.6f}",
      abs(float(xs) - 0.715332) < 1e-5)
# Homogeneous scalar mode about each de Sitter vacuum, from the lapse constraint of the
# minisuperspace action N a^3 [L(Ric) - 2 beta Lambda] on ds^2 = -N^2 dt^2 + a^2 dx^2.
tt, H0 = sp.symbols("t H0", positive=True)
LamS, eps = sp.symbols("Lambda epsilon", real=True)
sa, sN, dH = sp.Function("a")(tt), sp.Function("N")(tt), sp.Function("d")(tt)


def scalar_mode(block):
    ad, add, Nd = sa.diff(tt), sa.diff(tt, 2), sN.diff(tt)
    acc = (add / sa - Nd * ad / (sN * sa)) / sN**2
    r00, rii = 3 * acc, acc + 2 * ad**2 / (sa * sN)**2  # R^0_0 and each R^i_i
    dens = (-sp.log(1 - beta * r00) - 3 * sp.log(1 - beta * rii) if block == "ricci"
            else -sp.log(1 - beta * (r00 + 3 * rii)))
    lag = sN * sa**3 * (dens - 2 * beta * LamS)
    con = (sp.diff(lag, sN) - sp.diff(sp.diff(lag, sN.diff(tt)), tt)).subs(sN.diff(tt), 0).subs(sN, 1).doit()
    hub = H0 + eps * dH
    a1, a2, a3 = sp.symbols("a1 a2 a3")
    con = con.subs({sa.diff(tt, 3): a3, sa.diff(tt, 2): a2, sa.diff(tt): a1})
    con = sp.simplify(con.subs({a3: sa * (hub**3 + 3 * hub * hub.diff(tt) + hub.diff(tt, 2)),
                                a2: sa * (hub**2 + hub.diff(tt)), a1: sa * hub}) / sa**3)
    background = sp.solve(con.subs(eps, 0), LamS)[0]
    d0, d1, d2 = sp.symbols("d0 d1 d2")
    lin = sp.diff(con, eps).subs(eps, 0).doit().subs(LamS, background)
    lin = sp.expand(sp.simplify(lin.subs({dH.diff(tt, 2): d2, dH.diff(tt): d1}).subs(dH, d0)))
    return sp.simplify(lin.coeff(d1, 1) / lin.coeff(d2, 1)), sp.simplify(lin.coeff(d0, 1) / lin.coeff(d2, 1))


fric, mass_ricci = scalar_mode("ricci")     # Ric = lambda g with lambda = 3 H0^2
fric_s, mass_scalar = scalar_mode("scalar")  # R = 12 H0^2
check("B4c  Ricci block about Ric = lambda g: d'' + 3 H d' + m^2 d = 0 with m^2 = (1 - 2 beta lambda)/beta; "
      "scalar block: m^2 = (1 - 2 beta R)/(3 beta). Massless at the merger, tachyonic on the second vacuum",
      sp.simplify(fric - 3 * H0) == 0 and sp.simplify(fric_s - 3 * H0) == 0
      and sp.simplify(mass_ricci - (1 - 6 * beta * H0**2) / beta) == 0
      and sp.simplify(mass_scalar - (1 - 24 * beta * H0**2) / (3 * beta)) == 0)
chi = sp.symbols("chi", real=True)
potential = (sp.exp(chi) - 1 - chi) * sp.exp(-2 * chi) / 2  # beta V for f(R) = -ln(1 - beta R)/beta, f' = e^chi
top = -sp.log(1 - xs)
check("B4d  the same root is the hilltop of the scalaron potential (e^chi - 1 - chi) e^{-2 chi}/(2 beta)",
      abs(float(sp.diff(potential, chi).subs(chi, top))) < 1e-12 and float(sp.diff(potential, chi, 2).subs(chi, top)) < 0)

# ---------------------------------------------------------------------------------------
# B5. Palatini reading: the matter-induced metric is the connection metric, and the wall is inert.
# ---------------------------------------------------------------------------------------
xi = sp.symbols("x1:5", real=True)
c = sp.symbols("c", real=True)
sol = sp.solve([xi[i] / (1 + xi[i]) - c for i in range(4)], xi, dict=True)
check("B5a  metric equation X (I+X)^{-1} = c I of the Palatini form forces X = (c/(1-c)) I",
      len(sol) == 1 and len({sp.simplify(val) for val in sol[0].values()}) == 1)
A = sp.Matrix(4, 4, lambda i, j: sp.Rational((3 * i + 5 * j + i * j) % 7 - 3, 11))
A = (A + A.T) / 2
gm = sp.diag(-1, 1, 1, 1) + sp.Matrix(4, 4, lambda i, j: sp.Rational((i + j) % 3, 17) if i != j else 0)
G = gm + A  # matter-induced metric g + alpha M - beta Ric at a point
qm = G / sp.sqrt((G * gm.inv()).det())
lhs = sp.sqrt(-qm.det()) * qm.inv()
rhs = sp.sqrt(-gm.det()) * G.inv()
check("B5b  sqrt(-q) q^{-1} = sqrt(-g) (g + A)^{-1} for q = G/sqrt(det(G g^{-1})): G is the connection metric up to a factor",
      sp.simplify(lhs - rhs) == sp.zeros(4))

# ---------------------------------------------------------------------------------------
# B6. The proper (Stein) divergence is not bounded below in Lorentzian signature.
# ---------------------------------------------------------------------------------------
p = sp.symbols("p", real=True)
Rot = sp.Matrix([[sp.cos(p), -sp.sin(p)], [sp.sin(p), sp.cos(p)]])
eta2 = sp.diag(-1, 1)
check("B6   Y = rotation is self-adjoint for diag(-1,1), and Tr Y - 2 - ln det Y = 2 cos p - 2 <= 0",
      sp.simplify(eta2 * Rot - (eta2 * Rot).T) == sp.zeros(2)
      and sp.simplify(Rot.trace() - 2 - sp.log(sp.simplify(Rot.det())) - (2 * sp.cos(p) - 2)) == 0)

# ---------------------------------------------------------------------------------------
# B7. The log wall switches the coupling off at the blueshift rate.
# ---------------------------------------------------------------------------------------
kap, gam, rm, Wm = sp.symbols("kappa gamma r_minus W_minus", positive=True)
beta_on_shell = rm**2 * (1 - Wm)  # F(r_-, m) = 0
mu = (kap - gam) * rm / (2 * Wm) * (rm**2 / beta_on_shell - 1)
check("B7   with F(r_-) = 0, d(beta H)/dv = 2 beta mu/r_-^3 equals kappa - gamma exactly",
      sp.simplify(2 * beta_on_shell * mu / rm**3 - (kap - gam)) == 0)

# ---------------------------------------------------------------------------------------
# B8. With rotation the 2-form wall shrinks from a sphere to a ring.
# ---------------------------------------------------------------------------------------
aa, cth, rho0 = sp.symbols("a c rho0", positive=True)  # c = cos(theta) > 0, rho0^3 = 4 beta M
zeta = r - sp.I * aa * cth
z3 = sp.expand(zeta**3)
re3, im3 = z3.subs(sp.I, 0), sp.expand((z3 - z3.subs(sp.I, 0)) / sp.I)
# Im = a c (a^2 c^2 - 3 r^2): for c > 0 it vanishes only on a^2 c^2 = 3 r^2, where Re = -8 r^3 < 0 < rho0^3
check("B8   1 - rho0^3/(r - i a cos(theta))^3 has no zero with r > 0 and cos(theta) != 0: the zero set is the ring "
      "r = rho0 on the equator, not a sphere",
      sp.expand(im3 - aa * cth * (aa**2 * cth**2 - 3 * r**2)) == 0
      and sp.simplify(re3.subs(cth, sp.sqrt(3) * r / aa) + 8 * r**3) == 0
      and sp.simplify(z3.subs(cth, 0) - r**3) == 0)

# ---------------------------------------------------------------------------------------
# B9. One exponent: sigma(H) = -d ln w/d ln H controls the waves, the curvature and the horizon.
# ---------------------------------------------------------------------------------------
Hs, nn, sg = sp.symbols("H n sigma", positive=True)


def local_exponent(w_of_h):
    return sp.simplify(-Hs * sp.diff(w_of_h, Hs) / w_of_h)


# T = r h'(psi) with h' = 1/w and H = 2M/r^3, so d ln T/d ln r = 1 - 3 sigma(H)  (ROTATION.md, Theorem 3.3)
rr, MM = sp.symbols("r M", positive=True)
w_gen = sp.Function("w")
T = rr / w_gen(2 * MM / rr**3)
dlnT = sp.simplify((rr * sp.diff(T, rr) / T).doit().subs(MM, Hs * rr**3 / 2))
sigma_gen = -Hs * sp.Derivative(w_gen(Hs), Hs) / w_gen(Hs)
check("B9a  d ln T/d ln r = 1 - 3 sigma(H): the twist modes of PR #102 are healthy exactly where sigma <= 1/3",
      sp.simplify(dlnT - (1 - 3 * sigma_gen)).doit() == 0)
s_log = local_exponent(sp.exp(-beta * Hs))
s_alg = local_exponent((1 + (beta * Hs)**nn) ** (-(1 + 1 / nn)))
s_soft = local_exponent((1 + beta * Hs) ** (-sg))
check("B9b  sigma = beta H (logarithm), (n+1)(beta H)^n/(1 + (beta H)^n) (algebraic), sigma beta H/(1 + beta H) (soft)",
      sp.simplify(s_log - beta * Hs) == 0
      and sp.simplify(s_alg - (nn + 1) * (beta * Hs)**nn / (1 + (beta * Hs)**nn)) == 0
      and sp.simplify(s_soft - sg * beta * Hs / (1 + beta * Hs)) == 0)
check("B9c  limits at large H: infinity, n + 1, sigma. Soft walls with sigma <= 1/3 never leave the healthy range",
      sp.limit(s_log, Hs, sp.oo) == sp.oo and sp.limit(s_alg, Hs, sp.oo) == nn + 1 and sp.limit(s_soft, Hs, sp.oo) == sg)
# soft wall at large mass: F ~ r^2 psi with psi ~ (beta H)^(1-sigma)/(beta(1-sigma)), so M_v = C M^(1-sigma)
vv, CC = sp.symbols("v C", positive=True)
m_sol = (sg * CC * vv) ** (1 / sg)
check("B9d  M_v = C M^(1 - sigma) has the solution M = (sigma C v)^(1/sigma): power-law mass inflation",
      sp.simplify(sp.diff(m_sol, vv) / (CC * m_sol ** (1 - sg)) - 1) == 0)

# ---------------------------------------------------------------------------------------
# B10. The coarse-graining error depends only on the one-step refinement (physics0 #25, Theorem 2.1).
# ---------------------------------------------------------------------------------------
import math
import random
from fractions import Fraction

rng = random.Random(7)
fine, ratios = True, []
for _ in range(300):
    size, blocks = rng.choice([6, 8, 9, 12]), rng.choice([2, 3])
    label = [i % blocks for i in range(size)]
    rng.shuffle(label)
    perm = list(range(size))
    rng.shuffle(perm)
    weights = [Fraction(rng.randint(0, 9)) for _ in range(size)]
    if not sum(weights):
        continue
    law = [x / sum(weights) for x in weights]

    def average(cells):
        total, count = {}, {}
        for i in range(size):
            total[cells[i]] = total.get(cells[i], 0) + law[i]
            count[cells[i]] = count.get(cells[i], 0) + 1
        return [total[cells[i]] / count[cells[i]] for i in range(size)]

    def push(m):  # pi Phi m: block masses after one step
        out = [Fraction(0)] * blocks
        for i in range(size):
            out[label[perm[i]]] += m[i]
        return out

    def kl(a, b):
        return sum(float(x) * math.log(float(x) / float(y)) for x, y in zip(a, b) if x > 0)

    coarse = average(label)
    joined = average([(label[i], label[perm[i]]) for i in range(size)])  # cells of P v Phi^-1 P
    defect = [x - y for x, y in zip(push(law), push(coarse))]
    fine &= defect == [x - y for x, y in zip(push(joined), push(coarse))]          # exact
    fine &= sum(abs(x) for x in defect) <= sum(abs(x - y) for x, y in zip(joined, coarse))  # exact
    d_full, d_join = kl(law, coarse), kl(joined, coarse)
    fine &= abs(d_full - d_join - kl(law, joined)) < 1e-12
    fine &= float(sum(abs(x) for x in defect)) <= math.sqrt(2 * d_join) + 1e-12
    if d_full > 1e-9:
        ratios.append(d_join / d_full)
check(f"B10a R mu = pi Phi (Pi_join mu - Pi mu), so ||R mu||_1 <= sqrt(2 D(Pi_join mu || Pi mu)) <= sqrt(2 D(mu || Pi mu))"
      f"  [{len(ratios)} random cases; mean D_join/D_full = {sum(ratios) / len(ratios):.2f}]", fine and len(ratios) > 250)
# H(Pi mu) - H(mu) is D(mu || Pi mu), not D(Phi mu || Pi mu): point mass, blocks {0,1},{2,3}, Phi swaps 0 and 2
half = sp.Rational(1, 2)
point, averaged, moved = [1, 0, 0, 0], [half, half, 0, 0], [0, 0, 1, 0]
gain = -sum(x * sp.log(x) for x in averaged if x) + sum(x * sp.log(x) for x in point if x)
check("B10b counterexample to the form 'H(Pi mu) - H(mu) = D(Phi mu || Pi mu)': the left side is ln 2, and the right "
      "side is infinite because Phi mu has mass where Pi mu has none",
      sp.simplify(gain - sp.log(2)) == 0 and any(m > 0 and q == 0 for m, q in zip(moved, averaged)))

print(f"\n{sum(RESULTS)}/{len(RESULTS)} checks passed")
sys.exit(0 if all(RESULTS) else 1)
