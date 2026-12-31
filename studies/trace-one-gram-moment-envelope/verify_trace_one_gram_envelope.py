# SPDX-License-Identifier: Apache-2.0
"""Exact verifier for the trace-one 3x3 Gram moment diagram.

Pure standard library, exact rational arithmetic (fractions.Fraction and a
small Q(sqrt 2) class). No floating point, no randomness beyond a fixed
integer LCG, no bare assert statements: every check goes through `check`,
which raises SystemExit(1) on failure, so the result is the same under
`python -I -B`, `python -I -O -B` and `python -I -B -W error`.

Scope. This verifies the algebraic content of the report: the determinant,
discriminant and envelope identities, the singular segment, the moment
formulas from displacements and weights, the tetrahedral axial/off-axis
algebra, and the internal consistency of the five-charge table. It does not
re-run the interval-arithmetic equilibrium atlas for the five-charge
configurations; those counts are cited from the SOP, not re-proved here.
"""

from fractions import Fraction as Fr
from itertools import combinations
from math import isqrt

COUNT = {"checks": 0}


def check(name, ok):
    COUNT["checks"] += 1
    if ok is not True:
        print("FAIL " + name)
        raise SystemExit(1)
    print("ok   " + name)


def expect_fail(name, ok):
    """Negative control: the mutated statement must be rejected."""
    COUNT["checks"] += 1
    if ok is not False:
        print("FAIL tamper not detected: " + name)
        raise SystemExit(1)
    print("ok   tamper rejected: " + name)


# ---------------------------------------------------------------- helpers
def e2(a, b, c):
    return a * b + b * c + c * a


def e3(a, b, c):
    return a * b * c


def det_direct(a, b, c):
    s = a + b + c
    return (3 * a - s) * (3 * b - s) * (3 * c - s)


def det_formula(a, b, c):
    s = a + b + c
    return 27 * e3(a, b, c) - 9 * s * e2(a, b, c) + 2 * s ** 3


def det(m):
    n = len(m)
    if n == 1:
        return m[0][0]
    t = 0
    for j in range(n):
        minor = [row[:j] + row[j + 1:] for row in m[1:]]
        t += (-1) ** j * m[0][j] * det(minor)
    return t


def elem_sym(m, k):
    n = len(m)
    t = 0
    for idx in combinations(range(n), k):
        t += det([[m[i][j] for j in idx] for i in idx])
    return t


def rat_sqrt(x):
    """Exact square root of a nonnegative Fraction, or None."""
    n, d = isqrt(x.numerator), isqrt(x.denominator)
    if n * n == x.numerator and d * d == x.denominator:
        return Fr(n, d)
    return None


class Q2:
    """a + b*sqrt(2) over the rationals."""

    def __init__(self, a, b=0):
        self.a, self.b = Fr(a), Fr(b)

    def __add__(self, o):
        o = o if isinstance(o, Q2) else Q2(o)
        return Q2(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __mul__(self, o):
        o = o if isinstance(o, Q2) else Q2(o)
        return Q2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def __sub__(self, o):
        o = o if isinstance(o, Q2) else Q2(o)
        return Q2(self.a - o.a, self.b - o.b)

    def inv(self):
        n = self.a * self.a - 2 * self.b * self.b
        return Q2(self.a / n, -self.b / n)

    def sign(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return 0 if a == 0 and b == 0 else 1
        if a <= 0 and b <= 0:
            return -1
        if a > 0:  # b < 0
            return 1 if a * a > 2 * b * b else (-1 if a * a < 2 * b * b else 0)
        return 1 if 2 * b * b > a * a else (-1 if 2 * b * b < a * a else 0)

    def cmp(self, x):
        return (self - Q2(x)).sign()


# ----------------------------------------------- Part A: spectral identities
def triple_grid(n):
    for a in range(n + 1):
        for b in range(a, n + 1):
            for c in range(b, n + 1):
                if a + b + c > 0:
                    yield a, b, c


def part_a():
    n_id = n_disc = n_env = n_rat = n_tight = 0
    ok_id = ok_disc = ok_env = ok_tight = True
    for a, b, c in triple_grid(14):
        s = a + b + c
        x, y, z = Fr(a, s), Fr(b, s), Fr(c, s)
        D = 27 * e3(x, y, z) - 9 * e2(x, y, z) + 2
        ok_id &= (3 * x - 1) * (3 * y - 1) * (3 * z - 1) == D
        n_id += 1
        q = 1 - 3 * e2(x, y, z)
        ok_disc &= 4 * q ** 3 - D * D == 27 * ((x - y) * (y - z) * (z - x)) ** 2
        ok_disc &= D * D <= 4 * q ** 3
        n_disc += 1
        tight = D * D == 4 * q ** 3
        ok_tight &= tight == (a == b or b == c or c == a)
        n_tight += 1
        r = rat_sqrt(q)
        if r is not None:
            n_rat += 1
            F27 = 27 * e3(x, y, z)
            lo = 1 - 3 * r * r - 2 * r ** 3
            hi = 1 - 3 * r * r + 2 * r ** 3
            ok_env &= max(Fr(0), lo) <= F27 <= hi
            n_env += 1
    check("det(3S-I) = 27F - 9E + 2 on %d trace-one spectra" % n_id, ok_id)
    check("4(1-3E)^3 - D^2 = 27 Vandermonde^2, D^2 <= 4(1-3E)^3 on %d spectra" % n_disc, ok_disc)
    check("D^2 = 4(1-3E)^3 iff a repeated eigenvalue on %d spectra" % n_tight, ok_tight)
    check("envelope max(0,1-3r^2-2r^3) <= 27F <= 1-3r^2+2r^3 on %d rational-r spectra" % n_env,
          ok_env and n_rat > 20)

    # Double-root boundaries and factorisations, exact in r.
    ok_f = ok_up = ok_lo = ok_E = True
    for k in range(0, 121):
        r = Fr(k, 120)
        up = (1 - 3 * r * r + 2 * r ** 3) / 27
        lo = (1 - 3 * r * r - 2 * r ** 3) / 27
        ok_f &= 1 - 3 * r * r + 2 * r ** 3 == (1 + 2 * r) * (1 - r) ** 2
        ok_f &= 1 - 3 * r * r - 2 * r ** 3 == (1 - 2 * r) * (1 + r) ** 2
        a_up, c_up = (1 - r) / 3, (1 + 2 * r) / 3
        a_lo, c_lo = (1 + r) / 3, (1 - 2 * r) / 3
        ok_up &= e3(a_up, a_up, c_up) == up and 2 * a_up + c_up == 1
        ok_lo &= e3(a_lo, a_lo, c_lo) == lo and 2 * a_lo + c_lo == 1
        ok_E &= 1 - 3 * e2(a_up, a_up, c_up) == r * r
        ok_E &= 1 - 3 * e2(a_lo, a_lo, c_lo) == r * r
        ok_up &= det_direct(a_up, a_up, c_up) == 2 * r ** 3
        ok_lo &= det_direct(a_lo, a_lo, c_lo) == -2 * r ** 3
        if k <= 60:  # r <= 1/2 : lower boundary eigenvalues nonnegative
            ok_lo &= c_lo >= 0
        else:
            ok_lo &= c_lo < 0
    check("cubic boundaries factor as (1+2r)(1-r)^2 and (1-2r)(1+r)^2", ok_f)
    check("upper double-root spectrum ((1-r)/3,(1-r)/3,(1+2r)/3) has D=+2r^3, F=upper", ok_up)
    check("lower double-root spectrum ((1+r)/3,(1+r)/3,(1-2r)/3) has D=-2r^3, F=lower, PSD iff r<=1/2", ok_lo)
    check("both double-root spectra have 1-3E = r^2", ok_E)
    check("lower curve becomes feasible at E=1/4 (r=1/2)", 1 - 3 * Fr(1, 4) == Fr(1, 4) and rat_sqrt(Fr(1, 4)) == Fr(1, 2)
          and (1 - 2 * Fr(1, 2)) == 0)

    # Rank-deficient lower boundary: spectra (a, 1-a, 0) give F=0, E=a(1-a) <= 1/4.
    ok_rd = True
    for k in range(0, 61):
        a = Fr(k, 120)
        E = a * (1 - a)
        ok_rd &= e3(a, 1 - a, Fr(0)) == 0 and E <= Fr(1, 4) and det_direct(a, 1 - a, Fr(0)) == 2 - 9 * E
    check("planar spectra (a,1-a,0): F=0, E<=1/4, D = 2 - 9E", ok_rd)

    # Singular segment.
    ok_seg = True
    for k in range(0, 61):
        t = Fr(k, 180)  # 0 <= t <= 1/3
        x, y, z = Fr(1, 3), Fr(1, 3) + t, Fr(1, 3) - t
        E, F = e2(x, y, z), e3(x, y, z)
        ok_seg &= E == Fr(1, 3) - t * t and F == Fr(1, 27) - t * t / 3
        ok_seg &= F == (9 * E - 2) / 27 and 27 * F - 9 * E + 2 == 0
        ok_seg &= Fr(2, 9) <= E <= Fr(1, 3)
    check("singular segment F=(9E-2)/27, 2/9<=E<=1/3 from spectra (1/3,1/3+t,1/3-t)", ok_seg)
    check("segment endpoints: t=1/3 gives E=2/9, F=0; t=0 gives isotropic (1/3,1/27)",
          (Fr(1, 3) - Fr(1, 9), Fr(1, 27) - Fr(1, 27)) == (Fr(2, 9), Fr(0)) and
          e2(Fr(1, 3), Fr(1, 3), Fr(1, 3)) == Fr(1, 3) and e3(Fr(1, 3), Fr(1, 3), Fr(1, 3)) == Fr(1, 27))

    # Characteristic polynomial of K = 3S - I:  lambda^3 + (9E-3) lambda - D.
    ok_cp = True
    for a, b, c in triple_grid(8):
        s = a + b + c
        x, y, z = Fr(a, s), Fr(b, s), Fr(c, s)
        E, F = e2(x, y, z), e3(x, y, z)
        D = 27 * F - 9 * E + 2
        for lam in (Fr(-2), Fr(-1, 3), Fr(0), Fr(1, 2), Fr(3)):
            lhs = (lam - (3 * x - 1)) * (lam - (3 * y - 1)) * (lam - (3 * z - 1))
            ok_cp &= lhs == lam ** 3 + (9 * E - 3) * lam - D
    check("det(lambda I - K) = lambda^3 + (9E-3) lambda - D", ok_cp)
    return


# ------------------------------------------ Part B: moments from geometry
class Lcg:
    def __init__(self, seed):
        self.s = seed

    def next(self, m):
        self.s = (self.s * 6364136223846793005 + 1442695040888963407) % (1 << 64)
        return (self.s >> 33) % m


def part_b():
    rng = Lcg(20291)
    ok_E = ok_F = ok_D = ok_tr = True
    trials = 0
    for _ in range(40):
        n = 4
        vs = [[Fr(rng.next(13) - 6, 1 + rng.next(4)) for _ in range(3)] for _ in range(n)]
        if any(all(c == 0 for c in v) for v in vs):
            continue
        mu_raw = [1 + rng.next(9) for _ in range(n)]
        tot = sum(mu_raw)
        mu = [Fr(m, tot) for m in mu_raw]
        R = [sum(c * c for c in v) for v in vs]
        w = [mu[i] / R[i] for i in range(n)]
        S = [[sum(w[i] * vs[i][p] * vs[i][q] for i in range(n)) for q in range(3)] for p in range(3)]
        dot = lambda u, v: sum(x * y for x, y in zip(u, v))
        E_geo = sum(w[i] * w[j] * (R[i] * R[j] - dot(vs[i], vs[j]) ** 2) for i, j in combinations(range(n), 2))
        F_geo = sum(w[i] * w[j] * w[k] * det([vs[i], vs[j], vs[k]]) ** 2 for i, j, k in combinations(range(n), 3))
        trS = sum(S[i][i] for i in range(3))
        S2 = [[sum(S[p][k] * S[k][q] for k in range(3)) for q in range(3)] for p in range(3)]
        S3 = [[sum(S2[p][k] * S[k][q] for k in range(3)) for q in range(3)] for p in range(3)]
        tr2 = sum(S2[i][i] for i in range(3))
        tr3 = sum(S3[i][i] for i in range(3))
        ok_tr &= trS == 1
        ok_E &= E_geo == (1 - tr2) / 2 == elem_sym(S, 2)
        ok_F &= F_geo == (1 - 3 * tr2 + 2 * tr3) / 6 == det(S)
        K = [[3 * S[p][q] - (1 if p == q else 0) for q in range(3)] for p in range(3)]
        ok_D &= det(K) == 27 * F_geo - 9 * E_geo + 2
        trials += 1
    check("tr S = 1 for S = sum w_i v_i v_i^T with w_i = mu_i/|v_i|^2 (%d configs)" % trials, ok_tr and trials > 20)
    check("E = sum w_i w_j (R_i R_j - (v_i.v_j)^2) = (1 - tr S^2)/2 = e2(S)", ok_E)
    check("F = sum w_i w_j w_k det(v_i,v_j,v_k)^2 = (1 - 3 trS^2 + 2 trS^3)/6 = det S", ok_F)
    check("det(3S - I) = 27F - 9E + 2 from displacements and weights", ok_D)

    # Coplanar equilibrium: S has a zero eigenvalue (F=0), normal eigenvalue of K is -1.
    ok_pl = True
    for _ in range(20):
        vs = [[Fr(rng.next(11) - 5, 1 + rng.next(3)), Fr(rng.next(11) - 5, 1 + rng.next(3)), Fr(0)] for _ in range(3)]
        if any(v[0] == 0 and v[1] == 0 for v in vs):
            continue
        mu_raw = [1 + rng.next(9) for _ in range(3)]
        tot = sum(mu_raw)
        R = [v[0] ** 2 + v[1] ** 2 for v in vs]
        w = [Fr(mu_raw[i], tot) / R[i] for i in range(3)]
        S = [[sum(w[i] * vs[i][p] * vs[i][q] for i in range(3)) for q in range(3)] for p in range(3)]
        E = elem_sym(S, 2)
        K = [[3 * S[p][q] - (1 if p == q else 0) for q in range(3)] for p in range(3)]
        ok_pl &= det(S) == 0 and K[2][2] == -1 and det(K) == 2 - 9 * E
    check("coplanar sites: F=0, normal eigenvalue of K is -1, D = 2 - 9E", ok_pl)


# --------------------------------------------------- Part C: the tetrahedron
def poly_eval(coeffs, x):
    t = Fr(0)
    for c in reversed(coeffs):  # coeffs low -> high
        t = t * x + c
    return t


def part_c():
    ok_s = ok_ED = ok_g = ok_dg = True
    for k in range(1, 80):
        w = Fr(k, 80)
        s = (1 - w) / (2 * (1 + 2 * w * w))
        E, F = e2(s, s, 1 - 2 * s), e3(s, s, 1 - 2 * s)
        ok_ED &= (E, F) == (2 * s - 3 * s * s, s * s * (1 - 2 * s))
        D = 27 * F - 9 * E + 2
        ok_ED &= D == -2 * (3 * s - 1) ** 3
        ok_s &= 3 * s - 1 == (1 + w) * (1 - 4 * w) / (2 * (1 + 2 * w * w))
        g = 72 * w * w * (1 - w) ** 4 / (1 + 2 * w * w) ** 3
        # d/dw log g = 2(1+w)(1-4w) / (w (1-w)(1+2w^2))
        dlog = 2 / w - 4 / (1 - w) - 12 * w / (1 + 2 * w * w)
        ok_dg &= dlog == 2 * (1 + w) * (1 - 4 * w) / (w * (1 - w) * (1 + 2 * w * w))
        ok_g &= g <= 1 and (g == 1) == (w == Fr(1, 4))
    check("axial moments: (E,F)=(2s-3s^2, s^2(1-2s)), D=-2(3s-1)^3, 3s-1=(1+w)(1-4w)/(2(1+2w^2))",
          ok_s and ok_ED)
    check("axial strength: g(w)=72w^2(1-w)^4/(1+2w^2)^3 <= 1 with equality only at w=1/4", ok_g)
    check("d log g/dw = 2(1+w)(1-4w)/(w(1-w)(1+2w^2)), so g rises on (0,1/4), falls on (1/4,1)", ok_dg)
    w0 = Fr(1, 4)
    s0 = (1 - w0) / (2 * (1 + 2 * w0 * w0))
    check("w=1/4: q=1, s=1/3, (E,F)=(1/3,1/27), D=0 (corank three)",
          72 * w0 ** 2 * (1 - w0) ** 4 / (1 + 2 * w0 ** 2) ** 3 == 1 and s0 == Fr(1, 3) and
          (2 * s0 - 3 * s0 ** 2, s0 ** 2 * (1 - 2 * s0)) == (Fr(1, 3), Fr(1, 27)))

    # Axial root counts for sample q^2, by exact sign changes on a rational grid.
    def roots(q2):
        cnt, prev = 0, None
        for k in range(1, 4000):
            w = Fr(k, 4000)
            v = 72 * w * w * (1 - w) ** 4 / (1 + 2 * w * w) ** 3 - q2
            sg = (v > 0) - (v < 0)
            if sg == 0:
                cnt += 1
            elif prev not in (None, 0) and sg != prev:
                cnt += 1
            if sg != 0:
                prev = sg
        return cnt

    check("axial equilibria: q^2 in {1/4, 3/4, 99/100} -> 2 each; q^2=1 -> 1; q^2 in {101/100, 2} -> 0",
          [roots(Fr(1, 4)), roots(Fr(3, 4)), roots(Fr(99, 100)), roots(Fr(1)), roots(Fr(101, 100)), roots(Fr(2))]
          == [2, 2, 2, 1, 0, 0])

    # Off-axis branch: P, Q and the derivative identity in Q[y]/(P).
    def Pc(x):  # coefficients of P in y: (A, B, C) with A y^2 + B y + C
        return (x + 1, 1 + x - x * x, 1 + x - 2 * x ** 2 - x ** 3 - x ** 4 - x ** 5)

    alpha_poly = [1, 1, -2, -1, -1, -1]  # constant term of P, low->high
    signs = [c for c in alpha_poly if c != 0]
    changes = sum(1 for u, v in zip(signs, signs[1:]) if (u > 0) != (v > 0))
    lo, hi = Fr(0), Fr(1)
    for _ in range(60):
        mid = (lo + hi) / 2
        if poly_eval(alpha_poly, mid) > 0:
            lo = mid
        else:
            hi = mid
    check("P constant term: one sign change (Descartes), sign +1 at 0 and -3 at 1, so a unique positive root alpha in (0,1)",
          changes == 1 and poly_eval(alpha_poly, Fr(0)) == 1 and poly_eval(alpha_poly, Fr(1)) == -3
          and poly_eval(alpha_poly, lo) > 0 >= poly_eval(alpha_poly, hi))
    A1, B1, C1 = Pc(Fr(1))
    xx = Fr(1)
    L1 = xx ** 2 * (xx ** 2 + xx + 1) / (xx + 1)
    R1 = xx ** 6 + 2 * xx ** 3 + 3
    T1 = xx ** 3 + 2 + 1
    check("x=1: y=1 solves P=0 and Q = y^2 (R/(L T))^3 = 1",
          A1 + B1 + C1 == 0 and (R1 / (L1 * T1)) ** 3 == 1)

    # Derivative identity checked exactly in the algebra Q[y]/(P) at rational x.
    def reduce_identity(x):
        A, B, C = Pc(x)
        # element a + b y ; y^2 = -(B y + C)/A
        def mul(u, v):
            a, b = u
            c, d = v
            bd = b * d
            return (a * c - bd * C / A, a * d + b * c - bd * B / A)

        def add(u, v):
            return (u[0] + v[0], u[1] + v[1])

        def sc(k, u):
            return (k * u[0], k * u[1])

        def inv(u):
            a, b = u
            # conjugate root y' = -B/A - y ; u*u' = a^2 + a b (y+y') + b^2 y y'
            n = a * a + a * b * (-B / A) + b * b * (C / A)
            conj = (a + b * (-B / A), -b)
            return (conj[0] / n, conj[1] / n)

        y = (Fr(0), Fr(1))
        one = (Fr(1), Fr(0))
        K = x * x + x + 1
        L = x * x * K / (x + 1)
        R = x ** 6 + 2 * x ** 3 + 3
        T = add((x ** 3 + 2, Fr(0)), y)
        # partial derivatives of P
        Py = add((B, Fr(0)), sc(2 * A, y))
        Cp = 1 - 4 * x - 3 * x ** 2 - 4 * x ** 3 - 5 * x ** 4  # dC/dx
        Px = add(mul(y, y), add(sc(1 - 2 * x, y), (Cp, Fr(0))))
        Rp = 6 * x ** 5 + 6 * x ** 2
        Lp_over_L = 2 / x + (2 * x + 1) / K - 1 / (x + 1)
        dxlogQ = add(sc(3 * Rp / R - 3 * Lp_over_L, one), sc(-3 * 3 * x * x, inv(T)))
        dylogQ = add(sc(2, inv(y)), sc(-3, inv(T)))
        lhs_core = add(mul(Py, dxlogQ), sc(-1, mul(Px, dylogQ)))
        lhs = mul(mul(mul(sc(x * (x + 1) * K * R, y), T), one), lhs_core)
        Bx = poly_eval([9, 45, 114, 189, 210, 175, 119, 60, 20, 4], x)
        Cxy = add((x ** 7 + x ** 6 + x ** 5 + 5 * x ** 4 + 5 * x ** 3 + 2 * x ** 2 + 3 * x + 3, Fr(0)),
                  sc(2 * x ** 4 + 2 * x ** 3 + x ** 2 + 3 * x + 3, y))
        rhs = sc(2 * (x - 1) ** 2 / (x + 1) * Bx, Cxy)
        return lhs == rhs, lhs, rhs

    xs = [Fr(k, 7) for k in range(1, 30) if k != 7]
    ok_der = all(reduce_identity(x)[0] for x in xs)
    check("x y (x+1) K T R P_y dlogQ/dx = 2(x-1)^2 B(x) C(x,y)/(x+1) in Q[y]/(P), %d rational x" % len(xs), ok_der)
    ok_pos = all(poly_eval([9, 45, 114, 189, 210, 175, 119, 60, 20, 4], Fr(k, 9)) > 0 for k in range(0, 60))
    check("B(x) has all positive coefficients and is positive for x>=0", ok_pos)

    # Off-axis moment coordinates (E,F) from barycentric weights, via 4x4 principal minors.
    rng = Lcg(5)
    ok_E = ok_F = ok_D = ok_R = True
    for _ in range(25):
        raw = [1 + rng.next(9) for _ in range(4)]
        tot = sum(raw)
        mu = [Fr(m, tot) for m in raw]
        Cc = 1 + sum(m * m for m in mu)
        R = [Cc - 2 * m for m in mu]
        vs = [[(1 if i == j else 0) - mu[j] for j in range(4)] for i in range(4)]
        ok_R &= all(sum(c * c for c in vs[i]) == R[i] for i in range(4))
        ok_R &= all(sum((vs[i][k] - vs[j][k]) ** 2 for k in range(4)) == 2 for i, j in combinations(range(4), 2))
        w = [mu[i] / R[i] for i in range(4)]
        S = [[sum(w[i] * vs[i][p] * vs[i][q] for i in range(4)) for q in range(4)] for p in range(4)]
        E_ref, F_ref = elem_sym(S, 2), elem_sym(S, 3)
        E_f = sum(mu[i] * mu[j] * (1 - (R[i] + R[j] - 2) ** 2 / (4 * R[i] * R[j])) for i, j in combinations(range(4), 2))
        prodmu = mu[0] * mu[1] * mu[2] * mu[3]
        prodR = R[0] * R[1] * R[2] * R[3]
        F_f = 4 * prodmu * sum(mu[i] * R[i] for i in range(4)) / prodR
        ok_E &= E_f == E_ref
        ok_F &= F_f == F_ref
        ok_D &= elem_sym(S, 1) == 1 and elem_sym(S, 4) == 0
    check("simplex displacements e_i - mu have |v_i|^2 = 1 + sum mu^2 - 2 mu_i and side^2 = 2", ok_R)
    check("off-axis E = sum mu_i mu_j (1 - (R_i+R_j-2)^2/(4 R_i R_j)) equals e2(S)", ok_E)
    check("off-axis F = 4 (prod mu) (sum mu_i R_i)/prod R_i equals e3(S)", ok_F)
    check("tr S = 1 and e4(S)=0 for the embedded simplex moment matrix", ok_D)

    # Degree balance m2 - m1 = n - 1 for n = 4 poles, against the stated table.
    rows = [("0<q<1", 2 + 3, 1, 4), ("q=1", 1, 0, 0), ("q>1", 3, 0, 3)]
    check("tetrahedron table: totals 5/1/3 and (m1,m2)=(1,4),(0,0 with local degree +3),(0,3); m2-m1=3",
          [r[1] for r in rows] == [5, 1, 3] and rows[0][3] - rows[0][2] == 3 and rows[2][3] - rows[2][2] == 3
          and rows[1][1] * 3 == 3)


# ------------------------------------------------- Part D: five charges table
TABLE = {
    "ABK": [(1, 1, 333331756663, 37036510718, -20575), (2, 2, 333327046835, 37034947604, 163804),
            (3, 2, 249848616032, 11166291946, 52852338266), (3, 1, 301150209462, 25876462899, -11687386867),
            (3, 2, 333329451158, 37035745371, 64618), (6, 1, 333289121233, 37022282366, -467199),
            (6, 2, 333193551543, 36990522156, 2134348)],
    "rational": [(1, 1, 333332800077, 37036859135, -4047), (2, 2, 333331204285, 37036328550, 32284),
                 (3, 2, 250632790818, 11338496796, 50444296147), (3, 1, 300152236290, 25534939486, -11926760477),
                 (3, 2, 333332050074, 37036609745, 12467), (6, 1, 333325632986, 37034466282, -107245),
                 (6, 2, 333070163400, 36949773022, 12401008)],
    "equal": [(1, 1, 333233799546, 37003476896, -10319715), (2, 2, 332942788526, 36909826104, 80208090),
              (3, 2, 333096775801, 36959349437, 31452589), (6, 1, 332113006013, 36620864013, -253725749),
              (6, 2, 299156866504, 26591209327, 25550853301)],
}
EXPECT = {"ABK": (24, 10, 14), "rational": (24, 10, 14), "equal": (18, 7, 11)}
SCALE = 10 ** 12


def table_consistency(table):
    """Return True iff every internal check on the five-charge table passes."""
    ok = True
    for name, rows in table.items():
        total = sum(r[0] for r in rows)
        m1 = sum(r[0] for r in rows if r[1] == 1)
        m2 = sum(r[0] for r in rows if r[1] == 2)
        ok &= (total, m1, m2) == EXPECT[name] and m2 - m1 == 4 and m2 - m1 == 5 - 1
        ok &= total > 16
        for size, idx, kE, kF, kD in rows:
            # interval [k,k+1]/1e12 for E, F, D; D' = 27F - 9E + 2 as an interval.
            Dlo = 27 * Fr(kF, SCALE) - 9 * Fr(kE + 1, SCALE) + 2
            Dhi = 27 * Fr(kF + 1, SCALE) - 9 * Fr(kE, SCALE) + 2
            Tlo, Thi = Fr(kD, SCALE), Fr(kD + 1, SCALE)
            ok &= Dlo <= Thi and Tlo <= Dhi  # intervals overlap
            ok &= (kD < 0) == (idx == 1) and (kD + 1 > 0 or idx == 1)
            ok &= size in (1, 2, 3, 6)
    return ok


def part_d():
    check("table: totals 24/24/18, (m1,m2)=(10,14),(10,14),(7,11), m2-m1=4, each total exceeds (5-1)^2=16",
          table_consistency(TABLE))
    # Centre moments, t = q/h^3, W = 3+2t.
    def centre(t):
        W = 3 + 2 * t
        E = (Fr(9, 4) + 6 * t) / (W * W)
        F = 9 * t / (2 * W ** 3)
        D = -2 * ((Fr(3, 2) - 2 * t) / W) ** 3
        return E, F, D

    ok_c = True
    for t in (Fr(1, 10), Fr(1, 2), Fr(3, 4), Fr(1, 3)):
        W = 3 + 2 * t
        S = [Fr(3, 2) / W, Fr(3, 2) / W, 2 * t / W]
        E, F, D = centre(t)
        ok_c &= sum(S) == 1 and e2(*S) == E and e3(*S) == F and 27 * F - 9 * E + 2 == D
    check("centre moments: S=diag(3/2,3/2,2t)/W, E,F,D formulas", ok_c)
    check("t=3/4 is the isotropic endpoint: E=1/3, F=1/27, D=0", centre(Fr(3, 4)) == (Fr(1, 3), Fr(1, 27), Fr(0)))

    def in_box(x, kE, kF, kD):
        # Exact rational t only here; box [k, k+1]/1e12.
        E, F, D = centre(x)
        return (Fr(kE, SCALE) <= E <= Fr(kE + 1, SCALE) and Fr(kF, SCALE) <= F <= Fr(kF + 1, SCALE)
                and Fr(kD, SCALE) <= D <= Fr(kD + 1, SCALE))

    t_abk = Fr(3, 4) - Fr(5, 1024)  # h^2 = 1/32 so 5h^2/32 = 5/1024
    r0 = TABLE["ABK"][0]
    check("ABK: t = 3/4 - 5/1024 < 3/4 and the orbit-size-1 row (E,F,D) matches the centre formulas",
          t_abk < Fr(3, 4) and in_box(t_abk, r0[2], r0[3], r0[4]))
    t_eq = Fr(1) / (Fr(28, 25) ** 3)
    r0 = TABLE["equal"][0]
    check("equal strengths: t = (25/28)^3 < 3/4 and the orbit-size-1 row matches the centre formulas",
          t_eq < Fr(3, 4) and in_box(t_eq, r0[2], r0[3], r0[4]))

    # Rational strength q = 541/131072, h = 1/sqrt(32): t = 541*sqrt(2)/1024 in Q(sqrt 2).
    t_rat = Q2(0, Fr(541, 1024))
    check("rational strength: t^2 = 541^2*2/1024^2 < 9/16", 541 ** 2 * 2 * 16 < 9 * 1024 ** 2)
    W = Q2(3) + 2 * t_rat
    Winv = W.inv()
    E = (Q2(Fr(9, 4)) + 6 * t_rat) * Winv * Winv
    F = 9 * t_rat * Winv * Winv * Winv * Fr(1, 2)
    a = (Q2(Fr(3, 2)) - 2 * t_rat) * Winv
    D = -2 * a * a * a
    r0 = TABLE["rational"][0]
    boxes = [(E, r0[2]), (F, r0[3]), (D, r0[4])]
    check("rational strength: Q(sqrt 2) centre E,F,D lie in the orbit-size-1 row boxes",
          all(v.cmp(Fr(k, SCALE)) >= 0 and v.cmp(Fr(k + 1, SCALE)) <= 0 for v, k in boxes))
    check("axial field/z at 0 is 3-4t > 0 for each case (t<3/4)", all(3 - 4 * t > 0 for t in (t_abk, t_eq)) and
          (Q2(3) - 4 * t_rat).sign() > 0)


# ------------------------------------------------------- Part E: tamper controls
def part_e():
    # Mutated identities must be rejected on some spectrum.
    spectra = [(Fr(a, a + b + c), Fr(b, a + b + c), Fr(c, a + b + c)) for a, b, c in triple_grid(6)]
    expect_fail("det = 27F - 9E + 3", all(det_direct(*t) == 27 * e3(*t) - 9 * e2(*t) + 3 for t in spectra))
    expect_fail("det = 27F - 9E + 2 with E replaced by e2 + 1/100",
                all(det_direct(*t) == 27 * e3(*t) - 9 * (e2(*t) + Fr(1, 100)) + 2 for t in spectra))
    expect_fail("flipped envelope: 27F >= 1-3r^2+2r^3 on rational-r spectra",
                all(27 * e3(*t) >= 1 - 3 * (1 - 3 * e2(*t)) + 2 * rat_sqrt(1 - 3 * e2(*t)) ** 3
                    for t in spectra if rat_sqrt(1 - 3 * e2(*t)) is not None and rat_sqrt(1 - 3 * e2(*t)) > 0
                    and 27 * e3(*t) != 1 - 3 * (1 - 3 * e2(*t)) + 2 * rat_sqrt(1 - 3 * e2(*t)) ** 3))
    expect_fail("segment F = (9E-1)/27",
                all(e3(Fr(1, 3), Fr(1, 3) + Fr(k, 90), Fr(1, 3) - Fr(k, 90))
                    == (9 * e2(Fr(1, 3), Fr(1, 3) + Fr(k, 90), Fr(1, 3) - Fr(k, 90)) - 1) / 27 for k in range(1, 30)))
    expect_fail("planar threshold at E=1/3 instead of 1/4: lower curve zero at r=1/3",
                1 - 3 * Fr(1, 9) - 2 * Fr(1, 27) == 0)
    # Tampered tetrahedral formula.
    expect_fail("tetra D = -2(3s-1)^3 replaced by +2(3s-1)^3",
                all(27 * e3(Fr(k, 9), Fr(k, 9), 1 - 2 * Fr(k, 9)) - 9 * e2(Fr(k, 9), Fr(k, 9), 1 - 2 * Fr(k, 9)) + 2
                    == 2 * (3 * Fr(k, 9) - 1) ** 3 for k in range(1, 4)))
    expect_fail("tetra threshold w=1/5 gives q=1",
                72 * Fr(1, 25) * Fr(4, 5) ** 4 / (1 + 2 * Fr(1, 25)) ** 3 == 1)
    # Tampered tables.
    bad = {k: list(v) for k, v in TABLE.items()}
    r = bad["ABK"][0]
    bad["ABK"][0] = (r[0], r[1], r[2], r[3], +20575)
    expect_fail("ABK centre D sign flipped", table_consistency(bad))
    bad = {k: list(v) for k, v in TABLE.items()}
    r = bad["equal"][4]
    bad["equal"][4] = (r[0], r[1], r[2], r[3] + 10 ** 6, r[4])
    expect_fail("equal-strength row F perturbed by 1e-6", table_consistency(bad))
    bad = {k: list(v) for k, v in TABLE.items()}
    r = bad["rational"][3]
    bad["rational"][3] = (r[0], 2, r[2], r[3], r[4])
    expect_fail("rational row index changed 1 -> 2", table_consistency(bad))
    bad = {k: list(v) for k, v in TABLE.items()}
    bad["equal"].append((1, 2, 1, 1, 1))
    expect_fail("equal case with a spurious extra equilibrium", table_consistency(bad))
    # Tampered Q(sqrt2) strength: t=541/1024*sqrt2 -> 542.
    t_bad = Q2(0, Fr(542, 1024))
    Wb = (Q2(3) + 2 * t_bad).inv()
    Eb = (Q2(Fr(9, 4)) + 6 * t_bad) * Wb * Wb
    r0 = TABLE["rational"][0]
    expect_fail("rational strength 541 -> 542 moves centre E out of its box",
                Eb.cmp(Fr(r0[2], SCALE)) >= 0 and Eb.cmp(Fr(r0[2] + 1, SCALE)) <= 0)


def main():
    print("trace-one 3x3 Gram moment diagram: exact verification")
    part_a()
    part_b()
    part_c()
    part_d()
    part_e()
    print("all %d checks passed" % COUNT["checks"])


if __name__ == "__main__":
    main()
