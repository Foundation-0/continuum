#!/usr/bin/env python3
"""Independent attack on the unregistered conjecture A_min ~ A_- * exp((2/3)*sqrt(c1/Ec)).

Zero shared code with the original study: stdlib only (math, decimal, fractions).
No bare asserts: every check goes through check() and failures set a non-zero exit.

Layers:
  S (exact, fractions): balance identity, horizon identities, a=0 reduction of c1,
     charged constraint boundary s^2(r_-) = (E - 4 c1)/6.
  N (decimal, 50 digits): c1(Q,a) and A_-(Q,a) by own Gauss-Legendre quadrature,
     checked against the published table; exact RN link r(K) = 1 - d cos v with
     v - d sin v = 1/K (coefficients c1, c2 extracted and checked against the
     analytic series); exact homogeneous wall link W(phi) = -(4/3) ln cos(w phi/2)
     checked against its series; exact K(phi); balance residuals on a grid;
     cross-checks against the published computed A_min values.

Scope (honest): the exact GR link holds for a = 0 (Reissner-Nordstrom) under the
original derivation's own heuristic (proper time 1/|K| from the inner horizon).
The exact wall link holds for the homogeneous uncharged reduction. Every case
with an inner horizon mixes charge and/or spin, so no published case is fully
exact; spin enters at next-to-leading order through c2(Q,a), which the original
derivation does not compute, so it is bracketed and the sensitivity reported.
"""
import json
import math
import sys
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 50
D = Decimal
ZERO = D(0)
ONE = D(1)
PI = D("3.14159265358979323846264338327950288419716939937510582097494459230781640628620899")

FAILURES = []


def check(name, ok, detail=""):
    if not ok:
        FAILURES.append(name + (": " + detail if detail else ""))
    return ok


# ---------------------------------------------------------------- decimal trig

def _reduce(x):
    """Reduce x modulo 2*pi into [-pi, pi]."""
    two_pi = 2 * PI
    q = (x / two_pi).to_integral_value(rounding="ROUND_HALF_EVEN")
    r = x - q * two_pi
    if r > PI:
        r -= two_pi
    elif r < -PI:
        r += two_pi
    return r


def dsin(x):
    x = _reduce(x)
    term = x
    total = x
    x2 = x * x
    n = 1
    while True:
        term = -term * x2 / D((2 * n) * (2 * n + 1))
        total += term
        if abs(term) < D("1e-48"):
            return +total
        n += 1
        if n > 200:
            return +total


def dcos(x):
    x = _reduce(x)
    term = ONE
    total = ONE
    x2 = x * x
    n = 1
    while True:
        term = -term * x2 / D((2 * n - 1) * (2 * n))
        total += term
        if abs(term) < D("1e-48"):
            return +total
        n += 1
        if n > 200:
            return +total


def darccos(y):
    """arccos in [0, pi] by safeguarded Newton on cos."""
    if y >= 1:
        return ZERO
    if y <= -1:
        return PI
    v = D(repr(math.acos(float(y))))
    lo, hi = ZERO, PI
    for _ in range(80):
        f = dcos(v) - y
        if f > 0:
            lo = v
        else:
            hi = v
        deriv = -dsin(v)
        step = f / deriv if deriv != 0 else ZERO
        nv = v - step
        if not (lo < nv < hi):
            nv = (lo + hi) / 2
        if abs(nv - v) < D("1e-46"):
            v = nv
            break
        v = nv
    return +v


def dexp(x):
    return x.exp()


def dln(x):
    return x.ln()


# ---------------------------------------------------------------- quadrature

def leggauss(n):
    """Gauss-Legendre nodes and weights on [-1, 1], computed in decimal."""
    nodes = []
    weights = []
    for i in range(1, n + 1):
        x = D(repr(math.cos(math.pi * (i - 0.25) / (n + 0.5))))
        for _ in range(100):
            p0, p1 = ONE, x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x = x - dx
            if abs(dx) < D("1e-46"):
                break
        p0, p1 = ONE, x
        for k in range(2, n + 1):
            p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
        dp = n * (x * p1 - p0) / (x * x - 1)
        nodes.append(x)
        weights.append(2 / ((1 - x * x) * dp * dp))
    return nodes, weights


_GN, _GW = leggauss(64)


def average_over_c(fn):
    """(1/2) * integral of fn(c) over c in [-1, 1]."""
    total = ZERO
    for x, w in zip(_GN, _GW):
        total += w * fn(x)
    return total / 2


# ---------------------------------------------------------------- Kerr-Newman data

def kn_data(Q, a):
    """d, r_minus, A_minus/4pi for M = 1. Requires Q^2 + a^2 < 1."""
    Q, a = D(str(Q)), D(str(a))
    d2 = ONE - Q * Q - a * a
    if d2 <= 0:
        return None
    d = d2.sqrt()
    rm = ONE - d
    A = rm * rm + a * a
    return d, rm, A


def c1_integrand(Q, a, c, tilt=True):
    """The c1 integrand of CHARGE_AND_SPIN.md section 3 (their definition)."""
    Q, a = D(str(Q)), D(str(a))
    d, rm, A = kn_data(Q, a)
    q = ONE - c * c
    Sig = rm * rm + a * a * c * c
    growth = (2 * rm + d * a * a * q / A) * d / (2 * Sig * A)
    if not tilt:
        return growth
    return growth - a ** 4 * q * c * c / (2 * Sig ** 3)


def c1_of(Q, a, tilt=True):
    return average_over_c(lambda c: c1_integrand(Q, a, c, tilt))


# ---------------------------------------------------------------- exact RN link (a = 0)

def rn_radius_of_K(Q, K):
    """Exact r(K) for a = 0 under the proper-time heuristic tau = 1/K.

    tau(delta) = integral of dr/sqrt(-f) from r_- to r_- + delta equals
    v - d sin v with r = 1 - d cos v (closed form). Returns None if K < 1/pi.
    """
    data = kn_data(Q, 0)
    if data is None:
        return None
    d, rm, _A = data
    K = D(str(K))
    target = ONE / K
    if target > PI:
        return None
    lo, hi = ZERO, PI
    v = target / rm if rm > 0 else PI / 2
    if v <= 0 or v >= PI:
        v = PI / 2
    for _ in range(100):
        f = v - d * dsin(v) - target
        if f > 0:
            hi = v
        else:
            lo = v
        deriv = ONE - d * dcos(v)
        nv = v - f / deriv if deriv > 0 else (lo + hi) / 2
        if not (lo < nv < hi):
            nv = (lo + hi) / 2
        if abs(nv - v) < D("1e-46"):
            v = nv
            break
        v = nv
    return ONE - d * dcos(v)


def rn_log_area(Q, K):
    """Exact ln(A/A_-) on the constant-K slice heuristic, a = 0."""
    data = kn_data(Q, 0)
    r = rn_radius_of_K(Q, K)
    if r is None:
        return None
    _d, rm, _A = data
    return 2 * dln(r / rm)


def rn_coefficients_analytic(Q):
    """Analytic series of the exact RN link: ln(A/A_-) = c1/K^2 + c2/K^4 + O(K^-6)."""
    d, rm, _A = kn_data(Q, 0)
    c1 = d / rm ** 3
    c2 = -7 * d * d / (12 * rm ** 6) - d / (12 * rm ** 5)
    return c1, c2


def richardson_coefficients(Q, Ks):
    """Extract c1, c2, c3 from exact-link values at three large K by solving the
    3x3 Vandermonde-like system in powers of 1/K^2."""
    rows = []
    for K in Ks:
        g = rn_log_area(Q, K)
        if g is None:
            return None
        x = ONE / (D(str(K)) * D(str(K)))
        rows.append((x, g))
    # solve sum_j c_j x_i^j = g_i for j = 1..3
    n = 3
    M = [[rows[i][0] ** (j + 1) for j in range(n)] + [rows[i][1]] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col] / pv
                for cc in range(col, n + 1):
                    M[r][cc] -= fac * M[col][cc]
    return [M[i][n] / M[i][i] for i in range(n)]


# ---------------------------------------------------------------- wall link and K(phi)

def w_of(Ec):
    return (D(2) / (3 * D(str(Ec)))).sqrt()


def K_of_phi(phi, Ec):
    """Exact K(phi) from K^2 = (3/2) E (1 - E/Ec), E = Ec sin^2(w phi)."""
    Ec = D(str(Ec))
    w = w_of(Ec)
    return -(D(3) / 4) * w * Ec * dsin(2 * w * D(str(phi)))


def absK_of_phi(phi, Ec):
    return abs(K_of_phi(phi, Ec))


def W_exact(phi, Ec):
    """Exact homogeneous uncharged wall growth: -(4/3) ln cos(w phi / 2)."""
    w = w_of(Ec)
    x = w * D(str(phi)) / 2
    return -(D(4) / 3) * dln(dcos(x))


def W_series(phi, Ec):
    """Series of W_exact: phi^2/(9 Ec) + phi^4/(324 Ec^2) + O(phi^6)."""
    phi = D(str(phi))
    Ec = D(str(Ec))
    return phi * phi / (9 * Ec) + phi ** 4 / (324 * Ec * Ec)


# ---------------------------------------------------------------- balances

def two_term_min(c1, Ec):
    """Exact minimum of c1/x + x/(9 Ec) over x = phi^2 > 0."""
    c1, Ec = D(str(c1)), D(str(Ec))
    return (D(2) / 3) * (c1 / Ec).sqrt()


def balance_min(L, phi_lo, phi_hi, scans=240):
    """Scan then golden-section refine the minimum of L(phi) on (phi_lo, phi_hi).
    L may return None (outside domain); those points count as +infinity."""
    best_phi, best_val = None, None
    prev_phi, prev_val = None, None
    grid = []
    for i in range(scans + 1):
        t = D(i) / D(scans)
        phi = phi_lo * (phi_hi / phi_lo) ** t
        v = L(phi)
        grid.append((phi, v))
    for i, (phi, v) in enumerate(grid):
        if v is None:
            continue
        if best_val is None or v < best_val:
            best_phi, best_val = phi, v
            best_i = i
    if best_val is None:
        return None, None
    lo = grid[max(0, best_i - 1)][0]
    hi = grid[min(scans, best_i + 1)][0]
    gr = (D(5).sqrt() - 1) / 2
    a, b = lo, hi
    c = b - gr * (b - a)
    d = a + gr * (b - a)
    fc, fd = L(c), L(d)
    for _ in range(120):
        if fc is None:
            fc = D("1e30")
        if fd is None:
            fd = D("1e30")
        if fc < fd:
            b, d, fd = d, c, fc
            c = b - gr * (b - a)
            fc = L(c)
        else:
            a, c, fc = c, d, fd
            d = a + gr * (b - a)
            fd = L(d)
        if abs(b - a) < D("1e-40") * (abs(a) + abs(b) + 1):
            break
    phi = (a + b) / 2
    v = L(phi)
    if v is None or (best_val is not None and best_val < v):
        return best_phi, best_val
    return phi, v


def make_balance_A(Q, Ec):
    """GR link exact (a=0), wall at leading order: GR_exact(|K(phi)|) + phi^2/(9Ec)."""
    EcD = D(str(Ec))

    def L(phi):
        K = absK_of_phi(phi, EcD)
        if K <= 0:
            return None
        g = rn_log_area(Q, K)
        if g is None:
            return None
        p = D(str(phi))
        return g + p * p / (9 * EcD)
    return L


def make_balance_B(c1, Ec):
    """GR at leading order in the exact K(phi), wall exact: c1/K^2 + W_exact(phi)."""
    c1D = D(str(c1))

    def L(phi):
        K = absK_of_phi(phi, Ec)
        if K <= 0:
            return None
        w = w_of(Ec)
        if w * D(str(phi)) >= PI:
            return None
        return c1D / (K * K) + W_exact(phi, Ec)
    return L


def make_balance_E(c1, Ec):
    """Identification only: GR leading but in the exact K(phi), wall leading in phi.
    Isolates the error of the phi = |K| identification in the GR term."""
    c1D = D(str(c1))

    def L(phi):
        K = absK_of_phi(phi, Ec)
        if K <= 0:
            return None
        p = D(str(phi))
        return c1D / (K * K) + p * p / (9 * D(str(Ec)))
    return L


def make_balance_D(c1, c2, Ec):
    """Extended model with unknown c2: c1/K^2 + c2/K^4 + W_exact(phi).

    The c2/K^4 term is an asymptotic expansion valid only at large K, so the
    minimization is restricted to K^2 >= 4 c1 (where c1/K^2 <= 1/4); outside
    that domain the model is meaningless (with c2 < 0 it is unbounded below).
    """
    c1D, c2D = D(str(c1)), D(str(c2))

    def L(phi):
        K = absK_of_phi(phi, Ec)
        if K <= 0 or K * K < 4 * c1D:
            return None
        w = w_of(Ec)
        if w * D(str(phi)) >= PI:
            return None
        K2 = K * K
        return c1D / K2 + c2D / (K2 * K2) + W_exact(phi, Ec)
    return L


def phi_domain(Ec):
    """Phase domain (0, pi/w) where W_exact is finite."""
    w = w_of(Ec)
    return D("1e-12") / w, PI / w * (1 - D("1e-12"))


# ---------------------------------------------------------------- published data

# CHARGE_AND_SPIN.md section 3: (Q, a, A_-/4pi, c1, err@30, err@100, err@1000,
# err@1e5 in percent of formula/computed - 1, log-ratio at 1e7)
PUB_SECTION3 = [
    ("0.9", "0.1", "0.3415", "2.152", 0.9, 0.2, 0.0, 0.0, "1.000"),
    ("0.7", "0.3", "0.2139", "8.966", 0.6, -0.5, -0.2, 0.0, "1.001"),
    ("0.5", "0.5", "0.3358", "6.396", 1.1, -0.1, -0.1, 0.0, "1.001"),
    ("0.2", "0.9", "1.1854", "0.2325", -0.3, -0.3, -0.1, 0.0, "1.003"),
    ("0", "0.6", "0.4000", "4.712", -3.2, -2.5, -0.8, 0.0, "1.013"),
    ("0", "0.3", "0.0921", "218.6", 108.0, 26.0, -0.9, -0.5, "1.071"),
]

# CHARGE_AND_SPIN.md section 4: (Q, a, Ec, smallest A/4pi computed, formula A/4pi)
PUB_SECTION4 = [
    ("0.9", "0.1", "30", "0.4046", "0.4082"),
    ("0.9", "0.1", "100", "0.3758", "0.3766"),
    ("0.5", "0.5", "30", "0.4517", "0.4568"),
    ("0.5", "0.5", "100", "0.3980", "0.3975"),
    ("0.5", "0.5", "300", "0.3709", "0.3701"),
    ("0.2", "0.9", "30", "1.2615", "1.2571"),
    ("0.2", "0.9", "100", "1.2274", "1.2241"),
    ("0", "0.6", "30", "0.5382", "0.5210"),
    ("0", "0.6", "100", "0.4742", "0.4623"),
]


def fmt(x, sig=12):
    """Deterministic string for a Decimal, scientific notation."""
    if x is None:
        return None
    x = +x
    if x == 0:
        return "0e0"
    sign = "-" if x < 0 else ""
    x = abs(x)
    exp = x.adjusted()
    mant = x.scaleb(-exp)
    m = mant.quantize(D(1).scaleb(-(sig - 1)), rounding="ROUND_HALF_EVEN")
    if m >= 10:
        m = m / 10
        exp += 1
    return sign + str(m) + "e" + str(exp)


# ---------------------------------------------------------------- exact layer (fractions)

def layer_symbolic():
    out = {}
    # S1: balance identity c1/x + x/(9Ec) - (2/3)sqrt(c1/Ec) = (x - 3 sqrt(Ec c1))^2/(9 Ec x)
    ok = True
    cases = [(Fraction(2), Fraction(8)), (Fraction(3), Fraction(12)),
             (Fraction(2), Fraction(32)), (Fraction(8), Fraction(2)),
             (Fraction(5), Fraction(20)), (Fraction(1), Fraction(4))]
    for c1, Ec in cases:
        r1 = Ec * c1
        r2 = c1 / Ec
        n1n, n1d = math.isqrt(r1.numerator), math.isqrt(r1.denominator)
        n2n, n2d = math.isqrt(r2.numerator), math.isqrt(r2.denominator)
        if n1n * n1n != r1.numerator or n1d * n1d != r1.denominator:
            ok = False
            continue
        if n2n * n2n != r2.numerator or n2d * n2d != r2.denominator:
            ok = False
            continue
        sqrt_ec_c1 = Fraction(n1n, n1d)
        sqrt_c1_ec = Fraction(n2n, n2d)
        for x in (Fraction(1, 3), Fraction(1), Fraction(7, 2), Fraction(20)):
            lhs = c1 / x + x / (9 * Ec) - Fraction(2, 3) * sqrt_c1_ec
            rhs = (x - 3 * sqrt_ec_c1) ** 2 / (9 * Ec * x)
            if lhs != rhs:
                ok = False
        # minimum value and location
        xstar = 3 * sqrt_ec_c1
        minval = c1 / xstar + xstar / (9 * Ec)
        if minval != Fraction(2, 3) * sqrt_c1_ec:
            ok = False
        if xstar * xstar != 9 * Ec * c1:
            ok = False
    check("S1 balance identity exact (fractions)", ok)
    out["S1_balance_identity"] = "pass" if ok else "fail"

    # S2: horizon identities with rational (Q, a, d): (2/7, 3/7, 6/7)
    Q, a, d = Fraction(2, 7), Fraction(3, 7), Fraction(6, 7)
    rm = 1 - d
    ok = (rm * rm - 2 * rm + Q * Q + a * a == 0)
    ok = ok and (Q * Q + a * a + d * d == 1)
    A = rm * rm + a * a
    ok = ok and (A == Fraction(1, 49) + Fraction(9, 49))
    check("S2 horizon identities exact", ok)
    out["S2_horizon_identities"] = "pass" if ok else "fail"

    # S3: a = 0 reduction of the c1 integrand to d/r_-^3 (exact, constant in c)
    Q, d = Fraction(3, 5), Fraction(4, 5)
    rm = 1 - d
    A = rm * rm
    ok = True
    for c in (Fraction(0), Fraction(1, 2), Fraction(9, 10), Fraction(1)):
        q = 1 - c * c
        Sig = rm * rm
        growth = (2 * rm + d * 0 * q / A) * d / (2 * Sig * A)
        tilt = 0
        if growth - tilt != d / rm ** 3:
            ok = False
    check("S3 a=0 c1 integrand reduces to d/r_-^3", ok)
    out["S3_a0_reduction"] = "pass" if ok else "fail"

    # S4: charged constraint at r_-: s^2 = (E - 4 c1)/6 exactly (a = 0)
    ok = True
    for Q, d in ((Fraction(3, 5), Fraction(4, 5)), (Fraction(5, 13), Fraction(12, 13)),
                 (Fraction(8, 17), Fraction(15, 17)), (Fraction(7, 25), Fraction(24, 25))):
        rm = 1 - d
        Q2 = 2 * rm - rm * rm  # from r_-^2 - 2 r_- + Q^2 = 0
        if Q * Q != Q2:
            ok = False
            continue
        c1 = d / rm ** 3
        # 2/r^2 - 2Q^2/r^4 at r = r_-
        cur = 2 / rm ** 2 - 2 * Q2 / rm ** 4
        if cur != -4 * c1:
            ok = False
        # constraint: 2/r^2 + E = 6 s^2 + 2 Q^2/r^4  =>  6 s^2 = E + 2/r^2 - 2Q^2/r^4
        E = Fraction(7)
        s2 = (E + cur) / 6
        if s2 != (E - 4 * c1) / 6:
            ok = False
    check("S4 charged boundary s^2(r_-) = (E - 4c1)/6 exact", ok)
    out["S4_charged_boundary"] = "pass" if ok else "fail"
    return out


# ---------------------------------------------------------------- numeric layers

def layer_c1_table():
    """c1(Q,a) and A_-(Q,a) by own quadrature against the published table."""
    rows = []
    ok_c1 = True
    ok_A = True
    for Q, a, A_pub, c1_pub, *_ in PUB_SECTION3:
        d, rm, A = kn_data(Q, a)
        c1 = c1_of(Q, a)
        rel_A = abs(A / D(A_pub) - 1)
        rel_c1 = abs(c1 / D(c1_pub) - 1)
        ok_A = ok_A and rel_A < D("5e-4")
        ok_c1 = ok_c1 and rel_c1 < D("5e-4")
        rows.append({"Q": Q, "a": a, "A_minus_4pi": fmt(A), "A_pub": A_pub,
                     "rel_err_A": fmt(rel_A, 3), "c1": fmt(c1), "c1_pub": c1_pub,
                     "rel_err_c1": fmt(rel_c1, 3)})
    check("N1 c1(Q,a) quadrature matches published table", ok_c1)
    check("N2 A_-(Q,a) matches published table", ok_A)

    # a = 0 grid against the closed form c1 = d/r_-^3
    ok_a0 = True
    a0_rows = []
    for Q in ("0.3", "0.5", "0.9", "0.99"):
        d, rm, A = kn_data(Q, 0)
        c1q = c1_of(Q, 0)
        c1_closed = d / rm ** 3
        rel = abs(c1q / c1_closed - 1)
        ok_a0 = ok_a0 and rel < D("1e-30")
        a0_rows.append({"Q": Q, "c1_quadrature": fmt(c1q), "c1_closed": fmt(c1_closed),
                        "rel_err": fmt(rel, 3)})
    check("N3 a=0 quadrature matches closed form d/r_-^3", ok_a0)
    return rows, a0_rows


def layer_formula_column():
    """The conjectured formula against the published 'Formula of section 3' column."""
    rows = []
    ok = True
    for Q, a, Ec, _small, formula_pub in PUB_SECTION4:
        d, rm, A = kn_data(Q, a)
        c1 = c1_of(Q, a)
        pred = two_term_min(c1, Ec)
        F = A * dexp(pred)
        rel = abs(F / D(formula_pub) - 1)
        ok = ok and rel < D("8e-4")
        rows.append({"Q": Q, "a": a, "Ec": Ec, "formula_mine": fmt(F),
                     "formula_pub": formula_pub, "rel_err": fmt(rel, 3)})
    check("N4 formula reproduces published formula column", ok)
    return rows


def layer_exact_rn_link():
    """Exact RN link: coefficients against analytic series; K(phi) and W series."""
    rows = []
    ok_c1 = True
    ok_c2 = True
    for Q in ("0.3", "0.5", "0.9"):
        c1a, c2a = rn_coefficients_analytic(Q)
        coeffs = richardson_coefficients(Q, (D("1e6"), D("2e6"), D("4e6")))
        if coeffs is None:
            ok_c1 = ok_c2 = False
            continue
        c1n, c2n, c3n = coeffs
        rel1 = abs(c1n / c1a - 1)
        rel2 = abs(c2n / c2a - 1) if c2a != 0 else abs(c2n)
        ok_c1 = ok_c1 and rel1 < D("1e-18")
        ok_c2 = ok_c2 and rel2 < D("1e-12")
        rows.append({"Q": Q, "c1_analytic": fmt(c1a), "c1_numeric": fmt(c1n),
                     "rel_err_c1": fmt(rel1, 3), "c2_analytic": fmt(c2a),
                     "c2_numeric": fmt(c2n), "rel_err_c2": fmt(rel2, 3),
                     "c3_numeric": fmt(c3n)})
    check("N5 exact RN link c1 matches d/r_-^3", ok_c1)
    check("N6 exact RN link c2 matches analytic series", ok_c2)

    # K(phi) identification: |K| = phi (1 - (4/9) phi^2/Ec + O(phi^4))
    ok_K = True
    for Ec in ("30", "1000"):
        EcD = D(Ec)
        phi = D("1e-3") * EcD.sqrt()
        K = absK_of_phi(phi, EcD)
        resid = K / phi - 1 + (D(4) / 9) * phi * phi / EcD
        scale = phi ** 4 / (EcD * EcD)
        ok_K = ok_K and abs(resid) < 50 * scale
    check("N7 K(phi) identification error coefficient 4/9", ok_K)

    # W series: W_exact - phi^2/(9Ec) - phi^4/(324 Ec^2) = O(phi^6/Ec^3)
    ok_W = True
    for Ec in ("30", "1000"):
        EcD = D(Ec)
        phi = D("1e-2") * EcD.sqrt()
        resid = W_exact(phi, EcD) - W_series(phi, EcD)
        scale = phi ** 6 / (EcD ** 3)
        ok_W = ok_W and abs(resid) < 50 * scale
    check("N8 wall link series phi^2/(9Ec) + phi^4/(324Ec^2)", ok_W)
    return rows


def layer_balances():
    """Balance residuals on the grid; regime map; spin sensitivity."""
    grid_rows = []
    Ec_grid = ("3", "10", "30", "100", "300", "1000", "10000", "100000", "1000000", "10000000")
    for Q in ("0.3", "0.5", "0.9"):
        d, rm, A = kn_data(Q, 0)
        c1 = d / rm ** 3
        for Ec in Ec_grid:
            EcD = D(Ec)
            tt = two_term_min(c1, EcD)
            lo, hi = phi_domain(EcD)
            # balance A: GR exact + wall leading
            LA = make_balance_A(Q, EcD)
            phiA, minA = balance_min(LA, lo, hi)
            # balance B: GR leading in exact K(phi) + wall exact
            LB = make_balance_B(c1, EcD)
            phiB, minB = balance_min(LB, lo, hi)
            # balance E: identification only
            LE = make_balance_E(c1, EcD)
            phiE, minE = balance_min(LE, lo, hi)
            eps = (c1 / EcD).sqrt()
            row = {"Q": Q, "a": "0", "Ec": Ec, "c1": fmt(c1),
                   "eps_sqrt_c1_over_Ec": fmt(eps),
                   "two_term_min": fmt(tt),
                   "Ec_over_4c1": fmt(EcD / (4 * c1)),
                   "domain_Ec_ge_4c1": bool(EcD >= 4 * c1)}
            if minA is not None:
                row["resid_A_GR_exact"] = fmt(minA - tt)
                row["resid_A_rel"] = fmt((minA - tt) / tt)
                row["phi_at_min_A"] = fmt(phiA)
            if minB is not None:
                row["resid_B_wall_exact"] = fmt(minB - tt)
                row["resid_B_rel"] = fmt((minB - tt) / tt)
            if minE is not None:
                row["resid_E_ident_only_rel"] = fmt((minE - tt) / tt)
                row["resid_E_over_eps"] = fmt((minE - tt) / tt / eps)
            grid_rows.append(row)

    # spin grid: c1 decomposition and c2-bracketed extended balance
    spin_rows = []
    for Q, a in (("0.9", "0.001"), ("0.9", "0.01"), ("0.9", "0.1"),
                 ("0.5", "0.001"), ("0.5", "0.01"), ("0.5", "0.5"),
                 ("0", "0.3"), ("0", "0.6"), ("0.2", "0.9"), ("0.7", "0.3")):
        d, rm, A = kn_data(Q, a)
        c1_full = c1_of(Q, a, tilt=True)
        c1_growth = c1_of(Q, a, tilt=False)
        c1_tilt = c1_full - c1_growth
        for Ec in ("30", "1000", "1000000"):
            EcD = D(Ec)
            tt = two_term_min(c1_full, EcD)
            lo, hi = phi_domain(EcD)
            entry = {"Q": Q, "a": a, "Ec": Ec, "c1": fmt(c1_full),
                     "c1_growth_part": fmt(c1_growth), "c1_tilt_part": fmt(c1_tilt),
                     "two_term_min": fmt(tt),
                     "Ec_over_4c1": fmt(EcD / (4 * c1_full))}
            # c2 bracket: 0, -c1^2/4, +c1^2/4 (a=0 exact value is near -7/12 c1^2)
            res = {}
            for tag, c2 in (("c2_0", ZERO), ("c2_minus_q", -c1_full ** 2 / 4),
                            ("c2_plus_q", c1_full ** 2 / 4),
                            ("c2_a0_like", -7 * c1_full ** 2 / 12)):
                LD = make_balance_D(c1_full, c2, EcD)
                _phi, mn = balance_min(LD, lo, hi)
                if mn is not None:
                    res[tag] = fmt((mn - tt) / tt)
            entry["extended_balance_rel_residuals"] = res
            spin_rows.append(entry)
    return grid_rows, spin_rows


def layer_published_residuals():
    """Residuals of the published computed A_min against the formula."""
    rows = []
    for Q, a, Ec, small_pub, _f in PUB_SECTION4:
        d, rm, A = kn_data(Q, a)
        c1 = c1_of(Q, a)
        pred = two_term_min(c1, Ec)
        small = D(small_pub)
        R = dln(small / A) / pred
        rows.append({"Q": Q, "a": a, "Ec": Ec, "A_minus_4pi": fmt(A),
                     "c1": fmt(c1), "predicted_log": fmt(pred),
                     "computed_log": fmt(dln(small / A)),
                     "R_pub_log_ratio": fmt(R),
                     "R_minus_1": fmt(R - 1),
                     "eps": fmt((c1 / D(Ec)).sqrt()),
                     "Ec_over_4c1": fmt(D(Ec) / (4 * c1))})
    # section 3 error columns reconstructed: err = formula/computed - 1
    recon = []
    for Q, a, _A, _c1, e30, e100, e1000, e1e5, lr in PUB_SECTION3:
        d, rm, A = kn_data(Q, a)
        c1 = c1_of(Q, a)
        entry = {"Q": Q, "a": a, "c1_mine": fmt(c1), "log_ratio_1e7_pub": lr}
        for tag, err, Ec in (("30", e30, "30"), ("100", e100, "100"),
                             ("1000", e1000, "1000"), ("1e5", e1e5, "100000")):
            pred = two_term_min(c1, Ec)
            # computed = formula / (1 + err/100); log residual:
            dlog = -dln(1 + D(str(err)) / 100)
            entry["R_recon_" + tag] = fmt(1 + dlog / pred)
        recon.append(entry)
    return rows, recon


def layer_boundary_scan():
    """Where is the required E maximized over r in [r_-, r_+]? (a = 0)"""
    rows = []
    ok = True
    for Q in ("0.3", "0.5", "0.9", "0.99"):
        d, rm, _A = kn_data(Q, 0)
        rp = 1 + d
        Q2 = 2 * rm - rm * rm
        best_r, best_E = None, None
        for i in range(2001):
            r = rm + (rp - rm) * D(i) / 2000
            need = 2 * (Q2 - r * r) / r ** 4
            if best_E is None or need > best_E:
                best_E, best_r = need, r
        at_rm = 2 * (Q2 - rm * rm) / rm ** 4
        c1 = d / rm ** 3
        ok = ok and abs(best_r - rm) < (rp - rm) / 100 and abs(best_E - 4 * c1) / (4 * c1) < D("1e-3")
        rows.append({"Q": Q, "argmax_r": fmt(best_r), "r_minus": fmt(rm),
                     "max_required_E": fmt(best_E), "4c1": fmt(4 * c1)})
    check("N9 required E is maximized at r_- and equals 4c1", ok)
    return rows


# ---------------------------------------------------------------- main

def main():
    out = {}
    out["S"] = layer_symbolic()
    c1_rows, a0_rows = layer_c1_table()
    out["N_c1_table"] = c1_rows
    out["N_a0_closed_form"] = a0_rows
    out["N_formula_column"] = layer_formula_column()
    out["N_exact_rn_link"] = layer_exact_rn_link()
    grid_rows, spin_rows = layer_balances()
    out["N_balance_grid_a0"] = grid_rows
    out["N_spin_grid"] = spin_rows
    pub_rows, recon_rows = layer_published_residuals()
    out["N_published_residuals"] = pub_rows
    out["N_section3_reconstructed"] = recon_rows
    out["N_boundary_scan"] = layer_boundary_scan()
    out["failures"] = FAILURES
    out["status"] = "pass" if not FAILURES else "fail"
    sys.stdout.write(json.dumps(out, indent=1, sort_keys=True) + "\n")
    return 0 if not FAILURES else 1


if __name__ == "__main__":
    sys.exit(main())
