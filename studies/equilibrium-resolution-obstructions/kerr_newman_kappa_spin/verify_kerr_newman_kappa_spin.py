"""Size of the first bounce of a charged, spinning clock-wall interior: next order, with spin.

    ln(A_min/A_-) = (2/3) e (1 + kappa e + ...),  e = sqrt(c1/E_c),
    kappa(a, Q, E_c) = C(a, Q) + S(a, Q) ln(E_c/c1).

Standard library only.  Units G = c = M = 1, r = r_- (inner horizon), d = sqrt(1 - a^2 - Q^2), A = r^2 + a^2, x = 1/phi^2.

    python3 -I -B verify_kerr_newman_kappa_spin.py                  all checks, a live part of the full equations, and the controls
    python3 -I -B verify_kerr_newman_kappa_spin.py --control NAME   one planted error; exit status 1 means it was caught
    python3 -I -B verify_kerr_newman_kappa_spin.py --full           recompute every stored value of the full equations (long)
    python3 -I -B verify_kerr_newman_kappa_spin.py --write          the same, and write predictions.json (long)
"""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Fr
import json
import math
from multiprocessing import get_context
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
STORE = HERE / "predictions.json"
WORKERS = 4
FAILED = []


def check(ok, what):
    """Works under -O.  Records the failure; the exit status is set at the end."""
    print(("ok    " if ok else "FAIL  ") + what, flush=True)
    if not ok:
        FAILED.append(what)


# ------------------------------------------------------------------ closed forms: every average over cos(theta) is U + V B
def beta(a, r):
    """B = average of 1/Sigma over cos(theta), Sigma = r^2 + a^2 cos^2(theta)."""
    return math.atan2(a, r) / (a * r) if a else 1 / (r * r)


def tilt_uv(r, A):
    """average of a^4 sin^2 cos^2 / (2 Sigma^3): the tilt of the slice."""
    return 1 / (8 * A) + 1 / (16 * r**2), A / (16 * r**2) - Fr(1, 4)


def c1_uv(r, A, bad):
    d, t = 1 - r, tilt_uv(r, A)
    s = 0 if bad == "drop-tilt" else 1
    return -d**2 / (2 * A**2) - s * t[0], (1 - r**2) / (2 * A) - s * t[1]


def h_uv(r, A, bad):
    """phi^3 coefficient of the volume per unit z and unit solid angle: V/4pi = d/phi + h/phi^3 + ..."""
    d, Q2 = 1 - r, 2 * r - A
    if bad == "drop-coupling":
        return 0 * d, 0 * d
    s = -1 if bad == "spin-sign" else 1
    return d * (Q2 - s * 4 * r**2) / (4 * r**2 * A), d * Q2 / (4 * r**2)


U2 = {(-6, 1): (377, 2048), (-5, 0): (-25, 256), (-4, -1): (-15, 64), (-4, 0): (-361, 3072), (-3, -2): (3, 16), (-3, -1): (35, 384),
      (-2, -3): (-1, 16), (-2, -2): (7, 32), (-2, -1): (109, 480), (-1, -3): (-1, 8), (-1, -2): (-67, 96), (0, -4): (-1, 8),
      (0, -3): (9, 8), (0, -2): (-287, 1920), (1, -4): (1, 2), (1, -3): (-113, 48), (2, -4): (-3, 4), (2, -3): (839, 480),
      (3, -4): (1, 2), (4, -4): (-1, 8)}
V2 = {(-6, 2): (377, 2048), (-5, 1): (-25, 256), (-4, 0): (-15, 64), (-4, 1): (-123, 512), (-3, -1): (3, 16), (-3, 0): (5, 32),
      (-2, -2): (-1, 16), (-2, -1): (3, 8), (-2, 0): (37, 128), (-1, -2): (-1, 4), (-1, -1): (-3, 4), (0, -3): (1, 4), (0, -2): (3, 4),
      (0, -1): (3, 16), (1, -3): (-1, 2), (1, -2): (-1, 2), (2, -2): (1, 16), (3, -3): (1, 2), (4, -3): (-1, 4)}


def a2_uv(r, A):
    """second coefficient of area/A_- = 1 + c1 x + a2 x^2 + ...; keys are the powers of (r, A)."""
    return tuple(sum(Fr(*c) * r**i * A**j for (i, j), c in T.items()) for T in (U2, V2))


def point(a, Q, bad=None):
    """c1, c2, h and the geometry at one (a, Q)."""
    d = math.sqrt(1 - a * a - Q * Q)
    r = (a * a + Q * Q) / (1 + d)
    if bad == "outer-horizon":
        r, d = 1 + d, -d
    A, B = r * r + a * a, beta(a, r)
    val = lambda uv: float(uv[0]) + float(uv[1]) * B
    c1, h = val(c1_uv(r, A, bad)), val(h_uv(r, A, bad))
    if a > .05:
        c2 = val(a2_uv(r, A)) - c1 * c1 / 2
    else:                                                            # the closed form cancels badly for tiny a: average the density instead
        dens, w = series(r, a * a)[2], gauss(24)
        c2 = sum(q * sum(v * (r * r + a * a * (c * c))**k for k, v in dens.items()) for c, q in zip(*w)) / 2 - c1 * c1 / 2
    if bad == "old-c2":
        c2 = -7 * d * d / (12 * r**6) - d / (12 * r**5)
    if bad == "no-c2":
        c2 = 0.
    if bad == "abs-c1":
        c1 = abs(c1)
    return dict(a=a, Q=Q, d=d, r=r, A=A, c1=c1, c2=c2, h=h)


def log_slope(p, bad=None):
    s = p["h"] / (12 * p["d"] * p["c1"])
    return 2 * s if bad == "double-log" else s


def constant(p, I0, bad=None):
    c1, c2, h, d = p["c1"], p["c2"], p["h"], p["d"]
    I0 = {"no-I0": 0., "I0-sign": -I0}.get(bad, I0)
    lead = Fr(-1, 8) if bad != "no-quartic" else Fr(-1, 6)           # 1/24 from the wall alone, -1/6 from the coupling
    if bad == "no-c1-ninth":
        lead = Fr(1, 24)
    return float(lead) + c2 / (6 * c1 * c1) + h / (6 * d * c1) * (1 + math.log(3 * c1)) + I0 / (3 * d * c1)


def kappa(p, I0, Ec, bad=None):
    if bad == "constant-kappa":
        return 1.2
    return constant(p, I0, bad) + log_slope(p, bad) * math.log(Ec if bad == "unscaled-Ec" else Ec / p["c1"])


def I0_spinless(Q):
    """a = 0: I0 in elementary functions."""
    q = Q * Q
    d = math.sqrt(1 - q)
    p, R, s = q / (1 + d), 1 + d, (3 + math.sqrt(1 + 8 * d * d)) / 4
    e, g, G = poles(q), d * (3 * d - 1) / (4 * p**3), d * (3 * d + 1) / (4 * R**3)
    T = lambda y: e[0] * math.log(y) - sum(e[k] / (k * y**k) for k in range(1, 6))
    top = -d * d / (4 * p * p * (s - p)) + d * d / (4 * R * R * (R - s)) + g * math.log(s - p) + G * math.log(R - s) + T(s)
    low = d * d / (4 * p * p) * (2 / p - 3 / (2 * d)) + d / (8 * R * R) + g * math.log(d / (2 * p * p)) + G * math.log(2 * d) + T(p)
    return top - low


def poles(q):
    """coefficients of r^-1 ... r^-6 in -phi^2 V (dphi/dr) at a = 0"""
    return [-4 * (1 - q)**2 / q**3, 6 + 5 / q - 3 / q**2, -(22 + 2 / q), 19 + 7 * q, -12 * q, 2 * q * q]


# ------------------------------------------------------------------ exact series of the slice of constant K = -phi near r = r_-
def add(*ps):
    r = {}
    for p in ps:
        for k, v in p.items():
            r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v}


def mul(p, q):
    r = {}
    for i, u in p.items():
        for j, v in q.items():
            r[i + j] = r.get(i + j, 0) + u * v
    return {k: v for k, v in r.items() if v}


def sc(c, *ps):
    r = {0: c}
    for p in ps:
        r = mul(r, p)
    return r


def der(p):
    return {k - 1: k * v for k, v in p.items() if k}


def series(r, a2):
    """The slice sits at r_- + D1 x + D2 x^2.  Laurent polynomials in Sigma for the densities of c1, h and a2 (area to second order)."""
    d, A, h2 = 1 - r, r * r + a2, Fr(1, 2)
    S, a2c2, a2q = {1: 1}, {1: 1, 0: -r * r}, {0: A, 1: -1}          # Sigma, a^2 cos^2, a^2 sin^2
    qS2 = sc(4, a2c2, a2q)                                           # sin^2 (dSigma/dcos)^2
    D1 = {-1: d / 2}
    flux = sc(-d, add(mul(add({0: a2}, sc(-3, a2c2)), {-1: 1}), sc(-2, a2c2, a2q, {-2: 1})))   # d/dc of sin^2 Sigma D1'
    g = mul(add(sc(2 * r * d, D1), sc(-1, S, D1), flux), {-1: 1})
    p11 = mul(qS2, mul(der(D1), der(D1)))
    D2 = sc(1 / (2 * d), {-1: 1}, add(sc(2 * d, g), sc(-1, D1, D1, {0: 4 * d * r, 1: -1}), mul(S, p11)))
    p12, inv = mul(qS2, mul(der(D1), der(D2))), {1: 2 / d}
    t1 = sc(1 / (A * A), add(sc(4 * A * r, D1), sc(2 * d, a2q, D1)))
    t2 = sc(1 / (A * A), add(sc(4 * A * r, D2), sc(4 * r * r + 2 * A, D1, D1), mul(a2q, add(sc(2 * d, D2), sc(-1, D1, D1)))))
    T1 = sc(1 / (2 * d), p11, inv)
    T2 = add(sc(1 / (2 * d), inv, add(sc(2, p12), sc(-1, p11, D2, inv))), sc(1 / (4 * d * d), p11))
    e1, e2 = add(t1, sc(-1, T1)), add(t2, sc(-1, T2), sc(-1, t1, T1))
    return sc(h2, e1), g, add(sc(h2, e2), sc(-h2 / 4, e1, e1))


def average(p, r, a2):
    """exact average over cos(theta) of a Laurent polynomial in Sigma, as (U, V)"""
    A, lo, hi = r * r + a2, min(p), max(max(p), 1)
    I = {0: (Fr(1), Fr(0)), -1: (Fr(0), Fr(1))}
    for k in range(1, -lo):
        I[-k - 1] = tuple((u + (2 * k - 1) * v) / (2 * k * r * r) for u, v in zip((1 / A**k, 0), I[-k]))
    for k in range(1, hi + 1):
        I[k] = tuple((u + 2 * k * r * r * v) / (2 * k + 1) for u, v in zip((A**k, 0), I[k - 1]))
    return tuple(sum((c * I[k][j] for k, c in p.items()), Fr(0)) for j in (0, 1))


def rational_points():
    """r_- and a^2 rational with a^2 + Q^2 = r (2 - r), Q^2 > 0, plus four Kerr points"""
    out = [(Fr(n, 11), (2 - Fr(n, 11)) * Fr(n, 11) * Fr(m, 13)) for n in range(1, 11) for m in (1, 3, 5, 8, 11, 12)]
    return out + [(r, r * (2 - r)) for r in (Fr(1, 5), Fr(1, 3), Fr(2, 3), Fr(7, 8))]


def exact(bad=None):
    good = [0, 0, 0]
    pts = rational_points()
    for r, a2 in pts:
        A = r * r + a2
        dens = series(r, a2)
        good[0] += average(dens[0], r, a2) == c1_uv(r, A, bad)
        good[1] += average(dens[1], r, a2) == h_uv(r, A, bad)
        good[2] += average(dens[2], r, a2) == a2_uv(r, A)
    for n, what in zip(good, ("c1", "h", "a2")):
        check(n == len(pts), "exact: closed form of %s equals the average of the slice series at %d rational (r_-, a^2)" % (what, len(pts)))

    def slope(d):                                                    # a = 0: B = 1/r^2, A = r^2
        r = 1 - d
        c1, h = (u[0] + u[1] / r**2 for u in (c1_uv(r, r * r, bad), h_uv(r, r * r, bad)))
        if bad == "spinless-limit":
            h = c1 * (3 * d + 1) / 2
        if bad == "shifted-flip":
            h = c1 * (3 * d - Fr(11, 10)) / 2
        s = h / (12 * d * c1)
        return c1, h, 2 * s if bad == "double-log" else s
    ds = [Fr(n, 17) for n in range(1, 17)]
    check(all(slope(d)[0] == d / (1 - d)**3 for d in ds), "exact: a = 0 gives c1 = d/r_-^3")
    check(all(slope(d)[2] == (3 * d - 1) / (24 * d) for d in ds), "exact: a = 0 gives S = (3d - 1)/(24d)")
    check(all((lambda u, c: u[0] + u[1] / (1 - d)**2 - c * c / 2 == 3 * d * (2 * d - 1) / (4 * (1 - d)**6))(a2_uv(1 - d, (1 - d)**2), slope(d)[0])
              for d in ds), "exact: a = 0 gives c2 = 3d(2d - 1)/(4 r_-^6)")
    t = Fr(1, 3)
    check(slope(t)[2] == 0 and slope(t - Fr(1, 10**6))[2] < 0 < slope(t + Fr(1, 10**6))[2] and 1 - t * t == Fr(8, 9), "exact: at a = 0 the sign changes at d = 1/3, Q^2 = 8/9")
    check(all(h_uv(r, 2 * r, bad) == (-(1 - r) / (2 * r), 0) for r in ds), "exact: Q = 0 gives h/d = -1/(2 r_-), so S = -1/(24 r_- c1)")
    check(spinless_equation(bad), "exact: u = c1/phi^2 + c2/phi^4 + (phi^2/9 + h ln(phi^2)/(9d) + const)/E_c solves the a = 0 equation of the area, order by order")
    check(all(partial_fractions(r) for r in (Fr(1, 5), Fr(2, 7), Fr(1, 2), Fr(5, 6))), "exact: partial fractions behind the elementary I0 at a = 0")


def spinless_equation(bad):
    """du/dphi = [2K/3 + sqrt(2(E + V)/3)] / (3E/2 + V + Q^2/R^4) to first order in 1/E_c, in powers of y = 1/phi."""
    N = 6
    cut = lambda p: {k: v for k, v in p.items() if k <= N and v}
    dm = lambda f, g: (cut(mul(f[0], g[0])), cut(add(mul(f[0], g[1]), mul(f[1], g[0]))))   # pairs: order 0 and order 1 in 1/E_c
    da = lambda f, g: (add(f[0], g[0]), add(f[1], g[1]))
    ds = lambda c, f: (sc(c, f[0]), sc(c, f[1]))
    one = ({0: Fr(1)}, {})

    def power(f, n):                                                 # (1 + small)^n
        s, t, z = one, one, (add(f[0], {0: Fr(-1)}), f[1])
        for k in range(1, 9):
            t = ds(Fr(n - k + 1) / k, dm(t, z))
            s = da(s, t)
        return s
    for r in (Fr(1, 5), Fr(2, 5), Fr(1, 2), Fr(3, 4)):
        d, q = 1 - r, r * (2 - r)
        c1, h = (u[0] + u[1] / r**2 for u in (c1_uv(r, r * r, bad), h_uv(r, r * r, bad)))
        a2 = a2_uv(r, r * r)
        c2 = a2[0] + a2[1] / r**2 - c1 * c1 / 2
        if bad == "old-c2":
            c2 = -7 * d * d / (12 * r**6) - d / (12 * r**5)
        if bad == "spinless-limit":
            h = c1 * (3 * d + 1) / 2
        if bad == "double-log":
            h = 2 * h
        u = ({2: c1, 4: c2}, {-2: Fr(1, 9)})                         # ln(phi) and the constant enter at y^3 only
        ex = lambda m: (lambda s: s)(exp_series(ds(-m, u), dm, da, ds, one))
        R2, R4 = ds(1 / r**2, ex(1)), ds(1 / r**4, ex(2))
        V = da(ds(2, R2), ds(-2 * q, R4))
        E = ({-2: Fr(2, 3)}, {-4: Fr(-4, 27)})
        K = ({-1: Fr(-1)}, {-3: Fr(4, 9)})
        y2 = ({2: Fr(3, 2)}, {})
        root = dm(({-1: Fr(2, 3)}, {}), power(dm(y2, da(E, V)), Fr(1, 2)))
        low = dm(({2: Fr(1)}, {}), power(dm(({2: Fr(1)}, {}), da(da(ds(Fr(3, 2), E), V), ds(q, R4))), -1))
        F = dm(da(ds(Fr(2, 3), K), root), low)
        want = ({3: -2 * c1, 5: -4 * c2}, {-1: Fr(2, 9), 1: 2 * h / (9 * d)})
        for k in (3, 5):
            if F[0].get(k, 0) != want[0][k]:
                return False
        if any(F[0].get(k, 0) for k in (-1, 0, 1, 2, 4)) or any(F[1].get(k, 0) != want[1].get(k, 0) for k in (-3, -2, -1, 0, 1)):
            return False
    return True


def exp_series(f, dm, da, ds, one):
    s, t = one, one
    for k in range(1, 9):
        t = ds(Fr(1, k), dm(t, f))
        s = da(s, t)
    return s


def partial_fractions(p):
    q, d, R, e = p * (2 - p), 1 - p, 2 - p, poles(p * (2 - p))
    for r in [Fr(n, 7) + Fr(1, 29) for n in range(1, 14)]:
        P, D = 3 * r - 2 * r * r - q, 2 * r - r * r - q
        left = -P * P * (r * (3 - 4 * r) * D - 2 * P * D - r * P * (1 - r)) / (r**6 * D * D)
        right = d * d / (4 * p * p * (r - p)**2) + d * d / (4 * R * R * (r - R)**2) + d * (3 * d - 1) / (4 * p**3 * (r - p)) \
            + d * (3 * d + 1) / (4 * R**3 * (r - R)) + sum(c / r**(k + 1) for k, c in enumerate(e))
        if left != right:
            return False
    return True


# ------------------------------------------------------------------ numerical tools
def gauss(n):
    xs, ws = [], []
    for i in range(n):
        x = math.cos(math.pi * (i + .75) / (n + .5))
        for _ in range(100):
            p0, p1 = 1., x
            for k in range(2, n + 1):
                p0, p1 = p1, ((2 * k - 1) * x * p1 - (k - 1) * p0) / k
            dp = n * (x * p1 - p0) / (x * x - 1)
            dx = p1 / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        xs.append(x)
        ws.append(2 / ((1 - x * x) * dp * dp))
    return xs[::-1], ws[::-1]


def solve(M, b):
    n, M = len(b), [r[:] + [v] for r, v in zip(M, b)]
    for i in range(n):
        p = max(range(i, n), key=lambda k: abs(M[k][i]))
        M[i], M[p] = M[p], M[i]
        for k in range(i + 1, n):
            f = M[k][i] / M[i][i]
            if f:
                M[k] = [u - f * v for u, v in zip(M[k], M[i])]
    x = [0.] * n
    for i in range(n - 1, -1, -1):
        x[i] = (M[i][n] - sum(M[i][j] * x[j] for j in range(i + 1, n))) / M[i][i]
    return x


def mv(M, v):
    return [sum([a * b for a, b in zip(r, v)]) for r in M]


class Grid:
    """m Gauss points on 0 < c < 1 for functions of one parity, c = sinh(k y)/sinh(k): dense at the equator, where Sigma is small."""
    def __init__(self, m, k):
        n = 2 * m
        y, w = gauss(n)
        lam = [(-1)**i * math.sqrt((1 - y[i]**2) * w[i]) for i in range(n)]
        D = [[lam[j] / lam[i] / (y[i] - y[j]) if i != j else 0. for j in range(n)] for i in range(n)]
        for i in range(n):
            D[i][i] = -math.fsum(D[i])
        J = [k * math.cosh(k * t) / math.sinh(k) for t in y]
        self.m, self.c = m, [math.sinh(k * t) / math.sinh(k) for t in y[m:]]
        self.w = [J[i] * w[i] for i in range(m, n)]
        self.De = [[(D[i][j] + D[i][n - 1 - j]) / J[i] for j in range(m, n)] for i in range(m, n)]      # acts on even functions
        self.Do = [[(D[i][j] - D[i][n - 1 - j]) / J[i] for j in range(m, n)] for i in range(m, n)]      # acts on odd functions
        self.q = [1 - v * v for v in self.c]


def start_radius(a, Q):
    e = a * a + Q * Q
    return (3 + math.sqrt(9 - 8 * e)) / 4 - .05 * a * a * math.sqrt(1 - e)


def cmc(g, a, Q, phi, R):
    """Slice r = R(c) of Kerr-Newman with K = -phi, by Newton's method: the stationary point of integral sqrt(Sigma(D - q R'^2)) - phi Sigma dr."""
    m, e, last = g.m, a * a + Q * Q, 1.
    rm, rp = 1 - math.sqrt(1 - e), 1 + math.sqrt(1 - e)
    for _ in range(80):
        dR = mv(g.De, R)
        S = [r * r + a * a * c * c for r, c in zip(R, g.c)]
        U = [2 * r - r * r - e - q * p * p for r, q, p in zip(R, g.q, dR)]
        rt = [math.sqrt(s * u) for s, u in zip(S, U)]
        GR = [2 * r * u + 2 * s * (1 - r) for r, u, s in zip(R, U, S)]
        P = [s * q * p / t for s, q, p, t in zip(S, g.q, dR, rt)]
        res = [x / (2 * t) + y - phi * s for x, t, y, s in zip(GR, rt, mv(g.Do, P), S)]
        Gp = [-2 * s * q * p for s, q, p in zip(S, g.q, dR)]
        PR = [2 * r * q * p / t - y * x / (2 * t * t) for r, q, p, t, y, x in zip(R, g.q, dR, rt, P, GR)]
        Pp = [s * q / t - y * z / (2 * t * t) for s, q, t, y, z in zip(S, g.q, rt, P, Gp)]
        M = []
        for i in range(m):
            t = rt[i]
            row = [(-2 * R[i] * g.q[i] * dR[i] / t - GR[i] * Gp[i] / (4 * t**3)) * v for v in g.De[i]]
            row = [u + v * p for u, v, p in zip(row, g.Do[i], PR)]
            for k in range(m):
                f = g.Do[i][k] * Pp[k]
                row = [u + f * v for u, v in zip(row, g.De[k])]
            row[i] += (U[i] + 4 * R[i] * (1 - R[i]) - S[i]) / t - GR[i]**2 / (4 * t**3) - 2 * R[i] * phi
            M.append(row)
        dx, lam = solve(M, [-v for v in res]), 1.
        for r, v in zip(R, dx):
            lam = min(lam, .6 * (r - rm) / -v if v < 0 else .6 * (rp - r) / v if v > 0 else 1.)
        for _ in range(60):
            T = [r + lam * v for r, v in zip(R, dx)]
            if min(2 * r - r * r - e - q * p * p for r, q, p in zip(T, g.q, mv(g.De, T))) > 0:
                break
            lam *= .6
        R, err = T, max(abs(v) / (r - rm) for v, r in zip(dx, T))
        if err < 1e-13 or err < 1e-8 and err > .3 * last:
            break
        last = err
    dR = mv(g.De, R)
    V = math.fsum(w * math.sqrt((r * r + a * a * c * c) * (2 * r - r * r - e - q * p * p)) for w, r, c, q, p in zip(g.w, R, g.c, g.q, dR))
    return R, V


def slice_area(g, a, Q, R):
    """area/4pi of the cross-section of the slice r = R(c)"""
    e, dR = a * a + Q * Q, mv(g.De, R)
    return math.fsum(w * math.sqrt(((r * r + a * a)**2 + (2 * r - r * r - e) * a * a * q) * (1 - q * p * p / (2 * r - r * r - e)))
                     for w, r, q, p in zip(g.w, R, g.q, dR))


def I0_slices(job):
    """I0 = lim [ integral_0^phi phi^2 V/4pi dphi - d phi^2/2 - h ln(phi) ] over the slices of constant K of Kerr-Newman."""
    a, Q, m, k, n, reach = job
    p, g, (X, W) = point(a, Q), Grid(m, k), gauss(n)
    d, r, h = p["d"], p["r"], p["h"]
    top = reach * max(12., 6 * math.sqrt(d / (2 * r**3)))
    z1 = math.asinh(top)
    parts, R, I = max(4, int(z1) + 1), [start_radius(a, Q)] * m, []
    for j in range(parts):
        for x, w in zip(X, W):
            z = (j + (x + 1) / 2) * z1 / parts
            R, V = cmc(g, a, Q, math.sinh(z), R)
            I.append(w / 2 * z1 / parts * math.cosh(z) * math.sinh(z)**2 * V)
    I.append(-d * top**2 / 2 - h * math.log(top))
    ts, val = [.45 + .55 * (1 - math.cos(math.pi * (j + .5) / 6)) / 2 for j in range(5, -1, -1)], []
    for t in ts:                                                     # the rest is a series in 1/phi
        phi = top / t
        R, V = cmc(g, a, Q, phi, R)
        val.append((phi * phi * V - d * phi - h / phi) * phi**3)
    co = solve([[t**(2 * j) for j in range(6)] for t in ts], val)
    return math.fsum(I + [c / top**2 / (2 * j + 2) for j, c in enumerate(co)])


def semi_exact(job):
    """Smallest value of ln(A_GR(phi)/A_-) + (phi^2/9 + h ln(phi^2)/(9d) + beta)/E_c + phi^4/(324 E_c^2), with the exact area A_GR of the slice."""
    a, Q, I0, Ecs, m, k = job
    p, g, out = point(a, Q), Grid(m, k), []
    al = p["h"] / (9 * p["d"])
    be = (2 * I0 + p["h"]) / (9 * p["d"]) - p["c1"] / 9
    for Ec in Ecs:
        mid, R = (9 * Ec * p["c1"])**.25, [start_radius(a, Q)] * m
        for j in range(1, 31):
            R, _ = cmc(g, a, Q, .8 * mid * j / 30, R)

        def u(f):
            T, _ = cmc(g, a, Q, f, R)
            return math.log(slice_area(g, a, Q, T) / p["A"]) + (f * f / 9 + al * math.log(f * f) + be) / Ec + f**4 / (324 * Ec * Ec)
        lo, hi, s = .8 * mid, 1.6 * mid, (math.sqrt(5) - 1) / 2
        x, y = hi - s * (hi - lo), lo + s * (hi - lo)
        ux, uy = u(x), u(y)
        for _ in range(32):
            if ux < uy:
                hi, y, uy = y, x, ux
                x = hi - s * (hi - lo)
                ux = u(x)
            else:
                lo, x, ux = x, y, uy
                y = lo + s * (hi - lo)
                uy = u(y)
        out.append(min(ux, uy))
    return out


def slice_minimum(job):
    """smallest area of the slices of constant K of general relativity, relative to the inner horizon"""
    a, Q, m, k = job
    g, R, A, best = Grid(m, k), [start_radius(a, Q)] * m, point(a, Q)["A"], 9.
    for j in range(1, 260):
        R, _ = cmc(g, a, Q, .25 * 1.02**j - .25, R)
        best = min(best, math.log(slice_area(g, a, Q, R) / A))
    return best


# ------------------------------------------------------------------ without spin: ordinary equations
def spinless(job):
    """kappa from the exact equations at a = 0: the area and the shear, then the area alone once the shear has changed sign."""
    Q, X, n = job
    d = math.sqrt(1 - Q * Q)
    rm = 1 - d
    c1 = d / rm**3
    Ec = c1 * X
    w, lr, r0 = math.sqrt(2 / (3 * Ec)), 2 * math.log(rm), (3 + math.sqrt(9 - 8 * Q * Q)) / 4

    def two(z, y):
        p, q2 = math.sinh(z), Q * Q * math.exp(-2 * (y[0] + lr))
        E, K = Ec * math.sin(w * p)**2, -math.sin(2 * w * p) / (2 * w)
        N, c = 1 / (1.5 * y[1]**2 + E / 2 + q2), math.cosh(z)
        return N * (2 * K / 3 - y[1]) * c, (-K * N * y[1] + (1 - 1.5 * E * N) / 3 - N * q2) * c

    def one(z, y):
        p, R2 = math.sinh(z), rm * rm * math.exp(y[0])
        E, K, q2 = Ec * math.sin(w * p)**2, -math.sin(2 * w * p) / (2 * w), Q * Q / R2**2
        V = 2 / R2 - 2 * q2
        s = math.sqrt(2 * (E + V) / 3)
        return (2 / 3 * (V + E * E / Ec) / (s - 2 * K / 3) / (1.5 * s * s + E / 2 + q2) * math.cosh(z),)
    h, y, us, f = math.asinh(1.3 * (9 * Ec * c1)**.25) / n, [2 * math.log(r0 / rm), math.sqrt((2 / r0**2 - 2 * Q * Q / r0**4) / 1.5)], [], two
    for i in range(n):
        z = i * h
        a = f(z, y)
        b = f(z + h / 2, [u + h / 2 * v for u, v in zip(y, a)])
        c = f(z + h / 2, [u + h / 2 * v for u, v in zip(y, b)])
        e = f(z + h, [u + h * v for u, v in zip(y, c)])
        y = [u + h / 6 * (p + 2 * q + 2 * r + s) for u, p, q, r, s in zip(y, a, b, c, e)]
        us.append(y[0])
        if f is two and y[1] < 0 and 3 * y[1]**2 > Ec * math.sin(w * math.sinh(z + h))**2:
            f, y = one, y[:1]
        if i > 10 and us[-1] > us[-3] and us[-2] > us[-4]:
            break
    k = min(range(len(us)), key=lambda i: us[i])
    u = us[k] + lowest([-2, -1, 0, 1, 2], [us[k + j] - us[k] for j in range(-2, 3)])[1]
    return (u / (2 / 3 / math.sqrt(X)) - 1) * math.sqrt(X)


def lowest(ts, vs):
    """position and value of the minimum of the polynomial through the points"""
    co, t = solve([[float(t)**j for j in range(len(ts))] for t in ts], vs), 0.
    for _ in range(50):
        t -= max(-3., min(3., sum(j * c * t**(j - 1) for j, c in enumerate(co) if j) / sum(j * (j - 1) * c * t**(j - 2) for j, c in enumerate(co) if j > 1)))
    return t, sum(c * t**j for j, c in enumerate(co))


# ------------------------------------------------------------------ with spin: the full equations in (phi, theta)
class Flow:
    """Killing metric H_ab and mixed shear s^a_b with a, b = (z, angle), density mu, potentials A_a, momenta P^a.  Clock: phi.  z runs along the inner horizon."""
    def __init__(self, m, k, a, Q, Ec):
        self.g, self.a, self.Q, self.Ec, self.w, self.em, self.calls = Grid(m, k), a, Q, Ec, math.sqrt(2 / (3 * Ec)), Q != 0, 0

    def wall(self, p):
        return self.Ec * math.sin(self.w * p)**2, -math.sin(2 * self.w * p) / (2 * self.w)

    def start(self):
        """fields of Kerr-Newman on the slice K = 0"""
        g, a, Q = self.g, self.a, self.Q
        R, _ = cmc(g, a, Q, 0., [start_radius(a, Q)] * g.m)
        p, dR, Y = point(a, Q), mv(g.De, R), [[0.] * g.m for _ in range(12)]
        Om = a / p["A"]
        for i in range(g.m):
            r, c, q, dr = R[i], g.c[i], g.q[i], dR[i]
            S, D, F = r * r + a * a * c * c, 2 * r - r * r - a * a - Q * Q, 2 * r - Q * Q
            mu = math.sqrt(S * (D - q * dr * dr))
            nr, nq = -D / mu, -dr / mu                               # unit normal: n^r, and n^c = q nq
            dS, dF, dq = 2 * r * nr + 2 * a * a * c * q * nq, 2 * nr, -2 * c * nq
            z, h, f = F / S - 1, -a * F / S, r * r + a * a + a * a * q * F / S
            t = dF / S - F * dS / S**2
            kz, kh, kf = t / 2, (-a * t + h * dq) / 2, (2 * r * nr + a * a * q * (t + dq * F / S) + f * dq) / 2
            t = nr / S - r * dS / S**2
            Az, Af, dz, df = -Q * r / S, Q * a * r / S, -Q * t, Q * a * (t + dq * r / S)
            kz, kh = kz + 2 * Om * q * kh + Om * Om * q * kf, kh + Om * kf
            z, h = z + 2 * Om * q * h + Om * Om * q * f, h + Om * f
            Az, dz = Az + Om * q * Af, dz + Om * q * df
            det = z * f - q * h * h
            for j, v in enumerate((z, q * h, q * f, (f * kz - q * h * kh) / det, q * (f * kh - h * kf) / det, (-h * kz + z * kh) / det,
                                   (-q * h * kh + z * kf) / det, mu, Az, q * Af, mu * (f * dz - q * h * df) / det, mu * (-h * dz + z * df) / det)):
                Y[j][i] = v
        return Y

    def rhs(self, p, Y):
        g, (E, K), rm = self.g, self.wall(p), range(self.g.m)
        De, Do = g.De, g.Do
        self.calls += 1
        z, h, f, s1, s2, s3, s4, mu = Y[:8]
        det = [u * v - t * t for u, v, t in zip(z, f, h)]
        dz, dh, df = mv(De, z), mv(De, h), mv(De, f)
        e2 = b2 = [0.] * g.m
        if self.em:
            Az, Af, pz, pf = mv(De, Y[8]), mv(De, Y[9]), Y[10], Y[11]
            uz, uf = [z[i] * pz[i] + h[i] * pf[i] for i in rm], [h[i] * pz[i] + f[i] * pf[i] for i in rm]
            wz, wf = [f[i] * Az[i] - h[i] * Af[i] for i in rm], [z[i] * Af[i] - h[i] * Az[i] for i in rm]
            e2 = [(pz[i] * uz[i] + pf[i] * uf[i]) / mu[i]**2 for i in rm]
            b2 = [(Az[i] * wz[i] + Af[i] * wf[i]) / mu[i]**2 for i in rm]
        co, M = [u / v for u, v in zip(det, mu)], []                 # lapse: -div grad N + (shear^2 + E/2 + light) N = 1
        for i in rm:
            row = [0.] * g.m
            for k in rm:
                t = -Do[i][k] * co[k]
                row = [u + t * v for u, v in zip(row, De[k])]
            row[i] += mu[i] * (s1[i]**2 + s4[i]**2 + 2 * s2[i] * s3[i] + (s1[i] + s4[i])**2 + E / 2 + e2[i] + b2[i])
            row.append(mu[i])
            M.append(row)
        for i in rm:
            iv, tail = 1 / M[i][i], M[i][i + 1:]
            for k in range(i + 1, g.m):
                t = M[k][i] * iv
                M[k][i + 1:] = [u - t * v for u, v in zip(M[k][i + 1:], tail)]
        N = [0.] * g.m
        for i in range(g.m - 1, -1, -1):
            N[i] = (M[i][-1] - sum([M[i][j] * N[j] for j in range(i + 1, g.m)])) / M[i][i]
        nm = [u / v for u, v in zip(N, mu)]
        c1 = mv(Do, [nm[i] * (f[i] * dz[i] - h[i] * dh[i]) for i in rm])
        c2 = mv(Do, [nm[i] * (f[i] * dh[i] - h[i] * df[i]) for i in rm])
        c3 = mv(Do, [nm[i] * (z[i] * dh[i] - h[i] * dz[i]) for i in rm])
        c4 = mv(Do, [nm[i] * (z[i] * df[i] - h[i] * dh[i]) for i in rm])
        out = [[0.] * g.m for _ in range(12)]
        for i in rm:
            n, a1, a4, kn, t, q = 2 * N[i], s1[i] + K / 3, s4[i] + K / 3, -K * N[i], 1 / 3 - E * N[i] / 2, .5 / mu[i]
            x1 = x2 = x3 = x4 = 0.
            if self.em:
                t, v = t + N[i] * (e2[i] - b2[i]), 2 * N[i] / mu[i]**2
                x1, x2 = v * (wz[i] * Az[i] - pz[i] * uz[i]), v * (wz[i] * Af[i] - pz[i] * uf[i])
                x3, x4 = v * (wf[i] * Az[i] - pf[i] * uz[i]), v * (wf[i] * Af[i] - pf[i] * uf[i])
                out[8][i], out[9][i] = nm[i] * uz[i], nm[i] * uf[i]
            out[0][i], out[1][i], out[2][i] = n * (z[i] * a1 + h[i] * s3[i]), n * (z[i] * s2[i] + h[i] * a4), n * (h[i] * s2[i] + f[i] * a4)
            out[3][i], out[4][i] = kn * s1[i] + q * c1[i] + t + x1, kn * s2[i] + q * c2[i] + x2
            out[5][i], out[6][i] = kn * s3[i] + q * c3[i] + x3, kn * s4[i] + q * c4[i] + t + x4
            out[7][i] = -kn * mu[i]
        if self.em:
            out[10], out[11] = mv(Do, [nm[i] * wz[i] for i in rm]), mv(Do, [nm[i] * wf[i] for i in rm])
        return out

    def area(self, Y):
        return math.fsum(w * mu * math.sqrt(f / (z * f - h * h)) for w, mu, z, h, f in zip(self.g.w, Y[7], Y[0], Y[1], Y[2]))

    def constraint(self, p, Y):
        """largest relative error of R3 + E = shear^2 + 2 (light), which is never imposed"""
        g, (z, h, f), mu, (E, _), worst = self.g, Y[:3], Y[7], self.wall(p), 0.
        d1 = mv(g.De, [u * v - t * t for u, v, t in zip(z, f, h)])
        dd, dm, dz, dh, df, Az, Af = mv(g.Do, d1), mv(g.De, mu), mv(g.De, z), mv(g.De, h), mv(g.De, f), mv(g.De, Y[8]), mv(g.De, Y[9])
        for i in range(g.m):
            R = -(dd[i] - d1[i] * dm[i] / mu[i] - (dz[i] * df[i] - dh[i]**2) / 2) / mu[i]**2
            u, v, pz, pf = Y[3][i], Y[6][i], Y[10][i], Y[11][i]
            ss = u * u + v * v + 2 * Y[4][i] * Y[5][i] + (u + v)**2
            em = 2 * (pz * (z[i] * pz + h[i] * pf) + pf * (h[i] * pz + f[i] * pf)
                      + Az[i] * (f[i] * Az[i] - h[i] * Af[i]) + Af[i] * (z[i] * Af[i] - h[i] * Az[i])) / mu[i]**2
            worst = max(worst, abs(R + E - ss - em) / (abs(R) + E + ss + em))
        return worst


def midpoint(F, z, Y, H):
    """One step of the extrapolated midpoint rule in z, phi = sinh(z), with an error estimate."""
    seq = 2, 4, 6, 8, 10, 12, 14

    def f(z, Y):
        c = math.cosh(z)
        return [[c * v for v in r] for r in F.rhs(math.sinh(z), Y)]
    lin = lambda A, h, B: [[u + h * v for u, v in zip(p, q)] for p, q in zip(A, B)]
    f0, T = f(z, Y), []
    for j, n in enumerate(seq):
        h = H / n
        a, b = Y, lin(Y, h, f0)
        for k in range(1, n):
            a, b = b, lin(a, 2 * h, f(z + k * h, b))
        e = f(z + H, b)
        row = [[[.5 * (u + v + h * w) for u, v, w in zip(p, q, r)] for p, q, r in zip(a, b, e)]]
        for k in range(1, j + 1):
            t = 1 / ((n / seq[j - k])**2 - 1)
            row.append([[u + (u - v) * t for u, v in zip(p, q)] for p, q in zip(row[k - 1], T[k - 1])])
        T = row
    err = 0.
    for p, q, y in zip(T[-1], T[-2], Y):
        s = max(max(map(abs, p)), max(map(abs, y)))
        if s > 0:
            err = max(err, max(abs(u - v) for u, v in zip(p, q)) / s)
    return T[-1], err


def bounce(job):
    """ln(A_min/A_-) of the first bounce from the full equations, and the constraint error there."""
    a, Q, Ec, m, k, tol = job
    F = Flow(m, k, a, Q, Ec)
    Y, A = F.start(), point(a, Q)["A"]
    L = lambda Y: math.log(F.area(Y) / A)

    def advance(z, Y, H, stop):
        while True:
            h = min(H, stop - z)
            T, err = midpoint(F, z, Y, h)
            if err > tol and h > .004:
                H = h * max(.3, .8 * (tol / err)**(1 / 13))
                continue
            return z + h, T, max(H, min(.2, h * min(2., max(.5, .85 * (tol / max(err, 1e-16))**(1 / 13)))))
    z, H = 0., .02
    past = [(z, Y, L(Y))]
    while len(past) < 4 or not (past[-1][2] > past[-2][2] and past[-1][2] > past[-3][2]):
        z, Y, H = advance(z, Y, H, 1e9)
        past = past[-60:] + [(z, Y, L(Y))]
    (x0, _, y0), (x1, _, y1), (x2, _, y2) = past[-3:]
    mid = x1 - .5 * ((x1 - x0)**2 * (y1 - y2) - (x1 - x2)**2 * (y1 - y0)) / ((x1 - x0) * (y1 - y2) - (x1 - x2) * (y1 - y0))
    ts = -1, -2 / 3, -1 / 3, 0, 1 / 3, 2 / 3, 1
    for _ in range(4):                                               # seven points around the minimum
        z, Y, _u = [p for p in past if p[0] <= mid - .12 + 1e-12][-1]
        vs = []
        for t in ts:
            while z < mid + .12 * t - 1e-12:
                z, Y, _h = advance(z, Y, mid + .12 * t - z, mid + .12 * t)
            vs.append(L(Y))
        t, v = lowest(ts, [u - vs[3] for u in vs])
        mid += .12 * t
        if abs(t) < .7:
            break
    return vs[3] + v, F.constraint(math.sinh(z), Y), F.calls


# ------------------------------------------------------------------ parameter points
MESH = {(.3, 0.): ((40, 3.8), (48, 4.2)), (.6, 0.): ((34, 2.8), (42, 3.2)), (.9, 0.): ((20, 1.7), (26, 2.)), (.3, .5): ((22, 1.7), (28, 2.)),
        (.6, .5): ((24, 2.), (30, 2.3)), (.1, .9): ((10, .5), (14, .7)), (.5, .5): ((18, 1.8), (24, 2.1)), (.9, .2): ((18, 1.7), (24, 2.)),
        (.3, .7): ((14, 1.), (18, 1.3))}
RATIOS = 1e4, 1e5, 1e6, 1e7, 1e8
SPINNING = (.3, 0.), (.6, 0.), (.9, 0.), (.3, .5), (.6, .5)
NINE = [(.1, .9, 30.), (.1, .9, 100.), (.5, .5, 30.), (.5, .5, 100.), (.5, .5, 300.), (.9, .2, 30.), (.9, .2, 100.), (.6, 0., 30.), (.6, 0., 100.)]
PUBLISHED = {(.1, .9, 30.): .4046, (.1, .9, 100.): .3758, (.5, .5, 30.): .4517, (.5, .5, 100.): .3980, (.5, .5, 300.): .3709,
             (.9, .2, 30.): 1.2615, (.9, .2, 100.): 1.2274, (.6, 0., 30.): .5382, (.6, 0., 100.): .4742}
SEVEN = {(.1, .9): 1.000, (.3, .7): 1.001, (.5, .5): 1.001, (.9, .2): 1.002, (.6, 0.): 1.013, (.3, 0.): 1.071}    # ln ratio / leading order at E_c = 1e7
AHEAD = [(a, Q, Ec) for a, Q in ((.1, .9), (.5, .5), (.9, .2), (.6, 0.)) for Ec in (1e8, 1e9)]
EXTREME = [(.999, 0., 1e4), (.999, 0., 1e5), (.999, 0., 1e6)]
CRITICAL = .9962167745                                               # c1 = 0 at Q = 0
CRITICAL_RUNS = [(CRITICAL, 0., 1e5), (CRITICAL, 0., 1e6), (CRITICAL, 0., 1e7)]


def runs():
    """every run of the full equations that is stored: (group, a, Q, E_c, E_c/c1)"""
    out = [("grid", a, Q, X * point(a, Q)["c1"]) for a, Q in SPINNING for X in RATIOS]
    out += [("nine", *c) for c in NINE] + [("1e7", a, Q, 1e7) for a, Q in SEVEN] + [("ahead", a, Q, E) for a, Q, E in AHEAD if E == 1e8]
    return out + [("extreme", *c) for c in EXTREME] + [("critical", *c) for c in CRITICAL_RUNS]


def tolerance(a, Q, Ec):
    return 3e-12 if Ec > 3e6 * abs(point(a, Q)["c1"]) else 1e-11


def pool(f, jobs, workers=WORKERS):
    with get_context("spawn").Pool(workers) as p:
        return p.map(f, jobs, chunksize=1)


def law(p, I0, Ec, bad=None):
    """ln(A_min/A_-) to next order"""
    e = math.sqrt(p["c1"] / Ec)
    lead = (.5 if bad == "wrong-leading" else 2 / 3) * e
    return lead * (1 + kappa(p, I0, Ec, bad) * e)


def as_kappa(u, p, Ec):
    e = math.sqrt(p["c1"] / Ec)
    return (u / (2 / 3 * e) - 1) / e


# ------------------------------------------------------------------ comparisons with the stored runs
def against_store(data, bad=None):
    I = {(c["a"], c["Q"]): c["I0"] for c in data["constants"]}
    if bad == "tampered-data":
        data["grid"][-1]["kappa_full"] += .02
    for a, Q in SPINNING:
        p, rows = point(a, Q, bad), [r for r in data["grid"] if (r["a"], r["Q"]) == (a, Q)]
        gap = [r["kappa_full"] - kappa(p, I[a, Q], r["E_c"], bad) for r in rows]
        steady = [r["kappa_full"] - r["kappa_semi_exact"] for r in rows]
        fall = [abs(v / u) for u, v in zip(gap[1:], gap[2:])]        # sqrt(1/10) = 0.32 if the next term is of order e
        check(len(rows) == 5 and fall[0] < .56 and fall[1] < .43 and fall[2] < .4 and abs(gap[-1]) < .045 * max(1., abs(rows[-1]["kappa_full"])),
              "a = %g, Q = %g: distance of kappa from C + S ln(E_c/c1) falls by the factors %.2f %.2f %.2f per decade, E_c/c1 = 1e5 to 1e8" % (a, Q, *fall))
        check(all(abs(s) <= .13 for s in steady) and max(map(abs, steady[-2:])) < .02, "a = %g, Q = %g: kappa follows the version with the exact slice area" % (a, Q))
    for a, Q in ((.3, .5), (.6, .5)):                                # nothing derived goes in here
        rows = [r for r in data["grid"] if (r["a"], r["Q"]) == (a, Q)]
        L, e = [math.log(r["ratio"]) for r in rows], [r["ratio"]**-.5 for r in rows]
        fit = solve([[1., l, x, x * l, x * x] for l, x in zip(L, e)], [r["kappa_full"] for r in rows])
        S = log_slope(point(a, Q, bad), bad)
        check(abs(fit[1] - S) < .03 * abs(fit[1]), "a = %g, Q = %g: slope fitted to the runs alone %.4f, derived %.4f" % (a, Q, fit[1], S))
    for r in data["at_1e7"]:
        p = point(r["a"], r["Q"], bad)
        want = 1.5 * law(p, I[r["a"], r["Q"]], 1e7, bad) / math.sqrt(p["c1"] / 1e7)
        check(abs(r["ratio_full"] - SEVEN[r["a"], r["Q"]]) < 1.2e-3 and abs(want - r["ratio_full"]) < (.09 if r["a"] == .3 and r["Q"] == 0 else 2.2e-3),
              "a = %g, Q = %g, E_c = 1e7: ln ratio / leading order: runs %.4f, published %.3f, next order %.4f" % (r["a"], r["Q"], r["ratio_full"], SEVEN[r["a"], r["Q"]], want))
    for r in data["nine_cases"]:
        check(abs(r["area_full"] - PUBLISHED[r["a"], r["Q"], r["E_c"]]) < 6e-5, "a = %g, Q = %g, E_c = %g: smallest area/4pi %.6f, published %.4f"
              % (r["a"], r["Q"], r["E_c"], r["area_full"], PUBLISHED[r["a"], r["Q"], r["E_c"]]))
    x = data["near_extremal"]
    lo, hi = point(CRITICAL - 1e-6, 0., bad)["c1"], point(CRITICAL + 1e-6, 0., bad)["c1"]
    check(lo > 0 > hi, "c1 changes sign at a = %.8f for Q = 0" % CRITICAL)
    u = [r["ln_ratio_full"] for r in x["beyond"]]
    check(u[-1] < 0 and abs(u[-1] / x["slice_minimum"] - 1) < .03, "a = 0.999: the smallest area is below the inner horizon and tends to the slice minimum")
    c2 = point(CRITICAL, 0., bad)["c2"]
    v = [r["ln_ratio_full"] / ((18 * max(c2, 1e-9))**(1 / 3) / 6 * r["E_c"]**(-2 / 3)) for r in x["at_critical"]]
    check(v[0] < v[1] < v[2] < 1 and v[2] > .97, "at c1 = 0: ln(A_min/A_-) tends to (18 c2)^(1/3)/6 E_c^(-2/3): ratios %.3f %.3f %.3f" % tuple(v))


def spinless_store(data, bad=None):
    for Q in (.5, .9, .99):
        rows, p, I0 = [r for r in data["spinless"] if r["Q"] == Q], point(0., Q, bad), I0_spinless(Q)
        gap = [(r["kappa_equations"] - kappa(p, I0, r["ratio"] * p["d"] / p["r"]**3, bad)) for r in rows]
        check(all(abs(g) * math.sqrt(r["ratio"]) < 5.2 for g, r in zip(gap, rows)) and all(abs(v) < .45 * abs(u) for u, v in zip(gap, gap[1:])),
              "a = 0, Q = %g: C = %.5f, S = %.5f; distance at E_c/c1 = 1e4 to 1e8: %s" % (Q, constant(p, I0, bad), log_slope(p, bad), " ".join("%.1e" % g for g in gap)))


CONTROLS = ("drop-coupling", "spin-sign", "spinless-limit", "unscaled-Ec", "shifted-flip", "drop-tilt", "old-c2", "no-c2", "no-I0", "I0-sign", "no-quartic",
            "no-c1-ninth", "wrong-leading", "double-log", "outer-horizon", "constant-kappa", "abs-c1", "tampered-data")


def fast(bad=None):
    data = json.loads(STORE.read_text(encoding="utf-8"))
    for part in (lambda: exact(bad), lambda: spinless_store(data, bad), lambda: against_store(data, bad)):
        try:
            part()
        except (ValueError, ZeroDivisionError, OverflowError) as err:
            check(False, "a formula cannot be evaluated: " + type(err).__name__)


def finish():
    print("RESULT %s (%d failed)" % ("FAIL" if FAILED else "PASS", len(FAILED)))
    return 1 if FAILED else 0


# ------------------------------------------------------------------ live parts
def slice_jobs(fine):
    size = {(.3, 0.): (26, 3.8), (.6, 0.): (22, 2.5), (.9, 0.): (18, 1.7), (.1, .9): (12, .5), (.5, .5): (20, 1.8), (.9, .2): (18, 1.7), (.3, .5): (18, 1.6),
            (.6, .5): (22, 2.5), (.3, .7): (18, 1.6)}
    return [(a, Q, m + 14 * fine, k * (1 + .15 * fine), 12 + 4 * fine, 1 + .4 * fine) for (a, Q), (m, k) in size.items()]


def rounded(x, n=10):
    return float("%.*g" % (n, x))


def compute(workers):
    """everything in predictions.json"""
    todo = [(a, Q, Ec) + MESH.get((a, Q), ((14, 1.5), (20, 1.7)))[i] + (tolerance(a, Q, Ec),) for i in (0, 1) for _, a, Q, Ec in runs()]
    order = sorted(range(len(todo)), key=lambda i: -todo[i][3]**2 / (todo[i][5] * 1e11))
    done = dict(zip(order, pool(bounce, [todo[i] for i in order], workers)))
    n, full = len(todo) // 2, {}
    for i, (kind, a, Q, Ec) in enumerate(runs()):
        full[kind, a, Q, Ec] = done[n + i][0], abs(done[n + i][0] - done[i][0]), done[n + i][1]
    I = dict(zip([j[:2] for j in slice_jobs(1)], pool(I0_slices, slice_jobs(1), workers)))
    coarse = dict(zip([j[:2] for j in slice_jobs(0)], pool(I0_slices, slice_jobs(0), workers)))
    want = {}
    for kind, a, Q, Ec in list(full) + [("ahead", *c) for c in AHEAD if c[2] > 1e8]:
        if kind not in ("extreme", "critical"):
            want.setdefault((a, Q), set()).add(Ec)
    jobs = [(a, Q, I[a, Q], sorted(v), MESH[a, Q][0][0] if a != .3 or Q else 36, MESH[a, Q][0][1]) for (a, Q), v in sorted(want.items())]
    semi = {(j[0], j[1], E): u for j, us in zip(jobs, pool(semi_exact, jobs, workers)) for E, u in zip(j[3], us)}
    out = dict(units="G = c = M = 1; ratio = E_c/c1; areas are area/4pi of the smallest cross-section of the first bounce",
               law="ln(A_min/A_-) = (2/3) e (1 + kappa e), e = sqrt(c1/E_c), kappa = C + S ln(E_c/c1)")
    out["constants"] = []
    for a, Q in sorted(I):
        p = point(a, Q)
        out["constants"].append(dict(a=a, Q=Q, r_minus=rounded(p["r"]), area_minus=rounded(p["A"]), c1=rounded(p["c1"]), c2=rounded(p["c2"]), h=rounded(p["h"]), I0=rounded(I[a, Q]),
                                     I0_grid_change=rounded(abs(I[a, Q] - coarse[a, Q]), 2), S=rounded(log_slope(p), 8), C=rounded(constant(p, I[a, Q]), 8)))

    def row(kind, a, Q, Ec):
        p, r = point(a, Q), dict(a=a, Q=Q, E_c=rounded(Ec, 17), ratio=rounded(Ec / point(a, Q)["c1"], 8))
        s, k = semi[a, Q, Ec], kappa(p, I[a, Q], Ec)
        r.update(kappa_next_order=rounded(k, 7), kappa_semi_exact=rounded(as_kappa(s, p, Ec), 7), area_leading=rounded(p["A"] * math.exp(2 / 3 * math.sqrt(p["c1"] / Ec)), 8),
                 area_semi_exact=rounded(p["A"] * math.exp(s), 8), correction_size=rounded(k * math.sqrt(p["c1"] / Ec), 4))
        r["next_order_applies"] = abs(r["correction_size"]) < .2
        if (kind, a, Q, Ec) in full:
            u, gap, con = full[kind, a, Q, Ec]
            r.update(kappa_full=rounded(as_kappa(u, p, Ec), 7), kappa_full_grid_change=rounded(1.5 * gap * Ec / p["c1"], 2), area_full=rounded(p["A"] * math.exp(u), 9),
                     ratio_full=rounded(1.5 * u / math.sqrt(p["c1"] / Ec), 7), constraint_error=rounded(con, 2))
        return r
    out["grid"] = [row(*r) for r in runs() if r[0] == "grid"]
    out["nine_cases"] = [row(*r) for r in runs() if r[0] == "nine"]
    out["at_1e7"] = [row(*r) for r in runs() if r[0] == "1e7"]
    out["ahead"] = [row("ahead", *c) for c in AHEAD]
    ext = lambda kind: [dict(a=a, Q=Q, E_c=Ec, ln_ratio_full=rounded(full[k, a, Q, Ec][0], 7), grid_change=rounded(full[k, a, Q, Ec][1], 2)) for k, a, Q, Ec in runs() if k == kind]
    out["near_extremal"] = dict(critical_spin_uncharged=CRITICAL, slice_minimum=rounded(slice_minimum((.999, 0., 16, 1.6)), 7), beyond=ext("extreme"), at_critical=ext("critical"))
    sj = [(Q, X, n) for n in (8000, 16000) for Q in (.5, .9, .99) for X in RATIOS]
    ks = pool(spinless, sj, workers)
    out["spinless"] = [dict(Q=Q, ratio=X, kappa_equations=rounded(ks[15 + i], 8), step_change=rounded(abs(ks[15 + i] - ks[i]), 2), kappa_next_order=rounded(kappa(point(0., Q), I0_spinless(Q), X * point(0., Q)["c1"]), 8),
                            C=rounded(constant(point(0., Q), I0_spinless(Q)), 10), S=rounded(log_slope(point(0., Q)), 10)) for i, (Q, X, _) in enumerate(sj[:15])]
    return out


def compare(new, old, path=""):
    """largest disagreement between two versions of predictions.json, relative or absolute, whichever is smaller"""
    if isinstance(new, dict):
        return max([(9., path + " keys")] if new.keys() != old.keys() else [compare(new[k], old[k], path + "/" + k) for k in new if "change" not in k and "error" not in k])
    if isinstance(new, list):
        return max([(9., path + " length")] if len(new) != len(old) else [compare(u, v, path + "/%d" % i) for i, (u, v) in enumerate(zip(new, old))])
    if isinstance(new, float):
        return min(abs(new - old), abs(new / old - 1) if old else 9.), path
    return (0. if new == old else 9.), path


def live(data):
    """a part of everything stored, computed again here on coarser grids"""
    I = {(c["a"], c["Q"]): c["I0"] for c in data["constants"]}
    jobs = slice_jobs(0)
    got = pool(I0_slices, jobs)
    worst = max(abs(v - I[j[:2]]) / (3 * point(*j[:2])["d"] * point(*j[:2])["c1"]) for j, v in zip(jobs, got))
    check(worst < 2e-4, "I0 on the slices of constant K, nine (a, Q), computed again: C changes by less than 2e-4")
    p = point(1e-3, .5)
    C = constant(p, I0_slices((1e-3, .5, 12, .5, 12, 1.)))
    C0 = constant(point(0., .5), I0_spinless(.5))
    check(abs(C - C0) < 1e-4, "the slices with a = 0.001 give C = %.5f; the elementary a = 0 form gives %.5f" % (C, C0))
    for a, Q, m, k in ((.6, .5, 22, 2.), (.6, 0., 30, 2.8)):
        p, g, R, left = point(a, Q), Grid(m, k), [start_radius(a, Q)] * m, []
        for j in range(1, 61):
            f = 10. * j
            R, V = cmc(g, a, Q, f, R)
            if j in (30, 60):
                left.append(((math.log(slice_area(g, a, Q, R) / p["A"]) * f * f - p["c1"]) * f * f / p["c2"] - 1, ((V * f - p["d"]) * f * f / p["h"]) - 1))
        check(all(abs(left[1][i]) < .3 * abs(left[0][i]) < .1 for i in (0, 1)), "a = %g, Q = %g: area and volume of the slices approach c1, c2 and h like 1/phi^2" % (a, Q))
    sj = [(r["Q"], r["ratio"], 8000) for r in data["spinless"]]
    worst = max(abs(k - r["kappa_equations"]) for k, r in zip(pool(spinless, sj), data["spinless"]))
    check(worst < 2e-5, "a = 0: the ordinary equations again, 15 runs, agree with the stored kappa to 2e-5")
    todo = [("grid", a, Q, X * point(a, Q)["c1"], m, k) for a, Q, m, k in ((.9, 0., 20, 1.7), (.3, .5, 18, 1.5), (.6, .5, 20, 1.8)) for X in (1e4, 1e5, 1e6)]
    todo += [("grid", .6, 0., X * point(.6, 0.)["c1"], 28, 2.5) for X in (1e4, 1e5)]
    todo += [("nine_cases", *c, 24 if c[1] == 0 else 16, {.1: .7, .5: 1.7, .9: 1.6, .6: 2.4}[c[0]]) for c in NINE]
    todo.sort(key=lambda t: -t[4])
    out = pool(bounce, [t[1:] + (1e-11,) for t in todo])
    ref = {(k, r["a"], r["Q"], round(r["E_c"], 3)): r["kappa_full"] for k in ("grid", "nine_cases") for r in data[k]}
    gap = [(abs(as_kappa(o[0], point(t[1], t[2]), t[3]) - ref[t[0], t[1], t[2], round(t[3], 3)]) / max(1., abs(ref[t[0], t[1], t[2], round(t[3], 3)]))) for o, t in zip(out, todo)]
    check(max(gap) < 1e-3, "full equations again on coarser grids, %d runs: kappa agrees with the stored values to 1e-3" % len(todo))
    check(max(o[1] for o in out) < 2e-3, "the constraint, which is not imposed, holds in these runs to 2e-3")


def controls():
    """each planted error in its own process: exit status 1, nothing on stderr; without an error the same process returns 0"""
    flags = ["-I", "-B"] + (["-O"] if sys.flags.optimize else []) + [w for o in sys.warnoptions for w in ("-W", o)]

    def one(name):
        p = subprocess.run([sys.executable, *flags, str(Path(__file__).resolve()), "--control", name], capture_output=True, check=False)
        return p.returncode, len(p.stderr), p.stdout.decode().count("FAIL  ")
    with ThreadPoolExecutor(WORKERS) as ex:
        got = list(ex.map(one, ("none",) + CONTROLS))
    check(got[0] == (0, 0, 0), "control run without an error: exit status 0")
    for name, g in zip(CONTROLS, got[1:]):
        check(g[0] == 1 and g[1] == 0 and g[2] > 0, "planted error %-16s rejected: exit status 1, %d checks fail" % (name, g[2]))


def main():
    args = sys.argv[1:]
    if args[:1] == ["--control"] and len(args) == 2 and args[1] in CONTROLS + ("none",):
        fast(None if args[1] == "none" else args[1])
        return finish()
    if args in (["--write"], ["--full"]):
        new = compute(6)
        if args == ["--write"]:
            STORE.write_text(json.dumps(new, indent=1) + "\n", encoding="utf-8")
        worst, where = compare(new, json.loads(STORE.read_text(encoding="utf-8")))
        check(worst < 1e-5, "all stored values recomputed; largest difference below 1e-5" if worst < 1e-5 else "stored values differ: %g at %s" % (worst, where))
        return finish()
    if args:
        print("usage: see the first lines of this file")
        return 2
    fast()
    live(json.loads(STORE.read_text(encoding="utf-8")))
    controls()
    return finish()


if __name__ == "__main__":
    sys.exit(main())
