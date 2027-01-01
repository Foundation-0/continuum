"""Checks for CHARGE_AND_SPIN.md: the clock-wall interior that starts on the K = 0 slice of Kerr-Newman, full equations, two bounces.

Equations and solver are those of verify_quiet_stretch.py.  With spin the fields w = om', h = A_phi', S and p have the other mirror symmetry.
Without arguments: four of the nine cases on coarse grids, one to two minutes.  With "full": the registered runs, about ten minutes.
"""
import os
import sys
import time
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_quiet_stretch as quiet  # noqa: E402
from verify_deformed_charge import floor, need  # noqa: E402


def maximal(Q, a, modes=16, nodes=100):
    """r = R(c) of the slice of largest volume between the horizons of Kerr-Newman, c = cos(theta), as coefficients of P_0, P_2, ..."""
    c, wt = np.polynomial.legendre.leggauss(nodes)
    q, P = 1 - c * c, [np.polynomial.legendre.Legendre.basis(2 * k) for k in range(modes)]
    A, dA = np.array([p(c) for p in P]), np.array([p.deriv()(c) for p in P])
    r0 = (3 + np.sqrt(9 - 8 * (Q * Q))) / 4
    k = np.zeros(modes)
    k[0] = max(r0 - a * a / 3, 1.05)

    def residual(k):                                                # of the volume, integral of sqrt(Sigma (D - q R'^2)) dc
        R, dR = k @ A, k @ dA
        Sig, D = R * R + a * a * c * c, 2 * R - R * R - a * a - Q * Q
        root = np.sqrt(Sig) / np.sqrt(D - q * dR**2)
        return A @ (wt * (R * (D - q * dR**2) / Sig * root + root * (1 - R))) - dA @ (wt * root * q * dR)
    for _ in range(60):
        f = residual(k)
        J = np.array([residual(k + 1e-30j * e).imag / 1e-30 for e in np.eye(modes)]).T
        d = np.linalg.solve(J, -f)
        k = k + d * min(1., .2 / abs(d).max())
        if abs(d).max() < 1e-14:
            break
    need(abs(d).max() < 1e-12 and abs(k[-1]) < 1e-9, "the slice of largest volume")
    return np.polynomial.legendre.Legendre(np.ravel(np.column_stack([k, 0 * k]))[:-1])


class Spinning(quiet.Interior):
    """The interior that starts on the K = 0 slice of Kerr-Newman with M = 1 and spin a = J."""
    MIRROR = 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, 1
    least = .1

    def __init__(self, n, Q, a, Ec, pace=.02, **kw):
        self.a = a
        super().__init__(n, Q, Ec, 0., pace=pace, **kw)

    def start(self):
        R = maximal(self.Q, self.a)
        self.phi, self.T, self.i, self.v = -2 * np.pi / self.rate, np.zeros(2), 0, np.zeros(self.g.n)
        self.put(R(self.g.x), R.deriv()(self.g.x))
        m = self.measure()
        need(max(m["ham"], m["mom"], m["flux"], abs(self.spin()[0] - self.a)) < 1e-9, "the starting slice: constraints, charge and spin")

    def put(self, r, dr):
        """The fields of Kerr-Newman on the slice r(c)."""
        g, Q, a, c = self.g, self.Q, self.a, self.g.x

        def fields(r, c):                                           # ln alpha, ln(eta/q), omega, A_z, A_phi
            q, Sig, D = 1 - c * c, r * r + (a * c)**2, 2 * r - r * r - a * a - Q * Q
            top = (r * r + a * a)**2 + D * a * a * q
            return (.5 * np.log(D * Sig / top), np.log(top / Sig), -a * (2 * r - Q * Q) / top, Q * r / Sig, -Q * a * r * q / Sig)
        q, Sig, D = g.q, r * r + (a * c)**2, 2 * r - r * r - a * a - Q * Q
        root = np.sqrt(Sig * (D - q * dr**2))
        nr, nc = -D / root, q * dr * -1 / root                       # the unit normal, towards smaller r
        up = [v.imag / 1e-30 for v in fields(r + 1e-30j * nr, c + 1e-30j * nc)]
        along = [v.imag / 1e-30 for v in fields(r + 1e-30j * dr, c + 1e-30j)]
        la, X, om = fields(r, c)[:3]
        a2, eta = np.exp(2 * la), q * np.exp(X)
        up[1] = up[1] - 2 * c / q * nc                               # d ln(eta)
        mu = root
        self.y = np.array([la, X, up[0], up[1] / 2, mu, mu * (up[3] - om * up[4]) / a2, along[2], along[4],
                           eta * up[2] / (2 * a2 * q), along[3] - om * along[4], mu * up[4] / eta])

    def step(self, stop, cfl):
        need(self.i < 4000 + 20 * self.g.n, "the number of steps")          # the registered runs need at most 7734
        super().step(stop, cfl)

    def spin(self):
        """J, conserved, and A_phi: the shear part and the part in the light."""
        g, (la, X, sn, sp, mu, Pz, w, h, S, G, pp) = self.g, self.y
        Aphi = -(g.Jp @ h) if self.MIRROR[7] > 0 else -self.up(h)
        return -.5 * self.total(mu * S * g.q + 2 * Pz * Aphi), Aphi

    def up(self, f):                                                # integral of an odd function from c to 1
        return self.g.ends(f * self.g.J1, -1, -1)[1]

    def total(self, f):
        g = self.g
        return g.at[0] @ (g.J @ f + g.Jp @ f)


def spinless(Q, Ec, steps=6000):
    """ln(smallest area / inner horizon) without spin.  Every slice is uniform then: two ordinary equations for ln R^2 and the shear along z."""
    w, d = np.sqrt(2 / (3 * Ec)), np.sqrt(1 - Q * Q)
    r = (3 + np.sqrt(9 - 8 * Q * Q)) / 4

    def f(z, y):                                                    # phi = sinh(z)
        p, q2 = np.sinh(z), Q * Q * np.exp(-2 * y[0])
        E, K = Ec * np.sin(w * p)**2, -np.sin(2 * w * p) / (2 * w)
        N = 1 / (1.5 * y[1]**2 + E / 2 + q2)
        return np.array([N * (2 * K / 3 - y[1]), -K * N * y[1] + (1 - 1.5 * E * N) / 3 - N * q2]) * np.cosh(z)
    h = np.arcsinh(min(4 * (9 * Ec * d / (1 - d)**3)**.25, np.pi / 2 / w)) / steps
    y, z, u = np.array([2 * np.log(r), np.sqrt((2 / r**2 - 2 * Q * Q / r**4) / 1.5)]), 0., []
    while len(u) < 40 or u[-1] < u[-5]:
        k1 = f(z, y)
        k2 = f(z + h / 2, y + h / 2 * k1)
        k3 = f(z + h / 2, y + h / 2 * k2)
        y, z = y + h / 6 * (k1 + 2 * k2 + 2 * k3 + f(z + h, y + h * k3)), z + h
        u.append(y[0])
    k = int(np.argmin(u))
    x = np.arange(k - 2, k + 3)
    p = np.polyfit(x - k, np.array(u)[x] - u[k], 4)
    t = 0.
    for _ in range(20):
        t -= np.polyval(np.polyder(p), t) / np.polyval(np.polyder(p, 2), t)
    return u[k] + np.polyval(p, t) - 2 * np.log(1 - d)


def next_order():
    """ln(A_min/A_-) = 2/3 e (1 + kappa e), e = sqrt(c1/E_c): kappa grows like (3 d - 1)/(24 d) ln E_c, d = sqrt(1 - Q^2)."""
    for Q in (.5, .9, .99):
        d = np.sqrt(1 - Q * Q)
        c1, k = d / (1 - d)**3, []
        for e in (1e-3, 10**-3.5):
            k.append((spinless(Q, c1 / e**2) / (2 / 3 * e) - 1) / e)
        slope, want = (k[1] - k[0]) / np.log(10), (3 * d - 1) / (24 * d)
        print("next order without spin, Q = %g: kappa = %.4f at E_c/c1 = 1e6 and %.4f at 1e7; per unit of ln E_c %.4f, derived %.4f" % (Q, *k, slope, want))
        need(abs(slope / want - 1) < .01, "the logarithm in the next order")
    gap = [np.log(smallest((.9, 1e-3, Ec, 200)) / (1 - np.sqrt(1 - .81))**2) - spinless(.9, Ec) for Ec in (30., 1e3)]
    print("   the full equations with a = 0.001 against the ordinary ones: ln of the area off by %.0e and %.0e" % tuple(gap))
    need(max(abs(v) for v in gap) < 2e-5, "the full equations without spin")


def curvatures(Q=.5, a=.6, r=1.1, n=200):
    """On the slice of constant r in Kerr-Newman: |Ric3| from its metric, and the magnetic part of the Weyl tensor from Psi_2."""
    import sympy as sp
    I = Spinning(n, Q, a, 30.)
    g = I.g
    I.put(np.full(n, r), np.zeros(n))
    Sig = r * r + (a * g.x)**2
    third = (I.y[2] + I.y[3] - np.sqrt((a * a + Q * Q + r * r - 2 * r) * -1 / Sig) * r / Sig) / 3
    I.y[2:4] -= third                                               # sn and sp are the trace-free parts
    m = I.measure()
    c, z = sp.symbols("c z", real=True)
    R, A, q = sp.nsimplify(r), sp.nsimplify(a), 1 - c**2
    S, D = R**2 + A**2 * c**2, 2 * R - R**2 - A**2 - sp.nsimplify(Q)**2
    top = (R**2 + A**2)**2 + D * A**2 * q
    om, eta = -A * (2 * R - sp.nsimplify(Q)**2) / top, q * top / S
    h = sp.Matrix([[S / q, 0, 0], [0, D * S / top + eta * om**2, eta * om], [0, eta * om, eta]])
    x, hi = (c, z, sp.Symbol("p")), h.inv().applyfunc(sp.together)
    G = [[[sum(hi[i, l] * (sp.diff(h[l, j], x[k]) + sp.diff(h[l, k], x[j]) - sp.diff(h[j, k], x[l])) for l in range(3)) / 2 for k in range(3)]
          for j in range(3)] for i in range(3)]
    ric = sp.Matrix(3, 3, lambda j, k: sum(sp.diff(G[i][j][k], x[i]) - sp.diff(G[i][j][i], x[k])
                                           + sum(G[i][i][l] * G[l][j][k] - G[i][k][l] * G[l][j][i] for l in range(3)) for i in range(3)))
    mixed = sp.lambdify(c, hi * ric)
    norm = max(np.sqrt(np.trace(M @ M)) for M in (np.array(mixed(v), float) for v in g.x))
    k = r - 1j * a * g.x
    psi = -1 / k**3 + Q * Q / (k.conj() * k**3)
    return m["ric"] / norm - 1, m["mag"] / (np.sqrt(6) * abs(psi.imag)).max() - 1


CASES = [(.9, .1, 30.), (.9, .1, 100.), (.5, .5, 30.), (.5, .5, 100.), (.5, .5, 300.), (.2, .9, 30.), (.2, .9, 100.), (0., .6, 30.), (0., .6, 100.)]
PARTS = .5, .75, 1., 1.25, 1.5, 1.75, 1.9
OTHER = dict(share=(.1, .2, .4, .3), width=.045, pace=.03)           # a different rule for the points
LINEAR = -4.397548315197735                                         # B/J at t = 4, from Ahrazzle's report in #103
KEYS = "s2 ric rho mag share".split()

# from the registered runs (finest grid): largest sigma^2, |Ric3|, light, magnetic up to phase 1; the same from 1 to 1.9; twist share
# around phase 1 and at 3/2; smallest area/4pi
TABLE = {
    (.9, .1, 30.): (28.29, 3.672, 5.224, 0.6254, 30.01, 0.01141, 0.03327, 0.1381, 0.001553, 4.558e-07, 0.4046),
    (.9, .1, 100.): (98.14, 3.97, 6.069, 0.636, 100, 0.01043, 0.01589, 0.2832, 0.001137, 8.323e-09, 0.3758),
    (.5, .5, 30.): (33.23, 27.12, 11.6, 15.33, 30.23, 0.6774, 0.1808, 2.332, 0.209, 0.0004584, 0.4517),
    (.5, .5, 100.): (108.3, 37.23, 17.87, 20.04, 100, 0.106, 0.5034, 1.644, 0.4052, 1.747e-05, 0.398),
    (.5, .5, 300.): (315, 45.13, 23.02, 23.2, 300, 0.05927, 1.008, 0.9816, 0.7028, 1.982e-06, 0.3709),
    (.2, .9, 30.): (36.51, 8.708, 0.2196, 6.145, 30, 1.714, 0.4099, 4.065, 0.686, 1.035e-05, 1.261),
    (.2, .9, 100.): (108, 9.588, 0.2439, 6.658, 100, 2.581, 0.307, 8.11, 0.8933, 1.154e-06, 1.227),
    (0., .6, 30.): (81.64, 89.63, 0, 64.7, 30.09, 5.545, 0, 8.043, 1, 0.001634, 0.5382),
    (0., .6, 100.): (190.3, 143, 0, 104.1, 100, 5.357, 0, 12.27, 0.9999, 2.222e-05, 0.4742),
}


def follow(job):
    """Largest values in each part of the way, the twist share at phase 3/2, the smallest area against its limits, and the errors."""
    Q, a, Ec, n, cfl, rule = job
    I = Spinning(n, Q, a, Ec, **(OTHER if rule else {}))
    top, area, tight, ham, dJ, dQ, times = [], np.inf, [np.inf, np.inf], 0., 0., 0., []
    began = time.time()
    try:
        with np.errstate(all="raise", under="ignore"):
            for part in PARTS:
                stop, best = (part - 2) * np.pi / I.rate, np.zeros(5)
                while I.phi < stop:
                    I.step(stop, cfl)
                    if I.i % 3 == 0 or I.phi >= stop:
                        m, (J, A) = I.measure(), I.spin()
                        best = np.maximum(best, [m[k] for k in KEYS])
                        area = min(area, m["area"])
                        geo = abs(I.total(I.y[4] * I.y[8] * I.g.q)) / 2      # the part of the spin that sits in the geometry
                        for i, j in enumerate((geo, abs(J))):
                            tight[i] = min(tight[i], np.log(m["area"] / (8 * np.pi * max(j, 1e-300))) + Ec * m["area"] / (8 * np.pi))
                        ham, dJ, dQ = max(ham, m["ham"]), max(dJ, abs(J / a - 1)), max(dQ, m["flux"])
                if not m["ham"] < .5:
                    break
                top.append(list(best) + [m["share"], m["area"], I.T[0], I.T[1], m["ham"]])
    except (np.linalg.LinAlgError, FloatingPointError):
        pass
    return dict(top=top, area=area, tight=tight, ham=ham, dJ=dJ, dQ=dQ, steps=I.i, phase=2 + I.phi * I.rate / np.pi, sec=time.time() - began)


def dipole(job):
    """Part A: B/J at proper time 4 for Q = 0.9, E_c = 30, and the largest error of r^4 Om'/alpha - 4 Q B = -6 J up to there."""
    a, n, cfl, rule = job
    I, rows, worst = Spinning(n, .9, a, 30., **(OTHER if rule else {})), [], 0.
    while I.T[0] < 4.2:
        I.step(0., cfl)
        g, la, X, S = I.g, I.y[0], I.y[1], I.y[8]
        eta = g.q * np.exp(X)
        s2 = eta / (g.at[0] @ eta)                                  # sin(theta)^2 of the round sphere
        B = -I.spin()[1] / s2
        rows.append((I.T[0], *B[[0, n // 2, -1]] / a))
        if I.T[0] <= 4:
            worst = max(worst, abs((2 * S * g.q * np.exp(la) * eta / s2**2 - 3.6 * B) / (-6 * a) - 1).max())
    r = np.array(rows)
    k = np.searchsorted(r[:, 0], 4.)
    r = r[k - 3:k + 3]
    return [np.polyval(np.polyfit((r[:, 0] - 4) / np.ptp(r[:, 0]), r[:, j], 4), 0.) for j in (1, 2, 3)], worst


def predicted(Q, a):
    """Area/4pi of the inner horizon, and c1 in: area = inner area * (1 + c1/K^2) on slices of large K in general relativity."""
    c, wt = np.polynomial.legendre.leggauss(200)
    d = np.sqrt(1 - Q * Q - a * a)
    r, A, q = 1 - d, (1 - d)**2 + a * a, 1 - c * c
    Sig = r * r + (a * c)**2                                        # height of the slice above the horizon: delta = 2 d/(4 Sig K^2)
    return A, wt @ ((2 * r + d * a * a * q / A) * 2 * d / (4 * Sig * A) - a**4 * q * c * c / (2 * Sig**3)) / 2


def identity():
    """The step behind Ahrazzle's limit (#106, section 1.2): with W = 1 + c^2 x^2 the test function gives squares, a total derivative and 2 c j."""
    import sympy as sp
    x, c, lam = sp.symbols("x c lam", real=True)
    f, P, u, v = [sp.Function(k, real=True)(x) for k in ("f", "P", "psi", "chi")]
    D, W = lambda e: sp.diff(e, x), 1 + c**2 * x**2
    U = sp.expand(D((1 - sp.I * c * x) * (u - sp.I * v)) * D((1 + sp.I * c * x) * (u + sp.I * v)))
    left = f * D(sp.sqrt(W))**2 - D(D(f)) * W / 2 + lam * W - W * P**2 / f - W * (D(u)**2 + D(v)**2)
    right = -W / f * (P - c * f / W)**2 - U - 2 * c * (P + v * D(u) - u * D(v))
    total = -D(f) * W / 2 + f * D(W) / 2 + lam * (x + c**2 * x**3 / 3) + c**2 * x * (u**2 + v**2)
    need(sp.simplify(sp.expand(left - right - D(total))) == 0, "the identity behind the limit for charge and spin together")


def together(Q, J, Ec):
    """Smallest area/4pi = m allowed by (2J/m)^2 <= (1 + l - s)(1 + l/3 + s), l = Ec m/2, s = Q^2/m, for the full J (Ahrazzle, #106)."""
    low, high = 1e-9, 10.
    for _ in range(100):
        m = np.sqrt(low * high)
        l, s = Ec * m / 2, Q * Q / m
        low, high = (low, m) if 1 + l - s > 0 and (2 * J / m)**2 <= (1 + l - s) * (1 + l / 3 + s) else (m, high)
    return high


def smallest(job):
    """Smallest cross-section of the first bounce, area/4pi, by a parabola through three steps."""
    Q, a, Ec, n = job
    I, r = Spinning(n, Q, a, Ec), []
    while len(r) < 50 or r[-1][1] < 1.05 * min(v[1] for v in r) and I.phi < -np.pi / I.rate:
        I.step(0., .9)
        r.append((I.phi, I.total(I.y[4] * np.exp(-I.y[0]))))
    r = np.array(r)
    k = r[:, 1].argmin()
    p = np.polyfit(r[k - 1:k + 2, 0] - r[k, 0], r[k - 1:k + 2, 1], 2)
    return p[2] - p[1]**2 / (4 * p[0])


def summary(c, r):
    """Largest sigma^2, |Ric3|, light, magnetic up to phase 1 and from 1 to 1.9; twist share around phase 1 and at 3/2; area; limits."""
    t = np.array(r["top"])
    need(len(t) == len(PARTS), "the run gets to phase 1.9")
    return np.concatenate([t[:3, :4].max(0), t[3:, :4].max(0), [t[2:4, 4].max(), t[4, 5], r["area"] / (4 * np.pi)]])


def judge(c, best, pairs):
    Q, a, Ec = c
    b, small = summary(c, best), np.r_[np.full(8, .01 * Ec), 0, 0, 0]        # a curvature below E_c/100 counts as E_c/100
    apart = lambda x, y: abs(np.maximum(x, small) / np.maximum(y, small) - 1).max()
    gap = max(apart(summary(c, u), summary(c, v)) for u, v in pairs)
    need(gap < .05, "the grids agree")
    need(best["dJ"] < 1e-3 and best["dQ"] < 1e-3, "spin and charge are conserved")
    need(best["ham"] < .1, "the constraint")
    need(b[:4].max() < 100 * Ec, "B: one bounce")
    need(b[4:8].max() < 100 * Ec, "C: two bounces")
    need(4 * np.pi * b[10] >= floor(Q, Ec) and best["tight"][0] >= 0, "D: the charge limit and the proven spin limit")
    need(b[10] >= together(Q, a, Ec), "the limit for charge and spin together")
    need(b[9] < b[8], "E: the second bounce undoes the twist")
    need(apart(b, np.array(TABLE[c])) < .02, "the table in CHARGE_AND_SPIN.md")
    return b, gap


def main():
    full, began = "full" in sys.argv[1:], time.time()
    if full:                                                         # points, step, rule for the points
        kinds = {c: [(n, .9, 0) for n in ((800, 560, 400) if c != (.2, .9, 100.) else (1120, 800, 560, 400))] + [(560, .6, 1)] for c in CASES}
    else:
        kinds = {c: [(280, .9, 0), (200, .9, 0)] for c in (CASES[0], CASES[2])}
        kinds.update({c: [(400, .9, 0), (280, .9, 0)] for c in (CASES[5], CASES[8])})
    jobs = sorted([c + k for c in kinds for k in kinds[c]], key=lambda j: -j[3]**2 / j[4])
    small = [(1e-3, 800, .9, 0), (1e-3, 560, .9, 0), (1e-3, 400, .9, 0), (1e-3, 560, .6, 1), (1e-2, 560, .9, 0)] if full else \
            [(1e-3, 200, .9, 0), (1e-3, 100, .9, 0), (1e-2, 100, .9, 0)]
    identity()
    off = curvatures()
    print("exact slice r = 1.1 of Kerr-Newman, Q = 0.5, a = 0.6: |Ric3| off by %.0e, magnetic part by %.0e" % off)
    need(max(abs(v) for v in off) < 1e-6, "the curvatures as measured")
    next_order()
    sizes = [(.7, .3, 1e7, 200), (0., .6, 1e7, 200), (.2, .9, 1e7, 200)]
    if full:
        sizes = [(Q, a, Ec, 200) for Q, a in ((.9, .1), (.7, .3), (.5, .5), (.2, .9), (0., .6)) for Ec in (30., 100., 1e3, 1e5, 1e7)]
    with Pool(4) as pool:
        least = pool.map_async(smallest, sizes, chunksize=1)
        linear = pool.map_async(dipole, small, chunksize=1)
        runs = dict(zip(jobs, pool.map(follow, jobs, chunksize=1)))
        linear, least = linear.get(), least.get()
    for (a, n, *_), (v, worst) in zip(small, linear):
        print("A: a = %g, %d points: B/J at t = 4: %.6f %.6f %.6f (equator, middle, pole); -6J to %.1e" % (a, n, *v, worst))
    need(max(abs(x / LINEAR - 1) for v, worst in linear[:-1] for x in v + [LINEAR * (1 + worst)]) < 1e-3, "A: Ahrazzle's first-order result")
    limit = linear[0][0][0] + (linear[0][0][0] - linear[-1][0][0]) / 99
    print("   to zero spin: %.7f; Ahrazzle: %.7f" % (limit, LINEAR))
    need(abs(limit - LINEAR) < 2e-5, "A: in the limit of small spin")
    for (Q, a, Ec, n), A in zip(sizes, least):
        inner, c1 = predicted(Q, a)
        ratio = np.log(A / inner) / np.sqrt(4 * c1 / (9 * Ec))
        print("size of the bounce, Q = %g, a = %g, E_c = %.0e: A/4pi = %.5f, inner horizon %.5f, ln of the ratio / predicted = %.4f" % (Q, a, Ec, A, inner, ratio))
        need(abs(ratio - 1) < (.02 if Ec > 1e6 else .2), "the size of the bounce")
    print("  Q   a  E_c   largest up to phase 1: sigma^2 |Ric3| light magnetic    later, up to 1.9                     twist: ~1, 3/2"
          "    A/4pi  limits: charge, both   grids  ham   J     Q     steps")
    for c in kinds:
        r = [runs[c + k] for k in kinds[c]]
        b, gap = judge(c, r[0], [(r[0], r[1])] + ([(r[kinds[c].index((560, .9, 0))], r[-1])] if full else []))
        print("%3g %3g %4g  " % c, " %9.4g %9.4g %9.4g %9.4g " % tuple(b[:4]), " %9.4g %9.4g %9.4g %9.4g " % tuple(b[4:8]),
              " %.3f %.0e  %.4f %.4f %.4f " % (*b[8:], floor(c[0], c[2]) / (4 * np.pi), together(*c)), " %.0e %.0e %.0e %.0e %5d" % (gap, r[0]["ham"], r[0]["dJ"], r[0]["dQ"], r[0]["steps"]))
    print("PASS (%.0f s)" % (time.time() - began))


if __name__ == "__main__":
    main()
