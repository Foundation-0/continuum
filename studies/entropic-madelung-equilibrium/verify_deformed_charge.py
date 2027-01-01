"""Checks for DEFORMED_CHARGE.md: the charged interior of the clock wall with a finite twist, full equations.

Slices alpha^2 dz^2 + eta (dphi + om dz)^2 + g dX^2 with density mu, g alpha^2 eta = mu^2.  Everything depends on t and X only,
and is mirror-symmetric in the equator X = 0, so only X > 0 is stored.  The clock phi is used as time.  G = c = M = 1.
"""
import os
import sys
import time
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
from multiprocessing import Pool

import numpy as np
from numpy.polynomial import legendre as Lg


def need(ok, what):
    if not ok:
        raise RuntimeError("FAILED: " + what)


class Grid:
    """The n points X > 0 of a Gauss-Legendre rule with 2n points.  Functions are even or odd in X.
    De, Do differentiate an even, an odd function; J integrates an even one from X = 0; at[0], at[1] = value of an even one at 0, 1."""
    def __init__(self, n):
        x, w = Lg.leggauss(2 * n)
        x, w, k = x[n:], w[n:], np.arange(2 * n)
        V = Lg.legvander(x, 2 * n)
        C = (V[:, :-1] * w[:, None]).T * (2 * k + 1)[:, None]       # coefficients; rows of the wrong parity are not used
        e, o = k[::2], k[1::2]
        d = np.zeros((2 * n, 2 * n))
        for j in k[1:]:
            d[:j, j] = Lg.legder(np.eye(2 * n)[j])[:j]
        i = np.array([(np.eye(2 * n + 1)[j + 1] - (np.eye(2 * n + 1)[j - 1] if j else 0)) / (2 * j + 1) for j in e]).T
        f = np.exp(-36 * (k / (2 * n - 1))**24)
        self.n, self.x, self.w, self.q = n, x, w, 1 - x * x
        self.De, self.Do = V[:, o] @ d[np.ix_(o, e)] @ C[e], V[:, e] @ d[np.ix_(e, o)] @ C[o]
        self.J, self.at = V @ i @ C[e], Lg.legvander(np.array([0., 1.]), 2 * n - 1)[:, e] @ C[e]
        self.Fe, self.Fo = V[:, e] @ (f[e, None] * C[e]), V[:, o] @ (f[o, None] * C[o])
        self.Ce = C[e]


def magnetic(s, ds, k, tau):
    """Norm of the magnetic part of the Weyl tensor, B_ij = curl of the shear, for fields that depend on one direction x only.
    s = (sn, sp, s_np), ds = their derivatives along x (proper length), k = (k_n, k_p) and tau = k_np: the extrinsic curvature of the
    orbits, half the derivative of their metric.  From D_x e_p = tau e_n, D_x e_n = -tau e_p, (D_A s)(x, B) = -(k s)_AB + k_AB s_xx."""
    (sn, sp, c), (kn, kp), sx = s, k, -s[0] - s[1]
    dn, dp, dc = ds[0] + 2 * tau * c, ds[1] - 2 * tau * c, ds[2] + tau * (sp - sn)
    np_, pn = kn * c + tau * sp, tau * sn + kp * c                  # (k s)_np and (k s)_pn
    bnn, bpp = -(dc + pn - tau * sx), dc + np_ - tau * sx
    bnp = .5 * (dn + kn * sn + tau * c - kn * sx - dp - kp * sp - tau * c + kp * sx)
    return np.sqrt((pn - np_)**2 + bnn**2 + bpp**2 + 2 * bnp**2)


class Interior:
    """eta = q e^X.  Frame: n along z - om phi, and phi.  sn, sp = shear along n and phi; S = s^z_phi / q, so the twist shear is
    sigma(n, phi) = q S alpha / sqrt(eta).  Light: A = A_phi, G = A_z' - om A_phi', momenta Pz = Pi^z and p = Pi^phi + om Pi^z.
    Written this way nothing small is found by subtracting large numbers, however small alpha becomes."""
    NAMES = "la X sn sp mu Pz om S A G p".split()                   # the first six are even, the others odd

    def __init__(self, n, Q, Ec, eps, step=.4, crowd=3.):
        g = self.g = Grid(n)
        self.Q, self.Ec, self.rate, self.cfl, self.eps = Q, Ec, np.sqrt(2 / (3 * Ec)), step, eps
        # cos(theta) = tanh(k X)/tanh(k) puts more points near the poles
        x, xp = np.tanh(crowd * g.x) / np.tanh(crowd), crowd / np.cosh(crowd * g.x)**2 / np.tanh(crowd)
        self.cos = x
        ratio = np.sinh(crowd * (1 - g.x)) * np.sinh(crowd * (1 + g.x)) / (np.sinh(crowd) * np.cosh(crowd * g.x))**2 / g.q
        r, q = (3 + np.sqrt(9 - 8 * Q * Q)) / 4, ratio * g.q        # q = sin(theta)^2
        a2, s0, rho = 2 / r - 1 - Q * Q / r**2, np.sqrt((2 / r**2 - 2 * Q * Q / r**4) / 6), Q * Q / r**4
        # twist: s^z_phi = 3 c x q; eps = its largest share of the shear (at x^2 = 1/2) before the constraint is solved
        c = np.sqrt(eps / (1 - eps) * 6 * s0**2 / (a2 / (r * r) * 9 / 2))
        sig2 = 6 * s0**2 + 2 * c * c * a2 / (r * r) * 9 * q * x**2
        Lap, psi = g.Do @ ((q / xp)[:, None] * g.De) / (r * r * xp[:, None]), np.ones(n)
        for _ in range(20):                                         # 8 Lap psi = R psi - sig2 psi^-7 - 2 rho psi^-3
            f = -8 * Lap @ psi + 2 / r**2 * psi - sig2 * psi**-7 - 2 * rho * psi**-3
            dp = np.linalg.solve(-8 * Lap + np.diag(2 / r**2 + 7 * sig2 * psi**-8 + 6 * rho * psi**-4), -f)
            psi = psi + dp
        need(abs(dp).max() < 1e-7 and psi.min() > 0, "the starting slice obeys the constraint")
        o = np.zeros(n)
        self.y = np.array([.5 * np.log(a2) + 2 * np.log(psi), 2 * np.log(r) + np.log(ratio) + 4 * np.log(psi), 2 * s0 * psi**-6,
                           -s0 * psi**-6, np.sqrt(a2) * r * r * xp * psi**6, Q * xp, o, 3 * c * x * ratio * psi**-6, o, o, o])
        self.phi, self.T, self.i, self.c = 0., np.zeros(2), 0, c    # T = proper time at the equator and at the pole

    def E(self, p):
        return self.Ec * np.sin(self.rate * p)**2

    def K(self, p):
        return -np.sin(2 * self.rate * p) / (2 * self.rate)

    def lapse(self, y, p):
        g, (la, X, sn, sp, mu, Pz, om, S, A, G, pp) = self.g, y
        a2, eta = np.exp(2 * la), g.q * np.exp(X)
        dt, dA, tw = a2 * eta, g.Do @ A, S * S * a2 * g.q * np.exp(-X)  # tw = sigma(n, phi)^2
        s2 = sn**2 + sp**2 + (sn + sp)**2 + 2 * tw
        en, ep = a2 * (Pz / mu)**2, eta * (pp / mu)**2              # squares of the electric components
        bn, bp = eta * (G / mu)**2, a2 * (dA / mu)**2               # g^xx (A'_n)^2 and g^xx (A'_phi)^2
        rho = en + ep + bn + bp
        M = -g.Do @ ((dt / mu)[:, None] * g.De)
        M[np.diag_indices(g.n)] += mu * (s2 + rho + self.E(p) / 2)
        return np.linalg.solve(M, mu), s2, tw, en, ep, bn, bp, a2, eta, dt, dA

    def rhs(self, y, p):
        g, De, Do, (la, X, sn, sp, mu, Pz, om, S, A, G, pp) = self.g, self.g.De, self.g.Do, y
        N, s2, tw, en, ep, bn, bp, a2, eta, dt, dA = self.lapse(y, p)
        E, K, rho, F, eX = self.E(p), self.K(p), en + ep + bn + bp, N / mu, np.exp(X)
        dla, dX, dom = De @ la, De @ X, Do @ om
        deta, om_ = eX * (g.q * dX - 2 * g.x), 2 * N * S * a2 / eX
        cen = N * eta**2 * dom**2 / (2 * mu**2)
        t = (1 + N * rho - 1.5 * E * N) / 3 + N * (2 / 3 * rho - 2 * (bn + bp))
        m = (g.w * N * mu).sum() / (g.w * mu).sum()                 # shift that keeps the profile of the density
        b = K * (m * (g.J @ mu) - g.J @ (N * mu)) / mu
        return np.array([
            N * (sn + K / 3) + b * dla,
            2 * N * (sp + K / 3) + b * (dX - 2 * g.x / g.q),
            -K * N * sn + Do @ (F * 2 * dt * dla) / (2 * mu) + cen - 2 * N * tw + t + 2 * N * (bn - en) + b * (De @ sn),
            -K * N * sp + Do @ (F * a2 * deta) / (2 * mu) - cen + 2 * N * tw + t + 2 * N * (bp - ep) + b * (De @ sp),
            N * K * mu + Do @ (b * mu),
            Do @ (F * eta * G) + Do @ (b * Pz),
            om_ + b * dom,
            -K * N * S + (g.q * (De @ (F * eX**2 * dom)) - 4 * g.x * F * eX**2 * dom) / (2 * mu)
            + 2 * N * eX * (G * dA - Pz * pp) / mu**2 + b * (Do @ S - 2 * g.x / g.q * S),
            F * eta * pp + b * dA,
            De @ (F * a2 * Pz) + F * eta * pp * dom - om_ * dA + De @ (b * G),
            De @ (F * a2 * dA) - F * eta * dom * G + om_ * Pz + De @ (b * pp)]), N, s2 + rho, dt

    def step(self, stop):
        g, p, y = self.g, self.phi, self.y
        k1, N, e, dt = self.rhs(y, p)
        fast = (N * (np.sqrt(e) + abs(self.K(p)) + np.sqrt(self.E(p)))).max() + (N * np.sqrt(dt / g.q) / y[4]).max() * g.n * 2 / 3 + self.rate
        h = min(self.cfl / fast, stop - p)
        k2, n2 = self.rhs(y + h / 2 * k1, p + h / 2)[:2]
        k3, n3 = self.rhs(y + h / 2 * k2, p + h / 2)[:2]
        k4, n4 = self.rhs(y + h * k3, p + h)[:2]
        y = y + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        self.y = np.concatenate([y[:6] @ g.Fe.T, y[6:] @ g.Fo.T])
        self.phi, self.T, self.i = p + h, self.T + h / 6 * (g.at @ (N + 2 * n2 + 2 * n3 + n4)), self.i + 1

    def measure(self):
        g, De, Do, (la, X, sn, sp, mu, Pz, om, S, A, G, pp) = self.g, self.g.De, self.g.Do, self.y
        N, s2, tw, en, ep, bn, bp, a2, eta, dt, dA = self.lapse(self.y, self.phi)
        E, rho, dla, dX, dom = self.E(self.phi), en + ep + bn + bp, De @ la, De @ X, Do @ om
        deta = np.exp(X) * (g.q * dX - 2 * g.x)
        ddt, cen = a2 * (deta + 2 * eta * dla), eta**2 * dom**2 / (2 * mu**2)
        R = -(Do @ ddt - ddt * (De @ mu) / mu - a2 * dla * deta) / mu**2 - cen
        rn, rp = -Do @ (2 * dt * dla / mu) / (2 * mu) - cen, -Do @ (a2 * deta / mu) / (2 * mu) + cen
        rt = -De @ (eta**2 * dom / mu) / (2 * mu) * np.sqrt(a2 / eta)
        ric = np.sqrt(rn**2 + rp**2 + 2 * rt**2 + (R - rn - rp)**2)
        ham = abs(R + E - s2 - 2 * rho).max() / (abs(R) + E + s2 + 2 * rho).max()
        gi, sx = np.sqrt(dt) / mu, -sn - sp
        terms = De @ sx, (sx - sn) * dla, .5 * (sx - sp) * deta / eta, -g.q * S * dom, -2 * (Pz * G + pp * dA) / mu
        mom = abs(gi * sum(terms)).max() / max((s2 + 2 * rho).max()**1.5, max(abs(gi * t).max() for t in terms))
        root = np.sqrt(a2 / eta)
        shear = sn, sp, g.q * S * root
        slope = gi * (De @ sn), gi * (De @ sp), np.exp(la + X / 2) / mu * (g.q * (Do @ (S * np.exp(la - X / 2))) - g.x * S * np.exp(la - X / 2))
        mag = magnetic(shear, slope, (gi * dla, gi * deta / (2 * eta)), gi * dom / (2 * root))
        tail = max((lambda v: v[-g.n // 4:].max() / v.max())(abs(g.Ce @ f)) for f in (la, X, sn, sp))
        return dict(ph=self.phi * self.rate / np.pi, Te=self.T[0], Tp=self.T[1], area=4 * np.pi * (g.w * mu / np.sqrt(a2)).sum(), s2=s2.max(),
                    ric=ric.max(), rho=rho.max(), share=(2 * tw / (s2 + 2 * rho)).max(), share_s=(2 * tw / s2).max(), mag=mag.max(), N=N.min(),
                    ham=ham, mom=mom, tail=tail, flux=abs((g.w * Pz).sum() / self.Q - 1),
                    stretch=(np.exp(la) / np.exp(la).min()).max(), circ=(g.at[0] @ np.exp(X / 2)))

    def to(self, phase, every=1):
        """Follow up to phi w = phase * pi.  Returns the largest values on the way and the smallest area."""
        top = {k: -np.inf for k in ("s2", "ric", "rho", "mag", "share", "ham", "mom", "area")}
        while self.phi < phase * np.pi / self.rate - 1e-12:
            self.step(phase * np.pi / self.rate)
            if self.i % 50 == 0:
                need(self.measure()["ham"] < .3, "the run lost its resolution, or the equations are wrong")
            if self.i % every == 0:
                m = self.measure()
                m["area"] *= -1
                top = {k: max(v, m[k]) for k, v in top.items()}
        return top


def linear(Q, Ec, phase, wd, steps=16000):
    """The undisturbed interior and a small twist om = 3 x w, A = 3 x q u on it, from equations derived separately:
    (r^4 w'/(2a))' = -2 r^2 w/a - 2 Q u',  (a u' - Q w)' = -6 a u/r^2 in proper time.  Returns r, a, t, w, u."""
    rate, r = np.sqrt(2 / (3 * Ec)), (3 + np.sqrt(9 - 8 * Q * Q)) / 4
    a = np.sqrt(2 / r - 1 - Q * Q / r**2)
    y = np.array([np.log(r), np.log(a), np.sqrt((2 / r**2 - 2 * Q * Q / r**4) / 6), 0, 0, 0, r**4 / (2 * a) * wd, 0])

    def f(p, y):
        r, a, s, K, E = np.exp(y[0]), np.exp(y[1]), y[2], -np.sin(2 * rate * p) / (2 * rate), Ec * np.sin(rate * p)**2
        ud = (y[7] + Q * y[4]) / a
        return np.array([K / 3 - s, K / 3 + 2 * s, -K * s + (1 / r**2 - 2 * Q * Q / r**4) / 3, 1, y[6] * 2 * a / r**4, ud,
                         -2 * r * r * y[4] / a - 2 * Q * ud, -6 * a * y[5] / r**2]) / (E + 1 / r**2 + 3 * s * s)
    h = phase * np.pi / rate / steps
    for i in range(steps):
        p = i * h
        k1 = f(p, y)
        k2 = f(p + h / 2, y + h / 2 * k1)
        k3 = f(p + h / 2, y + h / 2 * k2)
        y = y + h / 6 * (k1 + 2 * k2 + 2 * k3 + f(p + h, y + h * k3))
    return np.exp(y[0]), np.exp(y[1]), y[3], y[4], y[5]


CASES = [(Q, Ec, eps) for Q, Ec in ((.9, 30.), (.5, 100.), (.2, 300.)) for eps in (0., 1e-4, .01, .1)]
# from the registered runs (three grids, two step sizes): smallest area; largest sigma^2, |Ric_3|, light energy and magnetic
# curvature up to phase 1, then the same between phases 1 and 1.9; largest share of the twist.  One value is not from the finest
# grid: |Ric_3| = 5.64 for (0.9, 30, 0.1), found with 112 to 160 points; 192 and 224 give 5.70 and 5.83, with more rounding at the start
TABLE = {
    (0.9, 30., 0): (4.79354, 27.94, 3.708, 5.567, 0, 30, 0.01, 4.05e-05, 0, 0),
    (0.9, 30., 0.0001): (4.79358, 27.94, 3.709, 5.567, 0.2894, 30.02, 0.02218, 0.0002551, 0.0432, 0.4133),
    (0.9, 30., 0.01): (4.79826, 27.98, 3.851, 5.654, 2.821, 30.17, 0.2115, 0.02365, 0.5035, 0.8554),
    (0.9, 30., 0.1): (4.84298, 28.3, 5.641, 6.633, 7.197, 30.59, 0.7966, 0.2218, 0.96, 0.807),
    (0.5, 100., 0): (0.771942, 23.95, 23.02, 66.25, 0, 100.3, 0.6572, 0.05399, 0, 0),
    (0.5, 100., 0.0001): (0.77204, 23.96, 23.05, 66.25, 1.322, 100.4, 0.731, 0.06026, 0.6917, 0.04233),
    (0.5, 100., 0.01): (0.781743, 24.53, 25.58, 65.7, 12.89, 102.5, 3.742, 0.7623, 9.93, 0.4456),
    (0.5, 100., 0.1): (0.874054, 30.37, 37.62, 60.2, 34.36, 117.6, 27.52, 10.74, 11.43, 0.1278),
    (0.2, 300., 0): (0.259822, 267.4, 68.4, 93.57, 0, 309.7, 22.48, 10.1, 0, 0),
    (0.2, 300., 0.0001): (0.260464, 267.4, 70.46, 93.63, 34.34, 311.6, 24.57, 11.2, 12.73, 0.02498),
    (0.2, 300., 0.01): (0.309588, 266.4, 183.4, 99.23, 227, 392, 174.8, 82.69, 140.5, 0.3352),
    (0.2, 300., 0.1): (0.522946, 263.1, 466.7, 120.2, 325, 580.2, 456.2, 165.3, 68.11, 0.6968),
}


def run(job):
    Q, Ec, eps, n, step, crowd, every = job
    I = Interior(n, Q, Ec, eps, step, crowd)
    start = I.measure()
    one, two = I.to(1., every), I.to(1.9, every)
    out = [min(start["area"], -one["area"], -two["area"])] + [max(start[k], one[k]) for k in ("s2", "ric", "rho", "mag")]
    out += [two[k] for k in ("s2", "ric", "rho", "mag")] + [max(start["share"], one["share"], two["share"])]
    if not eps:
        need(max(out[4], out[8]) < 1e-3 * Ec, "no magnetic part without a twist")
        out[4] = out[8] = 0                                          # rounding
    return np.array(out), max(one["ham"], two["ham"]), max(one["mom"], two["mom"]), start["ham"], I.i


def curl_test():
    """magnetic() against the general curl with Christoffel symbols, for arbitrary functions of x."""
    import sympy as sp
    x, z, f = sp.symbols("x z f")
    y, al, et, om, g = (x, z, f), sp.exp(x / 3), 1 + x**2 / 2, sp.sin(x) / 2 + 1, sp.exp(x / 5)
    a, b, c = sp.cos(x) / 3, x**2 / 7 - x / 2, sp.sin(2 * x) / 5     # sn, sp, s_np
    e = sp.Matrix([[g, 0, 0], [0, al, 0], [0, sp.sqrt(et) * om, sp.sqrt(et)]])  # co-frame x, n, phi in the coordinates x, z, phi
    h, s = e.T * e, e.T * sp.Matrix([[-a - b, 0, 0], [0, a, c], [0, c, b]]) * e
    hi, R3 = h.inv(), range(3)
    G = [[[sum(hi[i, m] * (sp.diff(h[m, j], y[k]) + sp.diff(h[m, k], y[j]) - sp.diff(h[j, k], y[m])) for m in R3) / 2 for k in R3] for j in R3] for i in R3]
    at = {x: sp.Rational(4, 5)}
    D = np.array([[[float((sp.diff(s[i, j], y[k]) - sum(G[m][k][i] * s[m, j] + G[m][k][j] * s[i, m] for m in R3)).subs(at)) for j in R3] for i in R3] for k in R3])
    ei = np.linalg.inv(np.array(e.subs(at)).astype(float))          # columns: frame vectors
    D = np.einsum("kij,kc,ia,jb->cab", D, ei, ei, ei)
    eps = np.array([[[(i - j) * (j - k) * (k - i) / 2 for k in R3] for j in R3] for i in R3])
    B = np.einsum("kli,kjl->ij", eps, D)
    B = np.sqrt((((B + B.T) / 2)**2).sum())
    v = lambda q: float(q.subs(at))
    mine = magnetic([v(q) for q in (a, b, c)], [v(sp.diff(q, x) / g) for q in (a, b, c)],
                    [v(sp.diff(al, x) / al / g), v(sp.diff(et, x) / et / 2 / g)], v(sp.sqrt(et) / al * sp.diff(om, x) / 2 / g))
    need(abs(mine / B - 1) < 1e-12 and B > .1, "magnetic part of the Weyl curvature")
    print("The formula for the magnetic part of the curvature agrees with the general curl")


def floor(Q, Ec):
    return 4 * np.pi * (np.sqrt(1 + 2 * Ec * Q * Q) - 1) / Ec           # Theorem 10


def linear_test(job):
    """A tiny twist in the full equations against the separate linear ones."""
    Q, Ec = job
    I, worst = Interior(64, Q, Ec, 1e-9), 0
    r = (3 + np.sqrt(9 - 8 * Q * Q)) / 4
    wd = 2 * (2 / r - 1 - Q * Q / r**2) / r**2 * I.c
    j = I.g.n // 2
    for ph in (.5, 1., 1.5, 1.9):
        I.to(ph, 10**9)
        r, a, t, w, u = linear(Q, Ec, ph, wd)
        area, x = I.measure()["area"], I.cos[j]
        ww, uu = I.y[6][j] / (3 * x), I.y[8][j] / (3 * x * (1 - x * x))
        # the two fields measured by their energy, so that a zero of one of them does no harm
        size = np.hypot(r * w / a, 2 * u / r)
        worst = max(worst, abs(area / (4 * np.pi * r * r) - 1), abs(I.T / t - 1).max(), np.hypot(r / a * (ww - w), 2 / r * (uu - u)) / size)
    return Q, Ec, worst


def main():
    full = "full" in sys.argv[1:]
    began = time.time()
    curl_test()
    with Pool(4) as pool:
        for Q, Ec, worst in pool.imap(linear_test, ((.9, 30.), (.5, 100.), (.2, 300.))):
            print("Q = %g, E_c = %g: a tiny twist follows the linear equations through both bounces to %.0e" % (Q, Ec, worst), flush=True)
            need(worst < 1e-4, "linear growth")
        hard = (.9, 30., .1)
        jobs = []
        for c in CASES:
            if full:
                jobs += [c + (n, s, 4. if c == hard else 3., 1) for n in ((160, 192, 224) if c == hard else (96, 128, 160)) for s in (.4, .2)]
            else:
                jobs.append(c + ((128, .4, 4., 4) if c == hard else (112 if c == (.2, 300., .1) else 80, .4, 3., 3)))
        jobs.sort(key=lambda j: -j[3]**2 / j[4] * j[5]**4)              # long ones first
        res = dict(zip(jobs, pool.map(run, jobs, chunksize=1)))
    print("Largest values up to phase 1 | between phases 1 and 1.9")
    print("   Q  E_c     eps   area/floor   sigma^2     |Ric|     light   magnetic |  sigma^2     |Ric|     light  magnetic   twist   constraints")
    for c in CASES:
        mine = sorted(((j, r) for j, r in res.items() if j[:3] == c), key=lambda z: (z[0][3], -z[0][4]))
        v = mine[-1][1][0]
        if full:
            others = [r[0] for j, r in mine if (j[3], j[4]) in ((mine[-1][0][3], .4), (mine[-3][0][3], .2))]
            gap = [max(abs(o - v)[v > 0] / v[v > 0]) for o in others]
            need(len(gap) == 2 and max(gap) < .05, "two finest grids and two step sizes agree to 5%")
        ham, mom = max(r[1] for _, r in mine), max(r[2] for _, r in mine)
        print("%4g %4g %7g   %8.4f   %8.4g  %8.4g  %8.4g  %8.4g |%8.4g  %8.4g  %8.4g  %8.4g   %.4f   %.0e %.0e" %
              (c + (v[0] / floor(*c[:2]),) + tuple(v[1:]) + (ham, mom)), flush=True)
        if full:
            print("      grids and steps agree to %.1e, %.1e   %r: (%s)," % (gap[0], gap[1], c, ", ".join("%.5g" % z for z in v)))
        else:
            need(ham < 3e-3 and mom < 3e-3, "constraints")
        need((abs(v - TABLE[c]) <= (.05 if full else .02) * np.array(TABLE[c]) + 1e-5).all(), "the published table")
        need(v[0] > floor(*c[:2]), "A: Theorem 10")
        calm = res[next(j for j in jobs if j[:3] == c[:2] + (0.,))][0]
        need((v[1:4] < 100 * calm[1:4]).all(), "B: bounded through one bounce")
        need((np.maximum(v[1:4], v[5:8]) < 100 * np.maximum(calm[1:4], calm[5:8])).all(), "C: bounded through two bounces")
    need(sum(TABLE[c][9] > .5 for c in CASES) == 3, "D: the twist passes one half in three cases")
    print("PASS (%.0f s)" % (time.time() - began))


if __name__ == "__main__":
    main()
