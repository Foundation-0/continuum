"""Checks for ROTATING_INTERIOR.md: rotation inside the clock wall in four dimensions.

    python3 -I -B verify_rotating_interior.py           all checks, nine cases on three grids
    python3 -I -B verify_rotating_interior.py --fine    adds the 512-point grid

Slices: g dx^2 + H_ab dy^a dy^b with y = (z, phi), x = cos(theta), density mu = sqrt(h), g det H = mu^2.
Everything depends on t and x only and is even in x.  The clock phi is used as time.  Units G = c = M = 1.
"""
import os
import sys
import time
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
from multiprocessing import Pool

import numpy as np
import sympy as sp
from numpy.polynomial import legendre as Lg

GRIDS = (256, 320, 384)
CASES = [(a, Ec) for a in (0.3, 0.6, 0.9) for Ec in (30.0, 100.0, 300.0)]
RELEASE = 0.995                     # phase at which the points start to move with the slices
KEEP = 288                          # modes kept in the one relabelling at that moment


def need(ok, what):
    """Works under -O.  RuntimeError, not SystemExit, so that a failing worker cannot hang the pool."""
    if not ok:
        raise RuntimeError("FAILED: " + what)


# ---------------------------------------------------------------- part A: identities
def identities():
    z, ph, th, c, t = sp.symbols("z phi theta c tau")
    al, s, w, g = [sp.Function(n)(th) for n in ("alpha", "s", "w", "g")]
    eta, gam = sp.exp(s) * sp.sin(th)**2, sp.exp(2 * c - s)

    def scalar(h, X):
        n, hi = len(X), sp.simplify(h.inv())
        G = [[[sum(hi[i, l] * (sp.diff(h[l, j], X[k]) + sp.diff(h[l, k], X[j]) - sp.diff(h[j, k], X[l]))
                   for l in range(n)) / 2 for k in range(n)] for j in range(n)] for i in range(n)]

        def ric(j, k):
            return sum(sp.diff(G[i][j][k], X[i]) - sp.diff(G[i][j][i], X[k])
                       + sum(G[i][i][l] * G[l][j][k] - G[i][k][l] * G[l][j][i] for l in range(n)) for i in range(n))
        return sum(hi[j, k] * ric(j, k) for j in range(n) for k in range(n) if hi[j, k] != 0)

    h = sp.Matrix([[al**2 + eta * w**2, 0, eta * w], [0, gam, 0], [eta * w, 0, eta]])
    Rq = scalar(sp.diag(gam, eta), [th, ph])
    dA = sp.exp(c) * sp.sin(th)
    lap = sp.diff(dA / gam * sp.diff(al, th), th) / dA
    need(sp.simplify(scalar(h, [z, th, ph]) - (Rq - 2 * lap / al - eta * sp.diff(w, th)**2 / (2 * al**2 * gam))) == 0,
         "curvature of the slice")
    a = sp.exp(c - s / 2) * g
    left = (sp.diff(a, th)**2 / gam + Rq * a**2 / 2) * sp.sin(th)
    right = (sp.diff(g, th)**2 + g**2 - g**2 * sp.diff(s, th)**2 / 4 - g**2 * sp.diff(s, th) * sp.cot(th)) * sp.sin(th)
    need(sp.simplify(left - right + sp.diff(g**2 * sp.diff(s, th) * sp.sin(th) / 2, th)) == 0, "test-function identity")
    f = sp.Function("f")(th)
    need(sp.simplify(sp.diff(f, th)**2 + f**2 * sp.diff(al, th, 2) / al
                     - (sp.diff(f, th) - f * sp.diff(al, th) / al)**2 - sp.diff(f**2 * sp.diff(al, th) / al, th)) == 0,
         "square in step 2")
    # step 5: the pieces of F with v = p + 2 ln cosh(tau) and 4K(1-K) = 1 - (1-2K)^2
    p, K = sp.Function("p")(t), sp.Function("K")(t)
    v, fK, sech2 = p + 2 * sp.log(sp.cosh(t)), 2 * (1 - 2 * K), 1 / sp.cosh(t)**2
    lhs = v * sech2 + sp.diff(v, t)**2 / 4
    rest = (sp.diff(p, t) - fK)**2 / 4 + 2 * p * sp.diff(K, t) + 4 * K * (1 - K) - 1 \
        + 2 * sp.log(sp.cosh(t)) * sech2 + sp.tanh(t)**2 + sp.diff(p * fK / 2 + p * sp.tanh(t), t)
    need(sp.simplify((lhs - rest).rewrite(sp.exp)) == 0, "step 5 split")
    y = sp.symbols("y", positive=True)
    prim = y * sp.log(4 * y) - (1 - y) * sp.log(1 - y) - 2 * y
    need(sp.simplify(sp.diff(prim, y) - sp.log(4 * y) - sp.log(1 - y)) == 0
         and sp.simplify(sp.limit(prim, y, 1, "-") - sp.limit(prim, y, 0, "+") - 2 * sp.log(2) + 2) == 0, "step 5 integral")
    print("part A: identities of the proof hold exactly")


def log_inequality(count=5000):
    x, wt = Lg.leggauss(300)
    rng, worst = np.random.default_rng(0), 9.0
    C = np.polynomial.chebyshev
    F = lambda v, dv: (wt * (v + dv**2 * (1 - x * x) / 4)).sum()
    L = lambda v: np.log((wt * np.exp(2 * (v - v.max())) * (1 - x * x)).sum() / 4) + 2 * v.max() + 1
    for _ in range(count):
        co = rng.normal(size=rng.integers(1, 9)) * np.exp(rng.uniform(-3, 2))
        v = C.chebval(x, co)
        worst = min(worst, F(v, C.chebval(x, C.chebder(co))) - L(v))
    v = -np.log(1 + x * x)
    need(worst > -1e-10, "logarithmic inequality")
    need(abs(F(v, -2 * x / (1 + x * x)) - L(v)) < 1e-12, "equality for the extreme Kerr profile")
    print("part A: step 5 holds for %d random profiles (smallest gap %.4f), equality for extreme Kerr" % (count, worst))


# ---------------------------------------------------------------- grid, even functions on 0 < x < 1
class Grid:
    def __init__(self, n):
        x, w = Lg.leggauss(n)
        V = Lg.legvander(x, n - 1)
        Vi = (V * w[:, None]).T * (np.arange(n) + .5)[:, None]
        d = np.zeros((n, n))
        for k in range(1, n):
            d[:k, k] = Lg.legder(np.eye(n)[k])[:k]
        I = np.zeros((n + 1, n))
        for j in range(n):
            c = Lg.legint(np.eye(n)[j], lbnd=-1)
            I[:len(c), j] = c
        self.n, self.X, self.W, self.V, self.Vi, self.D = n, x, w, V, Vi, V @ d @ Vi
        self.I = Lg.legvander(x, n) @ I @ Vi
        fil = V @ np.diag(np.exp(-36 * (np.arange(n) / (n - 1))**24)) @ Vi
        m = self.m = n // 2
        fold = lambda M, s: M[m:, m:] + s * M[m:, :m][:, ::-1]
        self.x, self.w, self.q = x[m:], 2 * w[m:], 1 - x[m:]**2
        self.De, self.Do, self.fil = fold(self.D, 1), fold(self.D, -1), fold(fil, 1)
        self.I0 = fold(self.I, 1) - .5 * self.w[None, :]


# ---------------------------------------------------------------- part A: random slices that obey the constraints
def proven(A, Ec):
    return A * np.exp(Ec * A / (8 * np.pi))


def sharp(A, Ec):
    y = Ec * A / (8 * np.pi)
    return A * np.sqrt((1 + y) * (1 + y / 3))


def random_slices(count=1200, n=80):
    """Conformal method: a random metric and a random divergence-free shear, then solve for the scale."""
    g, g2 = Grid(n), Grid(2 * n)
    x, q, D, Do = g.x, g.q, g.De, g.Do
    rng, done, dropped, worst, closest, res = np.random.default_rng(4), 0, 0, 0., 0., 0.
    ev = lambda amp: Lg.legval(x, np.ravel(np.column_stack([rng.normal(size=4) * amp * .5**np.arange(4), np.zeros(4)])))
    while done < count:
        near = done % 2                                   # half of them close to the best profile found below
        amp = .02 if near else .35
        u = (np.log(2 / (1 + x * x)) if near else 0) + q * ev(amp)          # s = c + u, c = 0
        la, om = ev(amp), ev(amp) * (0 if near else 2)
        al, eta, mu = np.exp(la), np.exp(u) * q, np.exp(la)
        du, dla, dom = D @ u, D @ la, D @ om
        half = -x / q + du / 2                                              # eta'/(2 eta)
        if (half - dla > -.3 * x).any():                                   # keeps the next division harmless
            continue
        P = np.sqrt(q) * (np.sqrt(np.exp(3 * u)) if near else 1) * (1 + ev(amp)) * np.exp(rng.uniform(-1, 2))
        S = ev(.05 if near else 1.)
        b = (D @ S + S * (2 * dla + half) - P * np.sqrt(eta) * dom / al) / (half - dla)    # momentum constraint
        sig2 = S**2 + b**2 + (S + b)**2 + 2 * P**2
        Rq = np.exp(u) * (2 + 4 * x * du - q * du**2 - q * (Do @ du))
        R = Rq - 2 * (Do @ (np.exp(u) * q * (D @ al))) / al - eta * np.exp(u) * q * dom**2 / (2 * al**2)
        Ec = np.exp(rng.uniform(-4, 4))
        E = Ec * (1 if near else rng.uniform())
        flux = al**2 * eta / mu
        Lap = (Do * flux[None, :]) @ D / mu[:, None]
        psi = np.ones(g.m)
        for _ in range(80):
            f = -8 * Lap @ psi + R * psi + E * psi**5 - sig2 * psi**-7
            J = -8 * Lap + np.diag(R + 5 * E * psi**4 + 7 * sig2 * psi**-8)
            dp = np.linalg.solve(J, -f)
            t = min(1, .5 / abs(dp / psi).max())
            psi = psi + t * dp
            if abs(dp / psi).max() < 1e-11:
                break
        # independent measurement: rebuild the slice on twice as many points and test both constraints there
        up = Lg.legvander(g2.x, n - 1) @ g.Vi
        it = lambda f: up @ np.concatenate([f[::-1], f])
        ps, a2, u2, o2 = it(psi), it(la), it(u), it(om)
        H = np.empty((g2.m, 2, 2))
        e2 = np.exp(u2) * g2.q
        H[:, 0, 0], H[:, 1, 1] = np.exp(2 * a2) + e2 * o2**2, e2
        H[:, 0, 1] = H[:, 1, 0] = e2 * o2
        H, mu2 = H * ps[:, None, None]**4, np.exp(a2) * ps**6
        R3 = curvature(g2, H, mu2)
        s2 = it(sig2) * ps**-12
        n_, f_ = np.exp(-a2), e2**-.5                                       # frame (d_z - w d_phi)/alpha, d_phi/sqrt(eta)
        up1, up2 = np.column_stack([n_, -o2 * n_]), np.column_stack([0 * n_, f_])
        lo1, lo2 = np.column_stack([1 / n_, 0 * n_]), np.column_stack([o2 / f_, 1 / f_])
        S2, b2, P2 = it(S), it(b), it(P / np.sqrt(q)) * np.sqrt(g2.q)
        out = lambda f, a, b: (f * ps**-6)[:, None, None] * a[:, :, None] * b[:, None, :]
        s_ = out(-S2 - b2, up1, lo1) + out(b2, up2, lo2) + out(P2, up1, lo2) + out(P2, up2, lo1)
        A_, S3 = np.linalg.inv(H) @ np.tensordot(g2.De, H, 1), S2 * ps**-6
        terms = g2.De @ S3, .5 * S3 * np.einsum("iaa->i", A_), -.5 * np.einsum("iab,iba->i", s_, A_)
        err = max(abs(R3 + E - s2).max() / (abs(R3) + E + s2).max(),
                  abs(sum(terms)).max() / max(abs(f).max() for f in terms),
                  abs(np.einsum("iab,iba->i", s_, s_) + S3**2 - s2).max() / s2.max())
        if not err < 1e-5:                                                  # not resolved: does not obey the constraints
            dropped += 1
            need(dropped < count / 4, "most random slices obey the constraints")
            continue
        res = max(res, err)
        A = 2 * np.pi * (g.w * psi**4).sum()
        J8 = 2 * np.pi * (g.w * P * np.sqrt(eta)).sum()                     # 8 pi J, unchanged by the scale
        worst, closest = max(worst, abs(J8) / proven(A, Ec)), max(closest, abs(J8) / sharp(A, Ec))
        done += 1
    need(worst <= 1, "proven limit on random slices")
    print("part A: %d random slices, both constraints to %.0e (%d unresolved ones not counted): largest 8 pi J / proven limit %.4f, / sharp form %.4f"
          % (done, res, dropped, worst, closest))
    need(closest <= 1 + 1e-9, "predicted sharp form on random slices")


def sharp_search():
    """Largest J that steps 1 to 3 allow for area 4 pi (so E_c A/8pi = E_c/2): best test function, then worst shape."""
    n = 40
    x, wt = Lg.leggauss(n)
    D = np.array([Lg.legval(x, Lg.legder(np.eye(n)[k])) if k else 0 * x for k in range(n)]).T @ np.linalg.inv(Lg.legvander(x, n - 1))
    q, dA, Po = 1 - x * x, 2 * np.pi * wt, np.polynomial.Polynomial

    def largest(p, Ec, it):
        cc = np.zeros(2 * len(p) - 1)
        cc[::2] = p
        f = Po(cc) * Po([1, 0, -1])
        s, ds, d2 = f(x), f.deriv()(x), f.deriv(2)(x)
        Rq = np.exp(s) * (2 + 4 * x * ds - q * ds**2 - q * d2)
        K = D.T @ np.diag(dA * np.exp(s) * q) @ D + np.diag(dA * (Rq + Ec) / 2)
        eta, a = np.exp(s) * q, np.exp(-s / 2)
        for _ in range(it):
            P = eta / a**2
            r = 1 / np.sqrt(dA * (P / (dA * P).sum() * 8 * np.pi)**2 / eta)
            m, U = np.linalg.eigh(r[:, None] * K * r[None, :])
            b = abs(r * U[:, 0])
            a = np.sqrt(a / np.sqrt((dA * a**2).sum()) * b / np.sqrt((dA * b**2).sum()))
        return 2 * np.sqrt(max(m[0], 0))

    print("part A: E_c A/8pi, largest 8 pi J/A found, predicted, proven limit")
    for X in (0., .3, 1., 3., 10.):
        f = lambda p: -largest(p, 2 * X, 12)
        S = [np.array([.3, 0, 0, 0])] + [np.array([.3, 0, 0, 0]) + .3 * e for e in np.eye(4)]
        F = [f(p) for p in S]
        for _ in range(230):                                                # simplex search
            o = np.argsort(F)
            S, F = [S[i] for i in o], [F[i] for i in o]
            b = np.mean(S[:-1], 0)
            r = 2 * b - S[-1]
            fr = f(r)
            if fr < F[0]:
                e = 3 * b - 2 * S[-1]
                fe = f(e)
                S[-1], F[-1] = (e, fe) if fe < fr else (r, fr)
            elif fr < F[-2]:
                S[-1], F[-1] = r, fr
            else:
                k = (b + S[-1]) / 2
                fk = f(k)
                if fk < F[-1]:
                    S[-1], F[-1] = k, fk
                else:
                    S = [S[0]] + [(S[0] + y) / 2 for y in S[1:]]
                    F = [F[0]] + [f(y) for y in S[1:]]
        got, pred = largest(S[int(np.argmin(F))], 2 * X, 80), sharp(4 * np.pi, 2 * X) / (4 * np.pi)
        print("    %5.1f  %.6f  %.6f  %.4g" % (X, got, pred, proven(4 * np.pi, 2 * X) / (4 * np.pi)))
        need(got <= pred * (1 + 1e-6) and got > pred * .9999, "search against the predicted sharp form")


# ---------------------------------------------------------------- Kerr slices of constant K, from the exact metric
def kerr_ab(r, x, a):
    S, q = r * r + a * a * x * x, 1 - x * x
    f, H = 2 * r / S, np.empty((len(x), 2, 2))
    H[:, 0, 0], H[:, 1, 1] = f - 1, q * (r * r + a * a + a * a * q * f)
    H[:, 0, 1] = H[:, 1, 0] = -a * q * f
    return H


def cmc(G, a, K, rho=None):
    """Radius r = rho(x) of the slice with expansion rate K, by Newton's method."""
    x, D, q = G.X, G.D, 1 - G.X**2
    if rho is None:
        rho = np.full(G.n, 1.5 if a < .5 else 1 + np.sqrt(1 - a * a) * .45)

    def res(r):
        S, B, d = r * r + a * a * x * x, 2 * r - r * r - a * a, D @ r
        F = np.sqrt(S * (B - q * d * d))
        return (r * (B - q * d * d) * 2 + S * (2 - 2 * r)) / (2 * F) + D @ (q * d * S / F) + K * S
    for _ in range(60):
        J = np.array([(res(rho + 1e-6 * e) - res(rho - 1e-6 * e)) / 2e-6 for e in np.eye(G.n)]).T
        dr = np.linalg.solve(J, -res(rho))
        rho = rho + min(1, .1 / abs(dr).max()) * dr
        if abs(dr).max() < 1e-12:
            break
    need(abs(res(rho)).max() < 1e-8, "exact slice of Kerr")
    return rho


def kerr_slice(G, a, K, rho):
    x, D, q = G.X, G.D, 1 - G.X**2
    S, B, d = rho**2 + a * a * x * x, 2 * rho - rho**2 - a * a, D @ rho
    sh, nr, e = np.sqrt(S * (B - q * d * d)), np.sqrt(S / (B - q * d * d)), 1e-5
    f = (G.W * sh).sum() / 2
    H = kerr_ab(rho, x, a)
    Hr = (kerr_ab(rho + e, x, a) - kerr_ab(rho - e, x, a)) / (2 * e)
    Hx = (kerr_ab(rho, x + e * q, a) - kerr_ab(rho, x - e * q, a)) / (2 * e * q[:, None, None])
    k = .5 * np.linalg.solve(H, (-B / S * nr)[:, None, None] * Hr + (-q * d * nr / S)[:, None, None] * Hx)
    return H, k - K / 3 * np.eye(2), sh, f                                  # metric, shear, density in x, volume/2


def curvature(g, H, mu):
    """Scalar curvature of the slice, written so that nothing is divided by 1 - x^2."""
    Hp = np.tensordot(g.De, H, 1)
    dt = H[:, 0, 0] * H[:, 1, 1] - H[:, 0, 1]**2
    d1 = g.De @ dt
    return -(g.Do @ d1 - d1 * (g.De @ mu) / mu - (Hp[:, 0, 0] * Hp[:, 1, 1] - Hp[:, 0, 1]**2) / 2) / mu**2


# ---------------------------------------------------------------- part B: evolution
class Interior:
    def __init__(self, n, a, Ec, release=RELEASE, gr=False):
        g = self.g = Grid(n)
        self.a, self.Ec, self.gr, self.release = a, Ec, gr, release
        self.rate = 0. if gr else np.sqrt(2 / (3 * Ec))
        G0 = Grid(96)
        H, s, sh, f = kerr_slice(G0, a, 0., cmc(G0, a, 0.))
        c = G0.Vi @ sh / f                                                  # coordinate with uniform density
        ci, X = Lg.legint(c, lbnd=-1), g.X.copy()
        for _ in range(50):
            X = X - (Lg.legval(X, ci) - 1 - g.X) / Lg.legval(X, c)
        self.H, self.s = self.resample(H, s, 1 - G0.X**2, 1 - X[g.m:]**2, Lg.legvander(X[g.m:], 95) @ G0.Vi)
        self.mu, self.phi, self.T, self.i = np.full(g.m, f), 0., 0., 0
        self.J = self.spin()
        need(abs(abs(self.J) / a - 1) < 1e-8, "spin of the starting slice")

    @staticmethod
    def resample(H, s, q0, q1, P):
        """H and shear are scalars on the slice; H_z.phi, H_phi.phi and s^z_phi carry a factor sin^2(theta)."""
        H2, s2 = np.empty((len(q1), 2, 2)), np.empty((len(q1), 2, 2))
        H2[:, 0, 0], H2[:, 1, 1] = P @ H[:, 0, 0], q1 * (P @ (H[:, 1, 1] / q0))
        H2[:, 0, 1] = H2[:, 1, 0] = q1 * (P @ (H[:, 0, 1] / q0))
        for i, j in ((0, 0), (1, 1), (1, 0)):
            s2[:, i, j] = P @ s[:, i, j]
        s2[:, 0, 1] = q1 * (P @ (s[:, 0, 1] / q0))
        return H2, s2

    def E(self, p):
        return 2 / 3 * p * p if self.gr else self.Ec * np.sin(self.rate * p)**2

    def K(self, p):
        return -p if self.gr else -.75 * self.Ec * self.rate * np.sin(2 * self.rate * p)

    def spin(self):
        return (self.g.w * self.mu * self.s[:, 0, 1]).sum() / 4

    def lapse(self, H, s, mu, p):
        g, tr = self.g, s[:, 0, 0] + s[:, 1, 1]
        s2 = s[:, 0, 0]**2 + s[:, 1, 1]**2 + 2 * s[:, 0, 1] * s[:, 1, 0] + tr * tr
        dt = H[:, 0, 0] * H[:, 1, 1] - H[:, 0, 1]**2
        A = -g.Do @ ((dt / mu)[:, None] * g.De)
        A[np.diag_indices(g.m)] += mu * (s2 + self.E(p) / 2)
        return np.linalg.solve(A, mu), s2, dt

    def rhs(self, H, s, mu, p, on):
        g = self.g
        N, s2, dt = self.lapse(H, s, mu, p)
        E, K, n_, Hp = self.E(p), self.K(p), N[:, None, None], np.tensordot(g.De, H, 1)
        dH, dm = 2 * n_ * (H @ s) + 2 * K / 3 * n_ * H, N * K * mu
        ad = np.empty_like(H)
        ad[:, 0, 0], ad[:, 1, 1] = H[:, 1, 1], H[:, 0, 0]
        ad[:, 0, 1] = ad[:, 1, 0] = -H[:, 0, 1]
        ds = -K * n_ * s + np.tensordot(g.Do, (N / mu)[:, None, None] * (ad @ Hp), 1) / (2 * mu[:, None, None])
        t = (1 - 1.5 * E * N) / 3
        ds[:, 0, 0] += t
        ds[:, 1, 1] += t
        if on:                                                              # shift that keeps the density uniform
            m = (g.w * N * mu).sum() / (g.w * mu).sum()
            b = K * (m * (g.I0 @ mu) - g.I0 @ (N * mu)) / mu
            dH, ds, dm = dH + b[:, None, None] * Hp, ds + b[:, None, None] * np.tensordot(g.De, s, 1), dm + g.Do @ (b * mu)
        return (dH + dH.transpose(0, 2, 1)) / 2, ds, dm, N, s2, dt

    def step(self, stop):
        g, p = self.g, self.phi
        on = self.gr or p * self.rate / np.pi < self.release - 1e-12
        k1 = self.rhs(self.H, self.s, self.mu, p, on)
        N, s2, dt = k1[3:]
        fast = (N * (np.sqrt(s2) + abs(self.K(p)) + np.sqrt(self.E(p)))).max() \
            + (N * np.sqrt(abs(dt) / g.q) / self.mu).max() * g.n / 3 + (1 / (p + 1) if self.gr else self.rate)
        h = min(.4 / fast, stop - p)
        F = lambda k, c: self.rhs(self.H + c * k[0], self.s + c * k[1], self.mu + c * k[2], p + c, on)
        k2 = F(k1, h / 2)
        k3 = F(k2, h / 2)
        k4 = F(k3, h)
        new = [np.tensordot(g.fil, y + h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]), 1)
               for i, y in enumerate((self.H, self.s, self.mu))]
        H, s, self.mu = new
        # exact change of coordinates phi -> phi + c z with constant c: takes out the uniform twist
        c = (g.w * H[:, 0, 1]).sum() / (g.w * H[:, 1, 1]).sum()
        S, Si = np.array([[1., 0.], [-c, 1.]]), np.array([[1., 0.], [c, 1.]])
        H = S.T @ H @ S
        self.H, self.s = (H + H.transpose(0, 2, 1)) / 2, Si @ s @ S
        self.phi, self.T, self.i = p + h, self.T + h * (g.w * N).sum() / 2, self.i + 1

    def crowd(self, k):
        """Relabel the points once, x = tanh(kX)/tanh(k), so that more of them sit near the poles."""
        g, t = self.g, np.tanh(k)
        X, both = g.X[g.m:], lambda f: np.concatenate([f[::-1], f])
        keep = np.exp(-36 * (np.arange(g.n) / min(KEEP, .75 * g.n))**10)
        P = (Lg.legvander(np.tanh(k * X) / t, g.n - 1) * keep) @ g.Vi
        P = P[:, g.m:] + P[:, :g.m][:, ::-1]
        self.H, self.s = self.resample(self.H, self.s, g.q, (t * t - np.tanh(k * X)**2) / t**2, P)
        self.mu = (P @ self.mu) * k / np.cosh(k * X)**2 / t

    def measure(self):
        """phase, area, largest shear^2, largest curvature, both constraint errors, spin drift, smallest lapse, time."""
        g, H, s, mu = self.g, self.H, self.s, self.mu
        N, s2, dt = self.lapse(H, s, mu, self.phi)
        E, K, Hi, I = self.E(self.phi), self.K(self.phi), np.linalg.inv(H), np.eye(2)
        de = lambda T: np.tensordot(g.De, T, 1)
        tr = lambda T: T[:, 0, 0] + T[:, 1, 1]
        A, gi, R = Hi @ de(H), dt / mu**2, curvature(g, H, mu)
        Rab = -np.tensordot(g.Do, (dt / mu)[:, None, None] * A, 1) / (2 * mu[:, None, None])
        no = lambda T: np.einsum("iab,iba->i", T, T)
        nm = lambda T: np.einsum("iab,ibc,idc,ida->i", T, Hi, T, H)
        sx, Np = -tr(s), g.De @ N
        Dxx = g.De @ sx
        DD = .5 * (gi * Np)[:, None, None] * A
        DDx = (s2 + E / 2) * N - 1 - tr(DD)
        Dx, Da = de(s) + .5 * (A @ s - s @ A), .5 * (A * sx[:, None, None] - s @ A)
        Kdot = -1. if self.gr else -1.5 * self.Ec * self.rate**2 * np.cos(2 * self.rate * self.phi)
        Ds = gi * (nm(Dx) + Dxx**2 + 2 * nm(Da))
        cur = no(Rab) + (R - tr(Rab))**2 + (no(s + K / 3 * I) + (sx + K / 3)**2)**2 \
            + (no(DD) + DDx**2) / N**2 + Ds + (Kdot / N)**2
        ham = abs(R + E - s2).max() / (abs(R) + E + s2).max()
        mom = abs(np.sqrt(gi) * (Dxx + .5 * sx * tr(A) - .5 * np.einsum("iab,iba->i", s, A))).max() / np.sqrt(Ds.max())
        area = 2 * np.pi * (g.w * np.sqrt(mu**2 / dt * H[:, 1, 1])).sum()
        return [self.phi * self.rate / np.pi, area, s2.max(), np.sqrt(cur.max()), ham, mom,
                abs(self.spin() / self.J - 1), N.min(), self.T, s2[-1]]


def control(a):
    """Ordinary gravity, E = (2/3) phi^2, against slices computed separately from the exact Kerr metric."""
    n = 96
    r, rho, K0, out = Interior(n, a, 1., gr=True), None, 0., []
    G = r.g
    rho = cmc(G, a, 0.)
    for tgt in (1., 2., 4., 8.):
        while r.phi < tgt - 1e-12:
            r.step(tgt)
        for K in np.linspace(K0, -tgt, 15)[1:]:
            rho = cmc(G, a, K, rho)
        K0 = -tgt
        H, s, sh, f = kerr_slice(G, a, -tgt, rho)
        dt, tr = H[:, 0, 0] * H[:, 1, 1] - H[:, 0, 1]**2, s[:, 0, 0] + s[:, 1, 1]
        area = 2 * np.pi * (G.W * np.sqrt(sh**2 / dt * H[:, 1, 1])).sum()
        s2, m = np.einsum("iab,iba->i", s, s) + tr**2, r.measure()
        inner = 8 * np.pi * (1 - np.sqrt(1 - a * a))
        out.append((tgt, area / inner, abs(m[1] / area - 1), abs((G.w * r.mu).sum() / 2 / f - 1),
                    abs(m[2] / s2.max() - 1), abs(m[9] / s2[-1] - 1)))
    return a, out


def run(job):
    a, Ec, n, end = job
    r, out = Interior(n, a, Ec), []
    crowded, unit = False, np.pi / r.rate
    while r.phi < end * unit - 1e-9:
        if not crowded and r.phi >= RELEASE * unit - 1e-9:
            r.crowd(2.5 if a < .5 else 1.)
            crowded = True
        marks = [m for m in (RELEASE, 1., end) if m * unit > r.phi + 1e-9]
        r.step(min(marks) * unit)
        need(np.isfinite(r.H).all() and r.i < 9000, "run a=%.1f E_c=%.0f n=%d stays finite" % (a, Ec, n))
        if r.i % 5 == 0 or abs(r.phi - unit) < 1e-9 or r.phi >= end * unit - 1e-9:
            out.append(r.measure())
    return job, np.array(out)


def floor(limit, J, Ec):
    lo, hi = 0., 8 * np.pi * J
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if limit(mid, Ec) < 8 * np.pi * J else (lo, mid)
    return hi


def main():
    t0, grids = time.time(), GRIDS + ((512,) if "--fine" in sys.argv[1:] else ())
    identities()
    log_inequality()
    random_slices()
    sharp_search()
    with Pool(min(4, os.cpu_count() or 1)) as pool:
        worst = 0.
        for a, out in pool.imap(control, (.3, .6, .9)):
            print("control a=%.1f: K down to -8, area to %.3f of the inner horizon; worst error: area %.0e, volume %.0e, shear %.1e, at the pole %.1e"
                  % (a, out[-1][1], *[max(o[i] for o in out) for i in (2, 3, 4, 5)]))
            worst = max(worst, max(max(o[2:]) for o in out))
        need(worst < .01, "Kerr interior to 1%% (%.1e)" % worst)
        jobs = [(a, Ec, n, 1.) for n in sorted(grids, reverse=True) for a, Ec in CASES]
        res = dict(pool.imap_unordered(run, jobs))
        extra = dict(pool.imap_unordered(run, [(.3, 30., n, 1.9) for n in (256, 320)]))
    print("part B: one full bounce.  Ham, Mom: worst constraint errors in % on each grid", grids)
    print("  a   E_c | shear^2/E_c  curvature/E_c  at phase | smallest A  sharp  proven |  end: A      shear^2  | grid change % shear^2 curv |  Ham | Mom")
    for a, Ec in CASES:
        L = [res[a, Ec, n, 1.] for n in grids]
        for v in L:
            need(abs(v[-1, 0] - 1) < 1e-9 and (v[:, 7] > 0).all() and v[:, 6].max() < .02, "reaches the end of the bounce")
        y, z = L[-1], L[-2]
        d = [100 * abs(y[:, i].max() / z[:, i].max() - 1) for i in (2, 3)] + [100 * abs(y[-1, 2] / z[-1, 2] - 1)]
        ham, mom = [100 * v[:, 4].max() for v in L], [100 * v[:, 5].max() for v in L]
        fl, fs = floor(proven, a, Ec), floor(sharp, a, Ec)
        print("  %.1f %4.0f | %8.3f %12.3f %11.2f   | %8.3f %8.3f %7.3f | %9.3g %9.3g | %.2f %.2f, at end %.2f | %s | %s"
              % (a, Ec, y[:, 2].max() / Ec, y[:, 3].max() / Ec, y[y[:, 2].argmax(), 0], y[:, 1].min(), fs, fl, y[-1, 1],
                 y[-1, 2], *d, " ".join("%.2f" % h for h in ham), " ".join("%.2f" % h for h in mom)))
        need(max(d) < 5, "grids agree to 5%")
        need(max(ham) < 1, "constraint R3 + E = shear^2 to 1%")
        need(max(mom[:3]) < 1.1, "momentum constraint")
        need(y[:, 1].min() > fs > fl, "area floor on the evolved slices")
    a, b = [extra[.3, 30., n, 1.9] for n in (256, 320)]
    late = [v[v[:, 0] > 1.05] for v in (a, b)]
    print("beyond the registered run, a=0.3 E_c=30 to phase 1.9: second peak shear^2/E_c %.3f %.3f, smallest area %.2f %.2f, constraint %.1e %.1e"
          % (*[v[:, 2].max() / 30 for v in late], *[v[:, 1].min() for v in late], *[v[:, 4].max() for v in late]))
    need(abs(late[0][:, 2].max() / late[1][:, 2].max() - 1) < .05 and max(v[:, 4].max() for v in late) < .01, "second bounce")
    print("PASS (%.0f s)" % (time.time() - t0))


if __name__ == "__main__":
    main()
