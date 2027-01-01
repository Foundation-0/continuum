"""Checks for QUIET_STRETCH.md: the deformed charged interior of verify_deformed_charge.py followed to phase 2, full equations.

Same slices, alpha^2 dz^2 + eta (dphi + om dz)^2 + g dc^2 with density mu, eta = (1 - c^2) e^X, but other numerics:
- c = cos(theta), equally spaced theta-like xi, 8th-order differences; the shift carries the points to where they are needed;
- the clock is counted from phase 2, so that the wall is exact there: phi < 0, phase = 2 + phi w/pi;
- om and A_phi enter only through w = om' and h = A_phi', which are evolved themselves;
- the poles are kept smooth (no cone, equal shear across the axis), which is imposed on the first few points at every step.
Without arguments: a few minutes, coarse grids.  With "full": the registered runs, a few hours.
"""
import os
import sys
import time
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_deformed_charge as old  # noqa: E402
from verify_deformed_charge import TABLE as BEFORE, magnetic, need  # noqa: E402


def weights(rhs, points):
    """The combination of values at the points that gives rhs(k) for x^k."""
    return np.linalg.solve([[float(x)**k for x in points] for k in range(len(points))], [rhs(k) for k in range(len(points))])


B, P9, P8 = 6, np.arange(-4, 5), np.arange(-4, 4) + .5
D1 = weights(lambda k: float(k == 1), P9)
D1 = (D1 - D1[::-1]) / 2                                            # first derivative
CELL = weights(lambda k: (.5**(k + 1) - (-.5)**(k + 1)) / (k + 1), P9)
HALF = weights(lambda k: -(-.5)**(k + 1) / (k + 1), P9)             # integrals over a cell and over its first half
EDGE, STAG = (weights(lambda k, m=m: float(k == m), P8) for m in (0, 1))  # value and derivative half-way between points
FILTER = np.array([1.])
for _ in range(10):
    FILTER = np.convolve(FILTER, [.5, -.5])


def pad(f, left, right):
    """Mirror images beyond the equator (left) and the pole (right); left, right = 1 for even, -1 for odd."""
    return np.concatenate([left * f[B - 1::-1], f, right * f[:-B - 1:-1]])


class Op:
    def __init__(self, f):
        self.f = f

    def __matmul__(self, v):
        return self.f(v)


class Grid:
    """xi = (n - 1/2) h ... h/2 is the angle from the pole.  De, Do = d/dc of a function even, odd in c.
    J, Jp = integral of an even function from c = 0, and up to c = 1.  at[0], at[1] = its value at the equator and the pole."""
    pattern, m = {}, 16

    def __init__(self, n):
        self.n, self.h = n, np.pi / 2 / n
        h, xi = self.h, (np.arange(n)[::-1] + .5) * self.h

        def raw(f, left, right):                                    # - d/dxi
            p = pad(f, left, right)
            return sum(D1[4 + k] * (p[B + k:B + k + n] - p[B - k:B - k + n]) for k in (4, 3, 2, 1)) / h

        def ends(f, right, left=1):                                 # integrals over xi from the equator and up to the pole
            p = pad(f, left, right)
            whole, first = (h * sum(c[k] * p[B - 4 + k:B - 4 + k + n] for k in range(9)) for c in (CELL, HALF))
            total = np.cumsum(whole)
            return total - whole + first, np.append(np.cumsum(whole[:0:-1])[::-1], 0) + whole - first

        def half(f, left, right, c):
            p = pad(f, left, right)
            return sum(c[k] * p[B - 3 + k:B - 3 + k + n - 1] for k in range(8))
        self.x, self.J1, self.raw = np.sin(xi[::-1]), np.sin(xi), raw   # J1 = -dc/dxi
        J1, self.q = self.J1, self.J1**2
        self.De, self.Do = Op(lambda f: raw(f - f[-1], 1, 1) / J1), Op(lambda f: raw(f, -1, 1) / J1)
        self.ends, self.J, self.Jp = ends, Op(lambda f: ends(f * J1, -1)[0]), Op(lambda f: ends(f * J1, -1)[1])
        self.at = np.zeros((2, n))
        self.at[0, :4] = self.at[1, -1:-5:-1] = 2 * EDGE[4:]
        self.edge = lambda f: half(f, 1, 1, EDGE)
        self.je = np.sin((np.arange(n - 1)[::-1] + 1) * h)
        if n not in Grid.pattern:                                   # where the products of STAG with itself go, ends folded back
            i, a, b = np.repeat(np.arange(n), 64), np.tile(np.repeat(np.arange(8), 8), n), np.tile(np.arange(8), 8 * n)
            e = i - 4 + a
            s = np.where(e < -1, -1., 1.) * ((e != -1) & (e != n - 1))
            e = np.where(e < -1, -2 - e, e)
            e = np.clip(np.where(e > n - 1, 2 * n - 2 - e, e), 0, n - 2)
            j = e - 3 + b
            j = np.where(j < 0, -1 - j, j)
            j = np.where(j >= n, 2 * n - 1 - j, j)
            v = -s * STAG[a] * STAG[b]
            Grid.pattern[n] = i[v != 0] * 15 + (j - i)[v != 0] + 7, e[v != 0], v[v != 0]

    def solve(self, k, d, r):
        """-(k u')' + d u = r with ' = d/dxi and k given half-way between points; u even at both ends."""
        n, m = self.n, self.m
        f, e, v = Grid.pattern[n]
        band = np.bincount(f, weights=k[e] * v, minlength=15 * n).reshape(n, 15) / self.h**2
        band[:, 7] += d
        nb, i = -(-n // m), np.arange(n)
        A, R, X = np.zeros((nb, m, 3 * m)), np.zeros((nb, m)), np.zeros((nb, m, m + 1))
        for o in range(15):
            j = i + o - 7
            ok = (j >= 0) & (j < n)
            A[i[ok] // m, i[ok] % m, j[ok] - (i[ok] // m - 1) * m] = band[ok, o]
        for q in range(n, nb * m):
            A[q // m, q % m, m + q % m] = 1
        R.reshape(-1)[:n] = r
        for b in range(nb):
            M, z = A[b, :, m:2 * m], R[b]
            if b:
                M, z = M - A[b, :, :m] @ X[b - 1, :, :m], z - A[b, :, :m] @ X[b - 1, :, m]
            X[b] = np.linalg.solve(M, np.concatenate([A[b, :, 2 * m:], z[:, None]], 1))
        u = np.zeros((nb, m))
        u[-1] = X[-1, :, m]
        for b in range(nb - 2, -1, -1):
            u[b] = X[b, :, m] - X[b, :, :m] @ u[b + 1]
        return u.reshape(-1)[:n]


class Interior:
    """Notation of verify_deformed_charge.py; w = om', h = A_phi'."""
    NAMES = "la X sn sp mu Pz w h S G p".split()
    least = 0.
    MIRROR = 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1                     # even or odd in c.  With total spin w, h, S, p change places

    def __init__(self, n, Q, Ec, eps, share=(.15, .15, .3, .4), width=.035, pace=.05, most=.6, tip=2.):
        g = self.g = Grid(n)
        self.Q, self.Ec, self.rate, self.eps, self.share, self.width, self.pace = Q, Ec, np.sqrt(2 / (3 * Ec)), eps, share, width, pace
        self.most, self.tip = most, tip
        self.start()

    def start(self):
        g, Q, eps, n = self.g, self.Q, self.eps, self.g.n
        r = (3 + np.sqrt(9 - 8 * Q * Q)) / 4
        a2, s0, rho = 2 / r - 1 - Q * Q / r**2, np.sqrt((2 / r**2 - 2 * Q * Q / r**4) / 6), Q * Q / r**4
        c = np.sqrt(eps / (1 - eps) * 6 * s0**2 / (a2 / (r * r) * 9 / 2))
        sig2, u, k = 6 * s0**2 + 2 * c * c * a2 / (r * r) * 9 * g.q * g.x**2, np.zeros(n), 8 / r**2 * g.je
        for _ in range(30):                                         # psi = 1 + u;  8 Lap psi = R psi - sig2 psi^-7 - 2 rho psi^-3
            psi, old = 1 + u, u
            d = g.J1 * (2 / r**2 + 7 * sig2 * psi**-8 + 6 * rho * psi**-4)
            u = g.solve(k, d, d * u - g.J1 * (2 / r**2 * psi - sig2 * psi**-7 - 2 * rho * psi**-3))
        need(abs(u - old).max() < 1e-12 and u.min() > -1, "the starting slice obeys the constraint")
        psi, o = 1 + u, np.zeros(n)
        self.y = np.array([.5 * np.log(a2) + 2 * np.log(psi), 2 * np.log(r) + 4 * np.log(psi), 2 * s0 * psi**-6, -s0 * psi**-6,
                           np.sqrt(a2) * r * r * psi**6, Q + o, o, o, 3 * c * g.x * psi**-6, o, o])
        self.phi, self.T, self.i, self.v = -2 * np.pi / self.rate, np.zeros(2), 0, np.zeros(n)

    def Dw(self, f):
        """d/dc of a field with the symmetry of w and h, and (Ds) of S and p."""
        return (self.g.De if self.MIRROR[6] > 0 else self.g.Do) @ f

    def Ds(self, f):
        return (self.g.De if self.MIRROR[8] > 0 else self.g.Do) @ f

    def E(self, p):
        return self.Ec * np.sin(self.rate * p)**2

    def K(self, p):
        return -np.sin(2 * self.rate * p) / (2 * self.rate)

    def lapse(self, y, p):
        g, (la, X, sn, sp, mu, Pz, w, h, S, G, pp) = self.g, y
        a2, eta = np.exp(2 * la), g.q * np.exp(X)
        dt, tw = a2 * eta, S * S * a2 * g.q * np.exp(-X)
        s2 = sn**2 + sp**2 + (sn + sp)**2 + 2 * tw
        light = a2 * (Pz / mu)**2, eta * (pp / mu)**2, eta * (G / mu)**2, a2 * (h / mu)**2
        N = g.solve(g.edge(a2 * np.exp(X) / mu) * g.je, g.J1 * mu * (s2 + sum(light) + self.E(p) / 2), g.J1 * mu)
        return (N, s2, tw) + light + (a2, eta, dt)

    def rhs(self, y, p):
        # S' holds q H_c - 4 c H, written as [d(J1^3 H)/dxi - c q H] / q, which differentiates a field that is odd across the axis.  In the
        # direct form the twist waves (S, w) grow by up to 2% a step at the pole, filter included; in this form they do not.
        g, De, Do, J1, (la, X, sn, sp, mu, Pz, w, h, S, G, pp) = self.g, self.g.De, self.g.Do, self.g.J1, y
        N, s2, tw, en, ep, bn, bp, a2, eta, dt = self.lapse(y, p)
        E, K, rho, F, eX = self.E(p), self.K(p), en + ep + bn + bp, N / mu, np.exp(X)
        dla, dX = De @ la, De @ X
        deta, wd = eX * (g.q * dX - 2 * g.x), 2 * N * S * a2 / eX
        cen, H = N * eta**2 * w**2 / (2 * mu**2), F * eX**2 * w
        t = (1 + N * rho - 1.5 * E * N) / 3 + N * (2 / 3 * rho - 2 * (bn + bp))
        (a, b), (a_, b_) = g.ends(mu * g.J1, -1), g.ends(N * mu * g.J1, -1)
        m = (a_[0] + b_[0]) / (a[0] + b[0])                         # shift that keeps the profile of the density
        b = self.b = K * np.where(a < b, m * a - a_, b_ - m * b) / mu + self.v
        return np.array([
            N * (sn + K / 3) + b * dla,
            2 * N * (sp + K / 3) + b * (dX - 2 * g.x / g.q),
            -K * N * sn + Do @ (F * 2 * dt * dla) / (2 * mu) + cen - 2 * N * tw + t + 2 * N * (bn - en) + b * (De @ sn),
            -K * N * sp + Do @ (F * a2 * deta) / (2 * mu) - cen + 2 * N * tw + t + 2 * N * (bp - ep) + b * (De @ sp),
            N * K * mu + Do @ (b * mu),
            Do @ (F * eta * G + b * Pz),
            self.Ds(wd + b * w),
            self.Ds(F * eta * pp + b * h),
            -K * N * S + (g.raw(J1**3 * H, self.MIRROR[6], -1) - g.x * g.q * H) / (2 * mu * g.q) + 2 * N * eX * (G * h - Pz * pp) / mu**2
            + b * (self.Ds(S) - 2 * g.x / g.q * S),
            De @ (F * a2 * Pz + b * G) + F * eta * pp * w - wd * h,
            self.Dw(F * a2 * h + b * pp) - F * eta * w * G + wd * Pz]), N, s2 + rho, dt

    def step(self, stop, cfl):
        g, p, y = self.g, self.phi, self.y
        k1, N, e, dt = self.rhs(y, p)
        fast = 2 * (N * (np.sqrt(e) + abs(self.K(p)) + np.sqrt(self.E(p)))).max() + self.rate
        fast += ((N * np.sqrt(dt) / y[4] + abs(self.b)) / g.J1).max() / g.h
        h = min(cfl / fast, stop - p)
        k2, n2 = self.rhs(y + h / 2 * k1, p + h / 2)[:2]
        k3, n3 = self.rhs(y + h / 2 * k2, p + h / 2)[:2]
        k4, n4 = self.rhs(y + h * k3, p + h)[:2]
        y = y + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        for i, f in enumerate(y):                                   # removes the shortest waves, and changes smooth fields by O(h^10)
            f = pad(f, self.MIRROR[i], 1)
            y[i] += sum(FILTER[k] * f[k + B - 5:k + B - 5 + g.n] for k in range(11))
        if self.tip:                                                # the pole is a smooth point: no cone, and equal shear across the axis
            bump = np.exp(-((np.arange(g.n)[::-1] + .5) / self.tip)**2)
            y[1] += (g.at[1] @ (np.log(y[4]) - y[0] - y[1])) * bump
            y[3] -= (g.at[1] @ (y[2] + 2 * y[3])) / 2 * bump
        self.v = self.drift(N, e, dt) * fast / cfl
        self.y, self.phi, self.T, self.i = y, stop if h == stop - p else p + h, self.T + h / 6 * (g.at @ (N + 2 * n2 + 2 * n3 + n4)), self.i + 1

    def drift(self, N, e, dt):
        """How far the points should move in the next step, to be where they are needed.  Fixed shares of them go to equal spacing, to the
        bend of the radius (the tips), to the length 1/sqrt(sigma^2 + 2 light) and to the changes of the fields.
        l = distance between neighbours per unit of xi: it relaxes to want = c (1 - width^2 (1/l)'' l), so that |l'/l| < 1/width (Dorfi and Drury)."""
        g, (la, X, sn, sp, mu, Pz, w, hh, S, G, pp) = self.g, self.y
        e = e + self.least * e.max()                                # without light it can vanish somewhere
        r, bend = np.sqrt(e), np.exp(la + X) * (g.q * (g.De @ X) - 2 * g.x) / (2 * mu)
        fields = la, np.log1p(g.q * np.exp(X) * e) / 2, .5 * np.log(e), sn / r, sp / r, np.log(N)
        tube = bend**2 * (1 - bend**2)**2 / (g.q * np.exp(X))        # (dln(radius)/dl)^2 in a thin tube, and nothing at the tip
        parts = (g.Do @ bend)**2, e * mu**2 / dt, sum((g.De @ v)**2 for v in fields) + self.Dw(np.exp(la + X) * g.q * w / mu / r)**2 + tube * mu**2 / dt    # squares: no kinks
        parts = [np.ones(g.n)] + [g.q * p for p in parts]
        want = np.sqrt(sum(f**2 * p / max(np.sqrt(p).mean(), 1.)**2 for f, p in zip(self.share, parts)))    # below 1: nothing to follow
        l = mu / np.sqrt(dt) * g.J1
        d = g.raw(np.log(l / l[-1]), 1, 1)
        keep = 1 + self.width**2 * (g.raw(d, -1, -1) - d * d)
        c = max((l * keep).sum() / (l * want).sum(), .1)
        f = 5 * np.tanh((keep - c * want) / 5)
        f = g.solve(self.width**2 * g.je, g.J1, g.J1 * f)           # smoothed over the same width
        (a, b), (a_, b_) = g.ends(l, 1), g.ends(l * f, 1)
        m = (a_[0] + b_[0]) / (a[0] + b[0])                         # it has to vanish at both ends, too
        v = np.where(a < b, a_ - m * a, m * b - b_) * g.J1 / l
        self.keep, self.want, self.l = keep, want * c, l
        return v * min(self.pace, self.most * g.h / (abs(v) / g.J1).max())

    def measure(self):
        g, De, Do, (la, X, sn, sp, mu, Pz, w, h, S, G, pp) = self.g, self.g.De, self.g.Do, self.y
        N, s2, tw, en, ep, bn, bp, a2, eta, dt = self.lapse(self.y, self.phi)
        E, K, rho, dla, dX = self.E(self.phi), self.K(self.phi), en + ep + bn + bp, De @ la, De @ X
        deta = np.exp(X) * (g.q * dX - 2 * g.x)
        ddt, cen = a2 * (deta + 2 * eta * dla), eta**2 * w**2 / (2 * mu**2)
        R = -(Do @ ddt - ddt * (De @ mu) / mu - a2 * dla * deta) / mu**2 - cen
        rn, rp = Do @ (-2 * dt * dla / mu) / (2 * mu) - cen, Do @ (-a2 * deta / mu) / (2 * mu) + cen
        rt = self.Dw(-eta**2 * w / mu) / (2 * mu) * np.sqrt(a2 / eta)
        ric = np.sqrt(rn**2 + rp**2 + 2 * rt**2 + (R - rn - rp)**2)
        gi, sx, root = np.sqrt(dt) / mu, -sn - sp, np.sqrt(a2 / eta)
        mom = gi * (De @ sx + (sx - sn) * dla + .5 * (sx - sp) * deta / eta - g.q * S * w - 2 * (Pz * G + pp * h) / mu)
        slope = gi * (De @ sn), gi * (De @ sp), np.exp(la + X / 2) / mu * (g.q * self.Ds(S * np.exp(la - X / 2)) - g.x * S * np.exp(la - X / 2))
        mag = magnetic((sn, sp, g.q * S * root), slope, (gi * dla, gi * deta / (2 * eta)), gi * w / (2 * root))
        # C: with the wall off, W = alpha sqrt(eta) obeys the flat wave equation, so W = C sin(T) sin(y) and its partner is
        # V = C cos(T) cos(y).  C, the largest value of W + V or W - V, must not change
        V, W, C = g.J @ ((sn + sp + 2 * K / 3) * mu), np.sqrt(dt), 0.
        for f in (W + V, W - V):
            i = f.argmax()
            C = max(C, f[i] + ((f[i + 1] - f[i - 1])**2 / (8 * (2 * f[i] - f[i + 1] - f[i - 1])) if 0 < i < g.n - 1 else 0))
        return dict(s2=s2.max(), ric=ric.max(), rho=rho.max(), mag=mag.max(), share=(2 * tw / (s2 + 2 * rho)).max(),
                    area=4 * np.pi * (g.at[0] @ (g.J @ (mu * np.exp(-la)) + g.Jp @ (mu * np.exp(-la)))), C=C,
                    ham=abs(R + E - s2 - 2 * rho).max() / (abs(R) + E + s2 + 2 * rho).max(), mom=abs(mom).max() / (s2 + 2 * rho).max()**1.5,
                    ham_here=(abs(R + E - s2 - 2 * rho) / (s2 + 2 * rho)).max(), T=self.T[0], Tp=self.T[1], stretch=np.exp(la.max() - la.min()),
                    flux=abs(g.at[0] @ (g.J @ Pz + g.Jp @ Pz) - self.Q))


NAMES = "s2 ric rho mag share".split()
STOPS = [.1, .05, .02, .01, .005, .002] + [10.**-k for k in range(3, 41)]    # 2 - phase
CASES = [(Q, Ec, eps) for Q, Ec in ((.9, 30.), (.5, 100.), (.2, 300.)) for eps in (1e-4, .01, .1)]
OTHER = dict(share=(.1, .2, .4, .3), width=.045, pace=.03)           # a different rule for the points
LAST = dict(zip(CASES, (1e-6, 1e-4, 1e-4, 1e-5, 1e-4, 1e-4, 0., 0., 1e-4)))        # without "full"
OLD = dict(zip(CASES, ((224, 2.), (192, 2.5), (160, 4.), (128, 4.), (128, 4.), (128, 4.), (128, 4.), (128, 4.), (160, 3.))))
MATCH = dict(zip(CASES, (5e-4, .002, .005, 1e-4, .001, .003, 0., .0015, .02)))   # 2 - phase, as far as the older script goes


def follow(job):
    """Rows (2 - phase, values on the slice, largest values since the last row, area, constraint error, C, steps); the first is phase 1.9,
    with the largest values since phase 1.  Ends at phase 2, or where the run breaks down or becomes too long."""
    Q, Ec, eps, n, cfl, rule, last = job
    I, rows, idle = Interior(n, Q, Ec, eps, **(OTHER if rule else {})), [], 0
    angle = lambda d: -d * np.pi / I.rate
    stops = sorted({d for d in STOPS + [MATCH[Q, Ec, eps], 0.] if d >= last}, reverse=True)
    try:
        with np.errstate(all="raise", under="ignore"):
            while I.phi < angle(1.):
                I.step(angle(1.), cfl)
            for d in stops:
                if idle > 2 and d:                                   # time has run out: nothing changes any more
                    continue
                before, top = I.i, np.zeros(5)
                while I.phi < angle(d):
                    I.step(angle(d), cfl)
                    if I.i % 3 == 0 or I.phi >= angle(d):
                        m = I.measure()
                        top = np.maximum(top, [m[k] for k in NAMES])
                idle = idle + 1 if I.i - before < 3 else 0
                if not m["ham"] < .5 or I.i > 108 * n / cfl:
                    break
                rows.append((d, [m[k] for k in NAMES], list(top), m["area"], m["ham"], m["C"], I.i))
    except (np.linalg.LinAlgError, FloatingPointError):
        pass
    return rows


def close(a, b):
    a, b = np.array(a), np.array(b)
    return (abs(a - b) / np.maximum(abs(a), abs(b))).max()


def earlier(job):
    """The older script at the phases it reaches."""
    Q, Ec, eps, n, crowd, phase = job
    I = old.Interior(n, Q, Ec, eps, .4, crowd)
    I.to(phase, 10**9)
    m = I.measure()
    return [m[k] for k in NAMES]


def judge(c, best, pairs, first):
    """How far the runs of a case agree to 5%, there and at all earlier phases, and what holds up to there."""
    good, worst = [], 0.
    for d in sorted(best, reverse=True):
        if not all(d in q for pair in pairs for q in pair):
            if any(0. in q for pair in pairs for q in pair):         # some run found time frozen and went straight to the end
                continue
            break
        gap = max(close(a[d][0], b[d][0]) for a, b in pairs)
        if gap > .05:
            break
        good.append(d)
        worst = max(worst, gap)
    need(good and MATCH[c] in good, "the runs agree at least as far as the older script goes")
    before, end = np.array(best[.1][1]), good[-1]                    # largest values between phases 1 and 1.9
    need((abs(before[:4] / BEFORE[c][5:9] - 1) < .02).all(), "A: the older script between phases 1 and 1.9")
    gap = close(best[MATCH[c]][0], first)
    need(gap < .05, "A: the older script at the last phase it reaches")
    late, after = best[end][0], np.max([best[d][1] for d in good[1:]], 0)
    C = np.array([best[d][4] for d in good if d <= .002])            # by then K^2 is all of E but for 4e-5
    need(np.ptp(C) < .005 * C[0], "the wave equation of alpha sqrt(eta), which the solver does not know")
    ham, ratio, size = max(best[d][3] for d in good), after[:4] / before[:4], late[1] * best[end][2] / (4 * np.pi)
    need(ham < (.005 if c == (.2, 300., .01) else .3), "the constraint")     # strict where light matters and the pole stays clean
    late_peak = np.array([0, c == (.5, 100., .01), 0, 0])            # |Ric3| still rises at phase 1.9 there, and peaks 2% higher
    need((ratio < 1 + .03 * late_peak).all() and (ratio > late_peak).all(), "B: nothing else exceeds its largest value before")
    need(after[4] > .5, "C: the twist takes over")
    if c[0] == .2 and c[2] < .1:
        need(end == 0 and (size < 100) == (c[2] < .001), "D: tame at phase 2 for the smallest twist only")
    return dict(end=end, late=late, ratio=ratio, share=after[4], size=size, gap=gap, worst=worst, ham=ham, drift=np.ptp(C) / C[0], steps=best[end][5])


def main():
    full, began = "full" in sys.argv[1:], time.time()
    if full:                                                         # points, step, rule for the points
        kinds = [(800, .9, 0), (560, .9, 0), (560, .6, 1), (400, .9, 0)]
        jobs = [c + k + (0.,) for c in CASES for k in kinds]
    else:
        kinds = [(400, .9, 0), (320, .9, 0)]
        jobs = [c + k + (LAST[c],) for c in CASES for k in kinds]
    jobs.sort(key=lambda j: -j[3]**2 / j[4])
    with Pool(4) as pool:
        first = pool.map_async(earlier, [c + OLD[c] + (2 - MATCH[c],) for c in CASES], chunksize=1)
        runs = dict(zip(jobs, pool.map(follow, jobs, chunksize=1)))
        first = dict(zip(CASES, first.get()))
    report(runs, first, kinds)
    print("PASS (%.0f s)" % (time.time() - began))


def report(runs, first, kinds):
    print("  Q  E_c    eps  reached     sigma^2    |Ric3|     light  magnetic  twist    largest since 1.9 / before   twist      size"
          "    old   grids ham   steps C")
    for c in CASES:
        mine = {j[3:6]: {row[0]: row[1:] for row in r} for j, r in runs.items() if j[:3] == c}
        a = [mine[k] for k in kinds]
        r = judge(c, a[0], ((a[0], a[1]), (a[1], a[2])) if len(kinds) > 2 else ((a[0], a[1]),), first[c])
        print("%3g %4g %6g  %-9s" % (c + ("2 - %.0e" % r["end"] if r["end"] else "2",)), " %9.3g %9.3g %9.3g %9.3g  %.3f" % tuple(r["late"]),
              "  %6.4f %6.4f %6.4f %6.4f " % tuple(r["ratio"]), " %.4f" % r["share"], " %8.2g" % r["size"],
              " %.0e %.0e %.0e %6d %.0e" % (r["gap"], r["worst"], r["ham"], r["steps"], r["drift"]), flush=True)


if __name__ == "__main__":
    main()
