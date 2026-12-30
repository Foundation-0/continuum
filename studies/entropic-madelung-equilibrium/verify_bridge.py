"""Checks for section 3 of THIRD_BOUNCE_CHECK.md: a bridge across phase 2 in the coordinates T, y of the exact wave W = alpha sqrt(eta) = C sin T sin y.

ds^2 = e^(2 nu) (-dt^2 + dx^2) + e^(2 lam) dz^2 + W^2 e^(-2 lam) (dphi + om dz)^2,  light A_z, A_phi,  T +- y = F(t +- x),  x = 0 at the pole,
without the wall.  With d+- = d_t +- d_x the ten fields p, o, d, b, s are
    d+- of lam, om, A_z, A_phi, nu + lam  times  1, W e^(-2 lam), e^(-lam), e^lam / W, 1   (d: d+- A_z - om d+- A_phi).
The first eight obey a closed system that contains neither nu nor the length scale.  s follows from them.  The null constraints are not imposed.
1. verify_third_bounce.py runs to phase 2 - 1e-4.
2. The wave map is advanced in T, implicitly for x < 0.02, where flux tubes get exponentially narrow, and recorded.
3. In the record the slices of constant K are found, t = tau(x), through K = 0 to K < 0.
4. Each slice is put back into the old solver, which measures it with its own formulas, including both constraints.
5. The old solver takes over at 2 + 1e-9 and runs to phase 2.9, with its points at rest and without its correction at the pole.
Without arguments: (0.9, 0.1, 30) with few points, about ten minutes.  With "full": the registered runs, about an hour on four cores.
With "distances": how far away phase 2 is in four cases, about an hour.
"""
import os
import pickle
import sys
import time
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
from fractions import Fraction
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_quiet_stretch as quiet  # noqa: E402
from verify_quiet_stretch import B, D1, FILTER, pad  # noqa: E402
from verify_third_bounce import AFTER, CROSSING, K0, NAMES, RECORD, TIME, Third, need, numbers, passes  # noqa: E402

START, LAST = 1e-4, 9                                                 # the bridge leads from phase 2 - START to 2 + 10^-LAST
LAW = np.cos(np.pi / 4)**(4 / 3) / np.cos(np.pi / 20)**(4 / 3)        # L: |Ric3| at phase 2.5 over that at 2.1
SWAP = [1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 10, 11, 12, 13]                 # mirror images: d+ <-> d-
SIGN = np.array([1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, 1.])   # at the pole om and A_phi count as odd; at the equator all are even
PLUS, WAY = np.array([1, 0] * 5, bool), np.array([1., -1.] * 5)
F8 = np.array([1.])
for _ in range(8):
    F8 = np.convolve(F8, [.5, -.5])
GX, GW = np.polynomial.legendre.leggauss(8)


def table(rows):
    A = np.zeros((6, 6))
    for i, r in enumerate(rows.split(";")):
        for j, v in enumerate(r.split()):
            A[i, j] = float(Fraction(v))
    return A


# ARK4(3)6L[2]SA of Kennedy and Carpenter: explicit and implicit part, weights, times
AE = table("0; 1/2; 13861/62500 6889/62500; -116923316275/2393684061468 -2731218467317/15368042101831 9408046702089/11113171139209;"
           "-451086348788/2902428689909 -2682348792572/7519795681897 12662868775082/11960479115383 3355817975965/11060851509271;"
           "647845179188/3216320057751 73281519250/8382639484533 552539513391/3454668386233 3354512671639/8306763924573 4040/17871")
AI = table("0; 1/4 1/4; 8611/62500 -1743/31250 1/4; 5012029/34652500 -654441/2922500 174375/388108 1/4;"
           "15267082809/155376265600 -71443401/120774400 730878875/902184768 2285395/8070912 1/4; 82889/524892 0 15625/83664 69875/102672 -2260/8211 1/4")
BW, CW = AI[5], AI.sum(1)


def lagrange(x, xp, fp, m=8):
    """values at x of the polynomials through the m nearest points"""
    i = np.clip(np.searchsorted(xp, x) - m // 2, 0, len(xp) - m)[:, None] + np.arange(m)
    X, w = xp[i], np.ones((len(x), m))
    for j in range(m):
        for k in range(m):
            if j != k:
                w[:, j] *= (x - X[:, k]) / (X[:, j] - X[:, k])
    return (np.asarray(fp)[..., i] * w).sum(-1)


def ghosts(x, y, m=8):
    """points and fields with their mirror images at the pole and at the equator"""
    s = y[SWAP[:len(y)]]
    return np.concatenate([-x[m - 1::-1], x, np.pi - x[:-m - 1:-1]]), np.concatenate([SIGN[:len(y), None] * s[:, m - 1::-1], y, s[:, :-m - 1:-1]], 1)


class Stall(Exception):
    pass


class Band:
    """block tridiagonal system"""

    def __init__(self, D, L, U):
        self.L, self.X, self.M = L, np.empty_like(U), np.empty_like(D)
        for i in range(len(D)):
            self.M[i] = np.linalg.inv(D[i] - L[i] @ self.X[i - 1] if i else D[i])
            self.X[i] = self.M[i] @ U[i]

    def solve(self, r):
        n, m = self.L.shape[:2]
        z, w = r.reshape(n, m), np.empty((n, m))
        w[0] = self.M[0] @ z[0]
        for i in range(1, n):
            w[i] = self.M[i] @ (z[i] - self.L[i] @ w[i - 1])
        for i in range(n - 2, -1, -1):
            w[i] -= self.X[i] @ w[i + 1]
        return w.reshape(r.shape)


class Wave:
    """The equations on points x = X(i + 1/2) with J = dX/di.  C and T0 (Taylor coefficients at equally spaced points): T +- y = t +- x + T0(t +- x).
    Rows of the data: p, o, d, b, s, each + and -, then lam, A_phi, nu + lam, and t on the slice."""

    def __init__(self, C, taylor, x, J):
        self.C, self.taylor, self.x, self.J, self.n = C, taylor, x, J, len(x)
        self.half = taylor.shape[1] // 2                             # table points between pole and equator
        self.steps, self.h, self.delta, self.end = 0, None, None, np.pi

    @staticmethod
    def points(delta, per, h):
        """`per` points for every factor e near the pole, down to delta, and spacing h far from it"""
        def f(x):
            X = np.sqrt(np.sin(x)**2 + delta**2)
            return h * X / (X + h * per)
        e = np.concatenate([[0], np.geomspace(delta / 8, np.pi / 2, 4000)])
        w = np.diff(e)
        c = np.append(0, np.cumsum((1 / f(e[:-1, None] + w[:, None] * (GX + 1) / 2) * GW).sum(1) * w / 2))
        n = int(np.ceil(c[-1] / 8)) * 8
        k = (np.arange(n) + .5) / n * c[-1]
        x = np.interp(k, c, e)
        for _ in range(10):
            i = np.clip(np.searchsorted(e, x) - 1, 0, len(w) - 1)
            q = (x - e[i])[:, None]
            x = np.clip(x - (c[i] + (1 / f(e[i][:, None] + q * (GX + 1) / 2) * GW).sum(1) * q[:, 0] / 2 - k) * f(x), x * .5, np.pi / 2)
        return x, f(x) * c[-1] / n

    def on(self, x, J):
        new = Wave(self.C, self.taylor, x, J)
        new.steps, new.end = self.steps, self.end
        return new

    def turn(self):
        """From now on t and T are counted from pi, where T ends, so that pi - T keeps its digits.  T0 has the period pi, and sin T changes sign"""
        self.C, self.end = -self.C, 0.

    def T0(self, u, k):
        """T0 and its first k - 1 derivatives"""
        m = 2 * self.half
        q = u * m / np.pi - .5
        i = np.rint(q).astype(int)
        z, c = (q - i) * np.pi / m, self.taylor[:, i % m]
        if k > 3:
            out = []
            for a in range(k):
                f = 0.
                for j in range(8, a - 1, -1):
                    f = f * z + c[j] * np.prod(np.arange(j, j - a, -1.))
                out.append(f)
            return out
        f, g, h = c[8], 0., 0.
        for j in range(7, -1, -1):
            h, g, f = h * z + g, g * z + f, f * z + c[j]
        return [f, g, 2 * h][:k]

    def geo(self, t, k=3):
        """T, y, W, d+- ln W, d(T +- y)/d(t +- x) and the second derivatives of T0"""
        x = self.x
        a, b = self.T0(t + x, k), self.T0(t - x, k)
        dy, i = (a[0] - b[0]) / 2, x < .01
        if i.any():                                                 # there the difference loses digits
            d, v = self.T0(t[i], 8), x[i]
            dy[i] = v * (d[1] + v * v * (d[3] / 6 + v * v * (d[5] / 120 + v * v * d[7] / 5040)))
        T, y, up, um = t + (a[0] + b[0]) / 2, x + dy, 1 + a[1], 1 + b[1]
        W = self.C * np.sin(T) * np.sin(y)
        return (T, y, W, self.C * np.sin(T + y) * up / W, -self.C * np.sin(T - y) * um / W, up, um) + ((a[2], b[2]) if k == 3 else ())

    def ext(self, y, g=4):
        z, w = np.empty((len(y), y.shape[1] + 2 * g)), y[SWAP[:len(y)]]
        z[:, g:-g], z[:, :g], z[:, -g:] = y, SIGN[:len(y), None] * w[:, g - 1::-1], w[:, :-g - 1:-1]
        return z

    def slope(self, v, flat=1e-4):
        """d/dx of an even function that is smooth on the scale of `flat` at the pole"""
        z, n, i = np.concatenate([v[3::-1], v, v[:-5:-1]]), self.n, self.x < flat
        d = sum(D1[4 + k] * (z[4 + k:4 + k + n] - z[4 - k:4 - k + n]) for k in (4, 3, 2, 1)) / self.J
        k = i.sum()
        d[:k] = d[k] * self.x[:k] / self.x[k]
        return d

    def frame(self, t, z, A, Ax, G, Gx):
        """The slice T = A(x) + z (G(x) - A(x)): t, W, d+- ln W, dt/dz and that along the two families of light rays"""
        for _ in range(5):
            T, y, W, Lp, Lm, up, um = self.geo(t, 2)
            e = T - A - z * (G - A)
            t = t - 2 * e / (up + um)
            if (abs(e) < 1e-7 * (self.end - T)).all():
                break
        T, y, W, Lp, Lm, up, um = self.geo(t, 2)
        ts, tx = 2 * (G - A) / (up + um), (2 * (Ax + z * (Gx - Ax)) - (up - um)) / (up + um)
        need((abs(tx) < 1).all(), "slices of the wave map that are spacelike")
        return t, W, Lp, Lm, ts, ts / (1 + tx), ts / (1 - tx)

    @staticmethod
    def source(u, Lp, Lm):
        """d-+ of the eight fields along their own light rays"""
        p, P, o, O, d, D, b, H = u
        r, q, m = np.empty_like(u), -.5 * (Lp * P + Lm * p) - .5 * o * O - d * D + b * H, 2 * (d * H + D * b)
        r[0] = r[1] = q
        r[2], r[3] = -.5 * Lm * o - 1.5 * Lp * O + 2 * p * O - m, -.5 * Lp * O - 1.5 * Lm * o + 2 * P * o - m
        q, m = -.5 * (Lp * D + Lm * d), .5 * (o * H - O * b)
        r[4], r[5] = q + p * D + m, q + P * d - m
        q, m = .5 * (Lp * H - Lm * b), .5 * (o * D + O * d)
        r[6], r[7] = q - p * H + m, -q - P * b + m
        return r

    @staticmethod
    def jacobian(u, Lp, Lm):
        """d(source)/d(fields)"""
        p, P, o, O, d, D, b, H = u
        J = np.zeros((len(p), 8, 8))
        for r, row in enumerate(((-.5 * Lm, -.5 * Lp, -.5 * O, -.5 * o, -D, -d, H, b),) * 2 + (
                (2 * O, 0, -.5 * Lm, 2 * p - 1.5 * Lp, -2 * H, -2 * b, -2 * D, -2 * d), (0, 2 * o, 2 * P - 1.5 * Lm, -.5 * Lp, -2 * H, -2 * b, -2 * D, -2 * d),
                (D, 0, .5 * H, -.5 * b, -.5 * Lm, p - .5 * Lp, -.5 * O, .5 * o), (0, d, -.5 * H, .5 * b, P - .5 * Lm, -.5 * Lp, .5 * O, -.5 * o),
                (-H, 0, .5 * D, .5 * d, .5 * O, .5 * o, -.5 * Lm, .5 * Lp - p), (0, -b, .5 * D, .5 * d, .5 * O, .5 * o, .5 * Lm - P, -.5 * Lp))):
            for k, v in enumerate(row):
                J[:, r, k] = v
        return J

    def carry(self, z, a, m0, m1):
        """transport along the light rays, with some damping of the shortest waves, for the points m0 to m1; z has four more on each side"""
        r = 0.
        for k in range(9):
            r = r + (WAY[:len(z)] * D1[k] - .1 * F8[k])[:, None] * z[:, m0 + k:m1 + k]
        return r * a / self.J[m0:m1]

    def rate(self, u, fr, m0, m1):
        """d/dz of the eight fields"""
        t, W, Lp, Lm, ts, fp, fm = fr
        a = np.where(PLUS[:8, None], fp[m0:m1], fm[m0:m1])
        return self.carry(self.ext(u), a, m0, m1) + a * self.source(u[:, m0:m1], Lp[m0:m1], Lm[m0:m1])

    def matrix(self, k, h, fr, jac, m):
        """1 - h d(rate)/d(fields) for the first m points (a multiple of 4) and the first k fields; without jac: transport of s alone (k = 2)"""
        nb, w, i = m // 4, 4 * k, np.arange(m)
        A, a, par = np.zeros((nb, w, 3 * w)), np.where(PLUS[:k, None], fr[5][:m], fr[6][:m]), SIGN[:k]
        for q in range(k):
            for e in range(9):
                v, j = (WAY[q] * D1[e] - .1 * F8[e]) * a[q] / self.J[:m], i + e - 4
                ok, g = (j >= 0) & (j < m), j < 0
                A[i[ok] // 4, (i[ok] % 4) * k + q, (j[ok] - (i[ok] // 4 - 1) * 4) * k + q] -= h * v[ok]
                A[i[g] // 4, (i[g] % 4) * k + q, (-1 - j[g] - (i[g] // 4 - 1) * 4) * k + SWAP[q]] -= h * v[g] * par[q]
        if jac is not None:
            Q = -h * a.T[:, :, None] * jac
            for r in range(4):
                A[:, r * k:(r + 1) * k, (4 + r) * k:(5 + r) * k] += Q[r::4]
        A[:, np.arange(w), w + np.arange(w)] += 1
        return Band(A[:, :, w:2 * w], A[:, :, :w], A[:, :, 2 * w:])

    @staticmethod
    def light(u):
        """the source of s+-"""
        return -u[0] * u[1] - .75 * u[2] * u[3] - u[4] * u[5] + u[6] * u[7]

    @staticmethod
    def sums(y, W, ts):
        """d/dz of lam, A_phi, nu + lam"""
        return ts / 2 * np.array([y[0] + y[1], W * np.exp(-y[10]) * (y[6] + y[7]), y[8] + y[9]])

    def stages(self, y, z, h, ts0, fr0, A, Ax, G, Gx, m):
        """one step of ARK4(3)6L[2]SA; the first m points are implicit"""
        n, K8, Ks, Kq, Y, fr = self.n, [], [], [], y, fr0
        for i in range(6):
            if i:
                fr = self.frame(y[13] + CW[i] * h * ts0, z + CW[i] * h, A, Ax, G, Gx)
                U, base = y[:8] + h * sum(AE[i, j] * K8[j] for j in range(i)), y[:8, :m] + h * sum(AI[i, j] * K8[j][:, :m] for j in range(i))
                U[:, :m] = Y[:8, :m]
                if i == 1:
                    M, M2 = self.matrix(8, h / 4, fr, self.jacobian(y[:8, :m], fr[2][:m], fr[3][:m]), m), self.matrix(2, h / 4, fr, None, m)
                size, last = 1e-3 + abs(U[:, :m]).max(), np.inf
                for _ in range(40):
                    d = M.solve((base + h / 4 * self.rate(U, fr, 0, m) - U[:, :m]).T.ravel()).reshape(m, 8).T
                    U[:, :m] += d
                    e = (abs(d) / (1e-3 * size + abs(U[:, :m]))).max()
                    if e < 1e-9 or e < 1e-5 and e > last / 2:       # converged, or down to round-off
                        break
                    if not e < 1e3:
                        raise Stall
                    last = e
                else:
                    raise Stall
                S, a = y[8:10] + h * sum(AE[i, j] * Ks[j] for j in range(i)), np.array(fr[5:7])
                base = y[8:10, :m] + h * sum(AI[i, j] * Ks[j][:, :m] for j in range(i)) + h / 4 * (a * self.light(U))[:, :m]
                S[:, :m] = Y[8:10, :m]
                for _ in range(12):
                    d = M2.solve((base + h / 4 * self.carry(self.ext(S), a[:, :m], 0, m) - S[:, :m]).T.ravel()).reshape(m, 2).T
                    S[:, :m] += d
                    if abs(d).max() < 1e-12 * abs(S).max():
                        break
                Y = np.vstack([U, S, y[10:13] + h * sum(AE[i, j] * Kq[j] for j in range(i)), fr[0]])
            a = np.array(fr[5:7])
            K8.append(self.rate(Y[:8], fr, 0, n))
            Ks.append(self.carry(self.ext(Y[8:10]), a, 0, n) + a * self.light(Y[:8]))
            Kq.append(self.sums(Y, fr[1], fr[4]))
        new = np.vstack([y[:8] + h * sum(BW[j] * K8[j] for j in range(6)), y[8:10] + h * sum(BW[j] * Ks[j] for j in range(6)),
                         y[10:13] + h * sum(BW[j] * Kq[j] for j in range(6)), fr[0]])
        new[:10, :m] = Y[:10, :m]                                    # the last implicit stage is the solution there
        return new, fr

    def near(self, T):
        """the floor of `slope` for a slice; verify_cascade.py lowers it"""
        return 1e-4

    def advance(self, y, goal, every, keep, cfl=.7, inner=.02):
        """to the slice T = goal(x); keep(y) is called whenever t has grown by `every`"""
        m, A = int(np.ceil((self.x < inner).sum() / 4)) * 4, self.geo(y[13], 2)[0]
        Ax, Gx, z, last, big, o = self.slope(A, self.near(A)), self.slope(goal, self.near(A)), 0., y[13].copy(), 1., slice(m, None)
        fr = self.frame(y[13], 0., A, Ax, goal, Gx)
        while z < 1:
            t, W, Lp, Lm, ts, fp, fm = fr
            f, room = np.maximum(fp, fm), np.minimum(every, .04 * (self.end - A - z * (goal - A)))
            rate = max((f / self.J)[o].max() / cfl, (ts * np.maximum(abs(Lp), abs(Lm)))[o].max() / .4, (f * np.sqrt((y[:8]**2).sum(0)))[o].max() / 1.5, 2 * (ts / room).max(), 1e-3)
            h = min(1 / rate, 1 - z, big)
            while True:
                try:
                    new, fr1 = self.stages(y, z, h, ts, fr, A, Ax, goal, Gx, m)
                    break
                except Stall:
                    h /= 2
                    need(h > 1e-9, "the implicit part converges")
            y, fr, big, z, self.steps = new, fr1, 2 * h, 1. if 1 - z - h < 1e-12 else z + h, self.steps + 1
            need(np.isfinite(y).all(), "the wave map")
            if ((y[13] + 1.5 * h * fr[4] - last) / room).max() > 1 or z == 1:
                keep(y)
                last = y[13].copy()
        return y

    def null(self, y):
        """The terms of the two null constraints: 2 (s - p) d ln W - d^2 W / W - 2 p^2 + 2 p d ln W - o^2/2 - 2 d^2 - 2 b^2 = 0"""
        T, v, W, Lp, Lm, up, um, a, b = self.geo(y[13])
        return [np.array([2 * (s - p) * L, -g * 2 * self.C * (np.cos(u) * uu**2 + np.sin(u) * c) / W, -2 * p * p, 2 * p * L, -.5 * o * o, -2 * d * d, -2 * f * f])
                for (p, o, d, f, s), g, u, uu, c, L in ((y[:10:2], 1, T + v, up, a, Lp), (y[1:10:2], -1, T - v, um, b, Lm))]

    def constraints(self, y):
        return np.array([abs(q.sum(0)) / abs(q).sum(0) for q in self.null(y)])


def begin(I, per, h, delta=1e-7, m=12800, top=4000):
    """The slice of the solver I as data for a Wave.  C cos(T +- y) = V -+ W with V' = the sum of the rates along z and round the axis"""
    g = I.g
    la, X, sn, sp, mu, Pz, w, v, S, G, pp = I.old(I.y)
    K, a2, eta, el = I.K(I.phi), np.exp(2 * la), g.q * np.exp(X), np.exp(la)
    W, V, xi = np.sqrt(a2 * eta), g.J @ ((sn + sp + 2 * K / 3) * mu), (np.arange(g.n) + .5) * g.h
    U, D, f = (V - W)[::-1], (V + W)[::-1], np.polynomial.Polynomial.fit     # from the pole on
    ex, q, i = np.concatenate([-xi[B - 1::-1], xi]), np.concatenate([U[B - 1::-1], D]), int(D.argmax()) + B
    peak = f(ex[i - 5:i + 6], q[i - 5:i + 6], 8)
    r = peak.deriv().roots()
    x0 = r[(abs(r.imag) < 1e-9) & (r.real > ex[i - 2]) & (r.real < ex[i + 2])].real[0]     # T = y
    C = peak(x0)
    al, be = np.arccos(np.clip(U / C, -1, 1)), np.arccos(np.clip(D / C, -1, 1)) * np.where(xi < x0, 1, -1)
    bad = abs(be) < .005                                            # there arccos loses digits
    q, ex, j = np.concatenate([al[B + 1::-1], be]), np.concatenate([-xi[B + 1::-1], xi]), np.flatnonzero(bad) + B + 2
    use = np.r_[max(j[0] - 8, 0):j[0], j[-1] + 1:j[-1] + 9]
    be = np.where(bad, f(ex[use], q[use], 11)(xi), be)
    T, y = (al + be) / 2, (al - be) / 2
    dy = 1 - g.raw((y - xi)[::-1], -1, -1)
    nu, along = np.log(mu / W * g.J1 / dy), -g.J1 / dy                # along = (d/dy) / (d/dc)
    en = np.exp(nu)
    pairs = ((en * (sn + K / 3), along * (g.De @ la)), (2 * en * W * S / np.exp(X), W / a2 * along * w), (en * el * Pz / mu, along * G / el),
             (en * el / W * eta * pp / mu, el / W * along * v), (0 * la, 0 * la))    # s follows in project
    Y = np.array([v for a, b in pairs for v in (a + b, a - b)] + [la, I.y[7] * g.q, nu + la])[:, ::-1]
    grid = (np.arange(m) + .5) * np.pi / 2 / m
    tab = lagrange(grid, *[v if v.ndim == 1 else v[10:11] for v in ghosts(y, np.vstack([Y[:10], T[None]]))])[0]
    k, z = 2. * np.arange(m + 1), np.fft.rfft(np.concatenate([tab, tab[::-1]]))
    z *= np.exp(-36 * (k / top)**12)
    z[-1] = 0
    taylor = np.array([np.fft.irfft(z * (1j * k)**a, 2 * m) for a in range(9)]) / np.cumprod([1., 1, 2, 3, 4, 5, 6, 7, 8])[:, None]
    s = Wave(C, taylor, *Wave.points(delta, per, h))
    s.h, s.delta = h, delta
    return s, np.vstack([lagrange(s.x, *ghosts(y, Y)), np.zeros(s.n)]), K


def project(s, y):
    """The starting slice obeys the null constraints afterwards: s+- and nu are computed from them.  At T = y this needs one condition on the other
    fields, which is met by one factor on d lam/dt.  Gives the data, factor - 1 and the largest change of nu"""
    y, geo, f = y.copy(), s.geo(y[13]), np.polynomial.Polynomial.fit
    v, W, L = geo[0] - geo[1], geo[2], geo[3:5]
    i = int(np.flatnonzero(v > 0)[-1]) + 1
    j, x0 = np.arange(i - 6, i + 6), s.x[i]
    r = f(s.x[j], v[j], 9)
    for _ in range(6):
        x0 -= r(x0) / r.deriv()(x0)
    lt, lx = (y[0] + y[1]) / 2, (y[0] - y[1]) / 2

    def rest(e):                                                    # 2 s d ln W from the constraints
        z = y.copy()
        z[0], z[1] = lt * (1 + e) + lx, lt * (1 + e) - lx
        return z, [2 * z[8 + k] * L[k] - q.sum(0) for k, q in enumerate(s.null(z))]
    a, b = 0., 1e-4
    for _ in range(20):
        fa, fb = (f(s.x[j], rest(e)[1][1][j], 9)(x0) for e in (a, b))
        if abs(b - a) < 1e-14 or fa == fb:
            break
        a, b = b, b - fb * (b - a) / (fb - fa)
    z, (qp, qm) = rest(b)
    sp, sm, k = qp / (2 * L[0]), qm / (2 * L[1]), np.flatnonzero(abs(s.x - x0) < .04 * x0)
    r = max(12, len(k))                                             # 0/0 at T = y: a polynomial through the neighbours
    e = np.r_[k[0] - r:k[0], k[-1] + 1:k[-1] + 1 + r]
    sm[k] = f(s.x[e], sm[e], 11)(s.x[k])
    z[8], z[9] = sp, sm
    gx, gw = np.polynomial.legendre.leggauss(4)
    lo = np.append(0, s.x[:-1])
    d = s.x - lo
    q = lagrange((lo[:, None] + d[:, None] * (gx + 1) / 2).ravel(), *ghosts(s.x, z[:11]))
    nu = np.cumsum((((q[8] - q[9]) / 2).reshape(-1, 4) * gw).sum(1) * d / 2)
    z[12] = nu - nu[0] + np.log(W[0] / s.x[0])                       # a smooth pole: nu + lam = ln(W/x)
    return z, b, abs(z[12] - y[12]).max()


class Flat:
    """Slices of constant K in the recorded slices H: Newton steps with banded matrices.
    A slice is a pair (t at the pole, u): t = tau(x) = t at the pole + u(x).  Differences of tau itself would lose K at the pole to round-off."""

    def __init__(self, c):
        self.H, self.c, self.count, self.error, n = [], c, 0, 0., c.n
        k = np.arange(n)[:, None] + np.arange(-4, 5)
        m = self.idx = np.where(k < 0, -1 - k, np.where(k >= n, 2 * n - 1 - k, k))
        self.odd, self.w = np.where((k < 0) | (k >= n), -1., 1.), D1[:9] / self.c.J[:, None]
        self.r, self.mid, self.col = np.repeat(np.arange(n), 81), np.repeat(m, 9, axis=1).ravel(), m[m].reshape(n, 81).ravel()
        self.ww = (self.w[:, :, None] * self.odd[:, :, None] * self.w[m]).ravel()

    def ready(self):
        self.h = np.array(self.H)
        self.t = self.h[:, 13]

    def at(self, tau):
        """the fields at t = tau(x) and their t derivatives, from eight recorded slices"""
        t = self.t
        j, i = np.arange(t.shape[1]), np.clip((t <= tau).sum(0) - 4, 0, len(t) - 8)
        if (tau > t[-1]).any():
            raise RuntimeError("beyond the record")
        k = i[:, None] + np.arange(8)
        X, v, f, g = t[k, j[:, None]], self.h[k, :13, j[:, None]], 0., 0.
        for a in range(8):
            p, d = np.ones(len(j)), np.zeros(len(j))
            for b in range(8):
                if b != a:
                    e = 1 / (X[:, a] - X[:, b])
                    p, d = p * (tau - X[:, b]) * e, (d * (tau - X[:, b]) + p) * e
            f, g = f + p[:, None] * v[:, a], g + d[:, None] * v[:, a]
        return f.T, g.T

    @staticmethod
    def shift(s, d):
        return s[0] + d[0], s[1] + (d - d[0])

    def system(self, s, k):
        """K - k times e^nu, over its terms; the matrix; e^nu over the same"""
        tau = s[0] + s[1]
        f, g = self.at(tau)
        T, y, W, Lp, Lm, up, um, d2, e2 = self.c.geo(tau)
        C, Lt, w, r, idx, n = self.c.C, (Lp + Lm) / 2, self.w, self.r, self.idx, self.c.n
        P, M = f[8] - f[0] + Lp, f[9] - f[1] + Lm
        Pt = g[8] - g[0] + C * (np.cos(T + y) * up**2 + np.sin(T + y) * d2) / W - Lp * Lt
        Mt = g[9] - g[1] - C * (np.cos(T - y) * um**2 + np.sin(T - y) * e2) / W - Lm * Lt
        d, en = (w * s[1][idx]).sum(1), np.exp(f[12] - f[10])
        if abs(d).max() >= 1:
            raise RuntimeError("a slice is not spacelike")
        be = np.arctanh(d)
        ch, sh, bx, ep, em, ek = np.cosh(be), np.sinh(be), (w * self.odd * be[idx]).sum(1), np.exp(be), np.exp(-be), en * k
        R, A, i = ch * bx + .5 * (ep * P + em * M) - ek, np.zeros((n // 8, 8, 24)), np.arange(n)

        def add(r, c, v):
            np.add.at(A, (r // 8, r % 8, c - (r // 8 - 1) * 8), v)
        add(r, self.col, ch[r] * self.ww * ch[self.mid]**2)
        add(np.repeat(i, 9), idx.ravel(), (((sh * bx + .5 * (ep * P - em * M)) * ch**2)[:, None] * w).ravel())
        add(i, i, .5 * (ep * Pt + em * Mt) - ek * (g[12] - g[10]))
        size = 1 + abs(ch * bx) + .5 * (ep * abs(P) + em * abs(M)) + abs(ek)
        return R / size, A / size.reshape(-1, 8, 1), en / size

    def newton(self, s, k):
        best = np.inf
        for i in range(20):
            R, A, en = self.system(s, k)
            e, M = abs(R).max(), Band(A[:, :, 8:16], A[:, :, :8], A[:, :, 16:])
            if e < 1e-12 or i > 3 and e < 1e-7 and e > best / 3:     # converged, or down to round-off
                return s, M, en, e
            best, d = min(best, e), M.solve(-R)
            s = self.shift(s, d * min(1, .03 / abs(d).max()))
        raise RuntimeError("Newton: %.1e" % e)

    def march(self, s, k, goal):
        """from the slice K = k towards K = goal < k, as far as the record goes"""
        s, A, en, e = self.newton(s, k)
        while k != goal:
            v = A.solve(en)
            go = 1 / (abs(v) / np.minimum(.02, .15 * (self.c.end - self.c.geo(s[0] + s[1], 2)[0]))).max()
            if goal < .3 * k and k > 1e-300 and abs(v * k).max() > .02:   # not yet close to K = 0
                go = min(go, .7 * k)
            while True:
                k1 = goal if go >= k - goal else k - go
                try:
                    s, A, en, e = self.newton(self.shift(s, v * (k1 - k)), k1)
                    break
                except RuntimeError as ex:
                    if "beyond" in str(ex) or go * abs(v).max() < 1e-6:
                        self.why = str(ex)
                        return s, k
                    go /= 2
            k, self.count, self.error = k1, self.count + 1, max(self.error, e)
        return s, k



class Crossing:
    """The wave map is advanced as far as the slices of constant K need it.  With `end` it runs to T = end and keeps no record"""

    def __init__(self, I, tol, per=12, h=2e-5, grid=4e-4, record=(1e-7, 24, 6e-4), say=print, end=None):
        self.tol, self.per, self.least, self.grid, self.say, self.t0, self.bad, self.far = tol, per, per, grid, say, time.time(), 0., (0., 0.)
        self.c, y, self.K0 = begin(I, per, h)
        self.y, *self.fixed = project(self.c, y)
        self.o = self.c.on(*Wave.points(*record))
        self.S = Flat(self.o)
        if end:
            self.keep = lambda y: None
        self.keep(self.y)
        self.slice, self.k = (0., np.zeros(self.o.n)), self.K0
        self.adapt()
        T = self.T()
        while np.ptp(T) > 1e-9:                                     # from the bent starting slice to T = const
            step = max(.12 * T.min(), 1e-6)
            goal = T + step * (np.logaddexp(0, 4 * (T.min() + step - T) / step) / 4 + 1e-3)
            self.go(np.full(len(T), T.max() * 1.001) if goal.min() > .98 * goal.max() else goal)
            T = self.T()
        while T.max() < (end or 1.2) - 1e-9:
            self.go(np.full(self.c.n, min(T.max() + min(max(.12 * T.max(), 1e-5), .02), end or 9.)))
            T = self.T()
        if not end:
            self.S.ready()

    def T(self):
        return self.c.geo(self.y[13], 2)[0]

    def keep(self, y):
        self.S.H.append(lagrange(self.o.x, *ghosts(self.c.x, y)))

    def adapt(self):
        """finer or coarser points, by the share of the shortest waves: `per` for each factor e at the pole, spacing h elsewhere"""
        for _ in range(10):
            c, i = self.c, self.c.x < .05
            z = c.ext(self.y[:8])
            e, m = abs(sum(F8[k] * z[:, k:k + c.n] for k in range(9))).max(0), abs(self.y[:8]).max(0)
            e, f, w, h, per = (e[i] / m[i].max()).max(), (e[~i] / m[~i].max()).max(), 1 / abs(self.y[:8, c.x < .1]).max(), c.h, self.per
            if f > self.tol and h > 4e-6:
                h /= 1.4
            elif f < self.tol / 30 and h < self.grid / 1.39:
                h *= 1.4
            if e > self.tol and per < 80:
                per *= 1.3
            elif e < self.tol / 100 and per > self.least * 1.29:
                per /= 1.3
            if (h, per) == (c.h, self.per) and 1e-6 * w < c.delta < 1e-3 * w:
                break
            self.c, self.per = c.on(*Wave.points(1e-4 * w, per, h)), per
            self.c.h, self.c.delta, self.y = h, 1e-4 * w, lagrange(self.c.x, *ghosts(c.x, self.y))
        return max(e, f)

    def go(self, goal):
        self.y = self.c.advance(self.y, goal, np.minimum(2e-3, .05 * self.T()) if self.c.end else 2e-3, self.keep)
        e, T, q = self.adapt(), self.T(), self.c.constraints(self.y)
        nu = (self.y[12] - self.y[10]).max()
        self.bad, self.far = max(self.bad, np.median(q)), max(self.far, (nu, T.max()))
        self.say("    T to %.4f..%.4f; %d points, h %.0e, %.0f per e, %d steps; largest nu %.2f; short waves %.0e, constraints %.0e, median %.0e; %.0f s" % (
            T.min() + np.pi - self.c.end, T.max() + np.pi - self.c.end, self.c.n, self.c.h, self.per, self.c.steps, nu, e, q.max(), np.median(q), time.time() - self.t0))

    def reach(self, want):
        """the slice K = want: t at the pole, the rest of t, the fields, T, and the cone at its pole"""
        S = self.S
        while True:
            if self.c.end and self.o.geo(self.slice[0] + self.slice[1], 2)[0].min() > 2.5:
                self.c.turn()
                self.o.turn()
                self.y[13] -= np.pi
                self.slice = self.slice[0] - np.pi, self.slice[1]
                for h in S.H:
                    h[13] -= np.pi
                S.ready()
            self.slice, self.k = S.march(self.slice, self.k, want)
            t, u = self.slice
            tau = t + u
            if self.k == want:
                f, (T, y, W) = S.at(tau)[0], self.o.geo(tau, 2)[:3]
                return t, u, f, T + np.pi - self.o.end, (f[12] - np.log(W / self.o.x))[40]
            need("beyond" in S.why, "the slices of constant K: " + S.why)
            t = lagrange(self.c.x, *ghosts(self.o.x, np.vstack([tau] * 11)))[10]
            a, b = self.T(), self.c.end - .55 * (self.c.end - self.c.geo(t, 2)[0])
            d = .02 * (self.c.end - a)
            old = (S.t < tau.min()).all(1).sum() - 12   # no longer needed
            S.H = S.H[max(0, old):]
            self.go(a + d * (1e-2 + np.logaddexp(0, (b - a) / d)))
            S.ready()


def enter(c, f, t0, u, k, I, turns=200):
    """Puts the slice t = t0 + u(x) with the fields f into the solver I, on points where that solver wants them"""
    g = I.g
    xs, fs = ghosts(c.x, np.vstack([f[:13], t0 + u[None]]))
    dt, xi = c.slope(u, 0.), (np.arange(g.n)[::-1] + .5) * g.h
    ys, dts = np.concatenate([-c.x[7::-1], c.x, np.pi - c.x[:-9:-1]]), np.concatenate([-dt[7::-1], dt, -dt[:-9:-1]])
    I.phi, I.v, x = -np.arcsin(2 * I.rate * k) / (2 * I.rate), np.zeros(g.n), getattr(I, "xmap", None)
    if x is None:                                                   # even in ln x, except where the metric is still that of the pole
        a = np.arcsinh(np.pi / 2 / c.x[(abs(f[10] - f[10, 0]) > 1).argmax()])
        x = np.pi / 2 * np.sinh(a * xi * 2 / np.pi) / np.sinh(a)
        e = pad(x - xi, -1, -1)
        for _ in range(200):
            e = pad(np.convolve(e, [.25, .5, .25], "same")[B:-B], -1, -1)
        x = xi + e[B:-B]

    def put(x):
        q, tx, dxi = lagrange(x, xs, fs), lagrange(x, ys, dts), 1 - g.raw(x - xi, -1, -1)
        be, el, en = np.arctanh(tx), np.exp(q[10]), np.exp(q[12] - q[10])
        T, y, W, Lp, Lm = c.on(x, x).geo(q[13], 2)[:5]
        ep, em = np.exp(be) / 2, np.exp(-be) / 2
        a2, eta, mu = el * el, W * W / el**2, W * en / np.cosh(be) * dxi / g.J1
        X = np.log(eta / g.q)

        def n(i):                                                   # along the normal, and d/dc along the slice
            return ep * q[i] + em * q[i + 1]

        def a(i):
            return -dxi / g.J1 * ((1 + tx) * q[i] - (1 - tx) * q[i + 1]) / 2
        S, Pz, A = n(2) / W / en * np.exp(X) / 2, mu * el * n(4) / en / a2, q[11] / g.q
        z = g.q * (mu * S + 2 * Pz * A + 3 * I.J)
        I.y = np.zeros((17, g.n))
        I.y[:11] = (q[10], X, n(0) / en - k / 3, (ep * Lp + em * Lm - n(0)) / en - k / 3, mu, Pz, a2 / W * a(2), A, -(g.Jp @ z) / g.q**2, el * a(4), mu * W / el * n(6) / en / eta)
        bump = np.exp(-((np.arange(g.n)[::-1] + .5) / I.tip)**2)     # smooth poles, as in the solver
        I.y[1] += (g.at[1] @ (np.log(mu) - q[10] - I.y[1])) * bump
        I.off = (g.at[1] @ (I.y[2] + 2 * I.y[3])) / abs(g.at[1] @ I.y[2])      # 0 at a smooth pole
        I.y[3] -= (g.at[1] @ (I.y[2] + 2 * I.y[3])) / 2 * bump
    put(x)
    up = xi[::-1]
    us = np.concatenate([-up[7::-1], up, np.pi - up[:-9:-1]])
    for turn in range(turns):
        N, s2, tw, en, ep, bn, bp, a2, eta, dt = I.lapse(I.old(I.y), I.phi)
        I.drift(N, s2 + en + ep + bn + bp, dt)                       # what the solver wants, and what it has
        r = np.where(I.keep <= 0, 5., np.clip(I.want / np.where(I.keep <= 0, 1., I.keep), .2, 5.))
        r = g.solve(I.width**2 * g.je, g.J1, g.J1 * r)
        lo, hi = g.ends(r, 1)
        z = hi * np.pi / 2 / (hi[0] + lo[0]) - xi                    # new label - old label
        move = abs(z).max() / g.h
        z *= min(.5, 8 * g.h / abs(z).max())
        a, zs = xi.copy(), np.array([np.concatenate([-v[7::-1], v, -v[:-9:-1]]) for v in ((x - xi)[::-1], z[::-1])])
        for _ in range(6):                                          # the old label of the new points
            a = xi - lagrange(a, us, zs)[1]
        x = a + lagrange(a, us, zs)[0]
        e = pad(x - xi, -1, -1)
        x = x + sum(FILTER[k] * e[k + B - 5:k + B - 5 + g.n] for k in range(11))
        put(x)
        if move < .05:
            break
    I.xmap = x
    return I


def pole(I):
    """At the pole: the parts of Ric3 along z and round the axis, over the length of Ric3 there"""
    g, De, Do, (la, X, sn, sp, mu, Pz, w, h, S, G, pp) = I.g, I.g.De, I.g.Do, I.old(I.y)
    N, s2, tw, en, ep, bn, bp, a2, eta, dt = I.lapse(I.old(I.y), I.phi)
    dla, deta, cen = De @ la, np.exp(X) * (g.q * (De @ X) - 2 * g.x), eta**2 * w**2 / (2 * mu**2)
    ddt = a2 * (deta + 2 * eta * dla)
    R = -(Do @ ddt - ddt * (De @ mu) / mu - a2 * dla * deta) / mu**2 - cen
    n, p = Do @ (-2 * dt * dla / mu) / (2 * mu) - cen, Do @ (-a2 * deta / mu) / (2 * mu) + cen
    n, p, R = (g.at[1] @ v for v in (n, p, R))
    return np.array([n, p]) / np.sqrt(n * n + p * p + (R - n - p)**2)


def follow(job, say=None):
    """The whole way.  job: Q, a, E_c, points of the old solver before the bridge, for slices in it and after it, tolerance and spacing
    of the wave map"""
    Q, a, Ec, before, inside, after, tol, grid = job
    say, t0, rows, seen = say or (lambda t: None), time.time(), {}, {}
    I = Third(before, Q, a, Ec)

    def K(d):
        return -np.sin(2 * np.pi * d) / (2 * I.rate)

    def row(I, d, top=0., bad=None, low=np.inf):
        m = I.measure()
        v = np.array([m[k] for k in NAMES])
        rows[d] = dict(here=v, top=np.maximum(top, v), bad=I.errors() if bad is None else bad, low=min(low, m["area"]), area=m["area"], C=m["C"], dQ=m["flux"], rates=I.rates()[:, -1], pole=pole(I))
        say("%+.0e %s cross-section/4pi %.6g, C %.8g, errors %.0e %.0e; %.0f s" % (d, " ".join("%.5g" % x for x in v), m["area"] / 4 / np.pi, m["C"], *rows[d]["bad"][:2], time.time() - t0))

    def to(I, d):
        top, bad, low, angle = np.zeros(5), np.zeros(5), np.inf, d * np.pi / I.rate
        while I.phi < angle:
            quiet.Interior.step(I, angle, .9)
            if I.i % 3 == 0 or I.phi >= angle:
                m = I.measure()
                top, low = np.maximum(top, [m[k] for k in NAMES]), min(low, m["area"])
                if d > 0:
                    bad = np.maximum(bad, I.errors())
        row(I, d, top, bad, low)

    def see(I, d):
        t, u, f, T, cone = X.reach(K(d))
        row(enter(X.o, f, t, u, K(d), I), d)
        seen[d] = T[0], T[-1], cone, I.off
        say("      T %.5f..%.5f, cone %.0e, the rates at the pole miss their condition by %.0e, Newton %.0e" % (seen[d] + (X.S.error,)))
        return T[[0, -1]]
    with np.errstate(all="raise", under="ignore"):
        for d in (-1., -.1, -.01, -.001, -START):
            to(I, d)
    X = Crossing(I, tol, grid=grid, say=say)
    J, last, k = Third(inside, Q, a, Ec), None, int(round(-np.log10(START))) + 1
    J.width = .0245                                                 # near phase 2 lengths on a slice differ by powers of ten
    while True:                                                     # until the slices no longer move
        T = see(J, -10.**-k)
        if last is not None and abs(T - last).max() < 1e-4 and k > 8:
            break
        last, k = T, k + 1
    see(J, 0.)
    for i in range(k, LAST - 1, -1):
        see(J, 10.**-i)
    d = 10.**-LAST
    I = Third(after, Q, a, Ec)
    see(I, d)                                                       # the old solver takes over
    info = dict(end=d, seen=seen, factor=X.fixed[0], median=X.bad, nu=X.far[0], slices=X.S.count, newton=X.S.error, bridge=max(r["bad"][:2].max() for e, r in rows.items() if -START < e <= d))
    I.i, I.pace, I.tip, X = 0, 0., 0., None                         # both would put short waves into the innermost points
    with np.errstate(all="raise", under="ignore"):
        for e in AFTER:
            if e <= d * 1.01:
                continue
            to(I, e)
            if e == .4:
                I.y[11:], mark = 0, (I.g.at @ I.y[0], I.g.at[0] @ I.y[1] / 2)
            elif e == .5:
                I.y[14:] = I.below(), I.y[2], I.y[3]
            elif e == .6:
                grow, (share, sn, sp) = I.y[[13, 12, 11]], I.y[14:]
                off, part = abs(grow - TIME * np.array([-sn - sp, sp, sn]) / np.sqrt(Ec)).max(0), -np.diff(np.concatenate([[1.], (share[1:] + share[:-1]) / 2, [0.]]))
                rows[e].update(growth=np.exp(grow[:, -1]), off=off.max(), fits=part[off < .02].sum(),
                               metric=max(abs(I.g.at @ (I.y[0] - I.y[11]) - mark[0]).max(), abs(I.g.at[0] @ (I.y[1] / 2 - I.y[12]) - mark[1])))
    return rows, info


def judge(c, fine, coarse):
    """(counts, numbers, verdicts, difference of the runs, largest errors from 2.4 to 2.6, largest error in the bridge)"""
    out = []
    for rows, info in (fine, coarse):
        x = numbers(c, rows)
        x["L"] = np.array([rows[.5]["here"][1] / rows[.1]["here"][1]])
        out.append(x)
    x, y = out
    gap = max((abs(x[k] - y[k]) / np.maximum(np.maximum(abs(x[k]), abs(y[k])), 1e-300)).max() for k in x)
    bad = np.max([r["bad"] for rows, info in (fine, coarse) for d, r in rows.items() if .3 < d < .7], 0)[:2]
    bridge = max(info["bridge"] for rows, info in (fine, coarse))
    return gap < .05 and bad.max() < .05 and bridge < .05, x, dict(passes(x), L=abs(x["L"][0] / LAW - 1) < .02), gap, bad, bridge


def show(job, r):
    rows, info = r
    print("%s: %d points before the bridge, %d on slices in it, %d after it; tolerance %.0e" % ((job[:3],) + job[3:7]))
    T = info["seen"][0.]
    print("    wave map: median error of the null constraints %.0e, largest nu %.1f; factor on the starting slice %.1e" % (info["median"], info["nu"], info["factor"]))
    print("    phase 2 at T = %.5f (pole), %.5f (equator); %d slices, Newton to %.0e; largest cone %.0e; hand-over at 2 + %.0e; charge conserved to %.0e before it and %.0e after it" % (T[0], T[1], info["slices"], info["newton"], max(abs(v[2]) for v in info["seen"].values()), info["end"],
        max(v["dQ"] for d, v in rows.items() if d < info["end"]), max(v["dQ"] for d, v in rows.items() if d >= info["end"])))
    print("    there: sigma^2 %.4g, |Ric3| %.4g, light %.4g, magnetic %.4g, twist share %.4g, cross-section/4pi %.5g; Ric3 at the pole %.3f, %.3f" % (*rows[0.]["here"], rows[0.]["area"] / 4 / np.pi, *rows[0.]["pole"]))


def report(r):
    counts, x, ok, gap, bad, bridge = r
    for k in x:
        print("    %s %s  %s" % (k, "pass" if ok[k] else "FAIL", " ".join("%.6g" % v for v in x[k])))
    print("    %s: the runs differ by %.1e; largest errors: bridge %.0e, energy %.0e and momentum %.0e from 2.4 to 2.6" % ("counts" if counts else "DOES NOT COUNT", gap, bridge, *bad), flush=True)


def coefficients():
    """The order conditions of the two parts of the scheme and their coupling, up to fourth order"""
    off = max(abs(A.sum(1) - CW).max() for A in (AE, AI))
    for A in (AE, AI):
        for v in (BW.sum() - 1, BW @ CW - 1 / 2, BW @ CW**2 - 1 / 3, BW @ A @ CW - 1 / 6, BW @ CW**3 - 1 / 4, BW * CW @ A @ CW - 1 / 8, BW @ A @ CW**2 - 1 / 12, BW @ AE @ A @ CW - 1 / 24, BW @ AI @ A @ CW - 1 / 24):
            off = max(off, abs(v))
    print("time stepping: the conditions for fourth order hold to %.0e" % off)
    need(off < 1e-11, "the coefficients of the time stepping")


def linear():
    """The implicit matrices against differences of the equations themselves, and the terms of the equations against products of the potentials"""
    rng = np.random.default_rng(1)
    x, J = Wave.points(.01, 6, .05)
    s = Wave(1., np.zeros((9, 64)), x, J)
    u = np.array([np.cos(2 * k * x + k) for k in range(8)]) * rng.normal(size=(8, 1))
    A = np.full(s.n, 1.)
    fr = s.frame(np.full(s.n, 1.), 0., A, 0 * x, A + .3, 0 * x)
    m, h, e = s.n - s.n % 4 - 8, .01, 1e-6
    M = s.matrix(8, h, fr, s.jacobian(u[:, :m], fr[2][:m], fr[3][:m]), m)
    d = np.zeros_like(u)
    d[:, :m - 8] = rng.normal(size=(8, m - 8))
    r = (d - h * (s.rate(u + e * d, fr, 0, s.n) - s.rate(u - e * d, fr, 0, s.n)) / (2 * e))[:, :m]
    off = abs(M.solve(r.T.ravel()).reshape(m, 8).T - d[:, :m]).max()
    print("the implicit matrix against the equations: off by %.0e" % off)
    need(off < 1e-6, "the implicit matrix")


def rule():
    """L and the counting rule on invented runs with known answers"""
    c = .9, .1, 100.

    def run(change=None, bridge=0.):
        rows = {d: dict(here=np.array([.01, .01, .01, .01, .001]), top=np.array([.01] * 5), bad=np.zeros(5), low=50., area=60., rates=K0.copy()) for d in [-1., -.1, 0.] + AFTER}
        for d, v in ((.4, 90.), (.5, 100.), (.6, 90.)):
            rows[d]["here"][0] = rows[d]["top"][0] = v
        rows[-.1]["area"], rows[.5]["here"][1] = 40., .0064
        rows[.6].update(growth=np.exp(TIME * K0), fits=1.)
        if change:
            d, key, i, v = change
            rows[d][key][i] = v
        return rows, dict(bridge=bridge)
    good, tests = run(), ((None, 0., True, ""), ((.5, "here", 1, .0066), 0., True, "L"), ((.5, "here", 1, .0062), 0., True, "L"), ((.5, "here", 1, .00651), 0., True, ""), ((.5, "rates", 0, .42), 0., True, "T2"))
    for change, bridge, counts, fails in tests:
        r = judge(c, run(change, bridge), run(change, bridge))
        need(r[0] == counts and "".join(k for k, v in r[2].items() if not v) == fails, "the rule: %s" % (change,))
    for pair in ((good, run((.5, "here", 1, .0060))), (good, run(None, .06)), (run(None, .06), good), (good, run((.4, "bad", 0, .06))), (good, run((.6, "bad", 1, .06)))):
        need(not judge(c, *pair)[0], "the rule: a case that does not count")
    need(judge(c, good, run(None, .04))[0] and judge(c, good, run((.2, "bad", 0, .9)))[0], "the rule: a case that counts all the same")
    print("L and the counting rule give the known answers on invented runs")


def full():
    """The registered runs"""
    jobs = [c + p for c in CASES[::-1] for p in FINE]
    with Pool(4) as pool:
        runs = pool.map(follow, jobs, chunksize=1)
    for i, c in enumerate(CASES[::-1]):
        a, b = runs[2 * i:2 * i + 2]
        for j in (0, 1):
            show(jobs[2 * i + j], runs[2 * i + j])
        r = judge(c, b, a)
        report(r)
        x, y = judge(c, b, b)[1], judge(c, a, a)[1]
        apart = {k: (abs(x[k] - y[k]) / np.maximum(abs(x[k]), 1e-300)) for k in x}
        need(all(r[2].values()) and all(judge(c, a, a)[2].values()), "%s: T1 to T7 and L in both runs" % (c,))
        need(r[0] == (c == CASES[0]), "%s: only (0.9, 0.1, 30) counts" % (c,))
        light = apart["T5"][2]
        apart["T5"] = apart["T5"][:2]
        print("    the runs differ by %.1e in the largest light, and by at most %.1e in all other numbers" % (light, max(v.max() for v in apart.values())))
        need(max(v.max() for v in apart.values()) < .01, "%s: all numbers but the light" % (c,))


def far(case):
    """How far away phase 2 is on slices of constant K: K there is of the order of e^-nu"""
    c, end = case
    I = Third(800, *c)
    with np.errstate(all="raise", under="ignore"):
        while I.phi < -START * np.pi / I.rate:
            quiet.Interior.step(I, -START * np.pi / I.rate, .9)
    X = Crossing(I, 1e-6, grid=6e-4, end=end, say=lambda t: None)
    print("%s: largest nu %.1f at T = %.2f (followed to %.2f), so phase 2 is about 1e%.0f away; median error of the null constraints %.0e" % (c, *X.far, end, -X.far[0] / np.log(10), X.bad), flush=True)
    return X.far[0]


def distances():
    with Pool(4) as pool:
        nu = pool.map(far, FAR, chunksize=1)
    for (c, end), v, w in zip(FAR, nu, NU):
        need(abs(v / w - 1) < .02, "%s: the largest nu" % (c,))


FAR, NU = [((.9, .1, 30.), 2.6), ((.9, .1, 100.), 2.6), ((.5, .5, 30.), 2.6), ((.5, .5, 100.), 2.6)], [36.8, 66.1, 502., 620.6]
CASES = [(.9, .1, 30.), (.9, .1, 100.)]
CLOSE = dict(T1=1e-5, T2=1e-4, T3=1e-4, T4=.01, T5=.02, T6=.005, T7=1e-9, L=.01)
FINE = [(800, 800, 800, 1e-8, 4e-4), (1120, 1120, 1120, 1e-9, 4e-4)]


def fast():
    """(0.9, 0.1, 30) with few points against the direct run of verify_third_bounce.py, which goes through phase 2 without a bridge"""
    c = CASES[0]
    job = c + (400, 400, 560, 1e-6, 6e-4)
    r = rows, info = follow(job, print if "loud" in sys.argv else None)
    show(job, r)
    x = judge(c, r, r)
    report(x)
    need(x[0] and all(x[2].values()), "T1 to T7 and L")
    need(info["median"] < 1e-6 and info["bridge"] < .02, "the constraints, which nothing imposes")
    need(max(v["dQ"] for v in rows.values()) < 1e-3, "the charge, which nothing imposes either")
    need(max(abs(v[2]) for v in info["seen"].values()) < 1e-5 and max(abs(v[3]) for v in info["seen"].values()) < 1e-4, "a smooth pole: no cone, and equal shear across the axis")
    need(abs(info["factor"]) < 1e-5 and abs(np.array(info["seen"][0.][:2]) / [2.15629, 2.14379] - 1).max() < 1e-4, "the place of phase 2 as in the registered runs")
    off = {k: (abs(x[1][k] - v) / abs(np.array(v))).max() for k, v in dict(RECORD, L=[.6403]).items()}
    print("    off from the direct run by", ", ".join("%s %.0e" % v for v in off.items()))
    need(all(v < CLOSE[k] for k, v in off.items()), "T1 to T7 and L against the direct run")
    for d, v in CROSSING.items():
        e = (abs(np.append(rows[d]["here"], rows[d]["area"]) - v) / np.array(v)).max()
        print("    the slice at phase 2 %+.0e is off from the direct run by %.1e" % (d, e))
        need(e < .02, "the slices against the direct run")


def main():
    began = time.time()
    coefficients()
    linear()
    rule()
    for name, run in dict(full=full, distances=distances).items():
        if name in sys.argv[1:]:
            run()
            break
    else:
        fast()
    print("PASS (%.0f s)" % (time.time() - began))


if __name__ == "__main__":
    main()
