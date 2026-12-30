"""Checks for CASCADE.md: how the velocity v = T d(ln alpha)/dT reverses after a bounce, while T is still tiny.

alpha is the length along z; the length round the axis is W/alpha, W = C sin T sin y (verify_bridge.py).
1. The slice at phase 3 - 1e-3 comes from the solver of verify_third_bounce.py, which goes through phase 2 directly.
2. The wave map of verify_bridge.py takes it on in T, with fixed points, once on a grid and once with twice the spacing.
3. At five places x the values of v that stay constant for a while are listed.  A value counts if both grids give it.
4. The rule: v -> 2 - v if v < 1/2, v -> 1 - v if v > 1/2.
Without arguments: (0.9, 0.1, 10), a few minutes.  With "full": the four registered cases, about half an hour on four cores.
"""
import os
import sys
import time
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_bridge import B, Third, Wave, ghosts, lagrange, need, quiet  # noqa: E402

class Early(Wave):
    """A Wave that starts at T << 1"""

    def near(self, T):
        return min(1e-4, .1 * T.max())


PLACES = [.03, .1, .3, 1., np.pi / 2]


def begin(I, per, h, delta=1e-7):
    """As in verify_bridge.py, but for T << 1: C cos(T +- y) = V -+ W is solved without differences of large numbers, and the slice is kept as a bent one"""
    g = I.g
    la, X, sn, sp, mu, Pz, w, v, S, G, pp = I.old(I.y)
    K, a2, eta, el = I.K(I.phi), np.exp(2 * la), g.q * np.exp(X), np.exp(la)
    W, V, xi = np.sqrt(a2 * eta), g.J @ ((sn + sp + 2 * K / 3) * mu), (np.arange(g.n) + .5) * g.h
    # C - (V + W) = C (1 - cos(T - y)) is tiny near the pole: it comes from an integral that starts at the pole, not from a difference
    P, f = (g.Jp @ ((sn + sp + 2 * K / 3) * mu) - W)[::-1], np.polynomial.Polynomial.fit    # its value at the pole is 0
    ex, q, i = np.concatenate([-xi[B - 1::-1], xi]), np.concatenate([(P + 2 * W[::-1])[B - 1::-1], P]), int(P.argmin()) + B
    peak = f(ex[i - 5:i + 6], q[i - 5:i + 6], 8)
    r = peak.deriv().roots()
    x0 = r[(abs(r.imag) < 1e-9) & (r.real > ex[i - 2]) & (r.real < ex[i + 2])].real[0]     # T = y
    C = (V + W)[::-1][i - B] + (P[i - B] - peak(x0))
    E = np.maximum(P - peak(x0), 0)
    al, be = 2 * np.arcsin(np.sqrt((E + 2 * W[::-1]) / (2 * C))), 2 * np.arcsin(np.sqrt(E / (2 * C))) * np.where(xi < x0, 1, -1)
    bad = abs(be) < .01 * al[0]                                      # close to T = y
    q, ex, j = np.concatenate([al[B + 1::-1], be]), np.concatenate([-xi[B + 1::-1], xi]), np.flatnonzero(bad) + B + 2
    if len(j):
        use = np.r_[max(j[0] - 6, 0):j[0], j[-1] + 1:j[-1] + 7]
        be = np.where(bad, f(ex[use], q[use], 9)(xi), be)
    T, y = (al + be) / 2, (al - be) / 2
    dy = 1 - g.raw((y - xi)[::-1], -1, -1)
    nu, along = np.log(mu / W * g.J1 / dy), -g.J1 / dy                # along = (d/dy) / (d/dc)
    en = np.exp(nu)
    pairs = ((en * (sn + K / 3), along * (g.De @ la)), (2 * en * W * S / np.exp(X), W / a2 * along * w), (en * el * Pz / mu, along * G / el),
             (en * el / W * eta * pp / mu, el / W * along * v), (0 * la, 0 * la))    # s follows in project
    Y = np.array([v for a, b in pairs for v in (a + b, a - b)] + [la, I.y[7] * g.q, nu + la])[:, ::-1]
    tp = -g.raw(T[::-1], 1, 1)[::-1] / dy[::-1]                      # dT/dy on the slice: from its normal to d_T, and to the scale of T and y
    Y[:10] /= np.array([1 + tp, 1 - tp] * 5)
    Y[12] -= np.log1p(-tp**2) / 2
    delta = min(delta, 1e-3 * T[0])
    s = Early(C, np.zeros((9, 64)), *Wave.points(delta, per, h))
    s.h, s.delta = h, delta
    return s, lagrange(s.x, *ghosts(y, np.vstack([Y, T[None]]))), K


def project(s, y):
    """The starting slice obeys the null constraints afterwards: s+- and nu are computed from them.  At T = y this needs one condition on the other
    fields, which is met by one factor on the change of lam along the normal.  Gives the data, factor - 1 and the largest change of nu"""
    y, geo, f = y.copy(), s.geo(y[13]), np.polynomial.Polynomial.fit
    v, W, L = geo[0] - geo[1], geo[2], geo[3:5]
    i = int(np.flatnonzero(v > 0)[-1]) + 1
    j, x0 = np.arange(i - 6, i + 6), s.x[i]
    r = f(s.x[j], v[j], 9)
    for _ in range(6):
        x0 -= r(x0) / r.deriv()(x0)
    tp = s.slope(y[13], min(1e-4, .1 * y[13, 0]))
    normal = ((1 + tp) * y[0] + (1 - tp) * y[1]) / 2

    def rest(e):                                                    # 2 s d ln W from the constraints
        z = y.copy()
        z[0], z[1] = y[0] + e * normal / (1 + tp), y[1] + e * normal / (1 - tp)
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
    q = lagrange((lo[:, None] + d[:, None] * (gx + 1) / 2).ravel(), *ghosts(s.x, np.vstack([z[:8], z[8] * (1 + tp), z[9] * (1 - tp), z[10]])))
    nu = np.cumsum((((q[8] - q[9]) / 2).reshape(-1, 4) * gw).sum(1) * d / 2)
    z[12] = nu - nu[0] + np.log(W[0] / s.x[0])                       # a smooth pole: nu + lam = ln(W/x)
    return z, b, abs(z[12] - y[12]).max()


def start(case, n=400):
    """the slice at 3 - 1e-3; the points stand still after 2.001, and nothing is corrected at the pole from there on"""
    I = Third(n, *case)
    with np.errstate(all="raise", under="ignore"):
        for d in (-.1, -.01, -1e-3, -1e-5, 0., 1e-5, 1e-3, .1, .5, .9, .99, .999):
            if d > 1e-3:
                I.pace, I.tip, I.v = 0., 0., I.v * 0
            while I.phi < d * np.pi / I.rate:
                quiet.Interior.step(I, d * np.pi / I.rate, .9)
    return I


def velocities(I, h, limit=1200., per=16):
    """T and v at the places, step by step, on points that do not change, until T is no longer tiny anywhere or the time is up"""
    c, y, _ = begin(I, per, h)
    y, factor, off = project(c, y)
    k, out, t0 = [abs(c.x - x).argmin() for x in PLACES], [], time.time()
    while True:
        T = c.geo(y[13], 2)[0]
        out.append((T[k], ((y[0] + y[1]) / 2 * T)[k]))
        if T.min() > .01 * PLACES[-1] or time.time() - t0 > limit:
            break
        step = max(.12 * T.min(), 1e-6 * min(1., 10 * T.max()))     # the bent slice becomes T = const
        goal = T + step * (np.logaddexp(0, 4 * (T.min() + step - T) / step) / 4 + 1e-3)
        if goal.min() > .98 * goal.max():
            goal = np.full(c.n, T.max() * (1.001 if np.ptp(T) > 1e-6 * T.max() else 1.12))
        with np.errstate(over="ignore", invalid="ignore"):          # late, among short waves, a step may fail; it is then halved
            y = c.advance(y, np.minimum(goal, 1.04 * T + 1e-13), np.minimum(2e-3, .05 * T), lambda y: None)
        if not np.isfinite(y).all():
            break
    return np.array(out).transpose(1, 0, 2), factor, off, c.n


def constant(T, v):
    """the values that stay: [(v, T)] for each place"""
    lists = []
    for x, t, q in zip(PLACES, T.T, v.T):
        s = abs(np.gradient(q, np.log(t)))
        good, vals, i = (s < .15) & (t < .01 * x), [], 0
        while i < len(q):
            if good[i]:
                k = i
                while k + 1 < len(q) and good[k + 1]:
                    k += 1
                m = i + s[i:k + 1].argmin()
                vals.append((q[m], t[m]))
                i = k
            i += 1
        lists.append(vals)
    return lists


def after(v):
    return 2 - v if v < .5 else 1 - v


def judge(fine, coarse):
    """pairs, pairs that obey the rule, pairs v -> -v, values, values on the chain that the first one fixes"""
    count = np.zeros(5, int)
    for f, g in zip(fine, coarse):
        ok, chain = [any(abs(v - w) <= .02 and .5 <= t / s <= 2 for w, s in g) for v, t in f], [f[0][0]] if f else []
        for i, (v, t) in enumerate(f):
            if i:
                chain.append(after(chain[-1]))
                if ok[i] and ok[i - 1]:
                    u = f[i - 1][0]
                    count[:3] += 1, abs(v - after(u)) <= .05, abs(v + u) <= .05
            count[3:] += ok[i], ok[i] and abs(v - chain[-1]) <= .05
    return count


def rule():
    """the counting on invented lists"""
    good = [[(-1.1, 1e-9), (3.1, 1e-8), (-2.1, 1e-7), (4.1, 1e-6)]]
    need(list(judge(good, good)) == [3, 3, 0, 4, 4], "the rule: a chain")
    bad = [[(-1.1, 1e-9), (1.1, 1e-8), (-1.1, 1e-7)]]
    need(list(judge(bad, bad)) == [2, 0, 2, 3, 1], "the rule: v to -v")
    need(list(judge(good, [good[0][:2]])) == [1, 1, 0, 2, 2], "the rule: values on one grid only")
    need(list(judge(good, [good[0][:1] + good[0][2:]])) == [1, 1, 0, 3, 3], "the rule: a value missing in between")
    need(list(judge(good, [[(v, 3 * t) for v, t in good[0]]])) == [0, 0, 0, 0, 0], "the rule: at another T")
    t = np.logspace(-9, -3, 400)
    v = -1. + 2 * (1 + np.tanh(3 * np.log(t / 1e-6)))               # -1, then 3
    c = constant(np.outer(t, np.ones(5)), np.outer(v, np.ones(5)))
    need(all(len(q) == 2 for q in c[1:]) and abs(np.array(c[1])[:, 0] - [-1, 3]).max() < .01 and all(s < .01 * PLACES[1] for _, s in c[1]), "the values that stay")


def one(job):
    case, h = job
    t0 = time.time()
    I = start(case)
    (T, v), factor, off, n = velocities(I, h)
    return constant(T, v), abs(factor), off, I.errors()[:2].max(), time.time() - t0, n


CASES = [(.9, .1, 10.), (.9, .05, 30.), (.8, .1, 30.), (.95, .1, 30.)]
FOUND = {CASES[0]: (12, 12, 0, 16, 16), CASES[1]: (17, 17, 0, 22, 22), CASES[2]: (18, 18, 0, 23, 23), CASES[3]: (20, 20, 0, 26, 25)}

EQUATOR = {CASES[0]: (-1.183, 3.193, -2.191, 4.188, -3.188), CASES[1]: (-1.040, 3.040, -2.040, 4.040, -3.039),
           CASES[2]: (-1.398, 3.398, -2.398, 4.396, -3.392), CASES[3]: (-1.065, 3.065, -2.065, 4.065, -3.065)}


def main():
    began = time.time()
    rule()
    cases = CASES if "full" in sys.argv else CASES[:1]
    with Pool(min(4, 2 * len(cases))) as pool:
        r = pool.map(one, [(c, h) for c in cases for h in (2e-4, 4e-4)], chunksize=1)
    total = np.zeros(5, int)
    for c, f, g in zip(cases, r[::2], r[1::2]):
        n = judge(f[0], g[0])
        total += n
        print("%s: starting slice with errors up to %.0e, its nu off by %.0e; %.0f s" % (c, f[3], f[2], f[4]))
        for x, q in zip(PLACES, f[0]):
            print("    x = %.2f:" % x, "  ".join("%.3f at %.0e" % a for a in q))
        print("    pairs %d, obey the rule %d, v to -v %d; values on both grids %d, on the chain %d" % tuple(n), flush=True)
        need(f[2] < .05 and f[1] < 1e-3, "nu from the null constraints agrees with the solver's")
        need(n[0] >= 10 and n[1] >= .9 * n[0] and n[2] == 0 and n[4] >= .9 * n[3], "the rule")
        need(f[5] > 1.4 * g[5], "a second grid that is coarser")
        need(abs(np.array(f[0][-1])[:5, 0] - EQUATOR[c]).max() < .005, "the values at the equator as in the registered runs")
        need(abs(n - np.array(FOUND[c])).max() <= 2, "the numbers of the registered runs")
    print("PASS (%.0f s)" % (time.time() - began))


if __name__ == "__main__":
    main()
