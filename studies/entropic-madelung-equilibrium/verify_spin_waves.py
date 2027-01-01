#!/usr/bin/env python3
"""Checks for CLOCK_WALL.md section 7: waves inside the spinning, five-dimensional clock-wall interior.

Slices: dz x squashed 3-sphere, orthonormal frame E_z = (d_z - w x3)/a, E_1,2 = (2/r) x1,2, E_3 = (2/b) x3 with
[x1, x2] = x3 (cyclic). Waves carry a spin-j representation of the x's and a wave number k along z.

Run:  python3 -I -B verify_spin_waves.py      (numpy, a few seconds)
"""
from math import exp, log, sin, sqrt
from multiprocessing import Pool

import numpy as np

R4 = range(4)


def need(ok, what):
    if not ok:
        raise RuntimeError("FAILED: " + what)                        # not SystemExit: that would hang a worker pool


# ---------------------------------------------------------------- geometry of a slice
def structure(a, r, b, w):
    c = np.zeros((4, 4, 4))                                          # [E_i, E_j] = c[i, j, k] E_k
    for i, j, k, v in ((1, 2, 3, 2 * b / r**2), (2, 3, 1, 2 / b), (3, 1, 2, 2 / b), (0, 1, 2, -w / a), (0, 2, 1, w / a)):
        c[i, j, k] += v
        c[j, i, k] -= v
    return c


def connection(c):                                                   # D_i E_j = G[i, j, k] E_k
    return (c - np.einsum("jki->ijk", c) + np.einsum("kij->ijk", c)) / 2


def riemann(c):
    G = connection(c)
    return np.einsum("jkq,iql->ijkl", G, G) - np.einsum("ikq,jql->ijkl", G, G) - np.einsum("ijq,qkl->ijkl", c, G)


def derivatives(a, r, b, w, k, j2):
    """E_i acting on the spin-j functions, j = j2/2."""
    m = np.arange(j2, -j2 - 1, -2) / 2
    up = np.diag(np.sqrt(j2 / 2 * (j2 / 2 + 1) - m[1:] * (m[1:] + 1)), 1)
    x = [-0.5j * (up + up.T), -0.5 * (up - up.T), -1j * np.diag(m)]
    E = [(1j * k * np.eye(len(m)) - w * x[2]) / a, 2 / r * x[0], 2 / r * x[1], 2 / b * x[2]]
    c = structure(a, r, b, w)
    for i in R4:
        for j in R4:
            need(np.allclose(E[i] @ E[j] - E[j] @ E[i], sum(c[i, j, q] * E[q] for q in R4)), "frame algebra")
    return E, connection(c), m


def shape_part(Sigma, E, G):
    """s^2(u) = |part of u Sigma that is not a trace-free D_(i N_j)|^2 and the Laplacian, on each scalar u."""
    n = len(E[0])
    C = np.zeros((4, 4, n, 4, n), complex)
    for i in R4:
        for j in R4:
            for p, q in ((i, j), (j, i)):
                C[i, j, :, q, :] += E[p] / 2
                for l in R4:
                    C[i, j, :, l, :] -= G[p, q, l] * np.eye(n) / 2
    tr = np.einsum("iinlm->nlm", C) / 4
    for i in R4:
        C[i, i] -= tr
    C, S = C.reshape(16 * n, 4 * n), np.kron(Sigma.reshape(16, 1), np.eye(n))
    P = S - C @ np.linalg.lstsq(C, S, rcond=1e-10)[0]
    s2, lam = (P.conj().T @ P).real, -sum(e @ e for e in E).real
    need(abs(s2 - np.diag(np.diag(s2))).max() < 1e-8 * (1 + abs(s2).max()), "scalars of different charge do not mix")
    return np.diag(s2), np.diag(lam)


def clock_rate(en, total):
    """dphi/dt = E/3 + S^2, with S^2 the total shear, frame dragging included."""
    return en / 3 + total


def inverse_kinetic(state, k, j2):
    """1 - s^2 (10 L - 8 S^2)/(3 L^2), L = lambda + E/3 + S^2: the one eigenvalue that can differ from 1."""
    a, r, b, ha, hr, hb, J, en = state
    Sigma = np.diag([ha, hr, hr, hb]) - (ha + 2 * hr + hb) / 4 * np.eye(4)
    Sigma[0, 3] = Sigma[3, 0] = J / (r * b) ** 2
    total = (Sigma**2).sum()
    E, G, _ = derivatives(a, r, b, 0.0, k, j2)
    s2, lam = shape_part(Sigma, E, G)
    big = lam + clock_rate(en, total)
    return (1 - s2 * (10 * big - 8 * total) / (3 * big**2)).min()


# ---------------------------------------------------------------- checks
def check_curvature_expansion():
    """sqrt(h) R to second order in a trace-free wave X, h = exp(X): -|DX|^2/4 - R_ikjl X_ij X_kl/2 + |div X|^2/2."""
    rng, c = np.random.default_rng(1), structure(1.3, 1.1, 0.7, 0.4)
    G, Rm = connection(c), riemann(c)
    scalar = lambda cc: np.einsum("ijji->", riemann(cc))
    need(abs(scalar(c) - (8 / 1.1**2 - 2 * 0.7**2 / 1.1**4)) < 1e-12, "curvature of the slice")
    for _ in range(6):
        X = rng.normal(size=(4, 4))
        X = X + X.T
        X -= np.trace(X) / 4 * np.eye(4)
        val, vec = np.linalg.eigh(X)

        def curved(e):
            half, back = (vec * np.exp(e * val / 2)) @ vec.T, (vec * np.exp(-e * val / 2)) @ vec.T
            return scalar(np.einsum("ip,jq,pqk,kl->ijl", back, back, c, half))

        h = 1e-3
        exact = (-curved(2 * h) + 16 * curved(h) - 30 * curved(0) + 16 * curved(-h) - curved(-2 * h)) / (24 * h * h)
        DX = -np.einsum("kip,pj->kij", G, X) - np.einsum("kjp,ip->kij", G, X)
        div = np.einsum("kki->i", DX)
        need(abs(exact - (-(DX**2).sum() / 4 - np.einsum("ij,kl,ikjl", X, X, Rm) / 2 + (div**2).sum() / 2)) < 1e-6, "second-order curvature")
    print("  second-order curvature formula agrees with exactly deformed slices")


def frequency2(a, r, b, w, k, P):
    return ((k + P * w) / a) ** 2 + 4 * P * P / b**2 - 4 * P / r**2


def check_family():
    """The waves X = (e1 + i e2)^2 f with f of highest charge j: a single field, P = j + 2."""
    rng = np.random.default_rng(2)
    for j2 in range(5):
        for _ in range(4):
            a, r, b, w, k = *np.exp(rng.uniform(-0.6, 0.6, 3)), rng.normal(), rng.normal()
            E, G, m = derivatives(a, r, b, w, k, j2)
            e, f = np.array([0, 1, 1j, 0]) / sqrt(2), np.zeros(len(m), complex)
            f[0] = 1
            X = np.einsum("i,j,n->ijn", e, e, f)
            grad = lambda T: np.array([np.einsum("pq,ijq->ijp", E[q], T) for q in R4]) - np.einsum("kip,pjn->kijn", G, T) - np.einsum("kjp,ipn->kijn", G, T)
            DX = grad(X)
            need(abs(np.einsum("kkjn->jn", DX)).max() < 1e-12, "the wave is transverse")
            DD = sum(np.einsum("pq,ijq->ijp", E[q], DX[q]) for q in R4)
            DD -= np.einsum("kkp,pijn->ijn", G, DX) + np.einsum("kip,kpjn->ijn", G, DX) + np.einsum("kjp,kipn->ijn", G, DX)
            op = -DD + 2 * np.einsum("ikjl,kln->ijn", riemann(structure(a, r, b, w)), X)
            need(np.allclose(op, frequency2(a, r, b, w, k, j2 / 2 + 2) * X), "single wave equation with the stated frequency")
    need(abs(frequency2(1, 1, 1, 0, 0, 2) - 8) < 1e-12, "round sphere")
    print("  decoupled family: frequency^2 = (k + P w)^2/a^2 + 4 P^2/b^2 - 4 P/r^2, P = j + 2")


def black_hole(x, A):
    """Interior of the spinning black hole of general relativity, M = 1, at radius x."""
    grr, h2 = -(1 - 2 / x**2 + 2 * A * A / x**4), x * x + 2 * A * A / x**2
    q, slope = sqrt(grr), -4 / x**3 + 8 * A * A / x**5               # slope = d(grr)/dx
    hb = -q * (x - 2 * A * A / x**3) / h2
    ha = -q * (1 / x + slope / (2 * grr)) - hb
    hr = -q / x
    return x * q / sqrt(h2), x, sqrt(h2), ha, hr, hb, 4 * A, 0.75 * (ha + 2 * hr + hb) ** 2


def scan(seed):
    """(kind, samples, sign flips, smallest value) for random clock-wall states and for the ordinary black hole."""
    rng, low, flips, count = np.random.default_rng(seed), 9.0, 0, 0
    if seed < 3:
        for _ in range(900):
            b, (p, q) = exp(rng.uniform(-2, 1)), rng.normal(size=2) * exp(rng.uniform(-1, 2))
            J = exp(rng.uniform(-4, 1)) * b * b
            ha = (p - 2 * q) / 4
            hr, hb = ha + q, ha - p
            en = ha**2 + 2 * hr**2 + hb**2 + 2 * J**2 / b**4 - 8 + 2 * b * b
            j2 = int(rng.integers(0, 5))
            k = exp(rng.uniform(-2, 2)) if j2 == 0 or rng.random() < 0.5 else 0.0
            if en >= 0:
                v = inverse_kinetic((1.0, 1.0, b, ha, hr, hb, J, en), k, j2)
                low, flips, count = min(low, v), flips + (v < 0), count + 1
        return "clock", count, flips, low
    for A in (0.02, 0.1, 0.3, 0.5, 0.65):
        d = sqrt(1 - 2 * A * A)
        for x in np.linspace(sqrt(1 - d) * 1.001, sqrt(1 + d) * 0.999, 30):
            st = black_hole(x, A)
            total = st[3] ** 2 + 2 * st[4] ** 2 + st[5] ** 2 + 2 * st[6] ** 2 / (st[1] * st[2]) ** 4
            need(abs(total - (st[3] + 2 * st[4] + st[5]) ** 2 + 2 * st[2] ** 2 / x**4 - 8 / x**2) < 1e-6 * (1 + total), "it solves general relativity")
            trace = lambda z: (lambda q: q[3] + 2 * q[4] + q[5])(black_hole(z, A))
            h = 1e-5 * min(x - sqrt(1 - d), sqrt(1 + d) - x)         # phi = -K there, and dx/dt = -(proper rate) = r * hr
            rate = -(trace(x + h) - trace(x - h)) / (2 * h) * st[4] * x
            need(abs(rate / clock_rate(st[7], total - trace(x) ** 2 / 4) - 1) < 1e-5, "clock rate of the background")
            for j2, k in ((0, 0.5), (0, 2.0), (1, 0.0), (2, 0.0), (2, 0.5), (4, 0.0)):
                v = inverse_kinetic(st, k * st[0], j2)
                low, flips, count = min(low, v), flips + (v < 0), count + 1
    return "gr", count, flips, low


def report_scan(res):
    clock = [q for q in res if q[0] == "clock"]
    n, f, low = sum(q[1] for q in clock), sum(q[2] for q in clock), min(q[3] for q in clock)
    _, gn, gf, glow = [q for q in res if q[0] == "gr"][0]
    need(min(low, glow) >= -1 / 24 - 1e-9 and gf > 0, "never below -1/24, and the flip also occurs in general relativity")
    print(f"  one eigenvalue of the inverse kinetic matrix: clock wall {f} of {n} states slightly negative, lowest {low:.4f}")
    print(f"  ordinary spinning black hole:                 {gf} of {gn} states slightly negative, lowest {glow:.4f}; bound -1/24 = {-1 / 24:.4f}")


def through_bounce(task):
    J, Ec, P, k, T, fine = task
    A, c = J / 4, sqrt(3 / (4 * Ec))
    y2 = (2 + sqrt(4 - 6 * A * A)) / 3                               # the slice K = 0, as in verify_clock_spin.py
    r0, h0, q0 = sqrt(y2), sqrt(y2 + 2 * A * A / y2), sqrt(2 / y2 - 1 - 2 * A * A / y2**2)
    hr, hb = -q0 / r0, -q0 * (r0 - 2 * A * A / r0**3) / h0**2
    ha = -2 * hr - hb
    vol0, w0 = q0 * r0**3, sqrt(abs(frequency2(r0 * q0 / h0, r0, h0, 0, k, P)))
    y = [log(r0 * q0 / h0), log(r0), log(h0), ha - hb, hr - ha, 0.0, 0.0, 1.0, 0.0, 0.0, w0 * vol0]

    def F(y):
        a, r, b = exp(y[0]), exp(y[1]), exp(y[2])
        K = -(2 / 3) * Ec * c * sin(2 * c * y[5])
        p = (K - 2 * y[4] + y[3]) / 4
        q, s, W = p + y[4], p - y[3], 2 * J * J / (r * b) ** 4
        db, dr = -4 * b * b / r**4 + 4 * W, -16 / r**2 + 8 * b * b / r**4 + 4 * W
        sig = p * p + 2 * q * q + s * s - K * K / 4
        en, v, f2 = sig + W - 8 / r**2 + 2 * b * b / r**4, a * r * r * b, frequency2(a, r, b, y[6], k, P)
        rate = sqrt(sig + W) + 2 / r + b / r**2 + sqrt(Ec) * abs(sin(2 * c * y[5])) + sqrt(abs(f2)) + 0.05
        return [p, q, s, -K * y[3] - db / 2, -K * y[4] + dr / 4, en / 3 + sig + W, 4 * J * a / (r * r * b**3),
                y[9] / v, y[10] / v, -v * f2 * y[7], -v * f2 * y[8]], rate

    t, top = 0.0, 0.0
    add = lambda u, v, h: [p + h * q for p, q in zip(u, v)]
    while t < T:
        k1, rate = F(y)
        dt = min(fine / rate, T - t + 1e-13)
        k2 = F(add(y, k1, dt / 2))[0]
        k3 = F(add(y, k2, dt / 2))[0]
        k4 = F(add(y, k3, dt))[0]
        y = [u + dt / 6 * (p + 2 * q + 2 * s + v) for u, p, q, s, v in zip(y, k1, k2, k3, k4)]
        t += dt
        top = max(top, abs(y[7]), abs(y[8]))
    drift = abs((y[7] * y[10] - y[8] * y[9]) / (w0 * vol0) - 1)      # exactly conserved
    return (J, Ec, P, k), top, max(abs(y[7]), abs(y[8])), y[5] * c / np.pi, drift


def report_waves(res):
    print("     J     Ec    P    k   largest   at the end   phase/pi   error   drift")
    for lo, hi in zip(res[::2], res[1::2]):
        (J, Ec, P, k), top, end, ph, drift = hi
        err = max(abs(lo[1] / top - 1), abs(lo[2] - end) / top)
        print(f"  {J:5.2f} {Ec:6.0f} {P:4.1f} {k:4.1f} {top:9.2f} {end:12.3f} {ph:10.2f}   {err:.0e}   {drift:.0e}")
        need(ph > 0.9 and top < 5 and end < 0.5 and err < 1e-2 and drift < 1e-3, "waves cross the spinning bounce and fade")
    print("  the decoupled waves cross the bounce without doubling, then fade")


if __name__ == "__main__":
    check_curvature_expansion()
    check_family()
    waves = [(J, Ec, P, k, 2.0, f) for J, Ec in ((2.0, 30.0), (0.4, 1e3), (0.04, 1e3)) for P, k in ((2.0, 0.0), (2.5, 0.0), (4.0, 1.0)) for f in (0.1, 0.05)]
    with Pool(4) as pool:
        first, second = pool.map_async(scan, range(4), chunksize=1), pool.map_async(through_bounce, waves[::-1], chunksize=1)
        report_scan(first.get())
        report_waves(second.get()[::-1])
    print("PASS")
