#!/usr/bin/env python3
"""Checks for ANGULAR_WAVES.md: a massless scalar field crossing the bounce, in thermal balance with the black hole.

Units G = c = 1 and black-hole mass 1. Phi = sum over k, l; Pi = r^2 dPhi/d eta with d eta = dt/a.
"""
import sys

import numpy as np


def need(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)
    print("ok ", what)


def horizon(M, Q, k, L, r, phase=.08, side=1):
    """Solution e^{-ikS}/r near the outer horizon, S = int dr/f. Returns Phi and (r-r+)(r-r-) dPhi/dr at r.

    Power series close to the horizon, where it has no cancellations, then RK4 in ln|r - r+|.
    side = -1 gives the inner horizon: r+ and r- trade places and d changes sign."""
    d = 2 * side * np.sqrt(M * M - Q * Q)
    rp = M + d / 2
    near = np.minimum(abs(r - rp), 2. / (k * (2 * rp / abs(d) + 1) + L.max() / abs(d)))
    P, D = series(M, Q, k, L, rp + np.sign(r - rp) * near, side)
    span = np.log(abs(r - rp) / near)
    low = min(abs(d), abs(d + r - rp))
    N = int(np.ceil(((k * max(rp, r)**2 / low + np.sqrt(L * abs(r - rp) / low)) * span).max() / phase + 40 * span.max()))
    if span.max() < 1e-12:
        return P, D
    h = span / N

    def F(j, P, D):
        x = np.sign(r - rp) * near * np.exp(j * h)
        return D / (x + d), (x * L - k**2 * (rp + x)**4 / (x + d)) * P
    for j in range(N):
        a1, b1 = F(j, P, D)
        a2, b2 = F(j + .5, P + h / 2 * a1, D + h / 2 * b1)
        a3, b3 = F(j + .5, P + h / 2 * a2, D + h / 2 * b2)
        a4, b4 = F(j + 1, P + h * a3, D + h * b3)
        P, D = P + h / 6 * (a1 + 2 * a2 + 2 * a3 + a4), D + h / 6 * (b1 + 2 * b2 + 2 * b3 + b4)
    return P, D


def series(M, Q, k, L, r, side=1):
    d = 2 * side * np.sqrt(M * M - Q * Q)
    rp = M + d / 2
    rm, x = rp - d, r - rp
    kp, km = d / (2 * rp**2), d / (2 * rm**2)
    sg = -1j * k / (2 * kp)
    c = [np.ones(np.broadcast(k, L).shape, complex)]
    get = lambda j: c[j] if j >= 0 else 0.
    phi, der = c[0] * 1., c[0] * sg
    for j in range(1, 50):
        s1, s2 = sg + j - 1, sg + j - 2
        rhs = (2 * d * s1**2 + d * s1 - L * d + 4 * k**2 * rp**3) * get(j - 1) + (s2**2 + s2 - L + 6 * k**2 * rp**2) * get(j - 2)
        rhs = rhs + k**2 * (4 * rp * get(j - 3) + get(j - 4))
        c.append(-rhs / (d * d * ((sg + j)**2 - sg**2)))
        phi = phi + c[j] * x**j
        der = der + (sg + j) * c[j] * x**j
    norm = np.exp(-1j * k * (rp - np.log(abs(d)) / (2 * km)) + sg * np.log(abs(x))) / rp
    return norm * phi, norm * (x + d) * der


def smooth(M, Q, k, L, r):
    """Same as `horizon` between the horizons, for k much larger than the surface gravity: second-order WKB."""
    rp = M + np.sqrt(M * M - Q * Q)
    powers = lambda c, u: sum(v * u**j for j, v in enumerate(c))
    g = np.array([-1., 2 * M, -Q * Q])                       # g = -f in powers of 1/r
    dr = lambda c: np.concatenate([[0.], -np.arange(len(c)) * c])
    d_eta = lambda c: -np.convolve(g, dr(c))                 # d/d eta = f d/dr = -g d/dr
    V0, V1 = np.convolve(g, [0., 0., 1.]), -np.convolve(np.convolve(g, dr(g)), [0., 1.])
    c0, c1 = [V0, d_eta(V0), d_eta(d_eta(V0))], [V1, d_eta(V1), d_eta(d_eta(V1))]
    c0 += [d_eta(c0[2])]
    c1 += [d_eta(c1[2])]

    def W(r):
        u = 1 / r
        w2, p1, p2, p3 = [(k**2 if j == 0 else 0.) + L * powers(c0[j], u) + powers(c1[j], u) for j in range(4)]
        w = np.sqrt(w2)
        w_ = p1 / (2 * w)
        w__ = p2 / (2 * w) - p1**2 / (4 * w**3)
        w3 = p3 / (2 * w) - 3 * p1 * p2 / (4 * w**3) + 3 * p1**3 / (8 * w**5)
        return w - w__ / (4 * w**2) + 3 * w_**2 / (8 * w**3), w_ - w3 / (4 * w**2) + w_ * w__ * (1 / (2 * w**3) + 3 / (4 * w**3)) - 9 * w_**3 / (8 * w**4)
    x, wt = np.polynomial.legendre.leggauss(40)
    f = lambda r: 1 - 2 * M / r + Q * Q / r**2
    rm = 2 * M - rp
    tail = sum(v * (W(q)[0] - k) / f(q) for q, v in zip(r + (rp - r) * (x + 1) / 2, wt * (rp - r) / 2))
    S = r + (rp**2 * np.log(rp - r) - rm**2 * np.log(r - rm)) / (rp - rm)
    w, w_ = W(r)
    P = np.sqrt(k / w) / r * np.exp(-1j * (k * S - tail))
    return P, r * r * P * (-1j * w - w_ / (2 * w) + f(r) * -1 / r)


def reflection(Q, k, L, N=6000, reach=60.):
    """Amplitude rho for reflection of waves that leave the past horizon, and the flux error."""
    d = 2 * np.sqrt(1 - Q * Q)
    rp = 1 + d / 2
    r1 = rp + .4 * d
    P, D = horizon(1., Q, k, L, r1)
    far = (reach + 1.5 * L) / k             # for each wave separately
    b = np.arcsinh((far - r1) / .3)

    def F(tau, P, D):
        r = r1 + .3 * np.sinh(b * tau)
        g = .3 * b * np.cosh(b * tau)
        De = (r - rp) * (r - rp + d)
        return g * D / De, g * (L - k**2 * r**4 / De) * P
    h, log = 1 / N, 0.
    for i in range(N):
        t = i * h
        a1, b1 = F(t, P, D)
        a2, b2 = F(t + h / 2, P + h / 2 * a1, D + h / 2 * b1)
        a3, b3 = F(t + h / 2, P + h / 2 * a2, D + h / 2 * b2)
        a4, b4 = F(t + h, P + h * a3, D + h * b3)
        P, D = P + h / 6 * (a1 + 2 * a2 + 2 * a3 + a4), D + h / 6 * (b1 + 2 * b2 + 2 * b3 + b4)
        if i % 100 == 0:                        # a real factor drops out of rho and avoids overflow
            size = abs(P) + abs(D)
            P, D, log = P / size, D / size, log + np.log(size)
    r = far
    De = (r - rp) * (r - rp + d)
    c = [np.ones(P.shape, complex)]
    get = lambda j: c[j] if j >= 0 else 0.
    g, dg = c[0] / r, -c[0] / r**2
    for j in range(1, 16):
        c.append(((j * (j - 1) - L) * get(j - 1) - 2 * (j - 1)**2 * get(j - 2) + Q * Q * (j - 2) * (j - 1) * get(j - 3)) / (2j * k * j))
        g, dg = g + c[j] / r**(j + 1), dg - (j + 1) * c[j] / r**(j + 2)
    rm = rp - d
    S = r + np.log(r - rp) * rp**2 / d - np.log(r - rm) * rm**2 / d
    e = np.exp(1j * k * S)
    o, od = e * g, e * (De * dg + 1j * k * r * r * g)
    A_in = (P * od - o * D) / (np.conj(o) * od - o * np.conj(od))
    A_out = (np.conj(o) * D - P * np.conj(od)) / (np.conj(o) * od - o * np.conj(od))
    return -np.conj(A_out) / A_in, (abs(abs(A_in)**2 - abs(A_out)**2 - np.exp(-2 * log)) / abs(A_in)**2).max()


def background(Q, Ec, turns, h, wmax):
    """Classical interior with a clock (mu = 0) from the K = 0 slice to phase `turns`: list of (dt, a, r) at steps and mid-steps."""
    w = np.sqrt(2 / (3 * Ec))
    r = (3 + np.sqrt(9 - 8 * Q * Q)) / 4
    Y = np.array([.5 * np.log(2 / r - 1 - Q * Q / r**2), np.log(r), np.sqrt((2 / r**2 - 2 * Q * Q / r**4) / 6), 0.])
    half = np.pi / (2 * w)

    def f(Y, p):
        y, x, s, _ = Y
        i2, K = np.exp(-2 * x), -np.sin(2 * w * p) / (2 * w)
        rate = Ec * np.sin(w * p)**2 + i2 + 3 * s * s
        return np.array([K / 3 + 2 * s, K / 3 - s, -K * s + (i2 - 2 * Q * Q * i2 * i2) / 3, 1.]) / rate, rate
    pts = [Y]
    for j in range(2 * turns):
        p, end = (0., half) if j % 2 == 0 else (-half, 0.)
        while p < end:
            k1, rate = f(Y, p)
            fr = np.sqrt((wmax[0] * np.exp(-Y[0]))**2 + (wmax[1] * np.exp(-Y[1]))**2)
            d = min(h * min(1 / w, np.sqrt(rate), rate / fr), end - p)
            for _ in range(2):
                k1 = f(Y, p)[0]
                k2 = f(Y + d / 4 * k1, p + d / 4)[0]
                k3 = f(Y + d / 4 * k2, p + d / 4)[0]
                Y = Y + d / 12 * (k1 + 2 * k2 + 2 * k3 + f(Y + d / 2 * k3, p + d / 2)[0])
                p = p + d / 2
                pts.append(Y)
            if end - p < 1e-14 * half:
                p = end
    return np.array(pts)


def bogoliubov(Q, Ec, turns, k, L, h=.04, wkb=40.):
    """alpha, beta from the black-hole horizon to the white-hole horizon; also M_n, kappa_n in the black hole's units."""
    pts = background(Q, Ec, turns, h, (k.max(), np.sqrt(L.max())))
    a, r, t = np.exp(pts[:, 0]), np.exp(pts[:, 1]), pts[:, 3]
    P, D = (smooth if k.min() > wkb * np.sqrt(1 - Q * Q) / (1 + np.sqrt(1 - Q * Q))**2 else horizon)(1., Q, k, L, r[0])          # Pi = r^2 dPhi/d eta = Delta dPhi/dr before the clock starts
    for i in range(0, len(t) - 2, 2):
        d = t[i + 2] - t[i]
        u = [(1 / (a[j] * r[j]**2), a[j] * r[j]**2 * (k**2 / a[j]**2 + L / r[j]**2)) for j in (i, i + 1, i + 2)]
        a1, b1 = u[0][0] * D, -u[0][1] * P
        a2, b2 = u[1][0] * (D + d / 2 * b1), -u[1][1] * (P + d / 2 * a1)
        a3, b3 = u[1][0] * (D + d / 2 * b2), -u[1][1] * (P + d / 2 * a2)
        a4, b4 = u[2][0] * (D + d * b3), -u[2][1] * (P + d * a3)
        P, D = P + d / 6 * (a1 + 2 * a2 + 2 * a3 + a4), D + d / 6 * (b1 + 2 * b2 + 2 * b3 + b4)
    rn = r[-1]
    M = (2 * rn**2 + Q * Q) / (3 * rn)
    C = a[-1] / np.sqrt(2 * M / rn - 1 - Q * Q / rn**2)
    dd = np.sqrt(M * M - Q * Q)
    U, V = (smooth if k.min() / C > wkb * dd / (M + dd)**2 else horizon)(M, Q, k / C, L, rn)
    U, V = np.conj(U), -C * np.conj(V)          # e^{-ik eta}/r at the white hole, where eta = -S/C
    W = U * np.conj(V) - np.conj(U) * V
    alpha = (P * np.conj(V) - np.conj(U) * D) / W
    beta = (U * D - P * V) / W
    return alpha, beta, M, C * dd / (M + dd)**2


def arriving(Q, Ec, turns, k, L, h=.04, N=6000, wkb=40., rho=None):
    kap = np.sqrt(1 - Q * Q) / (1 + np.sqrt(1 - Q * Q))**2
    al, be, M, kn = bogoliubov(Q, Ec, turns, k, L, h, wkb)
    if rho is None:
        rho = reflection(Q, k, L, N)[0] if k.min() < 9 * kap else 0.   # beyond, the correlation is below 1e-12
    planck = lambda q: 1 / np.expm1(np.minimum(2 * np.pi * k / q, 600))
    n = planck(kap)
    m = rho * np.sqrt(n * (n + 1))
    out = abs(al)**2 * n + abs(be)**2 * (n + 1) + 2 * np.real(al * be * m)
    return out, planck(kn), n, M, kap, kn, abs(abs(al)**2 - abs(be)**2 - 1).max()


def stream(k, wt, ell, occupation, kap):
    """(2l+1) times the integral of k * occupation, in units of kappa^2/24, one thermal wave."""
    return (2 * ell + 1) * (wt[:, None] * k[:, None] * occupation).sum(0) * 24 / kap**2


def ordinary(Q, lmax=6, m=8, N=6000):
    """The same sum at the inner horizon of an ordinary charged black hole (no clock), in units of kappa^2/24, and its l = 0 part."""
    s = np.sqrt(1 - Q * Q)
    kap, kin, r = s / (1 + s)**2, s / (1 - s)**2, (3 + np.sqrt(9 - 8 * Q * Q)) / 4
    ell = np.arange(lmax + 1.)
    L, parts = (ell * (ell + 1))[None, :], []
    cuts = np.concatenate([[0.], np.geomspace(.3 * kap, 8 * kin, int(np.ceil(np.log(27 * kin / kap) / .8)) + 1)])
    for lo, hi in zip(cuts, cuts[1:]):
        k, wt = nodes([lo, hi], m)
        k = k[:, None]
        P, D = horizon(1., Q, k, L, r)
        U, V = horizon(1., Q, k, L, r, side=-1)
        W = U * np.conj(V) - np.conj(U) * V
        al, be = (P * np.conj(V) - np.conj(U) * D) / W, (U * D - P * V) / W
        n, th = [1 / np.expm1(np.minimum(2 * np.pi * k / q, 600)) for q in (kap, kin)]
        rho = reflection(Q, k, L, N)[0] if lo < 9 * kap else 0.
        out = abs(al)**2 * n + abs(be)**2 * (n + 1) + 2 * np.real(al * be * rho) * np.sqrt(n * (n + 1))
        parts.append(stream(k[:, 0], wt, ell, out - th, kap))
    return np.sum(parts, 0)


def nodes(cuts, m):
    x, w = np.polynomial.legendre.leggauss(m)
    k = np.concatenate([(b - a) / 2 * x + (a + b) / 2 for a, b in zip(cuts, cuts[1:])])
    return k, np.concatenate([(b - a) / 2 * w for a, b in zip(cuts, cuts[1:])])


def excess(Q, Ec, turns, lmax=12, m=8, h=.04, N=6000, wkb=40., top=8.):
    """Contributions of l = 0..lmax to the sum D, in units of kappa^2/24, the stream of one thermal wave.
    k runs up to `top` times the largest of kappa, kappa_n and a sqrt(E_c)."""
    kap = np.sqrt(1 - Q * Q) / (1 + np.sqrt(1 - Q * Q))**2
    kn, kb = white(Q, Ec, turns)
    lo, hi = .3 * min(kap, kn), top * max(kap, kn, kb)
    cuts = np.concatenate([[0.], np.geomspace(lo, hi, int(np.ceil(np.log(hi / lo) / np.log(2.2))) + 1)])
    ell = np.arange(lmax + 1.)
    parts, worst = [], 0.
    for lo, hi in zip(cuts, cuts[1:]):          # each interval with its own steps
        k, wt = nodes([lo, hi], m)
        out, th, _, M, _, _, err = arriving(Q, Ec, turns, k[:, None], (ell * (ell + 1))[None, :], h, N, wkb)
        parts.append(stream(k, wt, ell, out - th, kap))
        worst = max(worst, err)
    return np.array(parts), cuts, M, kn / kap, worst


def white(Q, Ec, turns):
    pts = background(Q, Ec, turns, .02, (.1, .1))
    a, r = np.exp(pts[-1, 0]), np.exp(pts[-1, 1])
    M = (2 * r * r + Q * Q) / (3 * r)
    d = np.sqrt(M * M - Q * Q)
    return a / np.sqrt(2 * M / r - 1 - Q * Q / r**2) * d / (M + d)**2, np.exp(pts[:, 0]).max() * np.sqrt(Ec)


EQUAL = ((1, 1., .888174), (1, 10., .692519), (1, 100., .494233), (1, 1000., .341998), (2, 10., .383820), (2, 100., .189536))
COARSE = dict(lmax=16, m=5, h=.08, N=3000, top=6.)
FINE = dict(lmax=22, m=8, h=.05, N=6000, top=9., wkb=60.)


def checks():
    ell = np.array([0., 1., 3., 8.])
    L = (ell * (ell + 1))[None, :]
    k = .26 * np.array([.05, .3, 1., 3.])[:, None]          # beyond, the correlation has weight below e^(-3 pi)
    rho, err = reflection(.5, k, L)
    print("    outside: largest error of 1 - |rho|^2 = |tau|^2, relative: %.0e" % err)
    need(err < 1e-5, "energy is conserved in the reflection outside")
    other = abs(reflection(.5, k, L, reach=20.)[0] - rho).max()
    print("    reflection amplitude, end point three times closer: change %.0e" % other)
    need(other < 1e-6, "the far-field series does not depend on where it is used")
    q, wt = nodes(np.concatenate([[0.], np.geomspace(.1, 12, 8)]), 10)
    need(abs(stream(q, wt, ell, 1 / np.expm1(2 * np.pi * q)[:, None], 1.) - np.array([1., 3., 7., 17.])).max() < 1e-6, "a thermal state counts 2l+1 for each l")
    M, Q, r = 2., .5, 2.95
    s = np.sqrt(M * M - Q * Q)
    q = 40 * s / (M + s)**2 * np.array([[1.], [2.]])
    (P, D), (p, d) = horizon(M, Q, q, L, r, .03), smooth(M, Q, q, L, r)
    W = P * np.conj(D) - np.conj(P) * D
    e1, e2 = abs((p * np.conj(D) - np.conj(P) * d) / W - 1).max(), abs((P * d - p * D) / W).max()
    print("    WKB against direct integration at k = 40 and 80 kappa: %.0e in alpha, %.0e in beta" % (e1, e2))
    need(e1 < 5e-5 and e2 < 5e-6, "the WKB solution agrees with the direct one from k = 40 kappa on")
    need(abs(W / (2j * q) - 1).max() < 1e-5, "normalisation of the waves at the horizon")

    # part A: a wave with large l arrives with the temperature of the new hole
    ell = np.array([4., 8., 12., 16.])
    for Q in (.4, .55):
        s = np.sqrt(1 - Q * Q)
        k = s / (1 + s)**2 * np.array([.1, .5])[:, None]
        out, th, n, M, kap, kn, err = arriving(Q, 100., 1, k, (ell * (ell + 1))[None, :])
        print("    Q=%.2f E_c=100, kappa_n/kappa=%.3f: arriving/thermal(new) at k=kappa/10 for l=4,8,12,16: %s; thermal(old)/thermal(new) %.3f"
              % (Q, kn / kap, " ".join("%.5f" % v for v in (out / th)[0]), (n / th)[0, 0]))
        need(err < 1e-4 and abs(out / th - 1)[0, -1] < 1e-3 and abs(n / th - 1)[0, 0] > .5, "A: large l arrives with the temperature of the new hole")

    # the same sum at the inner horizon of an ordinary charged black hole
    v = [ordinary(Q).sum() for Q in (.8, .96, .975)]
    print("    no clock, inner horizon, Q = 0.8, 0.96, 0.975: %.4g %.4g %.4g" % tuple(v))
    need(v[0] > 0 and v[1] > 0 > v[2], "without a clock the flux at the inner horizon changes sign between Q = 0.96 and 0.975")


def total(n, Ec, Q, **kw):
    P, _, M, kr, err = excess(Q, Ec, n, **kw)
    return P.sum(), P.sum(0), M, kr, err


def part_b(cases):
    for n, Ec, Q in cases:
        a, b = total(n, Ec, Q, **COARSE), total(n, Ec, Q, **FINE)
        print("    n=%d E_c=%-5g Q=%.6f: M_n=%.6f, D = %.6g, finer %.6g; shares of l=0,1,2,3: %s"
              % (n, Ec, Q, b[2], a[0], b[0], " ".join("%.3f" % v for v in b[1][:4] / b[0])))
        need(abs(b[2] - 1) < 1e-4 and abs(a[0] / b[0] - 1) < 1e-3 and b[0] > 50 and abs(b[1][-1] / b[0]) < 1e-4, "B: at equal mass the energy does not cancel")


def part_c():
    cases = ((1, 1., .6885, 1), (1, 10., .3842, 1), (1, 100., .200, -1), (1, 100., .212, 1), (2, 10., .1862, 1))
    if "--all" in sys.argv:
        cases += ((1, 100., .206, -1), (1, 100., .2065, 1), (1, 1000., .101, -1), (1, 1000., .102, 1), (2, 100., .0734, 1))
    for n, Ec, Q, sign in cases:
        a = total(n, Ec, Q, **{**COARSE, "h": .04 if Ec > 500 else .08})
        print("    n=%d E_c=%-5g Q=%.4f: M_n=%.4f kappa_n/kappa=%.4g D = %.4g, last l %.1g" % (n, Ec, Q, a[2], a[3], a[0], a[1][-1]))
        need(a[0] * sign > 0 and abs(a[1][-1]) < 1e-3 * abs(a[1]).sum(), "C: sign of D, and the last l is negligible")


def scan():
    """The table of ANGULAR_WAVES.md section 4; several minutes."""
    rows = {(1, 1.): (.6885, .7, .75, .8, .85, .9, .95), (1, 10.): (.3842, .4, .45, .5, .6, .7, .8, .9),
            (1, 100.): (.1897, .2, .204, .208, .212, .25, .3, .4, .5, .6, .7), (1, 1000.): (.0899, .095, .1, .103, .12, .15, .2, .25, .3, .4),
            (2, 10.): (.1862, .2, .25, .3, .35, .4, .45, .5), (2, 100.): (.0734, .08, .1, .12, .15, .19, .22)}
    for (n, Ec), qs in rows.items():
        for Q in qs:
            a = total(n, Ec, Q, **COARSE)
            print("    n=%d E_c=%-5g Q=%.4f: M_n=%-7.4g kappa_n/kappa=%-8.3g D = %-10.4g last l %.1g, |alpha|^2-|beta|^2-1 = %.0e" % ((n, Ec, Q) + a[2:4] + (a[0], a[1][-1], a[4])), flush=True)


if __name__ == "__main__":
    if "--scan" in sys.argv:
        scan()
    else:
        checks()
        part_b(EQUAL if "--all" in sys.argv else [EQUAL[i] for i in (0, 1, 2, 4)])
        part_c()
        print("PASS")
