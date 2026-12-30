"""Independent check of Ahrazzle's next order for the size of the bounce (#106, kerr_newman_kappa_spin), for CHARGE_AND_SPIN.md, section 3.

    ln(A_min/A_-) = 2/3 e (1 + kappa e),  e = sqrt(c1/E_c),  kappa = C + S ln(E_c/c1)
    S = h/(12 d c1),  C = -1/8 + c2/(6 c1^2) + h (1 + ln 3 c1)/(6 d c1) + I0/(3 d c1)

All five numbers are measured here on the slices of constant K = -p of Kerr-Newman, none of the closed forms is used:
    ln(area/A_-) = c1/p^2 + c2/p^4,  volume/4pi = d/p + h/p^3,  I0 = finite part of the integral of p^2 volume/4pi.
Then kappa itself is measured with the solver of verify_charge_and_spin.py.  Half a minute.
"""
import os
import sys
from multiprocessing import Pool

import numpy as np
from numpy.polynomial import legendre as L

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_charge_and_spin import maximal, need, predicted, smallest  # noqa: E402

MODES = 40
# (Q, a): S, C, and kappa from the full equations at E_c/c1 = 10^4, as Ahrazzle gives them
THEIRS = {(.5, .3): (.06915, .1103, .7245), (.5, .6): (.02924, .6456, .7217), (0., .3): (-.00414, 34.0708, 10.106),
          (0., .6): (-.04421, 22.4629, 9.085), (0., .9): (-.26726, 19.8534, 7.288)}


def basis():
    x, w = L.leggauss(2 * MODES + 20)
    x, w = x[x > 0], w[x > 0]
    e = np.eye(2 * MODES)[::2]
    return x, w, np.array([L.legval(x, v) for v in e]).T, np.array([L.legval(x, L.legder(v)) for v in e]).T


def constant_k(Q, a, p, k, X):
    """r(c) = sum k_j P_2j(c) of the slice K = -p: it makes the volume minus p times the four-volume below it stationary (Newton)."""
    x, w, B, dB = X
    q = 1 - x * x
    for _ in range(100):
        r, rp = B @ k, dB @ k
        S, T = r * r + a * a * x * x, 2 * r - r * r - a * a - Q * Q - q * rp**2
        m = np.sqrt(S * T)
        f, fp, D1 = 2 * r * T + S * (2 - 2 * r), -2 * S * q * rp, 2 - 2 * r
        frr, frp, fpp = 2 * T + 4 * r * D1 - 2 * S, -4 * r * q * rp, -2 * S * q
        g = B.T @ (w * (f / (2 * m) - p * S)) + dB.T @ (w * fp / (2 * m))
        rr, rd, dd = [w * (u / (2 * m) - v / (4 * m**3)) for u, v in ((frr, f * f), (frp, f * fp), (fpp, fp * fp))]
        H = (B.T * (rr - 2 * w * p * r)) @ B + (B.T * rd) @ dB + (dB.T * rd) @ B + (dB.T * dd) @ dB
        step, t = np.linalg.solve(H, -g), 1.
        while True:
            r, rp = B @ (k + t * step), dB @ (k + t * step)
            if (2 * r - r * r - a * a - Q * Q - q * rp**2 > 0).all():
                break
            t /= 2
        k = k + t * step
        if abs(step).max() < 1e-13:
            return k
    raise RuntimeError("FAILED: the slice of constant K")


def area_volume(Q, a, k, X):
    x, w, B, dB = X
    q, r, rp = 1 - x * x, B @ k, dB @ k
    S, D = r * r + a * a * x * x, 2 * r - r * r - a * a - Q * Q
    m = np.sqrt(S * (D - q * rp**2))
    return w @ (m * np.sqrt(((r * r + a * a)**2 + D * a * a * q) / (D * S))), w @ m


def measured(Q, a):
    """c1, c2, d, h, I0 from the slices, p from 0 to 300 sqrt(d/r_-^3)."""
    X, d = basis(), np.sqrt(1 - Q * Q - a * a)
    A, top = (1 - d)**2 + a * a, np.sqrt(max(1., d / (1 - d)**3))
    k, I, rows = np.zeros(MODES), 0., []
    first = maximal(Q, a).coef[::2]
    k[:len(first)] = first
    t, w = L.leggauss(12)
    ends = np.linspace(0, np.arcsinh(300 * top), 121)               # p = sinh(z)
    for z0, z1 in zip(ends, ends[1:]):
        for z, v in zip((z0 + z1 + (z1 - z0) * t) / 2, (z1 - z0) / 2 * w):
            k = constant_k(Q, a, np.sinh(z), k, X)
            I += v * np.cosh(z) * np.sinh(z)**2 * area_volume(Q, a, k, X)[1]
        k = constant_k(Q, a, np.sinh(z1), k, X)
        area, volume = area_volume(Q, a, k, X)
        rows.append((np.sinh(z1), np.log(area / A), volume, I))
    p, u, volume, I = np.array([v for v in rows if 30 * top < v[0] < 250 * top]).T
    fit = lambda f: np.polyfit(p**-2, f, 4)[::-1]
    (c1, c2), (dm, h) = fit(u * p * p)[:2], fit(volume * p)[:2]
    return c1, c2, dm, h, fit(I - dm * p * p / 2 - h * np.log(p))[0]


def kappa(job):
    Q, a, n = job
    area, c1 = predicted(Q, a)
    return (np.log(smallest((Q, a, 1e4 * c1, n)) / area) / (2 / 3 * .01) - 1) / .01


def main():
    with Pool(4) as pool:
        full = dict(zip(THEIRS, pool.map(kappa, [c + (400,) for c in THEIRS], chunksize=1)))
    print("   Q    a       c1          c2        d         h         I0         S (#106)            C (#106)          kappa at E_c/c1 = 1e4 (#106)")
    for (Q, a), (S0, C0, k0) in THEIRS.items():
        c1, c2, d, h, I0 = measured(Q, a)
        S, C = h / (12 * d * c1), -1 / 8 + c2 / (6 * c1**2) + h * (1 + np.log(3 * c1)) / (6 * d * c1) + I0 / (3 * d * c1)
        print("%4g %4g %10.5g %11.5g %8.6f %9.5g %10.5g   %8.5f (%8.5f)  %8.4f (%8.4f)  %8.4f (%7.4f)" % (Q, a, c1, c2, d, h, I0, S, S0, C, C0, full[Q, a], k0))
        need(abs(c1 / predicted(Q, a)[1] - 1) < 1e-6 and abs(d**2 + Q * Q + a * a - 1) < 1e-7, "c1 and d")
        need(abs(S - S0) < 2e-3 * abs(S0), "the logarithm")
        need(abs(C - C0) < 2e-4 * max(abs(C0), 1), "the constant")
        need(abs(full[Q, a] - k0) < 1e-3, "the full equations")
    turn = [predicted(0., a)[1] for a in (.996216, .996218)]
    print("without charge c1 changes sign between a = 0.996216 and 0.996218: %.1e, %.1e" % tuple(turn))
    need(turn[0] > 0 > turn[1], "the sign of c1")
    print("PASS")


if __name__ == "__main__":
    main()
