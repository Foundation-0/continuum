"""Mass inflation with continuous ingoing and outgoing null flux (no thin shell).

Metric ds^2 = -e^{2s} du dv + r^2 dOmega^2, field equation h(psi) = 2M/r^3 (plus a charge
term in the general relativity run). With p = -r_u, q = -r_v, F = (-(grad r)^2) > 0 and
W = 1/h'(psi), the reduced field equations are equivalent to

    r_v = -F/(2a),   M_v = L(v) a,   (ln p)_v = f_r/(2a),   (ln a)_u = K(u) W/(r p),

with a = F/(2q) and a = 1 on the first ray u = u0. The remaining equation M_u = K F/(2p) is
not imposed. It is used as an error estimate.

The table follows the last ray, u - u0 = 1. It starts just below r_-, outside the region covered by
the theorem in REPAIRED_WALL_PROOF.md. A second ray, trapped from the start, tests the theorem itself.

The variables are advanced in v with RK4 on a logarithmic grid in u - u0, because the
transition layer has width e^{-kappa v}. Three theories are compared, each at two resolutions:

    gr   h = psi (Reissner-Nordstrom background)
    hay  h = psi/(1 - beta psi)          bounded curvature, algebraic wall
    log  h = -ln(1 - beta psi)/beta      bounded curvature, logarithmic wall

Requires numpy. Prints a table and exits non-zero if a check fails.
"""

import sys
from concurrent.futures import ProcessPoolExecutor

import numpy as np

MASS, CHARGE2, BETA = 1.0, 0.9, 0.5
FLUX_IN, POWER, FLUX_OUT = 1.0, 4.0, 0.05  # L = v^-4, K constant for u > u0
V_START, P_START = 12.0, 0.02


def geometry(kind, r, m):
    """Return F = -f, f_r at fixed M, and W = 1/h'."""
    if kind == "gr":
        return -(1 - 2 * m / r + CHARGE2 / r**2), 2 * m / r**2 - 2 * CHARGE2 / r**3, np.ones_like(r)
    y = 2 * m / r**3
    if kind == "log":
        psi, w = -np.expm1(-BETA * y) / BETA, np.exp(-BETA * y)
    else:
        psi, w = y / (1 + BETA * y), 1 / (1 + BETA * y) ** 2
    return r**2 * psi - 1, -2 * r * psi + 3 * r * y * w, w


def inner_horizon(kind):
    grid = np.linspace(0.05, 2, 200001)
    f = geometry(kind, grid, np.full_like(grid, MASS))[0]
    lo, hi = next((grid[i], grid[i + 1]) for i in range(len(f) - 1) if f[i] < 0 <= f[i + 1])
    for _ in range(80):
        mid = (lo + hi) / 2
        if geometry(kind, np.array(mid), MASS)[0] < 0:
            lo = mid
        else:
            hi = mid
    _, fr, w = geometry(kind, np.array(hi), MASS)
    return hi, -float(fr) / 2, float(w)


def ingoing(v):
    return FLUX_IN * v**-POWER


def first_ray_mass(v):
    return MASS - FLUX_IN * v ** (1 - POWER) / (POWER - 1)


def run(task):
    kind, dx, dv, v_end = task
    np.seterr(all="ignore")
    r_minus, kappa, w_minus = inner_horizon(kind)

    r0, v, steps = r_minus + 0.02, 5.0, 4000
    step = (V_START - v) / steps
    slope = lambda r, t: -float(geometry(kind, np.array(r), first_ray_mass(t))[0]) / 2
    for _ in range(steps):
        k1 = slope(r0, v)
        k2 = slope(r0 + step * k1 / 2, v + step / 2)
        k3 = slope(r0 + step * k2 / 2, v + step / 2)
        k4 = slope(r0 + step * k3, v + step)
        r0, v = r0 + step * (k1 + 2 * k2 + 2 * k3 + k4) / 6, v + step

    span = 1.3 * kappa * (v_end - V_START) + 40
    x = np.concatenate([[-np.inf], np.arange(-int(span / dx), 1) * dx])  # x = ln(u - u0)
    log_du = np.where(np.isinf(x), -745.0, x)

    def integrate(g):  # integral over u - u0; g already carries the Jacobian (u - u0)
        out = np.zeros_like(g)
        out[1] = g[1]
        out[2:] = g[1] + np.cumsum((g[1:-1] + g[2:]) / 2) * dx
        return out

    r, lnp, big_v = r0 - P_START * np.exp(x), np.full_like(x, np.log(P_START)), np.zeros_like(x)
    m = np.full_like(x, first_ray_mass(V_START))
    for _ in range(300):
        new = first_ray_mass(V_START) + integrate(FLUX_OUT * geometry(kind, r, m)[0] * np.exp(x) / (2 * P_START))
        done = np.max(np.abs(new - m)) < 1e-15
        m = new
        if done:
            break

    def rhs(t, r, m, lnp):
        f, fr, w = geometry(kind, r, m)
        a = np.exp(integrate(FLUX_OUT * w / r * np.exp(log_du - lnp)))
        return (-f / (2 * a), ingoing(t) * a, fr / (2 * a), 1 / (2 * a)), a, f, w

    rows, v = [], V_START
    start = geometry(kind, r, m)[0]
    inside = np.nonzero(start > 0)[0][-1]  # last ray that is trapped at the start
    trapped, inner = True, None
    total = int(round((v_end - V_START) / dv))
    marks = {round(total * i / 6) for i in range(7)}
    for i in range(total + 1):
        if i in marks:
            _, a, f, w = rhs(v, r, m, lnp)
            trapped &= bool(f[inside] > 0)
            inner = (start[-1], ingoing(v) * a[inside], r[inside], x[inside])
            expected = (FLUX_OUT * f * np.exp(log_du - lnp) / 2)[1:]
            residual = np.max(np.abs(np.gradient(m[1:], dx) - expected)[3:-3]) / np.max(np.abs(expected))
            # R_VV = 2 L (dv/dV)^2 W/r^2 with dv/dV = 2a, in the regular coordinate V
            tidal = 2 * ingoing(v) * (2 * a[-1]) ** 2 * w[-1] / r[-1] ** 2
            rows.append((v, m[-1], ingoing(v) * a[-1], r[-1], big_v[-1], tidal, residual))
        if i == total:
            break
        y = (r, m, lnp, big_v)
        k1 = rhs(v, *y[:3])[0]
        k2 = rhs(v + dv / 2, *[y[j] + dv / 2 * k1[j] for j in range(3)])[0]
        k3 = rhs(v + dv / 2, *[y[j] + dv / 2 * k2[j] for j in range(3)])[0]
        k4 = rhs(v + dv, *[y[j] + dv * k3[j] for j in range(3)])[0]
        r, m, lnp, big_v = (y[j] + dv * (k1[j] + 2 * k2[j] + 2 * k3[j] + k4[j]) / 6 for j in range(4))
        v += dv
    # Prediction: M_v = F(r_-, M) kappa r_-/(2 W(r_-, MASS)) (1 - POWER/(kappa v) + ...)
    factor = kappa * r_minus / (2 * w_minus)
    predicted = [float(geometry(kind, np.array(r_minus), row[1])[0]) * factor * (1 - POWER / (kappa * row[0])) for row in rows]
    limit = None if kind == "gr" else (r_minus**2 / BETA - 1) * factor
    own = float(geometry(kind, np.array(r_minus), m[inside])[0]) * factor * (1 - POWER / (kappa * v_end))
    return kind, dx, r_minus, kappa, limit, rows, predicted, (trapped, *inner, inner[1] / own)


def main():
    ends = {"gr": 48.0, "hay": 1200.0, "log": 240.0}
    steps = {"gr": 0.04, "hay": 0.1, "log": 0.04}  # kappa * dv is about 0.03 in every run
    tasks = [(kind, dx, steps[kind], end) for dx in (0.05, 0.1) for kind, end in ends.items()]
    with ProcessPoolExecutor() as pool:
        results = {(res[0], res[1]): res for res in pool.map(run, tasks)}
    ok = True
    for kind in ends:
        _, dx, r_minus, kappa, limit, rows, predicted, inner = results[kind, 0.05]
        print(f"\n{kind}: r_- = {r_minus:.6f}, kappa = {kappa:.5f}, limit of M_v: {limit or 'none, exponential'}")
        print(f"{'v':>8} {'M':>12} {'M_v':>11} {'M_v pred.':>11} {'r':>9} {'V':>11} {'R_VV':>11} {'residual':>9}")
        for row, guess in zip(rows, predicted):
            print("%8.2f %12.6g %11.5g %11.5g %9.6f %11.8f %11.4g %9.1e" % (*row[:3], guess, *row[3:]))
        last, before, coarse = rows[-1], rows[-2], results[kind, 0.1][5][-1]
        change = abs(last[1] / coarse[1] - 1)
        ratio = last[2] / predicted[-1]
        print(f"final M_v / prediction = {ratio:.4f}; change of final M between resolutions = {change:.1e}")
        ok &= change < 2e-2 and abs(ratio - 1) < 2e-2 and all(row[6] < 2e-2 for row in rows)
        trapped, below, _, _, offset, inner_ratio = inner
        print(f"ray trapped from the start (ln(u - u0) = {offset:.2f}): final M_v / prediction = {inner_ratio:.4f}")
        ok &= trapped and below < 0 and abs(inner_ratio - 1) < 2e-2
        if kind == "gr":
            growth = np.log(last[2] / before[2]) / (last[0] - before[0])
            expected = kappa - POWER * np.log(last[0] / before[0]) / (last[0] - before[0])
            print(f"exponential rate of M_v = {growth:.4f}, expected {expected:.4f}")
            ok &= abs(growth / expected - 1) < 1e-2
        else:
            late = rows[2:]
            powers = [np.log(y[5] / x[5]) / np.log(y[0] / x[0]) for x, y in zip(late, late[1:])]
            print("local exponent n in R_VV ~ v^n: " + ", ".join(f"{n:.2f}" for n in powers))
            if kind == "log":  # faster than any power: the exponent itself keeps falling
                ok &= all(y < x < -20 for x, y in zip(powers, powers[1:]))
            else:  # tends to POWER - 2 from below, slowly because M = c v - O(ln v)
                ok &= all(x < y < POWER - 2 for x, y in zip(powers, powers[1:])) and powers[-1] > POWER - 2.3
    print("\nPASS" if ok else "\nFAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
