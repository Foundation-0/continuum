"""Five tests of the saturation criterion of PR #102 on inputs that PR did not try (numpy, about 2 min on 4 cores).

Field equation h(psi) = H with H = 2M/r^3, written through the saturation curve psi(H) and the
coupling w = d psi/dH = 1/h'. The integration scheme is the one of inner_horizon.py in PR #102
(continuous ingoing flux L(v) and outgoing flux K, RK4 in v on a logarithmic grid in u - u0);
only the wall function and the flux law are changed here.

Test 1, ladder. Algebraic walls psi = H/(1 + (beta H)^n)^(1/n), so w ~ H^-(n+1), with L = v^-P.
    Prediction: R_VV ~ v^(P - N) with N = n + 1.           (n = 1 is the Hayward-type function.)

Test 2, exponential tails. Logarithmic wall with L = L0 exp(-gamma v), gamma = g kappa.
    Predictions, with c = (r_-/r_inf)^3 and mu0 the power-law limit of M_v:
      g < 1:  M_v -> (1 - g) mu0,   d ln W/dv -> -(1 - g) c kappa,   d ln R_VV/dv -> (g - (1 - g) c) kappa
      g > 1:  M stays bounded,       W -> const,                      d ln R_VV/dv -> (2 - g) kappa
    So R_VV stays bounded for g < c/(1 + c), about 1/2, and for g > 2, and diverges in between.

Test 3, soft walls. Coupling w = (1 + beta H)^-sigma with sigma < 1, so the curvature is not bounded,
with charge so that an inner horizon exists (H = 2M/r^3 - Q^2/r^4, as in the general relativity run
of PR #102) and L = v^-P. The twist modes of PR #102 are healthy where T = r/w increases with r. With
charge that is d ln T/d ln r = 1 - sigma_local (3 - Q^2/(2 M r - Q^2)) >= 0 (PARTICLES.md, section 3),
which tends to sigma <= 1/3 as the mass grows. The column below evaluates it at the end of the run.
    Prediction: M ~ v^(1/sigma) and R_VV ~ v^(P + (2 - 3 sigma)/sigma). sigma -> 0 is general relativity.

Test 4, cosmological constant. Logarithmic wall with H = 2M/r^3 + Lambda/3 and exponential tails, which
is what a black hole in de Sitter space has. Lambda shifts H by a constant, so the predictions of
Test 2 should hold unchanged, with kappa and r_- of the new static solution.

Test 5, steady flux. Logarithmic wall with L constant in v, the limit g -> 0 of Test 2. A quantum flux
that behaves like C/V^2 at the Cauchy horizon is constant in v, so this is a classical stand-in for it,
for C > 0 only.
    Prediction: M_v -> mu0 whatever L is, the blueshift factor a = dv/(2 dV) saturates at mu0/L,
    and W and R_VV both decay at the rate c kappa.

    python3 -I -B regularity_ladder.py
"""
import sys
from concurrent.futures import ProcessPoolExecutor

import numpy as np

MASS, BETA, FLUX_OUT = 1.0, 0.5, 0.05
V_START, P_START = 12.0, 0.02
SOFT_BETA, SOFT_CHARGE2, SOFT_P_START = 0.1, 0.9, 0.005


def soft(kind):
    return isinstance(kind, tuple) and kind[0] == "soft"


def geometry(kind, r, m):
    """Return F = r^2 psi - 1, f_r at fixed M, and w = d psi/dH."""
    if soft(kind):  # ("soft", sigma)
        sigma = kind[1]
        s = 1 + SOFT_BETA * (2 * m / r**3 - SOFT_CHARGE2 / r**4)
        psi, w = (s ** (1 - sigma) - 1) / (SOFT_BETA * (1 - sigma)), s**-sigma
        return r**2 * psi - 1, -2 * r * psi + w * (6 * m / r**2 - 4 * SOFT_CHARGE2 / r**3), w
    y = 2 * m / r**3
    if isinstance(kind, tuple):  # ("ds", Lambda): the constant shifts H but not its derivative
        h = y + kind[1] / 3
        psi, w = -np.expm1(-BETA * h) / BETA, np.exp(-BETA * h)
    elif kind == "log":
        psi, w = -np.expm1(-BETA * y) / BETA, np.exp(-BETA * y)
    else:
        s = 1 + (BETA * y) ** kind
        psi, w = y / s ** (1 / kind), s ** (-(1 + 1 / kind))
    return r**2 * psi - 1, -2 * r * psi + 3 * r * y * w, w


def inner_horizon(kind):
    grid = np.linspace(0.2 if soft(kind) else 0.05, 2, 200001)
    f = geometry(kind, grid, np.full_like(grid, MASS))[0]
    lo, hi = next((grid[i], grid[i + 1]) for i in range(len(f) - 1) if f[i] < 0 <= f[i + 1])
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if geometry(kind, np.array(mid), MASS)[0] < 0 else (lo, mid)
    _, fr, w = geometry(kind, np.array(hi), MASS)
    return hi, -float(fr) / 2, float(w)


def run(task):
    kind, law, param, dv, v_end = task
    np.seterr(all="ignore")
    r_minus, kappa, w_minus = inner_horizon(kind)
    p_start = SOFT_P_START if soft(kind) else P_START
    if law == "power":
        ingoing = lambda v: v**-param
        first = lambda v: MASS - v ** (1 - param) / (param - 1)
    elif law == "steady":
        ingoing = lambda v: param + 0.0 * v
        first = lambda v: MASS + param * (v - V_START)
    else:
        rate = param * kappa
        ingoing = lambda v: 0.05 * np.exp(-rate * v)
        first = lambda v: MASS - 0.05 * np.exp(-rate * v) / rate

    r0, v, steps = r_minus + 0.02, 5.0, 4000
    step = (V_START - v) / steps
    slope = lambda r, t: -float(geometry(kind, np.array(r), first(t))[0]) / 2
    for _ in range(steps):
        k1 = slope(r0, v)
        k2 = slope(r0 + step * k1 / 2, v + step / 2)
        k3 = slope(r0 + step * k2 / 2, v + step / 2)
        k4 = slope(r0 + step * k3, v + step)
        r0, v = r0 + step * (k1 + 2 * k2 + 2 * k3 + k4) / 6, v + step

    dx = 0.05
    x = np.concatenate([[-np.inf], np.arange(-int((1.3 * kappa * (v_end - V_START) + 40) / dx), 1) * dx])
    log_du = np.where(np.isinf(x), -745.0, x)

    def integrate(g):
        out = np.zeros_like(g)
        out[1] = g[1]
        out[2:] = g[1] + np.cumsum((g[1:-1] + g[2:]) / 2) * dx
        return out

    r, lnp = r0 - p_start * np.exp(x), np.full_like(x, np.log(p_start))
    m = np.full_like(x, first(V_START))
    for _ in range(300):
        new = first(V_START) + integrate(FLUX_OUT * geometry(kind, r, m)[0] * np.exp(x) / (2 * p_start))
        done = np.max(np.abs(new - m)) < 1e-15
        m = new
        if done:
            break

    def rhs(t, r, m, lnp):
        f, fr, w = geometry(kind, r, m)
        a = np.exp(integrate(FLUX_OUT * w / r * np.exp(log_du - lnp)))
        return (-f / (2 * a), ingoing(t) * a, fr / (2 * a)), a, f, w

    rows, v = [], V_START
    total = int(round((v_end - V_START) / dv))
    marks = {round(total * i / 8) for i in range(9)}
    for i in range(total + 1):
        if i in marks:
            _, a, f, w = rhs(v, r, m, lnp)
            expected = (FLUX_OUT * f * np.exp(log_du - lnp) / 2)[1:]
            residual = np.max(np.abs(np.gradient(m[1:], dx) - expected)[3:-3]) / np.max(np.abs(expected))
            # ln R_VV, with R_VV = 2 L (2a)^2 w / r^2 on the last outgoing ray
            ln_tidal = np.log(2 * ingoing(v)) + 2 * np.log(2 * a[-1]) + np.log(w[-1]) - 2 * np.log(r[-1])
            rows.append((v, m[-1], ingoing(v) * a[-1], r[-1], ln_tidal, np.log(w[-1]), residual))
        if i == total:
            break
        y = (r, m, lnp)
        k1 = rhs(v, *y)[0]
        k2 = rhs(v + dv / 2, *[y[j] + dv / 2 * k1[j] for j in range(3)])[0]
        k3 = rhs(v + dv / 2, *[y[j] + dv / 2 * k2[j] for j in range(3)])[0]
        k4 = rhs(v + dv, *[y[j] + dv * k3[j] for j in range(3)])[0]
        r, m, lnp = (y[j] + dv * (k1[j] + 2 * k2[j] + 2 * k3[j] + k4[j]) / 6 for j in range(3))
        v += dv
    mu0 = kappa * r_minus / (2 * w_minus) * (r_minus**2 / BETA - 1)
    return kind, law, param, r_minus, kappa, mu0, rows


def main():
    power = 4.0
    tasks = [(n, "power", power, 0.1, 1200.0) for n in (1, 2, 3, 4)]
    tasks += [("log", "exp", g, 0.04, 200.0) for g in (0.2, 0.35, 0.5, 0.65, 0.8, 1.5, 2.5)]
    sigmas = (0.25, 1 / 3, 0.5, 2 / 3)
    tasks += [(("soft", sigma), "power", power, 0.05, 600.0) for sigma in sigmas]
    cosmological = 0.1
    tasks += [(("ds", cosmological), "exp", g, 0.04, 200.0) for g in (0.35, 0.65)]
    tasks += [("log", "steady", flux, 0.04, 200.0) for flux in (1e-5, 1e-4)]
    with ProcessPoolExecutor() as pool:
        results = list(pool.map(run, tasks))
    ok = True

    print(f"Test 1: algebraic walls, L = v^-{power:g}. Local exponent n in R_VV ~ v^n on the last ray.")
    print(f"{'wall':>6} {'N':>3} {'predicted':>10}   measured over successive intervals up to v = 1200")
    for kind, law, param, r_minus, kappa, mu0, rows in results[:4]:
        late = rows[3:]
        slopes = [(b[4] - a[4]) / np.log(b[0] / a[0]) for a, b in zip(late, late[1:])]
        target = power - (kind + 1)
        print(f"{'n=%d' % kind:>6} {kind + 1:>3} {target:>10.0f}   " + ", ".join(f"{s:.3f}" for s in slopes))
        # the approach is from below and slow, because M = c v - O(ln v)
        ok &= all(x < y < target for x, y in zip(slopes, slopes[1:])) and slopes[-1] > target - 0.25
        ok &= all(row[6] < 2e-2 for row in rows)

    print("\nTest 2: logarithmic wall, L = 0.05 exp(-g kappa v). Rates in units of kappa.")
    print(f"{'g':>5} {'M_v/mu0':>9} {'pred.':>7} {'dlnW/dv':>9} {'pred.':>8} {'dlnR_VV/dv':>11} {'pred.':>8}  R_VV")
    for kind, law, g, r_minus, kappa, mu0, rows in results[4:11]:
        a, b = rows[-2], rows[-1]
        c = (r_minus / b[3]) ** 3
        w_rate = (b[5] - a[5]) / (b[0] - a[0]) / kappa
        t_rate = (b[4] - a[4]) / (b[0] - a[0]) / kappa
        if g < 1:
            pred = (1 - g, -(1 - g) * c, g - (1 - g) * c)
            ok &= abs(b[2] / mu0 - pred[0]) < 2e-3
        else:
            pred = (0.0, 0.0, 2 - g)
            ok &= b[2] / mu0 < 1e-6
        ok &= abs(w_rate - pred[1]) < 2e-3 and abs(t_rate - pred[2]) < 2e-3 and all(row[6] < 2e-2 for row in rows)
        verdict = "bounded" if t_rate < 0 else "diverges"
        print(f"{g:>5.2f} {b[2] / mu0:>9.4f} {pred[0]:>7.4f} {w_rate:>9.4f} {pred[1]:>8.4f} {t_rate:>11.4f} {pred[2]:>8.4f}  {verdict}")

    print(f"\nTest 3: soft walls w = (1 + beta H)^-sigma with charge, L = v^-{power:g}. Local exponents on the last ray.")
    print(f"{'sigma':>6} {'dlnT/dlnr':>12} {'M: pred.':>9}   measured up to v = 600{'':>12} {'R_VV: pred.':>12}   measured")
    for kind, law, param, r_minus, kappa, mu0, rows in results[11:15]:
        sigma, late = kind[1], rows[3:]
        mass = [np.log(b[1] / a[1]) / np.log(b[0] / a[0]) for a, b in zip(late, late[1:])]
        tidal = [(b[4] - a[4]) / np.log(b[0] / a[0]) for a, b in zip(late, late[1:])]
        targets = (1 / sigma, power + (2 - 3 * sigma) / sigma)
        mass_end, radius_end = rows[-1][1], rows[-1][3]
        strength = SOFT_BETA * (2 * mass_end / radius_end**3 - SOFT_CHARGE2 / radius_end**4)
        twist = 1 - sigma * strength / (1 + strength) * (3 - SOFT_CHARGE2 / (2 * mass_end * radius_end - SOFT_CHARGE2))
        ok &= (twist > 0) == (sigma <= 1 / 3 + 1e-12)
        print(f"{sigma:>6.3f} {twist:>12.4f} {targets[0]:>9.2f}   " + ", ".join(f"{x:.3f}" for x in mass)
              + f" {targets[1]:>12.2f}   " + ", ".join(f"{x:.3f}" for x in tidal))
        # the approach is from above, with a power-law correction
        for found, target in zip((mass, tidal), targets):
            ok &= all(target < y < x for x, y in zip(found, found[1:])) and found[-1] < target + 0.25
        ok &= all(row[6] < 2e-2 for row in rows)

    print(f"\nTest 4: logarithmic wall with Lambda = {cosmological:g}, L = 0.05 exp(-g kappa v). Rates in units of kappa.")
    print(f"{'g':>5} {'r_-':>8} {'kappa':>8} {'M_v/mu0':>9} {'pred.':>7} {'dlnW/dv':>9} {'pred.':>8} {'dlnR_VV/dv':>11} {'pred.':>8}  R_VV")
    for kind, law, g, r_minus, kappa, mu0, rows in results[15:17]:
        a, b = rows[-2], rows[-1]
        c = (r_minus / b[3]) ** 3
        w_rate = (b[5] - a[5]) / (b[0] - a[0]) / kappa
        t_rate = (b[4] - a[4]) / (b[0] - a[0]) / kappa
        pred = (1 - g, -(1 - g) * c, g - (1 - g) * c)
        ok &= abs(b[2] / mu0 - pred[0]) < 2e-3 and abs(w_rate - pred[1]) < 2e-3 and abs(t_rate - pred[2]) < 2e-3
        ok &= all(row[6] < 2e-2 for row in rows)
        verdict = "bounded" if t_rate < 0 else "diverges"
        print(f"{g:>5.2f} {r_minus:>8.4f} {kappa:>8.4f} {b[2] / mu0:>9.4f} {pred[0]:>7.4f} {w_rate:>9.4f} {pred[1]:>8.4f} "
              f"{t_rate:>11.4f} {pred[2]:>8.4f}  {verdict}")

    print("\nTest 5: logarithmic wall, steady flux L. Rates in units of kappa.")
    print(f"{'L':>7} {'M_v/mu0':>9} {'pred.':>6} {'change of a':>12} {'dlnW/dv':>9} {'pred.':>8} {'dlnR_VV/dv':>11}")
    for kind, law, flux, r_minus, kappa, mu0, rows in results[17:]:
        a, b = rows[-2], rows[-1]
        c = (r_minus / b[3]) ** 3
        w_rate = (b[5] - a[5]) / (b[0] - a[0]) / kappa
        t_rate = (b[4] - a[4]) / (b[0] - a[0]) / kappa
        drift = b[2] / a[2] - 1  # a = M_v / L, so this is the change of the blueshift factor over the last interval
        tolerance = 300 * flux  # the mass on the first ray grows by 188 L, which moves kappa and r_- a little
        ok &= abs(b[2] / mu0 - 1) < tolerance and abs(drift) < tolerance / 5
        ok &= abs(w_rate + c) < tolerance and abs(t_rate - w_rate) < 1e-3 and all(row[6] < 2e-2 for row in rows)
        print(f"{flux:>7.0e} {b[2] / mu0:>9.4f} {1:>6.0f} {drift:>12.1e} {w_rate:>9.4f} {-c:>8.4f} {t_rate:>11.4f}")

    print("\nPASS" if ok else "\nFAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
