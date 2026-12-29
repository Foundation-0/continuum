"""Checks for TORSION.md: does the spin contact force of Einstein-Cartan theory stop mass inflation?

Requires sympy 1.14.0 and numpy."""

import itertools
import random
import sys
from concurrent.futures import ProcessPoolExecutor

import numpy as np
import sympy as sp


def contact_term():
    """Integrating out totally antisymmetric torsion K_abc = eps_abcd s^d leaves -(3/16) kappa A_a A^a.

    Three facts, signature (-+++): R = R0 - K_abc K^abc, K_abc K^abc = -6 s^2, and
    (1/4) K_abc g^a g^b g^c = (3/2) s_d g^d g5 up to the sign convention of g5."""
    eta = sp.diag(-1, 1, 1, 1)
    rng = random.Random(4)
    s = [sp.Integer(rng.randint(-9, 9)) for _ in range(4)]
    k = {idx: sum(sp.LeviCivita(*idx, d) * s[d] for d in range(4)) for idx in itertools.product(range(4), repeat=3)}
    square = sum(k[i] ** 2 * eta[i[0], i[0]] * eta[i[1], i[1]] * eta[i[2], i[2]] for i in k)
    norm = sum(eta[d, d] * s[d] ** 2 for d in range(4))
    # part of the scalar curvature quadratic in K: K^a_ae K^{eb}_b - K^a_de K^e_ab g^{bd}
    quadratic = -sum(k[a, d, e] * k[e, a, d] * eta[a, a] * eta[d, d] * eta[e, e] for a, d, e in k)
    zero, one = sp.zeros(2), sp.eye(2)
    pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.Matrix([[1, 0], [0, -1]])]
    block = lambda p, q: sp.Matrix(sp.BlockMatrix([[zero, p], [q, zero]])) * sp.I
    gamma = [block(one, one)] + [block(q, -q) for q in pauli]
    five = sp.diag(1, 1, -1, -1)
    slash = sum((k[i] * gamma[i[0]] * gamma[i[1]] * gamma[i[2]] for i in k), sp.zeros(4)) / 4
    axial = sum((eta[d, d] * s[d] * gamma[d] for d in range(4)), sp.zeros(4)) * five * sp.Rational(3, 2)
    spinor = any((slash - unit * axial).applyfunc(sp.expand) == sp.zeros(4) for unit in (1, -1, sp.I, -sp.I))
    kappa, x, big_a = sp.symbols("kappa x A", real=True)
    action = 6 * x**2 / (2 * kappa) + sp.Rational(3, 2) * x * big_a
    best = sp.solve(sp.diff(action, x), x)[0]
    left = sp.simplify(action.subs(x, best) + sp.Rational(3, 16) * kappa * big_a**2)
    return square == -6 * norm and quadratic == -square and spinor and left == 0


def field_equations():
    """Crossing null streams with contact stress g (A_a A_b - g_ab A^2/2): the uv part cancels, a sideways
    pressure remains, and energy conservation gives L_u = -lam r_v n k / r^3 and K_v = -lam r_u n k / r^3."""
    u, v, th, g = sp.symbols("u v theta g")
    r, s = sp.Function("r", positive=True)(u, v), sp.Function("sigma", real=True)(u, v)
    n, k = sp.Function("n")(v), sp.Function("k")(u)
    big_l, big_k = sp.Function("L")(u, v), sp.Function("K")(u, v)
    coords = (u, v, th, sp.Symbol("phi"))
    metric = sp.zeros(4)
    metric[0, 1] = metric[1, 0] = -sp.exp(2 * s) / 2
    metric[2, 2], metric[3, 3] = r**2, r**2 * sp.sin(th) ** 2
    inverse = metric.inv()
    current = [k / r**2, n / r**2, 0, 0]  # conserved: d_u(r^2 j_v) = d_v(r^2 j_u) = 0
    square = sum(inverse[i, j] * current[i] * current[j] for i in range(4) for j in range(4))
    contact = sp.Matrix(4, 4, lambda i, j: g * (current[i] * current[j] - metric[i, j] * square / 2))
    contact[0, 0] = contact[1, 1] = 0  # absorbed in the fluxes K and L
    stress = contact.copy()
    stress[0, 0], stress[1, 1] = big_k / (4 * sp.pi * r**2), big_l / (4 * sp.pi * r**2)
    mixed = inverse * stress
    volume = sp.exp(2 * s) / 2 * r**2 * sp.sin(th)
    raised = inverse * stress * inverse

    def divergence(b):
        flow = sum(sp.diff(volume * mixed[i, b], coords[i]) for i in range(4)) / volume
        return flow - sum(raised[i, j] * sp.diff(metric[i, j], coords[b]) for i in range(4) for j in range(4)) / 2

    lam = 8 * sp.pi * g
    pressure = sp.simplify(contact[2, 2] / r**2)
    down = sp.solve(divergence(1), sp.diff(big_l, u))[0]
    across = sp.solve(divergence(0), sp.diff(big_k, v))[0]
    return (sp.simplify(contact[0, 1]) == 0 and sp.simplify(pressure - 2 * g * sp.exp(-2 * s) * n * k / r**4) == 0
            and sp.simplify(down + lam * sp.diff(r, v) * n * k / r**3) == 0
            and sp.simplify(across + lam * sp.diff(r, u) * n * k / r**3) == 0)


MASS, CHARGE2 = 1.0, 0.9
FLUX_IN, POWER, FLUX_OUT = 1.0, 4.0, 0.05
V_START, V_END, P_START = 12.0, 40.0, 0.02
INNER = MASS - (MASS**2 - CHARGE2) ** 0.5
KAPPA = (MASS**2 - CHARGE2) ** 0.5 / INNER**2


def evolve(task):
    """Charged black hole in general relativity, crossing fluxes, contact strength lam. As inner_horizon.py, but
    with L(u, v) and K(u, v) changed by the contact pressure."""
    lam, dx = task
    dv = 0.02
    ingoing = lambda t: FLUX_IN * t**-POWER
    first_mass = lambda t: MASS - FLUX_IN * t ** (1 - POWER) / (POWER - 1)
    f_of = lambda r, m: 1 - 2 * m / r + CHARGE2 / r**2
    r0, t, step = INNER + 0.02, 5.0, (V_START - 5.0) / 4000
    slope = lambda r, t: f_of(r, first_mass(t)) / 2
    for _ in range(4000):
        k1 = slope(r0, t)
        k2 = slope(r0 + step * k1 / 2, t + step / 2)
        k3 = slope(r0 + step * k2 / 2, t + step / 2)
        r0, t = r0 + step * (k1 + 2 * k2 + 2 * k3 + slope(r0 + step * k3, t + step)) / 6, t + step
    x = np.concatenate([[-np.inf], np.arange(-int((1.3 * KAPPA * (V_END - V_START) + 40) / dx), 1) * dx])
    jac = np.exp(np.where(np.isinf(x), -745.0, x))  # u - u0

    def integrate(g):
        out = np.zeros_like(g)
        out[1] = g[1]
        out[2:] = g[1] + np.cumsum((g[1:-1] + g[2:]) / 2) * dx
        return out

    r, lnp = r0 - P_START * np.exp(x), np.full_like(x, np.log(P_START))
    m, out = np.full_like(x, first_mass(V_START)), np.full_like(x, FLUX_OUT)
    for _ in range(200):
        m = first_mass(V_START) + integrate(-FLUX_OUT * f_of(r, m) * jac / (2 * P_START))

    def rates(t, r, m, lnp, out):
        big_f, p = -f_of(r, m), np.exp(lnp)
        a = np.exp(integrate(out / (r * p) * jac))
        q = big_f / (2 * a)
        source = lam * ingoing(t) * FLUX_OUT / r**3
        flux = ingoing(t) + integrate(source * q * jac)
        return np.array([-q, flux * a, (2 * m / r**2 - 2 * CHARGE2 / r**3) / (2 * a), source * p]), a, flux, big_f

    state, rows = np.array([r, m, lnp, out]), []
    total = int(round((V_END - V_START) / dv))
    for i in range(total + 1):
        t = V_START + i * dv
        if i % (total // 4) == 0:
            _, a, flux, _ = rates(t, *state)
            density = lam * ingoing(t) * FLUX_OUT * a[-1] / (state[0, -1] ** 4 * np.exp(state[2, -1]))
            rows.append((t, state[1, -1], flux[-1] / ingoing(t), state[3, -1] / FLUX_OUT, density, flux[-1] * a[-1]))
        if i == total:
            break
        k1 = rates(t, *state)[0]
        k2 = rates(t + dv / 2, *(state + dv / 2 * k1))[0]
        k3 = rates(t + dv / 2, *(state + dv / 2 * k2))[0]
        k4 = rates(t + dv, *(state + dv * k3))[0]
        state = state + dv * (k1 + 2 * k2 + 2 * k3 + k4) / 6
    return rows


def mass_inflation():
    strengths = (0.0, 100.0, -100.0, 1000.0, -1000.0)
    with ProcessPoolExecutor() as pool:
        runs = list(pool.map(evolve, [(lam, 0.05) for lam in strengths] + [(1000.0, 0.1)]))
    ok = abs(runs[3][-1][1] / runs[5][-1][1] - 1) < 2e-2
    print(f"r_- = {INNER:.4f}, kappa = {KAPPA:.4f}. Columns: v, M, L/L0, K/K0, 8 pi x contact pressure, for the last ray")
    for lam, rows in zip(strengths, runs):
        print(f"lam = {lam:g}")
        for row in rows:
            print("  %6.2f %12.5g %9.6f %9.6f %12.4g" % row[:5])
        (t1, *_, rate1), (t2, *_, rate2) = rows[-2], rows[-1]
        growth, expected = np.log(rate2 / rate1) / (t2 - t1), KAPPA - POWER * np.log(t2 / t1) / (t2 - t1)
        print(f"  growth rate of M_v {growth:.4f}, without torsion {expected:.4f}")
        ok = ok and abs(growth / expected - 1) < 1e-2
        ok = ok and abs(rows[-1][2] - 1) < 1e-2
    return ok


CHECKS = {
    "contact term from torsion": contact_term,
    "field equations with contact pressure": field_equations,
    "mass inflation with torsion of either sign": mass_inflation,
}


def main():
    results = {name: bool(check()) for name, check in CHECKS.items()}
    for name, ok in results.items():
        print("PASS" if ok else "FAIL", name)
    return 0 if all(results.values()) else 1


if __name__ == "__main__":
    sys.exit(main())
