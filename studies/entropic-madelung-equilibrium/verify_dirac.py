"""Checks for DIRAC.md: a Dirac field in place of the scalar wave. Requires sympy 1.14.0 and numpy."""

import sys
from concurrent.futures import ProcessPoolExecutor

import numpy as np
import sympy as sp

# Dirac matrices, signature (-+++): gamma^a gamma^b + gamma^b gamma^a = 2 eta^{ab}, chiral basis
ZERO, ONE = sp.zeros(2), sp.eye(2)
PAULI = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.Matrix([[1, 0], [0, -1]])]
GAMMA = [sp.I * sp.Matrix(sp.BlockMatrix([[ZERO, ONE], [ONE, ZERO]]))]
GAMMA += [sp.I * sp.Matrix(sp.BlockMatrix([[ZERO, s], [-s, ZERO]])) for s in PAULI]
ETA = sp.diag(-1, 1, 1, 1)


def magnetic_moments():
    """g of a slow Dirac wave with no winding, and of a scalar wave with winding one."""
    x, y, z = xyz = sp.symbols("x y z", real=True)
    m, e = sp.symbols("m e", positive=True)
    whole = lambda q: sp.simplify(sp.integrate(sp.integrate(sp.integrate(
        sp.expand(q), (x, -sp.oo, sp.oo)), (y, -sp.oo, sp.oo)), (z, -sp.oo, sp.oo)))
    ratio = lambda moment, spin, norm: sp.simplify(2 * (m * norm) * moment / (e * norm * spin))
    values = []
    for shape in (sp.exp(-(x**2 + y**2 + z**2) / 2), (1 + x**2 + 3 * z**2) * sp.exp(-(x**2 + y**2 + 2 * z**2) / 2)):
        up = sp.Matrix([shape, 0])  # upper components; lower ones are sigma.p up/(2m)
        low = sum((PAULI[i] * up.diff(xyz[i]) for i in range(3)), sp.zeros(2, 1)) * -sp.I / (2 * m)
        current = [e * sp.simplify((up.H * PAULI[i] * low + low.H * PAULI[i] * up)[0]) for i in range(3)]
        norm = whole(shape**2)
        values.append(ratio(whole(x * current[1] - y * current[0]) / 2, norm / 2, norm))
    wave = (x + sp.I * y) * sp.exp(-(x**2 + y**2 + z**2) / 2)
    flow = [sp.simplify(sp.im(sp.expand(sp.conjugate(wave) * wave.diff(q)))) for q in xyz]  # mass flow
    spin = whole(x * flow[1] - y * flow[0])
    norm = whole(sp.expand(sp.conjugate(wave) * wave))
    values.append(ratio(e * spin / (2 * m), spin, norm))
    print("g of two Dirac waves and one scalar wave:", values, " scalar spin per particle:", spin / norm)
    return values == [2, 2, 1] and spin == norm


def separation():
    """For the rotating metric with ANY Delta(r), the spin connection is removed by a diagonal factor.

    With psi = Delta^(-1/4) sin^(-1/2) diag(...) phi the equation splits into r and theta parts,
    and the mass term becomes m (r + i a cos(theta)) on one chirality and its conjugate on the other."""
    r, th, a = sp.symbols("r theta a", positive=True)
    delta = sp.Function("Delta", positive=True)(r)
    s, c = sp.sin(th), sp.cos(th)
    root = sp.sqrt(r**2 + a**2 * c**2)
    # Carter frame, components along (t, r, theta, phi)
    frame = sp.Matrix([[(r**2 + a**2) / sp.sqrt(delta), 0, 0, a / sp.sqrt(delta)], [0, sp.sqrt(delta), 0, 0],
                       [0, 0, 1, 0], [a * s, 0, 0, 1 / s]]) / root
    inverse, coords = frame.inv(), (None, r, th, None)
    along = lambda i, q: sum((frame[i, k] * sp.diff(q, coords[k]) for k in (1, 2)), sp.S(0))
    point = {r: sp.Rational(17, 10), th: sp.Rational(7, 10), a: sp.Rational(3, 5)}
    data = {sp.diff(delta, r): sp.Rational(13, 11), delta: sp.Rational(9, 7)}  # arbitrary values
    number = lambda q: sp.N(q.subs(data).subs(point), 30)
    bracket = [[[number(sum((along(i, frame[j, k]) - along(j, frame[i, k])) * inverse[k, n] for k in range(4)))
                 for n in range(4)] for j in range(4)] for i in range(4)]
    low = lambda i, j, k: bracket[i][j][k] * ETA[k, k]
    omega = lambda n, i, j: (low(n, j, i) + low(i, j, n) - low(n, i, j)) / 2  # <E_i, D_n E_j>
    total = sp.zeros(4)
    for n in range(4):
        for i in range(4):
            for j in range(4):
                if i != j:
                    total += omega(n, i, j) * GAMMA[n] * GAMMA[i] * GAMMA[j] / 4
    good = []
    for sign in (1, -1):
        z = r + sign * sp.I * a * c
        diagonal = sp.diag(z, z, sp.conjugate(z), sp.conjugate(z)).applyfunc(lambda q: q ** sp.Rational(-1, 2) if q else 0)
        factor = diagonal * delta ** sp.Rational(-1, 4) * s ** sp.Rational(-1, 2)
        change = GAMMA[1] * factor.applyfunc(lambda q: along(1, q)) + GAMMA[2] * factor.applyfunc(lambda q: along(2, q))
        left = change.applyfunc(number) + (total * factor.applyfunc(number))
        good.append(max(abs(complex(q)) for q in left) < 1e-20)
    return sorted(good) == [False, True]


def flux():
    """The separated radial pair conserves |R1|^2 - |R2|^2 for any K(r) and Delta(r)."""
    r, m, lam = sp.symbols("r m lambda", real=True)
    k, root = sp.Function("K", real=True)(r), sp.Function("sqrtDelta", real=True)(r)
    parts = sp.symbols("a1 b1 a2 b2", real=True)
    one, two = parts[0] + sp.I * parts[1], parts[2] + sp.I * parts[3]
    d_one = -sp.I * k / root**2 * one + (lam + sp.I * m * r) / root * two
    d_two = sp.I * k / root**2 * two + (lam - sp.I * m * r) / root * one
    change = lambda q, dq: sp.expand(sp.re(sp.expand(2 * sp.conjugate(q) * dq)))
    return sp.simplify(change(one, d_one) - change(two, d_two)) == 0


# Einstein-Dirac solitons: two fermions with opposite spins (Finster, Smoller and Yau), G = hbar = c = 1


def slope(r, y, m):
    a, b, metric, t, _ = y
    root, density = max(metric, 1e-9) ** 0.5, a * a + b * b
    source = 16 * np.pi * t * t * density
    pressure = 32 * np.pi / r * t * a * b + 16 * np.pi * m * t * (a * a - b * b)
    return np.array([(a / r - (t + m) * b) / root, ((t - m) * a - b / r) / root, (1 - metric - source) / r,
                     t / (2 * r * metric) * (metric - 1 - source + pressure), 4 * np.pi * density * t / root])


def shoot(start, m, h):
    """Integrate outwards with frequency 1. Return which component changes sign first, and the profile."""
    r = 1e-3
    y = np.array([start * r, (1 - m) * start * r * r / 3, 1.0, 1.0, 0.0])
    radii, values = [r], [y]
    while r < 200:
        step = min(h * (1 + 10 * r), 12 * h)
        k1 = slope(r, y, m)
        k2 = slope(r + step / 2, y + step / 2 * k1, m)
        k3 = slope(r + step / 2, y + step / 2 * k2, m)
        k4 = slope(r + step, y + step * k3, m)
        y, r = y + step / 6 * (k1 + 2 * k2 + 2 * k3 + k4), r + step
        radii.append(r)
        values.append(y)
        if y[0] < 0:
            return 1, radii, values
        if y[1] < 0:
            break
    return -1, radii, values


def soliton(task):
    start, h = task
    masses = np.linspace(0.999, 0.3, 50)
    first = shoot(start, masses[0], 3 * h)[0]
    high, low = next((p, q) for p, q in zip(masses, masses[1:]) if shoot(start, q, 3 * h)[0] != first)
    for _ in range(46):
        mid = (low + high) / 2
        low, high = (low, mid) if shoot(start, mid, h)[0] == first else (mid, high)
    _, r, y = shoot(start, low, h)
    r, y = np.array(r), np.array(y)
    density = y[:, 0] ** 2 + y[:, 1] ** 2
    peak = density.argmax()
    end = peak + density[peak:].argmin() + 1  # drop the growing tail
    r, y = r[:end], y[:end]
    unit = y[-1, 4] ** 0.5  # rescale to one particle per state and unit lapse at infinity
    metric = y[:, 2]
    fermion, frequency = low * unit, y[-1, 3] * metric[-1] ** 0.5 * unit
    mass = r[-1] / 2 * (1 - metric[-1]) / unit
    curvature = (1 - metric) / r**2 * unit**2
    keep = r > 0.02
    healthy = 1 + np.gradient(curvature[keep], np.log(r[keep]))  # T'/h' for the logarithm with beta = 1
    half = np.interp(0.5 * y[-1, 4], y[:, 4], r) / unit
    return fermion, mass, (fermion - frequency) / fermion**5, half, curvature.max(), healthy.min()


def solitons():
    starts = (0.001, 0.003, 0.01, 0.02, 0.04, 0.06, 0.08)
    with ProcessPoolExecutor() as pool:
        rows = list(pool.map(soliton, [(s, 0.004) for s in starts] + [(0.04, 0.002)]))
    print("fermion mass, total mass, binding/m^5, half-mass radius, largest curvature, least T'/h' (Planck units, beta = 1)")
    for row in rows[:-1]:
        print("  " + "".join(f"{q:11.4g}" for q in row))
    table = np.array(rows[:-1])
    weak, totals = table[:, 2], table[:, 1]
    newton = 4 * 0.16277  # Schrodinger-Newton ground state, with two particles as the source
    return (np.allclose(rows[4], rows[-1], rtol=1e-4) and weak[0] / newton < 1.015 and np.all(np.diff(weak[:4]) > 0)
            and totals.argmax() == 5 and abs(totals.max() - 1.17) < 0.01 and table[:6, 5].min() > 0.97)


CHECKS = {
    "g = 2 and spin 1/2 without winding; scalar wave g = 1": magnetic_moments,
    "Dirac equation separates for any Delta(r)": separation,
    "radial flux is conserved": flux,
    "Einstein-Dirac solitons": solitons,
}


def main():
    results = {name: bool(check()) for name, check in CHECKS.items()}
    for name, ok in results.items():
        print("PASS" if ok else "FAIL", name)
    return 0 if all(results.values()) else 1


if __name__ == "__main__":
    sys.exit(main())
