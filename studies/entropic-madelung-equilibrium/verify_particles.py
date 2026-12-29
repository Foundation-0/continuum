"""Checks for PARTICLES.md: charge, spin and point-like particles. Requires sympy 1.14.0 and numpy."""

import sys

import numpy as np
import sympy as sp

r, M, Q, a, b, lam = sp.symbols("r M Q a beta lambda", positive=True)
H = 2 * M / r**3 - Q**2 / r**4
psi = sp.Function("psi")(r)  # any wall: h(psi) = H, so h' = H_r / psi_r
h_prime = sp.diff(H, r) / sp.diff(psi, r)
f = 1 - r**2 * psi


def zero(*expressions):
    return all(sp.simplify(sp.expand(e.doit())) == 0 for e in expressions)


def spin_equations():
    """First-order equations for frame dragging w and magnetic potential al sin^2(theta).

    Obtained from -sqrt(-g) F^2 on the rotating metric plus the twist term Z r^4 w'^2 sin^3 / 2."""
    theta, e = sp.symbols("theta epsilon")
    x = (sp.Symbol("t"), r, theta, sp.Symbol("phi"))
    lapse, w, al, at, z = [sp.Function(n)(r) for n in ("lapse", "w", "al", "at", "Z")]
    s = sp.sin(theta)
    g = sp.diag(-lapse, 1 / lapse, r**2, r**2 * s**2)
    g[0, 0] += e**2 * w**2 * r**2 * s**2
    g[0, 3] = g[3, 0] = -e * w * r**2 * s**2
    potential = [at, 0, 0, e * al * s**2]
    field = sp.Matrix(4, 4, lambda i, j: sp.diff(potential[j], x[i]) - sp.diff(potential[i], x[j]))
    inverse = g.inv().applyfunc(sp.simplify)
    raised = inverse * field * inverse.T
    square = sp.simplify(sum(field[i, j] * raised[i, j] for i in range(4) for j in range(4)))
    second = sp.diff(-(r**2) * s * square, e, 2).subs(e, 0) / 2 + r**4 * s**3 * z * sp.diff(w, r) ** 2 / 2
    action = sp.integrate(sp.expand(sp.simplify(second)), (theta, 0, sp.pi))
    vary = lambda q: sp.diff(action, q) - sp.diff(sp.diff(action, sp.diff(q, r)), r)
    return [vary(q) for q in (w, al)], (lapse, w, al, at, z)


def gyromagnetic_ratio():
    """w = a psi and al = a Q / r solve them for every wall. J = aM and moment aQ then give g = 2."""
    equations, (lapse, w, al, at, z) = spin_equations()
    fill = lambda sign: {lapse: f, w: a * psi, al: sign * a * Q / r, at: -Q / r, z: h_prime}
    right = [q.subs(fill(1)).doit() for q in equations]
    wrong = [q.subs(fill(-1)).doit() for q in equations]
    return zero(*right) and not zero(*wrong)


def charged_identity():
    """(h' r^4 (f/r^2)')' = -2 T' + 4 Q^2/r^2 with T = r h', for every wall."""
    return zero(sp.diff(h_prime * r**4 * sp.diff(f / r**2, r), r) + 2 * sp.diff(r * h_prime, r) - 4 * Q**2 / r**2)


def charge_threshold():
    """Logarithm: T'/h' = 1 + beta r H_r, positive for all r exactly when Q^6 > (2187/1024) beta M^4."""
    big_t = r * sp.exp(b * H)
    ratio = 1 + b * r * sp.diff(H, r)
    x = sp.Symbol("x", positive=True)
    worst = 6 * M * x**3 - 4 * Q**2 * x**4
    top = sp.solve(sp.diff(worst, x), x)
    return (zero(sp.diff(big_t, r) / sp.exp(b * H) - ratio, ratio.subs(r, 1 / x) - (1 - b * worst))
            and len(top) == 1 and zero(worst.subs(x, top[0]) - sp.Rational(2187, 1024) * M**4 / Q**6))


def soft_wall_exponent():
    """d ln T/d ln r = 1 - sigma (3 - Q^2/(2Mr - Q^2)) for any coupling w(H) = 1/h', sigma = -d ln w/d ln H."""
    x, w = sp.Symbol("x"), sp.Function("w")
    sigma = -H * sp.diff(w(x), x).subs(x, H) / w(H)
    slope = r * sp.diff(sp.log(r / w(H)), r)
    return zero(slope - 1 + sigma * (3 - Q**2 / (2 * M * r - Q**2)))


def known_charged_modes():
    """With Z = T' = 1 the coupled modes used below reduce to Moncrief's for Reissner-Nordstrom."""
    u, al = sp.Function("u")(r), sp.Function("al")(r)
    rn = 1 - 2 * M / r + Q**2 / r**2
    phi = 2 * sp.sqrt(lam) * r * u
    twist = (r**2 * sp.diff(rn * sp.diff(phi, r) / r**2, r) - lam * (phi + 4 * Q * al) / r**2) / (2 * sp.sqrt(lam) * r)
    first = sp.expand(sp.simplify(sp.diff(rn * sp.diff(u, r), r) - twist))
    second = sp.expand(((lam + 2) / r**2 + 4 * Q**2 / r**4) * al + Q * phi / r**4)
    common = (lam + 2) / r**2 + 4 * Q**2 / r**4
    off = 2 * Q * sp.sqrt(lam) / r**3
    return zero(first.coeff(u) - common + 6 * M / r**3, first.coeff(al) - off, second.coeff(u) - off, second.coeff(al) - common)


def healthy_charged_black_hole():
    """Two horizons and T' > 0 everywhere, for the logarithm."""
    m, q, beta = 1.0, 0.9, 0.2
    x = np.geomspace(0.2, 60, 200000)
    source = 2 * m / x**3 - q**2 / x**4
    metric = 1 + x**2 * np.expm1(-beta * source) / beta
    speed = 1 + beta * (4 * q**2 / x**4 - 6 * m / x**3)
    horizons = x[np.nonzero(np.diff(np.sign(metric)))[0]]
    inner = horizons[0]
    limit = inner**3 / (6 * beta) + 2 * q**2 / (3 * inner)
    print(f"charged black hole M=1, Q=0.9, beta=0.2: horizons {horizons.round(3)}, least T'/h' {speed.min():.3f}, "
          f"bad at the inner horizon once the local mass exceeds {limit:.3f}")
    return len(horizons) == 2 and speed.min() > 0.15


# psi(H) and T'/h' = 1 - r H_r psi''/psi' for walls bounded on both sides, and for the logarithm
WALLS = {
    "atanh": (np.tanh, lambda s: -2 * np.tanh(s)),
    "root": (lambda s: s / np.sqrt(1 + s * s), lambda s: -3 * s / (1 + s * s)),
    "logarithm": (lambda s: -np.expm1(-s), lambda s: -np.ones_like(s)),
}


def point_particles():
    """A wall that bounds the curvature of a point source has T' < 0 near it. The logarithm leaves a point charge unbounded."""
    x = np.geomspace(0.25, 40, 100000)
    ok = True
    for name, (curvature, log_slope) in WALLS.items():
        for m, q in ((0.3, 0.0), (0.02, 0.3)):  # neutral and charged, both without a horizon, beta = 1
            source, slope = 2 * m / x**3 - q**2 / x**4, 4 * q**2 / x**4 - 6 * m / x**3
            bounded = np.abs(curvature(source)).max() <= 1
            healthy = (1 - slope * log_slope(source)).min() > 0
            no_horizon = (1 - x**2 * curvature(source)).min() > 0
            expected = (False, True) if name == "logarithm" and q else (True, False)
            ok = ok and no_horizon and (bounded, healthy) == expected
    return ok


def particle_growth():
    """Fastest growing coupled mode near a point particle (atanh wall, beta = 1), in a box where T' < 0.

    Growth rate squared over (l-1)(l+2) must approach max f |T'/h'| / r^2 as l grows."""
    ok = True
    for m, q in ((0.3, 0.0), (0.02, 0.3)):
        source = lambda x: 2 * m / x**3 - q**2 / x**4
        metric = lambda x: 1 - x**2 * np.tanh(source(x))
        z = lambda x: np.cosh(source(x)) ** 2
        speed = lambda x: 1 + 2 * (4 * q**2 / x**4 - 6 * m / x**3) * np.tanh(source(x))
        x = np.linspace(0.3, 5, 100000)
        edge = x[speed(x) < 0].max()
        grid = np.linspace(0.7 * edge, 0.95 * edge, 402)
        step, y, mid = grid[1] - grid[0], grid[1:-1], (grid[1:] + grid[:-1]) / 2

        def wave(weight):  # (f / weight) d_r (f weight d_r)
            p = metric(mid) * weight(mid)
            matrix = np.diag(-(p[1:] + p[:-1])) + np.diag(p[1:-1], 1) + np.diag(p[1:-1], -1)
            return matrix * (metric(y) / weight(y))[:, None] / step**2

        limit = (-metric(y) * speed(y) / y**2).max()
        rates = []
        for scale in (1e2, 1e4, 1e6):
            root = np.sqrt(scale)
            twist = wave(lambda s: 1 / np.abs(s**2 * z(s) * speed(s))) - np.diag(metric(y) * speed(y) * scale / y**2)
            light = wave(np.ones_like) - np.diag(metric(y) * ((scale + 2) / y**2 + 4 * q**2 / (z(y) * y**4)))
            mix = -np.diag(metric(y) * speed(y) * 4 * q * root / y**2), -np.diag(metric(y) * q * root / (z(y) * y**4))
            rates.append(np.linalg.eigvals(np.block([[twist, mix[0]], [mix[1], light]])).real.max() / scale)
        print(f"point particle M={m}, Q={q}: rate^2/((l-1)(l+2)) = {', '.join(f'{v:.2f}' for v in rates)} -> {limit:.2f}")
        ok = ok and rates[0] < rates[1] < rates[2] < limit and rates[2] > 0.95 * limit
    return ok


def electron_numbers():
    charge, mass = 137.035999**-0.5, 4.18546e-23  # Planck units
    wall = (1024 / 2187 * charge**6 / mass**4) ** 0.5 * 1.616255e-35
    size = 6 * mass**4
    print(f"electron: point charge has T' > 0 for sqrt(beta) below {wall:.1e} m; "
          f"6 beta M/R^3 = {size:.0e} at its Compton size for beta = 1 Planck length squared")
    return wall > 1e6 and size < 1e-88


CHECKS = {
    "g = 2 at first order in spin, for every wall": gyromagnetic_ratio,
    "identity with charge": charged_identity,
    "charge threshold for healthy modes": charge_threshold,
    "soft walls with charge": soft_wall_exponent,
    "coupled modes reduce to Reissner-Nordstrom": known_charged_modes,
    "charged black hole with two horizons and healthy modes": healthy_charged_black_hole,
    "point particles: bounded curvature or healthy modes, not both": point_particles,
    "point particles: growth rate": particle_growth,
    "electron numbers": electron_numbers,
}


def main():
    results = {name: bool(check()) for name, check in CHECKS.items()}
    for name, ok in results.items():
        print("PASS" if ok else "FAIL", name)
    return 0 if all(results.values()) else 1


if __name__ == "__main__":
    sys.exit(main())
