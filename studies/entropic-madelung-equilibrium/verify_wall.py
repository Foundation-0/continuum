"""Computer-algebra checks for REPAIRED_WALL.md and ROTATION.md. Requires sympy 1.14.0. Prints canonical JSON."""

import json
import random
import sys
from concurrent.futures import ProcessPoolExecutor

import sympy as sp
from sympy import Rational, diff, exp, log, simplify, sqrt, symbols

r, M, b, a, p, L, K, y = symbols("r M beta a p L K y", positive=True)


def wall():
    """Static solution for the logarithm: W, F = -f and g = -f_r, all at (r, M)."""
    w = exp(-2 * b * M / r**3)
    big_f = r**2 / b * (1 - w) - 1
    return w, big_f, diff(big_f, r)


def zero(*expressions):
    return all(simplify(e) == 0 for e in expressions)


def static_solution():
    w, big_f, _ = wall()
    psi = (1 + big_f) / r**2
    z = symbols("z")
    h = -log(1 - b * z) / b
    field = sp.expand_log(h.subs(z, simplify(psi)), force=True) - 2 * M / r**3
    far = sp.series(-big_f, b, 0, 2).removeO() - (1 - 2 * M / r + 2 * b * M**2 / r**4)
    return zero(field, 1 / diff(h, z) - (1 - b * z), far)


def curvature_bounds():
    f = -wall()[1]
    scaled = [simplify(b * c.subs(M, y * r**3 / (2 * b))) for c in (diff(f, r, 2), diff(f, r) / r, (1 - f) / r**2)]
    free = all(c.free_symbols <= {y} for c in scaled)
    return free and [sp.limit(c, y, 0) for c in scaled] == [0, 0, 0] and [sp.limit(c, y, sp.oo) for c in scaled] == [-2, -2, 1]


def first_law():
    rp = symbols("r_p", positive=True)
    mass = -(rp**3 / (2 * b)) * log(1 - b / rp**2)
    temperature = simplify(diff(-wall()[1], r).subs(M, mass).subs(r, rp)) / (4 * sp.pi)
    entropy = sp.pi * rp**2 + sp.pi * b * log(rp**2 - b)
    return zero(diff(mass, rp) - temperature * diff(entropy, rp))


def reduced_system():
    """Double-null equations for an arbitrary h imply the first-order system."""
    u, v = symbols("u v")
    rr, s = sp.Function("r")(u, v), sp.Function("s")(u, v)
    lv, ku = sp.Function("L")(v), sp.Function("K")(u)
    h, hp = symbols("h hp")  # h(psi) and h'(psi) at the point
    ru, rv = diff(rr, u), diff(rr, v)
    psi = (1 + 4 * exp(-2 * s) * ru * rv) / rr**2
    second = {
        diff(rr, u, v): -exp(2 * s) * rr / (4 * hp) * (3 * h - 2 * psi * hp),
        diff(rr, (v, 2)): 2 * diff(s, v) * rv - lv / (rr * hp),
        diff(rr, (u, 2)): 2 * diff(s, u) * ru - ku / (rr * hp),
    }
    big_f = 4 * exp(-2 * s) * ru * rv
    aa = big_f / (-2 * rv)
    fr = -2 * rr * psi + 3 * rr * h / hp
    mass_d = lambda x: (3 * rr**2 * diff(rr, x) * h / 2 + rr**3 / 2 * hp * diff(psi, x)).subs(second)
    good = zero(
        mass_d(v) - lv * aa,
        mass_d(u) - ku * big_f / (-2 * ru),
        -second[diff(rr, u, v)] - fr * ru * rv / big_f,
        diff(aa, u).subs(second) / aa - ku / (rr * (-ru) * hp),
    )
    control = zero(mass_d(v) - 2 * lv * aa)
    return good and not control


def proof_identities():
    w, big_f, g = wall()
    yy = 2 * b * M / r**3
    d_v = lambda q: diff(q, r) * (-big_f / (2 * a)) + diff(q, M) * L * a
    d_u = lambda q: diff(q, r) * (-p) + diff(q, M) * K * big_f / (2 * p)
    density = d_v(log(w / r)) + g / (2 * a)
    shape = 2 - 2 * exp(-y) - 3 * y * exp(-y)
    root = sp.nsolve(shape, y, 0.8)
    return (
        zero(
            diff(big_f, M) - 2 * w / r,
            g - r / b * shape.subs(y, yy),
            d_v(big_f) - (-g * big_f / (2 * a) + 2 * w * L * a / r),
            d_u(big_f) / a - big_f / a * K * w / (r * p) + g * p / a,
            density - (g - big_f * (3 * yy - 1) / r - 4 * b * L * a**2 / r**3) / (2 * a),
            d_v(yy) - (2 * b * L * a / r**3 + 3 * yy * big_f / (2 * a * r)),
            diff(shape, y) - (3 * y - 1) * exp(-y),
        )
        and Rational(1, 3) < root < 1
    )


def angular_coupling():
    """Identities behind section 3 of ROTATION.md, for an arbitrary h.

    G^{ab} = h' g^{ab} + h'' C^{ab}, with C^{ab} = (2/r)(D^a D^b r - g^{ab} Box r) - 2 psi g^{ab}.
    """
    psi, big_t = sp.Function("psi")(r), sp.Function("T")(r)
    slope = diff(1 - r**2 * psi, r).subs(diff(psi, r), -6 * M / (r**3 * big_t))
    static = zero(slope + 2 * r * (psi - 3 * M / (r**2 * big_t)))
    w = wall()[0]
    logarithm = zero(diff(r / w, r) * w - (1 - 6 * b * M / r**3))
    ru, rv, s, h, hp, hpp = symbols("r_u r_v s h hp hpp", real=True)
    guv = -2 * exp(-2 * s)
    x = (1 - 2 * guv * ru * rv) / r**2
    r_uv = -exp(2 * s) * r / (4 * hp) * (3 * h - 2 * x * hp)
    c_uv = guv * (-2 * guv * r_uv / r - 2 * x)
    c_uu, c_vv = (2 * guv**2 * (-flux / (r * hp)) / r for flux in (L, K))
    g_uv = hp * guv + hpp * c_uv
    ratio = 16 * exp(-4 * s) * hpp**2 * L * K / (r**4 * (hp**2 - 3 * h * hpp) ** 2)
    dust = zero(g_uv / guv - (hp - 3 * h * hpp / hp), hpp**2 * c_uu * c_vv / g_uv**2 - ratio)
    h_prime = big_t / r
    slope = (h_prime * r**4 * diff(1 / r**2 - psi, r)).subs(diff(psi, r), -6 * M / (r**4 * h_prime))
    relabelling = zero(slope - (6 * M - 2 * big_t))
    return static and logarithm and dust and relabelling


def de_sitter_limit():
    """With W = 0 the limiting equations r_V = 1 - r^2/beta, (ln p)_V = -2r/beta give de Sitter space."""
    big_f = r**2 / b - 1
    lnp_v = -diff(big_f, r)
    # metric -4p du dV + r^2 dOmega^2: Gauss curvature of the (u,V) part and the sphere curvature
    s_uv = diff(lnp_v, r) * (-p) / 2  # sigma = ln(4p)/2, d_u r = -p
    gauss = 4 * s_uv / (4 * p)  # K = 4 sigma_uV e^{-2 sigma} for -e^{2 sigma} du dV
    return zero(gauss - 1 / b, (1 + big_f) / r**2 - 1 / b)


def action(exponent):
    """Vary the reduced 2D Horndeski action for h = psi^n and compare with the double-null equations.

    The functional derivatives are exact. They are compared at random rational jets to 25 digits.
    """
    u, v, e = symbols("u v epsilon")
    n = symbols("n", positive=True) if exponent == "n" else sp.Integer(exponent)
    rr, s = sp.Function("r")(u, v), sp.Function("s")(u, v)
    guu, gvv, guv = (sp.Function(name)(u, v) for name in ("P", "Q", "T"))
    x = (u, v)
    base = -exp(2 * s) / 2
    metric = sp.Matrix([[e * guu, base * (1 + e * guv)], [base * (1 + e * guv), e * gvv]])

    def lin(q):
        return simplify(q.subs(e, 0).doit()) + e * simplify(diff(q, e).subs(e, 0).doit())

    root = sqrt(-metric.det())
    inv = metric.inv().applyfunc(lin)
    two = range(2)
    gam = [[[lin(sp.expand(sum(inv[i, l] * (diff(metric[l, j], x[k]) + diff(metric[l, k], x[j]) - diff(metric[j, k], x[l])) for l in two) / 2)) for k in two] for j in two] for i in two]
    ric = lambda j, k: sum(diff(gam[i][j][k], x[i]) - diff(gam[i][j][i], x[k]) + sum(gam[i][i][l] * gam[l][j][k] - gam[i][k][l] * gam[l][j][i] for l in two) for i in two)
    scalar = lin(sp.expand(sum(inv[j, k] * ric(j, k) for j in two for k in two)))
    hess = sp.Matrix(2, 2, lambda i, j: lin(sp.expand(diff(rr, x[i], x[j]) - sum(gam[l][i][j] * diff(rr, x[l]) for l in two))))
    mixed = (inv * hess).applyfunc(lambda q: lin(sp.expand(q)))
    box, square = lin(sp.expand(mixed.trace())), lin(sp.expand((mixed * mixed).trace()))
    grad = lin(sp.expand(sum(inv[i, j] * diff(rr, x[i]) * diff(rr, x[j]) for i in two for j in two)))

    xs, rs, q = symbols("X rho q", positive=True)
    psi_s = (1 - xs) / rs**2
    integral = n * q ** (n - 2) / (n - 2) if exponent == "n" else sp.integrate(n * q ** (n - 3), q)
    g2 = rs**2 * (3 - 2 * n) * psi_s**n
    g3 = 2 * rs * n * psi_s ** (n - 1)
    g4 = -(rs**2) * psi_s / 2 * integral.subs(q, psi_s)
    at = lambda w: w.subs({xs: grad, rs: rr})
    lagrangian = root * (at(g2) - box * at(g3) + scalar * at(g4) - 2 * at(diff(g4, xs)) * (box**2 - square))
    first = sp.expand(diff(lagrangian, e).subs(e, 0).doit())

    def vary(field):
        jets = {(i, j): diff(field, *([u] * i + [v] * j)) for i in range(3) for j in range(3) if 0 < i + j < 3}
        out = first.subs({d: 0 for d in jets.values()}).coeff(field)
        for (i, j), d in jets.items():
            out += (-1) ** (i + j) * diff(first.coeff(d), *([u] * i + [v] * j))
        return out

    psi = (1 + 4 * exp(-2 * s) * diff(rr, u) * diff(rr, v)) / rr**2
    h, hp = psi**n, n * psi ** (n - 1)
    pairs = [
        (vary(guu) / (exp(2 * s) / 2), 4 * exp(-2 * s) * rr * hp * diff(exp(-2 * s) * diff(rr, v), v)),
        (vary(guv), 2 * rr * hp * diff(rr, u, v) + exp(2 * s) * rr**2 / 2 * (3 * h - 2 * psi * hp)),
        (vary(guv), 2 * rr * hp * diff(rr, u, v) + exp(2 * s) * rr**2 / 2 * (2 * h - 2 * psi * hp)),  # control
    ]
    flat = [side.doit() for pair in pairs for side in pair]
    derivatives = sorted(set().union(*[q_.atoms(sp.Derivative) for q_ in flat]), key=lambda d: (-d.derivative_count, str(d)))
    names = {d: symbols(f"j{i}") for i, d in enumerate(derivatives)}
    flat = [q_.subs(names).subs({rr: symbols("r0"), s: symbols("s0")}) for q_ in flat]
    free = sorted(set().union(*[q_.free_symbols for q_ in flat]), key=str)
    rng, same = random.Random(1), [True, True, True]
    for _ in range(3):
        point = {q_: Rational(rng.randint(3, 30), rng.randint(20, 40)) for q_ in free}
        if exponent == "n":
            point[n] = Rational(7, 2)
        values = [sp.N(q_.subs(point), 40) for q_ in flat]
        for i in range(3):
            left, right = values[2 * i], values[2 * i + 1]
            same[i] = same[i] and abs(left - right) < 1e-25 * (abs(left) + abs(right))
    return same == [True, True, False]


CHECKS = {
    "action_n1": (action, "1"),
    "action_n2": (action, "2"),
    "action_n3": (action, "3"),
    "action_symbolic_n_at_7_over_2": (action, "n"),
    "angular_coupling": (angular_coupling,),
    "curvature_bounds": (curvature_bounds,),
    "de_sitter_limit": (de_sitter_limit,),
    "first_law": (first_law,),
    "proof_identities": (proof_identities,),
    "reduced_system_any_h": (reduced_system,),
    "static_solution": (static_solution,),
}


def main():
    with ProcessPoolExecutor() as pool:
        jobs = {name: pool.submit(call[0], *call[1:]) for name, call in CHECKS.items()}
        results = {name: bool(job.result()) for name, job in jobs.items()}
    ok = all(results.values())
    print(json.dumps({"checks": {k: "PASS" if v else "FAIL" for k, v in results.items()}, "ok": ok}, indent=2, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
