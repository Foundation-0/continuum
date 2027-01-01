#!/usr/bin/env python3
"""Exact symbolic checks behind THEOREM.md (sympy only; the strings under `shifted_*` are 6-digit numerics).

Each check returns a JSON-able dict of booleans / exact strings.  A check passes
when every boolean in it is True; negative controls are phrased so that True
means "the wrong statement was correctly rejected".  Output is canonical JSON.
"""
import json
import sys
from concurrent.futures import ProcessPoolExecutor

from sympy import (Dummy, Function, I, Matrix, Poly, Rational, cancel, diag, diff, discriminant, exp, expand,
                   eye, factor, log, series, simplify, sqrt, symbols, together, zeros)
from sympy.calculus.euler import euler_equations

al, be = symbols("alpha beta", positive=True)


# ---------------------------------------------------------------- geometry
def christoffel(g, xs):
    n = len(xs)
    gi = g.inv().applyfunc(cancel)
    dg = [g.diff(q) for q in xs]
    return gi, [[[cancel(sum(gi[i, l] * (dg[k][l, j] + dg[j][l, k] - dg[l][j, k]) for l in range(n)) / 2)
                  for k in range(n)] for j in range(n)] for i in range(n)]


def ricci_mixed(g, xs):
    n = len(xs)
    gi, G = christoffel(g, xs)
    R = zeros(n)
    for j in range(n):
        for k in range(j, n):
            R[j, k] = R[k, j] = cancel(together(sum(
                diff(G[i][j][k], xs[i]) - diff(G[i][j][i], xs[k])
                + sum(G[i][i][l] * G[l][j][k] - G[i][k][l] * G[l][j][i] for l in range(n)) for i in range(n))))
    return (gi * R).applyfunc(cancel)


def riemann_two_form_operator(g, xs, at=None):
    """R^{ab}_{cd} as a 6x6 matrix on 2-forms (a<b, c<d)."""
    n = len(xs)
    gi, G = christoffel(g, xs)
    s = (lambda e: e.subs(at)) if at else (lambda e: e)
    Gn = [[[s(G[i][j][k]) for k in range(n)] for j in range(n)] for i in range(n)]
    gin = gi.applyfunc(s)
    up = {}
    for i in range(n):
        for j in range(n):
            for k in range(n):
                for l in range(k + 1, n):
                    up[i, j, k, l] = s(diff(G[i][j][l], xs[k])) - s(diff(G[i][j][k], xs[l])) + sum(
                        Gn[i][k][q] * Gn[q][j][l] - Gn[i][l][q] * Gn[q][j][k] for q in range(n))
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    return Matrix(6, 6, lambda A, B: cancel(together(sum(
        gin[pairs[A][1], q] * up[(pairs[A][0], q) + pairs[B]] for q in range(n)))))


def euler_lagrange(L, q, t, sol, reduce=simplify):
    """Euler-Lagrange expression of L(q, q', q'') evaluated on the explicit fields `sol`."""
    out = 0
    for k in range(3):
        d = diff(q, t, k) if k else q
        if k:
            e = diff(L, d)
        else:  # shield derivatives of q while differentiating with respect to q itself
            d1, d2, d0 = Dummy(), Dummy(), Dummy()
            e = diff(L.subs(diff(q, t, 2), d2).subs(diff(q, t), d1).subs(q, d0), d0)
            e = e.subs(d0, q).subs(d1, diff(q, t)).subs(d2, diff(q, t, 2))
        out += (-1) ** k * diff(e.subs(sol).doit(), t, k)
    return reduce(out)


# ---------------------------------------------------------------- checks
def check_action():
    h, x, xi = symbols("h x xi", positive=True)
    repaired = log(h) - h + 1 - h * x
    printed = log(h) - h + 1 - (h - 1) * x
    s = 1 / (1 + x)
    Lam = (-2 * log(1 - xi) - xi / (1 - xi)) / be          # Lambda(Lambda'), xi = beta Lambda'
    bracket = (1 - xi) * (-4 * log(1 - xi) - 2 * be * Lam) - 2 * xi
    two_neg = diag(-1, -1, 1, 1)
    w, k2, E0 = symbols("w kk E0")
    W0 = Matrix([[w, k2], [0, w]])                         # k = e1 is an eigenvector of W0
    return {
        "repaired_stationary_H_is_inverse_of_I_plus_X": simplify(diff(repaired, h).subs(h, s)) == 0,
        "repaired_eliminates_to_minus_log": simplify(repaired.subs(h, s) + log(1 + x)) == 0,
        "control_printed_action_has_extra_linear_term": simplify(printed.subs(h, s) + log(1 + x) - x) == 0,
        "lambda_map_closes_embedding_identity": simplify(bracket) == 0,
        "lambda_map_leading_order_is_lambda_prime": series(Lam * be, xi, 0, 2).removeO() == xi,
        "control_naive_lambda_equals_lambda_prime_fails":
            simplify((1 - xi) * (-4 * log(1 - xi) - 2 * xi) - 2 * xi) != 0,
        "control_det_positive_does_not_imply_log_domain":
            two_neg.det() == 1 and min(two_neg.eigenvals()) < 0,
        "aligned_null_flux_leaves_det_unchanged":
            expand((W0 + Matrix([[0, E0], [0, 0]])).det() - W0.det()) == 0,
    }


def check_madelung():
    """Density equation of L = -[H |phi'|^2 + 4 m^2 |phi|^2] in polar form, one direction, H(x) arbitrary."""
    x, hb, m = symbols("x hbar m", positive=True)
    rho, th, H = Function("rho")(x), Function("theta")(x), Function("H")(x)
    T = symbols("T", positive=True)                         # T = Tr H
    dr = diff(rho, x)
    L = -(H * (rho * diff(th, x) ** 2 / hb ** 2 + dr ** 2 / (4 * rho)) + m ** 2 * T * rho)
    EL = diff(L, rho) - diff(diff(L, dr), x)
    boh = diff(H * diff(sqrt(rho), x), x) / sqrt(rho)
    good = -(H * diff(th, x) ** 2 / hb ** 2 + m ** 2 * T - boh)
    half = -(H * diff(th, x) ** 2 / hb ** 2 + m ** 2 * T - boh / 2)
    return {
        "density_equation_bohm_coefficient_is_one": simplify(EL - good) == 0,
        "control_transcript_coefficient_one_half_fails": simplify(EL - half) != 0,
        "effective_mass_squared_factor_at_H_equal_I": str(eye(4).trace()),
    }


def _minisuperspace(sol_a, sol_f, Lam, mu2=0):
    """-ds^2 = N^2 dt^2 - sum a_i^2 dx_i^2, real phi(t); full nonlinear toy Lagrangian, no use of the embedding."""
    t = symbols("t", positive=True)
    N, f = Function("N")(t), Function("f")(t)
    A = [Function("a%d" % i)(t) for i in range(3)]
    D = lambda e: diff(e, t) / N
    H = [D(q) / q for q in A]
    ric = [sum(D(h) + h ** 2 for h in H)] + [D(h) + h * sum(H) for h in H]
    M = [-D(f) ** 2 + mu2 * f ** 2] + [mu2 * f ** 2] * 3
    X = [al * M[i] - be * ric[i] for i in range(4)]
    L = N * A[0] * A[1] * A[2] * (-sum(log(1 + q) for q in X) - 2 * be * Lam)
    sol = [(N, 1), (f, sol_f(t))] + [(A[i], sol_a[i](t)) for i in range(3)]
    Xs = [simplify(q.subs(sol).doit()) for q in X]
    rs = [simplify(q.subs(sol).doit()) for q in ric]
    return Xs, [euler_lagrange(L, q, t, sol) for q in [N, f] + A], rs, t


def _kasner(ps, q, mu2=0):
    return _minisuperspace([lambda t, p=p: t ** p for p in ps], lambda t: q * log(t), 0, mu2)


KP = [Rational(1, 2), Rational(1, 3), Rational(1, 6)]
KQ = sqrt(be / al * (1 - sum(p ** 2 for p in KP)))


def check_kasner_scalar():
    X, E, ric, t = _kasner(KP, KQ)
    return {
        "X_vanishes_identically": X == [0] * 4,
        "all_nonlinear_field_equations_hold": E == [0] * 5,
        "ricci_diverges_at_t0": str(ric[0]),
        "ricci_nonzero": ric[0] != 0,
    }


def check_kasner_control():
    X, E, _, _ = _kasner(KP, KQ / 2)
    return {"control_wrong_scalar_amplitude_rejected": any(e != 0 for e in E)}


def check_de_sitter():
    h = symbols("h", positive=True)
    xi = 3 * be * h ** 2
    Lam = (-2 * log(1 - xi) - xi / (1 - xi)) / be
    a = [lambda t: exp(h * t)] * 3
    X, E, _, _ = _minisuperspace(a, lambda t: 0 * t, Lam)
    _, bad, _, _ = _minisuperspace(a, lambda t: 0 * t, 3 * h ** 2)
    return {
        "X_is_minus_beta_LambdaPrime_identity": all(simplify(q + xi) == 0 for q in X),
        "mapped_lambda_solves": all(simplify(e) == 0 for e in E),
        "control_unmapped_lambda_rejected": any(simplify(e) != 0 for e in bad),
    }


def _static(Af, Lam):
    """-A dt^2 + B dr^2 + C dOmega^2 in the full nonlinear toy vacuum Lagrangian, evaluated at B = 1/A, C = r^2."""
    r = symbols("r", positive=True)
    A, B, C = (Function(n)(r) for n in "ABC")
    s = sqrt(A * B)
    u, w, z = diff(A, r) / (2 * A), diff(C, r) / (2 * C), diff(B, r) / (2 * B)
    Rt = -diff(diff(A, r) * C / s, r) / (2 * s * C)
    Rr = -(diff(u, r) + u ** 2 - u * z + 2 * (diff(w, r) + w ** 2 - w * z)) / B
    Rth = 1 / C - diff(A * diff(C, r) / s, r) / (2 * s * C)
    ric = [Rt, Rr, Rth, Rth]
    L = s * C * (-sum(log(1 - be * q) for q in ric) - 2 * be * Lam)
    sol = [(A, Af(r)), (B, 1 / Af(r)), (C, r ** 2)]
    red = lambda e: cancel(together(e.replace(lambda q: q.func == log, lambda q: log(cancel(together(q.args[0]))))))
    return [cancel(together(q.subs(sol).doit())) for q in ric], [euler_lagrange(L, q, r, sol, red) for q in (A, B, C)]


def check_schwarzschild_de_sitter():
    M, xi = symbols("M xi", positive=True)
    Lam = (-2 * log(1 - xi) - xi / (1 - xi)) / be
    f = lambda r: 1 - 2 * M / r - xi / be * r ** 2 / 3
    ric, E = _static(f, Lam)
    flat = all(cancel(be * q - xi) == 0 for q in ric)
    M, xi = Rational(1), Rational(1, 2)                     # the control only needs one exact counterexample
    _, bad = _static(lambda r: 1 - 2 * M / r - xi / be * r ** 2 / 3, xi / be)
    return {
        "ricci_is_LambdaPrime_identity": flat,
        "all_static_field_equations_hold": all(simplify(e) == 0 for e in E),
        "control_unmapped_lambda_rejected": any(simplify(e) != 0 for e in bad),
    }


def check_schwarzschild():
    M = symbols("M", positive=True)
    ric, E = _static(lambda r: 1 - 2 * M / r, 0)
    return {"ricci_flat": ric == [0] * 4, "all_static_field_equations_hold": E == [0] * 3}


def _nj(m, r, x, a):
    S, s2 = r ** 2 + a ** 2 * x ** 2, 1 - x ** 2
    D = r ** 2 - 2 * m * r + a ** 2
    return S, D, Matrix([
        [-(1 - 2 * m * r / S), 1, 0, -2 * a * m * r * s2 / S], [1, 0, 0, -a * s2], [0, 0, S / s2, 0],
        [-2 * a * m * r * s2 / S, -a * s2, 0, s2 * ((r ** 2 + a ** 2) ** 2 - D * a ** 2 * s2) / S]])


def check_newman_janis():
    v, r, x, p, a, dM = symbols("v r x p a dM", real=True)
    m = Function("m")(r)
    S, D, g = _nj(m, r, x, a)
    R = ricci_mixed(g, [v, r, x, p])
    m1, m2 = diff(m, r), diff(m, r, 2)
    l1, l2 = (r * m2 * S + 2 * a ** 2 * x ** 2 * m1) / S ** 2, 2 * r ** 2 * m1 / S ** 2
    xi = Matrix([1, 0, 0, a / (r ** 2 + a ** 2)])           # horizon generator, components frozen at r = r_h
    rh = symbols("r_h", positive=True)
    gen = Matrix([1, 0, 0, a / (rh ** 2 + a ** 2)])
    norm = (gen.T * g * gen)[0]
    # on Delta = 0:  d(xi.xi) = -2 kappa xi_flat ; eliminate m(r_h)
    kap = diff(D, r) / (2 * (r ** 2 + a ** 2))
    m0, mp = symbols("m0 mp")
    ev = lambda e: cancel(together(e.subs(m1, mp).subs(m, m0).subs(rh, r).subs(m0, (r ** 2 + a ** 2) / (2 * r))))
    flat = g * xi
    zero_mode = all(ev(diff(norm, q) + 2 * kap * flat[i]) == 0 for i, q in enumerate([v, r, x, p]))
    const = {m2: 0, m1: 0}
    return {
        "ricci_minimal_polynomial": ((R - l1 * eye(4)) * (R - l2 * eye(4))).applyfunc(cancel) == zeros(4),
        "ricci_trace": cancel(R.trace() - 2 * l1 - 2 * l2) == 0,
        "constant_m_is_ricci_flat": R.subs(const) == zeros(4),
        "spectrum_invariant_under_constant_shift_of_m":
            all(cancel(e.subs(m, Function("n")(r) + dM).doit() - e.subs(m, Function("n")(r)).doit()) == 0
                for e in (l1, l2)),
        "surface_gravity_is_half_DeltaPrime_over_r2_plus_a2": zero_mode,
    }


def check_kerr_kappa():
    M, a, r, x, v, p = symbols("M a r x v p", positive=True)
    q = sqrt(M ** 2 - a ** 2)
    rm = M - q
    k = simplify((2 * rm - 2 * M) / (2 * (rm ** 2 + a ** 2)))
    ser = series(-k, a, 0, 3).removeO()
    S, D, g = _nj(M, r, x, a)
    pt = {M: 1, a: Rational(1, 2), r: Rational(2, 3), x: Rational(1, 5)}
    op = riemann_two_form_operator(g, [v, r, x, p], pt)
    y = (a ** 2 * x ** 2)
    K = (48 * M ** 2 * (r ** 2 - y) * (S ** 2 - 16 * r ** 2 * y) / S ** 6).subs(pt)
    return {
        "kappa_minus_closed_form": simplify(k + q / (2 * M * rm)) == 0,
        "abs_kappa_minus_slow_spin_expansion": str(expand(ser)),
        "slow_spin_expansion_matches_text": expand(ser - M / a ** 2 + 3 / (4 * M) + a ** 2 / (16 * M ** 3)) == 0,
        "kretschmann_formula_at_rational_point": 4 * (op * op).trace() == K,
    }


def check_degenerate_example():
    """a = 1: inner-degenerate member with a triple root, and its constant shifts."""
    r, x = symbols("r x", real=True)
    D0 = (r - 1) ** 3 * (r - 4) / (r ** 2 + 4)
    m0 = cancel((r ** 2 + 1 - D0) / (2 * r))
    S = r ** 2 + x ** 2
    L1, L2 = (r * diff(m0, r, 2) * S + 2 * x ** 2 * diff(m0, r)) / S ** 2, 2 * r ** 2 * diff(m0, r) / S ** 2
    l1, l2 = L1.subs(r, 1), L2.subs(r, 1)
    split, shown = {}, {}
    for s in (Rational(1, 100), Rational(-1, 100)):
        P = Poly((r - 1) ** 3 * (r - 4) - 2 * r * s * (r ** 2 + 4), r)
        split[str(s)] = discriminant(P) != 0 and P.count_roots(Rational(1, 2), 2) == 1
        z = [q for q in P.nroots(n=30) if q.is_real and Rational(1, 2) < q < 2][0]
        kap = (diff(D0 - 2 * r * s, r) / (2 * (r ** 2 + 1))).subs(r, z)
        top = max(e.subs({r: z, x: Rational(i, 50)}).evalf(20) for e in (L1, L2) for i in range(51))
        shown["shifted_by_" + str(s)] = "r_minus=%s kappa_minus=%s max_eigenvalue_on_horizon=%s" % (
            z.evalf(6), kap.evalf(6), top.evalf(6))
        split[str(s) + " wall at beta=1/2"] = top < 2
    double = (r - 1) ** 2 * (r - 4)
    return {
        "m0": str(m0),
        "triple_root_at_1": all(diff(D0, r, k).subs(r, 1) == 0 for k in range(3)),
        "horizon_eigenvalue_1": str(cancel(l1)),
        "horizon_eigenvalue_2_is_zero": cancel(l2) == 0,
        "every_shift_has_simple_inner_root_and_satisfies_wall": all(split.values()),
        **shown,
        "control_double_root_has_wrong_sign_at_centre": double.subs(r, 0) < 0,
    }


def check_vortex():
    r, x, w, a, mu, n, lam = symbols("r x omega a mu n lambda", real=True)
    D, Rf = Function("Delta")(r), Function("R")(r)
    s2 = 1 - x ** 2
    S = r ** 2 + a ** 2 * x ** 2
    K = (r ** 2 + a ** 2) * w - a * n
    # Boyer-Lindquist (t,phi) block with arbitrary Delta(r)
    g = Matrix([[-(D - a ** 2 * s2) / S, -a * s2 * (r ** 2 + a ** 2 - D) / S],
                [-a * s2 * (r ** 2 + a ** 2 - D) / S, s2 * ((r ** 2 + a ** 2) ** 2 - D * a ** 2 * s2) / S]])
    kv = Matrix([-w, n])
    quad = (kv.T * g.inv() * kv)[0]
    sep = cancel(together(S * quad + K ** 2 / D - (a * w * s2 - n) ** 2 / s2)) == 0
    vol = cancel(g.det() * (S / D) * (S / s2) + S ** 2) == 0
    # R_BL = exp(-i int K/Delta) R  turns the radial equation into the ingoing-regular one
    d = lambda e: diff(e, r) - I * K / D * e
    radial = expand(d(D * d(Rf)) + (K ** 2 / D - lam - mu ** 2 * r ** 2) * Rf)
    ingoing = D * diff(Rf, r, 2) + (diff(D, r) - 2 * I * K) * diff(Rf, r) - (2 * I * w * r + lam + mu ** 2 * r ** 2) * Rf
    s, D1, K0 = symbols("s D1 K0", real=True)
    ind = factor(D1 * s * (s - 1) + (D1 - 2 * I * K0) * s)
    rp, rm = symbols("r_p r_m", positive=True)
    Kp, Km = K.subs(r, rp), K.subs(r, rm)
    return {
        "klein_gordon_separates_for_arbitrary_Delta": bool(sep and vol),
        "ingoing_radial_equation": simplify(radial - expand(ingoing)) == 0,
        "indicial_polynomial": str(ind),
        "indicial_exponents_zero_and_2iK_over_DeltaPrime": simplify(ind - D1 * s * (s - 2 * I * K0 / D1)) == 0,
        "K_plus_and_K_minus_vanish_together_only_trivially":
            factor(Matrix([[diff(Kp, w), diff(Kp, n)], [diff(Km, w), diff(Km, n)]]).det()
                   - a * (rm - rp) * (rm + rp)) == 0,
    }


def check_btz_string():
    """Locally AdS4 warped product over rotating BTZ; w = sinh(chi/l)."""
    v, r, p, w = symbols("v r p w", real=True)
    l, rp, rm = symbols("l r_p r_m", positive=True)
    f = (r ** 2 - rp ** 2) * (r ** 2 - rm ** 2) / (l ** 2 * r ** 2)
    N = -rp * rm / (l * r ** 2)
    c = 1 + w ** 2
    g = Matrix([[c * (-f + r ** 2 * N ** 2), c, c * r ** 2 * N, 0], [c, 0, 0, 0],
                [c * r ** 2 * N, 0, c * r ** 2, 0], [0, 0, 0, l ** 2 / c]])
    op = riemann_two_form_operator(g, [v, r, p, w])
    gen = Matrix([1, 0, -N.subs(r, rm), 0])
    norm = (gen.T * g * gen)[0]
    kap = diff(f, r).subs(r, rm) / 2
    ok = all(cancel((diff(norm, q) + 2 * kap * (g * gen)[i]).subs(r, rm)) == 0 for i, q in enumerate([v, r, p, w]))
    return {
        "constant_curvature_minus_one_over_l2": (op + eye(6) / l ** 2).applyfunc(cancel) == zeros(6),
        "kappa_minus": str(factor(kap)),
        "kappa_minus_verified_as_killing_horizon_surface_gravity": ok,
    }


def check_plane_wave():
    u, v, x, y = symbols("u v x y", real=True)
    h = Function("h")(u)
    g = Matrix([[h * (x ** 2 - y ** 2), -1, 0, 0], [-1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]])
    X = [u, v, x, y]
    op = riemann_two_form_operator(g, X)
    b = symbols("b")
    return {
        "ricci_flat_for_arbitrary_profile": ricci_mixed(g, X) == zeros(4),
        "riemann_operator_nonzero": op != zeros(6),
        "riemann_operator_squares_to_zero": (op * op).applyfunc(cancel) == zeros(6),
        "two_form_wall_determinant_is_one": cancel((eye(6) - b * op).det()) == 1,
    }


def check_tachyon():
    t, z, e = symbols("t z epsilon", real=True)
    X = [t, symbols("x"), symbols("y"), z]
    h = Function("h")(t, z)
    R = ricci_mixed(diag(-1, 1 + e * h, 1 - e * h, 1), X)
    trunc = lambda q, k: sum(diff(q, e, j).subs(e, 0).doit() * e ** j / (1 if j < 2 else 2) for j in range(k + 1))
    R1 = R.applyfunc(lambda q: trunc(q, 1))
    L2 = expand((be * trunc(R.trace(), 2) + be ** 2 / 2 * (R1 * R1).trace())).coeff(e, 2)
    # sqrt(-g) = 1 + O(e^2) and R has no O(1) part, so it does not contribute at this order
    lin = simplify(diff(R.trace(), e).subs(e, 0).doit()) == 0
    q, k = symbols("omega k")
    EL = euler_equations(L2, [h], [t, z])[0].lhs
    mode = exp(I * (k * z - q * t))
    sym = factor(simplify((EL.subs(h, mode).doit()) / mode))
    P = q ** 2 - k ** 2
    return {
        "no_linear_term": lin,
        "dispersion": str(sym),
        "dispersion_is_P_times_1_plus_half_beta_P": simplify(sym - be * P * (1 + be * P / 2)) == 0,
        "growth_rate_squared_at_k0_is_2_over_beta": simplify((1 + be * P / 2).subs(k, 0).subs(q, I * sqrt(2 / be))) == 0,
    }


CHECKS = [check_action, check_madelung, check_kasner_scalar, check_kasner_control, check_de_sitter,
          check_schwarzschild, check_schwarzschild_de_sitter, check_newman_janis, check_kerr_kappa, check_degenerate_example,
          check_vortex, check_btz_string, check_plane_wave, check_tachyon]


def main():
    with ProcessPoolExecutor() as ex:
        futs = [(f.__name__[6:], ex.submit(f)) for f in CHECKS]
        res = {name: {k: val if isinstance(val, str) else bool(val) for k, val in fut.result().items()} for name, fut in futs}
    bad = [n + "." + k for n, d in res.items() for k, val in d.items() if val is False]
    out = {"checks": res, "failed": bad, "verdict": "PASS" if not bad else "FAIL"}
    sys.stdout.write(json.dumps(out, indent=2, sort_keys=True, default=str) + "\n")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
