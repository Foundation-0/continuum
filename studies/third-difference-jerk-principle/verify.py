#!/usr/bin/env python3
"""Exact rational (Z/Q) verification suite for the Third-Difference (Delta^3) Jerk Principle.

Pure Python stdlib only. No floats, no third-party imports, no bare asserts.
Every claim is re-derived from scratch with fractions.Fraction arithmetic.
"""
import json
import hashlib
from fractions import Fraction
from math import comb
from pathlib import Path

F = Fraction
ZERO = F(0)
ONE = F(1)

total = 0
failures = 0


def check(cond, label):
    global total, failures
    total += 1
    if not cond:
        failures += 1
        print("FAIL: " + label)


def fr(x):
    """Exact rational -> canonical string ('3/4', '5', '-1/8')."""
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else str(x)


# ---------------------------------------------------------------- differences
def D(x, k):
    return [sum(F((-1) ** i * comb(k, i)) * x[t - i] for i in range(k + 1))
            for t in range(k, len(x))]


def D1(x):
    return D(x, 1)


def D2(x):
    return D(x, 2)


def D3(x):
    return D(x, 3)


def D6(x):
    return D(x, 6)


# ------------------------------------------------------- exact linear algebra
def solve_linear(A, b):
    """Exact Fraction Gauss-Jordan solve of A x = b."""
    n = len(A)
    M = [[F(v) for v in A[i]] + [F(b[i])] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("singular matrix")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f * c for a, c in zip(M[r], M[col])]
    return [M[i][n] for i in range(n)]


def gram(T, k):
    """Return the unpadded finite-grid difference Gram matrix."""
    n = T + 1
    rows = T - k + 1
    # G[r][j] = coefficient of x[j] in D^k x[t=r+k]
    G = []
    for r in range(rows):
        t = r + k
        row = [ZERO] * n
        for i in range(k + 1):
            row[t - i] = F((-1) ** i * comb(k, i))
        G.append(row)
    return [[sum(G[r][i] * G[r][j] for r in range(rows)) for j in range(n)] for i in range(n)]


def normal_solve_min_energy(T, k, fixed):
    """Minimize sum_{t=k..T} (D^k x[t])^2 with fixed[t] = value at fixed nodes.

    Returns full sequence x[0..T] of Fractions.
    """
    n = T + 1
    A = gram(T, k)
    b = [ZERO] * n
    for idx, val in fixed.items():
        A[idx] = [ONE if j == idx else ZERO for j in range(n)]
        b[idx] = val
    return solve_linear(A, b)


def energy(x, k):
    d = D(x, k)
    return sum(v * v for v in d)


def proximal_solve(T, k, lam, y):
    """Solve (I + lam * D^k^T D^k) x = y on grid 0..T exactly."""
    n = T + 1
    G = gram(T, k)
    A = [[(ONE if i == j else ZERO) + lam * G[i][j] for j in range(n)]
         for i in range(n)]
    return solve_linear(A, list(y))


# ------------------------------------------------------------- Jury stability
def jury_stable(coeffs):
    """Exact Jury/Schur-Cohn test. coeffs = [a_0, ..., a_d] for
    P(z) = a_d z^d + ... + a_1 z + a_0 (a_d > 0). Roots strictly inside
    the unit circle iff all Jury conditions hold. Pure Fraction arithmetic."""
    a = [F(v) for v in coeffs]
    d = len(a) - 1
    if a[d] <= 0:
        return False
    # Schur reduction in ascending order. Cancel the constant term
    # of lead*P - constant*reverse(P), then divide by z.
    while len(a) > 1:
        lead, constant = a[-1], a[0]
        if abs(constant) >= lead:
            return False
        a = [lead * a[i] - constant * a[-1-i] for i in range(1, len(a))]
    return True


def recurrence_char_poly(lam, eta, beta, gamma, k):
    """x_{t+1} = x_t - eta*lam*x_t + beta*(x_t - x_{t-1}) - gamma*D^k(x)[t].
    Returns monic char poly coeffs [a_0..a_d] of z^d - sum c_j z^(d-1-j)."""
    c = []
    for j in range(k + 1):
        cj = -gamma * F((-1) ** j * comb(k, j))
        if j == 0:
            cj += ONE - eta * lam + beta
        if j == 1:
            cj += -beta
        c.append(cj)
    d = k + 1
    # P(z) = z^d - c_0 z^(d-1) - ... - c_k
    coeffs = [ZERO] * (d + 1)
    coeffs[d] = ONE
    for j in range(k + 1):
        coeffs[d - 1 - j] = -c[j]
    return coeffs


def run_traj(lam, eta, beta, gamma, k, T):
    x = [ONE] * (k + 1)  # initial x_0..x_k
    for t in range(k, T):
        dk = sum(F((-1) ** i * comb(k, i)) * x[t - i] for i in range(k + 1))
        xn = x[t] - eta * lam * x[t] + beta * (x[t] - x[t - 1]) - gamma * dk
        x.append(xn)
    return x


# =============================================================== PILLAR 1
def pillar1():
    out = {"polynomial_annihilation": {}, "spectral": {}}
    N = 14
    ts = list(range(N))
    # arbitrary rational cubic
    c0, c1, c2, c3 = F(3, 7), F(-5, 2), F(11, 3), F(-13, 6)
    P = [c0 + c1 * t + c2 * t * t + c3 * t ** 3 for t in ts]
    const = [ONE] * N
    lin = [F(t) for t in ts]
    quad = [F(t * t) for t in ts]
    cubic = [F(t ** 3) for t in ts]

    d1c = D1(const)
    check(all(v == 0 for v in d1c), "P1: D1(1)=0")
    d1t = D1(lin)
    check(all(v == 1 for v in d1t), "P1: D1(t)=1 != 0")
    # arbitrary linear annihilated by D2
    d2lin = D2([c0 + c1 * t for t in ts])
    check(all(v == 0 for v in d2lin), "P1: D2(c0+c1 t)=0")
    d2q = D2(quad)
    check(all(v == 2 for v in d2q), "P1: D2(t^2)=2 != 0")
    # arbitrary quadratic annihilated by D3 identically
    d2arb = D3([c0 + c1 * t + c2 * t * t for t in ts])
    check(all(v == 0 for v in d2arb), "P1: D3(quadratic)=0 identically")
    d3c = D3(cubic)
    check(all(v == 6 for v in d3c), "P1: D3(t^3)=6 != 0")
    d3P = D3(P)
    check(all(v == 6 * c3 for v in d3P), "P1: D3(arbitrary cubic)=6*c3 constant")
    out["polynomial_annihilation"] = {
        "D1_const": fr(d1c[0]), "D1_t": fr(d1t[0]),
        "D2_t2": fr(d2q[0]), "D3_t3": fr(d3c[0]), "D3_cubic_leading": fr(6 * c3),
    }

    cvals = [F(-1), F(-1, 2), F(0), F(1, 2), F(3, 4), F(7, 8), F(15, 16), F(1)]
    spec = {}
    for c in cvals:
        # Chebyshev mode x_t = T_t(c), T_0=1, T_1=c, T_{t+1}=2c T_t - T_{t-1}
        M = 16
        x = [ONE, c]
        for t in range(1, M - 1):
            x.append(2 * c * x[t] - x[t - 1])
        row = {}
        if c * c == 1:
            # pure geometric mode x_t = c^t: D^k x[t] = c^(t-k) (c-1)^k exactly
            for k in (1, 2, 3):
                y = D(x, k)
                ok = all(y[t - k] == c ** (t - k) * (c - 1) ** k
                         for t in range(k, len(x)))
                check(ok, "P1: D%d of pure mode c=+-1 exact" % k)
                gain = (2 - 2 * c) ** k  # (1-c)^2 = 2-2c when c^2 = 1
                check(gain == (ONE - c) ** (2 * k), "P1: gain consistent at c=+-1")
                row["D%d" % k] = fr(gain)
        else:
            # Casoratian W_x = x_t x_{t-2} - x_{t-1}^2 (constant = c^2 - 1)
            Wx = x[4] * x[2] - x[3] * x[3]
            check(Wx == c * c - 1, "P1: Casoratian of Chebyshev mode = c^2-1")
            for k in (1, 2, 3):
                y = D(x, k)
                # Casoratian of filtered mode, checked constant across t
                Wy = [y[t] * y[t - 2] - y[t - 1] * y[t - 1] for t in range(2, len(y))]
                check(all(w == Wy[0] for w in Wy), "P1: filtered Casoratian constant")
                gain = Wy[0] / Wx  # = (2 - 2c)^k
                check(gain == (2 - 2 * c) ** k, "P1: |H_k|^2 = (2-2c)^k via Chebyshev mode")
                row["D%d" % k] = fr(gain)
        spec[fr(c)] = row
    high, low = spec["-1"], spec["15/16"]
    ratios = {}
    for k in (1, 2, 3):
        key = "D%d" % k
        ratio = F(high[key]) / F(low[key])
        check(F(high[key]) == 4 ** k and F(low[key]) == F(1, 8) ** k
              and ratio == 32 ** k, "P1: selectivity " + key)
        ratios[key] = fr(ratio)
    out["spectral"] = {
        "c_values": [fr(c) for c in cvals],
        "gain_table": spec,
        "nyquist_c_minus1": high,
        "low_c_15_16": low,
        "selectivity_ratios": ratios,
    }
    return out


# =============================================================== PILLAR 2
def pillar2():
    out = {"min_jerk": {}, "proximal": {}}
    T = 10
    fixed = {0: F(1), 1: F(2), 2: F(4), 8: F(10), 9: F(14), 10: F(19)}
    sols = {}
    for k in (1, 2, 3):
        sols[k] = normal_solve_min_energy(T, k, fixed)
    x3 = sols[3]
    # D^6 x = 0 at every interior node t = 6..T
    d6 = D6(x3)
    check(all(v == 0 for v in d6), "P2: D^6 x* = 0 at all interior nodes (t=6..10)")
    # exact degree-5 polynomial through the 6 boundary points
    bpts = [(F(t), fixed[t]) for t in (0, 1, 2, 8, 9, 10)]
    V = [[t ** j for j in range(6)] for t, _ in bpts]
    vb = [v for _, v in bpts]
    qcoef = solve_linear(V, vb)
    quintic = [sum(qcoef[j] * F(t) ** j for j in range(6)) for t in range(T + 1)]
    check(all(x3[t] == quintic[t] for t in range(T + 1)), "P2: k=3 minimizer is exact discrete quintic")
    out["min_jerk"]["quintic_coeffs"] = [fr(c) for c in qcoef]
    # energy comparison in J_3
    j3 = {k: energy(sols[k], 3) for k in (1, 2, 3)}
    check(j3[3] < j3[1] and j3[3] < j3[2], "P2: J_3(x*_3) strictly beats J_3(x*_1), J_3(x*_2)")
    out["min_jerk"]["J3_energies"] = {("k%d" % k): fr(j3[k]) for k in (1, 2, 3)}
    check(j3[3] == F(169, 42), "P2: quintic energy")
    # Pythagorean excess for boundary-preserving perturbation h
    h = [ZERO] * (T + 1)
    for t in range(3, 8):
        h[t] = F(t - 5, 3)  # nonzero, vanishes at fixed nodes
    xp = [x3[t] + h[t] for t in range(T + 1)]
    check(energy(xp, 3) == energy(x3, 3) + energy(h, 3), "P2: J_3(x*+h) = J_3(x*) + J_3(h)")
    check(energy(xp, 3) > energy(x3, 3), "P2: nonzero h strictly increases J_3")
    out["min_jerk"]["pythagorean"] = {
        "J3_xstar": fr(energy(x3, 3)),
        "J3_h": fr(energy(h, 3)),
        "J3_xstar_plus_h": fr(energy(xp, 3)),
    }

    # Proximal smoother on y = quadratic + A*(-1)^t, matched Nyquist attenuation
    Tp = 10
    a, b, c, A = F(1), F(1, 2), F(3), F(2)
    q = [a * t * t + b * t + c for t in range(Tp + 1)]
    y = [q[t] + A * F(-1) ** t for t in range(Tp + 1)]
    lams = {1: F(16), 2: F(4), 3: F(1)}  # lam_k * |H_k(-1)|^2 = 64 for all k
    check(lams[1] * 4 == 64 and lams[2] * 16 == 64 and lams[3] * 64 == 64,
          "P2: matched lam_k*|H_k(Nyquist)|^2 = 64")
    noise = [v - u for v, u in zip(y, q)]
    prox = {}
    for k in (1, 2, 3):
        xhat = proximal_solve(Tp, k, lams[k], y)
        xhat_q = proximal_solve(Tp, k, lams[k], q)
        filtered = proximal_solve(Tp, k, lams[k], noise)
        translated = [u + v for u, v in zip(q, filtered)]
        check((translated == xhat) == (k == 3),
              "P2: quadratic translation holds exactly for k=3")
        curv_bias = sum((xhat_q[t] - q[t]) ** 2 for t in range(Tp + 1))
        tot_err = sum((xhat[t] - q[t]) ** 2 for t in range(Tp + 1))
        prox["k%d" % k] = {"lam": fr(lams[k]), "curvature_bias": fr(curv_bias),
                           "total_error_vs_clean": fr(tot_err)}
        if k == 3:
            check(curv_bias == 0, "P2: k=3 zero curvature bias on quadratic layer")
        else:
            check(curv_bias > 0, "P2: k=%d nonzero curvature bias" % k)
    bias = [F(prox["k%d" % k]["curvature_bias"]) for k in (1, 2, 3)]
    check(bias[0] > 280 * bias[1] > bias[2] == 0, "P2: relative squared bias")
    out["proximal"] = {
        "signal": {"a": fr(a), "b": fr(b), "c": fr(c), "nyquist_amplitude": fr(A)},
        "matched_nyquist_symbol_attenuation": fr(ONE / (ONE + 64*lams[3])),
        "per_k": prox,
    }
    return out


# =============================================================== PILLAR 3
def pillar3():
    out = {"eta_max_scan": {}, "trajectories": {}, "honest_boundary": {}}
    bet = F(0)
    # matched Nyquist damping: gamma_k * 2^k equal -> gamma1=1/2, gamma2=1/4, gamma3=1/8
    gam = {1: F(1, 2), 2: F(1, 4), 3: F(1, 8)}
    check(gam[1] * 2 == gam[2] * 4 == gam[3] * 8 == 1, "P3: matched gamma_k*2^k = 1")
    for kappa in (25, 100):
        for lam_name, lam in (("lambda_kappa", F(kappa)), ("lambda_1", F(1))):
            etas = {}
            for k in (1, 2, 3):
                emax = None
                for n in range(1, 801):
                    eta = F(n, 400)
                    cp = recurrence_char_poly(lam, eta, bet, gam[k], k)
                    if jury_stable(cp):
                        emax = eta
                etas["k%d" % k] = fr(emax) if emax is not None else "none (unstable for all scanned eta)"
            expected = F(399 // int(lam), 400)
            check(set(etas.values()) == {fr(expected)}, "P3: last stable grid point below eta*lambda=1")
            out["eta_max_scan"]["kappa%d_%s" % (kappa, lam_name)] = etas
    # trajectories, T=40
    eta_steep = {25: F(39, 500), 100: F(39, 2000)}  # eta*kappa = 39/20
    traj = {}
    for kappa in (25, 100):
        for mode, lam in (("steep_lambda_kappa", F(kappa)), ("flat_lambda_1", F(1))):
            eta = eta_steep[kappa]
            row = {}
            for k in (1, 2, 3):
                x = run_traj(lam, eta, bet, gam[k], k, 40)
                row["k%d" % k] = {"x0": fr(x[0]), "xT": fr(x[40]),
                                  "abs_xT": fr(abs(x[40])),
                                  "max_abs": fr(max(abs(v) for v in x))}
            traj["kappa%d_%s" % (kappa, mode)] = {"eta": fr(eta), "eta_times_lambda": fr(eta * lam), "runs": row}
    out["trajectories"] = traj
    # Separate the Jury obstruction from finite-time growth.
    lam = F(100)
    eta = F(39, 2000)  # eta*lam = 39/20
    g3_bad = F(3)
    cp = recurrence_char_poly(lam, eta, bet, g3_bad, 3)
    check([20*v for v in cp] == [-60, 180, -180, 79, 20] and abs(cp[0]) > cp[-1],
          "P3: cleared quartic fails the outer Jury condition")
    stable = jury_stable(cp)
    check(stable is False, "P3: gamma_3=3 fails Jury (stable=False)")
    xbad = run_traj(lam, eta, bet, g3_bad, 3, 40)
    grew = abs(xbad[40]) > abs(xbad[0])
    check(grew, "P3: gamma_3=3 trajectory grew |x_T| > |x_0|")
    out["honest_boundary"] = {
        "gamma_3_violating": fr(g3_bad), "jury_stable": stable,
        "abs_x0": fr(abs(xbad[0])), "abs_xT": fr(abs(xbad[40])), "grew": grew,
        "coeffs_ascending": [fr(v) for v in cp],
    }
    out["char_poly_degrees"] = {
        "k%d" % k: len(recurrence_char_poly(lam, eta, bet, gam[k], k)) - 1
        for k in (1, 2, 3)
    }
    return out


# =============================================================== PILLAR 4
def pillar4():
    out = {}
    N = 12
    cubic = [F(t ** 3) for t in range(N)]
    jerk = D3(cubic)
    check(jerk and all(v == 6 for v in jerk),
          "P4: D3(t^3) = 6 != 0 (cubic NOT annihilated)")
    out["cubic_not_annihilated"] = {"D3_t3": fr(jerk[0])}
    # unstable gamma_3 negative control
    lam, eta, g = F(100), F(39, 2000), F(3)
    x = run_traj(lam, eta, F(0), g, 3, 40)
    check(abs(x[40]) > abs(x[0]), "P4: unstable gamma_3 grows |x_T| > |x_0|")
    stable = jury_stable(recurrence_char_poly(lam, eta, F(0), g, 3))
    check(stable is False,
          "P4: Jury returns stable=False for same gamma_3")
    out["unstable_gamma3"] = {"abs_x0": fr(abs(x[0])), "abs_xT": fr(abs(x[40])),
                              "jury_stable": stable}
    # non-optimal perturbation increases J_3
    T = 10
    fixed = {0: F(1), 1: F(2), 2: F(4), 8: F(10), 9: F(14), 10: F(19)}
    xs = normal_solve_min_energy(T, 3, fixed)
    h = [ZERO] * (T + 1)
    h[3], h[5], h[7] = F(1, 2), F(-1, 3), F(2, 5)
    check(energy([xs[t] + h[t] for t in range(T + 1)], 3) > energy(xs, 3),
          "P4: h != 0 strictly increases J_3 above x*")
    out["perturbation"] = {"J3_xstar": fr(energy(xs, 3)),
                           "J3_xstar_plus_h": fr(energy([xs[t] + h[t] for t in range(T + 1)], 3))}
    return out


# ==================================================================== main
def main():
    cert = {
        "cert": "D3_JERK_PRINCIPLE_CERT",
        "arithmetic": "exact Z/Q via fractions.Fraction",
        "determinism": "sorted keys, exact rational strings, zero timestamps",
        "pillar_1_annihilation_and_nyquist": pillar1(),
        "pillar_2_min_jerk_and_proximal": pillar2(),
        "pillar_3_optimizer_jury": pillar3(),
        "pillar_4_negative_controls": pillar4(),
    }
    cert["total_checks"] = total
    cert["failures"] = failures
    out_path = Path(__file__).resolve().parent / "D3_JERK_PRINCIPLE_CERT.json"
    text = json.dumps(cert, sort_keys=True, indent=2) + "\n"
    out_path.write_text(text, encoding="utf-8")
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    print("total=%d failures=%d" % (total, failures))
    print("cert=" + out_path.name)
    print("sha256=" + digest)
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
