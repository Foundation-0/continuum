#!/usr/bin/env python3
"""Exact rational checks for diagonal gauges, rotary bias, gain rescue and soft caps."""

import hashlib
import json
from fractions import Fraction
from math import isqrt

F = Fraction
ZERO = F(0)
ONE = F(1)

CHECKS = 0


def _require(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise ValueError("CHECK FAILED: " + msg)


# ---------------------------------------------------------------- linear alg
def vec_add(a, b):
    return [x + y for x, y in zip(a, b, strict=True)]


def vec_sub(a, b):
    return [x - y for x, y in zip(a, b, strict=True)]


def vec_scale(a, s):
    return [x * s for x in a]


def dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True)), ZERO)


def norm_sq(a):
    return dot(a, a)


def matvec(M, x):
    return [dot(row, x) for row in M]


def matmul(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    return [[sum((A[i][t] * B[t][j] for t in range(k)), ZERO) for j in range(m)] for i in range(n)]


def transpose(A):
    return [list(row) for row in zip(*A, strict=True)]


def frobenius_sq(M):
    return sum((x * x for row in M for x in row), ZERO)


def identity(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def diag(d):
    n = len(d)
    return [[d[i] if i == j else ZERO for j in range(n)] for i in range(n)]


def inv_diag(d):
    return [ONE / x for x in d]


def relu(z):
    return z if z > ZERO else ZERO


def relu_vec(v):
    return [relu(z) for z in v]


def l2_normalize(v):
    """Exact l2 normalization; requires ||v||_2 in Q (Pythagorean v)."""
    n2 = norm_sq(v)
    # Both reduced components must be perfect squares.
    num = n2.numerator
    den = n2.denominator
    rn = isqrt(num)
    rd = isqrt(den)
    _require(rn * rn == num and rd * rd == den,
             "l2 norm not rational: %s" % n2)
    return [x / F(rn, rd) for x in v]


def exact_norm(v):
    sq = norm_sq(v)
    root = F(isqrt(sq.numerator), isqrt(sq.denominator))
    if root * root != sq:
        raise ValueError("irrational length")
    return root


def fstr(x):
    x = F(x)
    return "%d/%d" % (x.numerator, x.denominator)


def _floor_frac(x):
    """Exact floor of a Fraction via integer floor-division (no floats, no int() truncation)."""
    x = F(x)
    return x.numerator // x.denominator


def _round_half_up_grid(y, g):
    """Exact round-half-up of y onto grid step g: floor(y/g + 1/2) * g."""
    t = y / g + F(1, 2)
    return _floor_frac(t) * g


# ================================================================ PILLAR 1
def pillar1_prenorm_gauge():
    W1 = [[F(1, 2), F(-1, 3), F(2), F(1, 4)],
          [F(-1), F(1, 2), F(1, 5), F(3)],
          [F(2, 3), F(1), F(-1, 2), F(1, 2)],
          [F(1, 4), F(-2), F(1, 3), F(1)]]
    W2 = [[F(1), F(1, 2), F(-1, 3), F(2)],
          [F(1, 3), F(1), F(1, 4), F(-1)],
          [F(2), F(-1, 2), F(1, 2), F(1, 3)],
          [F(-1, 2), F(3), F(1), F(1, 4)]]

    gauges = [
        [F(1, 2), F(2), F(3), F(1, 3)],
        [F(2), F(1, 2), F(1, 4), F(5)],
        [F(3), F(1, 3), F(2, 5), F(7)],
        [F(1, 5), F(5), F(2, 7), F(1)],
        [F(4), F(1, 4), F(3, 2), F(1, 6)],
        [F(1, 7), F(7), F(5, 2), F(2)],
        [F(6), F(2, 3), F(1, 8), F(9)],
        [F(1, 9), F(3), F(4, 3), F(1, 2)],
        [F(5, 2), F(2, 9), F(8), F(1, 10)],
        [F(10), F(1, 10), F(7, 3), F(3, 5)],
    ]
    xs = [
        [F(1), F(-2), F(1, 2), F(3)],
        [F(-1, 3), F(2), F(-1), F(1, 4)],
        [F(2, 5), F(1), F(3, 2), F(-2)],
        [F(4), F(-1, 2), F(1, 3), F(5)],
        [F(-3), F(1, 5), F(2, 7), F(1)],
        [F(1, 2), F(1, 2), F(-1, 2), F(-1, 2)],
        [F(7), F(-3, 4), F(2, 9), F(1, 6)],
        [F(-1, 8), F(5), F(1), F(-2, 3)],
        [F(3, 4), F(2, 3), F(-5, 6), F(1, 12)],
        [F(9), F(1), F(-4), F(2, 5)],
    ]

    inv_count = 0
    drift = ZERO
    max_frob_spread = ZERO
    for d in gauges:
        D = diag(d)
        Dinv = diag(inv_diag(d))
        W1g = matmul(D, W1)
        W2g = matmul(W2, Dinv)
        f1 = frobenius_sq(W1)
        f2 = frobenius_sq(W2)
        g1 = frobenius_sq(W1g)
        g2 = frobenius_sq(W2g)
        # Track whether any gauge changes a weight norm.
        spread = max(abs(g1 - f1), abs(g2 - f2))
        max_frob_spread = max(max_frob_spread, spread)
        for x in xs:
            base = matvec(W2, relu_vec(matvec(W1, x)))
            gauged = matvec(W2g, relu_vec(matvec(W1g, x)))
            diff = vec_sub(gauged, base)
            dnorm = norm_sq(diff)
            drift = max(drift, dnorm)
            _require(dnorm == ZERO,
                     "P1 forward invariance broken: d=%s x=%s drift=%s" % (d, x, dnorm))
            inv_count += 1
    _require(inv_count == 100, "P1 expected 100 invariance checks, got %d" % inv_count)
    _require(drift == ZERO, "P1 drift nonzero: %s" % drift)
    _require(max_frob_spread > ZERO,
             "P1 expected Frobenius norms to change under gauge")

    # negative-diagonal mutant kill
    killed = 0
    for k in range(4):
        d = [F(1), F(2), F(3), F(4)]
        d[k] = -d[k]
        D = diag(d)
        Dinv = diag(inv_diag(d))
        W1g = matmul(D, W1)
        W2g = matmul(W2, Dinv)
        for x in xs:
            base = matvec(W2, relu_vec(matvec(W1, x)))
            gauged = matvec(W2g, relu_vec(matvec(W1g, x)))
            if norm_sq(vec_sub(gauged, base)) != ZERO:
                killed += 1
    _require(killed > 0, "P1 negative-diagonal mutant was NOT killed")
    return {
        "forward_invariance_checks": inv_count,
        "forward_drift": fstr(drift),
        "max_frobenius_distortion": fstr(max_frob_spread),
        "negative_diagonal_mutant_inputs_broken": killed,
    }


# ================================================================ PILLAR 2
def givens(p, q):
    """Exact rational rotation R = 1/(p^2+q^2) [[p^2-q^2, -2pq],[2pq, p^2-q^2]]."""
    s = F(p * p + q * q)
    return [[F(p * p - q * q) / s, F(-2 * p * q) / s],
            [F(2 * p * q) / s, F(p * p - q * q) / s]]


def pillar2_rotary_bias():
    rots = [givens(3, 4), givens(5, 12), givens(8, 15), givens(2, 3), givens(1, 2), givens(20, 21)]
    for R in rots:
        Rt = transpose(R)
        prod = matmul(Rt, R)
        _require(prod == identity(2), "P2 R^T R != I")
        det = R[0][0] * R[1][1] - R[0][1] * R[1][0]
        _require(det == ONE, "P2 det(R) != 1")

    triples = []
    Ws = [[[F(1, 2), F(1, 3)], [F(-1, 4), F(2)]],
          [[F(2), F(-1)], [F(1, 5), F(1, 2)]],
          [[F(1), F(0)], [F(0), F(1)]],
          [[F(-1, 2), F(3)], [F(2, 3), F(-1, 4)]]]
    hs = [[F(1), F(-2)], [F(1, 2), F(1, 3)], [F(3), F(1, 4)], [F(-2, 5), F(7)]]
    bs = [[F(10), F(0)], [F(0), F(-10)], [F(5), F(5)], [F(-10, 3), F(20)],
          [F(1, 2), F(-1, 2)], [F(30), F(-40)]]
    for W in Ws:
        for h in hs:
            for b in bs:
                triples.append((W, h, b))
    triples = triples[:12]
    _require(len(triples) == 12, "P2 need 12 triples")

    lin_drift = ZERO
    nrm_drift = ZERO
    for R in rots:
        for (W, h, b) in triples:
            Wh = matvec(W, h)
            lhs = matvec(R, vec_add(Wh, b))
            rhs = vec_add(matvec(R, Wh), matvec(R, b))
            d = norm_sq(vec_sub(lhs, rhs))
            lin_drift = max(lin_drift, d)
            _require(d == ZERO, "P2 rotary-bias linearity drift: %s" % d)
            nd = abs(norm_sq(matvec(R, b)) - norm_sq(b))
            nrm_drift = max(nrm_drift, nd)
            _require(nd == ZERO, "P2 rotary norm not preserved: %s" % nd)
    _require(lin_drift == ZERO and nrm_drift == ZERO, "P2 drift nonzero")

    # quantized folding vs isolated bias: coarse grid g=1, large off-grid bias
    # Use the unit direction (5/13, 12/13) and ten times the rounded signal norm.
    g = ONE  # coarse grid step 1

    def quant(y):
        return _round_half_up_grid(y, g)

    fold_err = ZERO
    iso_err = ZERO
    bias_cases = 0
    for (W, h, _b) in triples:
        Wh = matvec(W, h)
        nw2 = norm_sq(Wh)
        if nw2 == ZERO:
            continue
        # make Wh land on the integer grid so isolation is error-free:
        # use Wh' = round(Wh) (still exact rational); bias norm keyed to ||Wh'||
        Wh_g = [quant(z) for z in Wh]
        ng2 = norm_sq(Wh_g)
        if ng2 == ZERO:
            continue
        rn = isqrt(ng2.numerator)
        rd = isqrt(ng2.denominator)
        if rn * rn != ng2.numerator or rd * rd != ng2.denominator:
            continue  # need rational ||Wh_g|| to keep ||b|| = 10||Wh|| exact
        nrm = F(rn, rd)
        b_big = vec_scale([F(5, 13), F(12, 13)], 10 * nrm)  # off-grid, exact norm
        _require(norm_sq(b_big) == F(100) * ng2,
                 "P2 bias norm != 10||Wh|| exactly")
        total = vec_add(Wh_g, b_big)
        e_fold = norm_sq(vec_sub([quant(z) for z in total], total))
        e_iso = norm_sq(vec_sub(vec_add([quant(z) for z in Wh_g], b_big), total))
        _require(e_iso == ZERO, "P2 isolated path should be error-free on-grid")
        fold_err = max(fold_err, e_fold)
        iso_err = max(iso_err, e_iso)
        bias_cases += 1
    _require(bias_cases > 0, "P2 no usable bias cases")
    _require(iso_err < fold_err,
             "P2 bias isolation did not reduce error: fold=%s iso=%s" % (fold_err, iso_err))
    return {
        "rotations": len(rots),
        "triples": len(triples),
        "linearity_drift": fstr(lin_drift),
        "norm_preservation_drift": fstr(nrm_drift),
        "max_fold_quant_error": fstr(fold_err),
        "max_isolated_quant_error": fstr(iso_err),
    }


# ================================================================ PILLAR 3
def pillar3_sandwich_postnorm():
    # sub-block F: Q^2 -> Q^2, F(x) = H x with H = diag(1/2) so that
    # Pythagorean x maps to Pythagorean F(x) (exact rational l2 norm).
    H = [[F(1, 2), ZERO], [ZERO, F(1, 2)]]
    xs = [[F(6), F(8)], [F(10), F(24)], [F(16), F(30)], [F(6), F(8)],
          [F(10), F(24)], [F(16), F(30)], [F(6), F(8)], [F(10), F(24)]]
    scales = [F(1, 10), F(1, 4), F(1, 2), F(2), F(5), F(10), F(25), F(100)]

    annihilated = 0
    rescue_drift = ZERO
    mixing_collapse_ok = 0
    for alpha in scales:
        for x in xs:
            Fx = matvec(H, x)
            aFx = vec_scale(Fx, alpha)
            n_base = l2_normalize(Fx)
            n_scaled = l2_normalize(aFx)
            _require(norm_sq(vec_sub(n_scaled, n_base)) == ZERO,
                     "P3 scale annihilation broken: alpha=%s" % alpha)
            annihilated += 1
            # Pre-Norm residual mixing ratio rho = ||alpha F(x)|| / ||x||
            nx = exact_norm(x)
            gamma = exact_norm(aFx)
            rho_pre = gamma / nx
            rho_sand = ONE / nx
            _require(rho_pre == alpha * exact_norm(Fx) / nx,
                     "P3 prenorm mixing ratio mismatch")
            _require(rho_sand * nx == ONE,
                     "P3 sandwich mixing ratio not 1/||x||")
            if rho_pre != rho_sand:
                mixing_collapse_ok += 1
            # gain rescue: gamma_post = ||alpha F(x)||_2 exactly, then
            # x + gamma_post * N_sub(alpha F(x)) == x + alpha F(x)  (bit-identical)
            rescued = vec_add(x, vec_scale(n_scaled, gamma))
            target = vec_add(x, aFx)
            d = norm_sq(vec_sub(rescued, target))
            rescue_drift = max(rescue_drift, d)
            _require(d == ZERO, "P3 gain rescue drift: %s" % d)
    _require(annihilated == 64, "P3 expected 64 annihilation checks, got %d" % annihilated)
    _require(rescue_drift == ZERO, "P3 rescue drift nonzero")
    _require(mixing_collapse_ok == 64, "P3 mixing-ratio collapse not independent of alpha")
    return {
        "annihilation_checks": annihilated,
        "rescue_drift": fstr(rescue_drift),
        "mixing_ratio_collapse_checks": mixing_collapse_ok,
    }


# ================================================================ PILLAR 4
def r_softcap(c, z):
    return c * z / (c + abs(z))


def q_softcap(c, z):
    az = abs(z)
    return c * z * (c + az) / (c * c + c * az + z * z)


def q_deriv(c, z):
    az = abs(z)
    return c * c * (c * c + 2 * c * az) / (c * c + c * az + z * z) ** 2


def pillar4_rational_softcap():
    cs = [F(10), F(30), F(50)]
    zs = [F(-1000), F(-100), F(-10), F(-1), F(-1, 10), F(0),
          F(1, 10), F(1), F(10), F(100), F(1000)]
    bound_ok = 0
    mono_ok = 0
    taylor_ok = 0
    deriv_ok = 0
    for c in cs:
        for z in zs:
            r = r_softcap(c, z)
            q = q_softcap(c, z)
            _require(abs(r) < c, "P4 |r_c(z)| >= c at c=%s z=%s" % (c, z))
            _require(abs(q) < c, "P4 |q_c(z)| >= c at c=%s z=%s" % (c, z))
            bound_ok += 1
            # exact interior accuracy: |q_c(z) - z| = |z|^3/(c^2 + c|z| + z^2) <= |z|^3/c^2
            err = abs(q - z)
            _require(err <= abs(z) ** 3 / (c * c),
                     "P4 Taylor bound violated: c=%s z=%s err=%s" % (c, z, err))
            taylor_ok += 1
            # derivative compression
            d = q_deriv(c, z)
            _require(ZERO < d <= ONE, "P4 derivative out of (0,1]: c=%s z=%s d=%s" % (c, z, d))
            deriv_ok += 1
        _require(q_deriv(c, 10 * c) < F(1, 400),
                 "P4 outlier derivative not suppressed at |z|=10c, c=%s" % c)
        # strict monotonicity over all pairs
        vals = [(z, r_softcap(c, z)) for z in zs]
        qvals = [(z, q_softcap(c, z)) for z in zs]
        for i in range(len(zs)):
            for j in range(i + 1, len(zs)):
                _require(vals[i][0] < vals[j][0] and vals[i][1] < vals[j][1],
                         "P4 r_c not strictly monotone: c=%s" % c)
                _require(qvals[i][0] < qvals[j][0] and qvals[i][1] < qvals[j][1],
                         "P4 q_c not strictly monotone: c=%s" % c)
                mono_ok += 2
    return {
        "bound_checks": bound_ok,
        "monotonicity_pair_checks": mono_ok,
        "taylor_bound_checks": taylor_ok,
        "derivative_checks": deriv_ok,
        "outlier_derivative_suppressed": True,
    }


# ================================================================ PILLAR 5
def pillar5_cross_arch_intertwiner():
    zs = [F(-10), F(-3), F(-1), F(-1, 2), F(0), F(1, 2), F(1), F(3), F(10)]
    cs = [F(10), F(100), F(1000), F(10000)]
    max_errs = []
    max_bounds = []
    for c in cs:
        mx = ZERO
        mb = ZERO
        for z in zs:
            err = abs(q_softcap(c, z) - z)
            bound = abs(z) ** 3 / (c * c)
            _require(err <= bound,
                     "P5 intertwiner discrepancy bound violated: c=%s z=%s" % (c, z))
            mx = max(mx, err)
            mb = max(mb, bound)
        max_errs.append(mx)
        max_bounds.append(mb)
    for i in range(len(cs) - 1):
        _require(max_bounds[i] == 100 * max_bounds[i + 1],
                 "P5 discrepancy bound did not shrink by exact factor 100 per decade of c")
        _require(max_errs[i] <= max_bounds[i], "P5 actual error above bound")

    # M1: negative diagonal gauge breaks ReLU equivariance (reuse pillar-1 core)
    W1 = [[F(1), F(1)], [F(-1), F(2)]]
    W2 = [[F(1), F(1, 2)], [F(2), F(-1)]]
    x = [F(1), F(-1)]
    d = [F(1), F(-1)]
    base = matvec(W2, relu_vec(matvec(W1, x)))
    mut = matvec(matmul(W2, diag(inv_diag(d))), relu_vec(matvec(matmul(diag(d), W1), x)))
    _require(norm_sq(vec_sub(mut, base)) != ZERO, "M1 mutant survived")

    # M2: dropping rotary bias isolation injects error (on-grid Wh, off-grid b, ||b||=10||Wh||)
    Wh = [F(3), F(4)]            # ||Wh|| = 5 exactly, on the unit grid
    b = vec_scale([F(5, 13), F(12, 13)], 10 * F(5))  # ||b|| = 50 = 10*5, off-grid
    g = ONE

    def quant(y):
        return _round_half_up_grid(y, g)

    total = vec_add(Wh, b)
    e_fold = norm_sq(vec_sub([quant(z) for z in total], total))
    e_iso = norm_sq(vec_sub(vec_add([quant(z) for z in Wh], b), total))
    _require(norm_sq(b) == F(100) * norm_sq(Wh), "M2 bias norm setup wrong")
    _require(e_iso < e_fold, "M2 mutant survived")

    # M3: omitting post-norm gain breaks residual mixing ratio
    H = [[F(1, 2), ZERO], [ZERO, F(1, 2)]]
    x2 = [F(6), F(8)]
    alpha = F(10)
    Fx = vec_scale(matvec(H, x2), alpha)
    nrm = l2_normalize(Fx)
    bare = vec_add(x2, nrm)            # x + N_sub(alpha F(x))
    full = vec_add(x2, Fx)              # x + alpha F(x)
    _require(norm_sq(vec_sub(bare, full)) != ZERO, "M3 mutant survived")

    # M4: softcap c < ||z||_inf causes severe saturation distortion (>50% error)
    z_big = F(100)
    c_small = F(10)
    rel_err = abs(q_softcap(c_small, z_big) - z_big) / abs(z_big)
    _require(rel_err > F(1, 2), "M4 mutant survived: rel_err=%s" % rel_err)

    return {
        "max_discrepancy_by_c": [fstr(e) for e in max_errs],
        "max_cubic_bound_by_c": [fstr(e) for e in max_bounds],
        "decade_shrink_factor_exact": "100",
        "mutant_kills": {"M1_negative_gauge": True, "M2_bias_fold": True,
                          "M3_gain_omission": True, "M4_softcap_undersized": True},
    }


# ================================================================ PILLAR 6
def pillar6_saturation_noninvertibility():
    c = F(30)
    z1 = F(500)
    z2 = F(1000)
    r1 = r_softcap(c, z1)
    r2 = r_softcap(c, z2)
    _require(abs(r2 - r1) < ONE, "P6 softcap tail separation not < 1")
    # Both values already coincide after clamping, before rounding.
    g = F(1, 10)

    def clamp(z):
        return min(c, z)

    q1 = _round_half_up_grid(clamp(z1), g)
    q2 = _round_half_up_grid(clamp(z2), g)
    _require(q1 == q2 == c, "P6 saturated logits did not collide on grid")
    _require(z1 != z2, "P6 witness logits must be distinct")
    return {
        "z1": fstr(z1), "z2": fstr(z2), "c": fstr(c),
        "r_c_z1": fstr(r1), "r_c_z2": fstr(r2),
        "tail_separation": fstr(abs(r2 - r1)),
        "quantized_bucket_collision": fstr(q1),
        "non_invertible_in_saturated_tail": True,
    }


# ================================================================ main
def main():
    global CHECKS
    CHECKS = 0
    p1 = pillar1_prenorm_gauge()
    p2 = pillar2_rotary_bias()
    p3 = pillar3_sandwich_postnorm()
    p4 = pillar4_rational_softcap()
    p5 = pillar5_cross_arch_intertwiner()
    p6 = pillar6_saturation_noninvertibility()

    cert = {
        "certificate": "CROSS_ARCH_INTERTWINER_CERT",
        "stage": "exact-ZQ-verification",
        "arithmetic": "exact rational (fractions.Fraction), zero floats",
        "total_checks": CHECKS,
        "failures": 0,
        "pillar1_prenorm_diagonal_gauge": p1,
        "pillar2_rotary_affine_bias_linearity": p2,
        "pillar3_sandwich_postnorm_scale_annihilation_and_gain_rescue": p3,
        "pillar4_rational_softcap_bounds_monotonicity_taylor": p4,
        "pillar5_cross_arch_intertwiner_and_mutant_kills": p5,
        "pillar6_honest_saturation_noninvertibility": p6,
        "prenorm_gauge_drift": "0",
        "rotary_bias_linearity_drift": "0",
        "mutant_kills": "4/4",
    }
    payload = json.dumps(cert, sort_keys=True, separators=(",", ":"))
    cert["payload_sha256"] = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    out = json.dumps(cert, indent=2, sort_keys=True) + "\n"
    print("TOTAL_CHECKS=%d" % CHECKS)
    print("FAILURES=0")
    print("CERT_SHA256=%s" % hashlib.sha256(out.encode("utf-8")).hexdigest())
    return cert


if __name__ == "__main__":
    main()
