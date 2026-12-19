#!/usr/bin/env python3
"""Exact rational verifier and 88-mutant suite for Caelis x HoloSphere x Sleep Resolvent.

Pure Python standard library (int and fractions.Fraction only; zero floats; zero bare asserts).
Cross-verifies:
  Family 1: WT-NREM === Caelis Thomson-Schur resolvent equivalence, variational optimality,
            AM-GM eigenmode distortion ceiling, and dreaming-Hopfield push-through.
  Family 2: Exact d=3 and d=4 (SU(2) ~= S^3) Faddeev-LeVerrier generating identity,
            Newton-Faddeev traces, Cayley-Hamilton, polynomial effective dimension,
            and zero-Cholesky WT-NREM equivalence (independently cross-checked by Gauss-Jordan).
  Family 3: Cnidarian bond-Laplacian / ridge Foster leverage in [0, 1), exact sum rule
            d_eff(lam) <= rank(S), strict lam-monotonicity, grounded ridge bond-Laplacian PSD,
            and exact Cauchy-Schwarz spherical quadrature variance reduction on S^3.
  Family 4: Drosophila-inspired dual-threshold Schmitt-trigger SU(2) rational Cayley
            frame-lock: zero-waste clean invariance, sharp Lipschitz dwell, anti-chattering,
            Euler 4-square norm conservation, and 4x4 orthogonal Cayley matrix equivalence.
"""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys


class VerificationError(RuntimeError):
    """Raised when any exact algebraic identity, guard, or invariant fails."""


def require(cond, msg):
    if not cond:
        raise VerificationError(msg)


def frac_str(x):
    if not isinstance(x, Fraction):
        raise VerificationError("expected Fraction for formatting")
    if x.denominator == 1:
        return str(x.numerator)
    return f"{x.numerator}/{x.denominator}"


def mat_eye(n):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_zero(rows, cols):
    return [[Fraction(0) for _ in range(cols)] for _ in range(rows)]


def mat_from_ints(rows):
    return [[Fraction(v) for v in row] for row in rows]


def mat_transpose(a):
    rows = len(a)
    cols = len(a[0])
    return [[a[i][j] for i in range(rows)] for j in range(cols)]


def mat_add(a, b):
    rows = len(a)
    cols = len(a[0])
    return [[a[i][j] + b[i][j] for j in range(cols)] for i in range(rows)]


def mat_sub(a, b):
    rows = len(a)
    cols = len(a[0])
    return [[a[i][j] - b[i][j] for j in range(cols)] for i in range(rows)]


def mat_scale(s, a):
    return [[s * v for v in row] for row in a]


def mat_mul(a, b):
    r = len(a)
    k = len(a[0])
    c = len(b[0])
    require(k == len(b), "matrix dimension mismatch in mat_mul")
    out = []
    for i in range(r):
        row = []
        for j in range(c):
            acc = Fraction(0)
            for t in range(k):
                acc += a[i][t] * b[t][j]
            row.append(acc)
        out.append(row)
    return out


def mat_vec(a, v):
    return [sum((a[i][j] * v[j] for j in range(len(v))), Fraction(0)) for i in range(len(a))]


def vec_dot(u, v):
    return sum((u[i] * v[i] for i in range(len(u))), Fraction(0))


def vec_norm_sq(u):
    return vec_dot(u, u)


def mat_trace(a):
    return sum((a[i][i] for i in range(len(a))), Fraction(0))


def mat_frob_sq(a):
    acc = Fraction(0)
    for row in a:
        for v in row:
            acc += v * v
    return acc


def mat_eq(a, b):
    if len(a) != len(b) or len(a[0]) != len(b[0]):
        return False
    for i in range(len(a)):
        for j in range(len(a[0])):
            if a[i][j] != b[i][j]:
                return False
    return True


def mat_is_symmetric(a):
    n = len(a)
    for i in range(n):
        for j in range(i + 1, n):
            if a[i][j] != a[j][i]:
                return False
    return True


def mat_inv_gauss_jordan(a):
    """Independent exact Gauss-Jordan matrix inverse over Q (zero shared code with Faddeev)."""
    n = len(a)
    aug = [
        [a[i][j] for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        require(piv >= 0, "singular matrix in Gauss-Jordan inverse")
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for j in range(2 * n):
            aug[col][j] /= pv
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for j in range(2 * n):
                    aug[r][j] -= fac * aug[col][j]
    return [row[n:] for row in aug]


def det2(m):
    return m[0][0] * m[1][1] - m[0][1] * m[1][0]


def det3(m):
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def submat3(m, skip_r, skip_c):
    rows = [r for r in range(4) if r != skip_r]
    cols = [c for c in range(4) if c != skip_c]
    return [[m[r][c] for c in cols] for r in rows]


def det4(m):
    acc = Fraction(0)
    for c in range(4):
        minor = det3(submat3(m, 0, c))
        if c % 2 == 0:
            acc += m[0][c] * minor
        else:
            acc -= m[0][c] * minor
    return acc


def empirical_cov(vecs, weights):
    d = len(vecs[0])
    s = mat_zero(d, d)
    for u, w in zip(vecs, weights):
        for i in range(d):
            for j in range(d):
                s[i][j] += w * u[i] * u[j]
    return s


def faddeev3(s, lam, mutant_id=0):
    """Exact d=3 Faddeev-LeVerrier invariants and resolvent adjugate."""
    eye = mat_eye(3)
    e1 = (
        s[0][0] + s[1][1] - s[2][2]
        if mutant_id == 23
        else s[0][0] + s[1][1] + s[2][2]
    )
    minor01 = (
        s[0][0] * s[1][1] + s[0][1] * s[1][0]
        if mutant_id == 24
        else s[0][0] * s[1][1] - s[0][1] * s[1][0]
    )
    e2 = (
        minor01
        + (s[0][0] * s[2][2] - s[0][2] * s[2][0])
        + (s[1][1] * s[2][2] - s[1][2] * s[2][1])
    )
    c00 = s[0][0] * (s[1][1] * s[2][2] - s[1][2] * s[2][1])
    c01 = s[0][1] * (s[1][0] * s[2][2] - s[1][2] * s[2][0])
    c02 = s[0][2] * (s[1][0] * s[2][1] - s[1][1] * s[2][0])
    e3 = (c00 + c01 + c02) if mutant_id == 25 else (c00 - c01 + c02)

    b0 = eye
    b1 = mat_add(mat_scale(e1, eye), s) if mutant_id == 26 else mat_sub(mat_scale(e1, eye), s)
    b2 = (
        mat_add(mat_scale(e2, eye), mat_mul(s, b1))
        if mutant_id == 27
        else mat_sub(mat_scale(e2, eye), mat_mul(s, b1))
    )

    d_poly = (
        Fraction(1) + lam * e1 + (lam * lam) * e2
        if mutant_id == 28
        else Fraction(1) + lam * e1 + (lam * lam) * e2 + (lam * lam * lam) * e3
    )
    r_mat = (
        mat_add(b0, mat_scale(lam, b1))
        if mutant_id == 29
        else mat_add(mat_add(b0, mat_scale(lam, b1)), mat_scale(lam * lam, b2))
    )
    return (e1, e2, e3), (b0, b1, b2), d_poly, r_mat


def faddeev4(s, lam, mutant_id=0):
    """Exact d=4 division-free Faddeev-LeVerrier invariants and resolvent adjugate."""
    eye = mat_eye(4)
    e1 = (
        s[0][0] + s[1][1] + s[2][2] - s[3][3]
        if mutant_id == 30
        else s[0][0] + s[1][1] + s[2][2] + s[3][3]
    )
    e2 = Fraction(0)
    for i in range(4):
        for j in range(i + 1, 4):
            if mutant_id == 31 and i == 0 and j == 1:
                e2 += s[i][i] * s[j][j] + s[i][j] * s[j][i]
            else:
                e2 += s[i][i] * s[j][j] - s[i][j] * s[j][i]
    e3 = Fraction(0)
    for k in range(4):
        minor3 = det3(submat3(s, k, k))
        if mutant_id == 32 and k == 3:
            e3 -= minor3
        else:
            e3 += minor3
    e4 = Fraction(0)
    for c in range(4):
        minor = det3(submat3(s, 0, c))
        if c % 2 == 0 or (mutant_id == 33 and c == 1):
            e4 += s[0][c] * minor
        else:
            e4 -= s[0][c] * minor

    b0 = eye
    b1 = mat_add(mat_scale(e1, eye), s) if mutant_id == 34 else mat_sub(mat_scale(e1, eye), s)
    b2 = (
        mat_add(mat_scale(e2, eye), mat_mul(s, b1))
        if mutant_id == 35
        else mat_sub(mat_scale(e2, eye), mat_mul(s, b1))
    )
    b3_src = b1 if mutant_id == 37 else b2
    b3 = (
        mat_add(mat_scale(e3, eye), mat_mul(s, b3_src))
        if mutant_id == 36
        else mat_sub(mat_scale(e3, eye), mat_mul(s, b3_src))
    )

    l2 = lam * lam
    l3 = l2 * lam
    l4 = l3 * lam
    if mutant_id == 38:
        d_poly = Fraction(1) + lam * e1 + l2 * e2 + l3 * e3
    elif mutant_id == 39:
        d_poly = Fraction(1) - lam * e1 + l2 * e2 + l3 * e3 + l4 * e4
    else:
        d_poly = Fraction(1) + lam * e1 + l2 * e2 + l3 * e3 + l4 * e4

    if mutant_id == 40:
        r_mat = mat_add(mat_add(b0, mat_scale(lam, b1)), mat_scale(l2, b2))
    elif mutant_id == 41:
        r_mat = mat_add(
            mat_add(b0, mat_scale(lam, b1)),
            mat_add(mat_scale(l2, b2), mat_scale(l2, b3)),
        )
    else:
        r_mat = mat_add(
            mat_add(b0, mat_scale(lam, b1)),
            mat_add(mat_scale(l2, b2), mat_scale(l3, b3)),
        )
    return (e1, e2, e3, e4), (b0, b1, b2, b3), d_poly, r_mat


def verify_family1(mutant_id=0):
    """Family 1: WT-NREM === Caelis Thomson-Schur, variational optimality, AM-GM, push-through."""
    s = mat_from_ints([[5, 2], [2, 2]])
    w_mat = mat_from_ints([[3, -1], [2, 4]])
    delta = mat_from_ints([[1, -2], [0, 1]])
    a = Fraction(1, 2)
    if mutant_id == 1:
        lam = Fraction(1) * a
    elif mutant_id == 2:
        lam = Fraction(-1) / a
    else:
        lam = Fraction(1) / a
    gamma = Fraction(1, 3)

    require(a > 0, "ridge a must be positive")
    require(lam > 0, "dual ridge lambda must be positive")
    require(a * lam == Fraction(1), "a * lambda must equal 1")
    require(mat_is_symmetric(s), "S must be symmetric")

    # (H + a I)^{-1} === lam * (I + lam S)^{-1}
    eye2 = mat_eye(2)
    h_plus_a = mat_sub(s, mat_scale(a, eye2)) if mutant_id == 3 else mat_add(s, mat_scale(a, eye2))
    i_plus_ls = mat_add(eye2, mat_scale(lam, s))
    inv_ha = mat_inv_gauss_jordan(h_plus_a)
    inv_ils = mat_inv_gauss_jordan(i_plus_ls)

    lhs_res = inv_ha
    if mutant_id == 4:
        rhs_res = inv_ils
    elif mutant_id == 5:
        rhs_res = mat_scale(-lam, inv_ils)
    else:
        rhs_res = mat_scale(lam, inv_ils)
    require(mat_eq(lhs_res, rhs_res), "WT-NREM resolvent != lam*(I + lam*S)^(-1)")

    # WT-NREM filter equivalence: W(I - (1-gamma)a(H+aI)^-1) == W(I - (1-gamma)(I+lam*S)^-1)
    one_m_g = (Fraction(1) + gamma) if mutant_id == 6 else (Fraction(1) - gamma)
    w_wt_ha = mat_mul(w_mat, mat_sub(eye2, mat_scale(one_m_g * a, inv_ha)))
    w_wt_ls = mat_mul(
        w_mat,
        mat_add(eye2, mat_scale(one_m_g, inv_ils))
        if mutant_id == 7
        else mat_sub(eye2, mat_scale(one_m_g, inv_ils)),
    )
    w_wt_alt = mat_mul(
        w_mat,
        mat_sub(mat_scale(gamma, eye2), mat_scale(one_m_g * lam, mat_mul(s, inv_ils)))
        if mutant_id == 8
        else mat_add(mat_scale(gamma, eye2), mat_scale(one_m_g * lam, mat_mul(s, inv_ils))),
    )
    require(mat_eq(w_wt_ha, w_wt_ls), "WT-NREM filter mismatch between H+aI and I+lam*S forms")
    require(mat_eq(w_wt_ls, w_wt_alt), "WT-NREM filter mismatch with signal-retention form")

    # Normal equation: W_WT (I + lam*S) = W (gamma I + lam*S)
    norm_lhs = mat_mul(i_plus_ls, w_wt_ls) if mutant_id == 10 else mat_mul(w_wt_ls, i_plus_ls)
    norm_rhs = mat_mul(
        w_mat,
        mat_add(eye2 if mutant_id == 9 else mat_scale(gamma, eye2), mat_scale(lam, s)),
    )
    require(mat_eq(norm_lhs, norm_rhs), "WT-NREM normal equation failed")

    # Variational optimality: L_lam(W') = lam tr((W'-W) S (W'-W)^T) + ||W' - gamma W||_F^2
    def wt_loss(w_cand):
        diff_w = mat_sub(w_cand, w_mat)
        tr_w = mat_trace(mat_mul(mat_mul(diff_w, s), mat_transpose(diff_w)))
        term1 = tr_w if mutant_id == 11 else lam * tr_w
        diff_g = mat_sub(w_cand, w_mat if mutant_id == 13 else mat_scale(gamma, w_mat))
        term2 = mat_frob_sq(diff_g)
        return (term1 - term2) if mutant_id == 12 else (term1 + term2)

    loss_opt = wt_loss(w_wt_ls)
    w_pert = mat_add(w_wt_ls, delta)
    loss_pert = wt_loss(w_pert)
    excess = loss_pert - loss_opt
    expected_excess = mat_trace(mat_mul(mat_mul(delta, i_plus_ls), mat_transpose(delta)))
    require(excess == expected_excess, "variational quadratic excess mismatch")
    require(excess > mat_frob_sq(delta) and excess > 0, "variational excess not strictly positive")

    # Eigenmode filter F_WT(mu; lam, gamma) and sharp AM-GM distortion ceiling
    gamma_am = Fraction(1, 3)
    lam_am = Fraction(2)
    a_am = Fraction(1) / lam_am

    def f_wt(mu):
        denom = (Fraction(1) + mu) if mutant_id == 16 else (Fraction(1) + lam_am * mu)
        delta_f = (Fraction(1) - gamma_am) / denom
        return (Fraction(1) + delta_f) if mutant_id == 17 else (Fraction(1) - delta_f)

    def mode_dist(mu):
        df = Fraction(1) - f_wt(mu)
        return (mu * df) if mutant_id == 15 else (mu * df * df)

    ceil_am = (Fraction(1) - gamma_am) ** 2 * a_am / Fraction(8 if mutant_id == 14 else 4)
    dist_eq = mode_dist(a_am)
    dist_hi = mode_dist(Fraction(2))
    dist_lo = mode_dist(Fraction(1, 8))
    require(dist_eq == ceil_am, "AM-GM distortion equality at mu=a failed")
    require(dist_hi < ceil_am and dist_lo < ceil_am, "AM-GM strict interior ceiling failed")

    f0 = f_wt(Fraction(0))
    f1 = f_wt(Fraction(1, 2))
    f2 = f_wt(Fraction(2))
    require(f0 == gamma_am, "nullspace eigenmode shrinkage F_WT(0) != gamma")
    require(gamma_am < f1 < f2 < Fraction(1), "eigenmode transfer monotonicity failed")

    # Dreaming-Hopfield push-through (U in Z^{3x2}, S = U^T U, G = U U^T)
    u_pt = mat_from_ints([[2, 1], [-1, 2], [1, -1]])
    u_pt_t = mat_transpose(u_pt)
    s_pt = mat_mul(u_pt_t, u_pt)
    g_pt = mat_mul(u_pt, u_pt_t)
    eye3 = mat_eye(3)
    lam_pt = Fraction(2)
    pt_lhs = mat_mul(mat_add(eye3, mat_scale(lam_pt, g_pt)), u_pt)
    pt_rhs = mat_mul(
        u_pt,
        mat_sub(eye2, mat_scale(lam_pt, s_pt))
        if mutant_id == 18
        else mat_add(eye2, mat_scale(lam_pt, s_pt)),
    )
    require(mat_eq(pt_lhs, pt_rhs), "push-through algebraic identity failed")

    inv_g = mat_inv_gauss_jordan(mat_add(eye3, mat_scale(lam_pt, g_pt)))
    inv_s = mat_inv_gauss_jordan(mat_add(eye2, mat_scale(lam_pt, s_pt)))
    inter_lhs = mat_mul(inv_g, mat_scale(Fraction(2), u_pt) if mutant_id == 20 else u_pt)
    inter_rhs = mat_mul(mat_scale(lam_pt, u_pt) if mutant_id == 19 else u_pt, inv_s)
    require(mat_eq(inter_lhs, inter_rhs), "resolvent push-through intertwining failed")

    # Check dual Hopfield dreaming operator G(t) = (1+t) U^T (I + lam G)^-1 U == (1+t) (I + lam S)^-1 S
    t_scale = Fraction(3)
    dream_dual = mat_scale(
        Fraction(1) + t_scale,
        mat_mul(
            mat_mul(u_pt_t, inv_g),
            mat_scale(Fraction(2), u_pt) if mutant_id == 22 else u_pt,
        ),
    )
    dream_prim = mat_scale(
        t_scale if mutant_id == 21 else (Fraction(1) + t_scale),
        mat_mul(inv_s, s_pt),
    )
    require(mat_eq(dream_dual, dream_prim), "dual vs primal dreaming operator mismatch")

    return {
        "det_i_plus_lam_s_2x2": frac_str(det2(i_plus_ls)),
        "wt_loss_opt": frac_str(loss_opt),
        "wt_loss_pert": frac_str(loss_pert),
        "wt_variational_excess": frac_str(excess),
        "amgm_ceiling_at_a": frac_str(ceil_am),
        "amgm_dist_at_mu2": frac_str(dist_hi),
        "pushthrough_det_dual_3x3": frac_str(det3(mat_add(eye3, mat_scale(lam_pt, g_pt)))),
        "pushthrough_det_primal_2x2": frac_str(det2(mat_add(eye2, mat_scale(lam_pt, s_pt)))),
    }


def s3_anisotropic_dataset():
    """6 exact rational points on S^3 scaled by 3 (norm^2 = 9) with anisotropic cluster + outlier."""
    vecs_int = [
        [3, 0, 0, 0],
        [2, 2, 1, 0],
        [2, -2, 1, 0],
        [2, 1, -2, 0],
        [1, 2, 0, 2],
        [0, 0, 0, 3],
    ]
    weights_int = [2, 2, 1, 1, 1, 1]
    vecs = [[Fraction(x) for x in v] for v in vecs_int]
    weights = [Fraction(w) for w in weights_int]
    return vecs, weights


def verify_family2(mutant_id=0):
    """Family 2: Exact d=3 & d=4 Faddeev-LeVerrier generating identity & zero-Cholesky WT-NREM."""
    # Witness 2A: d=3 empirical SPD covariance
    u3 = [
        [Fraction(2), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(2), Fraction(1)],
        [Fraction(1), Fraction(-1), Fraction(2)],
        [Fraction(1), Fraction(1), Fraction(1)],
    ]
    w3_wts = [Fraction(1), Fraction(2), Fraction(1), Fraction(1)]
    s3 = empirical_cov(u3, w3_wts)
    w3 = mat_from_ints([[1, 2, -1], [3, 0, 2], [-1, 1, 4]])
    lam3 = Fraction(2)
    gamma3 = Fraction(1, 3)

    (e1_3, e2_3, e3_3), (b0_3, b1_3, b2_3), d3_poly, r3_mat = faddeev3(s3, lam3, mutant_id)
    i_plus_l3s3 = mat_add(mat_eye(3), mat_scale(lam3, s3))
    d3_det = det3(i_plus_l3s3)
    require(d3_poly == d3_det and d3_poly > 0, "d=3 char poly != det3(I+lam*S)")
    require(mat_trace(mat_mul(s3, b0_3)) == e1_3, "d=3 Newton p=1 failed")
    require(mat_trace(mat_mul(s3, b1_3)) == Fraction(2) * e2_3, "d=3 Newton p=2 failed")
    require(mat_trace(mat_mul(s3, b2_3)) == Fraction(3) * e3_3, "d=3 Newton p=3 failed")
    require(mat_eq(mat_mul(i_plus_l3s3, r3_mat), mat_scale(d3_poly, mat_eye(3))), "d=3 left Faddeev identity failed")
    require(mat_eq(mat_mul(r3_mat, i_plus_l3s3), mat_scale(d3_poly, mat_eye(3))), "d=3 right Faddeev identity failed")

    inv3_gj = mat_inv_gauss_jordan(i_plus_l3s3)
    inv3_fl = mat_scale(Fraction(1) / d3_poly, r3_mat)
    require(mat_eq(inv3_fl, inv3_gj), "d=3 Faddeev inverse != Gauss-Jordan inverse")

    wt3_fl = mat_mul(
        w3,
        mat_add(mat_eye(3), mat_scale(Fraction(1) - gamma3, inv3_fl))
        if mutant_id == 42
        else mat_sub(mat_eye(3), mat_scale(Fraction(1) - gamma3, inv3_fl)),
    )
    wt3_gj = mat_mul(w3, mat_sub(mat_eye(3), mat_scale(Fraction(1) - gamma3, inv3_gj)))
    require(mat_eq(wt3_fl, wt3_gj), "d=3 zero-Cholesky WT-NREM != Gauss-Jordan WT-NREM")
    wt3_norm_l = mat_mul(wt3_fl, i_plus_l3s3)
    wt3_norm_r = mat_mul(w3, mat_add(mat_scale(gamma3, mat_eye(3)), mat_scale(lam3, s3)))
    require(mat_eq(wt3_norm_l, wt3_norm_r), "d=3 WT-NREM normal equation failed")

    deff3_num = Fraction(3) * d3_poly - mat_trace(r3_mat)
    c2_3 = Fraction(1) if mutant_id == 46 else Fraction(2)
    deff3_poly = lam3 * e1_3 + c2_3 * (lam3 ** 2) * e2_3 + Fraction(3) * (lam3 ** 3) * e3_3
    require(deff3_num == deff3_poly, "d=3 polynomial effective dimension identity failed")

    # Witness 2B: d=4 SU(2) ~= S^3 empirical covariance (norm^2 = 9 exact sphere points)
    u4, w4_wts = s3_anisotropic_dataset()
    for u in u4:
        require(vec_norm_sq(u) == Fraction(9), "S^3 point norm^2 != 9")
    s4 = empirical_cov(u4, w4_wts)
    require(mat_is_symmetric(s4), "S4 must be symmetric")
    w4 = mat_from_ints([
        [2, -1, 1, 0],
        [0, 3, -2, 1],
        [1, 1, 2, -1],
        [-1, 0, 1, 3],
    ])
    lam4 = Fraction(2)
    gamma4 = Fraction(1, 4)

    (e1_4, e2_4, e3_4, e4_4), (b0_4, b1_4, b2_4, b3_4), d4_poly, r4_mat = faddeev4(s4, lam4, mutant_id)
    i_plus_l4s4 = mat_add(mat_eye(4), mat_scale(lam4, s4))
    d4_det = det4(i_plus_l4s4)
    require(d4_poly == d4_det and d4_poly > 0, "d=4 char poly != det4(I+lam*S)")
    require(e1_4 > 0 and e2_4 > 0 and e3_4 > 0 and e4_4 > 0, "d=4 SPD invariants must be positive")

    # Newton-Faddeev trace laws
    require(mat_trace(mat_mul(s4, b0_4)) == e1_4, "d=4 Newton p=1 failed")
    require(mat_trace(mat_mul(s4, b1_4)) == Fraction(2) * e2_4, "d=4 Newton p=2 failed")
    require(mat_trace(mat_mul(s4, b2_4)) == Fraction(3) * e3_4, "d=4 Newton p=3 failed")
    require(mat_trace(mat_mul(s4, b3_4)) == Fraction(4) * e4_4, "d=4 Newton p=4 failed")

    # 4x4 Cayley-Hamilton (left & right)
    ch_l = mat_mul(s4, b3_4)
    ch_r = mat_mul(b3_4, s4)
    ch_rhs = mat_scale(-e4_4 if mutant_id == 43 else e4_4, mat_eye(4))
    require(mat_eq(ch_l, ch_rhs) and mat_eq(ch_r, ch_rhs), "4x4 Cayley-Hamilton failed")

    # Left & right d=4 Faddeev generating identity
    require(mat_eq(mat_mul(i_plus_l4s4, r4_mat), mat_scale(d4_poly, mat_eye(4))), "d=4 left Faddeev identity failed")
    require(mat_eq(mat_mul(r4_mat, i_plus_l4s4), mat_scale(d4_poly, mat_eye(4))), "d=4 right Faddeev identity failed")

    # Symmetry preservation
    require(
        mat_is_symmetric(b1_4) and mat_is_symmetric(b2_4) and mat_is_symmetric(b3_4) and mat_is_symmetric(r4_mat),
        "d=4 Faddeev symmetry preservation failed",
    )

    # Independent Gauss-Jordan cross-check
    inv4_gj = mat_inv_gauss_jordan(i_plus_l4s4)
    inv4_fl = mat_scale(Fraction(1) / d4_poly, r4_mat)
    require(mat_eq(inv4_fl, inv4_gj), "d=4 Faddeev inverse != Gauss-Jordan inverse")

    # Quadratic form generating identity on all 6 S^3 nodes
    for u in u4:
        q_lhs = vec_dot(u, mat_vec(r4_mat, u))
        q_rhs = (
            vec_dot(u, mat_vec(b0_4, u))
            + lam4 * vec_dot(u, mat_vec(b1_4, u))
            + (lam4 ** 2) * vec_dot(u, mat_vec(b2_4, u))
            + (lam4 ** 3) * vec_dot(u, mat_vec(b3_4, u))
        )
        require(q_lhs == q_rhs and q_lhs > 0, "d=4 quadratic generating identity failed")

    # Polynomial effective dimension identity: 4 D4 - tr(R4) = lam e1 + 2 lam^2 e2 + 3 lam^3 e3 + 4 lam^4 e4
    deff4_num = Fraction(4) * d4_poly - mat_trace(r4_mat)
    c4_4 = Fraction(3) if mutant_id == 44 else Fraction(4)
    deff4_poly = (
        lam4 * e1_4
        + Fraction(2) * (lam4 ** 2) * e2_4
        + Fraction(3) * (lam4 ** 3) * e3_4
        + c4_4 * (lam4 ** 4) * e4_4
    )
    require(deff4_num == deff4_poly, "d=4 polynomial effective dimension identity failed")

    # Zero-Cholesky d=4 WT-NREM equivalence & normal equation
    omg4 = (Fraction(1) + gamma4) if mutant_id == 45 else (Fraction(1) - gamma4)
    wt4_fl = mat_mul(w4, mat_sub(mat_eye(4), mat_scale(omg4, inv4_fl)))
    wt4_gj = mat_mul(w4, mat_sub(mat_eye(4), mat_scale(Fraction(1) - gamma4, inv4_gj)))
    require(mat_eq(wt4_fl, wt4_gj), "d=4 zero-Cholesky WT-NREM != Gauss-Jordan WT-NREM")
    wt4_norm_l = mat_mul(wt4_fl, i_plus_l4s4)
    wt4_norm_r = mat_mul(w4, mat_add(mat_scale(gamma4, mat_eye(4)), mat_scale(lam4, s4)))
    require(mat_eq(wt4_norm_l, wt4_norm_r), "d=4 WT-NREM normal equation failed")

    # Witness 2C: rank-2 deficient 4x4 covariance S4_rk2 = v0 v0^T + v1 v1^T
    v_rk2 = [
        [Fraction(2), Fraction(1), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(2), Fraction(-1)],
    ]
    s4_rk2 = empirical_cov(v_rk2, [Fraction(1), Fraction(1)])
    lam_rk2 = Fraction(2)
    (re1, re2, re3, re4), _, d_rk2, r_rk2 = faddeev4(s4_rk2, lam_rk2, 0)
    require(re3 == 0 and re4 == 0, "rank-2 covariance must have e3 = e4 = 0")
    deff_rk2 = (Fraction(4) * d_rk2 - mat_trace(r_rk2)) / d_rk2
    require(Fraction(0) < deff_rk2 < Fraction(2), "rank-2 d_eff must satisfy 0 < d_eff < 2")

    return {
        "d3_e_poly": [frac_str(e1_3), frac_str(e2_3), frac_str(e3_3)],
        "d3_det_i_plus_lam_s": frac_str(d3_poly),
        "d3_deff": frac_str(deff3_num / d3_poly),
        "d4_e_poly": [frac_str(e1_4), frac_str(e2_4), frac_str(e3_4), frac_str(e4_4)],
        "d4_det_i_plus_lam_s_lam2": frac_str(d4_poly),
        "d4_deff_lam2": frac_str(deff4_num / d4_poly),
        "d4_wt_trace": frac_str(mat_trace(wt4_fl)),
        "d4_rk2_det_lam2": frac_str(d_rk2),
        "d4_rk2_deff_lam2": frac_str(deff_rk2),
    }


def verify_family3(mutant_id=0):
    """Family 3: Cnidarian bond-Laplacian / Ridge Foster leverage & S^3 quadrature variance reduction."""
    u4, w4_wts = s3_anisotropic_dataset()
    n_pts = len(u4)
    s4 = empirical_cov(u4, w4_wts)

    lam1 = Fraction(1)
    lam2 = Fraction(3)
    require(Fraction(0) < lam1 < lam2, "must have 0 < lam1 < lam2")

    _, _, d1, r1 = faddeev4(s4, lam1, 0)
    _, _, d2, r2 = faddeev4(s4, lam2, 0)
    inv1 = mat_scale(Fraction(1) / d1, r1)
    inv2 = mat_scale(Fraction(1) / d2, r2)

    # Compute weighted Foster leverages l_i(lam) = lam * w_i * u_i^T (I + lam S)^{-1} u_i
    def compute_leverages(inv_m, lam, mid):
        levs = []
        dtn = []
        for idx, (u, w) in enumerate(zip(u4, w4_wts)):
            q = vec_dot(u, mat_vec(inv_m, u))
            dtn.append(q)
            if mid == 49 and idx == 0:
                val = lam * q
            elif mid == 50 and idx == 1:
                val = w * q
            elif mid == 51 and idx == 2:
                val = (lam + w) * q
            elif mid == 52 and idx == 3:
                val = lam * (w + q)
            else:
                val = lam * w * q
            levs.append(val)
        return levs, dtn

    lev1, dtn1 = compute_leverages(inv1, lam1, mutant_id)
    lev2, dtn2 = compute_leverages(inv2, lam2, mutant_id)

    # Bounds: 0 < l_i < 1 strictly
    for idx, lv in enumerate(lev1):
        upper_ok = (lv > Fraction(1)) if (mutant_id == 53 and idx == 0) else (lv < Fraction(1))
        require(lv > 0 and upper_ok, "leverage out of (0, 1)")
    for lv in lev2:
        require(Fraction(0) < lv < Fraction(1), "leverage at lam2 out of (0, 1)")

    # Exact Foster sum rule: sum l_i(lam) = tr(lam S (I+lam S)^{-1}) = d_eff(lam)
    deff1_sum = sum(lev1, Fraction(0))
    deff1_tr = mat_trace(inv1) if mutant_id == 54 else mat_trace(mat_mul(mat_scale(lam1, s4), inv1))
    deff2_sum = sum(lev2, Fraction(0))
    deff2_tr = mat_trace(mat_mul(s4, inv2)) if mutant_id == 55 else mat_trace(mat_mul(mat_scale(lam2, s4), inv2))
    require(deff1_sum == deff1_tr and deff1_sum < Fraction(4), "Foster sum rule failed at lam1")
    require(deff2_sum == deff2_tr and deff2_sum < Fraction(4), "Foster sum rule failed at lam2")

    # Strict monotonicity in lam: l_i(lam1) < l_i(lam2), d_eff(lam1) < d_eff(lam2), dtn(lam2) < dtn(lam1)
    for idx in range(n_pts):
        l1_i, l2_i = lev1[idx], lev2[idx]
        mono_ok = (l1_i > l2_i) if (mutant_id == 56 and idx == 0) else (l1_i < l2_i)
        require(mono_ok, "strict leverage monotonicity in lambda failed")

        # Verify exact cleared sum-of-squares monotonicity identity!
        y1 = mat_vec(r1, u4[idx])
        y2 = mat_vec(r2, u4[idx])
        v_vec = [lam2 * d1 * y2[k] - lam1 * d2 * y1[k] for k in range(4)]
        lhs_sos = lam1 * lam2 * d1 * d2 * (
            lam2 * d1 * vec_dot(u4[idx], y2) - lam1 * d2 * vec_dot(u4[idx], y1)
        )
        i_plus_l2s = mat_sub(mat_eye(4), mat_scale(lam2, s4)) if mutant_id == 47 else mat_add(mat_eye(4), mat_scale(lam2, s4))
        d_lam = Fraction(1) if (mutant_id == 57 and idx == 0) else (lam2 - lam1)
        sos_a = lam1 * vec_dot(v_vec, mat_vec(i_plus_l2s, v_vec))
        sos_b = (lam1 ** 2) * (d2 ** 2) * d_lam * vec_norm_sq(y1)
        rhs_sos = (sos_a - sos_b) if (mutant_id == 48 and idx == 0) else (sos_a + sos_b)
        require(lhs_sos == rhs_sos and lhs_sos > 0, "exact monotonicity SoS identity failed")

        q1_i, q2_i = dtn1[idx], dtn2[idx]
        res_ok = (q2_i > q1_i) if (mutant_id == 58 and idx == 0) else (q2_i < q1_i)
        require(res_ok, "unweighted Thomson-Schur resistance must decrease with lambda")

    require(deff1_sum < deff2_sum, "d_eff strict monotonicity failed")

    # Grounded Ridge Bond-Laplacian (Elmeligy, Pashine & Schwarz, arXiv:2611.22070 + exact ridge defect)
    # P_{ij}^2 = (lam w_i)(lam w_j) (u_i^T (I+lam S)^{-1} u_j)^2
    p_sq = [[Fraction(0) for _ in range(n_pts)] for _ in range(n_pts)]
    ridge_slack = []
    for i in range(n_pts):
        z_i = mat_vec(inv1, u4[i])
        norm_term = vec_dot(u4[i], z_i) if (mutant_id == 60 and i == 1) else vec_norm_sq(z_i)
        slack_i = (lam1 * norm_term) if (mutant_id == 59 and i == 0) else (lam1 * w4_wts[i] * norm_term)
        ridge_slack.append(slack_i)
        for j in range(n_pts):
            bij = vec_dot(u4[i], mat_vec(inv1, u4[j]))
            p_sq[i][j] = (lam1 * w4_wts[i]) * (lam1 * w4_wts[j]) * bij * bij
        row_sum = sum(p_sq[i], Fraction(0))
        require(lev1[i] - row_sum == slack_i and slack_i > 0, "ridge idempotence defect identity failed")

    # Grounded bond-Laplacian matrix L: L_ii = l_i(1 - l_i), L_ij = -P_{ij}^2 (i != j)
    lap = [[Fraction(0) for _ in range(n_pts)] for _ in range(n_pts)]
    for i in range(n_pts):
        for j in range(n_pts):
            if i == j:
                lap[i][i] = lev1[i] * ((Fraction(1) + lev1[i]) if mutant_id == 62 else (Fraction(1) - lev1[i]))
            else:
                lap[i][j] = p_sq[i][j] if mutant_id == 61 else -p_sq[i][j]

    x_probe = [Fraction(2), Fraction(-1), Fraction(3), Fraction(-2), Fraction(1), Fraction(-3)]
    two_x_lx = Fraction(2) * vec_dot(x_probe, mat_vec(lap, x_probe))
    edge_sum = Fraction(0)
    for i in range(n_pts):
        for j in range(n_pts):
            diff = x_probe[i] - x_probe[j]
            edge_sum += p_sq[i][j] * diff * diff
    g_scale = Fraction(1) if mutant_id == 63 else Fraction(2)
    ground_sum = g_scale * sum((ridge_slack[i] * x_probe[i] * x_probe[i] for i in range(n_pts)), Fraction(0))
    require(two_x_lx == edge_sum + ground_sum and two_x_lx > 0, "grounded bond-Laplacian PSD decomposition failed")

    # Exact Spherical Quadrature Variance Reduction on S^3
    p_unif = [Fraction(1, n_pts) for _ in range(n_pts)]
    fost_norm = Fraction(n_pts) if mutant_id == 65 else deff1_sum
    p_foster = [lv / fost_norm for lv in lev1]
    p_skew = [Fraction(1, 2), Fraction(1, 10), Fraction(1, 10), Fraction(1, 10), Fraction(1, 10), Fraction(1, 10)]
    require(sum(p_foster, Fraction(0)) == Fraction(1), "Foster sampling distribution must sum to 1")

    def quad_second_moment(probs):
        return sum(((lev1[i] if mutant_id == 64 else lev1[i] * lev1[i]) / probs[i] for i in range(n_pts)), Fraction(0))

    m_unif = quad_second_moment(p_unif)
    m_foster = quad_second_moment(p_foster)
    m_skew = quad_second_moment(p_skew)
    require(m_foster == deff1_sum * deff1_sum, "Foster quadrature second moment != d_eff^2")

    pair_gap = Fraction(0)
    for i in range(n_pts):
        for j in range(i + 1, n_pts):
            diff = lev1[i] - lev1[j]
            pair_gap += diff if mutant_id == 66 else (diff * diff)
    require(m_unif - m_foster == pair_gap and pair_gap > 0, "uniform-vs-Foster variance reduction identity failed")
    require(m_skew > m_foster, "Foster distribution must beat skewed control")

    # Worst-case single-sample leverage spike: uniform N*max(l_i) > d_eff = Foster constant spike
    extreme_lv = min(lev1) if mutant_id == 67 else max(lev1)
    unif_max_spike = Fraction(n_pts) * extreme_lv
    require(unif_max_spike > deff1_sum, "uniform worst-case leverage spike must exceed d_eff when leverages vary")

    # Isotropic S^3(3) orthonormal frame control (radius 3, norm^2 = 9): exact zero variance gap
    iso_u = mat_scale(Fraction(3), mat_eye(4))
    iso_w = [Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
    iso_s = empirical_cov(iso_u, iso_w)
    _, _, d_iso, r_iso = faddeev4(iso_s, lam1, 0)
    inv_iso = mat_scale(Fraction(1) / d_iso, r_iso)
    iso_levs = [lam1 * iso_w[i] * vec_dot(iso_u[i], mat_vec(inv_iso, iso_u[i])) for i in range(4)]
    iso_deff = sum(iso_levs, Fraction(0))
    iso_m_unif = Fraction(4) * sum((lv * lv for lv in iso_levs), Fraction(0))
    iso_gap = (iso_m_unif + iso_deff * iso_deff) if mutant_id == 68 else (iso_m_unif - iso_deff * iso_deff)
    require(iso_gap == Fraction(0), "isotropic S^3 control must have exact zero variance gap")

    # Also verify variance gap and isotropic control at lam2 = 3 (matching Lean sample_variance & isotropic_control)
    pair_gap_l2 = Fraction(0)
    for i in range(n_pts):
        for j in range(i + 1, n_pts):
            diff2 = lev2[i] - lev2[j]
            pair_gap_l2 += diff2 * diff2
    m_unif_l2 = Fraction(n_pts) * sum((lv * lv for lv in lev2), Fraction(0))
    require(m_unif_l2 - deff2_sum * deff2_sum == pair_gap_l2 and pair_gap_l2 > 0, "lam2 variance reduction identity failed")

    _, _, d_iso2, r_iso2 = faddeev4(iso_s, lam2, 0)
    inv_iso2 = mat_scale(Fraction(1) / d_iso2, r_iso2)
    iso_levs2 = [lam2 * iso_w[i] * vec_dot(iso_u[i], mat_vec(inv_iso2, iso_u[i])) for i in range(4)]
    iso_deff2 = sum(iso_levs2, Fraction(0))
    iso_gap2 = Fraction(4) * sum((lv * lv for lv in iso_levs2), Fraction(0)) - iso_deff2 * iso_deff2
    require(iso_gap2 == Fraction(0), "isotropic S^3 control at lam2 must have exact zero variance gap")

    return {
        "leverages_lam1": [frac_str(lv) for lv in lev1],
        "leverages_lam3": [frac_str(lv) for lv in lev2],
        "deff_lam1": frac_str(deff1_sum),
        "deff_lam3": frac_str(deff2_sum),
        "bond_laplacian_2xLx": frac_str(two_x_lx),
        "quad_m_unif_lam1": frac_str(m_unif),
        "quad_m_foster_lam1": frac_str(m_foster),
        "quad_m_skew_lam1": frac_str(m_skew),
        "quad_var_reduction_gap": frac_str(pair_gap),
        "quad_var_reduction_gap_lam3": frac_str(pair_gap_l2),
        "quad_unif_max_spike": frac_str(unif_max_spike),
        "isotropic_control_gap": frac_str(iso_gap),
        "isotropic_control_gap_lam3": frac_str(iso_gap2),
    }


def q_mul(p, q, mutant_id=0):
    pw, px, py, pz = p
    qw, qx, qy, qz = q
    w = pw * qw - px * qx - py * qy - pz * qz
    x = pw * qx + px * qw + py * qz - pz * qy
    y = pw * qy - px * qz + py * qw + pz * qx
    z = (
        pw * qz - px * qy - py * qx + pz * qw
        if mutant_id == 69
        else pw * qz + px * qy - py * qx + pz * qw
    )
    return (w, x, y, z)


def q_norm_sq(q, mutant_id=0):
    if mutant_id == 79:
        return q[0] * q[0] - q[1] * q[1] + q[2] * q[2] + q[3] * q[3]
    return q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3]


def cayley_quat(h, omega, mutant_id=0):
    w1, w2, w3 = omega
    om_sq = w1 * w1 + w2 * w2 + w3 * w3
    den = (h * h - om_sq) if mutant_id == 70 else (h * h + om_sq)
    require(den > 0, "Cayley denominator must be positive")
    num_w = (h * h + om_sq) if mutant_id == 71 else (h * h - om_sq)
    scale_v = h if mutant_id == 72 else (Fraction(2) * h)
    return (num_w / den, (scale_v * w1) / den, (scale_v * w2) / den, (scale_v * w3) / den)


def cayley_matrix_4x4(h, omega, mutant_id=0):
    """Independent 4x4 orthogonal matrix Cayley transform (I - Omega/h)^{-1}(I + Omega/h)."""
    a, b, c = omega[0] / h, omega[1] / h, omega[2] / h
    om = [
        [Fraction(0), a if mutant_id == 80 else -a, -b, -c],
        [a, Fraction(0), c, -b],
        [b, -c, Fraction(0), a],
        [c, b, -a, Fraction(0)],
    ]
    eye4 = mat_eye(4)
    if mutant_id == 88:
        return mat_mul(mat_inv_gauss_jordan(mat_sub(eye4, om)), mat_sub(eye4, om))
    return mat_mul(mat_inv_gauss_jordan(mat_sub(eye4, om)), mat_add(eye4, om))


def schmitt_step(lo, hi, active, s, mutant_id=0):
    if active:
        if mutant_id == 73:
            return s <= lo
        if mutant_id == 74:
            return not (s < lo)
        if mutant_id == 75:
            return not (s <= hi)
        return not (s <= lo)
    else:
        if mutant_id == 76:
            return s > hi
        if mutant_id == 77:
            return s >= lo
        return s >= hi


def single_gate_step(tau, s, mutant_id=0):
    if mutant_id == 78:
        return s > tau
    return s >= tau


def verify_family4(mutant_id=0):
    """Family 4: Drosophila hysteretic Schmitt-trigger SU(2) rational Cayley frame-lock."""
    lo = Fraction(3)
    hi = Fraction(8)
    dmax = Fraction(2)
    tau = Fraction(5)
    h = Fraction(5)
    q0 = (Fraction(3, 5), Fraction(4, 5), Fraction(0), Fraction(0))
    require(lo < hi and dmax > 0, "thresholds must satisfy lo < hi and dmax > 0")
    require(q_norm_sq(q0, mutant_id) == Fraction(1), "initial quaternion must lie on unit S^3")
    # Exact boundary semantics at s == lo, s == hi, and s == tau
    require(schmitt_step(lo, hi, True, lo, mutant_id) is False, "active Schmitt must unlock at s == lo")
    require(schmitt_step(lo, hi, True, lo + Fraction(1), mutant_id) is True, "active Schmitt must stay latched at lo+1")
    require(schmitt_step(lo, hi, False, hi, mutant_id) is True, "locked Schmitt must trigger at s == hi")
    require(schmitt_step(lo, hi, False, hi - Fraction(1), mutant_id) is False, "locked Schmitt must stay locked at hi-1")
    require(single_gate_step(tau, tau, mutant_id) is True, "single gate must trigger at s == tau")
    require(single_gate_step(tau, tau - Fraction(1), mutant_id) is False, "single gate must stay low at tau-1")

    omegas = [
        (Fraction(1), Fraction(2), Fraction(0)),
        (Fraction(-1), Fraction(1), Fraction(2)),
        (Fraction(2), Fraction(-1), Fraction(1)),
        (Fraction(0), Fraction(2), Fraction(-1)),
    ]

    # Verify Cayley quaternion map vs independent 4x4 orthogonal matrix Cayley transform
    cmat_pool = []
    for om in omegas:
        cq = cayley_quat(h, om, mutant_id)
        require(q_norm_sq(cq) == Fraction(1), "Cayley quaternion not unit norm")
        q_next_h = q_mul(q0, cq, mutant_id)
        require(q_norm_sq(q_next_h) == Fraction(1), "Euler 4-square norm conservation failed")
        cmat = cayley_matrix_4x4(h, om, mutant_id)
        # Orthogonality C^T C = I_4
        require(mat_eq(mat_mul(mat_transpose(cmat), cmat), mat_eye(4)), "Cayley 4x4 matrix not orthogonal")
        q_next_m = tuple(mat_vec(cmat, list(q0)))
        require(q_next_h == q_next_m, "Hamilton Cayley step != 4x4 orthogonal Cayley matrix step")
        cmat_pool.append(cmat)

    def run_gated_trajectory(signals, init_active, mid):
        q = q0
        active = init_active
        flips = 0
        retractions = 0
        states = []
        quats = []
        for t, s in enumerate(signals):
            nxt = schmitt_step(lo, hi, active, s, mid)
            if mid == 84 or nxt != active:
                flips += 1
            if mid != 82:
                active = nxt
            states.append(active)
            if active:
                q_prev = q
                om_idx = ((t + 1) % len(omegas)) if mid == 86 else (t % len(omegas))
                cq = cayley_quat(h, omegas[om_idx], mid)
                q = q_mul(q_prev, cq, mid)
                # Cross-check every active step against independent 4x4 matrix Cayley on actual q_prev
                q_mat_step = tuple(mat_vec(cmat_pool[t % len(omegas)], list(q_prev)))
                require(q == q_mat_step, "per-step Hamilton Cayley != 4x4 matrix Cayley on actual state")
                retractions += 1
            elif mid == 81:
                om = omegas[t % len(omegas)]
                q = q_mul(q, cayley_quat(h, om, 0), 0)
            require(q_norm_sq(q) == Fraction(1), "unit S^3 norm violated along trajectory")
            quats.append(q)
        return states, quats, flips, retractions

    def run_single_gate(signals, init_active, mid):
        active = init_active
        flips = 0
        for s in signals:
            nxt = single_gate_step(tau, s, mid)
            if nxt != active:
                flips += 1
            if mid != 83:
                active = nxt
        return flips

    # Trajectory A: Clean 12-step trajectory (< hi)
    clean_sig = [Fraction(v) for v in [1, 3, 5, 7, 4, 2, 6, 7, 5, 3, 2, 4]]
    st_c, q_c, fl_c, ret_c = run_gated_trajectory(clean_sig, False, mutant_id)
    require(fl_c == 0 and ret_c == 0 and all((not b) for b in st_c), "clean trajectory triggered spurious flip/retraction")
    require(all(q == q0 for q in q_c), "clean trajectory perturbed locked SU(2) quaternion")

    # Trajectory B: 16-step boundary chattering trajectory around tau=5 inside deadband (3, 8)
    chat_sig = [Fraction(v) for v in [9, 4, 6, 4, 6, 4, 6, 4, 6, 4, 6, 4, 6, 4, 6, 4]]
    st_b, q_b, fl_b, ret_b = run_gated_trajectory(chat_sig, False, mutant_id)
    single_fl_b = run_single_gate(chat_sig, False, mutant_id)
    require(single_fl_b == 16, "single-threshold chattering count != 16")
    require(fl_b == 1, "Schmitt trigger chattering count != 1")
    require(st_b == [True] * 16 and ret_b == 16, "Schmitt deadband latching broken")

    # Trajectory C: Sharp Lipschitz dwell-3 trajectory [8, 6, 4, 2, 4, 6, 8] (dmax = 2)
    dwell_sig = [Fraction(v) for v in [8, 6, 4, 2, 4, 6, 8]]
    for t in range(len(dwell_sig) - 1):
        step_diff = (dwell_sig[t + 1] + dwell_sig[t]) if mutant_id == 85 else (dwell_sig[t + 1] - dwell_sig[t])
        if step_diff < 0:
            step_diff = -step_diff
        require(step_diff <= dmax, "Lipschitz step bound violated")

    st_d, q_d, fl_d, ret_d = run_gated_trajectory(dwell_sig, False, mutant_id)
    expected_dwell_states = [True, True, True, False, False, False, True]
    require(st_d == expected_dwell_states, "sharp dwell trajectory state sequence mismatch")
    # Derive active and locked dwell durations dynamically from simulated Schmitt state transitions
    t_act = 0
    while t_act < len(st_d) and st_d[t_act]:
        t_act += 1
    active_dwell = t_act
    t_lock = t_act
    while t_lock < len(st_d) and (not st_d[t_lock]):
        t_lock += 1
    locked_dwell = t_lock - t_act
    gap_thresh = (hi + lo) if mutant_id == 87 else (hi - lo)
    require(active_dwell > 0 and locked_dwell > 0, "dwell segments must be non-empty")
    require(Fraction(active_dwell) * dmax >= gap_thresh, "active dwell below lower bound")
    require(Fraction(locked_dwell) * dmax >= gap_thresh, "locked dwell below lower bound")
    require(Fraction(active_dwell - 1) * dmax < (hi - lo), "active dwell bound not sharp")
    require(Fraction(locked_dwell - 1) * dmax < (hi - lo), "locked dwell bound not sharp")
    # While locked (t=3,4,5), quaternion frame must remain completely unperturbed
    require(q_d[3] == q_d[4] == q_d[5], "locked SU(2) quaternion drifted during locked dwell")
    require(fl_d == 3 and ret_d == 4, "dwell trajectory flip/retraction count mismatch")

    return {
        "clean_flips": fl_c,
        "clean_retractions": ret_c,
        "chatter_single_flips": single_fl_b,
        "chatter_schmitt_flips": fl_b,
        "chatter_flip_reduction": frac_str(Fraction(single_fl_b - fl_b, single_fl_b)),
        "dwell_min_steps": active_dwell,
        "dwell_flips": fl_d,
        "dwell_retractions": ret_d,
        "dwell_final_quat": [frac_str(c) for c in q_d[-1]],
    }


MUTANTS_TOTAL = 88


def run_all_families(mutant_id=0):
    f1 = verify_family1(mutant_id if 1 <= mutant_id <= 22 else 0)
    f2 = verify_family2(mutant_id if 23 <= mutant_id <= 46 else 0)
    f3 = verify_family3(mutant_id if 47 <= mutant_id <= 68 else 0)
    f4 = verify_family4(mutant_id if 69 <= mutant_id <= 88 else 0)
    return {"family1": f1, "family2": f2, "family3": f3, "family4": f4}


def build_certificate():
    # Pre-mutation control pass
    res_pre = run_all_families(0)

    killed = 0
    survivors = []
    for mid in range(1, MUTANTS_TOTAL + 1):
        try:
            run_all_families(mid)
            survivors.append(mid)
        except VerificationError:
            killed += 1

    require(len(survivors) == 0 and killed == MUTANTS_TOTAL, f"mutant survivors detected: {survivors}")

    # Post-mutation restored control pass
    res_post = run_all_families(0)
    require(res_pre == res_post, "restored control mismatch after mutation sweep")

    return {
        "schema": "caelis-sleep-resolvent-cert-v1",
        "all_pass": True,
        "mutants_total": MUTANTS_TOTAL,
        "mutants_killed": killed,
        "restored_control_ok": True,
        "family1_wt_nrem_caelis_resolvent": res_pre["family1"],
        "family2_faddeev_d3_d4_zero_cholesky": res_pre["family2"],
        "family3_foster_leverage_quadrature": res_pre["family3"],
        "family4_schmitt_cayley_su2_framelock": res_pre["family4"],
    }


def main():
    parser = argparse.ArgumentParser(description="Verify Caelis x HoloSphere x Sleep Resolvent certificate.")
    parser.add_argument("--out", type=str, default="", help="Write canonical JSON certificate to file.")
    args = parser.parse_args()

    cert = build_certificate()
    payload = json.dumps(cert, sort_keys=True, separators=(",", ":")) + "\n"
    if args.out:
        Path(args.out).write_text(payload, encoding="utf-8")
    else:
        sys.stdout.write(payload)


if __name__ == "__main__":
    main()
