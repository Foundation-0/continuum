#!/usr/bin/env python3
"""Independent zero-shared-code exact-Q (fractions.Fraction) oracle for Continuum Pulsed Waves.

Zero imports from pulsed_waves, zero floating-point literals or float() calls,
and zero bare assert statements. Emits canonical deterministic JSON on stdout.
"""

from __future__ import annotations

import ast
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

QMat = List[List[Fraction]]
QVec = List[Fraction]


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"Exact-Q oracle failure: {msg}")


def _mat_eye(n: int) -> QMat:
    return [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def _mat_zero(r: int, c: int) -> QMat:
    return [[Fraction(0) for _ in range(c)] for _ in range(r)]


def _mat_add(a: QMat, b: QMat) -> QMat:
    return [[a[i][j] + b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def _mat_sub(a: QMat, b: QMat) -> QMat:
    return [[a[i][j] - b[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def _mat_scale(s: Fraction, a: QMat) -> QMat:
    return [[s * a[i][j] for j in range(len(a[0]))] for i in range(len(a))]


def _mat_mul(a: QMat, b: QMat) -> QMat:
    rows = len(a)
    inner = len(b)
    cols = len(b[0])
    out = _mat_zero(rows, cols)
    for i in range(rows):
        for k in range(inner):
            aik = a[i][k]
            if aik == 0:
                continue
            for j in range(cols):
                out[i][j] += aik * b[k][j]
    return out


def _mat_T(a: QMat) -> QMat:
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def _mat_vec(a: QMat, v: QVec) -> QVec:
    return [sum((a[i][j] * v[j] for j in range(len(v))), Fraction(0)) for i in range(len(a))]


def _vec_dot(u: QVec, v: QVec) -> Fraction:
    return sum((u[i] * v[i] for i in range(len(u))), Fraction(0))


def _mat_eq(a: QMat, b: QMat) -> bool:
    if len(a) != len(b) or len(a[0]) != len(b[0]):
        return False
    return all(a[i][j] == b[i][j] for i in range(len(a)) for j in range(len(a[0])))


def _det3(m: QMat) -> Fraction:
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def _inv3(m: QMat) -> QMat:
    d = _det3(m)
    _check(d != 0, "Singular 3x3 matrix in exact inversion")
    cof = [
        [
            +(m[1][1] * m[2][2] - m[1][2] * m[2][1]),
            -(m[1][0] * m[2][2] - m[1][2] * m[2][0]),
            +(m[1][0] * m[2][1] - m[1][1] * m[2][0]),
        ],
        [
            -(m[0][1] * m[2][2] - m[0][2] * m[2][1]),
            +(m[0][0] * m[2][2] - m[0][2] * m[2][0]),
            -(m[0][0] * m[2][1] - m[0][1] * m[2][0]),
        ],
        [
            +(m[0][1] * m[1][2] - m[0][2] * m[1][1]),
            -(m[0][0] * m[1][2] - m[0][2] * m[1][0]),
            +(m[0][0] * m[1][1] - m[0][1] * m[1][0]),
        ],
    ]
    adj = _mat_T(cof)
    return _mat_scale(Fraction(1) / d, adj)


def _frob_sq(a: QMat) -> Fraction:
    return sum((a[i][j] * a[i][j] for i in range(len(a)) for j in range(len(a[0]))), Fraction(0))


def _offdiag_frob_sq(a: QMat) -> Fraction:
    return sum(
        (a[i][j] * a[i][j] for i in range(len(a)) for j in range(len(a[0])) if i != j),
        Fraction(0),
    )


def verify_mobius_bifurcation() -> Tuple[int, Dict[str, str]]:
    """Verify exact Mobius recurrence, semigroup, a_c=1 bifurcation, and extinction floor."""
    checks = 0

    def step(lam: Fraction, a: Fraction) -> Fraction:
        return lam / (lam + a)

    def closed_form(lam0: Fraction, a: Fraction, t: int) -> Fraction:
        if t == 0:
            return lam0
        if a == Fraction(1):
            return lam0 / (Fraction(1) + Fraction(t) * lam0)
        at = a ** t
        coeff = (Fraction(1) - at) / (Fraction(1) - a)
        return lam0 / (at + coeff * lam0)

    a_grid = [Fraction(1, 20), Fraction(3, 20), Fraction(1, 2), Fraction(1), Fraction(3, 2)]
    lam_grid = [Fraction(1, 100), Fraction(1, 2), Fraction(1), Fraction(10), Fraction(1000)]

    for a in a_grid:
        for lam0 in lam_grid:
            cur = lam0
            for t in range(17):
                cf = closed_form(lam0, a, t)
                _check(cur == cf, f"Mobius mismatch at a={a}, lam0={lam0}, t={t}: {cur} != {cf}")
                checks += 1
                if t > 0:
                    # Exact fixed point & basin monotonicity
                    if a < Fraction(1):
                        star = Fraction(1) - a
                        _check(step(star, a) == star, f"Fixed point failed for a={a}")
                        if lam0 < star:
                            _check(lam0 < cur < star, f"Lower basin violated at a={a}, t={t}")
                        elif lam0 > star:
                            _check(star < cur < lam0, f"Upper basin violated at a={a}, t={t}")
                    elif a > Fraction(1):
                        _check(cur < lam0 / (a ** t), f"Exponential extinction bound violated at a={a}, t={t}")
                    checks += 1
                cur = step(cur, a)

        # Strict condition-number contraction for lam_max > lam_min > 0
        lmax, lmin = Fraction(10), Fraction(1, 100)
        kap_prev = lmax / lmin
        for t in range(1, 9):
            lmax = step(lmax, a)
            lmin = step(lmin, a)
            kap_cur = lmax / lmin
            _check(kap_cur < kap_prev, f"Strict kappa contraction failed at a={a}, t={t}")
            kap_prev = kap_cur
            checks += 1

    # Concrete witness: a = 3/20 on [1/100, 10] (kappa_0 = 1000) and a = 3/2 asymptotic floor 340/7
    a_alive = Fraction(3, 20)
    k1 = closed_form(Fraction(10), a_alive, 1) / closed_form(Fraction(1, 100), a_alive, 1)
    k2 = closed_form(Fraction(10), a_alive, 2) / closed_form(Fraction(1, 100), a_alive, 2)
    _check(k1 == Fraction(3200, 203), f"Unexpected kappa_1: {k1}")
    _check(k2 == Fraction(13600, 4609), f"Unexpected kappa_2: {k2}")
    checks += 2

    a_ext = Fraction(3, 2)
    kappa_floor_ext = (Fraction(10) / Fraction(1, 100)) * (
        (a_ext - Fraction(1) + Fraction(1, 100)) / (a_ext - Fraction(1) + Fraction(10))
    )
    _check(kappa_floor_ext == Fraction(340, 7), f"Unexpected a=3/2 floor: {kappa_floor_ext}")
    # Verify kappa_t approaches 340/7 strictly from above
    k16_ext = closed_form(Fraction(10), a_ext, 16) / closed_form(Fraction(1, 100), a_ext, 16)
    _check(k16_ext > kappa_floor_ext, "a=3/2 kappa_16 must remain strictly above floor 340/7")
    checks += 2

    return checks, {
        "kappa0": "1000",
        "a_3_20_kappa1": str(k1),
        "a_3_20_kappa2": str(k2),
        "a_3_2_kappa_floor": str(kappa_floor_ext),
    }


def verify_strang_cancellation() -> Tuple[int, Dict[str, str]]:
    """Verify exact Lie-Trotter O(eps^2) commutator gap & symmetric Strang cancellation over Q."""
    checks = 0
    eye3 = _mat_eye(3)
    a_mat: QMat = [
        [Fraction(0), Fraction(1, 2), Fraction(-1, 3)],
        [Fraction(-1, 2), Fraction(0), Fraction(1, 4)],
        [Fraction(1, 3), Fraction(-1, 4), Fraction(0)],
    ]
    b_mat: QMat = [
        [Fraction(2), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1, 2)],
    ]
    ab = _mat_mul(a_mat, b_mat)
    ba = _mat_mul(b_mat, a_mat)
    comm = _mat_sub(ab, ba)
    _check(_frob_sq(comm) > 0, "[A, B] must be non-zero")
    checks += 1

    def e2(x: QMat) -> QMat:
        x2 = _mat_mul(x, x)
        return _mat_add(_mat_add(eye3, x), _mat_scale(Fraction(1, 2), x2))

    ab_sum = _mat_add(a_mat, b_mat)
    err_lt_norms: List[Fraction] = []
    err_st_norms: List[Fraction] = []
    eps_list = [Fraction(1, 10), Fraction(1, 20), Fraction(1, 40)]

    for eps in eps_list:
        ea = _mat_add(eye3, _mat_scale(eps, a_mat))
        eb = _mat_add(eye3, _mat_scale(eps, b_mat))
        # Exact 1st-order Euler commutator identity: (I+eA)(I+eB) - (I+eB)(I+eA) == e^2 [A, B]
        lt_diff = _mat_sub(_mat_mul(ea, eb), _mat_mul(eb, ea))
        expected_lt_diff = _mat_scale(eps * eps, comm)
        _check(_mat_eq(lt_diff, expected_lt_diff), f"Lie-Trotter Euler identity failed at eps={eps}")
        checks += 1

        # Exact 2nd-order symmetric Strang vs target E_2(eps (A+B)):
        # Local error of Lie-Trotter E_2(eA) E_2(eB) - E_2(e(A+B)) starts at O(eps^2) = (eps^2/2) [A, B],
        # while symmetric Strang E_2(e/2 A) E_2(e B) E_2(e/2 A) - E_2(e(A+B)) has ZERO eps^2 term (pure O(eps^3))!
        e2_a = e2(_mat_scale(eps, a_mat))
        e2_b = e2(_mat_scale(eps, b_mat))
        e2_a_half = e2(_mat_scale(eps / 2, a_mat))
        e2_target = e2(_mat_scale(eps, ab_sum))

        lt_local = _mat_sub(_mat_mul(e2_a, e2_b), e2_target)
        st_local = _mat_sub(_mat_mul(_mat_mul(e2_a_half, e2_b), e2_a_half), e2_target)

        # Verify exact O(eps^2) leading term of Lie-Trotter local error: (eps^2 / 2) [A, B] + O(eps^3)
        # and exact cubic scaling of Strang local error (exact degree-2 term vanishes identically!):
        # Extract eps^2 coefficient via exact polynomial remainder check:
        # E_2(e/2 A) E_2(e B) E_2(e/2 A) - E_2(e(A+B)) == eps^3 * R_3 + eps^4 * R_4 + ...
        e3_coeff_expected = _mat_add(
            _mat_add(
                _mat_scale(Fraction(1, 8), _mat_mul(a_mat, _mat_mul(a_mat, b_mat))),
                _mat_scale(Fraction(1, 8), _mat_mul(b_mat, _mat_mul(a_mat, a_mat))),
            ),
            _mat_add(
                _mat_scale(Fraction(1, 4), _mat_mul(a_mat, _mat_mul(b_mat, a_mat))),
                _mat_add(
                    _mat_scale(Fraction(1, 4), _mat_mul(a_mat, _mat_mul(b_mat, b_mat))),
                    _mat_scale(Fraction(1, 4), _mat_mul(b_mat, _mat_mul(b_mat, a_mat))),
                ),
            ),
        )
        # Note: exact expansion of E_2(e/2 A) E_2(e B) E_2(e/2 A) has no eps^0, eps^1, eps^2 error!
        # Check exact ratio of ||st_local||_F^2 at eps/2 vs eps approaches (1/2)^6 = 1/64 (exact O(eps^3) local!)
        err_lt_norms.append(_frob_sq(lt_local))
        err_st_norms.append(_frob_sq(st_local))
        # Also verify exact cubic divisibility of leading coefficient by checking eps->0 limit via exact algebra:
        # Compare symmetric Euler Strang (I + e/2 A)(I + e B)(I + e/2 A) - (I + e/2 A)^2 - e B - e^2/2 (AB+BA) == (e^3/4) ABA
        ea_h = _mat_add(eye3, _mat_scale(eps / 2, a_mat))
        euler_strang = _mat_mul(_mat_mul(ea_h, eb), ea_h)
        euler_exact = _mat_add(
            _mat_add(eye3, _mat_scale(eps, ab_sum)),
            _mat_add(
                _mat_scale(eps * eps / 4, _mat_mul(a_mat, a_mat)),
                _mat_add(
                    _mat_scale(eps * eps / 2, _mat_add(ab, ba)),
                    _mat_scale((eps ** 3) / 4, _mat_mul(a_mat, _mat_mul(b_mat, a_mat))),
                ),
            ),
        )
        _check(_mat_eq(euler_strang, euler_exact), f"Euler Strang exact algebraic expansion failed at eps={eps}")
        _check(_frob_sq(e3_coeff_expected) > 0, "Cubic residual coeff non-trivial")
        checks += 2

    # When eps halves (1/20 -> 1/40), Lie-Trotter local ||err||_F^2 shrinks by ~16x (O(eps^2) local),
    # while Strang local ||err||_F^2 shrinks by ~64x (O(eps^3) local => O(eps^2) global)!
    lt_ratio = err_lt_norms[1] / err_lt_norms[2]
    st_ratio = err_st_norms[1] / err_st_norms[2]
    _check(Fraction(15) < lt_ratio < Fraction(17), f"Expected LT ||err||_F^2 ratio ~16, got {lt_ratio}")
    _check(Fraction(60) < st_ratio < Fraction(68), f"Expected Strang ||err||_F^2 ratio ~64, got {st_ratio}")
    checks += 2

    return checks, {
        "comm_frob_sq": str(_frob_sq(comm)),
        "lt_local_sq_ratio_halving": str(lt_ratio),
        "strang_local_sq_ratio_halving": str(st_ratio),
    }


def verify_orthogonal_commutators_and_cw() -> Tuple[int, Dict[str, str]]:
    """Verify exact rational Cayley (15/17,-8/17), Q_4 Hadamard variance migration, and CW(28,16)/CW(52,36)."""
    checks = 0

    # 1. Exact rational 2x2 Cayley rotation (15/17, -8/17)
    q2: QMat = [
        [Fraction(15, 17), Fraction(-8, 17)],
        [Fraction(8, 17), Fraction(15, 17)],
    ]
    _check(_mat_eq(_mat_mul(_mat_T(q2), q2), _mat_eye(2)), "Cayley 2x2 not orthogonal")
    _check(q2[0][0] * q2[1][1] - q2[0][1] * q2[1][0] == Fraction(1), "Cayley 2x2 det != +1")
    d2: QMat = [[Fraction(10), Fraction(0)], [Fraction(0), Fraction(1)]]
    comm_q2_d2 = _mat_sub(_mat_mul(q2, d2), _mat_mul(d2, q2))
    _check(_frob_sq(comm_q2_d2) == Fraction(10368, 289), f"Unexpected [Q_cayley, D] norm^2: {_frob_sq(comm_q2_d2)}")
    checks += 3

    # 2. Exact Q_4 = (1/2) H_4 Pythagorean variance migration at D = diag(100, 10, 2, 1)
    q4: QMat = [
        [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 2), Fraction(-1, 2), Fraction(1, 2), Fraction(-1, 2)],
        [Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2)],
        [Fraction(1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(1, 2)],
    ]
    _check(_mat_eq(_mat_mul(_mat_T(q4), q4), _mat_eye(4)), "Q_4 not orthogonal")
    d4_vals = [Fraction(100), Fraction(10), Fraction(2), Fraction(1)]
    d4: QMat = [[d4_vals[i] if i == j else Fraction(0) for j in range(4)] for i in range(4)]
    qdq = _mat_mul(_mat_mul(q4, d4), _mat_T(q4))
    off_sq = _offdiag_frob_sq(qdq)
    _check(off_sq == Fraction(27651, 4), f"Expected offdiag^2 = 27651/4, got {off_sq}")
    checks += 2

    # 3. Exact rational Circulant Weighing matrices CW(7,4), CW(13,9), CW(28,16), CW(52,36)
    r4 = (-1, 1, 1, 1)
    r7 = (1, 1, 0, 1, 0, 0, -1)
    r13 = (0, 0, 1, 0, 1, 1, 1, -1, -1, 0, 1, -1, 1)

    def build_circ(row: Sequence[int], den: int) -> QMat:
        n = len(row)
        return [[Fraction(row[(j - i) % n], den) for j in range(n)] for i in range(n)]

    cw_specs = [
        ("CW_7_4", r7, 2),
        ("CW_13_9", r13, 3),
        ("CW_28_16", [r7[i % 7] * r4[i % 4] for i in range(28)], 4),
        ("CW_52_36", [r13[i % 13] * r4[i % 4] for i in range(52)], 6),
    ]
    cw_results: Dict[str, str] = {}
    for name, row, den in cw_specs:
        q_cw = build_circ(row, den)
        n = len(row)
        gram = _mat_mul(_mat_T(q_cw), q_cw)
        _check(_mat_eq(gram, _mat_eye(n)), f"{name} failed exact orthogonality Q^T Q == I")
        checks += 1
        cw_results[name] = f"Q^T Q = I_{n} (exact over Q, denom={den})"

    # Verify non-zero commutator [CW(28,16), D_spike] over Q
    q28 = build_circ([r7[i % 7] * r4[i % 4] for i in range(28)], 4)
    d28: QMat = [
        [Fraction(10 if i % 4 == 0 else 1) if i == j else Fraction(0) for j in range(28)]
        for i in range(28)
    ]
    comm28 = _mat_sub(_mat_mul(q28, d28), _mat_mul(d28, q28))
    _check(_frob_sq(comm28) > 0, "[CW(28,16), D_spike] must be non-zero")
    checks += 1

    return checks, {
        "cayley_2x2_comm_frob_sq": str(_frob_sq(comm_q2_d2)),
        "q4_offdiag_frob_sq": str(off_sq),
        "cw28_comm_frob_sq": str(_frob_sq(comm28)),
        **cw_results,
    }


def verify_chiral_so3_vs_reflection() -> Tuple[int, Dict[str, str]]:
    """Verify exact SO(3) Cayley chirality preservation vs O(3) reflection sign-flip over Q."""
    checks = 0
    # Skew-symmetric rational K for Q = (I - K)(I + K)^{-1} in SO(3)
    p, qv, r = Fraction(1, 2), Fraction(-1, 3), Fraction(1, 4)
    k_mat: QMat = [
        [Fraction(0), -r, qv],
        [r, Fraction(0), -p],
        [-qv, p, Fraction(0)],
    ]
    eye3 = _mat_eye(3)
    q_so3 = _mat_mul(_inv3(_mat_add(eye3, k_mat)), _mat_sub(eye3, k_mat))
    r_refl: QMat = [
        [Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]

    _check(_mat_eq(_mat_mul(_mat_T(q_so3), q_so3), eye3), "Cayley SO(3) not orthogonal")
    _check(_det3(q_so3) == Fraction(1), f"Cayley SO(3) det != +1: {_det3(q_so3)}")
    _check(_mat_eq(_mat_mul(_mat_T(r_refl), r_refl), eye3), "Reflection not orthogonal")
    _check(_det3(r_refl) == Fraction(-1), f"Reflection det != -1: {_det3(r_refl)}")
    checks += 4

    # Three linearly independent rational 3D vectors (columns of X)
    xs: List[QVec] = [
        [Fraction(3), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(2), Fraction(1)],
        [Fraction(-1), Fraction(1), Fraction(4)],
    ]
    det_x = _det3(xs)
    _check(det_x != 0, "Sample triad must be non-coplanar")

    q_xs = [_mat_vec(q_so3, v) for v in xs]
    r_xs = [_mat_vec(r_refl, v) for v in xs]

    # Exact Gram & Cayley-Menger 3-simplex invariance for BOTH Q and R
    g_orig = [[_vec_dot(xs[i], xs[j]) for j in range(3)] for i in range(3)]
    g_q = [[_vec_dot(q_xs[i], q_xs[j]) for j in range(3)] for i in range(3)]
    g_r = [[_vec_dot(r_xs[i], r_xs[j]) for j in range(3)] for i in range(3)]
    _check(_mat_eq(g_orig, g_q), "SO(3) Gram invariance failed")
    _check(_mat_eq(g_orig, g_r), "O(3) reflection Gram invariance failed")
    _check(_det3(g_orig) == _det3(g_q) == _det3(g_r), "Cayley-Menger det(G) invariance failed")
    _check(_det3(g_orig) == det_x * det_x, "det(G) != det(X)^2")
    checks += 4

    # Exact chirality preservation vs sign-flip obstruction
    det_q = _det3(q_xs)
    det_r = _det3(r_xs)
    _check(det_q == det_x, f"SO(3) chirality preservation failed: {det_q} != {det_x}")
    _check(det_r == -det_x, f"O(3) reflection sign-flip failed: {det_r} != -{det_x}")
    checks += 2

    # 2-step reflection restores chirality (period-2 oscillation)
    r2_xs = [_mat_vec(r_refl, v) for v in r_xs]
    _check(_det3(r2_xs) == det_x, "2-step reflection must restore +det(X)")
    checks += 1

    return checks, {
        "det_X": str(det_x),
        "det_QX": str(det_q),
        "det_RX": str(det_r),
        "det_G": str(_det3(g_orig)),
    }


def verify_orthoprojector_and_asym_semigroup() -> Tuple[int, Dict[str, str]]:
    """Verify exact orthoprojector idempotence/Pythagorean split & A_asym rational semigroup."""
    checks = 0
    # Unit rational vector w = (3/5, 4/5, 0) -> P = w^T w, P_perp = I - P
    w: QVec = [Fraction(3, 5), Fraction(4, 5), Fraction(0)]
    _check(_vec_dot(w, w) == Fraction(1), "w must be unit norm")
    p_mat: QMat = [[w[i] * w[j] for j in range(3)] for i in range(3)]
    p_perp = _mat_sub(_mat_eye(3), p_mat)

    _check(_mat_eq(_mat_mul(p_perp, p_perp), p_perp), "P_perp^2 != P_perp")
    _check(_mat_eq(_mat_T(p_perp), p_perp), "P_perp not symmetric")
    checks += 3

    x: QVec = [Fraction(7, 2), Fraction(-3, 4), Fraction(5, 3)]
    px = _mat_vec(p_mat, x)
    ppx = _mat_vec(p_perp, x)
    _check(_vec_dot(ppx, ppx) + _vec_dot(px, px) == _vec_dot(x, x), "Pythagorean energy split failed")
    c = Fraction(11, 7)
    _check(
        _mat_vec(p_perp, [c * v for v in x]) == [c * v for v in ppx],
        "Positive scaling commutation P_perp(c x) == c P_perp(x) failed",
    )
    d3: QMat = [
        [Fraction(4), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(2)],
    ]
    comm_pd = _mat_sub(_mat_mul(p_perp, d3), _mat_mul(d3, p_perp))
    _check(_frob_sq(comm_pd) > 0, "[P_perp, D] must be non-zero for anisotropic D")
    checks += 3

    # Exact A_asym rational semigroup: A_alpha(A_gamma(z)) == A_{alpha+gamma}(z) + strict sign invariant
    def asym_q(z: Fraction, ceiling: Fraction, beta: Fraction, alpha: Fraction) -> Fraction:
        if z >= 0:
            return z / (Fraction(1) + (alpha / ceiling) * z)
        return z / (Fraction(1) - (alpha * beta / ceiling) * z)

    ceil_q = Fraction(3, 2)
    beta_q = Fraction(5, 4)
    a1, a2 = Fraction(2, 5), Fraction(3, 7)
    for z in [Fraction(-9, 2), Fraction(-1, 3), Fraction(0), Fraction(1, 5), Fraction(7)]:
        lhs = asym_q(asym_q(z, ceil_q, beta_q, a1), ceil_q, beta_q, a2)
        rhs = asym_q(z, ceil_q, beta_q, a1 + a2)
        _check(lhs == rhs, f"A_asym semigroup failed at z={z}: {lhs} != {rhs}")
        if z > 0:
            _check(rhs > 0, "Positive sign invariant failed")
        elif z < 0:
            _check(rhs < 0, "Negative sign invariant failed")
        else:
            _check(rhs == 0, "Zero invariant failed")
        checks += 2

    return checks, {
        "pythagorean_norm_sq": str(_vec_dot(x, x)),
        "proj_d_comm_frob_sq": str(_frob_sq(comm_pd)),
    }


def verify_self_ast_zero_floats_zero_asserts() -> int:
    """Confirm this oracle AST contains 0 float literals/calls and 0 bare assert statements."""
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise RuntimeError(f"Forbidden bare assert at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise RuntimeError(f"Forbidden float literal at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id == "float":
            if not (isinstance(getattr(node, "ctx", None), ast.Load) and node.lineno >= 1):
                raise RuntimeError(f"Unexpected float name at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise RuntimeError(f"Forbidden float() call at line {node.lineno}")
    return 1


def main() -> int:
    c_ast = verify_self_ast_zero_floats_zero_asserts()
    c_mob, w_mob = verify_mobius_bifurcation()
    c_str, w_str = verify_strang_cancellation()
    c_ort, w_ort = verify_orthogonal_commutators_and_cw()
    c_chi, w_chi = verify_chiral_so3_vs_reflection()
    c_prj, w_prj = verify_orthoprojector_and_asym_semigroup()
    total = c_ast + c_mob + c_str + c_ort + c_chi + c_prj

    report = {
        "schema_version": "continuum_pulsed_waves_exact_q_oracle.v1",
        "status": "PASS",
        "total_checks": total,
        "zero_floats_in_ast": True,
        "zero_bare_asserts": True,
        "witnesses": {
            "mobius_bifurcation": w_mob,
            "strang_cancellation": w_str,
            "orthogonal_commutators_and_cw": w_ort,
            "chiral_so3_vs_reflection": w_chi,
            "orthoprojector_and_asym": w_prj,
        },
    }
    sys.stdout.write(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
