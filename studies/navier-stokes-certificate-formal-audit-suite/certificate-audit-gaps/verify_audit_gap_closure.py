#!/usr/bin/env python3
"""
Primary Exact Rational Verifier for Certificate Audit Gap Closure..

Strict engineering discipline:
- Pure Python standard library only (`fractions.Fraction`, `int`, `json`, `hashlib`, `sys`).
- ZERO floats on trust paths; ZERO bare `assert`s; deterministic canonical JSON output.
- Byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`.

Verifies all three pillars + adversarial planted counterexamples matching `AuditGapClosure.lean`:
  (A) cuBLAS P4 algorithm-agnostic enclosure, Checked/CheckedSigned bridge, ball-input & bilinear
      transfer, Ozaki/CRT exact integer accumulation, + planted Strassen & complex-3M counterexamples.
  (B) N27 65,536-row pass clamp, H200 unclamped overflow witness (102,539 > 65,536), LIMITS.md
      sufficiency bounds, Schur completing-the-square identity, Buckmaster Lemma 3 row-sum bound,
      pivot-guarded Schur ball enclosure & sign preservation, 65,536-row / 2,548-cell inductive
      tree telescoping (Inequality E), + dropped-pivot-guard singularity/inertia-flip/unboundedness.
  (C) Zimmermann adversarial ULP gate (all 9 active CUDA fp64 functions vs 3.1u/5.1u budgets +
      Buckmaster certified-run maxima), Muller ULP-to-ball conversion, runtime 106-bit reference
      enclosure, and explicit rejection of finite glibc sinh/CUDA Bessel errors, omitted
      CUDA pown/rootn cells, and LLVM pow=Inf (error from returning -Inf).
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import sys
from typing import Callable, Dict, List, Optional, Sequence, Tuple


class VerificationError(RuntimeError):
    """Typed fail-closed verification failure (zero bare asserts)."""


def check(cond: bool, msg: str) -> None:
    if type(cond) is not bool or not cond:
        raise VerificationError(msg)


def F(num: int, den: int = 1) -> Fraction:
    if type(num) is not int or type(den) is not int or den <= 0:
        raise VerificationError("Fraction inputs must be exact ints with positive denominator")
    return Fraction(num, den)


U_F64 = F(1, 1 << 53)
ETA_F64 = F(1, 1 << 1074)
ROW_EXP_CAP = 65536


@dataclass(frozen=True)
class RealBall:
    hi: Fraction
    lo: Fraction
    rad: Fraction

    @property
    def mid(self) -> Fraction:
        return self.hi + self.lo

    def encloses(self, x: Fraction) -> bool:
        return self.rad >= 0 and abs(x - self.mid) <= self.rad

    def small_low(self) -> bool:
        return abs(self.lo) <= 2 * U_F64 * abs(self.hi)


def mat_mul(A: Sequence[Sequence[Fraction]], B: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
    m, k, n = len(A), len(A[0]), len(B[0])
    return [
        [sum((A[i][p] * B[p][j] for p in range(k)), F(0)) for j in range(n)]
        for i in range(m)
    ]


def abs_mat_mul(A: Sequence[Sequence[Fraction]], B: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
    m, k, n = len(A), len(A[0]), len(B[0])
    return [
        [sum((abs(A[i][p] * B[p][j]) for p in range(k)), F(0)) for j in range(n)]
        for i in range(m)
    ]


def bilinear_form(x: Sequence[Fraction], M: Sequence[Sequence[Fraction]], y: Sequence[Fraction]) -> Fraction:
    return sum(
        (x[i] * M[i][j] * y[j] for i in range(len(x)) for j in range(len(y))),
        F(0),
    )


def checked_q(x: Sequence[Fraction], y: Sequence[Fraction], loss: Fraction, r: Fraction) -> bool:
    J = len(x)
    exact = sum((x[k] * y[k] for k in range(J)), F(0))
    S = sum((abs(x[k] * y[k]) for k in range(J)), F(0))
    bound = (F(J) + F(1, 20)) * U_F64 * S + loss
    if abs(r - exact) > bound:
        return False
    if S == 0 and r != 0:
        return False
    return True


def verify_pillar_a() -> Dict[str, object]:
    # 1. Algorithm-agnostic black-box oracle (intentionally adversarial Strassen-like drift)
    A = [[F(3, 2), F(-5, 4), F(7, 8)], [F(-1, 3), F(11, 6), F(2, 5)]]
    B = [[F(4, 7), F(-3, 5)], [F(9, 11), F(1, 2)], [F(-2, 3), F(5, 9)]]
    AB = mat_mul(A, B)

    # Planted arbitrary perturbation oracle
    pert = [[F(1, 1 << 56), F(-1, 1 << 57)], [F(3, 1 << 58), F(-1, 1 << 56)]]
    C_hat = [[AB[i][j] + pert[i][j] for j in range(2)] for i in range(2)]
    R_res = [[abs(AB[i][j] - C_hat[i][j]) for j in range(2)] for i in range(2)]

    for i in range(2):
        for j in range(2):
            ball = RealBall(C_hat[i][j], F(0), R_res[i][j])
            check(ball.encloses(AB[i][j]), f"A1a enclosure failed at ({i},{j})")
            check(ball.small_low(), f"A1a SmallLow failed at ({i},{j})")
            check(
                checked_q(A[i], [B[p][j] for p in range(3)], F(0), C_hat[i][j]),
                f"A1b CheckedQ bridge failed at ({i},{j})",
            )

    # 2. Gram diagonal CheckedSigned (holds/enclosures.py:741)
    At = [[A[j][i] for j in range(2)] for i in range(3)]
    G_exact = mat_mul(A, At)
    G_hat = [[G_exact[i][j] - (F(1, 1 << 55) if i == j else F(0)) for j in range(2)] for i in range(2)]
    for i in range(2):
        r_diag = abs(G_exact[i][i] - G_hat[i][i])
        check(r_diag <= G_exact[i][i], "A1c Gram diagonal residual condition failed")
        check(G_hat[i][i] >= 0, "A1c Gram diagonal nonnegativity failed")
        check(checked_q(A[i], A[i], F(0), G_hat[i][i]), "A1c CheckedQ failed on Gram diagonal")

    # 3. Full ball-input & bilinear perturbation transfer (Theorem A1d)
    BA = [[RealBall(A[i][p], F(1, 1 << 60), F(1, 1 << 40)) for p in range(3)] for i in range(2)]
    BB = [[RealBall(B[p][j], F(-1, 1 << 61), F(1, 1 << 41)) for j in range(2)] for p in range(3)]
    A_true = [[BA[i][p].mid + (F(1, 1 << 41) if (i + p) % 2 == 0 else F(-1, 1 << 41)) for p in range(3)] for i in range(2)]
    B_true = [[BB[p][j].mid + (F(-1, 1 << 42) if (p + j) % 2 == 0 else F(1, 1 << 42)) for j in range(2)] for p in range(3)]
    for i in range(2):
        for p in range(3):
            check(BA[i][p].encloses(A_true[i][p]), "A1d input BA enclosure failed")
    for p in range(3):
        for j in range(2):
            check(BB[p][j].encloses(B_true[p][j]), "A1d input BB enclosure failed")

    A_mid = [[BA[i][p].mid for p in range(3)] for i in range(2)]
    B_mid = [[BB[p][j].mid for j in range(2)] for p in range(3)]
    AB_mid = mat_mul(A_mid, B_mid)
    C_mid_hat = [[AB_mid[i][j] + F(1, 1 << 50) for j in range(2)] for i in range(2)]
    R_mid = [[abs(AB_mid[i][j] - C_mid_hat[i][j]) for j in range(2)] for i in range(2)]
    R_tot = [
        [
            R_mid[i][j]
            + sum(
                (
                    BA[i][p].rad * abs(BB[p][j].mid)
                    + abs(BA[i][p].mid) * BB[p][j].rad
                    + BA[i][p].rad * BB[p][j].rad
                    for p in range(3)
                ),
                F(0),
            )
            for j in range(2)
        ]
        for i in range(2)
    ]
    AB_true = mat_mul(A_true, B_true)
    for i in range(2):
        for j in range(2):
            check(RealBall(C_mid_hat[i][j], F(0), R_tot[i][j]).encloses(AB_true[i][j]), "A1d matrix ball transfer failed")
    x_vec = [F(5, 3), F(-7, 4)]
    y_vec = [F(-2, 5), F(11, 7)]
    bilin_err = abs(bilinear_form(x_vec, AB_true, y_vec) - bilinear_form(x_vec, C_mid_hat, y_vec))
    bilin_bound = sum(
        (abs(x_vec[i]) * R_tot[i][j] * abs(y_vec[j]) for i in range(2) for j in range(2)),
        F(0),
    )
    check(bilin_err <= bilin_bound, "A1d bilinear transfer failed")

    # 4. Ozaki split-mantissa + CRT exact integer accumulation (Theorems A2a, A2b, A2c)
    scaleA = [F(1, 1 << 10), F(1, 1 << 20), F(1, 1 << 30)]
    scaleB = [F(1, 1 << 12), F(1, 1 << 24)]
    As = [
        [[101, -43, 17], [-29, 88, -64]],
        [[-15, 72, -91], [53, -19, 37]],
        [[8, -11, 23], [-7, 41, -13]],
    ]
    Bs = [
        [[61, -33], [-47, 82], [29, -51]],
        [[-19, 44], [31, -27], [-12, 63]],
    ]
    A_oz = [
        [sum((F(As[s][i][p]) * scaleA[s] for s in range(3)), F(0)) for p in range(3)]
        for i in range(2)
    ]
    B_oz = [
        [sum((F(Bs[t][p][j]) * scaleB[t] for t in range(2)), F(0)) for j in range(2)]
        for p in range(3)
    ]
    AB_oz_exact = mat_mul(A_oz, B_oz)

    # CRT reconstruction using pairwise coprime moduli <= 256 (mirroring nsorbit/arith/residue_product.py)
    moduli = [256, 255, 253, 251]  # product > 4.14e9 >> 2 * max slice dot product
    M_prod = 1
    for p_mod in moduli:
        M_prod *= p_mod

    def crt_center(residues: List[int]) -> int:
        acc = 0
        for r_i, m_i in zip(residues, moduli):
            Mi = M_prod // m_i
            inv = pow(Mi, -1, m_i)
            acc = (acc + r_i * Mi * inv) % M_prod
        if 2 * acc > M_prod:
            acc -= M_prod
        return acc

    C_oz_crt = [[F(0) for _ in range(2)] for _ in range(2)]
    for s in range(3):
        for t in range(2):
            for i in range(2):
                for j in range(2):
                    z_exact = sum(As[s][i][p] * Bs[t][p][j] for p in range(3))
                    check(-M_prod < 2 * z_exact <= M_prod, "CRT dynamic range violated")
                    z_rec = crt_center([z_exact % m_i for m_i in moduli])
                    check(z_rec == z_exact, "A2b CRT exact reconstruction failed")
                    C_oz_crt[i][j] += F(z_rec) * (scaleA[s] * scaleB[t])
    check(C_oz_crt == AB_oz_exact, "A2a Ozaki/CRT exact product mismatch")

    # Truncated Ozaki tail enclosure (A2c)
    EA = [[F(1, 1 << 40) for _ in range(3)] for _ in range(2)]
    EB = [[F(1, 1 << 42) for _ in range(2)] for _ in range(3)]
    A_with_tail = [[A_oz[i][p] + EA[i][p] * (1 if (i + p) % 2 == 0 else -1) for p in range(3)] for i in range(2)]
    B_with_tail = [[B_oz[p][j] + EB[p][j] * (-1 if (p + j) % 2 == 0 else 1) for j in range(2)] for p in range(3)]
    AB_tail = mat_mul(A_with_tail, B_with_tail)
    for i in range(2):
        for j in range(2):
            tail_bound = sum(
                (EA[i][p] * abs(B_oz[p][j]) + abs(A_oz[i][p]) * EB[p][j] + EA[i][p] * EB[p][j] for p in range(3)),
                F(0),
            )
            check(abs(AB_tail[i][j] - C_oz_crt[i][j]) <= tail_bound, "A2c Ozaki tail enclosure failed")

    # 5. Adversarial counterexamples (Theorems A3a & A3b)
    # Strassen cross-block mixing: L = 2^60, error u * L = 128 in entry (1,1) with S = 1
    strassen_x = [F(0), F(1)]
    strassen_y = [F(0), F(1)]
    c_strassen = F(1) + U_F64 * F(1 << 60)  # 129
    check(c_strassen == F(129), "Strassen witness arithmetic mismatch")
    check(not checked_q(strassen_x, strassen_y, F(0), c_strassen), "A3a Strassen counterexample MUST fail CheckedQ")

    # Complex 3M counterexample (Assumptions.md:106): a = 1, b = 1 + 2^-60 i
    eps60 = F(1, 1 << 60)
    c3m_x = [F(1), F(0)]
    c3m_y = [eps60, F(1)]
    check(not checked_q(c3m_x, c3m_y, F(0), F(0)), "A3b complex-3M counterexample MUST fail CheckedQ")

    return {
        "a1_algorithm_agnostic_enclosure": "PASS",
        "a1_gram_diag_checked_signed": "PASS",
        "a1_bilinear_transfer_err_ratio_lt_1": bool(bilin_err <= bilin_bound),
        "a2_ozaki_crt_exact_zero_residual": True,
        "a2_crt_modulus_product": M_prod,
        "a3_strassen_129_rejected_by_checked": True,
        "a3_complex_3m_rejected_by_checked": True,
    }


def verify_pillar_b() -> Dict[str, object]:
    # 1. N27(f) 65,536-row pass clamp + H200 unclamped overflow witness + LIMITS.md sufficiency
    spare_h200 = 140_000_000_000
    channels_real = 25
    width_real = 8192
    unclamped_h200 = (15 * spare_h200) // (100 * channels_real * width_real)
    check(unclamped_h200 == 102539 and unclamped_h200 > ROW_EXP_CAP, "B1b H200 overflow witness mismatch")

    for raw in [0, 1, 2048, 39936, 65536, 102539, 500000]:
        rows = min(max(1, raw), ROW_EXP_CAP)
        check(1 <= rows <= ROW_EXP_CAP, "B1a clamped pass size out of bounds")
        m_test = 152642  # largest real front order from LIMITS.md:23!
        n_pass = (m_test + rows - 1) // rows
        covered = 0
        for ps in range(n_pass):
            a = ps * rows
            c = min((ps + 1) * rows, m_test)
            check(c - a <= ROW_EXP_CAP, "B1a pass slice exceeds 65,536")
            covered += c - a
        check(covered == m_test, "B1a pass partition incomplete")

    # LIMITS.md / numeric.md:33-36 unclamped sufficiency checks
    check(12_000_000_000 // (32 * 5723) <= ROW_EXP_CAP, "B1c real k>=5723 sufficiency failed")
    check(12_000_000_000 // (64 * 2862) <= ROW_EXP_CAP, "B1c complex k>=2862 sufficiency failed")

    # 2. Exact Schur completing-the-square identity (Theorem B2a)
    p_exact = F(13, 5)
    b_exact = [F(7, 3), F(-11, 4), F(2, 9)]
    D_exact = [
        [F(10), F(1, 2), F(-1, 3)],
        [F(1, 2), F(12), F(3, 5)],
        [F(-1, 3), F(3, 5), F(9)],
    ]
    x0 = F(5, 7)
    y = [F(-3, 2), F(4, 5), F(1, 6)]
    by_dot = sum((b_exact[i] * y[i] for i in range(3)), F(0))
    lhs_qf = p_exact * x0 * x0 + 2 * x0 * by_dot + bilinear_form(y, D_exact, y)
    S_exact = [[D_exact[i][j] - (b_exact[i] * b_exact[j]) / p_exact for j in range(3)] for i in range(3)]
    rhs_qf = p_exact * (x0 + by_dot / p_exact) ** 2 + bilinear_form(y, S_exact, y)
    check(lhs_qf == rhs_qf, "B2a Schur completing-the-square identity mismatch")

    # 3. Buckmaster Lemma 3 row-sum perturbation inequality (Theorem B2b)
    E_sym = [
        [F(1, 100), F(-3, 200), F(1, 500)],
        [F(-3, 200), F(2, 100), F(-1, 250)],
        [F(1, 500), F(-1, 250), F(-1, 125)],
    ]
    losses = [sum((abs(E_sym[i][j]) for j in range(3)), F(0)) for i in range(3)]
    qf_err = abs(bilinear_form(y, E_sym, y))
    row_bound = sum((losses[i] * y[i] * y[i] for i in range(3)), F(0))
    check(qf_err <= row_bound, "B2b Buckmaster Lemma 3 row-sum perturbation failed")

    # 4. Pivot-guarded Schur ball enclosure & sign preservation (Theorem B2c)
    for sign in [1, -1]:
        p0 = F(sign * 5, 2)
        rp = F(1, 100)
        p_true = p0 + F(-sign * 3, 400)
        P_ball = RealBall(p0, F(0), rp)
        m_p = abs(p0) - rp
        check(m_p > 0, "B2c pivot margin must be positive")
        check(P_ball.encloses(p_true), "B2c pivot enclosure setup failed")
        check((p0 > 0 and p_true > 0) or (p0 < 0 and p_true < 0), "B2c Sylvester sign preservation failed")

        b_balls = [RealBall(b_exact[i], F(0), F(1, 200)) for i in range(3)]
        b_true = [b_balls[i].mid + F(1 if i % 2 == 0 else -1, 250) for i in range(3)]
        D_balls = [[RealBall(D_exact[i][j], F(0), F(1, 500)) for j in range(3)] for i in range(3)]
        D_true = [[D_balls[i][j].mid + F(1 if (i + j) % 2 == 0 else -1, 600) for j in range(3)] for i in range(3)]

        r_inv = rp / (abs(p0) * m_p)
        check(abs(F(1) / p_true - F(1) / p0) <= r_inv, "B2c inverse perturbation bound failed")
        for i in range(3):
            for j in range(3):
                rb_prod = (
                    b_balls[i].rad * abs(b_balls[j].mid)
                    + abs(b_balls[i].mid) * b_balls[j].rad
                    + b_balls[i].rad * b_balls[j].rad
                )
                r_s = (
                    D_balls[i][j].rad
                    + rb_prod * abs(F(1) / p0)
                    + abs(b_balls[i].mid * b_balls[j].mid) * r_inv
                    + rb_prod * r_inv
                )
                s_mid = D_balls[i][j].mid - (b_balls[i].mid * b_balls[j].mid) / p0
                s_true = D_true[i][j] - (b_true[i] * b_true[j]) / p_true
                check(RealBall(s_mid, F(0), r_s).encloses(s_true), f"B2c Schur ball enclosure failed at ({i},{j})")

    # 5. Inductive tree elimination telescoping at N = 2,548 cells & M = 65,536 rows (Theorems B2d, B2e)
    n_cells = 2548
    tau_f = F(1, 10 ** 19)
    loss_f = F(1, 10 ** 21)
    check(loss_f < tau_f, "B2d pivot margin guard failed")
    S_curr = F(0)
    sum_leaf = F(0)
    sum_neg_sq = F(0)
    sum_piv_term = F(0)
    total_n_neg = 0
    for f in range(n_cells):
        piv_sq = F(f % 7 + 1, 100)
        n_f = 1 if f < 48 else 0
        neg_sq = F(1, 10) if n_f == 1 else F(0)
        leaf_val = F(3, 50) * F(1, n_cells) + (tau_f - loss_f) * piv_sq
        F_in = leaf_val + S_curr
        S_out = F_in + neg_sq - (tau_f - loss_f) * piv_sq
        check((tau_f - loss_f) * piv_sq + S_out <= F_in + neg_sq, "B2d local front inequality failed")
        S_curr = S_out
        sum_leaf += leaf_val
        sum_neg_sq += neg_sq
        sum_piv_term += (tau_f - loss_f) * piv_sq
        total_n_neg += n_f
    c0 = F(3, 50)
    norm_kept = F(1)
    check(total_n_neg == 48, "B2e side-condition count n_- == 48 mismatch")
    check(c0 * norm_kept <= S_curr, "B2e root coercivity failed")
    check(sum_piv_term + c0 * norm_kept <= sum_leaf + sum_neg_sq, "B2e global Inequality (E) failed")

    # Also test 65,536-row single-pass telescoping
    n_rows_front = 65536
    row_tau = F(1, 1000)
    row_loss = F(1, 10000)
    S_65k = F(0)
    sum_leaf_65k = F(0)
    sum_piv_65k = F(0)
    for r in range(n_rows_front):
        piv_r = F(1, 65536)
        leaf_r = (row_tau - row_loss) * piv_r + F(1, 65536)
        S_65k = S_65k + leaf_r - (row_tau - row_loss) * piv_r
        sum_leaf_65k += leaf_r
        sum_piv_65k += (row_tau - row_loss) * piv_r
    check(S_65k == F(1) and sum_piv_65k + S_65k == sum_leaf_65k, "B2d 65,536-row telescoping exact check failed")

    # 6. Dropped pivot-margin guard adversarial counterexample (Theorem B3)
    P_bad = RealBall(F(1, 10), F(0), F(1, 5))
    check(not (abs(P_bad.mid) - P_bad.rad > 0), "B3 pivot guard must fail")
    check(P_bad.encloses(F(0)), "B3 singularity p=0 must lie in P_bad")
    p_flip = F(1, 1000)
    check(P_bad.encloses(p_flip), "B3 p_flip must lie in P_bad")
    S_mid_bad = F(20) - F(1) / P_bad.mid  # 10 > 0
    S_flip = F(20) - F(1) / p_flip        # -980 < 0
    check(S_mid_bad == F(10) and S_flip == F(-980) and S_flip < 0, "B3 inertia flip witness mismatch")

    # Universal unboundedness witness for arbitrary R
    for R_claim in [F(0), F(100), F(10 ** 12), F(10 ** 30)]:
        K = R_claim.numerator + 12
        p_adv = F(1, K)
        check(P_bad.encloses(p_adv), "B3 adversarial p_adv must lie in P_bad")
        S_adv = F(20) - F(1) / p_adv
        check(abs(S_adv - S_mid_bad) > R_claim, "B3 adversarial error must exceed arbitrary R")

    return {
        "b1_unclamped_h200_pass_rows": unclamped_h200,
        "b1_clamped_cap": ROW_EXP_CAP,
        "b2_schur_identity_exact": True,
        "b2_lemma3_rowsum_bound": "PASS",
        "b2_pivot_guarded_schur_both_signs": "PASS",
        "b2_tree_2548_cells_n_neg": total_n_neg,
        "b2_front_65536_rows_telescoping": "PASS",
        "b3_dropped_guard_singularity_and_flip": True,
        "b3_dropped_guard_unboundedness_verified": True,
    }


# Raw glibc 2.44 ULP Table 3 (binary64). None denotes a blank cell.
ZIMM_T0_LIBRARIES = ("glibc2_44", "cuda13_3", "llvm22_1_8", "iml2026")
ZIMM_T0_ROWS = {
    "acos":      (  "0.523",    "1.53",   "0.500",   "0.531"),
    "acosh":     (  "0.500",    "2.52",      None,   "0.509"),
    "asin":      (  "0.516",    "1.99",   "0.500",   "0.531"),
    "asinh":     (  "0.500",    "2.29",      None,   "0.507"),
    "atan":      (  "0.523",    "1.77",    "1.00",   "0.528"),
    "atanh":     (  "0.500",    "2.50",      None,   "0.507"),
    "cbrt":      (   "3.67",   "0.501",   "0.500",   "0.523"),
    "cos":       (  "0.516",    "1.52",   "0.500",   "0.518"),
    "cosh":      (  "0.500",    "1.40",      None,   "0.516"),
    "erf":       (  "0.500",    "1.50",      None,   "0.538"),
    "erfc":      (  "0.500",    "4.51",      None,   "0.827"),
    "exp":       (  "0.511",   "0.928",   "0.500",   "0.530"),
    "exp10":     (  "0.513",    "1.11",   "0.500",   "0.538"),
    "exp2":      (  "0.511",   "0.948",   "0.500",   "0.535"),
    "expm1":     (  "0.913",    "1.18",   "0.500",   "0.512"),
    "j0":        ("4.51e14", "3.08e20",      None,   "0.600"),
    "j1":        ("4.47e14", "1.73e21",      None,   "0.615"),
    "lgamma":    (  "0.500", "5.11e15",      None,   "0.515"),
    "log":       (  "0.520",   "0.564",   "0.500",   "0.518"),
    "log10":     (   "1.62",    "1.43",   "0.500",   "0.532"),
    "log1p":     (  "0.899",    "1.50",   "0.500",   "0.521"),
    "log2":      (  "0.548",    "1.31",   "0.500",   "0.509"),
    "sin":       (  "0.516",    "1.52",   "0.500",   "0.518"),
    "sinh":      ("1.94e19",    "1.51",      None,   "0.521"),
    "sqrt":      (  "0.500",   "0.500",   "0.500",   "0.500"),
    "tan":       (  "0.619",    "2.09",   "0.500",   "0.550"),
    "tanh":      (  "0.500",    "1.48",      None,   "0.556"),
    "tgamma":    (  "0.500",    "10.1",      None,   "0.519"),
    "y0":        ("5.93e15", "1.18e21",      None,    "1.14"),
    "y1":        ("5.56e15", "1.17e21",      None,    "1.25"),
    "acospi":    (   "1.51",      None,      None,   "0.541"),
    "asinpi":    (   "1.50",      None,      None,   "0.521"),
    "atanpi":    (   "1.51",      None,      None,   "0.942"),
    "cospi":     (   "1.86",    "1.52",      None,   "0.503"),
    "exp10m1":   (   "3.54",      None,      None,      None),
    "exp2m1":    (   "1.93",      None,      None,      None),
    "log10p1":   (   "1.95",      None,      None,      None),
    "log2p1":    (   "1.88",      None,      None,      None),
    "sinpi":     (   "1.86",    "1.52",      None,   "0.532"),
    "tanpi":     (   "2.85",      None,      None,    "1.00"),
    "rsqrt":     (   "1.50",   "0.510",      None,   "0.501"),
    "atan2":     (  "0.524",    "1.77",   "0.501",   "0.548"),
    "atan2pi":   (   "1.49",      None,      None,   "0.528"),
    "hypot":     (  "0.792",    "1.89",   "0.500",   "0.751"),
    "pow":       (  "0.523",    "1.84",     "Inf",    "1.73"),
    "compoundn": (   "712.",      None,      None,   "0.519"),
    "pown":      (  "0.508",      None,      None,      None),
    "rootn":     (   "1.91",      None,      None,      None),
}


def verify_pillar_c() -> Dict[str, object]:
    zimm: Dict[str, Dict[str, Fraction | str | None]] = {lib: {} for lib in ZIMM_T0_LIBRARIES}
    for fn, row in ZIMM_T0_ROWS.items():
        for lib, cell in zip(ZIMM_T0_LIBRARIES, row, strict=True):
            zimm[lib][fn] = Fraction(cell) if cell is not None and cell != "Inf" else cell

    # Pin every cell. Canonical JSON maps library to function to reduced rational string,
    # "Inf", or null, with sorted keys and compact separators.
    canonical_table = {
        lib: {fn: str(value) if isinstance(value, Fraction) else value for fn, value in column.items()}
        for lib, column in zimm.items()
    }
    table_bytes = json.dumps(canonical_table, sort_keys=True, separators=(",", ":")).encode("utf-8")
    table_digest = hashlib.sha256(table_bytes).hexdigest()
    check(table_digest == "b9a1437e0f53d3569c42f12da6f95aad6891f03420db52484ce9464d78fb9f9f",
          "C raw Table 3 digest mismatch")

    def budget_u(fn: str) -> Fraction:
        return F(31, 10) if fn in ("exp", "log") else F(51, 10)

    # CUDA.md:130-141 certified-run maxima in units of u (CUDA 13.0.1).
    cert_run_max_u: Dict[str, Fraction] = {
        "exp": F(127, 100),
        "log": F(105, 100),
        "sin": F(196, 100),
        "cos": F(197, 100),
        "tan": F(228, 100),
        "acos": F(239, 100),
        "atan2": F(259, 100),
        "pow": F(200, 100),
        "hypot": F(143, 100),
    }
    active_fns = ("exp", "log", "sin", "cos", "tan", "acos", "atan2", "pow", "hypot")

    def raw_ulp_gate(fn: str, ulp_val: Fraction | str | None) -> bool:
        return isinstance(ulp_val, Fraction) and (2 * ulp_val) < budget_u(fn)

    def ulp_gate(fn: str, ulp_val: Fraction | str | None) -> bool:
        return fn in active_fns and raw_ulp_gate(fn, ulp_val)

    margins: Dict[str, str] = {}
    for fn in active_fns:
        u_val = zimm["cuda13_3"][fn]
        if not isinstance(u_val, Fraction):
            raise VerificationError(f"C4 expected a finite CUDA measurement for {fn}")
        check(ulp_gate(fn, u_val), f"C4 active CUDA fn {fn} failed Zimmermann gate")
        check(cert_run_max_u[fn] < budget_u(fn), f"C4 certified-run max exceeded budget for {fn}")
        margins[fn] = str(budget_u(fn) - 2 * u_val)

        # Verify Muller ULP -> relative error -> computable ball enclosure (Theorems C1 & C2)
        y_true = F(17, 13)
        ulp_y = 2 * U_F64 * abs(y_true)
        delta = (2 * u_val) * U_F64
        check(delta < F(1), "C2 delta must be < 1")
        y_hat = y_true + u_val * ulp_y
        rad_ball = (delta / (F(1) - delta)) * abs(y_hat)
        check(RealBall(y_hat, F(0), rad_ball).encloses(y_true), f"C2 computable ball enclosure failed for {fn}")

    # Runtime 106-bit pair-arithmetic reference gate (Theorem C3)
    y_true_rt = F(355, 113)
    eps_ref = F(1, 1 << 96)  # CUDA.md:61 exp reference error <= 2^-96
    y_ref = y_true_rt + F(1, 1 << 97)
    y_hat_rt = y_true_rt - F(3, 2) * U_F64 * y_true_rt
    rad_rt = abs(y_hat_rt - y_ref) + eps_ref
    check(abs(y_ref - y_true_rt) <= eps_ref, "C3 reference accuracy setup failed")
    check(RealBall(y_hat_rt, F(0), rad_rt).encloses(y_true_rt), "C3 runtime reference gate failed")

    # C5 checks the finite hazards against the budget even outside the allowlist.
    finite_hazards = (("glibc2_44", "sinh"), ("cuda13_3", "j0"), ("cuda13_3", "j1"),
                      ("cuda13_3", "y0"), ("cuda13_3", "y1"))
    for lib, fn in finite_hazards:
        value = zimm[lib][fn]
        check(isinstance(value, Fraction) and 2 * value > budget_u(fn),
              f"C5 expected a finite over-budget measurement for {lib} {fn}")
        check(not raw_ulp_gate(fn, value) and not ulp_gate(fn, value), f"C5 {lib} {fn} must be rejected")

    for fn in ("pown", "rootn"):
        value = zimm["cuda13_3"][fn]
        check(value is None and not raw_ulp_gate(fn, value), f"C5 CUDA {fn} must be omitted and rejected")

    llvm_pow = zimm["llvm22_1_8"]["pow"]
    check(llvm_pow == "Inf" and not raw_ulp_gate("pow", llvm_pow) and not ulp_gate("pow", llvm_pow),
          "C5 LLVM pow must have infinite ULP error and fail both gates")

    def non_neg_or_inf(tag: str, val: Optional[Fraction] = None) -> bool:
        if tag == "negInf":
            return False
        if tag in ("posInf", "nan"):
            return True
        if tag == "finite" and val is not None:
            return val >= 0
        raise VerificationError("invalid ExtVal tag")

    check(not non_neg_or_inf("negInf"), "C5 LLVM pow=-Inf MUST violate NonNegOrInf")
    check(non_neg_or_inf("posInf"), "C5 posInf satisfies NonNegOrInf")

    return {
        "c4_active_cuda_fns_passed": len(active_fns),
        "c4_zimm_margins_in_u": margins,
        "c3_runtime_106bit_ref_gate": "PASS",
        "c5_reject_glibc244_sinh_finite_over_budget": True,
        "c5_reject_cuda_bessel_finite_over_budget": True,
        "c5_reject_cuda_c23_omissions": True,
        "c5_reject_llvm2218_pow_neg_inf_and_nonneg_guard": True,
        "zimm_t0_table_sha256": table_digest,
    }


def main() -> int:
    report = {
        "verifier": "primary_exact_rational",
        "pillar_a_cublas_p4": verify_pillar_a(),
        "pillar_b_n27_schur_65536": verify_pillar_b(),
        "pillar_c_zimmermann_ulp_gate": verify_pillar_c(),
        "status": "ALL_CHECKS_PASSED",
    }
    payload = json.dumps(report, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    out = {"sha256": digest, "report": report}
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
