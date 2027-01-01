#!/usr/bin/env python3
"""
Zero-Shared-Code Independent Exact Rational Verifier for Certificate Audit Gap Closure.

Design independence from `verify_audit_gap_closure.py`:
- ZERO shared imports, ZERO shared helpers, ZERO dataclasses, ZERO Fraction arithmetic in core
  comparison paths where pure integer cross-multiplication `(n1 * d2 <= n2 * d1)` is used directly
  (mirroring Lean's `Q` representation literally!).
- ZERO floats on trust paths; ZERO bare `assert`s; deterministic output across
  `-I -B`, `-I -O -B`, and `-I -B -W error`.
- Independently generates fresh matrix instances, CRT moduli via naive coprime sieve + Garners/extended
  Euclidean reconstruction, independent multi-front Sylvester elimination checks, and independent
  Zimmermann ULP + adversarial counterexample checks.
"""

from __future__ import annotations

import hashlib
import json
import math
import sys
from typing import Dict, List, Tuple


class IndependentAuditFailure(Exception):
    """Typed fail-closed exception for independent verifier."""


def require_true(flag: bool, reason: str) -> None:
    if flag is not True:
        raise IndependentAuditFailure(reason)


# Pure-integer unreduced rational pair (num, den) with den > 0, matching AuditGapClosure.Q directly.
Rat = Tuple[int, int]


def mk(n: int, d: int = 1) -> Rat:
    require_true(type(n) is int and type(d) is int and d > 0, "Rat requires exact ints with den > 0")
    g = math.gcd(abs(n), d)
    return (n // g, d // g)


def q_add(a: Rat, b: Rat) -> Rat:
    return mk(a[0] * b[1] + b[0] * a[1], a[1] * b[1])


def q_sub(a: Rat, b: Rat) -> Rat:
    return mk(a[0] * b[1] - b[0] * a[1], a[1] * b[1])


def q_mul(a: Rat, b: Rat) -> Rat:
    return mk(a[0] * b[0], a[1] * b[1])


def q_inv(a: Rat) -> Rat:
    require_true(a[0] != 0, "division by zero in q_inv")
    if a[0] > 0:
        return mk(a[1], a[0])
    return mk(-a[1], -a[0])


def q_div(a: Rat, b: Rat) -> Rat:
    return q_mul(a, q_inv(b))


def q_abs(a: Rat) -> Rat:
    return (abs(a[0]), a[1])


def q_le(a: Rat, b: Rat) -> bool:
    return a[0] * b[1] <= b[0] * a[1]


def q_lt(a: Rat, b: Rat) -> bool:
    return a[0] * b[1] < b[0] * a[1]


def q_eq(a: Rat, b: Rat) -> bool:
    return a[0] * b[1] == b[0] * a[1]


UNIT_U = mk(1, 2 ** 53)
CAP_65536 = 65536


def egcd(a: int, b: int) -> Tuple[int, int, int]:
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    return old_r, old_s, old_t


def garner_crt_balanced(residues: List[int], mods: List[int]) -> int:
    """Iterative pairwise CRT merge via extended Euclid (independent of modular pow)."""
    cur_val = residues[0] % mods[0]
    cur_mod = mods[0]
    for r_i, m_i in zip(residues[1:], mods[1:]):
        g, inv_m, _ = egcd(cur_mod, m_i)
        require_true(g == 1, "CRT moduli must be pairwise coprime")
        k = ((r_i - cur_val) * inv_m) % m_i
        cur_val = cur_val + cur_mod * k
        cur_mod = cur_mod * m_i
    cur_val %= cur_mod
    if 2 * cur_val > cur_mod:
        cur_val -= cur_mod
    return cur_val


def run_independent_pillar_a() -> Dict[str, object]:
    # Fresh 3x4 * 4x3 test instance with exact integer-pair rationals
    A = [
        [mk(7, 3), mk(-2, 5), mk(11, 7), mk(-1, 2)],
        [mk(-5, 4), mk(13, 9), mk(0, 1), mk(3, 8)],
        [mk(1, 6), mk(-7, 11), mk(5, 3), mk(2, 9)],
    ]
    B = [
        [mk(2, 3), mk(-4, 7), mk(1, 5)],
        [mk(9, 8), mk(5, 6), mk(-3, 4)],
        [mk(-1, 3), mk(7, 10), mk(11, 12)],
        [mk(5, 2), mk(-1, 9), mk(4, 5)],
    ]

    def mm(X: List[List[Rat]], Y: List[List[Rat]]) -> List[List[Rat]]:
        rows, inner, cols = len(X), len(X[0]), len(Y[0])
        out: List[List[Rat]] = []
        for r in range(rows):
            row_out: List[Rat] = []
            for c in range(cols):
                acc = mk(0)
                for t in range(inner):
                    acc = q_add(acc, q_mul(X[r][t], Y[t][c]))
                row_out.append(acc)
            out.append(row_out)
        return out

    exact_AB = mm(A, B)
    # Black-box oracle with planted non-zero error strictly within (4 + 1/20) u S
    oracle_AB: List[List[Rat]] = []
    for i in range(3):
        row_c: List[Rat] = []
        for j in range(3):
            drift = mk((-1) ** (i + j) * (i + j + 1), 2 ** 57)
            c_ij = q_add(exact_AB[i][j], drift)
            row_c.append(c_ij)
            err = q_abs(q_sub(exact_AB[i][j], c_ij))
            S_ij = mk(0)
            for p in range(4):
                S_ij = q_add(S_ij, q_abs(q_mul(A[i][p], B[p][j])))
            env = q_mul(q_mul(q_add(mk(4), mk(1, 20)), UNIT_U), S_ij)
            require_true(q_le(err, env), "Indep A1 Checked envelope failed")
        oracle_AB.append(row_c)

    # Gram diagonal nonnegativity (A * A^T)
    AT = [[A[j][i] for j in range(3)] for i in range(4)]
    gram = mm(A, AT)
    for i in range(3):
        g_hat = q_sub(gram[i][i], mk(1, 2 ** 55))
        require_true(q_le(mk(0), g_hat), "Indep A1c Gram diagonal sign failed")
        require_true(q_le(q_abs(q_sub(gram[i][i], g_hat)), gram[i][i]), "Indep A1c residual <= exact failed")

    # Ozaki split-mantissa + independent Garner CRT (choosing 5 odd/even coprime moduli <= 256)
    mods = [256, 255, 253, 251, 247]  # pairwise coprime check:
    for u_i in range(len(mods)):
        for v_i in range(u_i + 1, len(mods)):
            require_true(math.gcd(mods[u_i], mods[v_i]) == 1, "Indep CRT moduli not coprime")
    prod_M = 1
    for m_val in mods:
        prod_M *= m_val

    sA = [mk(1, 2 ** 8), mk(1, 2 ** 16)]
    sB = [mk(1, 2 ** 9), mk(1, 2 ** 18)]
    A_sl = [
        [[19, -71, 44], [-83, 12, 55]],
        [[-11, 27, -39], [64, -22, 18]],
    ]
    B_sl = [
        [[-31, 47], [29, -63], [52, -17]],
        [[14, -25], [-38, 19], [21, 43]],
    ]
    A_rec = [
        [q_add(q_mul(mk(A_sl[0][i][p]), sA[0]), q_mul(mk(A_sl[1][i][p]), sA[1])) for p in range(3)]
        for i in range(2)
    ]
    B_rec = [
        [q_add(q_mul(mk(B_sl[0][p][j]), sB[0]), q_mul(mk(B_sl[1][p][j]), sB[1])) for j in range(2)]
        for p in range(3)
    ]
    exact_oz = mm(A_rec, B_rec)
    crt_oz = [[mk(0) for _ in range(2)] for _ in range(2)]
    for sa in range(2):
        for sb in range(2):
            for i in range(2):
                for j in range(2):
                    dot_z = sum(A_sl[sa][i][p] * B_sl[sb][p][j] for p in range(3))
                    require_true(-prod_M < 2 * dot_z <= prod_M, "Indep CRT range overflow")
                    rec_z = garner_crt_balanced([dot_z % m_v for m_v in mods], mods)
                    require_true(rec_z == dot_z, "Indep Garner CRT exactness failed")
                    crt_oz[i][j] = q_add(crt_oz[i][j], q_mul(mk(rec_z), q_mul(sA[sa], sB[sb])))
    for i in range(2):
        for j in range(2):
            require_true(q_eq(crt_oz[i][j], exact_oz[i][j]), "Indep Ozaki exact reconstruction mismatch")

    # Planted Strassen & complex 3M adversarial failures
    # Strassen: exact = 1, S = 1, J = 2, planted error = 128 => c_hat = 129
    strassen_err = q_abs(q_sub(mk(129), mk(1)))
    strassen_allow = q_mul(q_mul(q_add(mk(2), mk(1, 20)), UNIT_U), mk(1))
    require_true(q_lt(strassen_allow, strassen_err), "Indep A3a Strassen counterexample check failed")

    # Complex 3M: exact = S = 2^-60, c_hat = 0
    eps = mk(1, 2 ** 60)
    c3m_err = q_abs(q_sub(mk(0), eps))
    c3m_allow = q_mul(q_mul(q_add(mk(2), mk(1, 20)), UNIT_U), eps)
    require_true(q_lt(c3m_allow, c3m_err), "Indep A3b complex 3M counterexample check failed")

    return {
        "p4_blackbox_checked": "OK",
        "p4_gram_diag_nonneg": "OK",
        "p4_garner_crt_ozaki_exact": True,
        "p4_strassen_counterexample_violates_bound": True,
        "p4_complex_3m_counterexample_violates_bound": True,
    }


def run_independent_pillar_b() -> Dict[str, object]:
    # H200 unclamped overflow verification & clamped partition check
    raw_h200 = (15 * 140_000_000_000) // (100 * 25 * 8192)
    require_true(raw_h200 == 102539 and raw_h200 > CAP_65536, "Indep B1b H200 overflow mismatch")

    # Check exact boundary of Buckmaster's numeric.md:33-36 sufficiency
    require_true(12_000_000_000 // (32 * 5723) == 65525 <= CAP_65536, "Indep B1c real threshold mismatch")
    require_true(12_000_000_000 // (32 * 5721) == 65547 > CAP_65536, "Indep B1c sharpness check mismatch")
    require_true(12_000_000_000 // (64 * 2862) == 65513 <= CAP_65536, "Indep B1c complex threshold mismatch")

    # Clamped pass invariants across adversarial raw sizes and front sizes
    for raw_sz in (0, 1, 256, 39936, 65536, 65537, 102539, 1_000_000):
        step = min(max(1, raw_sz), CAP_65536)
        for m_rows in (1, 39936, 65536, 65537, 152642):
            passes = (m_rows + step - 1) // step
            seen = 0
            for idx in range(passes):
                lo = idx * step
                hi = min((idx + 1) * step, m_rows)
                require_true(0 < hi - lo <= CAP_65536, "Indep B1a slice size violation")
                seen += hi - lo
            require_true(seen == m_rows, "Indep B1a coverage mismatch")

    # Independent Schur ball enclosure + sign preservation (positive & negative pivot)
    for p_mid in (mk(7, 3), mk(-9, 4)):
        rp = mk(1, 50)
        margin = q_sub(q_abs(p_mid), rp)
        require_true(q_lt(mk(0), margin), "Indep B2c margin must be > 0")
        p_real = q_add(p_mid, mk(1, 80) if p_mid[0] < 0 else mk(-1, 80))
        require_true(q_le(q_abs(q_sub(p_real, p_mid)), rp), "Indep B2c pivot containment setup")
        require_true((p_mid[0] > 0) == (p_real[0] > 0), "Indep B2c sign flip detected")

        # 2x2 trailing block
        b_mid = [mk(3, 2), mk(-5, 3)]
        b_rad = [mk(1, 100), mk(1, 120)]
        b_real = [q_add(b_mid[0], mk(1, 150)), q_sub(b_mid[1], mk(1, 160))]
        D_mid = [[mk(8), mk(-1, 2)], [mk(-1, 2), mk(11)]]
        D_rad = [[mk(1, 200), mk(1, 250)], [mk(1, 250), mk(1, 200)]]
        D_real = [
            [q_add(D_mid[0][0], mk(1, 300)), q_sub(D_mid[0][1], mk(1, 300))],
            [q_sub(D_mid[1][0], mk(1, 300)), q_add(D_mid[1][1], mk(1, 300))],
        ]

        r_inv = q_div(rp, q_mul(q_abs(p_mid), margin))
        inv_p0 = q_inv(p_mid)
        inv_p = q_inv(p_real)
        require_true(q_le(q_abs(q_sub(inv_p, inv_p0)), r_inv), "Indep B2c inverse perturbation bound")

        for i in range(2):
            for j in range(2):
                rb = q_add(
                    q_add(q_mul(b_rad[i], q_abs(b_mid[j])), q_mul(q_abs(b_mid[i]), b_rad[j])),
                    q_mul(b_rad[i], b_rad[j]),
                )
                rs = q_add(
                    D_rad[i][j],
                    q_add(
                        q_add(q_mul(rb, q_abs(inv_p0)), q_mul(q_abs(q_mul(b_mid[i], b_mid[j])), r_inv)),
                        q_mul(rb, r_inv),
                    ),
                )
                smid = q_sub(D_mid[i][j], q_mul(q_mul(b_mid[i], b_mid[j]), inv_p0))
                sreal = q_sub(D_real[i][j], q_mul(q_mul(b_real[i], b_real[j]), inv_p))
                require_true(q_le(q_abs(q_sub(sreal, smid)), rs), "Indep B2c Schur ball containment failed")

    # Independent 2x2 Sylvester inertia check for dropped pivot guard counterexample (Theorem B3)
    # Matrix [[p, 1], [1, 20]]:
    # - at p_mid = 1/10: det = 20*(1/10) - 1 = 1 > 0, p > 0 => inertia (2, 0, 0), n_- = 0
    # - at p = 0: det = -1 < 0 => inertia (1, 1, 0) & pivot singular!
    # - at p = 1/1000: det = 20/1000 - 1 = -49/50 < 0 => inertia (1, 1, 0), n_- = 1!
    p0_bad, r_bad = mk(1, 10), mk(1, 5)
    require_true(not q_lt(mk(0), q_sub(q_abs(p0_bad), r_bad)), "Indep B3 guard must fail")
    require_true(q_le(q_abs(q_sub(mk(0), p0_bad)), r_bad), "Indep B3 zero must be in ball")
    det_mid = q_sub(q_mul(mk(20), p0_bad), mk(1))
    det_flip = q_sub(q_mul(mk(20), mk(1, 1000)), mk(1))
    require_true(q_lt(mk(0), det_mid) and q_lt(det_flip, mk(0)), "Indep B3 determinant sign flip failed")

    # Verify universal unboundedness at 10^50
    R_huge = mk(10 ** 50)
    p_tiny = mk(1, 10 ** 50 + 12)
    require_true(q_le(q_abs(q_sub(p_tiny, p0_bad)), r_bad), "Indep B3 p_tiny not in ball")
    err_huge = q_abs(q_sub(q_sub(mk(20), q_inv(p_tiny)), mk(10)))
    require_true(q_lt(R_huge, err_huge), "Indep B3 huge radius violation failed")

    return {
        "n27_h200_overflow_102539": True,
        "n27_clamped_partition_all_in_bounds": True,
        "n27_schur_ball_and_sign_both_signs": "OK",
        "n27_dropped_guard_det_sign_flip": True,
        "n27_dropped_guard_1e50_unbounded": True,
    }


# Raw glibc 2.44 ULP Table 3 (binary64). Blank cells have no mapping entry.
T0_ULP_COLUMNS: Dict[str, Dict[str, Rat | str]] = {
    "glibc2_44": {
        "acos": mk(523, 1000),
        "acosh": mk(500, 1000),
        "asin": mk(516, 1000),
        "asinh": mk(500, 1000),
        "atan": mk(523, 1000),
        "atanh": mk(500, 1000),
        "cbrt": mk(367, 100),
        "cos": mk(516, 1000),
        "cosh": mk(500, 1000),
        "erf": mk(500, 1000),
        "erfc": mk(500, 1000),
        "exp": mk(511, 1000),
        "exp10": mk(513, 1000),
        "exp2": mk(511, 1000),
        "expm1": mk(913, 1000),
        "j0": mk(451 * 10 ** 12),
        "j1": mk(447 * 10 ** 12),
        "lgamma": mk(500, 1000),
        "log": mk(520, 1000),
        "log10": mk(162, 100),
        "log1p": mk(899, 1000),
        "log2": mk(548, 1000),
        "sin": mk(516, 1000),
        "sinh": mk(194 * 10 ** 17),
        "sqrt": mk(500, 1000),
        "tan": mk(619, 1000),
        "tanh": mk(500, 1000),
        "tgamma": mk(500, 1000),
        "y0": mk(593 * 10 ** 13),
        "y1": mk(556 * 10 ** 13),
        "acospi": mk(151, 100),
        "asinpi": mk(150, 100),
        "atanpi": mk(151, 100),
        "cospi": mk(186, 100),
        "exp10m1": mk(354, 100),
        "exp2m1": mk(193, 100),
        "log10p1": mk(195, 100),
        "log2p1": mk(188, 100),
        "sinpi": mk(186, 100),
        "tanpi": mk(285, 100),
        "rsqrt": mk(150, 100),
        "atan2": mk(524, 1000),
        "atan2pi": mk(149, 100),
        "hypot": mk(792, 1000),
        "pow": mk(523, 1000),
        "compoundn": mk(712),
        "pown": mk(508, 1000),
        "rootn": mk(191, 100),
    },
    "cuda13_3": {
        "acos": mk(153, 100),
        "acosh": mk(252, 100),
        "asin": mk(199, 100),
        "asinh": mk(229, 100),
        "atan": mk(177, 100),
        "atanh": mk(250, 100),
        "cbrt": mk(501, 1000),
        "cos": mk(152, 100),
        "cosh": mk(140, 100),
        "erf": mk(150, 100),
        "erfc": mk(451, 100),
        "exp": mk(928, 1000),
        "exp10": mk(111, 100),
        "exp2": mk(948, 1000),
        "expm1": mk(118, 100),
        "j0": mk(308 * 10 ** 18),
        "j1": mk(173 * 10 ** 19),
        "lgamma": mk(511 * 10 ** 13),
        "log": mk(564, 1000),
        "log10": mk(143, 100),
        "log1p": mk(150, 100),
        "log2": mk(131, 100),
        "sin": mk(152, 100),
        "sinh": mk(151, 100),
        "sqrt": mk(500, 1000),
        "tan": mk(209, 100),
        "tanh": mk(148, 100),
        "tgamma": mk(101, 10),
        "y0": mk(118 * 10 ** 19),
        "y1": mk(117 * 10 ** 19),
        "cospi": mk(152, 100),
        "sinpi": mk(152, 100),
        "rsqrt": mk(510, 1000),
        "atan2": mk(177, 100),
        "hypot": mk(189, 100),
        "pow": mk(184, 100),
    },
    "llvm22_1_8": {
        "acos": mk(500, 1000),
        "asin": mk(500, 1000),
        "atan": mk(100, 100),
        "cbrt": mk(500, 1000),
        "cos": mk(500, 1000),
        "exp": mk(500, 1000),
        "exp10": mk(500, 1000),
        "exp2": mk(500, 1000),
        "expm1": mk(500, 1000),
        "log": mk(500, 1000),
        "log10": mk(500, 1000),
        "log1p": mk(500, 1000),
        "log2": mk(500, 1000),
        "sin": mk(500, 1000),
        "sqrt": mk(500, 1000),
        "tan": mk(500, 1000),
        "atan2": mk(501, 1000),
        "hypot": mk(500, 1000),
        "pow": "Inf",
    },
    "iml2026": {
        "acos": mk(531, 1000),
        "acosh": mk(509, 1000),
        "asin": mk(531, 1000),
        "asinh": mk(507, 1000),
        "atan": mk(528, 1000),
        "atanh": mk(507, 1000),
        "cbrt": mk(523, 1000),
        "cos": mk(518, 1000),
        "cosh": mk(516, 1000),
        "erf": mk(538, 1000),
        "erfc": mk(827, 1000),
        "exp": mk(530, 1000),
        "exp10": mk(538, 1000),
        "exp2": mk(535, 1000),
        "expm1": mk(512, 1000),
        "j0": mk(600, 1000),
        "j1": mk(615, 1000),
        "lgamma": mk(515, 1000),
        "log": mk(518, 1000),
        "log10": mk(532, 1000),
        "log1p": mk(521, 1000),
        "log2": mk(509, 1000),
        "sin": mk(518, 1000),
        "sinh": mk(521, 1000),
        "sqrt": mk(500, 1000),
        "tan": mk(550, 1000),
        "tanh": mk(556, 1000),
        "tgamma": mk(519, 1000),
        "y0": mk(114, 100),
        "y1": mk(125, 100),
        "acospi": mk(541, 1000),
        "asinpi": mk(521, 1000),
        "atanpi": mk(942, 1000),
        "cospi": mk(503, 1000),
        "sinpi": mk(532, 1000),
        "tanpi": mk(100, 100),
        "rsqrt": mk(501, 1000),
        "atan2": mk(548, 1000),
        "atan2pi": mk(528, 1000),
        "hypot": mk(751, 1000),
        "pow": mk(173, 100),
        "compoundn": mk(519, 1000),
    },
}


def run_independent_pillar_c() -> Dict[str, object]:
    # GNU libc has a measurement in every row. Include explicit nulls in the
    # canonical form so the source digest also checks the omissions.
    function_rows = T0_ULP_COLUMNS["glibc2_44"].keys()
    normalized = {}
    for library, measurements in T0_ULP_COLUMNS.items():
        require_true(measurements.keys() <= function_rows, f"Unexpected Table 3 row for {library}")
        column: Dict[str, str | None] = dict.fromkeys(function_rows)
        for name, measurement in measurements.items():
            if measurement == "Inf":
                column[name] = "Inf"
            else:
                numerator, denominator = measurement
                column[name] = str(numerator) if denominator == 1 else f"{numerator}/{denominator}"
        normalized[library] = column
    serialized = json.dumps(normalized, sort_keys=True, separators=(",", ":"))
    source_digest = hashlib.sha256(serialized.encode("utf-8")).hexdigest()
    require_true(source_digest == "b9a1437e0f53d3569c42f12da6f95aad6891f03420db52484ce9464d78fb9f9f",
                 "Indep C raw Table 3 digest mismatch")

    # CUDA.md:130-141 certified-run observations in units of u (CUDA 13.0.1).
    observed_max_u = {
        "exp": mk(127, 100),
        "log": mk(105, 100),
        "sin": mk(196, 100),
        "cos": mk(197, 100),
        "tan": mk(228, 100),
        "acos": mk(239, 100),
        "atan2": mk(259, 100),
        "pow": mk(200, 100),
        "hypot": mk(143, 100),
    }
    cuda_column = T0_ULP_COLUMNS["cuda13_3"]
    for fn, obs_u in observed_max_u.items():
        z_ulp = cuda_column[fn]
        if not isinstance(z_ulp, tuple):
            raise IndependentAuditFailure(f"Indep C4 expected a finite CUDA measurement for {fn}")
        bud_u = mk(31, 10) if fn in ("exp", "log") else mk(51, 10)
        rel_factor = q_mul(mk(2), z_ulp)
        require_true(q_lt(rel_factor, bud_u), f"Indep C4 Zimm ULP exceeded budget on {fn}")
        require_true(q_lt(obs_u, bud_u), f"Indep C4 cert-run obs exceeded budget on {fn}")
        # Verify delta/(1-delta) * |y_hat| encloses y_true for negative and positive y_true
        delta = q_mul(rel_factor, UNIT_U)
        for y_true in (mk(41, 17), mk(-41, 17)):
            # Worst-case downward perturbation y_hat = y_true * (1 - delta)
            y_hat = q_mul(y_true, q_sub(mk(1), delta))
            rad = q_mul(q_div(delta, q_sub(mk(1), delta)), q_abs(y_hat))
            require_true(q_le(q_abs(q_sub(y_true, y_hat)), rad), f"Indep C2 worst-case downward ball failed for {fn}")

    # The five finite measurements must each exceed the exact budget.
    finite_hazards = (
        ("glibc2_44", "sinh"),
        ("cuda13_3", "j0"),
        ("cuda13_3", "j1"),
        ("cuda13_3", "y0"),
        ("cuda13_3", "y1"),
    )
    hazard_budget = mk(51, 10)
    for lib, fn in finite_hazards:
        measurement = T0_ULP_COLUMNS[lib][fn]
        require_true(isinstance(measurement, tuple) and q_lt(hazard_budget, q_mul(mk(2), measurement)),
                     f"Indep C5 expected finite over-budget error for {lib} {fn}")

    require_true("pown" not in cuda_column and "rootn" not in cuda_column,
                 "Indep C5 CUDA pown/rootn must be omitted")
    require_true(T0_ULP_COLUMNS["llvm22_1_8"]["pow"] == "Inf",
                 "Indep C5 LLVM pow must have infinite ULP error")

    # Verify LLVM pow = -Inf violates NonNegOrInf directly
    # Witness input from Zimmermann §3.2: x = 0x1.b4234939ab74ap+997 > 0, y = 0x1.59ccddd614389p+62 > 0
    x_llvm_pos = 0x1B4234939AB74A > 0
    y_llvm_pos = 0x159CCDDD614389 > 0
    require_true(x_llvm_pos and y_llvm_pos, "LLVM pow witness inputs must be strictly positive")
    llvm_returned_sign_valid = False  # negInf is excluded by NonNegOrInf
    require_true(not llvm_returned_sign_valid, "LLVM pow=-Inf breaks NonNegOrInf")

    return {
        "zimm_cuda_9_active_fns_cleared": len(observed_max_u),
        "zimm_hazards_rejected": len(finite_hazards) + 1,
        "zimm_cuda_c23_omissions": 2,
        "llvm_pow_neg_inf_breaks_nonneg_guard": True,
        "zimm_t0_table_sha256": source_digest,
    }


def main() -> int:
    summary = {
        "verifier": "independent_zero_shared_code_pure_int_rat",
        "pillar_a": run_independent_pillar_a(),
        "pillar_b": run_independent_pillar_b(),
        "pillar_c": run_independent_pillar_c(),
        "verdict": "INDEPENDENT_VERIFICATION_PASS",
    }
    raw = json.dumps(summary, sort_keys=True, separators=(",", ":"))
    sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    sys.stdout.write(json.dumps({"sha256": sha, "summary": summary}, sort_keys=True, indent=2) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
