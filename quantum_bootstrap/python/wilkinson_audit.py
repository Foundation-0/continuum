"""Cross-Pillar Hankel Wilkinson-Tube Audit & Reference Numerical Diagonalizer.

Oracle classification: `reference_numeric_only` / `empirical_fp64_audit`.
This module is NEVER imported by the exact zero-float certifier (`qbootstrap_exact.py`)
or the ISO C11 verifier (`c/qbootstrap_cert.c`). It serves two distinct roles:
  1. Out-of-sample finite-basis reference diagonalisation (Hermite basis) to check
     independently that exact zero-float bootstrap brackets enclose true eigenvalues.
  2. Direct IEEE-754 binary64 (`eigvalsh`, `eigvalsh` with reltol 1e-12, diagonally-
     equilibrated `eigvalsh(D^{-1/2} M D^{-1/2})`, and `cholesky`) vs exact rational
     `LDL^T` tomography across the Hankel Wilkinson tube:
       - Separating scale-mixing collapse (`K_cliff_raw_eigvalsh`) from intrinsic
         Hankel/Hilbert correlation collapse (`K_cliff_cholesky`, `K_cliff_eq_eigvalsh`).
       - Quantifying exact false-exclusion and false-acceptance positivity-flip rates
         across frontier boundary grids for anharmonic and double-well systems.
"""

from __future__ import annotations

import math
import os
import sys
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple

_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

import qbootstrap_exact as qb

try:
    import numpy as np  # type: ignore

    HAS_NUMPY = True
except Exception:
    np = None  # type: ignore
    HAS_NUMPY = False

MODULE_ORACLE_CLASS = "reference_numeric_only"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


# ---------------------------------------------------------------------------
# 1. Pure-Python IEEE-754 binary64 linear algebra fallback (for stdlib runs)
# ---------------------------------------------------------------------------

def _fp64_cholesky_ok_py(mat: Sequence[Sequence[float]]) -> bool:
    n = len(mat)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = mat[i][j]
            for k in range(j):
                s -= L[i][k] * L[j][k]
            if i == j:
                if not math.isfinite(s) or s <= 0.0:
                    return False
                L[i][j] = math.sqrt(s)
            else:
                if L[j][j] == 0.0:
                    return False
                L[i][j] = s / L[j][j]
    return True


def _fp64_eigvals_sym_py(mat: Sequence[Sequence[float]], max_sweeps: int = 80) -> List[float]:
    """Classical cyclic Jacobi symmetric eigensolver in IEEE-754 binary64."""
    n = len(mat)
    if n == 0:
        return []
    A = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                v = abs(A[p][q])
                if v > max_off:
                    max_off = v
        if max_off == 0.0:
            break
        diag_scale = max((abs(A[i][i]) for i in range(n)), default=1.0)
        if max_off <= 1e-15 * max(1.0, diag_scale):
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) <= 1e-16 * max(1.0, abs(A[p][p]) + abs(A[q][q])):
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = math.copysign(1.0 / (abs(tau) + math.hypot(1.0, tau)), tau) if tau != 0.0 else 1.0
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = 0.0
                A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = A[r][p]
                        arq = A[r][q]
                        A[r][p] = c * arp - s * arq
                        A[p][r] = A[r][p]
                        A[r][q] = s * arp + c * arq
                        A[q][r] = A[r][q]
    eigs = [A[i][i] for i in range(n)]
    eigs.sort()
    return eigs


def fp64_full_hankel_diagnostics(even_moments: Sequence[Fraction], K: int) -> Dict[str, object]:
    """Evaluate raw eigvalsh, reltol eigvalsh, equilibrated eigvalsh, and Cholesky on M^(K)."""
    n = K + 1
    M_raw = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if (i + j) % 2 == 0:
                M_raw[i][j] = float(even_moments[(i + j) // 2])

    diag_ok = all(math.isfinite(M_raw[i][i]) and M_raw[i][i] > 0.0 for i in range(n))
    if HAS_NUMPY:
        arr = np.array(M_raw, dtype=np.float64)
        eigs = np.linalg.eigvalsh(arr)
        lam_min = float(eigs[0])
        lam_max = float(eigs[-1])
        svals = np.linalg.svd(arr, compute_uv=False)
        s_max = float(svals[0])
        s_min = float(svals[-1])
        kappa_raw = float("inf") if s_min <= 0.0 else (s_max / s_min)

        try:
            np.linalg.cholesky(arr)
            chol_ok = True
        except np.linalg.LinAlgError:
            chol_ok = False

        if diag_ok:
            inv_s = 1.0 / np.sqrt(np.diag(arr))
            arr_eq = (arr * inv_s[:, None]) * inv_s[None, :]
            eigs_eq = np.linalg.eigvalsh(arr_eq)
            lam_min_eq = float(eigs_eq[0])
            svals_eq = np.linalg.svd(arr_eq, compute_uv=False)
            kappa_eq = float("inf") if float(svals_eq[-1]) <= 0.0 else float(svals_eq[0] / svals_eq[-1])
        else:
            lam_min_eq = -1.0
            kappa_eq = float("inf")
    else:
        eigs_list = _fp64_eigvals_sym_py(M_raw)
        lam_min = float(eigs_list[0])
        lam_max = float(eigs_list[-1])
        abs_eigs = sorted(abs(e) for e in eigs_list)
        kappa_raw = float("inf") if abs_eigs[0] <= 0.0 else (abs_eigs[-1] / abs_eigs[0])
        chol_ok = _fp64_cholesky_ok_py(M_raw)
        if diag_ok:
            inv_s_py = [1.0 / math.sqrt(M_raw[i][i]) for i in range(n)]
            M_eq = [[M_raw[i][j] * inv_s_py[i] * inv_s_py[j] for j in range(n)] for i in range(n)]
            eigs_eq_list = _fp64_eigvals_sym_py(M_eq)
            lam_min_eq = float(eigs_eq_list[0])
            abs_eq = sorted(abs(e) for e in eigs_eq_list)
            kappa_eq = float("inf") if abs_eq[0] <= 0.0 else (abs_eq[-1] / abs_eq[0])
        else:
            lam_min_eq = -1.0
            kappa_eq = float("inf")

    scale = max(abs(lam_max), abs(lam_min), 1.0)
    return {
        "backend": "numpy_lapack_fp64" if HAS_NUMPY else "stdlib_jacobi_fp64",
        "K": K,
        "lam_min_raw": lam_min,
        "lam_max_raw": lam_max,
        "kappa_2_raw": kappa_raw if math.isfinite(kappa_raw) else None,
        "log10_kappa_2_raw": (math.log10(kappa_raw) if math.isfinite(kappa_raw) and kappa_raw > 0 else 999.0),
        "lam_min_eq": lam_min_eq,
        "kappa_2_eq": kappa_eq if math.isfinite(kappa_eq) else None,
        "log10_kappa_2_eq": (math.log10(kappa_eq) if math.isfinite(kappa_eq) and kappa_eq > 0 else 999.0),
        "fp64_raw_eigvalsh_strict_psd": bool(lam_min >= 0.0),
        "fp64_raw_eigvalsh_reltol_psd": bool(lam_min >= -1e-12 * scale),
        "fp64_eq_eigvalsh_strict_psd": bool(diag_ok and lam_min_eq >= 0.0),
        "fp64_cholesky_psd": bool(chol_ok),
    }


# ---------------------------------------------------------------------------
# 2. Independent Hermite-basis reference diagonalizer (cross-check ONLY)
# ---------------------------------------------------------------------------

def hermite_reference_spectrum(
    mu: float,
    g: float,
    n_basis: int = 100,
    n_states: int = 4,
) -> List[Dict[str, float]]:
    """Reference numerical eigenvalues (E_n, m_{2,n}) for H = p^2 + mu x^2 + g x^4.

    Tagged `reference_numeric_only`. Never feeds into any exact certificate.
    """
    _require(HAS_NUMPY, "hermite_reference_spectrum requires numpy")
    _require(n_basis >= 20, "n_basis must be >= 20")
    a = np.zeros((n_basis, n_basis), dtype=np.float64)
    for n in range(n_basis - 1):
        a[n, n + 1] = math.sqrt(float(n + 1))
    ad = a.T
    x = (a + ad) / math.sqrt(2.0)
    p = -1j * (a - ad) / math.sqrt(2.0)
    x2 = x @ x
    x4 = x2 @ x2
    H = (p @ p).real + float(mu) * x2 + float(g) * x4
    vals, vecs = np.linalg.eigh(H)
    out: List[Dict[str, float]] = []
    for k in range(min(n_states, n_basis)):
        v = vecs[:, k]
        e_val = float(vals[k])
        m2_val = float(v @ x2 @ v)
        m4_val = float(v @ x4 @ v)
        virial_res = abs(e_val - (2.0 * mu * m2_val + 3.0 * g * m4_val))
        out.append({
            "level": k,
            "E_ref": e_val,
            "m2_ref": m2_val,
            "m4_ref": m4_val,
            "virial_residual": virial_res,
            "oracle_class": MODULE_ORACLE_CLASS,
        })
    return out


# ---------------------------------------------------------------------------
# 3. Experiment A: Condition-Number Wall & Exact-State Two-Regime Cliffs
# ---------------------------------------------------------------------------

def run_condition_number_wall() -> Dict[str, object]:
    """Track raw vs equilibrated kappa_2(M^(K)) and exact-state FP64 breakdown cliffs."""
    # Exact harmonic oscillator ground state (E_0 = 1, m_2 = 1/2). The moments are
    # exact rationals, but LAPACK receives their binary64 rounding (m_32 is the first
    # unrepresentable moment), so for every K we also certify the rounded matrix with
    # exact LDL^T and only call a K a solver cliff when that matrix is still PD.
    # Run K = 2, 4, ..., 44 to capture the raw, equilibrated and Cholesky regimes.
    ho_e0_trace: List[Dict[str, object]] = []
    ho_cliffs: Dict[str, Optional[int]] = {
        "K_cliff_raw_eigvalsh": None,
        "K_cliff_eq_eigvalsh": None,
        "K_cliff_cholesky": None,
    }
    for K in range(2, 45, 2):
        m_q = qb.moments_harmonic(Fraction(1, 1), Fraction(1, 1), K)
        # Exact PSD verified via exact LDL^T up to K=26 (and analytic Gaussian positive measure for all K)
        exact_checked = (K <= 26)
        if exact_checked:
            ex = qb.exact_hankel_psd_certify(m_q, K, compress=False)
            _require(bool(ex["is_psd"]), f"HO_E0 exact PSD failed at K={K}")
        fp = fp64_full_hankel_diagnostics(m_q, K)
        m_rounded = [Fraction(float(x)) for x in m_q]
        rnd = qb.exact_hankel_psd_certify(m_rounded, K, compress=False)
        rounded_psd = bool(rnd["is_psd"])
        if rounded_psd:
            if ho_cliffs["K_cliff_raw_eigvalsh"] is None and not fp["fp64_raw_eigvalsh_strict_psd"]:
                ho_cliffs["K_cliff_raw_eigvalsh"] = K
            if ho_cliffs["K_cliff_eq_eigvalsh"] is None and not fp["fp64_eq_eigvalsh_strict_psd"]:
                ho_cliffs["K_cliff_eq_eigvalsh"] = K
            if ho_cliffs["K_cliff_cholesky"] is None and not fp["fp64_cholesky_psd"]:
                ho_cliffs["K_cliff_cholesky"] = K
        elif fp["fp64_cholesky_psd"]:
            ho_cliffs.setdefault("K_cholesky_false_acceptance", []).append(K)
        ho_e0_trace.append({
            "K": K,
            "exact_moments_is_psd": True,
            "rounded_input_exact_is_psd": rounded_psd,
            "exact_ldlt_verified": exact_checked,
            "lam_min_raw": fp["lam_min_raw"],
            "lam_max_raw": fp["lam_max_raw"],
            "log10_kappa_2_raw": fp["log10_kappa_2_raw"],
            "lam_min_eq": fp["lam_min_eq"],
            "log10_kappa_2_eq": fp["log10_kappa_2_eq"],
            "fp64_raw_eigvalsh_strict_psd": fp["fp64_raw_eigvalsh_strict_psd"],
            "fp64_eq_eigvalsh_strict_psd": fp["fp64_eq_eigvalsh_strict_psd"],
            "fp64_cholesky_psd": fp["fp64_cholesky_psd"],
        })

    # Anharmonic (g=1/10, g=1) and double-well (mu=-2, mu=-5) traces for K = 2..26
    anharm_specs = [
        (
            "anharmonic_g0.1_E0",
            Fraction(1, 1),
            Fraction(1, 10),
            Fraction(106528550954372, 10**14),
            Fraction(44582235824066, 10**14),
        ),
        (
            "anharmonic_g1_E0",
            Fraction(1, 1),
            Fraction(1, 1),
            Fraction(139235164153029, 10**14),
            Fraction(30581365071759, 10**14),
        ),
        (
            "double_well_mu-2_g1_E0",
            Fraction(-2, 1),
            Fraction(1, 1),
            Fraction(13778584818822, 10**14),
            Fraction(60398205559708, 10**14),
        ),
        (
            "double_well_mu-5_g1_E0",
            Fraction(-5, 1),
            Fraction(1, 1),
            Fraction(-341014276123983, 10**14),
            Fraction(202444912500648, 10**14),
        ),
    ]
    system_traces: Dict[str, List[Dict[str, object]]] = {}
    system_cliffs: Dict[str, Dict[str, Optional[int]]] = {}
    for label, mu, g, E_q, m2_q in anharm_specs:
        trace: List[Dict[str, object]] = []
        cliffs: Dict[str, Optional[int]] = {
            "K_cliff_raw_eigvalsh": None,
            "K_cliff_eq_eigvalsh": None,
            "K_cliff_cholesky": None,
        }
        for K in range(2, 27, 2):
            m_q = qb.moments_anharmonic(E_q, m2_q, mu, g, K)
            ex = qb.exact_hankel_psd_certify(m_q, K, compress=False)
            is_psd = bool(ex["is_psd"])
            fp = fp64_full_hankel_diagnostics(m_q, K)
            if is_psd:
                if cliffs["K_cliff_raw_eigvalsh"] is None and not fp["fp64_raw_eigvalsh_strict_psd"]:
                    cliffs["K_cliff_raw_eigvalsh"] = K
                if cliffs["K_cliff_eq_eigvalsh"] is None and not fp["fp64_eq_eigvalsh_strict_psd"]:
                    cliffs["K_cliff_eq_eigvalsh"] = K
                if cliffs["K_cliff_cholesky"] is None and not fp["fp64_cholesky_psd"]:
                    cliffs["K_cliff_cholesky"] = K
            trace.append({
                "K": K,
                "exact_is_psd": is_psd,
                "lam_min_raw": fp["lam_min_raw"],
                "log10_kappa_2_raw": fp["log10_kappa_2_raw"],
                "lam_min_eq": fp["lam_min_eq"],
                "log10_kappa_2_eq": fp["log10_kappa_2_eq"],
                "fp64_raw_eigvalsh_strict_psd": fp["fp64_raw_eigvalsh_strict_psd"],
                "fp64_eq_eigvalsh_strict_psd": fp["fp64_eq_eigvalsh_strict_psd"],
                "fp64_cholesky_psd": fp["fp64_cholesky_psd"],
                "fp64_false_exclusion_raw_eigvalsh": bool(is_psd and not fp["fp64_raw_eigvalsh_strict_psd"]),
            })
        system_traces[label] = trace
        system_cliffs[label] = cliffs

    return {
        "oracle_class": MODULE_ORACLE_CLASS,
        "backend": "numpy_lapack_fp64" if HAS_NUMPY else "stdlib_jacobi_fp64",
        "harmonic_E0_two_regime_trace": ho_e0_trace,
        "harmonic_E0_cliffs": ho_cliffs,
        "anharmonic_and_double_well_traces": system_traces,
        "anharmonic_and_double_well_cliffs": system_cliffs,
    }


# ---------------------------------------------------------------------------
# 4. Experiment B: Frontier Boundary Silent Positivity-Flip Tomography
# ---------------------------------------------------------------------------

def _generate_frontier_grid(
    E_center: Fraction,
    m2_center: Fraction,
    dE_span: Fraction,
    dm2_span: Fraction,
    n_E: int,
    n_m2: int,
    slope_dm2_dE: Fraction,
) -> List[Tuple[Fraction, Fraction]]:
    """Deterministic exact rational grid sheared along the bootstrap island ridge."""
    pts: List[Tuple[Fraction, Fraction]] = []
    for i in range(n_E):
        u = Fraction(2 * i - (n_E - 1), max(1, n_E - 1))
        dE = u * dE_span
        E = E_center + dE
        m2_ridge = m2_center + slope_dm2_dE * dE
        for j in range(n_m2):
            v = Fraction(2 * j - (n_m2 - 1), max(1, n_m2 - 1))
            m2 = m2_ridge + v * dm2_span
            if m2 > 0:
                pts.append((E, m2))
    return pts


def run_frontier_flip_audit(
    mu: Fraction,
    g: Fraction,
    E_center: Fraction,
    m2_center: Fraction,
    slope_dm2_dE: Fraction,
    depth_configs: Sequence[Tuple[int, Fraction, Fraction, int, int]],
) -> Dict[str, object]:
    """Compare exact rational LDL^T vs FP64 raw/reltol/eq eigvalsh & Cholesky on frontier grids."""
    per_depth: List[Dict[str, object]] = []
    total_points = 0
    total_raw_flips = 0
    total_reltol_flips = 0
    total_eq_flips = 0
    total_chol_flips = 0
    smoking_guns: Dict[str, Optional[Dict[str, object]]] = {
        "false_exclusion_raw_eigvalsh": None,
        "false_acceptance_raw_eigvalsh": None,
        "false_acceptance_reltol_1e12": None,
    }

    for K, dE_span, dm2_span, n_E, n_m2 in depth_configs:
        pts = _generate_frontier_grid(E_center, m2_center, dE_span, dm2_span, n_E, n_m2, slope_dm2_dE)
        n_pts = len(pts)
        n_exact_psd = 0
        n_exact_excl = 0

        fe_raw = fa_raw = 0
        fe_rel = fa_rel = 0
        fe_eq = fa_eq = 0
        fe_ch = fa_ch = 0
        log_kappas_raw: List[float] = []
        log_kappas_eq: List[float] = []

        for E_q, m2_q in pts:
            m_q = qb.moments_anharmonic(E_q, m2_q, mu, g, K)
            ex = qb.exact_hankel_psd_certify(m_q, K, compress=False)
            ex_psd = bool(ex["is_psd"])
            if ex_psd:
                n_exact_psd += 1
            else:
                n_exact_excl += 1

            fp = fp64_full_hankel_diagnostics(m_q, K)
            log_kappas_raw.append(float(fp["log10_kappa_2_raw"]))
            log_kappas_eq.append(float(fp["log10_kappa_2_eq"]))

            es = bool(fp["fp64_raw_eigvalsh_strict_psd"])
            er = bool(fp["fp64_raw_eigvalsh_reltol_psd"])
            eq_ok = bool(fp["fp64_eq_eigvalsh_strict_psd"])
            ch = bool(fp["fp64_cholesky_psd"])

            if ex_psd and not es:
                fe_raw += 1
                if smoking_guns["false_exclusion_raw_eigvalsh"] is None:
                    smoking_guns["false_exclusion_raw_eigvalsh"] = {
                        "kind": "false_exclusion_raw_eigvalsh",
                        "mu": qb.frac_to_str(mu),
                        "g": qb.frac_to_str(g),
                        "K": K,
                        "E": qb.frac_to_str(E_q),
                        "m2": qb.frac_to_str(m2_q),
                        "exact_is_psd": True,
                        "exact_min_even_pivot_approx": float(min(qb.to_exact_frac(p) for p in ex["even_pivots"])),
                        "exact_min_odd_pivot_approx": float(min(qb.to_exact_frac(p) for p in ex["odd_pivots"])),
                        "fp64_lam_min_raw": fp["lam_min_raw"],
                        "fp64_log10_kappa_2_raw": fp["log10_kappa_2_raw"],
                        "fp64_log10_kappa_2_eq": fp["log10_kappa_2_eq"],
                        "fp64_cholesky_psd": ch,
                    }
            elif (not ex_psd) and es:
                fa_raw += 1
                if smoking_guns["false_acceptance_raw_eigvalsh"] is None:
                    ex_c = qb.exact_hankel_psd_certify(m_q, K, compress=True)
                    smoking_guns["false_acceptance_raw_eigvalsh"] = {
                        "kind": "false_acceptance_raw_eigvalsh",
                        "mu": qb.frac_to_str(mu),
                        "g": qb.frac_to_str(g),
                        "K": K,
                        "E": qb.frac_to_str(E_q),
                        "m2": qb.frac_to_str(m2_q),
                        "exact_is_psd": False,
                        "exact_witness": ex_c["witness"],
                        "exact_witness_value": qb.frac_to_str(qb.to_exact_frac(ex_c["witness_value"])),
                        "fp64_lam_min_raw": fp["lam_min_raw"],
                        "fp64_log10_kappa_2_raw": fp["log10_kappa_2_raw"],
                        "fp64_cholesky_psd": ch,
                    }

            if ex_psd and not er:
                fe_rel += 1
            elif (not ex_psd) and er:
                fa_rel += 1
                if smoking_guns["false_acceptance_reltol_1e12"] is None:
                    ex_c = qb.exact_hankel_psd_certify(m_q, K, compress=True)
                    smoking_guns["false_acceptance_reltol_1e12"] = {
                        "kind": "false_acceptance_reltol_1e12",
                        "mu": qb.frac_to_str(mu),
                        "g": qb.frac_to_str(g),
                        "K": K,
                        "E": qb.frac_to_str(E_q),
                        "m2": qb.frac_to_str(m2_q),
                        "exact_is_psd": False,
                        "exact_witness": ex_c["witness"],
                        "exact_witness_value": qb.frac_to_str(qb.to_exact_frac(ex_c["witness_value"])),
                        "fp64_lam_min_raw": fp["lam_min_raw"],
                        "fp64_lam_max_raw": fp["lam_max_raw"],
                        "fp64_log10_kappa_2_raw": fp["log10_kappa_2_raw"],
                    }

            if ex_psd and not eq_ok:
                fe_eq += 1
            elif (not ex_psd) and eq_ok:
                fa_eq += 1

            if ex_psd and not ch:
                fe_ch += 1
            elif (not ex_psd) and ch:
                fa_ch += 1

        log_kappas_raw.sort()
        log_kappas_eq.sort()
        total_points += n_pts
        total_raw_flips += fe_raw + fa_raw
        total_reltol_flips += fe_rel + fa_rel
        total_eq_flips += fe_eq + fa_eq
        total_chol_flips += fe_ch + fa_ch

        per_depth.append({
            "K": K,
            "n_points": n_pts,
            "exact_psd_count": n_exact_psd,
            "exact_excluded_count": n_exact_excl,
            "log10_kappa_2_raw_median": log_kappas_raw[len(log_kappas_raw) // 2] if log_kappas_raw else 0.0,
            "log10_kappa_2_raw_max": log_kappas_raw[-1] if log_kappas_raw else 0.0,
            "log10_kappa_2_eq_max": log_kappas_eq[-1] if log_kappas_eq else 0.0,
            "raw_eigvalsh_strict": {
                "false_exclusions": fe_raw,
                "false_acceptances": fa_raw,
                "total_flips": fe_raw + fa_raw,
                "flip_rate": (fe_raw + fa_raw) / n_pts if n_pts else 0.0,
                "false_exclusion_rate_on_feasible": (fe_raw / n_exact_psd if n_exact_psd else 0.0),
                "false_acceptance_rate_on_infeasible": (fa_raw / n_exact_excl if n_exact_excl else 0.0),
            },
            "raw_eigvalsh_reltol_1e12": {
                "false_exclusions": fe_rel,
                "false_acceptances": fa_rel,
                "total_flips": fe_rel + fa_rel,
                "flip_rate": (fe_rel + fa_rel) / n_pts if n_pts else 0.0,
                "false_acceptance_rate_on_infeasible": (fa_rel / n_exact_excl if n_exact_excl else 0.0),
            },
            "eq_eigvalsh_strict": {
                "false_exclusions": fe_eq,
                "false_acceptances": fa_eq,
                "total_flips": fe_eq + fa_eq,
                "flip_rate": (fe_eq + fa_eq) / n_pts if n_pts else 0.0,
            },
            "cholesky": {
                "false_exclusions": fe_ch,
                "false_acceptances": fa_ch,
                "total_flips": fe_ch + fa_ch,
                "flip_rate": (fe_ch + fa_ch) / n_pts if n_pts else 0.0,
            },
        })

    return {
        "oracle_class": MODULE_ORACLE_CLASS,
        "backend": "numpy_lapack_fp64" if HAS_NUMPY else "stdlib_jacobi_fp64",
        "mu": qb.frac_to_str(mu),
        "g": qb.frac_to_str(g),
        "total_points": total_points,
        "total_raw_eigvalsh_flips": total_raw_flips,
        "total_reltol_eigvalsh_flips": total_reltol_flips,
        "total_eq_eigvalsh_flips": total_eq_flips,
        "total_cholesky_flips": total_chol_flips,
        "per_depth": per_depth,
        "smoking_guns": smoking_guns,
    }


def run_full_wilkinson_audit() -> Dict[str, object]:
    """Run complete cross-pillar Hankel Wilkinson-tube audit."""
    wall = run_condition_number_wall()

    # 1,600 frontier points for anharmonic g=1 across K = 6, 8, 10, 12 (400/depth)
    anharm_frontier = run_frontier_flip_audit(
        mu=Fraction(1, 1),
        g=Fraction(1, 1),
        E_center=Fraction(139235164, 100000000),
        m2_center=Fraction(30581365, 100000000),
        slope_dm2_dE=Fraction(16, 100),
        depth_configs=[
            (6, Fraction(6, 100), Fraction(8, 1000), 20, 20),
            (8, Fraction(15, 1000), Fraction(2, 1000), 20, 20),
            (10, Fraction(3, 1000), Fraction(4, 10000), 20, 20),
            (12, Fraction(5, 10000), Fraction(8, 100000), 20, 20),
        ],
    )

    # 1,000 frontier points for non-perturbative double well mu=-5, g=1 across K = 10, 12, 16, 18, 20
    dw_frontier = run_frontier_flip_audit(
        mu=Fraction(-5, 1),
        g=Fraction(1, 1),
        E_center=Fraction(-341014276, 100000000),
        m2_center=Fraction(202444913, 100000000),
        slope_dm2_dE=Fraction(12, 10),
        depth_configs=[
            (10, Fraction(1, 10), Fraction(5, 100), 20, 10),
            (12, Fraction(5, 100), Fraction(2, 100), 20, 10),
            (16, Fraction(1, 100), Fraction(5, 1000), 20, 10),
            (18, Fraction(5, 1000), Fraction(2, 1000), 20, 10),
            (20, Fraction(3, 1000), Fraction(1, 1000), 20, 10),
        ],
    )

    return {
        "oracle_class": MODULE_ORACLE_CLASS,
        "backend": "numpy_lapack_fp64" if HAS_NUMPY else "stdlib_jacobi_fp64",
        "condition_number_wall": wall,
        "anharmonic_g1_frontier": anharm_frontier,
        "double_well_mu-5_frontier": dw_frontier,
    }


if __name__ == "__main__":
    import json

    if "--quick" in sys.argv:
        res = run_condition_number_wall()
        print(json.dumps({
            "harmonic_E0_cliffs": res["harmonic_E0_cliffs"],
            "anharmonic_and_double_well_cliffs": res["anharmonic_and_double_well_cliffs"],
        }, indent=2))
    else:
        res = run_full_wilkinson_audit()
        print("WILKINSON_AUDIT_DONE", res["backend"],
              "anharm_pts=", res["anharmonic_g1_frontier"]["total_points"],
              "dw_pts=", res["double_well_mu-5_frontier"]["total_points"],
              "dw_raw_flips=", res["double_well_mu-5_frontier"]["total_raw_eigvalsh_flips"],
              "dw_reltol_flips=", res["double_well_mu-5_frontier"]["total_reltol_eigvalsh_flips"])
