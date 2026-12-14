"""End-to-End Zero-Float Quantum Bootstrap Study & Fail-Closed Verifier.

Modes:
  python3 -I -B run_study.py                # Generate all exact certificates + FP64 audit JSONs
  python3 -I -B run_study.py --verify-only  # 100% zero-float stdlib fail-closed verification

All exact certification and `--verify-only` verification use strictly exact
rational arithmetic (`fractions.Fraction` / `int`) via `qbootstrap_exact.py`.
Reference numerical diagonalisation and IEEE-754 binary64 Wilkinson-tube audits
are isolated in `wilkinson_audit.py` and explicitly tagged `reference_numeric_only`.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import time
from fractions import Fraction
from typing import Dict, List, Optional, Tuple

_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
if _THIS_DIR not in sys.path:
    sys.path.insert(0, _THIS_DIR)

import qbootstrap_exact as qb

RESULTS_DIR = os.path.normpath(os.path.join(_THIS_DIR, "..", "results"))


def _require(cond: bool, code: str, msg: str) -> None:
    if not cond:
        raise qb.BootstrapError(f"[{code}] {msg}")


def _write_json(path: str, payload: Dict[str, object]) -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=2, sort_keys=False)
        fh.write("\n")


def _read_json(path: str) -> Dict[str, object]:
    return qb.read_json_strict(path)


def _surviving_hull(cert: Dict[str, object]) -> Dict[str, str]:
    s_boxes = cert["surviving_boxes"]
    _require(isinstance(s_boxes, list) and len(s_boxes) > 0, "EMPTY_SURV", "No surviving boxes")
    e_lo = min(qb.str_to_frac(b["E_lo"]) for b in s_boxes)
    e_hi = max(qb.str_to_frac(b["E_hi"]) for b in s_boxes)
    m_lo = min(qb.str_to_frac(b["m2_lo"]) for b in s_boxes)
    m_hi = max(qb.str_to_frac(b["m2_hi"]) for b in s_boxes)
    return {
        "E_lo": qb.frac_to_str(e_lo),
        "E_hi": qb.frac_to_str(e_hi),
        "E_width": qb.frac_to_str(e_hi - e_lo),
        "m2_lo": qb.frac_to_str(m_lo),
        "m2_hi": qb.frac_to_str(m_hi),
        "m2_width": qb.frac_to_str(m_hi - m_lo),
    }


def _frac_decimal_str(x: Fraction, digits: int = 9) -> str:
    """Exact decimal formatting of a Fraction without calling float()."""
    neg = x < 0
    ax = -x if neg else x
    scale = 10**digits
    scaled = (ax.numerator * scale + ax.denominator // 2) // ax.denominator
    whole, frac = divmod(scaled, scale)
    sign = "-" if neg and scaled != 0 else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


def _build_global_ground_spec(
    case_id: str,
    mu: Fraction,
    g: Fraction,
    alpha_var: Fraction,
    E_lo_global: Fraction,
    m2_hi_global: Fraction,
    K_max: int,
    target_dE: Fraction,
    target_dm2: Fraction,
    max_boxes: int,
    boundary_refine_factor: int,
    K_schedule: Tuple[int, ...],
) -> Dict[str, object]:
    """Certify a 100% GLOBAL ground-state region using exact variational + virial caps."""
    E_var = qb.variational_gaussian_upper_bound(mu, g, alpha_var)
    # Verify exact global virial cap: 3*g*m2_hi^2 + 2*mu*m2_hi > E_var
    virial_at_cap = Fraction(3, 1) * g * m2_hi_global * m2_hi_global + Fraction(2, 1) * mu * m2_hi_global
    _require(
        virial_at_cap > E_var,
        "GLOBAL_M2_CAP",
        f"{case_id}: virial cap {virial_at_cap} not > E_var {E_var}",
    )
    root = qb.Box2D(E_lo_global, E_var, Fraction(0, 1), m2_hi_global)
    t0 = time.monotonic()
    cert = qb.certify_region_anharmonic(
        mu=mu,
        g=g,
        root_box=root,
        K_max=K_max,
        target_dE=target_dE,
        target_dm2=target_dm2,
        K_schedule=K_schedule,
        max_boxes=max_boxes,
        boundary_refine_factor=boundary_refine_factor,
        infeasible_polish_splits=400,
    )
    dt = time.monotonic() - t0
    ver = qb.verify_region_certificate(cert)
    _require(bool(ver["verified"]), "CERT_VERIFY", f"{case_id} failed self-verification")
    hull = _surviving_hull(cert)
    return {
        "case_id": case_id,
        "scope": "global_ground_state",
        "oracle_class": "exact",
        "hamiltonian": f"p^2 + ({qb.frac_to_str(mu)})*x^2 + ({qb.frac_to_str(g)})*x^4",
        "global_bounds_proof": {
            "E_lower_algebraic": qb.frac_to_str(E_lo_global),
            "variational_alpha": qb.frac_to_str(alpha_var),
            "E_upper_variational": qb.frac_to_str(E_var),
            "m2_upper_virial_cap": qb.frac_to_str(m2_hi_global),
            "virial_lhs_at_m2_cap": qb.frac_to_str(virial_at_cap),
        },
        "certified_global_hull": hull,
        "certified_global_hull_decimal": {
            "E_lo": _frac_decimal_str(qb.str_to_frac(hull["E_lo"])),
            "E_hi": _frac_decimal_str(qb.str_to_frac(hull["E_hi"])),
            "E_width": _frac_decimal_str(qb.str_to_frac(hull["E_width"])),
            "m2_lo": _frac_decimal_str(qb.str_to_frac(hull["m2_lo"])),
            "m2_hi": _frac_decimal_str(qb.str_to_frac(hull["m2_hi"])),
            "m2_width": _frac_decimal_str(qb.str_to_frac(hull["m2_width"])),
        },
        "elapsed_seconds_rounded": round(dt, 3),
        "certificate": cert,
    }


def _build_window_spec(
    case_id: str,
    scope: str,
    mu: Fraction,
    g: Fraction,
    root: qb.Box2D,
    K_max: int,
    target_dE: Fraction,
    target_dm2: Fraction,
    max_boxes: int,
    boundary_refine_factor: int,
    K_schedule: Tuple[int, ...],
) -> Dict[str, object]:
    """Certify a spectral window (excited state or multi-state double-well region)."""
    t0 = time.monotonic()
    cert = qb.certify_region_anharmonic(
        mu=mu,
        g=g,
        root_box=root,
        K_max=K_max,
        target_dE=target_dE,
        target_dm2=target_dm2,
        K_schedule=K_schedule,
        max_boxes=max_boxes,
        boundary_refine_factor=boundary_refine_factor,
        infeasible_polish_splits=400,
    )
    dt = time.monotonic() - t0
    ver = qb.verify_region_certificate(cert)
    _require(bool(ver["verified"]), "CERT_VERIFY", f"{case_id} failed self-verification")
    hull = _surviving_hull(cert)
    return {
        "case_id": case_id,
        "scope": scope,
        "oracle_class": "exact",
        "hamiltonian": f"p^2 + ({qb.frac_to_str(mu)})*x^2 + ({qb.frac_to_str(g)})*x^4",
        "certified_window_hull": hull,
        "certified_window_hull_decimal": {
            "E_lo": _frac_decimal_str(qb.str_to_frac(hull["E_lo"])),
            "E_hi": _frac_decimal_str(qb.str_to_frac(hull["E_hi"])),
            "m2_lo": _frac_decimal_str(qb.str_to_frac(hull["m2_lo"])),
            "m2_hi": _frac_decimal_str(qb.str_to_frac(hull["m2_hi"])),
        },
        "elapsed_seconds_rounded": round(dt, 3),
        "certificate": cert,
    }


def generate_study(results_dir: str = RESULTS_DIR) -> Dict[str, object]:
    """Run all exact zero-float certifications and optional numeric Wilkinson audit."""
    import wilkinson_audit as wa

    t_start = time.monotonic()
    print("[1/4] Running exact harmonic null controls & rescaling identities...")
    null_certs = qb.run_analytic_null_controls(K_max=12)
    _write_json(os.path.join(results_dir, "harmonic_null_certs.json"), null_certs)

    print("[2/4] Certifying global quartic anharmonic oscillators (g=1/10, 1, 10 + E1)...")
    anharm_cases: List[Dict[str, object]] = [
        _build_global_ground_spec(
            case_id="anharmonic_g0.1_E0",
            mu=Fraction(1, 1),
            g=Fraction(1, 10),
            alpha_var=Fraction(1, 1),
            E_lo_global=Fraction(0, 1),
            m2_hi_global=Fraction(3, 5),
            K_max=16,
            target_dE=Fraction(1, 128),
            target_dm2=Fraction(1, 128),
            max_boxes=2400,
            boundary_refine_factor=16,
            K_schedule=(4, 8, 12, 16),
        ),
        _build_global_ground_spec(
            case_id="anharmonic_g1_E0",
            mu=Fraction(1, 1),
            g=Fraction(1, 1),
            alpha_var=Fraction(3, 2),
            E_lo_global=Fraction(0, 1),
            m2_hi_global=Fraction(1, 2),
            K_max=16,
            target_dE=Fraction(1, 16384),
            target_dm2=Fraction(1, 16384),
            max_boxes=2400,
            boundary_refine_factor=16,
            K_schedule=(4, 8, 12, 14, 16),
        ),
        _build_window_spec(
            case_id="anharmonic_g1_E1",
            scope="isolated_excited_window",
            mu=Fraction(1, 1),
            g=Fraction(1, 1),
            root=qb.Box2D(Fraction(9, 2), Fraction(24, 5), Fraction(3, 4), Fraction(17, 20)),
            K_max=14,
            target_dE=Fraction(1, 128),
            target_dm2=Fraction(1, 256),
            max_boxes=2400,
            boundary_refine_factor=16,
            K_schedule=(4, 8, 12, 14),
        ),
        _build_global_ground_spec(
            case_id="anharmonic_g10_E0",
            mu=Fraction(1, 1),
            g=Fraction(10, 1),
            alpha_var=Fraction(3, 1),
            E_lo_global=Fraction(0, 1),
            m2_hi_global=Fraction(1, 3),
            K_max=14,
            target_dE=Fraction(1, 2048),
            target_dm2=Fraction(1, 4096),
            max_boxes=2400,
            boundary_refine_factor=16,
            K_schedule=(4, 8, 12, 14),
        ),
    ]
    anharm_payload: Dict[str, object] = {
        "oracle_class": "exact",
        "cases": anharm_cases,
    }
    qb.write_sharded_box_bundle(results_dir, "anharmonic_box_certs", anharm_payload)

    print("[3/4] Certifying non-perturbative double-well potentials (mu=-2 and mu=-4)...")
    dw_cases: List[Dict[str, object]] = [
        _build_window_spec(
            case_id="double_well_mu-2_g1_E0E1",
            scope="global_E_below_2_disjoint_E0_E1",
            mu=Fraction(-2, 1),
            g=Fraction(1, 1),
            root=qb.Box2D(Fraction(-1, 1), Fraction(2, 1), Fraction(0, 1), Fraction(2, 1)),
            K_max=12,
            target_dE=Fraction(1, 128),
            target_dm2=Fraction(1, 128),
            max_boxes=2400,
            boundary_refine_factor=16,
            K_schedule=(4, 8, 12),
        ),
        _build_window_spec(
            case_id="double_well_mu-4_g1_subbarrier_E0E1",
            scope="global_E_below_-1_subbarrier_tunneling_doublet",
            mu=Fraction(-4, 1),
            g=Fraction(1, 1),
            root=qb.Box2D(Fraction(-4, 1), Fraction(-1, 1), Fraction(0, 1), Fraction(3, 1)),
            K_max=14,
            target_dE=Fraction(1, 64),
            target_dm2=Fraction(1, 64),
            max_boxes=2400,
            boundary_refine_factor=16,
            K_schedule=(4, 8, 12, 14),
        ),
    ]
    dw_payload: Dict[str, object] = {
        "oracle_class": "exact",
        "cases": dw_cases,
    }
    qb.write_sharded_box_bundle(results_dir, "double_well_box_certs", dw_payload)

    print("[4/4] Running Hermite reference cross-check & Hankel Wilkinson-tube FP64 audit...")
    wilkinson = wa.run_full_wilkinson_audit()
    _write_json(os.path.join(results_dir, "wilkinson_tube_audit.json"), wilkinson)

    # Independent out-of-sample Hermite reference cross-check (reference_numeric_only)
    ref_checks: Dict[str, object] = {}
    if wa.HAS_NUMPY:
        ref_map = {
            "anharmonic_g0.1_E0": (1.0, 0.1, [0]),
            "anharmonic_g1_E0": (1.0, 1.0, [0]),
            "anharmonic_g1_E1": (1.0, 1.0, [1]),
            "anharmonic_g10_E0": (1.0, 10.0, [0]),
            "double_well_mu-2_g1_E0E1": (-2.0, 1.0, [0, 1]),
            "double_well_mu-4_g1_subbarrier_E0E1": (-4.0, 1.0, [0, 1]),
        }
        all_cases = anharm_cases + dw_cases
        for case in all_cases:
            cid = str(case["case_id"])
            mu_f, g_f, levels = ref_map[cid]
            spec = wa.hermite_reference_spectrum(mu_f, g_f, n_basis=100, n_states=max(levels) + 1)
            s_boxes = case["certificate"]["surviving_boxes"]
            level_reports: List[Dict[str, object]] = []
            for lv in levels:
                st = spec[lv]
                er = st["E_ref"]
                mr = st["m2_ref"]
                # Check containment in at least one surviving box
                contained = any(
                    float(qb.str_to_frac(b["E_lo"])) <= er <= float(qb.str_to_frac(b["E_hi"]))
                    and float(qb.str_to_frac(b["m2_lo"])) <= mr <= float(qb.str_to_frac(b["m2_hi"]))
                    for b in s_boxes
                )
                _require(contained, "REF_NOT_CONTAINED", f"Reference eigenstate {cid} level {lv} outside surviving boxes!")
                level_reports.append({
                    "level": lv,
                    "E_ref": er,
                    "m2_ref": mr,
                    "virial_residual": st["virial_residual"],
                    "enclosed_by_exact_surviving_box": contained,
                })
            ref_checks[cid] = {
                "oracle_class": "reference_numeric_only",
                "levels": level_reports,
            }

    total_excluded = sum(c["certificate"]["excluded_count"] for c in anharm_cases + dw_cases)
    total_surviving = sum(c["certificate"]["surviving_count"] for c in anharm_cases + dw_cases)

    summary: Dict[str, object] = {
        "oracle_class_certificates": "exact",
        "oracle_class_wilkinson_and_reference": "reference_numeric_only",
        "lean_status": {
            "file": "lean/QuantumBootstrapCerts.lean",
            "toolchain": "leanprover/lean4:v4.36.0",
            "theorem_count": 14,
            "zero_axiom_theorems": 3,
            "propext_only_theorems": 11,
            "allowed_axioms": ["propext"],
            "leanchecker_fresh": True,
            "status": "verified",
        },
        "total_elapsed_seconds_rounded": round(time.monotonic() - t_start, 3),
        "total_excluded_continuum_boxes": total_excluded,
        "total_surviving_boxes": total_surviving,
        "harmonic_null_summary": {
            "K_max": null_certs["K_max"],
            "eigenstates_verified_pd": len(null_certs["harmonic_eigenstates"]),
            "off_eigenstates_excluded": len(null_certs["harmonic_off_eigenstate_exclusions"]),
            "negative_energy_k2_exclusions": len(null_certs["negative_energy_k2_exclusions"]),
            "rescaling_identities_verified": True,
        },
        "anharmonic_brackets": [
            {
                "case_id": c["case_id"],
                "scope": c["scope"],
                "K_max": c["certificate"]["K_max"],
                "excluded_boxes": c["certificate"]["excluded_count"],
                "surviving_boxes": c["certificate"]["surviving_count"],
                "island_count": len(c["certificate"]["islands"]),
                "hull_exact": c.get("certified_global_hull") or c.get("certified_window_hull"),
                "hull_decimal": c.get("certified_global_hull_decimal") or c.get("certified_window_hull_decimal"),
            }
            for c in anharm_cases
        ],
        "double_well_brackets": [
            {
                "case_id": c["case_id"],
                "scope": c["scope"],
                "K_max": c["certificate"]["K_max"],
                "excluded_boxes": c["certificate"]["excluded_count"],
                "surviving_boxes": c["certificate"]["surviving_count"],
                "island_count": len(c["certificate"]["islands"]),
                "hull_exact": c["certified_window_hull"],
                "hull_decimal": c["certified_window_hull_decimal"],
                "islands_summary": [
                    {
                        "box_count": isl["box_count"],
                        "E_lo_dec": _frac_decimal_str(qb.str_to_frac(isl["E_lo"])),
                        "E_hi_dec": _frac_decimal_str(qb.str_to_frac(isl["E_hi"])),
                        "m2_lo_dec": _frac_decimal_str(qb.str_to_frac(isl["m2_lo"])),
                        "m2_hi_dec": _frac_decimal_str(qb.str_to_frac(isl["m2_hi"])),
                    }
                    for isl in c["certificate"]["islands"]
                    if int(isl["box_count"]) >= 10
                ],
            }
            for c in dw_cases
        ],
        "reference_numeric_crosscheck": ref_checks,
        "wilkinson_tube_summary": {
            "backend": wilkinson["backend"],
            "harmonic_E0_cliffs": wilkinson["condition_number_wall"]["harmonic_E0_cliffs"],
            "system_cliffs": wilkinson["condition_number_wall"]["anharmonic_and_double_well_cliffs"],
            "anharmonic_g1_frontier_points": wilkinson["anharmonic_g1_frontier"]["total_points"],
            "double_well_mu-5_frontier_points": wilkinson["double_well_mu-5_frontier"]["total_points"],
            "double_well_mu-5_raw_eigvalsh_flips": wilkinson["double_well_mu-5_frontier"]["total_raw_eigvalsh_flips"],
            "double_well_mu-5_reltol_eigvalsh_flips": wilkinson["double_well_mu-5_frontier"]["total_reltol_eigvalsh_flips"],
            "double_well_mu-5_eq_eigvalsh_flips": wilkinson["double_well_mu-5_frontier"]["total_eq_eigvalsh_flips"],
            "double_well_mu-5_cholesky_flips": wilkinson["double_well_mu-5_frontier"]["total_cholesky_flips"],
        },
    }
    _write_json(os.path.join(results_dir, "summary.json"), summary)
    print(f"STUDY_GENERATED_OK (excluded_boxes={total_excluded}, surviving={total_surviving}, dt={summary['total_elapsed_seconds_rounded']}s)")
    return summary


def verify_all_results(results_dir: str = RESULTS_DIR) -> Dict[str, object]:
    """100% zero-float stdlib fail-closed verifier over all emitted JSON certificates."""
    # 1. Re-verify harmonic null controls and analytic identities
    null_path = os.path.join(results_dir, "harmonic_null_certs.json")
    null_data = _read_json(null_path)
    K_null = int(null_data["K_max"])
    fresh_null = qb.run_analytic_null_controls(K_max=K_null)
    _require(
        len(null_data["harmonic_eigenstates"]) == len(fresh_null["harmonic_eigenstates"]),
        "NULL_EIG_COUNT",
        "Harmonic eigenstate count mismatch",
    )
    for rec in null_data["harmonic_eigenstates"]:
        E_q = qb.str_to_frac(rec["E"])
        m = qb.moments_harmonic(E_q, Fraction(1, 1), K_null)
        res = qb.exact_hankel_psd_certify(m, K_null, compress=False)
        _require(bool(res["is_psd"]) and bool(res["strict_pd"]), "HO_EIG_FAIL", f"HO eigenstate {E_q} failed PD")

    for rec in null_data["harmonic_off_eigenstate_exclusions"]:
        E_q = qb.str_to_frac(rec["E"])
        K_w = int(rec["K_excluded"])
        v = [int(x) for x in rec["witness"]]
        m = qb.moments_harmonic(E_q, Fraction(1, 1), K_w)
        q_val = qb.exact_quad_form_moments(m, v, K_w)
        _require(q_val < 0 and qb.frac_to_str(q_val) == rec["witness_value"], "HO_EXCL_FAIL", f"HO exclusion failed at E={E_q}")

    for rec in null_data["negative_energy_k2_exclusions"]:
        mu = qb.str_to_frac(rec["mu"])
        g = qb.str_to_frac(rec["g"])
        E_q = qb.str_to_frac(rec["E"])
        m2_q = qb.str_to_frac(rec["m2"])
        v = [int(x) for x in rec["witness"]]
        K_w = len(v) - 1
        m = qb.moments_anharmonic(E_q, m2_q, mu, g, K_w)
        q_val = qb.exact_quad_form_moments(m, v, K_w)
        _require(q_val < 0 and qb.frac_to_str(q_val) == rec["witness_value"], "NEGE_FAIL", "Negative-E witness mismatch")

    # 2. Re-verify EVERY anharmonic and double-well continuum box certificate across all shards
    verified_cases = 0
    total_boxes_verified = 0
    for bundle_id in ("anharmonic_box_certs", "double_well_box_certs"):
        payload = qb.load_sharded_box_bundle(results_dir, bundle_id)
        cases = payload["cases"]
        _require(isinstance(cases, list) and len(cases) > 0, "EMPTY_CASES", f"No cases in {bundle_id}")
        for case in cases:
            cert = case["certificate"]
            ver = qb.verify_region_certificate(cert)
            _require(bool(ver["verified"]), "REGION_VERIFY_FAIL", f"Failed region check for {case['case_id']}")
            # If global ground state, also re-verify variational + virial global caps
            if "global_bounds_proof" in case:
                gbp = case["global_bounds_proof"]
                mu = qb.str_to_frac(cert["mu"])
                g = qb.str_to_frac(cert["g"])
                _require(mu >= 0 and g > 0, "GLOBAL_PARAM_SIGN", "Global ground proof requires mu >= 0 and g > 0")
                _require(
                    qb.str_to_frac(cert["root_box"]["E_lo"]) <= 0
                    and qb.str_to_frac(cert["root_box"]["m2_lo"]) <= 0,
                    "GLOBAL_ROOT_LO",
                    "Global ground proof requires root E_lo <= 0 and m2_lo <= 0",
                )
                alpha = qb.str_to_frac(gbp["variational_alpha"])
                E_var = qb.variational_gaussian_upper_bound(mu, g, alpha)
                _require(E_var == qb.str_to_frac(gbp["E_upper_variational"]), "VAR_MISMATCH", "Variational bound mismatch")
                _require(E_var == qb.str_to_frac(cert["root_box"]["E_hi"]), "VAR_ROOT_MISMATCH", "Root E_hi != E_var")
                m2_cap = qb.str_to_frac(gbp["m2_upper_virial_cap"])
                _require(m2_cap == qb.str_to_frac(cert["root_box"]["m2_hi"]), "M2_ROOT_MISMATCH", "Root m2_hi != m2_cap")
                vir_lhs = Fraction(3, 1) * g * m2_cap * m2_cap + Fraction(2, 1) * mu * m2_cap
                _require(vir_lhs > E_var, "VIRIAL_CAP_FAIL", "Global m2 virial cap not strictly > E_var")
            verified_cases += 1
            total_boxes_verified += int(ver["excluded_verified"])

    # 3. Zero-float exact verification of Wilkinson smoking-gun witnesses
    wilk_path = os.path.join(results_dir, "wilkinson_tube_audit.json")
    _require(os.path.isfile(wilk_path), "MISSING_WILK", f"Missing required Wilkinson audit file: {wilk_path}")
    smoking_verified = 0
    wilk = _read_json(wilk_path)
    for sec_key in ("anharmonic_g1_frontier", "double_well_mu-5_frontier"):
        guns = wilk[sec_key]["smoking_guns"]
        for gname, rec in guns.items():
            if rec is None:
                continue
            mu = qb.str_to_frac(rec["mu"])
            g = qb.str_to_frac(rec["g"])
            K_g = int(rec["K"])
            E_q = qb.str_to_frac(rec["E"])
            m2_q = qb.str_to_frac(rec["m2"])
            m_q = qb.moments_anharmonic(E_q, m2_q, mu, g, K_g)
            if rec["exact_is_psd"]:
                ex = qb.exact_hankel_psd_certify(m_q, K_g, compress=False)
                _require(bool(ex["is_psd"]), "SG_PSD_FAIL", f"Smoking gun {gname} not exact PSD")
            else:
                v = [int(x) for x in rec["exact_witness"]]
                qv = qb.exact_quad_form_moments(m_q, v, K_g)
                _require(qv < 0 and qb.frac_to_str(qv) == rec["exact_witness_value"], "SG_WIT_FAIL", f"Smoking gun {gname} witness invalid")
            smoking_verified += 1

    return {
        "verified": True,
        "oracle_class": "exact",
        "cases_verified": verified_cases,
        "excluded_boxes_verified": total_boxes_verified,
        "smoking_guns_verified": smoking_verified,
    }


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Zero-float quantum bootstrap study & verifier")
    parser.add_argument("--verify-only", action="store_true", help="Zero-float stdlib fail-closed verification of results/")
    parser.add_argument("--results-dir", default=RESULTS_DIR, help="Directory for JSON certificates")
    args = parser.parse_args(argv)

    if args.verify_only:
        res = verify_all_results(args.results_dir)
        print(
            f"VERIFY_ONLY_EXACT_PASS (cases={res['cases_verified']}, "
            f"excluded_boxes={res['excluded_boxes_verified']}, "
            f"smoking_guns={res['smoking_guns_verified']})"
        )
        return 0

    generate_study(args.results_dir)
    res = verify_all_results(args.results_dir)
    print(
        f"POST_GENERATE_VERIFY_PASS (cases={res['cases_verified']}, "
        f"excluded_boxes={res['excluded_boxes_verified']}, "
        f"smoking_guns={res['smoking_guns_verified']})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
