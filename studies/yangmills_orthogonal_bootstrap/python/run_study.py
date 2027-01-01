"""Zero-float standalone verifier for the Yang-Mills & Orthogonal Bootstrap study.

Verifies every committed exact certificate and exact sample in results/ using
ONLY stdlib + ym_ortho_exact (zero floats, zero NumPy/SciPy, zero bare asserts):
  1. 1D exact congruence invariance across 5 bases (mono, herm_dyadic, herm_isqrt,
     cheb, leg) and global-LCM vs graded-diagonal Bareiss on all committed samples.
  2. 1D exact Bareiss bit-width counts (global-LCM vs graded-diagonal) across
     K in {6..20} on quartic_g1 and double_well_mu-5.
  3. 1D exact unconditional brackets: quartic_g1 E_0 (KMS-SDP dual + Hermite RR),
     double_well_mu-5 E_0 (KMS-SDP dual + even Hermite RR), E_1 upper bound (odd
     Hermite RR), and K=20/K=22 tunneling gap & E_1 island witnesses.
  4. 2D Yang-Mills exact unconditional brackets (massive m=1,g=1 AND pure
     massless m=0,g=1 with exact Borwein-Wolkowicz diagonal facial reduction):
     all 10/10 D4 Weyl blocks verified via exact triangular congruence + exact
     rational LDL^T + exact dual equality + exact 2D dyadic Hermite RR upper bound.
  5. 2D D4 position-moment exact congruence invariance (monomial vs 2D tensor
     Hermite & Chebyshev) on all committed 2D exact samples.
"""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import ym_ortho_exact as yme


def verify_1d_samples(results_dir):
    data = json.loads((results_dir / "ortho_1d_cliff_audit.json").read_text(encoding="utf-8"))
    samples = data["exact_verify_samples"]
    if len(samples) != 67:
        raise ValueError("1D exact sample count mismatch")
    basis_cache = {}
    checked = 0
    for s in samples:
        mu = yme.str_to_frac(s["mu"])
        g = yme.str_to_frac(s["g"])
        K = int(s["K"])
        E = yme.str_to_frac(s["E"])
        m2 = yme.str_to_frac(s["m2"])
        alpha = yme.str_to_frac(s["herm_alpha"])
        R_ch = yme.str_to_frac(s["cheb_R"])
        R_le = yme.str_to_frac(s["leg_R"])
        expected = bool(s["exact_pd"])

        key = (K, alpha, R_ch, R_le)
        if key not in basis_cache:
            basis_cache[key] = {
                "herm_dyadic": yme.hermite_basis(K, alpha, "dyadic"),
                "herm_isqrt": yme.hermite_basis(K, alpha, "isqrt"),
                "cheb": yme.chebyshev_basis(K, R_ch),
                "leg": yme.legendre_basis(K, R_le),
            }
        m = yme.moments_anharmonic(E, m2, mu, g, K)
        H = yme.build_hankel_full(m, K)
        evH, odH = yme.split_even_odd(H)
        ex_glob = yme.exact_bareiss_pd(evH)[0] and yme.exact_bareiss_pd(odH)[0]
        ex_grad = yme.graded_diag_bareiss_pd(evH)[0] and yme.graded_diag_bareiss_pd(odH)[0]
        if ex_glob != expected or ex_grad != expected:
            raise ValueError(f"1D monomial exact PD mismatch at sample {checked}: {s}")
        for bname, C in basis_cache[key].items():
            M = yme.mat_congruence_q(C, H)
            evM, odM = yme.split_even_odd(M)
            ex_b = yme.graded_diag_bareiss_pd(evM)[0] and yme.graded_diag_bareiss_pd(odM)[0]
            if ex_b != expected:
                raise ValueError(f"1D congruence invariance mismatch for {bname} at sample {checked}")
        checked += 1
    return checked


def verify_1d_bareiss_bits(results_dir):
    data = json.loads((results_dir / "bareiss_1d_benchmarks.json").read_text(encoding="utf-8"))
    pts = {p["system"]: p for p in data["ground_state_points"]}
    if set(pts) != {"quartic_g1", "double_well_mu-5"} or len(data["ground_state_points"]) != 2 or len(data["rows"]) != 96:
        raise ValueError("1D benchmark point or row count mismatch")
    checked = 0
    for row in data["rows"]:
        p = pts[row["system"]]
        mu = yme.str_to_frac(p["mu"])
        g = yme.str_to_frac(p["g"])
        E = yme.str_to_frac(p["E"])
        m2 = yme.str_to_frac(p["m2"])
        alpha = yme.str_to_frac(p["herm_alpha"])
        R = yme.str_to_frac(p["cheb_R"])
        K = int(row["K"])
        b = row["basis"]
        m = yme.moments_anharmonic(E, m2, mu, g, K)
        H = yme.build_hankel_full(m, K)
        if b == "mono":
            M = H
        elif b == "herm_none":
            M = yme.mat_congruence_q(yme.hermite_basis(K, alpha, "none"), H)
        elif b == "herm_dyadic":
            M = yme.mat_congruence_q(yme.hermite_basis(K, alpha, "dyadic"), H)
        elif b == "herm_isqrt":
            M = yme.mat_congruence_q(yme.hermite_basis(K, alpha, "isqrt"), H)
        elif b == "cheb":
            M = yme.mat_congruence_q(yme.chebyshev_basis(K, R), H)
        elif b == "leg":
            M = yme.mat_congruence_q(yme.legendre_basis(K, R), H)
        else:
            raise ValueError(f"Unknown basis in benchmark table: {b}")
        ev, od = yme.split_even_odd(M)
        ok_g, lbits, eb_g, pb_g = yme.exact_bareiss_pd(ev)
        ok_go, _, _, pb_go = yme.exact_bareiss_pd(od)
        ok_d, dbits, eb_d, pb_d = yme.graded_diag_bareiss_pd(ev)
        ok_do, _, _, pb_do = yme.graded_diag_bareiss_pd(od)
        if not (ok_g and ok_go and ok_d and ok_do):
            raise ValueError(f"Ground state not PD in benchmark row {row}")
        if (
            lbits != int(row["global_lcm_bits_even"])
            or eb_g != int(row["global_entry_bits_even"])
            or pb_g != int(row["global_max_piv_bits_even"])
            or pb_go != int(row["global_max_piv_bits_odd"])
            or dbits != int(row["graded_diag_bits_even"])
            or eb_d != int(row["graded_entry_bits_even"])
            or pb_d != int(row["graded_max_piv_bits_even"])
            or pb_do != int(row["graded_max_piv_bits_odd"])
        ):
            raise ValueError(f"Bit-width mismatch in benchmark row {row['system']} K={K} {b}")
        checked += 1
    return checked


def require_parameters(cert, coefficient, value, label, *, dim=None, parity=None):
    """Bind the certificate to the stated Hamiltonian and observable before checking its proof."""
    if (yme.str_to_frac(cert[coefficient]) != Fraction(value)
            or yme.str_to_frac(cert["g"]) != Fraction(1)
            or (dim is not None and cert["dim"] != dim)
            or (parity is not None and cert["parity"] != parity)):
        raise ValueError(f"{label}: certificate parameter mismatch")


def verify_1d_brackets(results_dir):
    data = json.loads((results_dir / "brackets_1d_certs.json").read_text(encoding="utf-8"))
    # quartic_g1
    q = data["quartic_g1"]
    require_parameters(q["unconditional_kms_dual_cert"], "mu", 1, "quartic dual", dim=1)
    require_parameters(q["unconditional_hermite_rr_cert"], "mu", 1, "quartic E0 RR", parity=0)
    q_lo, _, q_nblks = yme.verify_kms_dual_cert(q["unconditional_kms_dual_cert"])
    q_hi = yme.verify_1d_hermite_rr_cert(q["unconditional_hermite_rr_cert"])
    if not (q_lo < q_hi):
        raise ValueError("quartic_g1 E_lo >= E_hi")
    if yme.frac_to_dec_str(q_lo, 12, "floor") != q["unconditional_kms_dual_cert"]["E_lo_dec12"]:
        raise ValueError("quartic_g1 E_lo_dec12 mismatch")
    if yme.frac_to_dec_str(q_hi, 12, "ceil") != q["unconditional_hermite_rr_cert"]["E_hi_dec12"]:
        raise ValueError("quartic_g1 E_hi_dec12 mismatch")
    if yme.frac_to_dec_str(q_hi - q_lo, 12, "ceil") != q["bracket_width_dec12"]:
        raise ValueError("quartic_g1 bracket width mismatch")

    # double_well_mu-5
    dw = data["double_well_mu-5"]
    require_parameters(dw["unconditional_E0_kms_dual_cert"], "mu", -5, "double-well dual", dim=1)
    require_parameters(dw["unconditional_E0_hermite_rr_cert"], "mu", -5, "double-well E0 RR", parity=0)
    require_parameters(dw["unconditional_E1_hermite_rr_cert"], "mu", -5, "double-well E1 RR", parity=1)
    dw_e0_lo, _, dw_nblks = yme.verify_kms_dual_cert(dw["unconditional_E0_kms_dual_cert"])
    dw_e0_hi = yme.verify_1d_hermite_rr_cert(dw["unconditional_E0_hermite_rr_cert"])
    dw_e1_hi = yme.verify_1d_hermite_rr_cert(dw["unconditional_E1_hermite_rr_cert"])
    if not (dw_e0_lo < dw_e0_hi < dw_e1_hi):
        raise ValueError("double_well_mu-5 ordering E0_lo < E0_hi < E1_hi failed")
    if yme.frac_to_dec_str(dw_e0_lo, 12, "floor") != dw["unconditional_E0_kms_dual_cert"]["E_lo_dec12"]:
        raise ValueError("double_well_mu-5 E0 E_lo_dec12 mismatch")
    if yme.frac_to_dec_str(dw_e0_hi, 12, "ceil") != dw["unconditional_E0_hermite_rr_cert"]["E_hi_dec12"]:
        raise ValueError("double_well_mu-5 E0 E_hi_dec12 mismatch")
    if yme.frac_to_dec_str(dw_e1_hi, 12, "ceil") != dw["unconditional_E1_hermite_rr_cert"]["E_hi_dec12"]:
        raise ValueError("double_well_mu-5 E1 E_hi_dec12 mismatch")
    if yme.frac_to_dec_str(dw_e0_hi - dw_e0_lo, 12, "ceil") != dw["E0_bracket_width_dec12"]:
        raise ValueError("double_well_mu-5 E0 bracket width mismatch")

    # Verify K=22 E1 island feasible witnesses + K=20 tunneling gap infeasible witnesses
    isl = dw["tunneling_K22_E1_island"]
    K_isl = int(isl["K"])
    if K_isl != 22 or len(isl["feasible_witnesses"]) != 6 or len(isl["gap_ridge_infeasible_witnesses"]) != 14:
        raise ValueError("Double-well witness count mismatch or K mismatch")
    C_he = yme.hermite_basis(K_isl, Fraction(1, 1), "dyadic")
    for w in isl["feasible_witnesses"]:
        E = yme.str_to_frac(w["E"])
        m2 = yme.str_to_frac(w["m2"])
        m = yme.moments_anharmonic(E, m2, Fraction(-5, 1), Fraction(1, 1), K_isl)
        H = yme.build_hankel_full(m, K_isl)
        evH, odH = yme.split_even_odd(H)
        if not (yme.graded_diag_bareiss_pd(evH)[0] and yme.graded_diag_bareiss_pd(odH)[0]):
            raise ValueError(f"E1 feasible witness failed exact Bareiss: {w}")
        M = yme.mat_congruence_q(C_he, H)
        evM, odM = yme.split_even_odd(M)
        if not (yme.graded_diag_bareiss_pd(evM)[0] and yme.graded_diag_bareiss_pd(odM)[0]):
            raise ValueError(f"E1 feasible witness failed Hermite congruence: {w}")

    for gw in isl["gap_ridge_infeasible_witnesses"]:
        E = yme.str_to_frac(gw["E"])
        m2 = yme.str_to_frac(gw["m2"])
        Kg = int(gw["K"])
        if Kg != 20:
            raise ValueError("Double-well gap witness K mismatch")
        m = yme.moments_anharmonic(E, m2, Fraction(-5, 1), Fraction(1, 1), Kg)
        H = yme.build_hankel_full(m, Kg)
        evH, odH = yme.split_even_odd(H)
        ok = yme.graded_diag_bareiss_pd(evH)[0] and yme.graded_diag_bareiss_pd(odH)[0]
        if ok:
            raise ValueError(f"Tunneling gap witness unexpectedly PD: {gw}")

    E1_isl_lo = yme.str_to_frac(isl["E1_island_lo"])
    dE_lo = E1_isl_lo - dw_e0_hi
    dE_hi = dw_e1_hi - dw_e0_lo
    if dE_lo != yme.str_to_frac(isl["DeltaE_bracket_lo"]) or dE_hi != yme.str_to_frac(isl["DeltaE_bracket_hi"]):
        raise ValueError("Double-well DeltaE bracket arithmetic mismatch")
    if not (Fraction(0, 1) < dE_lo < dE_hi):
        raise ValueError("Double-well DeltaE bracket ordering failed")
    if yme.frac_to_dec_str(E1_isl_lo, 12, "floor") != isl["E1_island_lo_dec12"]:
        raise ValueError("Double-well E1_island_lo_dec12 mismatch")
    if yme.frac_to_dec_str(yme.str_to_frac(isl["E1_island_hi"]), 12, "ceil") != isl["E1_island_hi_dec12"]:
        raise ValueError("Double-well E1_island_hi_dec12 mismatch")
    if yme.frac_to_dec_str(dE_lo, 12, "floor") != isl["DeltaE_bracket_lo_dec12"]:
        raise ValueError("Double-well DeltaE_bracket_lo_dec12 mismatch")
    if yme.frac_to_dec_str(dE_hi, 12, "ceil") != isl["DeltaE_bracket_hi_dec12"]:
        raise ValueError("Double-well DeltaE_bracket_hi_dec12 mismatch")

    return {
        "quartic_g1_E0": (yme.frac_to_dec_str(q_lo, 12, "floor"), yme.frac_to_dec_str(q_hi, 12, "ceil"), q_nblks),
        "dw_E0": (yme.frac_to_dec_str(dw_e0_lo, 12, "floor"), yme.frac_to_dec_str(dw_e0_hi, 12, "ceil"), dw_nblks),
        "dw_DeltaE": (yme.frac_to_dec_str(dE_lo, 12, "floor"), yme.frac_to_dec_str(dE_hi, 12, "ceil")),
    }


def verify_2d_ym_certs(results_dir):
    data = json.loads((results_dir / "ym_2d_certs.json").read_text(encoding="utf-8"))
    out = {}
    for label in ("massive_YM_m1_g1", "pure_YM_m0_g1"):
        entry = data[label]
        expected_m2 = 1 if label == "massive_YM_m1_g1" else 0
        if len(entry["unconditional_dual_certs"]) != (2 if expected_m2 else 1):
            raise ValueError(f"{label}: dual certificate count mismatch")
        require_parameters(entry["unconditional_2d_hermite_rr_cert"], "m2", expected_m2, label + " RR")
        for cert in entry["unconditional_dual_certs"]:
            require_parameters(cert, "m2", expected_m2, label + " dual", dim=2)
        best_lo = None
        total_blocks = 0
        for dcert in entry["unconditional_dual_certs"]:
            E_lo, _, nblks = yme.verify_kms_dual_cert(dcert)
            if yme.frac_to_dec_str(E_lo, 12, "floor") != dcert["E_lo_dec12"]:
                raise ValueError(f"2D YM {label}: E_lo_dec12 mismatch")
            total_blocks += nblks
            if best_lo is None or E_lo > best_lo:
                best_lo = E_lo
        E_hi = yme.verify_2d_hermite_rr_cert(entry["unconditional_2d_hermite_rr_cert"])
        if not (best_lo < E_hi):
            raise ValueError(f"2D YM {label}: E_lo >= E_hi")
        if yme.frac_to_dec_str(best_lo, 12, "floor") != entry["best_E_lo_dec12"]:
            raise ValueError(f"2D YM {label}: best_E_lo_dec12 mismatch")
        if yme.frac_to_dec_str(E_hi, 12, "ceil") != entry["best_E_hi_dec12"]:
            raise ValueError(f"2D YM {label}: best_E_hi_dec12 mismatch")
        if yme.frac_to_dec_str(E_hi, 12, "ceil") != entry["unconditional_2d_hermite_rr_cert"]["E_hi_dec12"]:
            raise ValueError(f"2D YM {label}: E_hi_dec12 mismatch")
        if yme.frac_to_dec_str(E_hi - best_lo, 12, "ceil") != entry["bracket_width_dec12"]:
            raise ValueError(f"2D YM {label}: bracket_width_dec12 mismatch")
        out[label] = (
            yme.frac_to_dec_str(best_lo, 12, "floor"),
            yme.frac_to_dec_str(E_hi, 12, "ceil"),
            len(entry["unconditional_dual_certs"]),
            total_blocks,
        )
    return out


def verify_2d_position_samples(results_dir):
    data = json.loads((results_dir / "ym_2d_fp64_audit.json").read_text(encoding="utf-8"))
    samples = data["position_moment_audit"]["exact_verify_samples"]
    if len(samples) != 9:
        raise ValueError("2D exact sample count mismatch")
    checked = 0
    for s in samples:
        D = int(s["D"])
        n = int(s["size"])
        h_scale = yme.str_to_frac(s["herm_scale"])
        c_scale = yme.str_to_frac(s["cheb_scale"])
        expected = bool(s["exact_pd"])
        H = yme._unpack_sym_upper(n, s["H_upper"])
        ex_m = yme.exact_ldlt_strict_pd(H)[0]
        _, C_he = yme.build_2d_d4_position_congruence(D, "herm_dyadic", h_scale)
        _, C_ch = yme.build_2d_d4_position_congruence(D, "cheb", c_scale)
        ex_h = yme.exact_ldlt_strict_pd(yme.mat_congruence_q(C_he, H))[0]
        ex_c = yme.exact_ldlt_strict_pd(yme.mat_congruence_q(C_ch, H))[0]
        if not (ex_m == ex_h == ex_c == expected):
            raise ValueError(f"2D congruence invariance mismatch at sample {checked}: {s['system']} D={D}")
        checked += 1
    return checked


def verify_all(results_dir):
    results_dir = Path(results_dir)
    n1d = verify_1d_samples(results_dir)
    nbits = verify_1d_bareiss_bits(results_dir)
    b1d = verify_1d_brackets(results_dir)
    b2d = verify_2d_ym_certs(results_dir)
    n2d = verify_2d_position_samples(results_dir)
    print(
        f"YM_ORTHO_EXACT_VERIFY_OK "
        f"(samples_1d={n1d}, bareiss_rows={nbits}, samples_2d={n2d}, "
        f"quartic_E0=[{b1d['quartic_g1_E0'][0]},{b1d['quartic_g1_E0'][1]}], "
        f"dw_E0=[{b1d['dw_E0'][0]},{b1d['dw_E0'][1]}], "
        f"dw_dE_hi={b1d['dw_DeltaE'][1]} (heuristic_lo={b1d['dw_DeltaE'][0]}), "
        f"ym_massive=[{b2d['massive_YM_m1_g1'][0]},{b2d['massive_YM_m1_g1'][1]}], "
        f"ym_pure=[{b2d['pure_YM_m0_g1'][0]},{b2d['pure_YM_m0_g1'][1]}])"
    )


def main():
    parser = argparse.ArgumentParser(description="Zero-float exact verifier for Yang-Mills & Orthogonal Bootstrap")
    parser.add_argument("--verify-only", action="store_true", help="Run zero-float verification of results/")
    parser.add_argument(
        "--results-dir",
        type=Path,
        default=SCRIPT_DIR.parent / "results",
        help="Path to results/ directory",
    )
    args = parser.parse_args()
    if not args.verify_only:
        raise SystemExit("Pass --verify-only to run zero-float verification (use fp64_cliff_audit.py to regenerate)")
    verify_all(args.results_dir)


if __name__ == "__main__":
    main()
