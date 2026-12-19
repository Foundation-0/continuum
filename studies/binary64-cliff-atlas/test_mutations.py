#!/usr/bin/env python3
"""
Semantic & Certificate-Tamper Mutation Test Suite (34/34 Mutants).

Verifies that BOTH the zero-float Python verifier (`cliff_atlas.py`) and the
compiled pure ISO C11 verifier reject every tampered certificate — even when
the SHA-256 footer is validly recomputed over the mutated body — as well as
framing, encoding, and digest violations.

Zero bare `assert` statements so results are invariant under `-I -B`,
`-I -O -B`, and `-I -B -W error`.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
import subprocess
import sys
import tempfile


def resign_cert(body_lines: list[str]) -> bytes:
    body = ("\n".join(body_lines) + "\n").encode("ascii")
    digest = hashlib.sha256(body).hexdigest()
    return body + f"SHA256 {digest}\n".encode("ascii")


def find_case_span(body_lines: list[str], case_id: str) -> tuple[int, int]:
    start = -1
    for i, line in enumerate(body_lines):
        if line.startswith(f"CASE {case_id} "):
            start = i
            break
    if start < 0:
        raise RuntimeError(f"Case {case_id} not found in certificate")
    for j in range(start + 1, len(body_lines)):
        if body_lines[j] == "END_CASE":
            return start, j
    raise RuntimeError(f"END_CASE not found for {case_id}")


def replace_in_case(body_lines: list[str], case_id: str, prefix: str, new_line: str, occurrence: int = 0) -> list[str]:
    out = list(body_lines)
    s, e = find_case_span(out, case_id)
    seen = 0
    for i in range(s, e + 1):
        if out[i].startswith(prefix):
            if seen == occurrence:
                out[i] = new_line
                return out
            seen += 1
    raise RuntimeError(f"Prefix {prefix!r} (occ {occurrence}) not found in {case_id}")


def build_mutants(raw_bytes: bytes) -> list[tuple[str, bytes]]:
    text = raw_bytes.decode("ascii")
    all_lines = text.split("\n")[:-1]
    body = all_lines[:-1]
    footer = all_lines[-1]

    mutants: list[tuple[str, bytes]] = []

    # 1. Bad SHA-256 hex digest (1 flipped char, not resigned)
    bad_hex = ("0" if footer[-1] != "0" else "1")
    mutants.append(("M01_bad_sha256_footer", ("\n".join(body + [footer[:-1] + bad_hex]) + "\n").encode("ascii")))

    # 2. Missing SHA-256 footer
    mutants.append(("M02_truncated_footer", ("\n".join(body) + "\n").encode("ascii")))

    # 3. CRLF line endings
    mutants.append(("M03_crlf_line_endings", raw_bytes.replace(b"\n", b"\r\n")))

    # 4. Missing trailing LF
    mutants.append(("M04_missing_trailing_lf", raw_bytes[:-1]))

    # 5. Trailing garbage after last END_CASE (resigned)
    mutants.append(("M05_trailing_garbage", resign_cert(body + ["EXTRA_LINE 1"])))

    # 6. Duplicate case ID (resigned)
    m6 = replace_in_case(
        body,
        "A02_dc_ieee30_mmatrix",
        "CASE A02_dc_ieee30_mmatrix ",
        "CASE A01_dc_ieee14_mmatrix A_POWER_GRID DC_MMATRIX_SPANNING SAFE_SPD 1",
    )
    mutants.append(("M06_duplicate_case_id", resign_cert(m6)))

    # 7. Wrong CASE_COUNT (resigned)
    m7 = list(body)
    m7[1] = "CASE_COUNT 155"
    mutants.append(("M07_wrong_case_count", resign_cert(m7)))

    # 8. DC M-matrix negative edge weight (resigned)
    m8 = replace_in_case(body, "A01_dc_ieee14_mmatrix", "DC_EDGE 0 1 ", "DC_EDGE 0 1 -17")
    mutants.append(("M08_dc_negative_edge_weight", resign_cert(m8)))

    # 9. DC spanning tree cycle (resigned)
    m9 = replace_in_case(
        body,
        "A01_dc_ieee14_mmatrix",
        "DC_PARENTS ",
        "DC_PARENTS 0 2 1 1 0 4 3 6 3 8 5 5 5 8",
    )
    mutants.append(("M09_dc_cycle_in_parents", resign_cert(m9)))

    # 10. DC parent points to non-adjacent bus (resigned)
    m10 = replace_in_case(
        body,
        "A01_dc_ieee14_mmatrix",
        "DC_PARENTS ",
        "DC_PARENTS 0 13 1 1 0 4 3 6 3 8 5 5 5 8",
    )
    mutants.append(("M10_dc_missing_parent_edge", resign_cert(m10)))

    # 11. Non-binary64 matrix entry with bin64_exact=1 (resigned)
    m11 = replace_in_case(body, "C01_triple_false_spd_19_1024", "R 19 0 1024", "R 19/3 0 1024")
    mutants.append(("M11_non_binary64_matrix_entry", resign_cert(m11)))

    # 12. Asymmetric dense matrix (resigned)
    m12 = replace_in_case(body, "C01_triple_false_spd_19_1024", "R 19 0 1024", "R 19 1 1024")
    mutants.append(("M12_asymmetric_dense_matrix", resign_cert(m12)))

    # 13. Zero negative witness vector (resigned)
    m13 = replace_in_case(body, "A04_kuramoto_ieee14_uniform_cliff", "WITNESS ", "WITNESS 0 0 0 0 0 0 0 0 0 0 0 0 0")
    mutants.append(("M13_zero_witness_vector", resign_cert(m13)))

    # 14. Positive witness vector v^T A v > 0 (resigned)
    m14 = replace_in_case(body, "C01_triple_false_spd_19_1024", "WITNESS ", "WITNESS 1 0 0")
    mutants.append(("M14_positive_witness_vector", resign_cert(m14)))

    # 15. LDL^T tampered diagonal pivot in SPD case (resigned)
    m15 = replace_in_case(body, "C04_triple_false_alarm_spd_3_1024", "B1 ", "B1 1", occurrence=0)
    mutants.append(("M15_ldlt_tampered_pivot", resign_cert(m15)))

    # 16. LDL^T non-unit L diagonal (resigned)
    m16 = replace_in_case(body, "C04_triple_false_alarm_spd_3_1024", "L ", "L 2 0 0", occurrence=0)
    mutants.append(("M16_ldlt_non_unit_L_diag", resign_cert(m16)))

    # 17. LDL^T upper-triangular leak in L (resigned)
    m17 = replace_in_case(body, "C04_triple_false_alarm_spd_3_1024", "L ", "L 1 1 0", occurrence=0)
    mutants.append(("M17_ldlt_upper_leak", resign_cert(m17)))

    # 18. LDL^T invalid duplicate permutation (resigned)
    m18 = replace_in_case(body, "C04_triple_false_alarm_spd_3_1024", "LDLT_PERM ", "LDLT_PERM 0 0 1")
    mutants.append(("M18_ldlt_invalid_perm", resign_cert(m18)))

    # 19. LDL^T 2x2 Bunch-Kaufman B2 block with det > 0 forgery (resigned)
    m19 = replace_in_case(body, "C09_kkt_5x5_b2_pivot_inertia_flip", "B2 ", "B2 1 0 1")
    mutants.append(("M19_ldlt_b2_pos_det_forgery", resign_cert(m19)))

    # 20. CHARPOLY middle coefficient tampered (trace & det unchanged; caught by full Faddeev-LeVerrier!)
    s20, e20 = find_case_span(body, "C01_triple_false_spd_19_1024")
    cp_line = [body[i] for i in range(s20, e20) if body[i].startswith("CHARPOLY ")][0]
    cp_toks = cp_line.split()
    cp_toks[3] = str(int(cp_toks[3]) + 1)  # coeff of x^1 (trace is x^2, det is x^0)
    m20 = replace_in_case(body, "C01_triple_false_spd_19_1024", "CHARPOLY ", " ".join(cp_toks))
    mutants.append(("M20_charpoly_middle_coeff_forgery", resign_cert(m20)))

    # 21. STURM_INERTIA claimed SPD on indefinite matrix (resigned)
    m21 = replace_in_case(body, "C01_triple_false_spd_19_1024", "STURM_INERTIA ", "STURM_INERTIA 3 0 0")
    mutants.append(("M21_sturm_inertia_forgery", resign_cert(m21)))

    # 22. KKT verdict inertia mismatch (resigned)
    m22 = replace_in_case(
        body,
        "C08_kkt_4x4_saddle_inertia_flip",
        "CASE C08_kkt_4x4_saddle_inertia_flip ",
        "CASE C08_kkt_4x4_saddle_inertia_flip C_LAPACK_SPECTRAL SYM_KKT_INERTIA INERTIA_3_0_1 1",
    )
    mutants.append(("M22_kkt_verdict_mismatch", resign_cert(m22)))

    # 23. KKT nullspace witness violates B*v == 0 (resigned)
    m23 = replace_in_case(body, "C08_kkt_4x4_saddle_inertia_flip", "NULL_WITNESS ", "NULL_WITNESS -1024 0 19 0")
    mutants.append(("M23_kkt_null_witness_violates_Bv", resign_cert(m23)))

    # 24. Linear solve tampered solution vector A*x != b (resigned)
    m24 = replace_in_case(body, "C10_dgesv_linear_solve_sign_flip", "SOL ", "SOL 0 0 -1")
    mutants.append(("M24_linear_solve_wrong_sol", resign_cert(m24)))

    # 25. Linear solve tampered target sign (resigned)
    m25 = replace_in_case(body, "C10_dgesv_linear_solve_sign_flip", "TARGET_SIGN ", "TARGET_SIGN 2 1")
    mutants.append(("M25_linear_solve_wrong_sign", resign_cert(m25)))

    # 26. Krawczyk inflated radius breaks contraction kappa < 1 (resigned)
    m26 = replace_in_case(body, "A10_acpf_2bus_upper_stable_krawczyk", "KW_RAD ", "KW_RAD 1 1")
    mutants.append(("M26_krawczyk_contraction_break", resign_cert(m26)))

    # 27. Krawczyk flipped expected Jacobian determinant sign (resigned)
    m27 = replace_in_case(body, "A10_acpf_2bus_upper_stable_krawczyk", "KW_DIM ", "KW_DIM 2 -1")
    m27 = replace_in_case(
        m27,
        "A10_acpf_2bus_upper_stable_krawczyk",
        "CASE A10_acpf_2bus_upper_stable_krawczyk ",
        "CASE A10_acpf_2bus_upper_stable_krawczyk A_POWER_GRID ACPF_KRAWCZYK UNSAFE_UNSTABLE_BRANCH 1",
    )
    mutants.append(("M27_krawczyk_wrong_det_sign", resign_cert(m27)))

    # 28. Krawczyk shifted center escapes self-mapping box (resigned)
    m28 = replace_in_case(body, "A10_acpf_2bus_upper_stable_krawczyk", "KW_XC ", "KW_XC -1/4 1")
    mutants.append(("M28_krawczyk_center_escapes_box", resign_cert(m28)))

    # 29. Past-nose discriminant >= 0 forgery (Q_L lowered below nose, resigned)
    m29 = replace_in_case(body, "A11_acpf_2bus_past_nose_phantom", "NOSE_PARAMS ", "NOSE_PARAMS 8 2 1")
    mutants.append(("M29_past_nose_positive_disc", resign_cert(m29)))

    # 30. Orbital breach witness at safe integer grid point t=5 (q(5) > 0, resigned)
    m30 = replace_in_case(body, "B01_leo_interior_window_euclid_breach", "ORB_WITNESS ", "ORB_WITNESS 1 5 2 1")
    mutants.append(("M30_orbital_safe_witness_time", resign_cert(m30)))

    # 31. Orbital Sigma * Sinv != I forgery (resigned)
    s31, e31 = find_case_span(body, "B03_leo_mahalanobis_6878km_all4_cliff")
    sinv_idx = [i for i in range(s31, e31) if body[i] == "SINV_DENSE 3"][0] + 1
    m31 = list(body)
    m31[sinv_idx] = "R 1 0 0"
    mutants.append(("M31_orbital_sigma_sinv_mismatch", resign_cert(m31)))

    # 32. Orbital ORB_QPOLY tampered coefficient (resigned)
    s32, e32 = find_case_span(body, "B03_leo_mahalanobis_6878km_all4_cliff")
    qp_line = [body[i] for i in range(s32, e32) if body[i].startswith("ORB_QPOLY ")][0]
    qp_toks = qp_line.split()
    qp_toks[2] = str(int(qp_toks[2]) + 1)
    m32 = replace_in_case(body, "B03_leo_mahalanobis_6878km_all4_cliff", "ORB_QPOLY ", " ".join(qp_toks))
    mutants.append(("M32_orbital_qpoly_tampered", resign_cert(m32)))

    # 33. Orbital safe verdict forged on genuine breach window (resigned)
    m33 = replace_in_case(
        body,
        "B01_leo_interior_window_euclid_breach",
        "CASE B01_leo_interior_window_euclid_breach ",
        "CASE B01_leo_interior_window_euclid_breach B_ORBITAL_CONJUNCTION ORBITAL_CONJUNCTION SAFE_CONTINUOUS_WINDOW 1",
    )
    m33 = replace_in_case(m33, "B01_leo_interior_window_euclid_breach", "ORB_WITNESS ", "ORB_WITNESS 0 0 2 0")
    mutants.append(("M33_orbital_safe_verdict_on_breach", resign_cert(m33)))

    # 34. Orbital Sturm root count forgery (resigned)
    m34 = replace_in_case(body, "B02_leo_curved_gravity_deg4_breach", "ORB_WITNESS ", "ORB_WITNESS 1 3/2 0 1")
    mutants.append(("M34_orbital_wrong_sturm_roots", resign_cert(m34)))

    return mutants


def main(argv: list[str] | None = None) -> int:
    if argv is None:
        argv = sys.argv[1:]
    here = pathlib.Path(__file__).resolve().parent
    cert_path = here / "atlas_certificate.txt"
    c_bin = pathlib.Path(argv[0]) if argv else None

    sys.path.insert(0, str(here))
    import cliff_atlas

    raw_bytes = cert_path.read_bytes()
    # Baseline must pass
    baseline = cliff_atlas.verify_certificate_bytes(raw_bytes)
    if baseline.get("status") != "PASS":
        raise SystemExit("Baseline certificate failed Python verification")

    mutants = build_mutants(raw_bytes)
    py_killed = 0
    c_killed = 0
    survivors: list[str] = []

    with tempfile.TemporaryDirectory(prefix="cliff_atlas_mut_") as td:
        td_path = pathlib.Path(td)
        for name, mbytes in mutants:
            py_rejected = False
            try:
                cliff_atlas.verify_certificate_bytes(mbytes)
            except Exception:
                py_rejected = True
            if py_rejected:
                py_killed += 1
            else:
                survivors.append(f"PY_SURVIVED:{name}")

            if c_bin is not None:
                mp = td_path / f"{name}.txt"
                mp.write_bytes(mbytes)
                proc = subprocess.run([str(c_bin), str(mp)], capture_output=True)
                if proc.returncode != 0:
                    c_killed += 1
                else:
                    survivors.append(f"C11_SURVIVED:{name}")

    total = len(mutants)
    report = {
        "status": "PASS" if not survivors else "FAIL",
        "total_mutants": total,
        "python_killed": py_killed,
        "c11_killed": c_killed if c_bin is not None else None,
        "survivors": survivors,
    }
    print(json.dumps(report, sort_keys=True, separators=(",", ":")))
    if survivors:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
