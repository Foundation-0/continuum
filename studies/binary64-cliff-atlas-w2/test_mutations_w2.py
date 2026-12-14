#!/usr/bin/env python3
"""
Adversarial Mutation-Kill Harness for the Exact Binary64 Cliff Atlas Wave 2.

Zero bare assert statements, zero floats, stdlib-only.
Constructs 36 distinct semantic, structural, and binary64-representability
mutants against golden_w2_certificate.txt and verifies 100% kill rate
(non-zero exit code) across BOTH the zero-float Python verifier AND the
compiled ISO C11 adaptive guard binaries (O3 and ASan/UBSan when supplied).
"""

import json
import subprocess
import sys
import tempfile
from pathlib import Path


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def find_line(lines, prefix):
    for i, ln in enumerate(lines):
        if ln.startswith(prefix):
            return i
    raise RuntimeError(f"Line prefix not found in golden manifest: {prefix}")


def find_suite_case(lines, suite_name):
    for i, ln in enumerate(lines):
        if ln.startswith("CASE "):
            toks = ln.split()
            if len(toks) >= 4 and toks[2] == suite_name:
                return i
    raise RuntimeError(f"Suite not found in golden manifest: {suite_name}")


def build_mutants(lines):
    """Build 36 deterministic adversarial mutants from golden_w2_certificate.txt."""
    mutants = []

    # 1. Corrupted header magic
    m = list(lines)
    m[0] = "W2_ATLAS_V9 " + m[0].split()[1]
    mutants.append(("M01_bad_header_magic", m))

    # 2. Wrong header case count
    m = list(lines)
    toks = m[0].split()
    m[0] = f"{toks[0]} {int(toks[1]) + 1}"
    mutants.append(("M02_wrong_case_count", m))

    # 3. Truncated manifest (drop final 2 lines)
    mutants.append(("M03_truncated_manifest", list(lines[:-2])))

    # 4. Unknown trailing record type
    m = list(lines) + ["BOGUS_REC 1 2 3"]
    mutants.append(("M04_unknown_record", m))

    # Locate first GRIDDEF block (IEEE14)
    g_idx = find_line(lines, "GRIDDEF IEEE14 ")
    p_idx = g_idx + 1
    e_idx = g_idx + 2
    x_idx = g_idx + 3
    require(lines[p_idx].startswith("PARENTS "), "Expected PARENTS line")
    require(lines[e_idx].startswith("EDGES "), "Expected EDGES line")
    require(lines[x_idx].startswith("XSOL "), "Expected XSOL line")

    # 5. GRIDDEF PARENTS cycle (self-parent on node 1)
    m = list(lines)
    pt = m[p_idx].split()
    pt[2] = "1"
    m[p_idx] = " ".join(pt)
    mutants.append(("M05_griddef_parents_cycle", m))

    # 6. GRIDDEF PARENTS wrong root (root 0 must have parent 0)
    m = list(lines)
    pt = m[p_idx].split()
    pt[1] = "1"
    m[p_idx] = " ".join(pt)
    mutants.append(("M06_griddef_wrong_root", m))

    # 7. GRIDDEF EDGES negative base edge weight
    m = list(lines)
    et = m[e_idx].split()
    et[3] = "-2"
    m[e_idx] = " ".join(et)
    mutants.append(("M07_griddef_neg_edge_weight", m))

    # 8. GRIDDEF EDGES non-exact binary64 weight (1/3)
    m = list(lines)
    et = m[e_idx].split()
    et[3] = "1/3"
    m[e_idx] = " ".join(et)
    mutants.append(("M08_griddef_non_bin64_weight", m))

    # 9. GRIDDEF XSOL tampered potential (violates L x = e_u - e_v)
    m = list(lines)
    xt = m[x_idx].split()
    xt[2] = "99999"
    m[x_idx] = " ".join(xt)
    mutants.append(("M09_griddef_xsol_residual", m))

    # 10. GRIDDEF XSOL non-zero slack potential x[0]
    m = list(lines)
    xt = m[x_idx].split()
    xt[1] = "1"
    m[x_idx] = " ".join(xt)
    mutants.append(("M10_griddef_xsol_slack_nonzero", m))

    # Helper to flip SAFE/UNSAFE verdict on a CASE line by index
    def flip_case_verdict_at(idx, name):
        m_loc = list(lines)
        ct = m_loc[idx].split()
        # CASE <id> <suite> <kind> ...
        kind = ct[3]
        if kind == "SYM":
            ct[5] = "UNSAFE_UNSTABLE" if ct[5] == "SAFE_SPD" else "SAFE_SPD"
        elif kind in ("KRON", "DCMAT"):
            ct[5] = "UNSAFE_UNSTABLE" if ct[5] == "SAFE_SPD" else "SAFE_SPD"
        elif kind == "ACPF2":
            ct[4] = "UNSAFE_PAST_NOSE" if ct[4] == "SAFE_PRE_NOSE" else "SAFE_PRE_NOSE"
        elif kind == "ORB":
            ct[6] = "UNSAFE_BREACH" if ct[6] == "SAFE_CONTINUOUS_WINDOW" else "SAFE_CONTINUOUS_WINDOW"
        else:
            raise RuntimeError(f"Unhandled kind {kind}")
        m_loc[idx] = " ".join(ct)
        mutants.append((name, m_loc))

    # 11. SYM S1_SCHUR3 flipped verdict
    s1_idx = find_suite_case(lines, "S1_SCHUR3")
    flip_case_verdict_at(s1_idx, "M11_sym_schur3_flip_verdict")

    # 12. SYM S1_SCHUR3 tampered inertia
    m = list(lines)
    ct = m[s1_idx].split()
    ct[6] = "2"
    ct[7] = "1"
    m[s1_idx] = " ".join(ct)
    mutants.append(("M12_sym_schur3_bad_inertia", m))

    # 13. SYM S1_SCHUR3 perturbed final diagonal entry flipping SPD -> indefinite
    m = list(lines)
    dt = m[s1_idx + 1].split()
    dt[-1] = "-100"
    m[s1_idx + 1] = " ".join(dt)
    mutants.append(("M13_sym_schur3_entry_sign_flip", m))

    # 14. SYM S1_SCHUR3 non-exact binary64 entry (1/3)
    m = list(lines)
    dt = m[s1_idx + 1].split()
    dt[-1] = "1/3"
    m[s1_idx + 1] = " ".join(dt)
    mutants.append(("M14_sym_schur3_non_bin64", m))

    # 15-19. SYM flipped verdicts across S1_HAD4, S1_COUP5, S1_TUBE, S4_CTRL_SPD, S4_CTRL_IND
    flip_case_verdict_at(find_suite_case(lines, "S1_HAD4"), "M15_sym_had4_flip_verdict")
    flip_case_verdict_at(find_suite_case(lines, "S1_COUP5"), "M16_sym_coup5_flip_verdict")
    flip_case_verdict_at(find_suite_case(lines, "S1_TUBE"), "M17_sym_tube_flip_verdict")
    flip_case_verdict_at(find_suite_case(lines, "S4_CTRL_SPD"), "M18_sym_ctrl_spd_flip_verdict")
    flip_case_verdict_at(find_suite_case(lines, "S4_CTRL_IND"), "M19_sym_ctrl_ind_flip_verdict")

    # 20. SYM truncated lower-triangle data row
    m = list(lines)
    dt = m[s1_idx + 1].split()
    m[s1_idx + 1] = " ".join(dt[:-1])
    mutants.append(("M20_sym_truncated_entries", m))

    # 21-22. KRON flipped verdicts on IEEE14 & IEEE118
    flip_case_verdict_at(find_suite_case(lines, "S2_IEEE14"), "M21_kron_ieee14_flip_verdict")
    flip_case_verdict_at(find_suite_case(lines, "S2_IEEE118"), "M22_kron_ieee118_flip_verdict")

    # 23. KRON non-exact binary64 corridor weight
    k_idx = find_suite_case(lines, "S2_IEEE30")
    m = list(lines)
    kt = m[k_idx].split()
    kt[6] = "-1/3"
    m[k_idx] = " ".join(kt)
    mutants.append(("M23_kron_non_bin64_w_edge", m))

    # 24. KRON unknown grid ID
    m = list(lines)
    kt = m[k_idx].split()
    kt[4] = "IEEE999"
    m[k_idx] = " ".join(kt)
    mutants.append(("M24_kron_unknown_grid", m))

    # 25. KRON S5_LATENCY flipped verdict
    flip_case_verdict_at(find_suite_case(lines, "S5_LATENCY"), "M25_kron_s5_flip_verdict")

    # 26. DCMAT flipped verdict
    d_idx = find_suite_case(lines, "S4_DCMAT")
    flip_case_verdict_at(d_idx, "M26_dcmat_flip_verdict")

    # 27. DCMAT negative edge weight violating M-matrix positivity
    m = list(lines)
    dt = m[d_idx].split()
    dt[6] = "-1"
    m[d_idx] = " ".join(dt)
    mutants.append(("M27_dcmat_negative_weight", m))

    # 28. DCMAT non-exact binary64 edge weight
    m = list(lines)
    dt = m[d_idx].split()
    dt[6] = "1/3"
    m[d_idx] = " ".join(dt)
    mutants.append(("M28_dcmat_non_bin64_weight", m))

    # 29. DCMAT unknown grid ID
    m = list(lines)
    dt = m[d_idx].split()
    dt[4] = "IEEE999"
    m[d_idx] = " ".join(dt)
    mutants.append(("M29_dcmat_unknown_grid", m))

    # 30. ACPF2 flipped verdict
    a_idx = find_suite_case(lines, "S2_ACPF2")
    flip_case_verdict_at(a_idx, "M30_acpf2_flip_verdict")

    # 31. ACPF2 non-exact binary64 power P
    m = list(lines)
    at = m[a_idx + 1].split()
    at[2] = "10/3"
    m[a_idx + 1] = " ".join(at)
    mutants.append(("M31_acpf2_non_bin64_power", m))

    # 32-33. ORB flipped verdicts (deg-2 and deg-4)
    orb_d2_idx = None
    orb_d4_idx = None
    for i, ln in enumerate(lines):
        if ln.startswith("CASE S3_ORB_") and " ORB " in ln:
            if "_D2_" in ln and orb_d2_idx is None:
                orb_d2_idx = i
            if "_D4_" in ln and orb_d4_idx is None:
                orb_d4_idx = i
    require(orb_d2_idx is not None and orb_d4_idx is not None, "Missing ORB deg-2 or deg-4 golden cases")
    flip_case_verdict_at(orb_d2_idx, "M32_orb_deg2_flip_verdict")
    flip_case_verdict_at(orb_d4_idx, "M33_orb_deg4_flip_verdict")

    # 34. ORB non-exact binary64 covariance entry
    m = list(lines)
    ot = m[orb_d2_idx + 1].split()
    ot[-1] = "1/3"
    m[orb_d2_idx + 1] = " ".join(ot)
    mutants.append(("M34_orb_non_bin64_sigma", m))

    # 35. ORB non-SPD covariance (Sigma[0][0] = -1)
    m = list(lines)
    ot = m[orb_d2_idx + 1].split()
    ot[-6] = "-1"
    m[orb_d2_idx + 1] = " ".join(ot)
    mutants.append(("M35_orb_non_spd_sigma", m))

    # 36. ORB inverted time window (t1 <= t0)
    m = list(lines)
    ot = m[orb_d2_idx + 1].split()
    ot[2] = "0"
    m[orb_d2_idx + 1] = " ".join(ot)
    mutants.append(("M36_orb_inverted_window", m))

    require(len(mutants) == 36, f"Expected 36 mutants, got {len(mutants)}")
    return mutants


def run_cmd(cmd):
    return subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)


def main(argv):
    study_dir = Path(__file__).resolve().parent
    golden_path = study_dir / "golden_w2_certificate.txt"
    py_script = study_dir / "exact_cliff_guard.py"
    c11_bins = [Path(p) for p in argv[1:]]

    lines = golden_path.read_text(encoding="utf-8").splitlines()
    mutants = build_mutants(lines)

    # First verify unmutated golden passes with 0-byte stderr and byte-identical stdout across all engines
    engines = [("py", [sys.executable, "-I", "-B", str(py_script), "--verify"])]
    for k, b in enumerate(c11_bins):
        engines.append((f"c11_{k}_{b.name}", [str(b), "--verify"]))

    base_out = None
    for name, prefix in engines:
        p = run_cmd(prefix + [str(golden_path)])
        require(p.returncode == 0, f"Baseline failed on {name}: rc={p.returncode} err={p.stderr.decode('utf-8', 'replace')}")
        require(len(p.stderr) == 0, f"Non-empty stderr on clean baseline {name}")
        if base_out is None:
            base_out = p.stdout
        else:
            require(p.stdout == base_out, f"Baseline stdout mismatch between py and {name}")

    killed = 0
    with tempfile.TemporaryDirectory(prefix="w2_mut_") as td:
        td_path = Path(td)
        for mname, mlines in mutants:
            mpath = td_path / f"{mname}.txt"
            mpath.write_text("\n".join(mlines) + "\n", encoding="utf-8")
            for ename, prefix in engines:
                p = run_cmd(prefix + [str(mpath)])
                require(p.returncode != 0, f"SURVIVING MUTANT {mname} on engine {ename} (rc=0)!")
            killed += 1

    print(json.dumps({
        "mutants_total": len(mutants),
        "mutants_killed": killed,
        "kill_rate": "100.0%",
        "engines_tested": [e[0] for e in engines],
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
