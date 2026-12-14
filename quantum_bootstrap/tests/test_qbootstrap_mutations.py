"""Strict Non-Vacuous Mutation & Hygiene Test Suite for quantum_bootstrap.

Runs 18 adversarial negative, mutation, parity, zero-float, and hygiene checks
without a single bare `assert` statement (identical semantics under `-I -B`,
`-I -O -B`, and `-I -B -W error`).

When invoked with `--c-bin <path>`, every certificate mutation is ALSO fed to
the independent ISO C11 verifier binary to confirm dual-oracle fail-closed
rejection.
"""

from __future__ import annotations

import argparse
import ast
import copy
import json
import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Tuple

_THIS_DIR = os.path.dirname(os.path.abspath(__file__))
_ROOT_DIR = os.path.normpath(os.path.join(_THIS_DIR, ".."))
_PY_DIR = os.path.join(_ROOT_DIR, "python")
_C_SRC = os.path.join(_ROOT_DIR, "c", "qbootstrap_cert.c")
_LEAN_SRC = os.path.join(_ROOT_DIR, "lean", "QuantumBootstrapCerts.lean")
_RESULTS_DIR = os.path.join(_ROOT_DIR, "results")

if _PY_DIR not in sys.path:
    sys.path.insert(0, _PY_DIR)

import qbootstrap_exact as qb
import run_study as rs


class MutationTestFailure(RuntimeError):
    """Raised when any mutation or hygiene check fails."""


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise MutationTestFailure(msg)


def _expect_py_reject(fn, label: str) -> None:
    rejected = False
    try:
        fn()
    except (qb.BootstrapError, ValueError, KeyError, TypeError, ZeroDivisionError):
        rejected = True
    _check(rejected, f"Python verifier FAILED to reject mutant: {label}")


def _expect_c_region_reject(c_bin: Optional[str], cert: Dict[str, object], label: str) -> None:
    if not c_bin:
        return
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as fh:
        json.dump(cert, fh)
        tmp_path = fh.name
    try:
        proc = subprocess.run(
            [c_bin, "--verify-region", tmp_path],
            capture_output=True,
            text=True,
            check=False,
        )
        _check(
            proc.returncode != 0,
            f"C11 verifier FAILED to reject region mutant ({label}); rc=0 stdout={proc.stdout!r}",
        )
    finally:
        if os.path.exists(tmp_path):
            os.remove(tmp_path)


def _expect_c_dir_reject(c_bin: Optional[str], mut_dir: str, label: str) -> None:
    if not c_bin:
        return
    proc = subprocess.run(
        [c_bin, "--verify-dir", mut_dir],
        capture_output=True,
        text=True,
        check=False,
    )
    _check(
        proc.returncode != 0,
        f"C11 verifier FAILED to reject dir mutant ({label}); rc=0 stdout={proc.stdout!r}",
    )


def _make_base_cert() -> Dict[str, object]:
    """Generate a compact exact certificate over a small test region."""
    root = qb.Box2D(Fraction(0, 1), Fraction(3, 2), Fraction(0, 1), Fraction(1, 2))
    cert = qb.certify_region_anharmonic(
        mu=Fraction(1, 1),
        g=Fraction(1, 1),
        root_box=root,
        K_max=6,
        target_dE=Fraction(1, 8),
        target_dm2=Fraction(1, 8),
        K_schedule=(4, 6),
        max_boxes=300,
        boundary_refine_factor=2,
        infeasible_polish_splits=20,
    )
    ver = qb.verify_region_certificate(cert)
    _check(bool(ver["verified"]) and int(ver["excluded_verified"]) >= 5, "Base test cert invalid")
    return cert


def _scan_python_ast(source: str, filename: str, forbid_floats: bool) -> List[str]:
    """Return list of AST hygiene violations (bare asserts, eval/exec, optional floats)."""
    tree = ast.parse(source, filename=filename)
    errs: List[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            errs.append(f"{filename}:{node.lineno}: bare assert forbidden")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in ("eval", "exec"):
                errs.append(f"{filename}:{node.lineno}: dynamic {node.func.id}() forbidden")
            if forbid_floats and isinstance(node.func, ast.Name) and node.func.id == "float":
                errs.append(f"{filename}:{node.lineno}: float() forbidden in exact core")
        elif forbid_floats and isinstance(node, ast.Constant) and isinstance(node.value, float):
            errs.append(f"{filename}:{node.lineno}: float literal {node.value!r} forbidden in exact core")
    return errs


def _scan_c_zero_float(source: str, filename: str) -> List[str]:
    """Check C11 exact verifier source for any floating-point headers or types."""
    # Strip /* ... */ and // comments first
    no_block = re.sub(r"/\*.*?\*/", "", source, flags=re.DOTALL)
    no_comm = re.sub(r"//.*", "", no_block)
    errs: List[str] = []
    for pat, label in (
        (r"#\s*include\s*<math\.h>", "<math.h> include"),
        (r"#\s*include\s*<float\.h>", "<float.h> include"),
        (r"\bdouble\b", "double type"),
        (r"\bfloat\b", "float type"),
        (r"\bstrtod\b", "strtod call"),
        (r"\batof\b", "atof call"),
    ):
        if re.search(pat, no_comm):
            errs.append(f"{filename}: forbidden floating-point token ({label})")
    return errs


def _scan_public_hygiene(text: str, rel_path: str) -> List[str]:
    """Check public repo text for host paths or banned tokens."""
    errs: List[str] = []
    if re.search(r"/home/[A-Za-z0-9_.-]+/", text):
        errs.append(f"{rel_path}: absolute user home path leak")
    if re.search(r"/Users/[A-Za-z0-9_.-]+/", text):
        errs.append(f"{rel_path}: macOS user home path leak")
    if re.search(r"\b(Track\s+S\d+|EXP-[A-Z0-9-]+|LPI-\d+|SOP-\d+|VIBE-[A-Z0-9]+|AUDIT-[A-Z0-9]+)\b", text):
        errs.append(f"{rel_path}: internal tracking identifier leak")
    return errs


def _copy_results_to(dst_dir: str) -> None:
    os.makedirs(dst_dir, exist_ok=True)
    for fname in sorted(os.listdir(_RESULTS_DIR)):
        if not fname.endswith(".json"):
            continue
        src = os.path.join(_RESULTS_DIR, fname)
        if os.path.isfile(src):
            with open(src, "r", encoding="utf-8") as fin:
                content = fin.read()
            with open(os.path.join(dst_dir, fname), "w", encoding="utf-8") as fout:
                fout.write(content)


def run_all_mutations(c_bin: Optional[str] = None) -> Dict[str, object]:
    base_cert = _make_base_cert()
    # Positive control: confirm C11 accepts unmutated base_cert first!
    if c_bin:
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as fh:
            json.dump(base_cert, fh)
            pos_path = fh.name
        try:
            proc = subprocess.run([c_bin, "--verify-region", pos_path], capture_output=True, text=True, check=False)
            _check(proc.returncode == 0, f"C11 rejected valid positive control: {proc.stderr}")
        finally:
            if os.path.exists(pos_path):
                os.remove(pos_path)

    passed: List[str] = []

    # M01: Corrupted witness vector entry
    m1 = copy.deepcopy(base_cert)
    e0 = m1["excluded_certs"][0]
    w0 = list(e0["witness"])
    # Replace witness with a positive diagonal unit vector [1, 0, ...] so v^T M v = m_0 = 1 > 0
    e0["witness"] = [1] + [0] * (len(w0) - 1)
    _expect_py_reject(lambda: qb.verify_region_certificate(m1), "M01_corrupted_witness_entry")
    _expect_c_region_reject(c_bin, m1, "M01_corrupted_witness_entry")
    passed.append("M01_corrupted_witness_entry")

    # M02: Forged q_upper value
    m2 = copy.deepcopy(base_cert)
    m2["excluded_certs"][0]["q_upper"] = "-1/9999999"
    _expect_py_reject(lambda: qb.verify_region_certificate(m2), "M02_forged_q_upper_value")
    _expect_c_region_reject(c_bin, m2, "M02_forged_q_upper_value")
    passed.append("M02_forged_q_upper_value")

    # M03: Zero witness vector
    m3 = copy.deepcopy(base_cert)
    w_len = len(m3["excluded_certs"][0]["witness"])
    m3["excluded_certs"][0]["witness"] = [0] * w_len
    _expect_py_reject(lambda: qb.verify_region_certificate(m3), "M03_zero_witness_vector")
    _expect_c_region_reject(c_bin, m3, "M03_zero_witness_vector")
    passed.append("M03_zero_witness_vector")

    # M04: Wrong witness length
    m4 = copy.deepcopy(base_cert)
    m4["excluded_certs"][0]["witness"] = list(m4["excluded_certs"][0]["witness"]) + [1]
    _expect_py_reject(lambda: qb.verify_region_certificate(m4), "M04_wrong_witness_length")
    _expect_c_region_reject(c_bin, m4, "M04_wrong_witness_length")
    passed.append("M04_wrong_witness_length")

    # M05: Flipped box bounds (E_lo >= E_hi)
    m5 = copy.deepcopy(base_cert)
    b0 = m5["excluded_certs"][0]["box"]
    b0["E_lo"], b0["E_hi"] = b0["E_hi"], b0["E_lo"]
    _expect_py_reject(lambda: qb.verify_region_certificate(m5), "M05_flipped_box_bounds")
    _expect_c_region_reject(c_bin, m5, "M05_flipped_box_bounds")
    passed.append("M05_flipped_box_bounds")

    # M06: Overlapping partition boxes (duplicate an excluded box)
    m6 = copy.deepcopy(base_cert)
    m6["excluded_certs"].append(copy.deepcopy(m6["excluded_certs"][0]))
    m6["excluded_count"] = len(m6["excluded_certs"])
    _expect_py_reject(lambda: qb.verify_region_certificate(m6), "M06_overlapping_partition_boxes")
    _expect_c_region_reject(c_bin, m6, "M06_overlapping_partition_boxes")
    passed.append("M06_overlapping_partition_boxes")

    # M07: Area gap by dropping a surviving box
    m7 = copy.deepcopy(base_cert)
    _check(len(m7["surviving_boxes"]) >= 1, "Need at least 1 surviving box for M07")
    m7["surviving_boxes"].pop()
    m7["surviving_count"] = len(m7["surviving_boxes"])
    _expect_py_reject(lambda: qb.verify_region_certificate(m7), "M07_dropped_surviving_box_area_gap")
    _expect_c_region_reject(c_bin, m7, "M07_dropped_surviving_box_area_gap")
    passed.append("M07_dropped_surviving_box_area_gap")

    # M08: Surviving box shifted outside root_box
    m8 = copy.deepcopy(base_cert)
    sb0 = m8["surviving_boxes"][0]
    e_lo = qb.str_to_frac(sb0["E_lo"])
    e_hi = qb.str_to_frac(sb0["E_hi"])
    sb0["E_lo"] = qb.frac_to_str(e_lo + Fraction(10, 1))
    sb0["E_hi"] = qb.frac_to_str(e_hi + Fraction(10, 1))
    _expect_py_reject(lambda: qb.verify_region_certificate(m8), "M08_box_escaping_root")
    _expect_c_region_reject(c_bin, m8, "M08_box_escaping_root")
    passed.append("M08_box_escaping_root")

    # M09: Corrupted Heisenberg recursion moment coefficient
    m_good = qb.moments_anharmonic(Fraction(7, 5), Fraction(3, 10), Fraction(1, 1), Fraction(1, 1), 8)
    _check(
        qb.verify_heisenberg_master_identity(m_good, Fraction(7, 5), Fraction(1, 1), Fraction(1, 1)),
        "M09 positive control failed",
    )
    m_bad = list(m_good)
    m_bad[4] = m_bad[4] + Fraction(1, 10000)
    _check(
        not qb.verify_heisenberg_master_identity(m_bad, Fraction(7, 5), Fraction(1, 1), Fraction(1, 1)),
        "M09 failed to detect corrupted moment",
    )
    passed.append("M09_corrupted_heisenberg_moment")

    # M10: Wrong virial sign (flipped mu)
    _check(
        not qb.verify_heisenberg_master_identity(m_good, Fraction(7, 5), Fraction(-1, 1), Fraction(1, 1)),
        "M10 failed to detect flipped mu sign in Heisenberg identity",
    )
    passed.append("M10_wrong_virial_sign")

    # M11: Perturbed rescaling equivalence (half-Hamiltonian + canonical dilation)
    res_ok = qb.verify_rescaling_equivalences(
        Fraction(3, 2), Fraction(1, 3), Fraction(1, 1), Fraction(2, 1), K=8, alpha=Fraction(3, 2)
    )
    _check(
        bool(res_ok["half_hamiltonian_exact_match"]) and bool(res_ok["canonical_dilation_exact_match"]),
        "M11 positive rescaling identity failed",
    )
    alpha = Fraction(3, 2)
    a2 = alpha * alpha
    a4 = a2 * a2
    a6 = a4 * a2
    m_orig = qb.moments_anharmonic(Fraction(3, 2), Fraction(1, 3), Fraction(1, 1), Fraction(2, 1), 8)
    m_bad_dil = qb.moments_anharmonic(a2 * (Fraction(3, 2) + Fraction(1, 100)), Fraction(1, 3) / a2, a4, a6 * 2, 8)
    _check(m_bad_dil[2] * (a2 * a2) != m_orig[2], "M11 perturbed canonical dilation was not detected")
    passed.append("M11_rescaling_equivalence_perturbation")

    # M12: Forged harmonic eigenstate (E = 2 is NOT an eigenstate of H = p^2 + x^2)
    m_e2 = qb.moments_harmonic(Fraction(2, 1), Fraction(1, 1), 8)
    res_e2 = qb.exact_hankel_psd_certify(m_e2, 8, compress=True)
    _check(not bool(res_e2["is_psd"]) and res_e2["witness_value"] < 0, "M12 failed to reject off-eigenstate E=2")
    passed.append("M12_forged_harmonic_eigenstate")

    # M13: Corrupted harmonic_null_certs.json witness
    with tempfile.TemporaryDirectory() as td:
        _copy_results_to(td)
        nh_path = os.path.join(td, "harmonic_null_certs.json")
        with open(nh_path, "r", encoding="utf-8") as fh:
            nh = json.load(fh)
        nh["harmonic_off_eigenstate_exclusions"][0]["witness"] = [1, 0]
        with open(nh_path, "w", encoding="utf-8") as fh:
            json.dump(nh, fh)
        _expect_py_reject(lambda: rs.verify_all_results(td), "M13_corrupted_harmonic_null_witness")
        _expect_c_dir_reject(c_bin, td, "M13_corrupted_harmonic_null_witness")
    passed.append("M13_corrupted_harmonic_null_witness")

    # M14: Sharded bundle mutations (global cap, inner shard witness, missing shard, duplicate JSON key)
    with tempfile.TemporaryDirectory() as td:
        _copy_results_to(td)
        ap0_path = os.path.join(td, "anharmonic_box_certs_part00.json")
        with open(ap0_path, "r", encoding="utf-8") as fh:
            ap0 = json.load(fh)
        ap0["cases"][0]["global_bounds_proof"]["E_upper_variational"] = "1/2"
        with open(ap0_path, "w", encoding="utf-8") as fh:
            json.dump(ap0, fh)
        _expect_py_reject(lambda: rs.verify_all_results(td), "M14a_corrupted_global_variational_cap")
        _expect_c_dir_reject(c_bin, td, "M14a_corrupted_global_variational_cap")

    with tempfile.TemporaryDirectory() as td:
        _copy_results_to(td)
        ap1_path = os.path.join(td, "anharmonic_box_certs_part01.json")
        with open(ap1_path, "r", encoding="utf-8") as fh:
            ap1 = json.load(fh)
        e0 = ap1["excluded_chunks"][0]["excluded_certs"][0]
        e0["witness"] = [1] + [0] * (len(e0["witness"]) - 1)
        with open(ap1_path, "w", encoding="utf-8") as fh:
            json.dump(ap1, fh)
        _expect_py_reject(lambda: rs.verify_all_results(td), "M14b_corrupted_inner_shard_witness")
        _expect_c_dir_reject(c_bin, td, "M14b_corrupted_inner_shard_witness")

    with tempfile.TemporaryDirectory() as td:
        _copy_results_to(td)
        os.remove(os.path.join(td, "anharmonic_box_certs_part01.json"))
        _expect_py_reject(lambda: rs.verify_all_results(td), "M14c_missing_shard_file")
        _expect_c_dir_reject(c_bin, td, "M14c_missing_shard_file")

    with tempfile.TemporaryDirectory() as td:
        _copy_results_to(td)
        nh_path = os.path.join(td, "harmonic_null_certs.json")
        with open(nh_path, "r", encoding="utf-8") as fh:
            raw = fh.read().lstrip()
        _check(raw.startswith("{"), "Expected JSON object in harmonic_null_certs.json")
        dup_raw = '{"dup_key": 1, "dup_key": 2, ' + raw[1:]
        with open(nh_path, "w", encoding="utf-8") as fh:
            fh.write(dup_raw)
        _expect_py_reject(lambda: rs.verify_all_results(td), "M14d_duplicate_json_key")
        _expect_c_dir_reject(c_bin, td, "M14d_duplicate_json_key")
    passed.append("M14_sharded_bundle_and_dup_key_mutations")

    # M15: Corrupted Wilkinson smoking-gun witness
    with tempfile.TemporaryDirectory() as td:
        _copy_results_to(td)
        wk_path = os.path.join(td, "wilkinson_tube_audit.json")
        with open(wk_path, "r", encoding="utf-8") as fh:
            wk = json.load(fh)
        gun = wk["double_well_mu-5_frontier"]["smoking_guns"]["false_acceptance_raw_eigvalsh"]
        _check(gun is not None, "Missing double-well false_acceptance smoking gun for M15")
        gun["exact_witness"] = [1] + [0] * (len(gun["exact_witness"]) - 1)
        with open(wk_path, "w", encoding="utf-8") as fh:
            json.dump(wk, fh)
        _expect_py_reject(lambda: rs.verify_all_results(td), "M15_corrupted_wilkinson_smoking_gun")
        _expect_c_dir_reject(c_bin, td, "M15_corrupted_wilkinson_smoking_gun")
    passed.append("M15_corrupted_wilkinson_smoking_gun")

    # M16: Exact rationality beyond IEEE-754 cliff (Harmonic E_0 = 1 at K = 18 is strictly PD!)
    m_ho18 = qb.moments_harmonic(Fraction(1, 1), Fraction(1, 1), 18)
    r_ho18 = qb.exact_hankel_psd_certify(m_ho18, 18, compress=False)
    _check(
        bool(r_ho18["is_psd"]) and bool(r_ho18["strict_pd"]) and min(r_ho18["even_pivots"]) > 0,
        "M16 harmonic E_0=1 at K=18 must be strictly PD in exact arithmetic",
    )
    passed.append("M16_exact_pd_past_fp64_cliff_K18")

    # M17: AST hygiene (0 bare asserts, 0 eval/exec, 0 floats in exact core + C11) + non-vacuity traps
    py_files = [
        (os.path.join(_PY_DIR, "qbootstrap_exact.py"), True),
        (os.path.join(_PY_DIR, "run_study.py"), False),
        (os.path.join(_PY_DIR, "wilkinson_audit.py"), False),
        (os.path.abspath(__file__), False),
    ]
    all_ast_errs: List[str] = []
    for path, forbid_fl in py_files:
        with open(path, "r", encoding="utf-8") as fh:
            all_ast_errs.extend(_scan_python_ast(fh.read(), os.path.basename(path), forbid_floats=forbid_fl))
    _check(not all_ast_errs, f"M17 Python AST hygiene failed: {all_ast_errs}")

    with open(_C_SRC, "r", encoding="utf-8") as fh:
        c_errs = _scan_c_zero_float(fh.read(), "qbootstrap_cert.c")
    _check(not c_errs, f"M17 C11 zero-float check failed: {c_errs}")

    # Non-vacuity traps proving the scanners actually fire!
    _check(len(_scan_python_ast("assert True\n", "trap.py", False)) == 1, "M17 trap: assert scanner vacuous")
    _check(len(_scan_python_ast("x = eval('1')\n", "trap.py", False)) == 1, "M17 trap: eval scanner vacuous")
    _check(len(_scan_python_ast("x = 1.5\ny = float(2)\n", "trap.py", True)) == 2, "M17 trap: float scanner vacuous")
    _check(len(_scan_c_zero_float("double x = 0.0;\n", "trap.c")) >= 1, "M17 trap: C float scanner vacuous")
    passed.append("M17_ast_zero_float_and_nonvacuity_traps")

    # M18: Public repo hygiene + file-size cap (<800 KB) + Lean axiom/sorry check + synthetic self-trap
    hyg_errs: List[str] = []
    for root_d, dirs, files in os.walk(_ROOT_DIR):
        _check("__pycache__" not in dirs, f"M18 forbidden __pycache__ dir in {root_d}")
        _check(".lake" not in dirs, f"M18 forbidden .lake build dir in {root_d}")
        for fn in files:
            _check(not fn.endswith(".pyc"), f"M18 forbidden .pyc file {fn}")
            full = os.path.join(root_d, fn)
            rel = os.path.relpath(full, _ROOT_DIR)
            fsize = os.path.getsize(full)
            _check(fsize < 800_000, f"M18 file {rel} exceeds 800,000 B cap ({fsize} B)")
            if fn.endswith((".py", ".c", ".h", ".lean", ".toml", ".sh", ".md", ".json")):
                with open(full, "r", encoding="utf-8") as fh:
                    content = fh.read()
                hyg_errs.extend(_scan_public_hygiene(content, rel))
    _check(not hyg_errs, f"M18 public hygiene failed: {hyg_errs[:5]}")

    with open(_LEAN_SRC, "r", encoding="utf-8") as fh:
        lean_src = fh.read()
    lean_code = re.sub(r"/-.*?-/", "", lean_src, flags=re.DOTALL)
    lean_code = re.sub(r"--.*", "", lean_code)
    _check(not re.search(r"\b(sorry|admit|native_decide)\b", lean_code), "M18 forbidden Lean sorry/admit/native_decide")
    _check(not re.search(r"^\s*axiom\s+", lean_code, flags=re.MULTILINE), "M18 forbidden custom Lean axiom")
    _check(not re.search(r"\bMathlib\b", lean_code), "M18 Mathlib import forbidden")

    # Non-vacuity trap for hygiene scanner (constructed dynamically so source stays clean)
    _trap_path = "/" + "home" + "/alice/secret"
    _trap_id = "See " + "Track" + " S99"
    _check(len(_scan_public_hygiene(_trap_path, "trap.md")) == 1, "M18 trap: path scanner vacuous")
    _check(len(_scan_public_hygiene(_trap_id, "trap.md")) == 1, "M18 trap: internal ID scanner vacuous")
    passed.append("M18_public_hygiene_lean_and_traps")

    return {"passed_count": len(passed), "passed_tests": passed, "c_dual_oracle": bool(c_bin)}


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Mutation & hygiene suite for quantum_bootstrap")
    parser.add_argument("--c-bin", default=None, help="Path to compiled qbootstrap_cert C11 binary")
    args = parser.parse_args(argv)
    res = run_all_mutations(c_bin=args.c_bin)
    print(f"QBOOTSTRAP_MUTATIONS_PASS ({res['passed_count']}/18, c_dual_oracle={res['c_dual_oracle']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
