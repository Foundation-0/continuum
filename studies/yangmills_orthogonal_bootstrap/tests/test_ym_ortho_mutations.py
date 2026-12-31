"""Strict non-vacuous mutation suite for Yang-Mills & Orthogonal Bootstrap.

Stdlib-only, zero floats, zero bare asserts.
Runs 24 strict mutations/checks hitting BOTH the pure-Python exact verifier
(run_study.py / ym_ortho_exact.py) AND the independent zero-shared-code ISO C11
verifier (ym_ortho_cert.c), verifying that every single tamper is deterministically
rejected by BOTH independent implementations.
"""

import argparse
import ast
import copy
from fractions import Fraction
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

STUDY_DIR = Path(__file__).resolve().parent.parent
PY_DIR = STUDY_DIR / "python"
C_SRC = STUDY_DIR / "c" / "ym_ortho_cert.c"
RESULTS_DIR = STUDY_DIR / "results"
if str(PY_DIR) not in sys.path:
    sys.path.insert(0, str(PY_DIR))

import run_study
import ym_ortho_exact as yme


def fail(msg):
    raise RuntimeError(f"MUTATION_TEST_FAIL: {msg}")


def run_c_verify(c_bin, res_dir):
    proc = subprocess.run(
        [str(c_bin), "--verify-all", str(res_dir)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    return proc.returncode, proc.stdout, proc.stderr


def assert_both_reject(name, c_bin, tmp_res_dir, expected=None):
    py_rejected = False
    try:
        run_study.verify_all(tmp_res_dir)
    except Exception as exc:
        py_rejected = expected is None or expected.lower() in str(exc).lower()
    if not py_rejected:
        fail(f"[{name}] Python verifier unexpectedly ACCEPTED mutated results")
    rc, out, err = run_c_verify(c_bin, tmp_res_dir)
    if rc == 0 or (expected is not None and expected.lower() not in err.lower()):
        fail(f"[{name}] C11 verifier failed to reject for the expected reason: {out} {err}")


def with_mutated_json(base_dir, filename, mutator):
    td = tempfile.mkdtemp(prefix="ym_mut_")
    dst = Path(td)
    for p in base_dir.glob("*.json"):
        shutil.copy2(p, dst / p.name)
    target = dst / filename
    data = json.loads(target.read_text(encoding="utf-8"))
    mutator(data)
    target.write_text(json.dumps(data), encoding="utf-8")
    return dst


def check_m01_python_ast_guard():
    forbidden_imports = {"numpy", "scipy", "mpmath", "cvxpy", "torch", "sympy", "ctypes", "decimal"}
    allowed_math_attrs = {"gcd", "lcm", "isqrt", "comb", "factorial"}
    for fname in ("ym_ortho_exact.py", "run_study.py"):
        src = (PY_DIR / fname).read_text(encoding="utf-8")
        tree = ast.parse(src, filename=fname)
        for node in ast.walk(tree):
            if isinstance(node, ast.Assert):
                fail(f"[M01] Bare assert found in {fname}:{node.lineno}")
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                fail(f"[M01] Float constant {node.value} found in {fname}:{node.lineno}")
            if isinstance(node, ast.Name) and node.id == "float":
                fail(f"[M01] float identifier found in {fname}:{node.lineno}")
            if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "math":
                if node.attr not in allowed_math_attrs:
                    fail(f"[M01] Non-integer math.{node.attr} found in {fname}:{node.lineno}")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    top = alias.name.split(".")[0]
                    if top in forbidden_imports:
                        fail(f"[M01] Forbidden import {alias.name} in {fname}")
            if isinstance(node, ast.ImportFrom) and node.module:
                top = node.module.split(".")[0]
                if top in forbidden_imports:
                    fail(f"[M01] Forbidden import-from {node.module} in {fname}")
                if top == "math":
                    for alias in node.names:
                        if alias.name not in allowed_math_attrs:
                            fail(f"[M01] Non-integer from math import {alias.name} in {fname}")


def check_m02_c_lexical_guard():
    src = C_SRC.read_text(encoding="utf-8")
    # Strip C comments and string literals before scanning for float/double/assert
    no_block = re.sub(r"/\*.*?\*/", " ", src, flags=re.S)
    no_line = re.sub(r"//[^\n]*", " ", no_block)
    no_str = re.sub(r'"(?:\\.|[^"\\])*"', '""', no_line)
    for tok in (r"\bfloat\b", r"\bdouble\b", r"\bassert\s*\(", r"math\.h", r"assert\.h"):
        if re.search(tok, no_str):
            fail(f"[M02] Forbidden C token matching {tok} in {C_SRC.name}")
    # Ensure no floating-point literals (e.g., 1.5 or 1e-6) in C code
    if re.search(r"\b[0-9]+\.[0-9]+\b", no_str):
        fail(f"[M02] Decimal float literal found in {C_SRC.name}")


def run_mutations(c_bin):
    passed = []

    # M01: Python AST zero-float / zero-assert / zero-NumPy guard
    check_m01_python_ast_guard()
    passed.append("M01_py_ast_zero_float_zero_assert")

    # M02: C11 lexical zero-float / zero-assert / zero-libm guard
    check_m02_c_lexical_guard()
    passed.append("M02_c11_lexical_zero_float_zero_assert")

    # M03: Tamper 2D massive YM dual Ytilde entry breaking exact LDL^T PD
    def m03(d):
        blk = d["massive_YM_m1_g1"]["unconditional_dual_certs"][1]["blocks"][0]
        blk["Ytilde_upper"][0] = "-1"

    td = with_mutated_json(RESULTS_DIR, "ym_2d_certs.json", m03)
    try:
        assert_both_reject("M03_2d_massive_Ytilde_neg_diag", c_bin, td)
    finally:
        shutil.rmtree(td)
    passed.append("M03_2d_massive_Ytilde_neg_diag")

    # M04: Tamper 2D pure YM dual Ytilde off-diagonal entry breaking dual equality
    def m04(d):
        blk = d["pure_YM_m0_g1"]["unconditional_dual_certs"][0]["blocks"][0]
        orig = yme.str_to_frac(blk["Ytilde_upper"][1])
        blk["Ytilde_upper"][1] = yme.frac_to_str(orig + Fraction(1, 1000))

    td = with_mutated_json(RESULTS_DIR, "ym_2d_certs.json", m04)
    try:
        assert_both_reject("M04_2d_pure_dual_equality_break", c_bin, td)
    finally:
        shutil.rmtree(td)
    passed.append("M04_2d_pure_dual_equality_break")

    # M05: Tamper 2D triangular congruence C with zero diagonal (singular congruence)
    def m05(d):
        blk = d["massive_YM_m1_g1"]["unconditional_dual_certs"][0]["blocks"][0]
        blk["C_lower"][0] = "0"

    td = with_mutated_json(RESULTS_DIR, "ym_2d_certs.json", m05)
    try:
        assert_both_reject("M05_2d_singular_congruence_C", c_bin, td)
    finally:
        shutil.rmtree(td)
    passed.append("M05_2d_singular_congruence_C")

    # M06: Inflate 2D massive YM certified E_lo by +1/1000000
    def m06(d):
        dc = d["massive_YM_m1_g1"]["unconditional_dual_certs"][1]
        dc["E_lo"] = yme.frac_to_str(yme.str_to_frac(dc["E_lo"]) + Fraction(1, 1000000))

    td = with_mutated_json(RESULTS_DIR, "ym_2d_certs.json", m06)
    try:
        assert_both_reject("M06_2d_massive_E_lo_inflated", c_bin, td)
    finally:
        shutil.rmtree(td)
    passed.append("M06_2d_massive_E_lo_inflated")

    # M07: Disable facial reduction on pure massless 2D YM (dropped-ray / basis mismatch)
    def m07(d):
        dc = d["pure_YM_m0_g1"]["unconditional_dual_certs"][0]
        dc["facial_reduce"] = False

    td = with_mutated_json(RESULTS_DIR, "ym_2d_certs.json", m07)
    try:
        assert_both_reject("M07_2d_pure_facial_reduce_disabled", c_bin, td)
    finally:
        shutil.rmtree(td)
    passed.append("M07_2d_pure_facial_reduce_disabled")

    # M08: Lower 2D pure YM Rayleigh-Ritz E_hi by -1/1000000 (false upper bound)
    def m08(d):
        rr = d["pure_YM_m0_g1"]["unconditional_2d_hermite_rr_cert"]
        rr["E_hi"] = yme.frac_to_str(yme.str_to_frac(rr["E_hi"]) - Fraction(1, 1000000))

    td = with_mutated_json(RESULTS_DIR, "ym_2d_certs.json", m08)
    try:
        assert_both_reject("M08_2d_pure_rr_E_hi_deflated", c_bin, td)
    finally:
        shutil.rmtree(td)
    passed.append("M08_2d_pure_rr_E_hi_deflated")

    # M09: Zero out 2D massive YM Rayleigh-Ritz trial vector (zero-norm division guard)
    def m09(d):
        rr = d["massive_YM_m1_g1"]["unconditional_2d_hermite_rr_cert"]
        rr["trial_vector"] = ["0" for _ in rr["trial_vector"]]

    td = with_mutated_json(RESULTS_DIR, "ym_2d_certs.json", m09)
    try:
        assert_both_reject("M09_2d_rr_zero_trial_vector", c_bin, td)
    finally:
        shutil.rmtree(td)
    passed.append("M09_2d_rr_zero_trial_vector")

    # M10: Inflate 1D quartic_g1 KMS dual E_lo
    def m10(d):
        dc = d["quartic_g1"]["unconditional_kms_dual_cert"]
        dc["E_lo"] = yme.frac_to_str(yme.str_to_frac(dc["E_lo"]) + Fraction(1, 1000000))

    td = with_mutated_json(RESULTS_DIR, "brackets_1d_certs.json", m10)
    try:
        assert_both_reject("M10_1d_quartic_E_lo_inflated", c_bin, td)
    finally:
        shutil.rmtree(td)
    passed.append("M10_1d_quartic_E_lo_inflated")

    # M11: Tamper 1D double_well_mu-5 odd Hermite RR E_hi
    def m11(d):
        rr = d["double_well_mu-5"]["unconditional_E1_hermite_rr_cert"]
        rr["E_hi"] = yme.frac_to_str(yme.str_to_frac(rr["E_hi"]) - Fraction(1, 1000000))

    td = with_mutated_json(RESULTS_DIR, "brackets_1d_certs.json", m11)
    try:
        assert_both_reject("M11_1d_dw_odd_rr_E1_hi_deflated", c_bin, td)
    finally:
        shutil.rmtree(td)
    passed.append("M11_1d_dw_odd_rr_E1_hi_deflated")

    # M12: Flip exact_pd verdict on a 1D cliff verification sample
    def m12(d):
        d["exact_verify_samples"][0]["exact_pd"] = not bool(d["exact_verify_samples"][0]["exact_pd"])

    td = with_mutated_json(RESULTS_DIR, "ortho_1d_cliff_audit.json", m12)
    try:
        assert_both_reject("M12_1d_cliff_sample_pd_flip", c_bin, td)
    finally:
        shutil.rmtree(td)
    passed.append("M12_1d_cliff_sample_pd_flip")

    # M13: Shift 1D K=22 E1 feasible witness into forbidden tunneling gap
    def m13(d):
        w = d["double_well_mu-5"]["tunneling_K22_E1_island"]["feasible_witnesses"][0]
        w["E"] = "-333/100"

    td = with_mutated_json(RESULTS_DIR, "brackets_1d_certs.json", m13)
    try:
        assert_both_reject("M13_1d_K22_E1_witness_in_gap", c_bin, td)
    finally:
        shutil.rmtree(td)
    passed.append("M13_1d_K22_E1_witness_in_gap")

    # M14: Shift 1D K=20 tunneling gap infeasible witness onto ground state E_0
    def m14(d):
        gw = d["double_well_mu-5"]["tunneling_K22_E1_island"]["gap_ridge_infeasible_witnesses"][0]
        gw["E"] = "-85253569/25000000"
        gw["m2"] = "202444913/100000000"

    td = with_mutated_json(RESULTS_DIR, "brackets_1d_certs.json", m14)
    try:
        assert_both_reject("M14_1d_K20_gap_witness_at_E0", c_bin, td)
    finally:
        shutil.rmtree(td)
    passed.append("M14_1d_K20_gap_witness_at_E0")

    # M15: Perturb 1D Bareiss benchmark pivot bit-width by +1 bit
    def m15(d):
        d["rows"][-1]["graded_max_piv_bits_even"] = int(d["rows"][-1]["graded_max_piv_bits_even"]) + 1

    td = with_mutated_json(RESULTS_DIR, "bareiss_1d_benchmarks.json", m15)
    try:
        assert_both_reject("M15_1d_bareiss_bitwidth_plus1", c_bin, td)
    finally:
        shutil.rmtree(td)
    passed.append("M15_1d_bareiss_bitwidth_plus1")

    # M16: Flip exact_pd verdict on a 2D D4 position-moment sample
    def m16(d):
        s = d["position_moment_audit"]["exact_verify_samples"][-1]
        s["exact_pd"] = not bool(s["exact_pd"])

    td = with_mutated_json(RESULTS_DIR, "ym_2d_fp64_audit.json", m16)
    try:
        assert_both_reject("M16_2d_pos_sample_pd_flip", c_bin, td)
    finally:
        shutil.rmtree(td)
    passed.append("M16_2d_pos_sample_pd_flip")

    # M17: Inject decimal float string ("1.5") into rational certificate field
    def m17(d):
        d["massive_YM_m1_g1"]["unconditional_2d_hermite_rr_cert"]["omega"] = "1.5"

    td = with_mutated_json(RESULTS_DIR, "ym_2d_certs.json", m17)
    try:
        assert_both_reject("M17_decimal_string_rejected", c_bin, td)
    finally:
        shutil.rmtree(td)
    passed.append("M17_decimal_string_rejected")

    # M18: Direct exact algebraic self-checks (2D Weyl Virial commutator identity,
    #      congruence invariance on PD & indefinite matrices, global vs graded Bareiss == LDL^T)
    H_pure = yme.build_H_2d(Fraction(0, 1), Fraction(1, 1))
    # Dilation generator D = x D_x + y D_y (in D_x = d/dx convention: p_x = -i D_x, [D_x, x] = 1)
    # Exact algebraic check: [H, x D_x + y D_y] = -2*(D_x^2 + D_y^2) - 4*g*x^2 y^2 = 2*(p_x^2 + p_y^2) - 4*g*x^2 y^2
    # Notice in real Weyl monomials (a,b,c,d) = x^a y^b D_x^c D_y^d:
    # H_pure = -D_x^2 - D_y^2 + x^2 y^2; Dil = x D_x + y D_y.
    Dil = {(1, 0, 1, 0): Fraction(1, 1), (0, 1, 0, 1): Fraction(1, 1)}
    comm = yme.poly_add_2d(yme.poly_mul_2d(H_pure, Dil), yme.poly_mul_2d(Dil, H_pure), Fraction(-1, 1))
    expected_comm = {
        (0, 0, 2, 0): Fraction(-2, 1),
        (0, 0, 0, 2): Fraction(-2, 1),
        (2, 2, 0, 0): Fraction(-4, 1),
    }
    if comm != expected_comm:
        fail(f"[M18] Pure 2D YM Weyl dilation commutator mismatch: got {comm}, expected {expected_comm}")
    # Also check massive m^2=1, g=1: [H, Dil] = -2 D_x^2 - 2 D_y^2 - 2 x^2 - 2 y^2 - 4 x^2 y^2
    H_mass = yme.build_H_2d(Fraction(1, 1), Fraction(1, 1))
    comm_m = yme.poly_add_2d(yme.poly_mul_2d(H_mass, Dil), yme.poly_mul_2d(Dil, H_mass), Fraction(-1, 1))
    expected_comm_m = {
        (0, 0, 2, 0): Fraction(-2, 1),
        (0, 0, 0, 2): Fraction(-2, 1),
        (2, 0, 0, 0): Fraction(-2, 1),
        (0, 2, 0, 0): Fraction(-2, 1),
        (2, 2, 0, 0): Fraction(-4, 1),
    }
    if comm_m != expected_comm_m:
        fail(f"[M18] Massive 2D YM Weyl dilation commutator mismatch: got {comm_m}")

    # Synthetic PD and indefinite 4x4 congruence invariance + Bareiss vs LDL^T agreement
    M_pd = [
        [Fraction(4, 1), Fraction(1, 3), Fraction(0, 1), Fraction(1, 5)],
        [Fraction(1, 3), Fraction(5, 2), Fraction(1, 7), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 7), Fraction(3, 1), Fraction(1, 2)],
        [Fraction(1, 5), Fraction(0, 1), Fraction(1, 2), Fraction(7, 3)],
    ]
    M_indef = copy.deepcopy(M_pd)
    M_indef[2][2] = Fraction(-1, 10)
    C_inv = yme.hermite_basis(3, Fraction(1, 2), "isqrt")
    for mat, expect in ((M_pd, True), (M_indef, False)):
        g1 = yme.exact_bareiss_pd(mat)[0]
        g2 = yme.graded_diag_bareiss_pd(mat)[0]
        g3 = yme.exact_ldlt_strict_pd(mat)[0]
        Mc = yme.mat_congruence_q(C_inv, mat)
        c1 = yme.exact_bareiss_pd(Mc)[0]
        c2 = yme.graded_diag_bareiss_pd(Mc)[0]
        c3 = yme.exact_ldlt_strict_pd(Mc)[0]
        if not (g1 == g2 == g3 == c1 == c2 == c3 == expect):
            fail(f"[M18] Congruence/Bareiss/LDLT disagreement: expect={expect}, got {(g1,g2,g3,c1,c2,c3)}")
    passed.append("M18_exact_weyl_virial_and_congruence_unit_checks")

    # The following controls check target binding before certificate arithmetic.
    # Each must fail on a named parameter/count mismatch, not an unrelated later check.
    controls = (
        ("M19_quartic_rr_coefficient", "brackets_1d_certs.json",
         lambda d: d["quartic_g1"]["unconditional_hermite_rr_cert"].update(mu="2"), "parameter mismatch"),
        ("M20_odd_observable_parity", "brackets_1d_certs.json",
         lambda d: d["double_well_mu-5"]["unconditional_E1_hermite_rr_cert"].update(parity=0), "parameter mismatch"),
        ("M21_2d_dual_coefficient", "ym_2d_certs.json",
         lambda d: d["massive_YM_m1_g1"]["unconditional_dual_certs"][0].update(m2="0"), "parameter mismatch"),
        ("M22_2d_rr_coupling", "ym_2d_certs.json",
         lambda d: d["pure_YM_m0_g1"]["unconditional_2d_hermite_rr_cert"].update(g="2"), "parameter mismatch"),
        ("M23_empty_benchmark_rows", "bareiss_1d_benchmarks.json",
         lambda d: d.update(rows=[]), "count mismatch"),
        ("M24_empty_feasible_witnesses", "brackets_1d_certs.json",
         lambda d: d["double_well_mu-5"]["tunneling_K22_E1_island"].update(feasible_witnesses=[]), "count mismatch"),
    )
    for name, filename, mutator, expected in controls:
        td = with_mutated_json(RESULTS_DIR, filename, mutator)
        try:
            assert_both_reject(name, c_bin, td, expected)
        finally:
            shutil.rmtree(td)
        passed.append(name)

    print(f"YM_ORTHO_MUTATIONS_OK (passed={len(passed)}/24: {', '.join(passed)})")


def main():
    parser = argparse.ArgumentParser(description="Strict 24-mutation/check test suite for Yang-Mills & Orthogonal Bootstrap")
    parser.add_argument("--c-bin", type=Path, default=None, help="Path to compiled ym_ortho_cert binary")
    args = parser.parse_args()
    if args.c_bin is not None:
        run_mutations(args.c_bin)
        return
    with tempfile.TemporaryDirectory(prefix="ym_cbuild_") as td:
        c_bin = Path(td) / "ym_ortho_cert"
        subprocess.run(
            ["cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-o", str(c_bin), str(C_SRC)],
            check=True,
        )
        run_mutations(c_bin)


if __name__ == "__main__":
    main()
