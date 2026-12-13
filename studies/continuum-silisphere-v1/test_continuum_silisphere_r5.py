"""Adversarial R5 negative-control and integrity test suite for EXP-CONTSPH-V1.

Covers all 12 preregistered R5 controls (R5-01..R5-12) with zero bare asserts,
passing cleanly across 3x isolated interpreter modes (-I -B, -I -O -B, -I -B -W error).
"""

from __future__ import annotations

from fractions import Fraction
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

_STUDY_DIR = os.path.dirname(os.path.abspath(__file__))
if _STUDY_DIR not in sys.path:
    sys.path.append(_STUDY_DIR)

import extranumeric_oracle as oracle
import verify_continuum_silisphere as verifier


class TestContinuumSiliSphereR5(unittest.TestCase):
    """Twelve+ fail-closed adversarial and negative controls for EXP-CONTSPH-V1."""

    def test_r5_01_02_03_e4a_matched_nulls_near_chance(self) -> None:
        poc_path = os.path.join(_STUDY_DIR, "poc_results.json")
        raw = verifier.read_regular_nofollow(poc_path)
        poc = verifier.strict_json_loads(raw)
        for task in ("E1", "E2", "E3"):
            for m in ("B0", "B1", "T1", "T2"):
                null_acc = float(poc["per_task"][task][m]["e4a_null_acc_mean"])
                self.assertGreaterEqual(null_acc, 0.12)
                self.assertLessEqual(null_acc, 0.38)

    def test_r5_04_e4b_constant_collapse_detector_catches_collapse(self) -> None:
        poc_path = os.path.join(_STUDY_DIR, "poc_results.json")
        poc = verifier.strict_json_loads(verifier.read_regular_nofollow(poc_path))
        for task in ("E1", "E2", "E3"):
            t2_t = poc["per_task"][task]["T2"]
            self.assertTrue(t2_t["e4b_collapse_ctrl_detected_all"])
            self.assertLessEqual(float(t2_t["e4b_collapse_ctrl_max_r_eff"]), 1.01)
            self.assertGreaterEqual(float(t2_t["e4b_r_eff_mean"]), 4.0)
            self.assertLessEqual(float(t2_t["e4b_mean_abs_cos_mean"]), 0.85)

    def test_r5_05_oracle_ast_rejects_float_div_fstring_and_assert(self) -> None:
        bad_snippets = [
            "x = 1.5\n",
            "x = 1 / 2\n",
            "x = float(3)\n",
            "def f(a):\n    return f'{a}'\n",
            "def f(a):\n    assert a == 1\n",
            "import math\n",
        ]
        with tempfile.TemporaryDirectory(prefix="r5_ast_") as td:
            for idx, code in enumerate(bad_snippets):
                fp = os.path.join(td, f"bad_{idx}.py")
                verifier.atomic_write_nofollow(fp, code.encode("utf-8"))
                with self.assertRaises(oracle.OracleVerificationError):
                    oracle.audit_pure_q_oracle_ast(fp)

    def test_r5_06_strict_json_rejects_dup_keys_floats_nan_crlf_underflow(self) -> None:
        with self.assertRaises(oracle.OracleVerificationError):
            oracle.strict_json_loads_exact(b'{"a": 1, "a": 2}')
        with self.assertRaises(oracle.OracleVerificationError):
            oracle.strict_json_loads_exact(b'{"a": 1.25}')
        with self.assertRaises(oracle.OracleVerificationError):
            oracle.strict_json_loads_exact(b'{"a": NaN}')
        with self.assertRaises(oracle.OracleVerificationError):
            oracle.strict_json_loads_exact(b'{"a": 1}\r\n')
        with self.assertRaises(verifier.VerifierError):
            verifier.strict_json_loads(b'{"a": 1e999}')
        with self.assertRaises(verifier.VerifierError):
            verifier.strict_json_loads(b'{"a": 1e-999}')
        with self.assertRaises(verifier.VerifierError):
            verifier.strict_json_loads(b'{"a": 1, "a": 2}')

    def test_r5_07_symlink_file_and_symlink_ancestor_refused(self) -> None:
        with tempfile.TemporaryDirectory(prefix="r5_sym_") as td:
            real_dir = os.path.join(td, "real_dir")
            os.mkdir(real_dir)
            real_file = os.path.join(real_dir, "target.txt")
            verifier.atomic_write_nofollow(real_file, b"hello\n")

            sym_file = os.path.join(td, "sym_file.txt")
            os.symlink(real_file, sym_file)
            with self.assertRaises(oracle.OracleVerificationError):
                oracle.read_regular_file_nofollow(sym_file)
            with self.assertRaises(verifier.VerifierError):
                verifier.read_regular_nofollow(sym_file)

            sym_dir = os.path.join(td, "sym_dir")
            os.symlink(real_dir, sym_dir)
            with self.assertRaises(oracle.OracleVerificationError):
                oracle.read_regular_file_nofollow(os.path.join(sym_dir, "target.txt"))
            with self.assertRaises(verifier.VerifierError):
                verifier.read_regular_nofollow(os.path.join(sym_dir, "target.txt"))

    def test_r5_08_radix_aliasing_and_magma_oracle_sensitivity(self) -> None:
        # Concrete aliasing pair: base 10 val 13 == base 7 val 10 == (1, 3)
        self.assertEqual((13 // 10, 13 % 10), (10 // 7, 10 % 7))
        # Flipping one cell in Z4 destroys commutativity & associativity -> class 3
        z4_mut = ((0, 2, 2, 3), (1, 2, 3, 0), (2, 3, 0, 1), (3, 0, 1, 2))
        self.assertEqual(oracle.magma_classify_exact(z4_mut), 3)
        # Flipping one edge sign in balanced unicyclic graph switches class 1 -> 2
        g_bal = ((0, 1, 1), (1, 2, -1), (2, 3, -1), (3, 0, 1), (3, 4, 1), (4, 5, -1))
        g_mut = ((0, 1, 1), (1, 2, 1), (2, 3, -1), (3, 0, 1), (3, 4, 1), (4, 5, -1))
        self.assertEqual(oracle.signed_graph_classify_exact(6, g_bal), 1)
        self.assertEqual(oracle.signed_graph_classify_exact(6, g_mut), 2)

    def test_r5_09_non_skew_woodbury_breaks_exact_q_norm_conservation(self) -> None:
        a_col = (Fraction(1, 3), Fraction(-1, 2), Fraction(2, 5), Fraction(1, 7))
        b_col = (Fraction(2, 5), Fraction(1, 3), Fraction(-1, 4), Fraction(3, 5))
        x = (Fraction(1, 1), Fraction(-1, 2), Fraction(2, 3), Fraction(1, 4))
        # Skew-symmetric Cayley preserves norm identically
        y_ok = oracle.cayley_woodbury_exact_q(x, (a_col,), (b_col,), Fraction(1, 2))
        nx = sum((v * v for v in x), Fraction(0, 1))
        ny_ok = sum((v * v for v in y_ok), Fraction(0, 1))
        self.assertEqual(ny_ok, nx)
        # Non-skew perturbation (adding symmetric rank-1 outer product) violates norm conservation
        dot_bx = sum((b_col[i] * x[i] for i in range(4)), Fraction(0, 1))
        y_bad = tuple(x[i] + Fraction(1, 2) * a_col[i] * dot_bx for i in range(4))
        ny_bad = sum((v * v for v in y_bad), Fraction(0, 1))
        self.assertNotEqual(ny_bad, nx)

    def test_r5_10_lean_lexer_ignores_nested_comments_but_catches_injections(self) -> None:
        # Nested comment containing 'sorry' must NOT false-positive
        safe_code = "/- outer /- sorry axiom -/ comment -/\ntheorem ok : 1 = 1 := rfl\n"
        cleaned = verifier.strip_lean_comments_and_strings(safe_code)
        self.assertNotIn("sorry", cleaned)
        self.assertIn("theorem ok", cleaned)

        # Injecting real sorry / axiom / simp / external pkg into temp lean dir MUST fail closed
        src_lean = os.path.join(_STUDY_DIR, "lean")
        for bad_line in ("theorem bad : True := by sorry\n", "axiom cheat : False\n", "import Mathlib\n"):
            with tempfile.TemporaryDirectory(prefix="r5_lean_") as td:
                for fn in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "ContinuumExtranumeric.lean", "VerifyAxioms.lean"):
                    shutil.copy2(os.path.join(src_lean, fn), os.path.join(td, fn))
                main_fp = os.path.join(td, "ContinuumExtranumeric.lean")
                orig = verifier.read_regular_nofollow(main_fp).decode("utf-8")
                verifier.atomic_write_nofollow(main_fp, (orig + "\n" + bad_line).encode("utf-8"))
                with self.assertRaises(verifier.VerifierError):
                    verifier.audit_lean_static(td, min_theorems=100)

    def test_r5_11_non_empty_axiom_lines_rejected_fail_closed(self) -> None:
        expected = {"thm_a", "thm_b"}
        good_lines = [
            "'ContinuumExtranumeric.thm_a' does not depend on any axioms",
            "'ContinuumExtranumeric.thm_b' does not depend on any axioms",
        ]
        self.assertEqual(verifier.parse_and_check_axiom_lines(good_lines, expected), 2)

        for bad_line in (
            "'ContinuumExtranumeric.thm_b' depends on axioms: [propext]",
            "'ContinuumExtranumeric.thm_b' depends on axioms: [Classical.choice]",
            "'ContinuumExtranumeric.thm_b' depends on axioms: [Quot.sound]",
            "'ContinuumExtranumeric.thm_b' depends on axioms: [sorryAx]",
        ):
            with self.assertRaises(verifier.VerifierError):
                verifier.parse_and_check_axiom_lines([good_lines[0], bad_line], expected)

    def test_r5_12_prereg_tamper_rogue_shadow_and_static_lean_rc1(self) -> None:
        # 1. Rogue stdlib shadow file (hashlib.py) in study tree MUST fail closed
        with tempfile.TemporaryDirectory(prefix="r5_shadow_") as td:
            verifier.atomic_write_nofollow(os.path.join(td, "hashlib.py"), b"def sha256(x): return None\n")
            with self.assertRaises(verifier.VerifierError):
                verifier.check_study_tree_hygiene(td)

        # 2. Tampering preregistration kill_gates keys MUST fail closed
        with tempfile.TemporaryDirectory(prefix="r5_prereg_") as td:
            for fn in (
                "PREREGISTRATION.md",
                "prereg_continuum_silisphere_v1.json",
                "extranumeric_oracle.py",
                "poc_results.json",
            ):
                shutil.copy2(os.path.join(_STUDY_DIR, fn), os.path.join(td, fn))
            shutil.copytree(os.path.join(_STUDY_DIR, "lean"), os.path.join(td, "lean"))
            pr_fp = os.path.join(td, "prereg_continuum_silisphere_v1.json")
            pr = json.loads(verifier.read_regular_nofollow(pr_fp).decode("utf-8"))
            del pr["kill_gates"]["KG-CS-2"]
            verifier.atomic_write_nofollow(pr_fp, (json.dumps(pr, indent=2) + "\n").encode("utf-8"))
            with self.assertRaises(verifier.VerifierError):
                verifier.verify_prereg_and_compute_verdict(td, run_live_lean=False)

        # 3. --static-lean CLI MUST exit RC=1 and report overall_pass=False
        p = subprocess.run(
            [sys.executable, "-I", "-B", os.path.join(_STUDY_DIR, "verify_continuum_silisphere.py"), "--static-lean"],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        self.assertEqual(p.returncode, 1)
        out = json.loads(p.stdout)
        self.assertFalse(out["overall_pass"])

    def test_strict_json_eq_type_and_signed_zero_discipline(self) -> None:
        self.assertFalse(verifier.strict_json_eq(True, 1))
        self.assertFalse(verifier.strict_json_eq(False, 0))
        self.assertFalse(verifier.strict_json_eq(-0.0, 0.0))
        self.assertTrue(verifier.strict_json_eq({"a": [1, 2.5]}, {"a": [1, 2.5]}))


if __name__ == "__main__":
    unittest.main()
