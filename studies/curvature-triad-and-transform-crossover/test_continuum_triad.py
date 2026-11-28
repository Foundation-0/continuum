#!/usr/bin/env python3
"""Must-fail R5, AST-hygiene, leak-free, and 3x -I isolated verification suite
for studies/curvature-triad-and-transform-crossover.

Zero bare asserts, zero stdout on pass, passes under -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

import ast
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest


STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import exact_triad_witnesses as etw  # noqa: E402
import verify_continuum_triad as vct  # noqa: E402


EXACT_PATH = STUDY_DIR / "exact_triad_witnesses.py"
VERIFIER_PATH = STUDY_DIR / "verify_continuum_triad.py"
TEST_PATH = Path(__file__).resolve()


def _copy_writable(src: Path, dst: Path) -> None:
    shutil.copy2(src, dst)
    os.chmod(dst, 0o644)


def _resign_receipt(doc: dict) -> dict:
    unsigned = {k: v for k, v in doc.items() if k not in ("payload_sha256", "certificate_sha256")}
    doc["payload_sha256"] = etw.sha256_bytes(etw.canonical_json_bytes(unsigned))
    with_p = dict(unsigned)
    with_p["payload_sha256"] = doc["payload_sha256"]
    doc["certificate_sha256"] = etw.sha256_bytes(etw.canonical_json_bytes(with_p))
    return doc


class TestContinuumTriadHygieneAndZeroLeaks(unittest.TestCase):
    """Static AST hygiene, exact-module zero-float/zero-div enforcement, and leak scanning."""

    def test_zero_bare_asserts_and_exact_module_zero_float_zero_div(self) -> None:
        forbidden_attrs = {
            "log", "log2", "log10", "log1p", "sin", "cos", "tan",
            "asin", "acos", "atan", "sqrt", "exp", "pow",
        }
        for py_path in (EXACT_PATH, VERIFIER_PATH, TEST_PATH):
            src = etw.read_strict_utf8_text(py_path)
            tree = ast.parse(src, filename=py_path.name)
            for node in ast.walk(tree):
                self.assertNotIsInstance(node, ast.Assert, f"bare assert forbidden in {py_path.name}")
                if py_path == EXACT_PATH:
                    if isinstance(node, ast.Constant):
                        self.assertIsNot(type(node.value), float, f"float literal in exact_triad_witnesses.py:{getattr(node, 'lineno', 0)}")
                    self.assertNotIsInstance(node, ast.Div, f"ast.Div forbidden in exact_triad_witnesses.py:{getattr(node, 'lineno', 0)}")
                    if isinstance(node, ast.Import):
                        for alias in node.names:
                            self.assertNotIn(alias.name, ("math", "cmath", "random", "numpy", "scipy", "torch"))
                    if isinstance(node, ast.ImportFrom):
                        self.assertNotIn(node.module, ("math", "cmath", "random", "numpy", "scipy", "torch"))
                    if isinstance(node, ast.Call):
                        if isinstance(node.func, ast.Name):
                            self.assertNotEqual(node.func.id, "float")
                        if isinstance(node.func, ast.Attribute):
                            self.assertNotIn(node.func.attr, forbidden_attrs)

    def test_zero_internal_ids_and_zero_host_leaks(self) -> None:
        banned_tokens = (
            "/" + "home" + "/",
            "/" + "Users" + "/",
            "Track " + "S",
            "EXP-" + "Q",
            "KG-" + "MC",
            "KG-" + "CHEM",
            "KG-" + "WAVE",
            "SOP-" + "14",
            "SOP-" + "15",
            "SOP-" + "16",
            "CS-" + "09",
            "CS-" + "25",
            "AUDIT-" + "0",
            "AUDIT-" + "1",
            "shipper-" + "f0",
        )
        regex_banned = re.compile(r"\bS1[89]\d\b|\btrack-s\d+|#4[89]\d{2}\b", re.IGNORECASE)
        for p in sorted(STUDY_DIR.rglob("*")):
            if p.is_dir():
                continue
            self.assertFalse(p.is_symlink(), f"symlink forbidden: {p.name}")
            self.assertNotEqual(p.suffix, ".pyc")
            text = etw.read_strict_utf8_text(p)
            for tok in banned_tokens:
                self.assertNotIn(tok, text, f"forbidden token {tok!r} in {p.name}")
            self.assertIsNone(regex_banned.search(text), f"forbidden internal id pattern in {p.name}")


class TestSafeIOAndStrictJSONRefusals(unittest.TestCase):
    """R5 negative controls for O_NOFOLLOW, fstat, CRLF, BOM, and strict JSON."""

    def test_io_and_json_refusal_controls(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            target = tdir / "real.json"
            target.write_text("{}", encoding="utf-8", newline="\n")
            sym = tdir / "link.json"
            sym.symlink_to(target)
            with self.assertRaises(etw.TriadError) as ctx_sym:
                etw.read_regular_bytes_capped(sym)
            self.assertEqual(ctx_sym.exception.code, "UNSAFE_FILE")

            crlf = tdir / "crlf.txt"
            crlf.write_bytes(b"a\r\nb\n")
            with self.assertRaises(etw.TriadError) as ctx_crlf:
                etw.read_strict_utf8_text(crlf)
            self.assertEqual(ctx_crlf.exception.code, "CRLF_FORBIDDEN")

            with self.assertRaises(etw.TriadError) as ctx_dup:
                etw.strict_json_loads('{"x": 1, "x": 2}')
            self.assertEqual(ctx_dup.exception.code, "JSON_DUP_KEY")

            with self.assertRaises(etw.TriadError) as ctx_inf:
                etw.strict_json_loads('{"x": Infinity}')
            self.assertEqual(ctx_inf.exception.code, "JSON_NONFINITE")


class TestExactTriadAndReceiptTamperControls(unittest.TestCase):
    """R5 must-fail controls for pure-Q curvature triad and committed JSON receipt."""

    def test_exact_triad_witnesses_and_negatives(self) -> None:
        res = etw.run_all_exact_witnesses(run_tamper_controls=True)
        self.assertTrue(res["pure_q_zero_float"])
        self.assertEqual(res["r5_tamper_kills_count"], 6)
        self.assertEqual(res["cat_minus1_ultrametric"]["padic_z8_gromov_delta_q"], "0")
        self.assertEqual(res["cat_minus1_ultrametric"]["c4_cycle_gromov_delta_q"], "1")
        self.assertEqual(res["cat_minus1_ultrametric"]["kozyrev_vladimirov_eigenfunctions_verified"], 78)
        self.assertEqual(res["cat_0_euclidean_and_tensor"]["cat0_tripod"]["det_G"], -4)
        self.assertEqual(res["cat_plus1_s3_and_kirchhoff"]["cat1_s3_orth_excess_pi2_sq"], "1/4")
        self.assertEqual(res["cat_plus1_s3_and_kirchhoff"]["cat1_s3_anti_excess_pi2_sq"], "4")
        self.assertEqual(res["cat_plus1_s3_and_kirchhoff"]["kirchhoff_tree_vs_loop_cut_survival"], ["0", "1/2"])
        self.assertEqual(res["transform_basis_separations"]["had16_3_minimax_t6_q"], "-3/7")

        # Kirchhoff negative current-sum imbalance refusal
        with self.assertRaises(etw.TriadError) as ctx_k:
            etw.solve_kirchhoff_exact_q(2, [(0, 1, Fraction(1, 1))], (Fraction(1, 1), Fraction(0, 1)))
        self.assertEqual(ctx_k.exception.code, "KIRCHHOFF_SUM")

    def test_committed_receipt_valid_and_refuses_tampering(self) -> None:
        loaded = vct.check_receipt_file(vct.DEFAULT_RECEIPT_PATH)
        self.assertTrue(loaded["overall_passed"])

        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            copy_p = tdir / "receipt.json"
            _copy_writable(vct.DEFAULT_RECEIPT_PATH, copy_p)

            forged = json.loads(copy_p.read_text(encoding="utf-8"))
            forged["empirical_continuum_benchmarks"]["non_acoustic_field_continuum_9_of_9"]["datasets_passed_p_lt_001"] = 7
            forged = _resign_receipt(forged)
            copy_p.write_text(vct.format_canonical_receipt_json(loaded), encoding="utf-8", newline="\n")
            copy_p.write_text(json.dumps(forged, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
            with self.assertRaises(etw.TriadError) as ctx_drift:
                vct.check_receipt_file(copy_p)
            self.assertEqual(ctx_drift.exception.code, "RECEIPT_DRIFT")

            out_buf = io.StringIO()
            err_buf = io.StringIO()
            with redirect_stdout(out_buf), redirect_stderr(err_buf):
                rc_bad = vct.main(["--check", "--cert-path", str(copy_p)])
            self.assertEqual(rc_bad, 2)
            self.assertIn("FAIL RECEIPT_DRIFT", err_buf.getvalue())

            gen_p = tdir / "fresh.json"
            with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                rc_w = vct.main(["--write", "--cert-path", str(gen_p)])
            self.assertEqual(rc_w, 0)
            with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                rc_c = vct.main(["--check", "--cert-path", str(gen_p)])
            self.assertEqual(rc_c, 0)

    def test_three_mode_cli_parity(self) -> None:
        outputs: list[bytes] = []
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            proc = subprocess.run(
                [sys.executable, *flags, str(VERIFIER_PATH), "--check"],
                cwd=str(STUDY_DIR),
                capture_output=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr.decode("utf-8", "replace"))
            outputs.append(proc.stdout)
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(outputs[0], outputs[2])


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    buf = io.StringIO()
    res = unittest.TextTestRunner(stream=buf, verbosity=0).run(suite)
    if not res.wasSuccessful():
        sys.stderr.write(buf.getvalue())
        raise SystemExit(1)
    raise SystemExit(0)
