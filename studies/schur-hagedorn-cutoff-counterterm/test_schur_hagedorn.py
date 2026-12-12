#!/usr/bin/env python3
"""Assertion-free R5 tamper-refusal, AST-hygiene, docs-parity, and 3x -I suite
for studies/schur-hagedorn-cutoff-counterterm.

Zero floats, zero ast.Div, zero ast.Pow, zero bare asserts, zero stdout bytes on pass.
"""
from __future__ import annotations

from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock


STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import verify_schur_hagedorn as vsh  # noqa: E402


VERIFIER_PATH = STUDY_DIR.joinpath("verify_schur_hagedorn.py")
TEST_PATH = Path(__file__).resolve()
WORKFLOW_PATH = STUDY_DIR.parent.parent.joinpath(".github", "workflows", "verify-schur-hagedorn.yml")


def _copy_writable(src, dst):
    shutil.copy2(src, dst)
    os.chmod(dst, 0o644)


def _resign_certificate(doc):
    unsigned = {k: v for k, v in doc.items() if k not in ("payload_sha256", "certificate_sha256")}
    doc["payload_sha256"] = vsh.sha256_bytes(vsh.canonical_json_bytes(unsigned))
    with_p = dict(unsigned)
    with_p["payload_sha256"] = doc["payload_sha256"]
    doc["certificate_sha256"] = vsh.sha256_bytes(vsh.canonical_json_bytes(with_p))
    return doc


def _copy_study_to_dir(dst_dir):
    for fn in (
        "verify_schur_hagedorn.py",
        "test_schur_hagedorn.py",
        "schur_hagedorn_certificate.json",
        "README.md",
        "REPORT.md",
    ):
        _copy_writable(STUDY_DIR.joinpath(fn), dst_dir.joinpath(fn))


class TestAstHygieneAndZeroLeaks(unittest.TestCase):
    """Static AST hygiene, pure-Z/Q enforcement, and zero internal-ID/path leak scans."""

    def test_both_scripts_pass_strict_pure_zq_ast_hygiene(self):
        for py_path in (VERIFIER_PATH, TEST_PATH):
            res = vsh.scan_python_ast_hygiene(py_path)
            self.assertEqual(res["float_consts"], 0)
            self.assertEqual(res["complex_consts"], 0)
            self.assertEqual(res["divs"], 0)
            self.assertEqual(res["pows"], 0)
            self.assertEqual(res["asserts"], 0)
            self.assertEqual(res["ann_assigns"], 0)
            self.assertEqual(res["named_exprs"], 0)
            self.assertEqual(res["banned_imports"], [])
            self.assertEqual(res["banned_calls"], [])

    def test_ast_scanner_rejects_every_forbidden_construct(self):
        slash = chr(47)
        star2 = "*" + "*"
        cases = (
            ("x = 1" + ".5\n", "AST_FLOAT_FOUND"),
            ("x = 1" + "j\n", "AST_COMPLEX_FOUND"),
            ("x = 4 " + slash + " 2\n", "AST_DIV_FOUND"),
            ("x = 2 " + star2 + " 3\n", "AST_POW_FOUND"),
            ("ass" + "ert True\n", "AST_ASSERT_FOUND"),
            ("x: int = 1\n", "AST_ANNASSIGN_FOUND"),
            ("if (x := 1):\n    pass\n", "AST_NAMEDEXPR_FOUND"),
            ("import m" + "ath\n", "AST_BANNED_IMPORT"),
            ("from m" + "ath import sqrt\n", "AST_BANNED_IMPORT"),
            ("from fractions import *\n", "AST_BANNED_IMPORT"),
            ("from . import m" + "ath\n", "AST_BANNED_IMPORT"),
            ("from .fractions import Fraction\n", "AST_BANNED_IMPORT"),
            ("x = fl" + "oat(1)\n", "AST_BANNED_CALL"),
            ("x = (1).__cl" + "ass__\n", "AST_BANNED_CALL"),
            ("from fractions import Fraction\nx = Fraction.from_fl" + "oat(1)\n", "AST_BANNED_CALL"),
            ("from fractions import Fraction\nF = Fraction\nx = F('1.5')\n", "AST_BANNED_CALL"),
            ("import fractions as fr\nx = fr.Fraction('1e-3')\n", "AST_BANNED_CALL"),
            ("from fractions import Fraction\nxs = [Fraction]\n", "AST_BANNED_CALL"),
            ("x = (lambda a: a)(1)\n", "AST_BANNED_CALL"),
            ("def f():\n    return 1\ndef f():\n    return 2\n", "AST_DUP_DEF"),
            ("if True:\n    def g():\n        pass\n    def g():\n        pass\n", "AST_DUP_DEF"),
        )
        with tempfile.TemporaryDirectory() as tmp:
            bad_py = Path(tmp).joinpath("sample.py")
            for snippet, err_code in cases:
                bad_py.write_text(snippet, encoding="utf-8", newline="\n")
                with self.assertRaises(vsh.SchurHagedornError) as ctx:
                    vsh.scan_python_ast_hygiene(bad_py)
                self.assertEqual(ctx.exception.code, err_code)

            ok_snippet = (
                "import re\n"
                "from fractions import Fraction\n"
                "P = re.compile(r'a')\n"
                "def ok(x):\n"
                "    return isinstance(x, (fl" + "oat, com" + "plex)) or isinstance(x, Fraction)\n"
            )
            bad_py.write_text(ok_snippet, encoding="utf-8", newline="\n")
            res = vsh.scan_python_ast_hygiene(bad_py)
            self.assertEqual(res["float_consts"], 0)

    def test_study_directory_and_workflow_hygiene_and_zero_internal_ids(self):
        repo_h = vsh.scan_study_hygiene(STUDY_DIR)
        self.assertEqual(repo_h["crlf_count"], 0)
        self.assertEqual(repo_h["pycache_count"], 0)
        self.assertEqual(repo_h["symlink_count"], 0)
        self.assertEqual(repo_h["leak_count"], 0)
        self.assertEqual(repo_h["internal_id_count"], 0)

        if WORKFLOW_PATH.is_file():
            wf_text = vsh.read_strict_utf8_text(WORKFLOW_PATH)
            vsh.scan_text_for_leaks(wf_text, WORKFLOW_PATH.name)

        slash = chr(47)
        with self.assertRaises(vsh.SchurHagedornError) as ctx_home:
            vsh.scan_text_for_leaks("path=" + slash + "ho" + "me" + slash + "alice" + slash + "x", "leak_probe")
        self.assertEqual(ctx_home.exception.code, "HOME_LEAK")

        for probe_tok in (
            "Tra" + "ck S" + "228",
            "S2" + "28",
            "EX" + "P-Q113a",
            "KG" + "-1",
            "SO" + "P-14",
            "CS" + "-09",
            "AUD" + "IT-TEST",
            "#" + "4123",
            "PRE" + "REGISTRATION",
            "STA" + "GE1_VERDICT",
            "coun" + "cil-x",
            "pro" + "be-y",
            "La" + "w5",
            "opt" + "ifab",
        ):
            with self.assertRaises(vsh.SchurHagedornError) as ctx_id:
                vsh.scan_text_for_leaks(probe_tok, "id_probe")
            self.assertEqual(ctx_id.exception.code, "INTERNAL_ID_LEAK")

        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            _copy_study_to_dir(tdir)
            self.assertEqual(vsh.scan_study_hygiene(tdir)["leak_count"], 0)

            pyc_dir = tdir.joinpath("__pycache__")
            pyc_dir.mkdir()
            with self.assertRaises(vsh.SchurHagedornError) as ctx_pc:
                vsh.scan_study_hygiene(tdir)
            self.assertEqual(ctx_pc.exception.code, "FORBIDDEN_PYCACHE")
            pyc_dir.rmdir()

            junk_pyc = tdir.joinpath("junk.pyc")
            junk_pyc.write_bytes(b"x")
            with self.assertRaises(vsh.SchurHagedornError) as ctx_ext:
                vsh.scan_study_hygiene(tdir)
            self.assertEqual(ctx_ext.exception.code, "FORBIDDEN_ARTIFACT_EXT")
            junk_pyc.unlink()

            elf_f = tdir.joinpath("bin_obj")
            elf_f.write_bytes(b"\x7fELF\x00\x00")
            with self.assertRaises(vsh.SchurHagedornError) as ctx_elf:
                vsh.scan_study_hygiene(tdir)
            self.assertEqual(ctx_elf.exception.code, "FORBIDDEN_ELF_BINARY")
            elf_f.unlink()

            sym = tdir.joinpath("sym_link")
            sym.symlink_to(tdir.joinpath("README.md"))
            with self.assertRaises(vsh.SchurHagedornError) as ctx_sym:
                vsh.scan_study_hygiene(tdir)
            self.assertEqual(ctx_sym.exception.code, "FORBIDDEN_SYMLINK")
            sym.unlink()

            tdir.joinpath("README.md").write_bytes(b"bad\r\n")
            with self.assertRaises(vsh.SchurHagedornError) as ctx_crlf:
                vsh.scan_study_hygiene(tdir)
            self.assertEqual(ctx_crlf.exception.code, "INPUT_CRLF")


class TestSafeIOAndStrictJSON(unittest.TestCase):
    """R5 negative controls for O_NOFOLLOW, fstat, CRLF, BOM, and float-free strict JSON."""

    def test_io_and_json_refusal_controls(self):
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            target = tdir.joinpath("real.json")
            target.write_text("{}", encoding="utf-8", newline="\n")
            sym = tdir.joinpath("link.json")
            sym.symlink_to(target)
            with self.assertRaises(vsh.SchurHagedornError) as ctx_sym:
                vsh.read_regular_bytes_capped(sym)
            self.assertEqual(ctx_sym.exception.code, "UNSAFE_FILE")

            with self.assertRaises(vsh.SchurHagedornError) as ctx_big:
                vsh.read_regular_bytes_capped(target, max_bytes=1)
            self.assertEqual(ctx_big.exception.code, "FILE_TOO_LARGE")

            bom_f = tdir.joinpath("bom.txt")
            bom_f.write_bytes(b"\xef\xbb\xbf{}")
            with self.assertRaises(vsh.SchurHagedornError) as ctx_bom:
                vsh.read_strict_utf8_text(bom_f)
            self.assertEqual(ctx_bom.exception.code, "BOM_FORBIDDEN")

            crlf = tdir.joinpath("crlf.txt")
            crlf.write_bytes(b"a\r\nb\n")
            with self.assertRaises(vsh.SchurHagedornError) as ctx_crlf:
                vsh.read_strict_utf8_text(crlf)
            self.assertEqual(ctx_crlf.exception.code, "CRLF_FORBIDDEN")

            bad_utf8 = tdir.joinpath("bad_utf8.txt")
            bad_utf8.write_bytes(b"\xff\xfe")
            with self.assertRaises(vsh.SchurHagedornError) as ctx_u8:
                vsh.read_strict_utf8_text(bad_utf8)
            self.assertEqual(ctx_u8.exception.code, "INVALID_UTF8")

        for raw_json, err_code in (
            ('{"x": 1, "x": 2}', "JSON_DUP_KEY"),
            ('{"x": 1' + '.5}', "JSON_FLOAT_FORBIDDEN"),
            ('{"x": Infinity}', "JSON_NONFINITE"),
            ('{"x": NaN}', "JSON_NONFINITE"),
            ('{"x": ' + "9" * 1100 + '}', "JSON_INVALID"),
        ):
            with self.assertRaises(vsh.SchurHagedornError) as ctx_j:
                vsh.strict_json_loads(raw_json)
            self.assertEqual(ctx_j.exception.code, err_code)

        with self.assertRaises(vsh.SchurHagedornError) as ctx_big_int:
            vsh.validate_strict_json_tree({"x": vsh.ipow(10, 1050)})
        self.assertEqual(ctx_big_int.exception.code, "JSON_INT_DIGITS")

        deep_obj = 1
        for _ in range(70):
            deep_obj = [deep_obj]
        with self.assertRaises(vsh.SchurHagedornError) as ctx_depth:
            vsh.validate_strict_json_tree(deep_obj)
        self.assertEqual(ctx_depth.exception.code, "JSON_DEPTH")

        with self.assertRaises(vsh.SchurHagedornError) as ctx_flt:
            vsh.validate_strict_json_tree({"a": json.loads("1" + ".5")})
        self.assertEqual(ctx_flt.exception.code, "JSON_FLOAT_OBJECT")

        with self.assertRaises(vsh.SchurHagedornError) as ctx_key:
            vsh.validate_strict_json_tree({1: "v"})
        self.assertEqual(ctx_key.exception.code, "JSON_NON_STR_KEY")

        with self.assertRaises(vsh.SchurHagedornError) as ctx_typ:
            vsh.validate_strict_json_tree({"q": Fraction(1, 2)})
        self.assertEqual(ctx_typ.exception.code, "JSON_UNSUPPORTED_TYPE")

    def test_exact_arithmetic_primitive_boundaries(self):
        self.assertTrue(vsh.is_strict_int(0))
        self.assertFalse(vsh.is_strict_int(True))
        self.assertFalse(vsh.strict_eq(True, 1))
        self.assertEqual(vsh.ipow(3, 4), 81)
        self.assertEqual(vsh.isqrt_exact(0), 0)
        self.assertEqual(vsh.isqrt_exact(1), 1)
        self.assertEqual(vsh.isqrt_exact(15), 3)
        self.assertEqual(vsh.isqrt_exact(16), 4)
        self.assertEqual(vsh.q_str(vsh.q_div(Fraction(3, 4), Fraction(2, 5))), "15/8")

        for bad_fn, err_code in (
            (lambda: vsh.q_new(1, 0), "Q_NEW_INVALID"),
            (lambda: vsh.q_new(True, 1), "Q_NEW_INVALID"),
            (lambda: vsh.ipow(2, -1), "IPOW_INVALID"),
            (lambda: vsh.isqrt_exact(-1), "ISQRT_INVALID"),
            (lambda: vsh.q_div(1, 0), "Q_DIV_ZERO"),
            (lambda: vsh.q_div("1", 2), "Q_DIV_LEFT_INVALID"),
            (lambda: vsh.q_div(1, "2"), "Q_DIV_RIGHT_INVALID"),
            (lambda: vsh.q_str(2), "Q_STR_INVALID"),
            (lambda: vsh.mat_mul_int([[1, 2]], [[1]]), "MAT_MUL_DIM"),
            (lambda: vsh.vec_dot_int([1], [1, 2]), "VEC_DOT_DIM"),
            (lambda: vsh.mat_pow_int([[1, 2]], 1), "MAT_POW_SQUARE"),
        ):
            with self.assertRaises(vsh.SchurHagedornError) as ctx:
                bad_fn()
            self.assertEqual(ctx.exception.code, err_code)


class TestExactWitnessSubcheckCoverage(unittest.TestCase):
    """Ensure every sub-check in every witness function is individually exercised by an adversarial input."""

    def test_all_positive_witnesses_and_r5_controls(self):
        r5 = vsh.run_r5_negative_controls()
        self.assertEqual(r5["killed"], 13)
        self.assertEqual(r5["total"], 13)
        self.assertEqual(r5["survived"], 0)

        # Eighth-turn orthogonal non-R8 order-4 rotation (M^4 = I, M^2 = -I, M^T M = I) must fail r4_neg_id & minimal_order_8
        rot4 = [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]
        with self.assertRaises(vsh.SchurHagedornError) as ctx_r4:
            vsh.verify_eighth_turn(r8_mat=rot4)
        self.assertIn("r4_neg_id", ctx_r4.exception.message)
        self.assertIn("minimal_order_8", ctx_r4.exception.message)

        neg_id4 = [[-1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, -1]]
        with self.assertRaises(vsh.SchurHagedornError) as ctx_ni:
            vsh.verify_eighth_turn(r8_mat=neg_id4)
        self.assertIn("minimal_order_8", ctx_ni.exception.message)

        with self.assertRaises(vsh.SchurHagedornError) as ctx_vecs:
            vsh.verify_eighth_turn(check_vectors=[[1, 0, 0, 0]])
        self.assertIn("inner_products_preserved", ctx_vecs.exception.message)

        # Hawking-Page Z[sqrt(3)] zero-denominator trap y=(1, 0) must fail denom_nonzero_in_qsqrt3
        with self.assertRaises(vsh.SchurHagedornError) as ctx_hp0:
            vsh.verify_zsqrt3_hawking_page(y_h=(1, 0), expected_x_h=(1, 0))
        self.assertIn("denom_nonzero_in_qsqrt3", ctx_hp0.exception.message)

        with self.assertRaises(vsh.SchurHagedornError) as ctx_xh:
            vsh.verify_zsqrt3_hawking_page(expected_x_h=(0, 0))
        self.assertIn("x_h_match", ctx_xh.exception.message)

        # PT-13 a2=0 guard
        with self.assertRaises(vsh.SchurHagedornError) as ctx_a2:
            vsh.verify_pt13_schur(a2=0)
        self.assertEqual(ctx_a2.exception.code, "PT13_A2_ZERO")

        # App. G Row 8 insufficient series truncation (u3_terms=1) and tight target overclaim
        with self.assertRaises(vsh.SchurHagedornError) as ctx_u3:
            vsh.verify_app_g_row8(u3_terms=1)
        self.assertEqual(ctx_u3.exception.code, "APP_G_ROW8_BOUND_FAIL")

        with self.assertRaises(vsh.SchurHagedornError) as ctx_tight:
            vsh.verify_app_g_row8(target_num=3477, target_den=1000)
        self.assertEqual(ctx_tight.exception.code, "APP_G_ROW8_BOUND_FAIL")

        # Hexagonal lattice domain guard
        with self.assertRaises(vsh.SchurHagedornError) as ctx_hb:
            vsh.verify_hex_lattice(scan_bound=3)
        self.assertEqual(ctx_hb.exception.code, "HEX_SCAN_BOUND_TOO_SMALL")

        # Cutoff counterterm max_j domain guard
        with self.assertRaises(vsh.SchurHagedornError) as ctx_mj:
            vsh.verify_cutoff_counterterm(max_j=0)
        self.assertEqual(ctx_mj.exception.code, "CUTOFF_MAXJ_INVALID")

        # Scope guard explicit transfers
        with self.assertRaises(vsh.SchurHagedornError) as ctx_thp:
            vsh.verify_scope_guard("thermal_hawking_page_truss_transfer")
        self.assertEqual(ctx_thp.exception.code, "SCOPE_FORBIDDEN_TRANSFER")


class TestRealLogicMutationTamperRefusal(unittest.TestCase):
    """Real R5 logic-mutation tests: mutating computation primitives or removing checks fails closed."""

    def test_mutated_computation_primitives_fail_build_certificate(self):
        # 1. Corrupt Z[sqrt(3)] multiplication (drop quadratic factor d=3 -> 2)
        orig_zmul = vsh.zsqrt_mul

        def bad_zmul(u, v, d):
            return orig_zmul(u, v, 2 if d == 3 else d)

        with mock.patch.object(vsh, "zsqrt_mul", bad_zmul):
            with self.assertRaises(vsh.SchurHagedornError):
                vsh.build_certificate(root=STUDY_DIR)

        # 2. Corrupt integer sqrt (off by +1)
        orig_isqrt = vsh.isqrt_exact

        def bad_isqrt(n):
            return orig_isqrt(n) + 1

        with mock.patch.object(vsh, "isqrt_exact", bad_isqrt):
            with self.assertRaises(vsh.SchurHagedornError):
                vsh.build_certificate(root=STUDY_DIR)

        # 3. Corrupt mat_vec_int (zero out first coordinate)
        orig_mvec = vsh.mat_vec_int

        def bad_mvec(a, v):
            res = orig_mvec(a, v)
            res[0] = 0
            return res

        with mock.patch.object(vsh, "mat_vec_int", bad_mvec):
            with self.assertRaises(vsh.SchurHagedornError):
                vsh.build_certificate(root=STUDY_DIR)

        # 4. Perturb evaluate_checks to return one False check -> build_certificate must refuse CHECKS_FAILED
        orig_eval = vsh.evaluate_checks

        def failing_eval(witnesses, r5, ast_h, repo_h):
            out = orig_eval(witnesses, r5, ast_h, repo_h)
            out["cutoff_counterterm_minus_4_3_and_res_minus_4_51"] = False
            return out

        with mock.patch.object(vsh, "evaluate_checks", failing_eval):
            with self.assertRaises(vsh.SchurHagedornError) as ctx_cf:
                vsh.build_certificate(root=STUDY_DIR)
            self.assertEqual(ctx_cf.exception.code, "CHECKS_FAILED")

    def test_source_logic_mutations_and_weakened_checks_are_caught(self):
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            _copy_study_to_dir(tdir)
            ver_p = tdir.joinpath("verify_schur_hagedorn.py")
            orig_src = ver_p.read_text(encoding="utf-8")

            # (a) Mutating real mathematical formulas/parameters in verify_schur_hagedorn.py must fail --check
            formula_mutations = (
                ('def verify_zsqrt3_hawking_page(y_h=(2, -1), expected_x_h=(7, -4)):', 'def verify_zsqrt3_hawking_page(y_h=(2, 1), expected_x_h=(7, 4)):'),
                ('ct = q_new(-4, 3) if counterterm_q is None else counterterm_q', 'ct = q_new(-1, 3) if counterterm_q is None else counterterm_q'),
                ('def verify_hex_lattice(sign_mn=1, scan_bound=5):', 'def verify_hex_lattice(sign_mn=-1, scan_bound=5):'),
                ('i0_lb = q_new(4) + 4 * l2 - 3 * u3', 'i0_lb = q_new(4) + 4 * l2 - 4 * u3'),
                ('inv_before = a2 * q4 + 4 * c3 * c3', 'inv_before = a2 * q4 + 3 * c3 * c3'),
            )
            env = dict(os.environ)
            env["PYTHONDONTWRITEBYTECODE"] = "1"
            for old_s, new_s in formula_mutations:
                self.assertIn(old_s, orig_src)
                mutated = orig_src.replace(old_s, new_s, 1)
                ver_p.write_text(mutated, encoding="utf-8", newline="\n")
                proc = subprocess.run(
                    [sys.executable, "-I", "-B", str(ver_p), "--check"],
                    cwd=str(tdir),
                    env=env,
                    capture_output=True,
                    check=False,
                )
                self.assertNotEqual(proc.returncode, 0, f"mutated verifier unexpectedly passed --check for {new_s}")

            # (b) Removing/weakening real guard checks in verify_schur_hagedorn.py must cause adversarial R5 controls to fail
            weakened_checks = (
                (
                    orig_src
                    .replace('"gram_orthogonal": strict_eq(gram, id4),', '"gram_orthogonal": True,', 1)
                    .replace('"inner_products_preserved": dots_ok,', '"inner_products_preserved": True,', 1)
                ),
                orig_src.replace('"scheme_invariance": inv_before == inv_after,', '"scheme_invariance": True,', 1),
                orig_src.replace('"norm_identity": id_ok,', '"norm_identity": True,', 1).replace('"shell_counts": strict_eq(shells, {"1": 6, "3": 6, "4": 6, "7": 12}),', '"shell_counts": True,', 1),
                orig_src.replace('"additive_cancel": renorm_o4 == h4,', '"additive_cancel": True,', 1)
                .replace('"mult_kernel_cancel": mult_grid_ok,', '"mult_kernel_cancel": True,', 1)
                .replace('"uv_residual_o1j": res_ok,', '"uv_residual_o1j": True,', 1),
            )
            for idx, weak_src in enumerate(weakened_checks):
                self.assertNotEqual(weak_src, orig_src)
                ver_p.write_text(weak_src, encoding="utf-8", newline="\n")
                proc = subprocess.run(
                    [
                        sys.executable,
                        "-I",
                        "-B",
                        "-c",
                        "import verify_schur_hagedorn as m; m.run_r5_negative_controls()",
                    ],
                    cwd=str(tdir),
                    env=env,
                    capture_output=True,
                    check=False,
                )
                self.assertNotEqual(proc.returncode, 0, f"weakened verifier #{idx} survived R5 negative controls")

    def test_cli_write_refuses_on_failed_check_and_writes_nothing(self):
        orig_eval = vsh.evaluate_checks

        def failing_eval(witnesses, r5, ast_h, repo_h):
            out = orig_eval(witnesses, r5, ast_h, repo_h)
            out["scope_guard_clean"] = False
            return out

        with tempfile.TemporaryDirectory() as tmp:
            out_p = Path(tmp).joinpath("never.json")
            err_buf = io.StringIO()
            with mock.patch.object(vsh, "evaluate_checks", failing_eval):
                with redirect_stdout(io.StringIO()), redirect_stderr(err_buf):
                    rc = vsh.main(["--write", "--cert-path", str(out_p)])
            self.assertEqual(rc, 2)
            self.assertIn("FAIL CHECKS_FAILED", err_buf.getvalue())
            self.assertFalse(out_p.exists())


class TestCertificateIntegrityAndDocsParity(unittest.TestCase):
    """Certificate validation, tamper refusal, 3x -I CLI parity, and REPORT/README parity."""

    def test_committed_certificate_valid_and_refuses_tampering(self):
        loaded = vsh.check_certificate_file(vsh.DEFAULT_CERT_PATH, root=STUDY_DIR, check_docs=True)
        self.assertTrue(loaded["overall_passed"])

        # Resigned drift tamper
        doc = json.loads(vsh.format_canonical_certificate_json(loaded))
        doc["witnesses"]["pt13_schur"]["scheme_invariant_scaled"] = 999
        with self.assertRaises(vsh.SchurHagedornError) as ctx_drift:
            vsh.validate_certificate(_resign_certificate(doc), root=STUDY_DIR)
        self.assertEqual(ctx_drift.exception.code, "CERT_DRIFT")

        # Inconsistent overall_passed=True with a False check -> CERT_OVERALL_DERIVE
        doc = json.loads(vsh.format_canonical_certificate_json(loaded))
        doc["checks"]["scope_guard_clean"] = False
        with self.assertRaises(vsh.SchurHagedornError) as ctx_der:
            vsh.validate_certificate(_resign_certificate(doc), root=STUDY_DIR)
        self.assertEqual(ctx_der.exception.code, "CERT_OVERALL_DERIVE")

        # Consistent overall_passed=False -> CERT_OVERALL
        doc = json.loads(vsh.format_canonical_certificate_json(loaded))
        doc["checks"]["scope_guard_clean"] = False
        doc["overall_passed"] = False
        with self.assertRaises(vsh.SchurHagedornError) as ctx_ov:
            vsh.validate_certificate(_resign_certificate(doc), root=STUDY_DIR)
        self.assertEqual(ctx_ov.exception.code, "CERT_OVERALL")

        # Invalid checks blocks
        for bad_checks in (None, {}, {"x": 1}):
            doc = json.loads(vsh.format_canonical_certificate_json(loaded))
            doc["checks"] = bad_checks
            with self.assertRaises(vsh.SchurHagedornError) as ctx_ck:
                vsh.validate_certificate(_resign_certificate(doc), root=STUDY_DIR)
            self.assertEqual(ctx_ck.exception.code, "CERT_CHECKS")

        # Tampered payload/certificate SHA
        doc = json.loads(vsh.format_canonical_certificate_json(loaded))
        doc["payload_sha256"] = "0" * 64
        with self.assertRaises(vsh.SchurHagedornError) as ctx_ps:
            vsh.validate_certificate(doc, root=STUDY_DIR)
        self.assertEqual(ctx_ps.exception.code, "CERT_PAYLOAD_SHA")

        doc = json.loads(vsh.format_canonical_certificate_json(loaded))
        doc["certificate_sha256"] = "0" * 64
        with self.assertRaises(vsh.SchurHagedornError) as ctx_cs:
            vsh.validate_certificate(doc, root=STUDY_DIR)
        self.assertEqual(ctx_cs.exception.code, "CERT_CERT_SHA")

        # Non-canonical formatting rejected on disk
        with tempfile.TemporaryDirectory() as tmp:
            tdir = Path(tmp)
            copy_p = tdir.joinpath("cert.json")
            copy_p.write_text(json.dumps(loaded), encoding="utf-8", newline="\n")
            with self.assertRaises(vsh.SchurHagedornError) as ctx_fmt:
                vsh.check_certificate_file(copy_p, root=STUDY_DIR, check_docs=False)
            self.assertEqual(ctx_fmt.exception.code, "CERT_FORMAT")

            # Write and check roundtrip
            gen_p = tdir.joinpath("fresh.json")
            with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                rc_w = vsh.main(["--write", "--cert-path", str(gen_p)])
            self.assertEqual(rc_w, 0)
            with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                rc_c = vsh.main(["--check", "--cert-path", str(gen_p)])
            self.assertEqual(rc_c, 0)

            # Symlink target refused on --write
            sym_out = tdir.joinpath("sym_out.json")
            sym_out.symlink_to(gen_p)
            with redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
                rc_sym = vsh.main(["--write", "--cert-path", str(sym_out)])
            self.assertEqual(rc_sym, 2)

    def test_report_and_readme_parity_with_computed_certificate(self):
        cert = vsh.build_certificate(root=STUDY_DIR)
        report_text = vsh.read_strict_utf8_text(vsh.DEFAULT_REPORT_PATH)
        readme_text = vsh.read_strict_utf8_text(vsh.DEFAULT_README_PATH)
        self.assertTrue(vsh.verify_docs_parity(cert, report_text, readme_text))

        # Mutating any reported figure in REPORT.md or README.md must fail parity
        bad_report = report_text.replace("-4/51", "-4/52")
        with self.assertRaises(vsh.SchurHagedornError) as ctx_rep:
            vsh.verify_docs_parity(cert, bad_report, readme_text)
        self.assertEqual(ctx_rep.exception.code, "REPORT_NUMBER_MISMATCH")

        bad_readme = readme_text.replace("317", "318")
        with self.assertRaises(vsh.SchurHagedornError) as ctx_rd:
            vsh.verify_docs_parity(cert, report_text, bad_readme)
        self.assertEqual(ctx_rd.exception.code, "README_NUMBER_MISMATCH")

        bad_shell = report_text.replace("`7`: `12`", "`7`: `11`")
        with self.assertRaises(vsh.SchurHagedornError) as ctx_sh:
            vsh.verify_docs_parity(cert, bad_shell, readme_text)
        self.assertEqual(ctx_sh.exception.code, "REPORT_SHELL_MISMATCH")

    def test_three_mode_cli_parity_and_json_output(self):
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        outputs = []
        for flags in (["-I", "-B"], ["-I", "-O", "-B"], ["-I", "-B", "-W", "error"]):
            proc = subprocess.run(
                [sys.executable, *flags, str(VERIFIER_PATH), "--check"],
                cwd=str(STUDY_DIR),
                env=env,
                capture_output=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr.decode("utf-8", "replace"))
            outputs.append(proc.stdout)
        self.assertEqual(outputs[0], outputs[1])
        self.assertEqual(outputs[0], outputs[2])

        proc_json = subprocess.run(
            [sys.executable, "-I", "-B", str(VERIFIER_PATH), "--json"],
            cwd=str(STUDY_DIR),
            env=env,
            capture_output=True,
            check=False,
        )
        self.assertEqual(proc_json.returncode, 0)
        self.assertEqual(proc_json.stdout, vsh.read_regular_bytes_capped(vsh.DEFAULT_CERT_PATH))


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromModule(sys.modules[__name__])
    buf = io.StringIO()
    res = unittest.TextTestRunner(stream=buf, verbosity=0).run(suite)
    if not res.wasSuccessful():
        sys.stderr.write(buf.getvalue())
        raise SystemExit(1)
    raise SystemExit(0)
