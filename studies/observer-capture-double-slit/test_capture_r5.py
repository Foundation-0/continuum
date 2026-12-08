#!/usr/bin/env python3
"""Negative controls and hygiene checks for capture_verifier.py. Prints nothing on success."""
from __future__ import annotations

import ast
import contextlib
from fractions import Fraction
import io
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import capture_verifier as cv  # noqa: E402

SOURCE = Path(cv.__file__).read_text(encoding="utf-8")
F = Fraction


class Baseline(unittest.TestCase):
    def test_five_checks_pass(self):
        verdicts = cv.build()["verdicts"]
        self.assertEqual(len(verdicts), 5)
        self.assertEqual(set(verdicts.values()), {"PASS"})

    def test_certificate_matches(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(cv.main(["--check"]), 0)
        self.assertEqual(out.getvalue(), "PASS 5 checks; certificate matches byte for byte\n")


class Hygiene(unittest.TestCase):
    def setUp(self):
        self.tree = ast.parse(SOURCE)

    def test_no_floats_no_true_division_no_math_no_assert(self):
        for node in ast.walk(self.tree):
            self.assertFalse(isinstance(node, ast.Constant) and isinstance(node.value, float))
            self.assertNotIsInstance(node, ast.Div)
            self.assertNotIsInstance(node, ast.Assert)
            if isinstance(node, ast.Import):
                self.assertNotIn("math", [alias.name for alias in node.names])
            if isinstance(node, ast.ImportFrom):
                self.assertNotEqual(node.module, "math")


class BrokenPremises(unittest.TestCase):
    def swap(self, name, value):
        original = getattr(cv, name)
        setattr(cv, name, value)
        self.addCleanup(setattr, cv, name, original)

    def test_ledger_does_not_close_without_the_record_share(self):
        original = cv.ledger
        self.swap("ledger", lambda t, c, s, count_record=True: original(t, c, s, count_record=False))
        self.assertEqual(cv.build()["verdicts"]["OC-01_wave_amplitude_and_record_shares_sum_to_one"], "FAIL")

    def test_ledger_values(self):
        row = cv.ledger(F(1, 2), F(3, 5), F(4, 5))
        self.assertEqual((row["wave_share"], row["amplitude_share"], row["record_share"]),
                         (F(144, 625), F(9, 25), F(256, 625)))
        self.assertEqual(cv.ledger(F(1), F(3, 5), F(4, 5), count_record=False)["total"], F(9, 25))

    def test_reading_the_record_for_the_path_restores_nothing(self):
        original = cv.erase
        self.swap("erase", lambda t, c, s, reading=cv.ALONG_PATHS: original(t, c, s, cv.ALONG_PATHS))
        with self.assertRaises(KeyError):
            cv.check_eraser()
        result = original(F(1), F(0), F(1), cv.ALONG_PATHS)
        self.assertEqual([result["sorted"][k]["visibility"] for k in ("first", "second")], [0, 0])
        self.assertTrue(result["sorting_leaves_the_unsorted_pattern_unchanged"])

    def test_splitter_without_its_quarter_turn_has_no_dark_port(self):
        original = cv.interferometer
        self.swap("interferometer", lambda t: original(t, phase=cv.REAL_ONE))
        verdicts = cv.build()["verdicts"]
        self.assertEqual(verdicts["OC-03_possible_capture_changes_the_pattern_of_what_was_not_captured"], "FAIL")

    def test_interferometer_values(self):
        self.assertEqual(cv.interferometer(F(0)), {"dark_port": F(1, 4), "bright_port": F(1, 4), "absorbed": F(1, 2)})
        self.assertEqual(cv.interferometer(F(1))["dark_port"], 0)

    def test_failed_verdict_gives_exit_code_one(self):
        original = cv.interferometer
        self.swap("interferometer", lambda t: original(t, phase=cv.REAL_ONE))
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            self.assertEqual(cv.main(["--check"]), 1)
        self.assertTrue(err.getvalue().startswith("FAIL checks failed: OC-03"))

    def test_changed_certificate_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            copy = Path(tmp) / "capture_certificate.json"
            copy.write_bytes(cv.CERTIFICATE.read_bytes().replace(b'"12/25"', b'"13/25"'))
            self.swap("CERTIFICATE", copy)
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                self.assertEqual(cv.main(["--check"]), 1)
            self.assertIn("differs", err.getvalue())


class Guards(unittest.TestCase):
    def test_inputs_are_checked(self):
        with self.assertRaises(cv.CaptureError):
            cv.joint_state(F(3, 2), F(1), F(0))
        with self.assertRaises(cv.CaptureError):
            cv.joint_state(F(-1, 2), F(1), F(0))
        with self.assertRaises(cv.CaptureError):
            cv.joint_state(F(1), F(1, 2), F(1, 2))
        with self.assertRaises(cv.CaptureError):
            cv.ratio(F(1), F(0))
        with self.assertRaises(cv.CaptureError):
            cv.port_visibility(((F(0), F(0)), (F(0), F(0))))
        self.assertEqual(cv.joint_state(F(1), F(0), F(1)), ((0, 1), (1, 0)))
        self.assertEqual(cv.joint_state(F(0), F(1), F(0)), ((0, 0), (1, 0)))
        self.assertEqual(cv.ratio(F(3, 4), F(3, 2)), F(1, 2))
        with self.assertRaises(cv.CaptureError):
            cv.clock_wave_share(F(1, 2), F(1, 2))
        self.assertEqual(cv.clock_wave_share(F(-7, 25), F(24, 25)), F(9, 25))


if __name__ == "__main__":
    unittest.main()
