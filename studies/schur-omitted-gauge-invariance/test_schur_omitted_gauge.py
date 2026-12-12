"""Assertion-free unit, negative-control, and AST-hygiene tests for
schur_omitted_gauge_verifier.py. Zero stdout bytes on pass.
"""
from __future__ import annotations

import ast
from fractions import Fraction
import os
from pathlib import Path
import re
import stat
import sys
import unittest

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import schur_omitted_gauge_verifier as v  # noqa: E402


class TestSchurOmittedGauge(unittest.TestCase):
    def _expect_fail(self, code: str, fn, *args, **kwargs) -> None:
        with self.assertRaises(v.ExactFail) as ctx:
            fn(*args, **kwargs)
        self.assertEqual(ctx.exception.code, code)

    def test_exact_core_vs_oracle_and_check_pass(self) -> None:
        res = v.run_check(live_lean=False)
        self.assertTrue(res["overall_pass"])
        self.assertTrue(all(res["checks"].values()))
        self.assertTrue(v.strict_json_eq(v.exact_summary(), v.oracle_summary()))

    def test_gauge_invariance_and_obstruction(self) -> None:
        u = [Fraction(1), Fraction(0), Fraction(0)]
        vvec = [Fraction(0), Fraction(1), Fraction(0)]
        w = [Fraction(0), Fraction(0), Fraction(1)]
        rep = v.gauge_report(5, 12, 13, u, vvec, Fraction(5), Fraction(1, 2), w, [1, 2, 3])
        self.assertTrue(rep["shadow_equal"])
        self.assertTrue(rep["axis_moved"])
        self.assertTrue(rep["captured_invariant"])
        self.assertEqual(rep["trace"], "2")
        self.assertEqual(rep["bulk_energy"], "1/2")

    def test_schur_equality_and_attenuation(self) -> None:
        r0 = v.schur_omitted2(4, 2, 3, 1, 0)
        self.assertEqual(r0["excess"], "0")
        r1 = v.schur_omitted2(2, 1, 2, 1, 1)
        self.assertEqual(r1["excess"], r1["gamma2_schur"])
        self.assertEqual(r1["excess"], "3/2")
        r3 = v.schur_omitted3([[2, 1, 1], [1, 2, 1], [1, 1, 2]], [1, -1], 2)
        self.assertEqual(r3["excess"], r3["gamma2_schur"])

    def test_refuses_non_orthogonal_gauge(self) -> None:
        self._expect_fail("NON_ORTHOGONAL_GAUGE", v.gauge_rotate, 3, 4, 6, [1, 0, 0], [0, 1, 0])
        self._expect_fail("NON_ORTHOGONAL_GAUGE", v.gauge_rotate, 0, 0, 0, [1, 0, 0], [0, 1, 0])
        self._expect_fail("NON_ORTHOGONAL_GAUGE", v._gauge_oracle, 3, 4, 6, [1, 0, 0], [0, 1, 0], 1, [0, 0, 1], [1, 2, 3])

    def test_refuses_non_orthonormal_spike(self) -> None:
        self._expect_fail(
            "NOT_ORTHONORMAL_SPIKE",
            v.gauge_report,
            3, 4, 5, [1, 1, 0], [0, 1, 0], Fraction(5), Fraction(1, 2), [0, 0, 1], [1, 2, 3],
        )
        self._expect_fail(
            "NOT_ORTHONORMAL_SPIKE",
            v._gauge_oracle,
            3, 4, 5, [1, 1, 0], [0, 1, 0], 1, [0, 0, 1], [1, 2, 3],
        )

    def test_refuses_non_positive_definite_schur(self) -> None:
        self._expect_fail("NOT_POSITIVE_DEFINITE", v.schur_omitted2, 2, 3, 2, 1, 1)
        self._expect_fail("NOT_POSITIVE_DEFINITE", v.schur_omitted2, 0, 0, 2, 1, 1)
        self._expect_fail("NOT_POSITIVE_DEFINITE", v._schur2_oracle, 2, 3, 2, 1, 1)
        self._expect_fail("NOT_POSITIVE_DEFINITE", v.schur_omitted3, [[2, 1, 2], [1, 2, 2], [2, 2, 2]], [1, 1], 1)
        self._expect_fail("NOT_POSITIVE_DEFINITE", v._schur3_oracle, [[2, 1, 2], [1, 2, 2], [2, 2, 2]], 1)

    def test_strict_json_eq_rejects_bool_int_confusion(self) -> None:
        self.assertFalse(v.strict_json_eq({"a": True}, {"a": 1}))
        self.assertFalse(v.strict_json_eq([True], [1]))

    def test_study_ast_and_hygiene(self) -> None:
        slash = chr(47)
        rx_home = re.compile(slash + "ho" + "me" + slash + r"[A-Za-z0-9._-]+")
        rx_users = re.compile(slash + "Us" + "ers" + slash + r"[A-Za-z0-9._-]+")
        for p in sorted(STUDY_DIR.rglob("*")):
            self.assertFalse(p.is_symlink())
            self.assertNotIn(p.name, ("__pycache__", ".lake"))
            self.assertNotIn(p.suffix, (".pyc", ".pyo"))
            st = os.lstat(p)
            if stat.S_ISDIR(st.st_mode):
                continue
            self.assertTrue(stat.S_ISREG(st.st_mode))
            raw = p.read_bytes()
            self.assertNotIn(b"\r", raw)
            txt = raw.decode("utf-8")
            self.assertIsNone(rx_home.search(txt))
            self.assertIsNone(rx_users.search(txt))
            if p.suffix == ".py":
                tree = ast.parse(txt, filename=str(p))
                for node in ast.walk(tree):
                    self.assertNotIsInstance(node, ast.Assert)
                    if isinstance(node, ast.Constant):
                        self.assertNotIsInstance(node.value, float)
                    self.assertNotIsInstance(node, (ast.Div, ast.Pow))


if __name__ == "__main__":
    unittest.main(verbosity=0)
