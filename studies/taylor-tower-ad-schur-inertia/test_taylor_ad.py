"""Unit + R5 tests for TaylorAD exact-Q Taylor AD."""

import sys

sys.dont_write_bytecode = True

import os
import unittest
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from oracle_independent import (
    oracle_det2,
    oracle_epoch_fresh,
    oracle_eval_series,
    oracle_gradient_hessian,
    oracle_inertia2,
    oracle_psd2,
    oracle_series_product,
    oracle_series_quotient,
    oracle_univariate_derivs,
)
from taylor_ad_core import (
    bareiss_det_int,
    bareiss_pivot2,
    check_mat2,
    check_ser,
    dir_second_deriv_dag,
    epoch_combine_mul,
    epoch_fresh,
    epoch_is_live,
    epoch_issue,
    epoch_lift_const,
    epoch_require_live,
    eval_dag,
    first_deriv,
    guw_hessian_dag,
    guw_hessian_quad,
    make_ser,
    mat2_symmetric,
    q_div,
    quad_dir_d2,
    schur_complement2,
    schur_inertia2,
    schur_pd2,
    schur_psd2,
    second_deriv,
    ser_add,
    ser_const,
    ser_div,
    ser_mul,
    ser_neg,
    ser_one,
    ser_pow,
    ser_recip,
    ser_seed,
    ser_sub,
    ser_zero,
    to_q,
    verify_hessian_cert,
    verify_mul_cert,
    verify_schur_psd_cert,
)
from verify_taylor_ad import DAG_F, DAG_G, DAG_R, DAG_U, ast_audit_source

F = Fraction


class TestCore(unittest.TestCase):
    def test_exact_constructors(self):
        self.assertEqual(to_q(3), F(3, 1))
        self.assertEqual(to_q(F(2, 3)), F(2, 3))
        self.assertEqual(make_ser(1, F(1, 2), 0), (F(1, 1), F(1, 2), F(0, 1)))
        self.assertEqual(ser_const(5), (F(5, 1), F(0, 1), F(0, 1)))
        self.assertEqual(ser_seed(4), (F(4, 1), F(1, 1), F(0, 1)))
        self.assertEqual(ser_zero(), (F(0, 1), F(0, 1), F(0, 1)))
        self.assertEqual(ser_one(), (F(1, 1), F(0, 1), F(0, 1)))
        self.assertEqual(q_div(F(3, 4), F(2, 5)), F(15, 8))
        self.assertEqual(q_div(F(-3, 4), F(2, 5)), F(-15, 8))

    def test_ring_ops_and_oracle(self):
        a = make_ser(2, 1, 3)
        b = make_ser(5, 7, 11)
        self.assertEqual(ser_add(a, b), make_ser(7, 8, 14))
        self.assertEqual(ser_sub(b, a), make_ser(3, 6, 8))
        self.assertEqual(ser_neg(a), make_ser(-2, -1, -3))
        self.assertEqual(ser_mul(a, b), make_ser(10, 19, 44))
        self.assertEqual(ser_mul(a, b), oracle_series_product(a, b))
        self.assertEqual(ser_mul(b, a), ser_mul(a, b))
        self.assertEqual(ser_mul(a, ser_one()), a)
        self.assertEqual(ser_add(a, ser_zero()), a)
        # recip / div exact: w * (1/w) = 1 truncated
        self.assertEqual(ser_mul(b, ser_recip(b)), ser_one())
        self.assertEqual(ser_div(a, b), oracle_series_quotient(a, b))
        self.assertEqual(ser_mul(ser_div(a, b), b), a)

    def test_pow_and_derivs(self):
        s = ser_seed(F(3, 1))
        self.assertEqual(ser_pow(s, 0), ser_one())
        self.assertEqual(ser_pow(s, 1), s)
        p2 = ser_pow(s, 2)
        self.assertEqual(first_deriv(p2), F(6, 1))
        self.assertEqual(second_deriv(p2), F(2, 1))
        p3 = ser_pow(s, 3)
        self.assertEqual(first_deriv(p3), F(27, 1))
        self.assertEqual(second_deriv(p3), F(18, 1))
        p8 = ser_pow(s, 8)
        self.assertEqual(p8[0], F(6561, 1))
        self.assertEqual(first_deriv(p8), F(17496, 1))
        ov = oracle_univariate_derivs((0, 0, 0, 0, 0, 0, 0, 0, 1), 3)
        self.assertEqual((p8[0], first_deriv(p8), second_deriv(p8)), ov)

    def test_dag_and_guw_vs_oracle(self):
        for dag, x0, y0 in (
            (DAG_F, F(1, 1), F(2, 1)),
            (DAG_G, F(2, 1), F(-1, 1)),
            (DAG_F, F(1, 2), F(3, 4)),
            (DAG_G, F(0, 1), F(0, 1)),
        ):
            grad_o, hess_o = oracle_gradient_hessian(dag, "x", "y", x0, y0)
            self.assertEqual(guw_hessian_dag(dag, "x", "y", x0, y0), hess_o)
            gx = first_deriv(
                eval_dag(dag, {"x": make_ser(x0, 1, 0), "y": make_ser(y0, 0, 0)})
            )
            gy = first_deriv(
                eval_dag(dag, {"x": make_ser(x0, 0, 0), "y": make_ser(y0, 1, 0)})
            )
            self.assertEqual((gx, gy), grad_o)
        su = eval_dag(DAG_U, {"x": ser_seed(3)})
        self.assertEqual(su, (F(4, 1), F(-3, 1), F(3, 1)))
        self.assertEqual(quad_dir_d2(3, 5, 7, 1, 1), F(40, 1))
        self.assertEqual(
            guw_hessian_quad(3, 5, 7),
            ((F(6, 1), F(10, 1)), (F(10, 1), F(14, 1))),
        )

    def test_schur_and_bareiss(self):
        psd = ((F(4, 1), F(2, 1)), (F(2, 1), F(3, 1)))
        self.assertTrue(mat2_symmetric(psd))
        self.assertEqual(bareiss_pivot2(psd), F(8, 1))
        self.assertEqual(bareiss_pivot2(psd), oracle_det2(psd))
        self.assertEqual(schur_complement2(psd), F(2, 1))
        self.assertTrue(schur_psd2(psd))
        self.assertTrue(schur_pd2(psd))
        self.assertEqual(schur_psd2(psd), oracle_psd2(psd))
        semi = ((F(1, 1), F(1, 1)), (F(1, 1), F(1, 1)))
        self.assertTrue(schur_psd2(semi))
        self.assertFalse(schur_pd2(semi))
        zero_a = ((F(0, 1), F(0, 1)), (F(0, 1), F(1, 1)))
        self.assertTrue(schur_psd2(zero_a))
        self.assertFalse(schur_pd2(zero_a))
        self.assertEqual(schur_psd2(zero_a), oracle_psd2(zero_a))
        self.assertTrue(verify_schur_psd_cert(zero_a, True))
        indef = ((F(2, 1), F(3, 1)), (F(3, 1), F(4, 1)))
        self.assertFalse(schur_psd2(indef))
        self.assertFalse(schur_pd2(indef))
        asym = ((F(2, 1), F(1, 1)), (F(0, 1), F(2, 1)))
        self.assertFalse(mat2_symmetric(asym))
        self.assertFalse(schur_psd2(asym))
        self.assertFalse(schur_pd2(asym))
        self.assertEqual(bareiss_det_int(((7,),)), 7)
        self.assertEqual(bareiss_det_int(((2, 1), (1, 3))), 5)
        self.assertEqual(bareiss_det_int(((0, 1), (1, 0))), -1)
        self.assertEqual(bareiss_det_int(((2, 1, 0), (1, 3, 1), (0, 1, 2))), 8)
        self.assertEqual(bareiss_det_int(((0, 1, 0), (1, 0, 0), (0, 0, 1))), -1)
        self.assertEqual(bareiss_det_int(((0, 0), (0, 1))), 0)
        self.assertEqual(bareiss_det_int(((0, 1), (0, 1))), 0)
        self.assertEqual(bareiss_det_int(((1, 0, 0), (0, 0, 1), (0, 0, 2))), 0)

    def test_psd_corpus_vs_oracle(self):
        corpus = (
            (((F(4, 1), F(2, 1)), (F(2, 1), F(3, 1))), True, True, (2, 0, 0)),
            (((F(1, 1), F(1, 1)), (F(1, 1), F(1, 1))), True, False, (1, 0, 1)),
            (((F(0, 1), F(0, 1)), (F(0, 1), F(1, 1))), True, False, (1, 0, 1)),
            (((F(0, 1), F(0, 1)), (F(0, 1), F(0, 1))), True, False, (0, 0, 2)),
            (((F(1, 2), F(1, 2)), (F(1, 2), F(1, 1))), True, True, (2, 0, 0)),
            (((F(-1, 1), F(0, 1)), (F(0, 1), F(1, 1))), False, False, (1, 1, 0)),
            (((F(-1, 1), F(0, 1)), (F(0, 1), F(0, 1))), False, False, (0, 1, 1)),
            (((F(2, 1), F(3, 1)), (F(3, 1), F(4, 1))), False, False, (1, 1, 0)),
            (((F(0, 1), F(1, 1)), (F(1, 1), F(1, 1))), False, False, (1, 1, 0)),
            (((F(1, 1), F(0, 1)), (F(0, 1), F(-1, 1))), False, False, (1, 1, 0)),
            (((F(-2, 1), F(0, 1)), (F(0, 1), F(-3, 1))), False, False, (0, 2, 0)),
            (((F(0, 1), F(0, 1)), (F(0, 1), F(-1, 1))), False, False, (0, 1, 1)),
            (((F(3, 1), F(0, 1)), (F(0, 1), F(0, 1))), True, False, (1, 0, 1)),
        )
        for m, exp_psd, exp_pd, exp_inertia in corpus:
            self.assertEqual(schur_psd2(m), exp_psd)
            self.assertEqual(schur_psd2(m), oracle_psd2(m))
            self.assertEqual(schur_pd2(m), exp_pd)
            self.assertEqual(schur_inertia2(m), exp_inertia)
            self.assertEqual(schur_inertia2(m), oracle_inertia2(m))
            self.assertTrue(verify_schur_psd_cert(m, exp_psd))
        asym = ((F(2, 1), F(1, 1)), (F(0, 1), F(2, 1)))
        self.assertEqual(schur_psd2(asym), oracle_psd2(asym))
        with self.assertRaisesRegex(ValueError, "mat_not_symmetric"):
            schur_inertia2(asym)

    def test_rational_div_vs_oracle(self):
        for x0, y0 in (
            (F(3, 1), F(1, 1)),
            (F(0, 1), F(2, 1)),
            (F(1, 2), F(3, 4)),
            (F(-1, 1), F(5, 1)),
        ):
            grad_o, hess_o = oracle_gradient_hessian(DAG_R, "x", "y", x0, y0)
            self.assertEqual(guw_hessian_dag(DAG_R, "x", "y", x0, y0), hess_o)
            gx = first_deriv(
                eval_dag(DAG_R, {"x": make_ser(x0, 1, 0), "y": make_ser(y0, 0, 0)})
            )
            gy = first_deriv(
                eval_dag(DAG_R, {"x": make_ser(x0, 0, 0), "y": make_ser(y0, 1, 0)})
            )
            self.assertEqual((gx, gy), grad_o)
        su = eval_dag(DAG_U, {"x": ser_seed(3)})
        oe = oracle_eval_series(
            DAG_U, "x", "y", (F(3, 1), F(1, 1), F(0, 1)), (F(0, 1), F(0, 1), F(0, 1))
        )
        self.assertEqual(su, oe)
        with self.assertRaisesRegex(ValueError, "div_zero_c0"):
            guw_hessian_dag(DAG_R, "x", "y", 2, 1)
        with self.assertRaisesRegex(ValueError, "oracle_div_zero_c0"):
            oracle_gradient_hessian(DAG_R, "x", "y", 2, 1)
        with self.assertRaisesRegex(ValueError, "guw_same_var"):
            dir_second_deriv_dag(DAG_F, "x", "x", 1, 2, 1, 0)

    def test_epoch(self):
        a = make_ser(2, 1, 0)
        b = make_ser(5, 7, 0)
        self.assertEqual(epoch_combine_mul((3,), (3, a), (3, b)), (3, ser_mul(a, b)))
        self.assertEqual(epoch_combine_mul((0,), (0, a), (0, b)), (0, ser_mul(a, b)))
        self.assertEqual(epoch_lift_const(0, (3, a))[0], 0)
        lifted = epoch_lift_const(9, (3, a))
        self.assertEqual(lifted, (9, (F(2, 1), F(0, 1), F(0, 1))))
        self.assertTrue(epoch_is_live((1, 2, 3), 2))
        self.assertFalse(epoch_is_live((1, 2, 3), 4))
        self.assertFalse(epoch_is_live((), 1))
        self.assertTrue(epoch_require_live((1, 2), 1))
        self.assertEqual(epoch_fresh((1, 2, 4), 5), 5)
        self.assertEqual(epoch_fresh((), 0), 0)
        self.assertEqual(epoch_fresh((0, 1), 2), 2)
        self.assertEqual(epoch_fresh((1, 2, 4, 5), 6), oracle_epoch_fresh((1, 2, 4, 5), 6))
        # Popped epoch 5 stays in issued history: it can never be reissued.
        fresh, issued, nxt = epoch_issue((1, 2, 4, 5), 6)
        self.assertEqual((fresh, issued, nxt), (6, (1, 2, 4, 5, 6), 7))
        fresh2, issued2, nxt2 = epoch_issue(issued, nxt)
        self.assertEqual((fresh2, nxt2), (7, 8))
        self.assertNotIn(5, (fresh, fresh2))
        # A kept tower at popped epoch 5 no longer combines once not live.
        with self.assertRaisesRegex(ValueError, "epoch_not_live"):
            epoch_combine_mul((6, 7), (5, a), (5, b))

    def test_certs(self):
        a = make_ser(2, 1, 3)
        b = make_ser(5, 7, 11)
        self.assertTrue(verify_mul_cert(a, b, make_ser(10, 19, 44)))
        self.assertFalse(verify_mul_cert(a, b, make_ser(10, 19, 43)))
        h = guw_hessian_dag(DAG_F, "x", "y", 1, 2)
        self.assertTrue(verify_hessian_cert(DAG_F, "x", "y", 1, 2, h))
        bad = ((h[0][0], h[0][1] + F(1, 1)), (h[0][1] + F(1, 1), h[1][1]))
        self.assertFalse(verify_hessian_cert(DAG_F, "x", "y", 1, 2, bad))
        asym = ((h[0][0], h[0][1]), (h[0][1] + F(1, 1), h[1][1]))
        self.assertFalse(verify_hessian_cert(DAG_F, "x", "y", 1, 2, asym))
        psd = ((F(4, 1), F(2, 1)), (F(2, 1), F(3, 1)))
        self.assertTrue(verify_schur_psd_cert(psd, True))
        self.assertFalse(verify_schur_psd_cert(psd, False))


class TestR5(unittest.TestCase):
    def setUp(self):
        self.good = make_ser(2, 1, 3)

    def test_exactness_guards(self):
        with self.assertRaisesRegex(ValueError, "non_exact_coeff"):
            to_q(0.1)
        with self.assertRaisesRegex(ValueError, "non_exact_coeff"):
            to_q(True)
        with self.assertRaisesRegex(ValueError, "non_exact_coeff"):
            to_q("1/2")
        with self.assertRaisesRegex(ValueError, "q_div_type"):
            q_div(1, F(2, 1))
        with self.assertRaisesRegex(ValueError, "q_div_zero"):
            q_div(F(1, 1), F(0, 1))
        with self.assertRaisesRegex(ValueError, "ser_type"):
            check_ser([F(1, 1), F(0, 1), F(0, 1)])
        with self.assertRaisesRegex(ValueError, "ser_len"):
            check_ser((F(1, 1), F(0, 1)))
        with self.assertRaisesRegex(ValueError, "ser_coeff_type"):
            check_ser((1, F(0, 1), F(0, 1)))

    def test_div_pow_guards(self):
        with self.assertRaisesRegex(ValueError, "recip_zero_c0"):
            ser_recip(make_ser(0, 1, 0))
        with self.assertRaisesRegex(ValueError, "div_zero_c0"):
            ser_div(self.good, make_ser(0, 1, 0))
        with self.assertRaisesRegex(ValueError, "pow_type"):
            ser_pow(self.good, "2")
        with self.assertRaisesRegex(ValueError, "pow_type"):
            ser_pow(self.good, True)
        with self.assertRaisesRegex(ValueError, "pow_negative"):
            ser_pow(self.good, -1)
        with self.assertRaisesRegex(ValueError, "pow_over_bound"):
            ser_pow(self.good, 9)

    def test_dag_guards(self):
        env = {"x": self.good}
        with self.assertRaisesRegex(ValueError, "dag_type"):
            eval_dag(["var", "x"], env)
        with self.assertRaisesRegex(ValueError, "dag_len"):
            eval_dag((), env)
        with self.assertRaisesRegex(ValueError, "env_type"):
            eval_dag(("var", "x"), ["x"])
        with self.assertRaisesRegex(ValueError, "dag_unknown_op"):
            eval_dag(("exp", ("var", "x")), env)
        with self.assertRaisesRegex(ValueError, "dag_const_len"):
            eval_dag(("const", 1, 2), env)
        with self.assertRaisesRegex(ValueError, "dag_var_len"):
            eval_dag(("var", "x", 9), env)
        with self.assertRaisesRegex(ValueError, "dag_missing_var"):
            eval_dag(("var", "z"), env)
        with self.assertRaisesRegex(ValueError, "dag_neg_len"):
            eval_dag(("neg", ("var", "x"), ("var", "x")), env)
        with self.assertRaisesRegex(ValueError, "dag_pow_len"):
            eval_dag(("pow", ("var", "x"), 2, 3), env)
        with self.assertRaisesRegex(ValueError, "dag_bin_len"):
            eval_dag(("add", ("var", "x")), env)
        with self.assertRaisesRegex(ValueError, "guw_same_var"):
            guw_hessian_dag(DAG_F, "x", "x", 1, 2)

    def test_mat_guards(self):
        with self.assertRaisesRegex(ValueError, "mat_type"):
            check_mat2([[F(1, 1), F(0, 1)], [F(0, 1), F(1, 1)]])
        with self.assertRaisesRegex(ValueError, "mat_rows"):
            check_mat2(((F(1, 1), F(0, 1)),))
        with self.assertRaisesRegex(ValueError, "mat_row_type"):
            check_mat2(([F(1, 1), F(0, 1)], (F(0, 1), F(1, 1))))
        with self.assertRaisesRegex(ValueError, "mat_cols"):
            check_mat2(((F(1, 1),), (F(0, 1), F(1, 1))))
        with self.assertRaisesRegex(ValueError, "mat_coeff_type"):
            check_mat2(((1, F(0, 1)), (F(0, 1), F(1, 1))))
        asym = ((F(2, 1), F(1, 1)), (F(0, 1), F(2, 1)))
        with self.assertRaisesRegex(ValueError, "mat_not_symmetric"):
            bareiss_pivot2(asym)
        with self.assertRaisesRegex(ValueError, "mat_not_symmetric"):
            schur_complement2(asym)
        sing = ((F(0, 1), F(1, 1)), (F(1, 1), F(1, 1)))
        with self.assertRaisesRegex(ValueError, "schur_singular_pivot"):
            schur_complement2(sing)
        with self.assertRaisesRegex(ValueError, "claimed_psd_type"):
            verify_schur_psd_cert(((F(1, 1), F(0, 1)), (F(0, 1), F(1, 1))), 1)

    def test_bareiss_guards(self):
        with self.assertRaisesRegex(ValueError, "bmat_type"):
            bareiss_det_int([[1, 0], [0, 1]])
        with self.assertRaisesRegex(ValueError, "bmat_empty"):
            bareiss_det_int(())
        with self.assertRaisesRegex(ValueError, "bmat_over_bound"):
            bareiss_det_int(((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)))
        with self.assertRaisesRegex(ValueError, "bmat_row_type"):
            bareiss_det_int(([1, 0], (0, 1)))
        with self.assertRaisesRegex(ValueError, "bmat_not_square"):
            bareiss_det_int(((1, 2, 3), (4, 5, 6)))
        with self.assertRaisesRegex(ValueError, "bmat_coeff_type"):
            bareiss_det_int(((1.0, 0), (0, 1)))

    def test_epoch_guards(self):
        g = self.good
        with self.assertRaisesRegex(ValueError, "etower_type"):
            epoch_combine_mul((1,), [1, g], (1, g))
        with self.assertRaisesRegex(ValueError, "etower_len"):
            epoch_combine_mul((1,), (1, g, g), (1, g))
        with self.assertRaisesRegex(ValueError, "epoch_type"):
            epoch_combine_mul((1,), ("1", g), (1, g))
        with self.assertRaisesRegex(ValueError, "epoch_type"):
            epoch_combine_mul((1,), (True, g), (1, g))
        with self.assertRaisesRegex(ValueError, "epoch_negative"):
            epoch_combine_mul((1,), (-1, g), (-1, g))
        with self.assertRaisesRegex(ValueError, "epoch_mismatch"):
            epoch_combine_mul((1, 2), (1, g), (2, g))
        with self.assertRaisesRegex(ValueError, "epoch_not_live"):
            epoch_combine_mul((2,), (1, g), (1, g))
        with self.assertRaisesRegex(ValueError, "live_type"):
            epoch_combine_mul([1], (1, g), (1, g))
        with self.assertRaisesRegex(ValueError, "epoch_type"):
            epoch_lift_const("9", (1, g))
        with self.assertRaisesRegex(ValueError, "epoch_negative"):
            epoch_lift_const(-2, (1, g))
        with self.assertRaisesRegex(ValueError, "live_type"):
            epoch_is_live([1, 2], 1)
        with self.assertRaisesRegex(ValueError, "epoch_type"):
            epoch_is_live((1, 2), "1")
        with self.assertRaisesRegex(ValueError, "epoch_type"):
            epoch_is_live((1, 2), True)
        with self.assertRaisesRegex(ValueError, "live_epoch_type"):
            epoch_is_live(("a",), 1)
        with self.assertRaisesRegex(ValueError, "epoch_not_live"):
            epoch_require_live((1, 2), 3)
        with self.assertRaisesRegex(ValueError, "issued_type"):
            epoch_fresh([1], 2)
        with self.assertRaisesRegex(ValueError, "next_epoch_type"):
            epoch_fresh((), "3")
        with self.assertRaisesRegex(ValueError, "next_epoch_type"):
            epoch_fresh((), True)
        with self.assertRaisesRegex(ValueError, "next_epoch_negative"):
            epoch_fresh((), -1)
        with self.assertRaisesRegex(ValueError, "issued_epoch_type"):
            epoch_fresh(("a",), 3)
        with self.assertRaisesRegex(ValueError, "issued_epoch_negative"):
            epoch_fresh((-1,), 3)
        with self.assertRaisesRegex(ValueError, "issued_not_below_next"):
            epoch_fresh((1, 5), 5)
        with self.assertRaisesRegex(ValueError, "issued_not_below_next"):
            epoch_fresh((1, 5), 3)
        with self.assertRaisesRegex(ValueError, "issued_not_below_next"):
            epoch_issue((1, 5), 5)
        with self.assertRaisesRegex(ValueError, "oracle_issued_not_below_next"):
            oracle_epoch_fresh((1, 5), 5)

    def test_ast_guards(self):
        for src in (
            "x = 1.5\n",
            "x = a / b\n",
            "x = a ** b\n",
            "x = float(1)\n",
            "import os\n",
            "from os import path\n",
            "x = a.__class__\n",
            "x = a.b.__class__\n",
            "x = pow(a, b)\n",
            "x = round(a)\n",
            "x = divmod(a, b)\n",
            "x = getattr(a, 'b')\n",
            "x = eval('1')\n",
            "x = exec('1')\n",
            "x = __import__('os')\n",
            "x = a // b\n",
            "x = a % b\n",
            "y = (x := 1)\n",
            "x: int = 1\n",
            "x = sys.modules\n",
            "x = complex(1)\n",
        ):
            with self.assertRaises(ValueError):
                ast_audit_source(src)
        self.assertTrue(ast_audit_source("x = a + b\n"))
        self.assertTrue(
            ast_audit_source("def bareiss_det_int(m):\n    return m // 1\n")
        )
        with self.assertRaisesRegex(ValueError, "ast_floordiv_banned"):
            ast_audit_source("def other(m):\n    return m // 1\n")


if __name__ == "__main__":
    unittest.main()
