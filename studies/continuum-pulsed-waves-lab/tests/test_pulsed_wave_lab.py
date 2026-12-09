#!/usr/bin/env python3
"""Unit, algebraic-invariant, and R5 must-fail test suite for continuum-pulsed-waves-lab.

Zero bare assert statements (uses unittest assertions exclusively) for exact 3x
(-I -B, -I -O -B, -I -B -W error) parity.
"""

from __future__ import annotations

import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

import numpy as np

_STUDY_ROOT = Path(__file__).resolve().parents[1]
if str(_STUDY_ROOT) not in sys.path:
    sys.path.insert(0, str(_STUDY_ROOT))

from pulsed_waves.experiments import (
    run_c1_wishart_mobius,
    run_c2_crossblock_vs_local,
    run_c3_chiral_so3,
    run_c4_epistemic_rag,
    run_c5_stability_and_splitting,
)
from pulsed_waves.metrics import (
    classify_trajectory_regime,
    empirical_p_value,
    gini_coefficient,
    incoherence_crest,
    quant_3bit_sqnr_db,
    spectral_metrics,
)
from pulsed_waves.operators import (
    asym_barrier_pulse,
    block_hadamard_matrix,
    cayley_so3_matrix,
    cayley_so_chain_matrix,
    continuum_chiral_pseudoscalar,
    continuum_covariance,
    continuum_faddeev_leverrier,
    cw_matrix,
    diagonal_scale_pulse,
    fit_background_projector,
    fit_sinkhorn_feature_gauge,
    fit_sinkhorn_kernel_potentials,
    fractional_so_matrix,
    hadamard_matrix,
    mobius_eigenvalue_exact,
    orthoproject_pulse,
    reflection_matrix,
    sinkhorn_feature_pulse,
    sphere_lift_pulse,
    wishart_mobius_pulse,
)
from pulsed_waves.schedules import (
    run_braided_wave,
    run_forward_pair,
    run_reversed_pair,
    run_single_shot,
    run_strang_pair,
)


class TestWaveOperatorsAndInvariants(unittest.TestCase):
    def setUp(self) -> None:
        self.rng = np.random.default_rng(12345)
        self.x = self.rng.standard_normal((64, 8))

    def test_wishart_mobius_exact_semigroup_and_bifurcation(self) -> None:
        # Verify W_a^{0.5} o W_a^{0.5} == W_a^{1.0} and matches closed-form Mobius map
        for a in (0.05, 0.15, 0.5, 1.0, 1.5):
            x_full = wishart_mobius_pulse(self.x, a=a, alpha=1.0)
            x_two_half = wishart_mobius_pulse(wishart_mobius_pulse(self.x, a=a, alpha=0.5), a=a, alpha=0.5)
            self.assertLess(float(np.max(np.abs(x_full - x_two_half))), 1e-12)

            eigs0 = np.sort(np.linalg.eigvalsh(continuum_covariance(self.x)))
            eigs1 = np.sort(np.linalg.eigvalsh(continuum_covariance(x_full)))
            eigs_pred = np.sort(mobius_eigenvalue_exact(eigs0, a=a, t=1.0))
            self.assertLess(float(np.max(np.abs(eigs1 - eigs_pred))), 1e-12)

    def test_exact_orthogonal_matrices_cw_hadamard_cayley(self) -> None:
        for n in (4, 7, 13, 28, 52):
            q_cw = cw_matrix(n)
            err = float(np.max(np.abs(q_cw.T @ q_cw - np.eye(n))))
            self.assertLess(err, 1e-14)
        for m in (2, 4, 8, 16):
            h = hadamard_matrix(m)
            self.assertLess(float(np.max(np.abs(h.T @ h - np.eye(m)))), 1e-14)
            det_h = float(np.linalg.det(h))
            self.assertAlmostEqual(det_h, -1.0 if m == 2 else 1.0, places=12)
        h_flip = hadamard_matrix(8, flip_first_row=True)
        self.assertAlmostEqual(float(np.linalg.det(h_flip)), -1.0, places=12)

        q_blk = block_hadamard_matrix(52, 4)
        self.assertLess(float(np.max(np.abs(q_blk.T @ q_blk - np.eye(52)))), 1e-14)

        q_cay = cayley_so_chain_matrix(12)
        self.assertLess(float(np.max(np.abs(q_cay.T @ q_cay - np.eye(12)))), 1e-14)
        self.assertAlmostEqual(float(np.linalg.det(q_cay)), 1.0, places=12)

        q_half = fractional_so_matrix(q_cay, 0.5)
        self.assertLess(float(np.max(np.abs(q_half @ q_half - q_cay))), 1e-12)

    def test_chiral_so3_vs_reflection_invariance_and_sign_flip(self) -> None:
        rng = np.random.default_rng(777)
        x3 = rng.standard_normal((48, 3)) + np.array([[1.2, -0.5, 0.8]])
        x3[:16] += np.array([1.5, 0.0, 0.2])
        x3[16:32] += np.array([-0.4, 1.3, -0.6])
        q3 = cayley_so3_matrix()
        r3 = reflection_matrix(3, axis=0)

        fl0 = continuum_faddeev_leverrier(x3, max_order=3, project_sphere=True)
        flq = continuum_faddeev_leverrier(x3 @ q3.T, max_order=3, project_sphere=True)
        flr = continuum_faddeev_leverrier(x3 @ r3.T, max_order=3, project_sphere=True)
        self.assertLess(float(np.max(np.abs(fl0["e_poly"] - flq["e_poly"]))), 1e-13)
        self.assertLess(float(np.max(np.abs(fl0["e_poly"] - flr["e_poly"]))), 1e-13)

        det0, sig0 = continuum_chiral_pseudoscalar(x3)
        detq, sigq = continuum_chiral_pseudoscalar(x3 @ q3.T)
        detr, sigr = continuum_chiral_pseudoscalar(x3 @ r3.T)
        self.assertGreater(abs(det0), 1e-6)
        self.assertLess(abs(det0 - detq), 1e-12)
        self.assertLess(abs(det0 + detr), 1e-12)
        self.assertLess(float(np.max(np.abs(sig0 - sigq))), 1e-12)
        self.assertLess(float(np.max(np.abs(sig0 + sigr))), 1e-12)

    def test_orthoprojector_idempotence_and_radial_fixed_point(self) -> None:
        w = fit_background_projector(self.x, k=2)
        self.assertLess(float(np.max(np.abs(w @ w.T - np.eye(2)))), 1e-14)
        p1 = sphere_lift_pulse(orthoproject_pulse(self.x, w))
        p2 = sphere_lift_pulse(orthoproject_pulse(p1, w))
        self.assertLess(float(np.max(np.abs(p2 - p1))), 1e-14)

    def test_asym_barrier_semigroup_and_sign_invariance(self) -> None:
        z = np.array([[-5.0, -0.25, 0.0, 0.25, 5.0], [-1.2, 0.0, 3.4, -0.001, 10.0]])
        a1 = asym_barrier_pulse(z, ceiling=1.5, beta=1.25, alpha=0.4)
        a12 = asym_barrier_pulse(a1, ceiling=1.5, beta=1.25, alpha=0.6)
        a_sum = asym_barrier_pulse(z, ceiling=1.5, beta=1.25, alpha=1.0)
        self.assertLess(float(np.max(np.abs(a12 - a_sum))), 1e-14)
        self.assertTrue(np.array_equal(np.sign(z), np.sign(a_sum)))

    def test_sinkhorn_feature_and_kernel_inductive_gauge(self) -> None:
        col_s = fit_sinkhorn_feature_gauge(self.x, n_iters=10)
        y_all = sinkhorn_feature_pulse(self.x, col_scales=col_s)
        y_one = sinkhorn_feature_pulse(self.x[0:1, :], col_scales=col_s)
        self.assertLess(float(np.max(np.abs(y_all[0:1, :] - y_one))), 1e-14)
        b_pot = fit_sinkhorn_kernel_potentials(self.x, tau=0.25, n_iters=25)
        self.assertEqual(b_pot.shape, (self.x.shape[0],))
        self.assertTrue(np.all(np.isfinite(b_pot)))

    def test_schedules_and_metrics_helpers(self) -> None:
        d_vec = np.linspace(1.5, 0.5, self.x.shape[1])
        op1 = lambda arr, dt: wishart_mobius_pulse(arr, a=0.2, alpha=dt)
        op2 = lambda arr, dt: diagonal_scale_pulse(arr, d_vec, alpha=dt)
        self.assertEqual(len(run_single_shot(self.x, op1)), 2)
        self.assertEqual(len(run_forward_pair(self.x, op1, op2, steps=3, dt=0.5)), 4)
        self.assertEqual(len(run_reversed_pair(self.x, op1, op2, steps=3, dt=0.5)), 4)
        self.assertEqual(len(run_strang_pair(self.x, op1, op2, steps=3, dt=0.5)), 4)
        self.assertEqual(len(run_braided_wave(self.x, [op1, op2], steps=3, alpha_schedule=[1.0, 0.8, 0.5])), 4)
        self.assertGreater(incoherence_crest(self.x), 1.0)
        self.assertGreater(quant_3bit_sqnr_db(self.x), 0.0)
        self.assertAlmostEqual(gini_coefficient(np.ones(10)), 0.0, places=12)
        self.assertAlmostEqual(empirical_p_value(10.0, [1.0, 2.0, 3.0]), 0.25, places=12)
        sm = spectral_metrics(self.x)
        self.assertGreater(sm["kappa"], 1.0)

    def test_r5_must_fail_invalid_inputs(self) -> None:
        # Must-fail probes ensuring fail-closed validation (zero silent fallbacks)
        with self.assertRaises(ValueError):
            wishart_mobius_pulse(self.x, a=0.0)
        with self.assertRaises(ValueError):
            wishart_mobius_pulse(self.x, a=-0.5)
        with self.assertRaises(ValueError):
            cayley_so_chain_matrix(4, cos_num=3, sin_num=3, den=5)
        with self.assertRaises(ValueError):
            hadamard_matrix(6)
        with self.assertRaises(ValueError):
            cw_matrix(15)
        with self.assertRaises(ValueError):
            fit_background_projector(self.x, k=8)
        with self.assertRaises(ValueError):
            diagonal_scale_pulse(self.x, np.array([-1.0] * 8))
        with self.assertRaises(ValueError):
            fractional_so_matrix(reflection_matrix(4, axis=0), 0.5)
        with self.assertRaises(ValueError):
            bad_x = self.x.copy()
            bad_x[0, 0] = np.nan
            continuum_covariance(bad_x)
        with self.assertRaises(ValueError):
            classify_trajectory_regime([self.x, self.x])


class TestCrossOracleAndExperimentsSmoke(unittest.TestCase):
    def test_exact_q_oracle_matches_float64_mobius(self) -> None:
        oracle_script = _STUDY_ROOT / "scripts" / "exact_q_wave_oracle.py"
        proc = subprocess.run(
            [sys.executable, "-I", "-B", str(oracle_script)],
            check=True,
            capture_output=True,
            text=True,
        )
        data = json.loads(proc.stdout)
        self.assertEqual(data["status"], "PASS")
        self.assertTrue(data["zero_floats_in_ast"])
        self.assertTrue(data["zero_bare_asserts"])
        self.assertGreaterEqual(data["total_checks"], 400)

        # Cross-check exact rational kappa_1 at a=3/20 against float64 mobius_eigenvalue_exact
        k1_q = Fraction(data["witnesses"]["mobius_bifurcation"]["a_3_20_kappa1"])
        e1 = mobius_eigenvalue_exact(np.array([10.0, 0.01]), a=0.15, t=1.0)
        self.assertAlmostEqual(float(e1[0] / e1[1]), float(k1_q), places=12)

    def test_c1_through_c5_smoke_invariants(self) -> None:
        c1 = run_c1_wishart_mobius(n_null=20)
        self.assertLess(c1["bifurcation"]["0.15"]["max_exact_mobius_eig_error"], 1e-12)
        self.assertLess(c1["bifurcation"]["1.50"]["snapshots"]["32"]["trace_s"], 1e-3)
        self.assertGreater(
            c1["protocols"]["fwd_W_A_t4"]["sqnr_3bit_db"],
            c1["protocols"]["single_W_0.15"]["sqnr_3bit_db"] + 5.0,
        )

        c2 = run_c2_crossblock_vs_local(n_null=20)
        self.assertGreater(c2["order_commutator_tests"]["spike_10_to_1"]["CW_52_36"]["gain_XD_Q_over_XQ_D_db"], 5.0)
        self.assertAlmostEqual(
            c2["order_commutator_tests"]["isotropic_control"]["CW_52_36"]["gain_XD_Q_over_XQ_D_db"],
            0.0,
            places=10,
        )

        c3 = run_c3_chiral_so3(n_null=20)
        self.assertEqual(c3["arms"]["cayley_SO3_det_plus1"]["8"]["chiral_test_acc"], 1.0)
        self.assertEqual(c3["arms"]["reflection_O3_det_minus1"]["1"]["chiral_test_acc"], 0.0)
        self.assertEqual(c3["arms"]["reflection_O3_det_minus1"]["2"]["chiral_test_acc"], 1.0)
        self.assertEqual(c3["arms"]["braid_Psphere_cayley_SO3"]["8"]["chiral_test_acc"], 1.0)

        c4 = run_c4_epistemic_rag(sqlite_path=None, n_null=20)
        self.assertEqual(c4["corpus_info"]["dataset_mode"], "synthetic_ci_fallback")
        self.assertLess(c4["inductive_zero_leakage_max_diff"], 1e-12)
        self.assertLess(c4["pi_fix_psphere_t1_to_t8_max_diff"], 1e-12)

        c5 = run_c5_stability_and_splitting(n_null=20)
        self.assertGreater(c5["splitting_linear"]["strang_order"], 1.95)
        self.assertLess(c5["splitting_linear"]["lie_trotter_fwd_order"], 1.05)
        self.assertGreater(c5["splitting_nonlinear_2op_W_D"]["strang_order"], 1.90)
        self.assertGreater(c5["splitting_nonlinear_3op_palindrome"]["palindromic_5stage_order"], 1.90)
        self.assertLess(c5["splitting_nonlinear_3op_palindrome"]["non_palindromic_order"], 1.15)
        self.assertEqual(c5["phase_diagram"]["W_1.50_extinction"]["regime"], "extinction")
        self.assertEqual(c5["phase_diagram"]["Psphere_o_Qswap_o_Dpair_measure_2cycle"]["regime"], "2_cycle_measure")


if __name__ == "__main__":
    unittest.main()
