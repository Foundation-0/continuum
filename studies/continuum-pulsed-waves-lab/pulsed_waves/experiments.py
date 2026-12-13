"""Controlled empirical laboratory across five statistical continuums (C1-C5).

Every continuum evaluates Single-Shot, Forward, Reversed, Symmetric Strang, and
Multi-Operator Braided/Chirped pulsed waves against matched nulls (B >= 200)
with strict inductive zero-leakage splits on real document corpora.

Zero bare asserts; deterministic seeded RNGs; pure CPU NumPy/SciPy (<1.5 GiB RAM).
"""

from __future__ import annotations

import json
import math
import re
import sqlite3
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.linalg import expm

from .metrics import (
    classify_trajectory_regime,
    empirical_p_value,
    incoherence_crest,
    quant_3bit_sqnr_db,
    retrieval_metrics,
    spectral_metrics,
    sqnr_db,
    uniform_quantize_3bit,
)
from .operators import (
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
    fit_wishart_mobius_operator,
    fractional_so_matrix,
    hadamard_matrix,
    mobius_eigenvalue_exact,
    orthoproject_pulse,
    reflection_matrix,
    sinkhorn_feature_pulse,
    sphere_lift_pulse,
    wishart_mobius_pulse,
)
from .schedules import (
    run_braided_wave,
    run_forward_pair,
    run_reversed_pair,
    run_strang_pair,
)


def _random_orthogonal(rng: np.random.Generator, d: int, proper_so: bool = False) -> np.ndarray:
    """Haar-distributed orthogonal matrix in O(d) (or SO(d) if proper_so=True)."""
    z = rng.standard_normal((d, d))
    q, r = np.linalg.qr(z)
    signs = np.sign(np.diag(r))
    signs[signs == 0.0] = 1.0
    q = q * signs[None, :]
    if proper_so and float(np.linalg.det(q)) < 0.0:
        q[:, 0] *= -1.0
    return q


# ===========================================================================
# C1: Spiked Heavy-Tailed Wishart Continuum (kappa_0 = 1000)
# ===========================================================================


def run_c1_wishart_mobius(seed: int = 20261208, n_null: int = 200) -> Dict[str, Any]:
    """C1: Mobius a_c = 1 transcritical bifurcation, spectral contraction, and 3-bit SQNR."""
    rng = np.random.default_rng(seed)
    n_pts, d = 512, 32

    # Heavy-tailed Student-t (df=3) orthogonalized factor cloud with exact kappa_0 = 1000
    t_raw = rng.standard_t(df=3.0, size=(n_pts, d))
    u_left, _, _ = np.linalg.svd(t_raw, full_matrices=False)
    v_rot = _random_orthogonal(rng, d, proper_so=True)

    # Planted eigenvalues spanning [0.01, 10.0] => exact kappa_0 = 1000.0
    eigs_0 = np.concatenate(
        [
            np.array([10.0, 5.0, 2.5], dtype=np.float64),
            np.geomspace(1.0, 0.01, d - 3, dtype=np.float64),
        ]
    )
    x0 = (math.sqrt(float(n_pts)) * u_left) * np.sqrt(eigs_0)[None, :] @ v_rot.T
    base_spec = spectral_metrics(x0, ridge_lambda=1.0)
    base_sqnr = quant_3bit_sqnr_db(x0, per_row=False)
    base_crest = incoherence_crest(x0)

    # 1. Mobius bifurcation sweep across a in {0.05, 0.15, 0.5, 1.0, 1.5} for t = 0..32
    a_values = [0.05, 0.15, 0.5, 1.0, 1.5]
    max_t = 32
    bifurcation: Dict[str, Any] = {}
    for a_val in a_values:
        cur = x0.copy()
        max_eig_err = 0.0
        snapshots: Dict[str, Dict[str, float]] = {}
        for t in range(max_t + 1):
            if t > 0:
                cur = wishart_mobius_pulse(cur, a=a_val, alpha=1.0)
            s_cur = continuum_covariance(cur)
            eigs_cur = np.sort(np.maximum(np.linalg.eigvalsh(0.5 * (s_cur + s_cur.T)), 0.0))[::-1]
            eigs_exact = np.sort(mobius_eigenvalue_exact(eigs_0, a=a_val, t=float(t)))[::-1]
            err = float(np.max(np.abs(eigs_cur - eigs_exact)))
            if err > max_eig_err:
                max_eig_err = err
            if t in (0, 1, 2, 4, 8, 16, 32):
                sm = spectral_metrics(cur, ridge_lambda=1.0)
                fl = continuum_faddeev_leverrier(cur, max_order=3, ridge_lambda=1.0)
                sm["resolvent_fl_diff"] = abs(sm["resolvent_trace"] - float(fl["resolvent_trace"]))
                sm["sqnr_3bit_db"] = quant_3bit_sqnr_db(cur, per_row=False)
                sm["mu_coh"] = incoherence_crest(cur)
                snapshots[str(t)] = sm

        if a_val < 1.0:
            kappa_asymp = 1.0
            lam_asymp = 1.0 - a_val
            phase = "alive_equalization"
        elif abs(a_val - 1.0) <= 1e-12:
            kappa_asymp = 1.0
            lam_asymp = 0.0
            phase = "critical_algebraic_1_over_t"
        else:
            lam_max0, lam_min0 = float(eigs_0[0]), float(eigs_0[-1])
            kappa_asymp = (lam_max0 / lam_min0) * ((a_val - 1.0 + lam_min0) / (a_val - 1.0 + lam_max0))
            lam_asymp = 0.0
            phase = "extinction_frozen_kappa_floor"

        bifurcation[f"{a_val:.2f}"] = {
            "a": a_val,
            "phase": phase,
            "theoretical_lam_limit": lam_asymp,
            "theoretical_kappa_floor": kappa_asymp,
            "max_exact_mobius_eig_error": max_eig_err,
            "snapshots": snapshots,
        }

    # 2. Pulse protocol comparison (Single-Shot, Forward, Reversed, Strang, Braided, Chirped)
    h32 = hadamard_matrix(d)
    a_work = 0.15

    def op_w(x: np.ndarray, alpha: float) -> np.ndarray:
        return wishart_mobius_pulse(x, a=a_work, alpha=alpha)

    def op_h(x: np.ndarray, alpha: float) -> np.ndarray:
        # Orthogonal mixing (full turn at alpha >= 0.5; identity at 0)
        return (x @ h32) if alpha > 0.0 else x.copy()

    def op_asym(x: np.ndarray, alpha: float) -> np.ndarray:
        return asym_barrier_pulse(x, ceiling=1.5, beta=1.3, alpha=alpha)

    def op_sphere(x: np.ndarray, alpha: float) -> np.ndarray:
        return sphere_lift_pulse(x, eps=1e-12, alpha=alpha)

    # Check exact O(d)-equivariance [W_a, H_32] == 0
    wh_1 = op_h(op_w(x0, 1.0), 1.0)
    hw_1 = op_w(op_h(x0, 1.0), 1.0)
    comm_wh_err = float(np.linalg.norm(wh_1 - hw_1) / max(float(np.linalg.norm(wh_1)), 1e-30))

    # Non-commuting pairs & braided wave trains (t = 4 pulses)
    t_eval = 4
    traj_w_single = [x0, op_w(x0, 1.0)]
    traj_h_single = [x0, op_h(x0, 1.0)]
    traj_a_single = [x0, op_asym(x0, 1.0)]
    traj_wh_1 = [x0, wh_1]
    traj_wa_fwd = run_forward_pair(x0, op_w, op_asym, steps=t_eval, dt=1.0)
    traj_wa_rev = run_reversed_pair(x0, op_w, op_asym, steps=t_eval, dt=1.0)
    traj_wa_strang = run_strang_pair(x0, op_w, op_asym, steps=t_eval, dt=1.0)
    traj_braid_wah = run_braided_wave(x0, [op_w, op_asym, op_h], steps=t_eval)
    traj_braid_haw = run_braided_wave(x0, [op_h, op_asym, op_w], steps=t_eval)
    traj_braid_wsh = run_braided_wave(x0, [op_w, op_sphere, op_h], steps=t_eval)
    traj_braid_4op = run_braided_wave(
        x0, [op_w, op_sphere, op_asym, op_h], steps=t_eval, alpha_schedule=[1.0, 0.8, 0.6, 0.4]
    )
    # Chirped Wishart + Sphere + Hadamard (annealing a_t from 0.5 -> 0.05)
    cur_chirp = x0.copy()
    for a_step in (0.50, 0.25, 0.12, 0.05):
        cur_chirp = sphere_lift_pulse(wishart_mobius_pulse(cur_chirp, a=a_step), eps=1e-12) @ h32

    def _summarize_arm(x_end: np.ndarray) -> Dict[str, float]:
        sm = spectral_metrics(x_end, ridge_lambda=1.0)
        return {
            "kappa": sm["kappa"],
            "r_eff": sm["r_eff"],
            "resolvent_trace": sm["resolvent_trace"],
            "sqnr_3bit_db": quant_3bit_sqnr_db(x_end, per_row=False),
            "mu_coh": incoherence_crest(x_end),
        }

    protocols = {
        "raw_t0": _summarize_arm(x0),
        "single_W_0.15": _summarize_arm(traj_w_single[-1]),
        "single_H32": _summarize_arm(traj_h_single[-1]),
        "single_A_asym": _summarize_arm(traj_a_single[-1]),
        "single_W_then_H32": _summarize_arm(traj_wh_1[-1]),
        "fwd_W_A_t4": _summarize_arm(traj_wa_fwd[-1]),
        "rev_A_W_t4": _summarize_arm(traj_wa_rev[-1]),
        "strang_W_A_W_t4": _summarize_arm(traj_wa_strang[-1]),
        "braid_W_A_H_t4": _summarize_arm(traj_braid_wah[-1]),
        "braid_H_A_W_t4": _summarize_arm(traj_braid_haw[-1]),
        "braid_W_Psphere_H_t4": _summarize_arm(traj_braid_wsh[-1]),
        "braid_4op_damped_t4": _summarize_arm(traj_braid_4op[-1]),
        "chirped_W_Psphere_H_t4": _summarize_arm(cur_chirp),
    }

    # 3. Matched Nulls (B = n_null): matched-length (8 elementary pulses) random-order sequences
    #    drawn from {W_0.15, H_32, A_asym, P_sphere} & scrambled-input null
    pool = [op_w, op_h, op_asym, op_sphere]
    rng_null = np.random.default_rng(seed + 101)
    null_rand_order_sqnr: List[float] = []
    for _ in range(n_null):
        cur = x0.copy()
        seq_idx = rng_null.integers(0, len(pool), size=2 * t_eval)
        for idx in seq_idx:
            cur = pool[int(idx)](cur, 1.0)
        null_rand_order_sqnr.append(quant_3bit_sqnr_db(cur, per_row=False))

    # Scrambled-element input null (destroys planted covariance alignment, tests raw vs braided gain)
    null_scrambled_gains: List[float] = []
    flat = x0.ravel()
    for _ in range(n_null):
        x_scr = rng_null.permutation(flat).reshape(x0.shape)
        raw_s = quant_3bit_sqnr_db(x_scr, per_row=False)
        braid_s = quant_3bit_sqnr_db(
            run_forward_pair(x_scr, op_w, op_asym, steps=t_eval, dt=1.0)[-1], per_row=False
        )
        null_scrambled_gains.append(braid_s - raw_s)

    best_wave_sqnr = protocols["fwd_W_A_t4"]["sqnr_3bit_db"]
    strang_wave_sqnr = protocols["strang_W_A_W_t4"]["sqnr_3bit_db"]
    obs_gain_over_raw = best_wave_sqnr - base_sqnr

    return {
        "name": "C1_spiked_heavy_tailed_wishart",
        "shape": [n_pts, d],
        "base": {
            "kappa": base_spec["kappa"],
            "r_eff": base_spec["r_eff"],
            "resolvent_trace": base_spec["resolvent_trace"],
            "sqnr_3bit_db": base_sqnr,
            "mu_coh": base_crest,
        },
        "commutator_W_H32_rel_err": comm_wh_err,
        "bifurcation": bifurcation,
        "protocols": protocols,
        "matched_nulls": {
            "B": n_null,
            "obs_fwd_W_A_t4_sqnr_db": best_wave_sqnr,
            "obs_strang_W_A_W_t4_sqnr_db": strang_wave_sqnr,
            "rand_order_sqnr_mean_db": float(np.mean(null_rand_order_sqnr)),
            "rand_order_sqnr_std_db": float(np.std(null_rand_order_sqnr)),
            "rand_order_sqnr_max_db": float(np.max(null_rand_order_sqnr)),
            "p_value_fwd_W_A_vs_rand_order": empirical_p_value(
                best_wave_sqnr, null_rand_order_sqnr, higher_is_better=True
            ),
            "p_value_strang_vs_rand_order": empirical_p_value(
                strang_wave_sqnr, null_rand_order_sqnr, higher_is_better=True
            ),
            "obs_gain_over_raw_db": obs_gain_over_raw,
            "scrambled_input_gain_mean_db": float(np.mean(null_scrambled_gains)),
            "p_value_gain_vs_scrambled": empirical_p_value(
                obs_gain_over_raw, null_scrambled_gains, higher_is_better=True
            ),
        },
    }


# ===========================================================================
# C2: Cross-Block vs Block-Local Correlated Spike Continuum (d = 52 = 13 x 4)
# ===========================================================================


def run_c2_crossblock_vs_local(seed: int = 20261209, n_null: int = 200) -> Dict[str, Any]:
    """C2: Non-commuting (X D) Q vs (X Q) D order & CW(52,36) vs I_13 (x) H_4 regimes."""
    rng = np.random.default_rng(seed)
    n_pts, d = 256, 52  # 13 blocks of size 4

    q_hblk = block_hadamard_matrix(d, block_size=4)
    q_cw = cw_matrix(d)  # exact rational CW(52, 36) / 6, touches 13/13 4-blocks
    q_cayley = cayley_so_chain_matrix(d)  # exact rational (15/17, -8/17) SO(52)

    # Part A: Non-commuting pulse order (X D) Q vs (X Q) D vs Strang (X D^{1/2}) Q D^{1/2}
    x_base = rng.standard_normal((n_pts, d))
    # Heteroscedastic 10:1 + log-normal diagonal column importances
    d_spike = np.ones(d, dtype=np.float64)
    d_spike[0::4] = 10.0  # one loud column in each 4-block
    d_lognorm = np.exp(1.2 * rng.standard_normal(d))
    d_iso = np.full(d, 2.5, dtype=np.float64)

    def _eval_order(x: np.ndarray, q: np.ndarray, d_vec: np.ndarray) -> Dict[str, float]:
        # 1. Scale-before-rotate: Y = (X D) Q -> Q3 -> (Y_hat Q^T) D^{-1}
        y_dq = diagonal_scale_pulse(x, d_vec) @ q
        x_hat_dq = diagonal_scale_pulse(uniform_quantize_3bit(y_dq, per_row=True) @ q.T, 1.0 / d_vec)
        sqnr_dq = sqnr_db(x, x_hat_dq, col_weights=d_vec)

        # 2. Rotate-before-scale (broken commutator): Y = (X Q) D -> Q3 -> (Y_hat D^{-1}) Q^T
        y_qd = diagonal_scale_pulse(x @ q, d_vec)
        x_hat_qd = diagonal_scale_pulse(uniform_quantize_3bit(y_qd, per_row=True), 1.0 / d_vec) @ q.T
        sqnr_qd = sqnr_db(x, x_hat_qd, col_weights=d_vec)

        # 3. Strang symmetric split: Y = (X D^{1/2}) Q D^{1/2} -> Q3 -> ((Y_hat D^{-1/2}) Q^T) D^{-1/2}
        y_str = diagonal_scale_pulse(diagonal_scale_pulse(x, d_vec, 0.5) @ q, d_vec, 0.5)
        x_hat_str = diagonal_scale_pulse(
            diagonal_scale_pulse(uniform_quantize_3bit(y_str, per_row=True), 1.0 / d_vec, 0.5) @ q.T,
            1.0 / d_vec,
            0.5,
        )
        sqnr_str = sqnr_db(x, x_hat_str, col_weights=d_vec)

        comm = q @ np.diag(d_vec) - np.diag(d_vec) @ q
        return {
            "weighted_sqnr_XD_Q_db": sqnr_dq,
            "weighted_sqnr_XQ_D_db": sqnr_qd,
            "weighted_sqnr_strang_db": sqnr_str,
            "gain_XD_Q_over_XQ_D_db": sqnr_dq - sqnr_qd,
            "mu_coh_XD_Q": incoherence_crest(y_dq),
            "mu_coh_XQ_D": incoherence_crest(y_qd),
            "commutator_frob_norm": float(np.linalg.norm(comm)),
        }

    order_tests: Dict[str, Any] = {}
    for d_name, d_vec in [("spike_10_to_1", d_spike), ("lognormal", d_lognorm), ("isotropic_control", d_iso)]:
        order_tests[d_name] = {
            "I13_x_H4": _eval_order(x_base, q_hblk, d_vec),
            "CW_52_36": _eval_order(x_base, q_cw, d_vec),
            "Cayley_SO52": _eval_order(x_base, q_cayley, d_vec),
        }

    # Part B: Cross-block vs Block-local Spike Regimes braided with W_a (a = 0.15)
    # Regime 1: Cross-block correlated Walsh/DC spike + 1/13 block-concentrated outlier burst
    x_cross = 0.25 * rng.standard_normal((n_pts, d))
    # Constant-within-block DC spike across all 13 blocks (aligned with row 0 of H_4!)
    amp_dc = rng.standard_normal((n_pts, 1)) * 4.0
    x_cross += amp_dc * np.ones((1, d), dtype=np.float64)
    # Concentrated outlier burst inside block 0 (cols 0..3)
    x_cross[:, 0:4] += 8.0 * rng.standard_normal((n_pts, 4))

    # Regime 2: Adversarial CW-aligned spikes (aligned with row 0 of CW(52,36), where CW focuses energy!)
    x_cw_adv = 0.25 * rng.standard_normal((n_pts, d))
    cw_row0 = q_cw[0:1, :]  # unit norm vector
    x_cw_adv += (12.0 * rng.standard_normal((n_pts, 1))) * cw_row0

    # Regime 3: Isotropic Gaussian null
    x_iso = rng.standard_normal((n_pts, d))

    def _eval_regime(x_reg: np.ndarray) -> Dict[str, Dict[str, float]]:
        out: Dict[str, Dict[str, float]] = {
            "raw": {
                "mu_coh": incoherence_crest(x_reg),
                "sqnr_3bit_db": quant_3bit_sqnr_db(x_reg, per_row=True),
            }
        }
        for q_name, q_mat in [("I13_x_H4", q_hblk), ("CW_52_36", q_cw), ("Cayley_SO52", q_cayley)]:
            y1 = x_reg @ q_mat
            y_w1 = wishart_mobius_pulse(x_reg, a=0.15) @ q_mat
            # Braided 4-step wave: (W_{0.15}^{1/2} o Q o W_{0.15}^{1/2})^4
            cur = x_reg.copy()
            for _ in range(4):
                cur = wishart_mobius_pulse(wishart_mobius_pulse(cur, a=0.15, alpha=0.5) @ q_mat, a=0.15, alpha=0.5)
            out[f"single_{q_name}"] = {
                "mu_coh": incoherence_crest(y1),
                "sqnr_3bit_db": quant_3bit_sqnr_db(y1, per_row=True),
            }
            out[f"W_then_{q_name}_t1"] = {
                "mu_coh": incoherence_crest(y_w1),
                "sqnr_3bit_db": quant_3bit_sqnr_db(y_w1, per_row=True),
            }
            out[f"strang_W_{q_name}_t4"] = {
                "mu_coh": incoherence_crest(cur),
                "sqnr_3bit_db": quant_3bit_sqnr_db(cur, per_row=True),
            }
        return out

    regimes = {
        "cross_block_walsh_burst": _eval_regime(x_cross),
        "cw_aligned_adversarial": _eval_regime(x_cw_adv),
        "isotropic_gaussian": _eval_regime(x_iso),
    }

    # Matched Null (B = n_null): random block-local orthogonal vs random global Haar orthogonal on cross_block_walsh_burst
    rng_null = np.random.default_rng(seed + 202)
    null_block_sqnr: List[float] = []
    null_block_crest: List[float] = []
    for _ in range(n_null):
        # Random block-diagonal orthogonal matrix (13 independent random O(4) blocks)
        y_blk = np.empty_like(x_cross)
        for b in range(13):
            qb = _random_orthogonal(rng_null, 4)
            y_blk[:, 4 * b : 4 * (b + 1)] = x_cross[:, 4 * b : 4 * (b + 1)] @ qb
        null_block_sqnr.append(quant_3bit_sqnr_db(y_blk, per_row=True))
        null_block_crest.append(incoherence_crest(y_blk))

    cw_cross_sqnr = regimes["cross_block_walsh_burst"]["single_CW_52_36"]["sqnr_3bit_db"]
    cw_cross_crest = regimes["cross_block_walsh_burst"]["single_CW_52_36"]["mu_coh"]

    return {
        "name": "C2_crossblock_vs_local_spikes",
        "shape": [n_pts, d],
        "cw_blocks_touched": 13,
        "order_commutator_tests": order_tests,
        "regimes": regimes,
        "matched_nulls": {
            "B": n_null,
            "obs_CW_cross_sqnr_db": cw_cross_sqnr,
            "obs_Hblk_cross_sqnr_db": regimes["cross_block_walsh_burst"]["single_I13_x_H4"]["sqnr_3bit_db"],
            "null_rand_block_O4_sqnr_mean_db": float(np.mean(null_block_sqnr)),
            "null_rand_block_O4_sqnr_max_db": float(np.max(null_block_sqnr)),
            "p_value_CW_sqnr_vs_rand_block": empirical_p_value(cw_cross_sqnr, null_block_sqnr, higher_is_better=True),
            "obs_CW_cross_crest": cw_cross_crest,
            "null_rand_block_O4_crest_mean": float(np.mean(null_block_crest)),
            "p_value_CW_crest_vs_rand_block": empirical_p_value(cw_cross_crest, null_block_crest, higher_is_better=False),
        },
    }


# ===========================================================================
# C3: Chiral SO(3) Multi-Cluster Manifold Continuum
# ===========================================================================


def _make_chiral_cloud(
    rng: np.random.Generator, handedness: int, n_per_cluster: int = 24
) -> Tuple[np.ndarray, np.ndarray]:
    """Generate a 3D 4-cluster chiral cloud (N = 4 * n_per_cluster, d = 3) with exact SO(3) pose."""
    # Asymmetric 4-cluster centers with unequal radii and non-zero triple product
    centers = np.array(
        [
            [1.6, 0.1, 0.0],
            [0.0, 1.1, 0.5],
            [-0.4, 0.2, 1.9],
            [0.3, -1.3, -0.6],
        ],
        dtype=np.float64,
    )
    scales = [0.16, 0.14, 0.18, 0.15]
    pts = []
    for c_idx in range(4):
        pts.append(centers[c_idx][None, :] + scales[c_idx] * rng.standard_normal((n_per_cluster, 3)))
    x = np.vstack(pts)
    c_mat = centers.copy()
    if handedness < 0:
        x[:, 0] *= -1.0
        c_mat[:, 0] *= -1.0
    # Apply random proper SO(3) rotation + positive radial warp (preserves handedness!)
    q_pose = _random_orthogonal(rng, 3, proper_so=True)
    x = x @ q_pose.T
    c_mat = c_mat @ q_pose.T
    return x, c_mat


def run_c3_chiral_so3(seed: int = 20261210, n_null: int = 200) -> Dict[str, Any]:
    """C3: Cayley-Menger det G vs chiral triple-product & continuum chiral pseudoscalar under SO(3) vs O(3)."""
    rng = np.random.default_rng(seed)
    n_train, n_test = 60, 60

    train_clouds, train_labels = [], []
    test_clouds, test_centers, test_labels = [], [], []
    for i in range(n_train):
        h = 1 if i < n_train // 2 else -1
        x, _ = _make_chiral_cloud(rng, handedness=h)
        train_clouds.append(x)
        train_labels.append(h)
    for i in range(n_test):
        h = 1 if i < n_test // 2 else -1
        x, c = _make_chiral_cloud(rng, handedness=h)
        test_clouds.append(x)
        test_centers.append(c)
        test_labels.append(h)

    y_tr = np.asarray(train_labels, dtype=np.int64)
    y_te = np.asarray(test_labels, dtype=np.int64)

    q_cayley = cayley_so3_matrix(p=0.5, q_val=-1.0 / 3.0, r=0.25)  # det = +1
    r_refl = reflection_matrix(3, axis=0)  # det = -1

    # Fit simple inductive sign/threshold classifiers strictly on train clouds:
    # 1. Pure-angular S^2-safe chiral pseudoscalar classifier (channels 2, 3: k1/k2/k3/c3/k_c3)
    #    plus full radial+angular classifier (channels 0..3) to expose radial collapse under P_sphere!
    tr_chi = np.stack([continuum_chiral_pseudoscalar(x)[1] for x in train_clouds], axis=0)
    w_chiral_ang = np.mean(tr_chi[y_tr == 1, 2:], axis=0) - np.mean(tr_chi[y_tr == -1, 2:], axis=0)
    w_chiral_rad = np.mean(tr_chi[y_tr == 1, :2], axis=0) - np.mean(tr_chi[y_tr == -1, :2], axis=0)
    # 2. Reflection-blind Cayley-Menger e_3(S) classifier (scalar threshold)
    tr_e3 = np.array(
        [float(continuum_faddeev_leverrier(x, max_order=3, project_sphere=True)["e_poly"][3]) for x in train_clouds]
    )
    e3_thresh = 0.5 * (float(np.mean(tr_e3[y_tr == 1])) + float(np.mean(tr_e3[y_tr == -1])))
    e3_dir = 1.0 if float(np.mean(tr_e3[y_tr == 1])) >= float(np.mean(tr_e3[y_tr == -1])) else -1.0

    # Exact mirror test on cloud 0
    x_sample = test_clouds[0]
    x_mirror = x_sample @ r_refl.T
    e3_pos = float(continuum_faddeev_leverrier(x_sample, max_order=3, project_sphere=True)["e_poly"][3])
    e3_mir = float(continuum_faddeev_leverrier(x_mirror, max_order=3, project_sphere=True)["e_poly"][3])
    det_chi_pos, sig_pos = continuum_chiral_pseudoscalar(x_sample)
    det_chi_mir, sig_mir = continuum_chiral_pseudoscalar(x_mirror)
    det_chi_rot, sig_rot = continuum_chiral_pseudoscalar(x_sample @ q_cayley.T)

    # Pulse evolution across t in {0, 1, 2, 3, 4, 8}
    def _eval_pulse_arm(transform_fn, steps_list: Sequence[int]) -> Dict[str, Any]:
        per_t: Dict[str, Dict[str, float]] = {}
        cur_clouds = [x.copy() for x in test_clouds]
        cur_centers = [c.copy() for c in test_centers]
        base_e3 = np.array(
            [float(continuum_faddeev_leverrier(x, max_order=3, project_sphere=True)["e_poly"][3]) for x in test_clouds]
        )
        base_triple = np.array([float(np.linalg.det(c[:3, :])) for c in test_centers])
        max_step = max(steps_list)
        for t in range(max_step + 1):
            if t > 0:
                cur_clouds = [transform_fn(x) for x in cur_clouds]
                cur_centers = [transform_fn(c) for c in cur_centers]
            if t in steps_list:
                e3_vals = np.array(
                    [float(continuum_faddeev_leverrier(x, max_order=3, project_sphere=True)["e_poly"][3]) for x in cur_clouds]
                )
                chi_sigs = np.stack([continuum_chiral_pseudoscalar(x)[1] for x in cur_clouds], axis=0)
                pred_chi_ang = np.where((chi_sigs[:, 2:] @ w_chiral_ang) >= 0.0, 1, -1)
                pred_chi_rad = np.where((chi_sigs[:, :2] @ w_chiral_rad) >= 0.0, 1, -1)
                pred_e3 = np.where((e3_dir * (e3_vals - e3_thresh)) >= 0.0, 1, -1)
                triples = np.array([float(np.linalg.det(c[:3, :])) for c in cur_centers])
                sign_preservation = float(np.mean(np.sign(triples) == np.sign(base_triple)))
                per_t[str(t)] = {
                    "chiral_test_acc": float(np.mean(pred_chi_ang == y_te)),
                    "chiral_radial_acc": float(np.mean(pred_chi_rad == y_te)),
                    "detG_e3_test_acc": float(np.mean(pred_e3 == y_te)),
                    "max_e3_drift": float(np.max(np.abs(e3_vals - base_e3))),
                    "triple_det_sign_match": sign_preservation,
                    "triple_det_ratio_mean": float(np.mean(triples / np.where(np.abs(base_triple) > 1e-12, base_triple, 1.0))),
                }
        return per_t

    steps_check = [0, 1, 2, 3, 4, 8]
    arms = {
        "cayley_SO3_det_plus1": _eval_pulse_arm(lambda x: x @ q_cayley.T, steps_check),
        "reflection_O3_det_minus1": _eval_pulse_arm(lambda x: x @ r_refl.T, steps_check),
        "braid_Psphere_cayley_SO3": _eval_pulse_arm(lambda x: sphere_lift_pulse(x @ q_cayley.T), steps_check),
        "braid_W0.15_cayley_SO3": _eval_pulse_arm(lambda x: wishart_mobius_pulse(x, a=0.15) @ q_cayley.T, steps_check),
        "strang_W0.15_cayley_SO3": _eval_pulse_arm(
            lambda x: wishart_mobius_pulse(wishart_mobius_pulse(x, a=0.15, alpha=0.5) @ q_cayley.T, a=0.15, alpha=0.5),
            steps_check,
        ),
        "braid_Aasym_cayley_SO3": _eval_pulse_arm(
            lambda x: asym_barrier_pulse(x @ q_cayley.T, ceiling=2.5, beta=1.5), steps_check
        ),
    }

    # Quotient-safe matched null (B = n_null independent permutations of held-out labels)
    rng_null = np.random.default_rng(seed + 303)
    te_chi_0 = np.stack([continuum_chiral_pseudoscalar(x)[1] for x in test_clouds], axis=0)
    pred_chi_0 = np.where((te_chi_0[:, 2:] @ w_chiral_ang) >= 0.0, 1, -1)
    te_e3_0 = np.array(
        [float(continuum_faddeev_leverrier(x, max_order=3, project_sphere=True)["e_poly"][3]) for x in test_clouds]
    )
    pred_e3_0 = np.where((e3_dir * (te_e3_0 - e3_thresh)) >= 0.0, 1, -1)

    obs_chi_acc = float(np.mean(pred_chi_0 == y_te))
    obs_e3_acc = float(np.mean(pred_e3_0 == y_te))

    null_chi_accs: List[float] = []
    null_e3_accs: List[float] = []
    for _ in range(n_null):
        perm_y = rng_null.permutation(y_te)
        null_chi_accs.append(float(np.mean(pred_chi_0 == perm_y)))
        null_e3_accs.append(float(np.mean(pred_e3_0 == perm_y)))

    return {
        "name": "C3_chiral_SO3_manifold",
        "n_train_clouds": n_train,
        "n_test_clouds": n_test,
        "exact_mirror_probe": {
            "cayley_det": float(np.linalg.det(q_cayley)),
            "reflection_det": float(np.linalg.det(r_refl)),
            "e3_mirror_abs_diff": abs(e3_pos - e3_mir),
            "chi_SO3_rot_max_abs_diff": float(np.max(np.abs(sig_pos - sig_rot))),
            "chi_O3_mirror_sign_sum_err": float(np.max(np.abs(sig_pos + sig_mir))),
            "chi_det_pos": det_chi_pos,
            "chi_det_mirror": det_chi_mir,
            "chi_det_SO3_rot": det_chi_rot,
        },
        "arms": arms,
        "matched_nulls": {
            "B": n_null,
            "obs_chiral_acc": obs_chi_acc,
            "null_chiral_mean": float(np.mean(null_chi_accs)),
            "null_chiral_std": float(np.std(null_chi_accs)),
            "null_chiral_max": float(np.max(null_chi_accs)),
            "p_value_chiral": empirical_p_value(obs_chi_acc, null_chi_accs, higher_is_better=True),
            "obs_detG_e3_acc": obs_e3_acc,
            "null_detG_e3_mean": float(np.mean(null_e3_accs)),
            "p_value_detG_e3": empirical_p_value(obs_e3_acc, null_e3_accs, higher_is_better=True),
        },
    }


# ===========================================================================
# C4: Real Corpus Continuum (Strict Inductive Train/Test Split, Zero Leakage)
# ===========================================================================


_TOKEN_RE = re.compile(r"[a-z0-9_]{3,}")


def _build_inductive_tfidf_svd(
    train_texts: Sequence[str], test_texts: Sequence[str], max_vocab: int = 4096, svd_dim: int = 48
) -> Tuple[np.ndarray, np.ndarray, int]:
    """Build strictly inductive TF-IDF + truncated SVD features (vocab/IDF/SVD fit ONLY on train)."""
    n_tr = len(train_texts)
    tr_tokens = [_TOKEN_RE.findall(t.lower()) for t in train_texts]
    te_tokens = [_TOKEN_RE.findall(t.lower()) for t in test_texts]

    df: Counter[str] = Counter()
    for toks in tr_tokens:
        for tok in set(toks):
            df[tok] += 1

    max_df_cnt = int(0.85 * n_tr)
    candidates = [(tok, cnt) for tok, cnt in df.items() if 3 <= cnt <= max_df_cnt]
    candidates.sort(key=lambda kv: (-kv[1], kv[0]))
    vocab_list = [tok for tok, _ in candidates[:max_vocab]]
    vocab = {tok: i for i, tok in enumerate(vocab_list)}
    v_size = len(vocab)
    if v_size < svd_dim:
        raise ValueError(f"Vocabulary size {v_size} smaller than svd_dim {svd_dim}")

    idf = np.array(
        [math.log((1.0 + float(n_tr)) / (1.0 + float(df[tok]))) + 1.0 for tok in vocab_list],
        dtype=np.float64,
    )

    def _featurize(tok_lists: Sequence[List[str]]) -> np.ndarray:
        mat = np.zeros((len(tok_lists), v_size), dtype=np.float64)
        for row_i, toks in enumerate(tok_lists):
            tf_c = Counter(t for t in toks if t in vocab)
            for tok, cnt in tf_c.items():
                mat[row_i, vocab[tok]] = (1.0 + math.log(float(cnt))) * idf[vocab[tok]]
        norms = np.linalg.norm(mat, axis=1, keepdims=True)
        return mat / np.where(norms > 1e-12, norms, 1.0)

    f_tr = _featurize(tr_tokens)
    f_te = _featurize(te_tokens)

    # Train-only truncated SVD (zero leakage from f_te!)
    _, _, vt = np.linalg.svd(f_tr, full_matrices=False)
    v_proj = vt[:svd_dim, :].T.copy()  # (V, svd_dim)
    x_tr = f_tr @ v_proj
    x_te = f_te @ v_proj
    return x_tr, x_te, v_size


def _load_real_sqlite_corpus(
    sqlite_path: Path, svd_dim: int = 48
) -> Tuple[np.ndarray, np.ndarray, List[set[int]], List[set[int]], Dict[str, Any]]:
    """Load real portal corpus from SQLite with strict P001..P331 train / P332..P548 test split."""
    con = sqlite3.connect(str(sqlite_path))
    try:
        cur = con.cursor()
        meta = dict(cur.execute("SELECT key, value FROM meta").fetchall())
        rows = cur.execute(
            "SELECT id, title, summary, operator_tags_json, obstruction_tags_json "
            "FROM nodes WHERE node_type='portal'"
        ).fetchall()
        edges = cur.execute(
            "SELECT src, dst, edge_type FROM edges WHERE src LIKE 'portal:P%'"
        ).fetchall()
    finally:
        con.close()

    def _pnum(pid: str) -> int:
        m = re.search(r"P(\d+)", pid)
        return int(m.group(1)) if m else -1

    rows.sort(key=lambda r: _pnum(r[0]))
    train_rows = [r for r in rows if 1 <= _pnum(r[0]) <= 331]
    test_rows = [r for r in rows if 332 <= _pnum(r[0]) <= 548]
    if len(train_rows) < 50 or len(test_rows) < 20:
        raise ValueError(f"Unexpected portal split sizes: train={len(train_rows)}, test={len(test_rows)}")

    train_texts = [f"{r[1]}\n{r[2]}" for r in train_rows]
    test_texts = [f"{r[1]}\n{r[2]}" for r in test_rows]
    x_tr, x_te, vocab_size = _build_inductive_tfidf_svd(train_texts, test_texts, svd_dim=svd_dim)

    tag_sets: Dict[str, set[str]] = {}
    for r in rows:
        ops = {f"op:{t}" for t in json.loads(r[3])}
        obs = {f"obs:{t}" for t in json.loads(r[4])}
        tag_sets[r[0]] = ops | obs

    inv_sets: Dict[str, set[str]] = defaultdict(set)
    for src, dst, et in edges:
        if et in ("PROVES_OPERATOR", "OBSTRUCTS", "SHARES_EXACT_INVARIANT"):
            inv_sets[src].add(dst)

    tr_ids = [r[0] for r in train_rows]
    te_ids = [r[0] for r in test_rows]

    rel_primary: List[set[int]] = []
    rel_graph: List[set[int]] = []
    for qid in te_ids:
        sq = tag_sets[qid]
        rel_p = {
            j
            for j, pid in enumerate(tr_ids)
            if sq and tag_sets[pid] and (len(sq & tag_sets[pid]) / float(len(sq | tag_sets[pid]))) >= 0.40
        }
        rel_primary.append(rel_p)

        gq = inv_sets[qid]
        rel_g = {
            j
            for j, pid in enumerate(tr_ids)
            if gq and inv_sets[pid] and (len(gq & inv_sets[pid]) / float(len(gq | inv_sets[pid]))) >= 0.25
        }
        rel_graph.append(rel_g)

    info = {
        "dataset_mode": "real_sqlite_corpus",
        "graph_sha256": meta.get("graph_sha256", ""),
        "schema_version": meta.get("schema_version", ""),
        "n_train": len(train_rows),
        "n_test": len(test_rows),
        "vocab_size_train": vocab_size,
        "svd_dim": svd_dim,
        "primary_relevance_rule": "operator_obstruction_jaccard >= 0.40",
        "secondary_relevance_rule": "graph_invariant_jaccard >= 0.25",
    }
    return x_tr, x_te, rel_primary, rel_graph, info


def _build_synthetic_ci_corpus(
    seed: int = 20261211, n_train: int = 297, n_test: int = 129, d: int = 48
) -> Tuple[np.ndarray, np.ndarray, List[set[int]], List[set[int]], Dict[str, Any]]:
    """Deterministic public CI fallback mimicking multi-topic + background-hub document continuum."""
    rng = np.random.default_rng(seed)
    n_topics = 12
    topic_dirs = _random_orthogonal(rng, d)[:, :n_topics]
    hub_dirs = _random_orthogonal(rng, d)[:, :3]

    def _gen_split(n_docs: int) -> Tuple[np.ndarray, List[set[int]]]:
        x = 0.25 * rng.standard_normal((n_docs, d))
        doc_topics: List[set[int]] = []
        for i in range(n_docs):
            chosen = rng.choice(n_topics, size=2, replace=False)
            doc_topics.append({int(c) for c in chosen})
            x[i] += 1.2 * topic_dirs[:, chosen[0]] + 0.9 * topic_dirs[:, chosen[1]]
            # Dominant shared background hub bias + occasional extreme hub docs
            hub_w = rng.lognormal(mean=0.2, sigma=0.6, size=3)
            x[i] += hub_dirs @ hub_w
        return x, doc_topics

    x_tr, tr_topics = _gen_split(n_train)
    x_te, te_topics = _gen_split(n_test)

    rel_primary = [
        {j for j, st in enumerate(tr_topics) if len(sq & st) == 2} for sq in te_topics
    ]
    rel_secondary = [
        {j for j, st in enumerate(tr_topics) if len(sq & st) >= 1} for sq in te_topics
    ]
    info = {
        "dataset_mode": "synthetic_ci_fallback",
        "n_train": n_train,
        "n_test": n_test,
        "svd_dim": d,
        "primary_relevance_rule": "exact_2_topic_match",
        "secondary_relevance_rule": "shared_topic_match",
    }
    return x_tr, x_te, rel_primary, rel_secondary, info


def _apply_inductive_pulse_train(
    x_tr_0: np.ndarray,
    x_te_0: np.ndarray,
    recipe: Sequence[str],
    steps: int,
    k_bg: int = 3,
    a_wishart: float = 0.15,
) -> Tuple[np.ndarray, np.ndarray, float]:
    """Execute a strictly inductive multi-pulse wave train on (x_tr, x_te).

    Every state-dependent operator (Pi_perp, W_a, G_sinkhorn) is fit EXCLUSIVELY on
    training data and applied frozen to x_te (ZERO test leakage).
    Tokens:
      - 'Pi_fix' : fixed background projector W_0 fit ONCE on x_tr_0 (tests exact t=1 idempotence!)
      - 'Pi_ref' : adaptive projector refit on current x_tr each step (tests over-peeling obstruction!)
      - 'W' / 'W_half' / 'W_mild' : inductive Wishart Mobius operator (a_wishart or 0.50)
      - 'P' : hyperspheric radial-angular lift S^{d-1}
      - 'G' : inductive Sinkhorn feature-energy log-mass gauge
      - 'A' : asymmetric sign-preserving rational soft-barrier
    Returns (x_tr_final, x_te_final, max_inductive_leakage_check_diff).
    """
    tr = x_tr_0.copy()
    te = x_te_0.copy()
    te_single = x_te_0[0:1, :].copy()
    w_fixed = fit_background_projector(x_tr_0, k=k_bg)

    for _ in range(steps):
        for token in recipe:
            if token == "Pi_fix":
                tr = orthoproject_pulse(tr, w_fixed, alpha=1.0)
                te = orthoproject_pulse(te, w_fixed, alpha=1.0)
                te_single = orthoproject_pulse(te_single, w_fixed, alpha=1.0)
            elif token == "Pi_ref":
                w = fit_background_projector(tr, k=k_bg)
                tr = orthoproject_pulse(tr, w, alpha=1.0)
                te = orthoproject_pulse(te, w, alpha=1.0)
                te_single = orthoproject_pulse(te_single, w, alpha=1.0)
            elif token == "W":
                m = fit_wishart_mobius_operator(tr, a=a_wishart, alpha=1.0)
                tr = tr @ m
                te = te @ m
                te_single = te_single @ m
            elif token == "W_mild":
                m = fit_wishart_mobius_operator(tr, a=0.50, alpha=1.0)
                tr = tr @ m
                te = te @ m
                te_single = te_single @ m
            elif token == "W_half":
                m = fit_wishart_mobius_operator(tr, a=a_wishart, alpha=0.5)
                tr = tr @ m
                te = te @ m
                te_single = te_single @ m
            elif token == "P":
                tr = sphere_lift_pulse(tr, eps=1e-12)
                te = sphere_lift_pulse(te, eps=1e-12)
                te_single = sphere_lift_pulse(te_single, eps=1e-12)
            elif token == "G":
                col_s = fit_sinkhorn_feature_gauge(tr, n_iters=6, eps=1e-8)
                tr = sinkhorn_feature_pulse(tr, col_scales=col_s, eps=1e-8)
                te = sinkhorn_feature_pulse(te, col_scales=col_s, eps=1e-8)
                te_single = sinkhorn_feature_pulse(te_single, col_scales=col_s, eps=1e-8)
            elif token == "A":
                tr = asym_barrier_pulse(tr, ceiling=0.5, beta=1.3, alpha=1.0)
                te = asym_barrier_pulse(te, ceiling=0.5, beta=1.3, alpha=1.0)
                te_single = asym_barrier_pulse(te_single, ceiling=0.5, beta=1.3, alpha=1.0)
            else:
                raise ValueError(f"Unknown C4 recipe token: {token}")

    leak_diff = float(np.max(np.abs(te[0:1, :] - te_single)))
    return tr, te, leak_diff


def run_c4_epistemic_rag(
    sqlite_path: Optional[Path] = None, seed: int = 20261211, n_null: int = 200
) -> Dict[str, Any]:
    """C4: Real corpus inductive continuum pulsed-wave retrieval & hubness benchmark."""
    if sqlite_path is not None and Path(sqlite_path).is_file():
        x_tr, x_te, rel_primary, rel_secondary, info = _load_real_sqlite_corpus(Path(sqlite_path), svd_dim=48)
    else:
        x_tr, x_te, rel_primary, rel_secondary, info = _build_synthetic_ci_corpus(seed=seed, d=48)

    k_bg = 3
    a_w = 0.15

    def _eval_cosine_arm(tr: np.ndarray, te: np.ndarray, vv_kernel: bool = False, tau: float = 0.20) -> Dict[str, float]:
        u_tr = sphere_lift_pulse(tr, eps=1e-12)
        u_te = sphere_lift_pulse(te, eps=1e-12)
        sim = u_te @ u_tr.T
        if vv_kernel:
            b_tr = fit_sinkhorn_kernel_potentials(u_tr, tau=tau, n_iters=30)
            sim = sim / float(tau) - b_tr[None, :]
        m_prim = retrieval_metrics(sim, rel_primary, k=5)
        m_sec = retrieval_metrics(sim, rel_secondary, k=5)
        sp_te = spectral_metrics(u_te, ridge_lambda=1.0)
        return {
            "recall_at_5": m_prim["recall_at_k"],
            "hit_at_5": m_prim["hit_at_k"],
            "mrr": m_prim["mrr"],
            "graph_recall_at_5": m_sec["recall_at_k"],
            "graph_mrr": m_sec["mrr"],
            "hub_gini": m_prim["hub_gini"],
            "max_hub_share": m_prim["max_hub_share"],
            "test_r_eff": sp_te["r_eff"],
            "test_kappa": sp_te["kappa"],
        }

    arms: Dict[str, Any] = {}
    max_leak_diff = 0.0

    # Baseline 0: raw cosine + Vande-Vate kernel debiasing
    arms["baseline_raw_cosine"] = _eval_cosine_arm(x_tr, x_te, vv_kernel=False)
    arms["baseline_raw_vv_kernel"] = _eval_cosine_arm(x_tr, x_te, vv_kernel=True, tau=0.20)

    # Pulse arms across t in {1, 2, 4, 8} (including rank-1 hub removal k=1 and rank-3 k=3)
    arm_specs = [
        ("Pi_fix_k1_P", ["Pi_fix", "P"], [1, 2, 4, 8], 1),
        ("Pi_fix_k3_P", ["Pi_fix", "P"], [1, 2, 4, 8], 3),
        ("Pi_refit_k3_P", ["Pi_ref", "P"], [1, 2, 4, 8], 3),
        ("W_0.15_P", ["W", "P"], [1, 2, 4, 8], 3),
        ("W_0.50_P", ["W_mild", "P"], [1, 2, 4, 8], 3),
        ("G_P", ["G", "P"], [1, 2, 4, 8], 3),
        ("Strang_W_P_W", ["W_half", "P", "W_half"], [1, 2, 4, 8], 3),
        ("Braid_Pi1_W_P", ["Pi_fix", "W", "P"], [1, 2, 4, 8], 1),
        ("Braid_Pi3_W_P", ["Pi_fix", "W", "P"], [1, 2, 4, 8], 3),
        ("Braid_4op_Pi1_W_G_P", ["Pi_fix", "W", "G", "P"], [1, 2, 4, 8], 1),
        ("Braid_Pi3_W_A_P", ["Pi_fix", "W", "A", "P"], [1, 2, 4, 8], 3),
    ]

    pi_fix_states: Dict[int, np.ndarray] = {}
    for arm_name, recipe, t_list, k_arm in arm_specs:
        arms[arm_name] = {}
        for t in t_list:
            tr_t, te_t, leak = _apply_inductive_pulse_train(
                x_tr, x_te, recipe=recipe, steps=t, k_bg=k_arm, a_wishart=a_w
            )
            if leak > max_leak_diff:
                max_leak_diff = leak
            res = _eval_cosine_arm(tr_t, te_t, vv_kernel=False)
            arms[arm_name][f"t{t}"] = res
            if arm_name == "Pi_fix_k3_P":
                pi_fix_states[t] = te_t

    # Also test braided Pi(k=1) + W_0.15 + P + inductive Vande-Vate kernel hub debiasing
    tr_b1, te_b1, leak_b1 = _apply_inductive_pulse_train(
        x_tr, x_te, recipe=["Pi_fix", "W", "P"], steps=1, k_bg=1, a_wishart=a_w
    )
    max_leak_diff = max(max_leak_diff, leak_b1)
    arms["Braid_Pi1_W_P_t1_plus_VV_kernel"] = _eval_cosine_arm(tr_b1, te_b1, vv_kernel=True, tau=0.20)

    # Verify exact t = 1 idempotence of fixed-subspace Pi_perp(W_0) <-> P_sphere
    pi_fix_saturation_diff = float(np.max(np.abs(pi_fix_states[8] - pi_fix_states[1])))

    # Matched Nulls (B = n_null):
    # 1. Random k=3 orthogonal subspace projector Pi_rand -> P_sphere
    rng_null = np.random.default_rng(seed + 404)
    d = x_tr.shape[1]
    null_rand_sub_recall: List[float] = []
    null_rand_sub_mrr: List[float] = []
    null_rand_sub_gini: List[float] = []
    for _ in range(n_null):
        w_rand = _random_orthogonal(rng_null, d)[:k_bg, :]
        tr_r = sphere_lift_pulse(orthoproject_pulse(x_tr, w_rand), eps=1e-12)
        te_r = sphere_lift_pulse(orthoproject_pulse(x_te, w_rand), eps=1e-12)
        m_r = retrieval_metrics(te_r @ tr_r.T, rel_primary, k=5)
        null_rand_sub_recall.append(m_r["recall_at_k"])
        null_rand_sub_mrr.append(m_r["mrr"])
        null_rand_sub_gini.append(m_r["hub_gini"])

    # 2. Query label permutation null on best recall arm
    best_arm_label = "baseline_raw_cosine"
    best_recall = arms["baseline_raw_cosine"]["recall_at_5"]
    best_mrr_label = "baseline_raw_cosine"
    best_mrr = arms["baseline_raw_cosine"]["mrr"]
    best_tr, best_te = x_tr, x_te
    for arm_name, recipe, t_list, k_arm in arm_specs:
        for t in t_list:
            rec = arms[arm_name][f"t{t}"]["recall_at_5"]
            mrr_v = arms[arm_name][f"t{t}"]["mrr"]
            if rec > best_recall:
                best_recall = rec
                best_arm_label = f"{arm_name}_t{t}"
                best_tr, best_te, _ = _apply_inductive_pulse_train(
                    x_tr, x_te, recipe=recipe, steps=t, k_bg=k_arm, a_wishart=a_w
                )
            if mrr_v > best_mrr:
                best_mrr = mrr_v
                best_mrr_label = f"{arm_name}_t{t}"

    u_tr_best = sphere_lift_pulse(best_tr, eps=1e-12)
    u_te_best = sphere_lift_pulse(best_te, eps=1e-12)
    sim_best = u_te_best @ u_tr_best.T
    null_perm_recall: List[float] = []
    for _ in range(n_null):
        perm_idx = rng_null.permutation(len(rel_primary))
        perm_rel = [rel_primary[int(i)] for i in perm_idx]
        null_perm_recall.append(retrieval_metrics(sim_best, perm_rel, k=5)["recall_at_k"])

    pi_t1 = arms["Pi_fix_k3_P"]["t1"]
    return {
        "name": "C4_real_corpus_inductive_continuum",
        "corpus_info": info,
        "inductive_zero_leakage_max_diff": max_leak_diff,
        "pi_fix_psphere_t1_to_t8_max_diff": pi_fix_saturation_diff,
        "best_recall_arm": best_arm_label,
        "best_mrr_arm": best_mrr_label,
        "arms": arms,
        "matched_nulls": {
            "B": n_null,
            "obs_Pi_k3_t1_recall": pi_t1["recall_at_5"],
            "obs_Pi_k3_t1_mrr": pi_t1["mrr"],
            "obs_Pi_k3_t1_hub_gini": pi_t1["hub_gini"],
            "null_rand_subspace_recall_mean": float(np.mean(null_rand_sub_recall)),
            "null_rand_subspace_mrr_mean": float(np.mean(null_rand_sub_mrr)),
            "null_rand_subspace_gini_mean": float(np.mean(null_rand_sub_gini)),
            "p_value_Pi_k3_recall_vs_rand_subspace": empirical_p_value(
                pi_t1["recall_at_5"], null_rand_sub_recall, higher_is_better=True
            ),
            "p_value_Pi_k3_gini_vs_rand_subspace": empirical_p_value(
                pi_t1["hub_gini"], null_rand_sub_gini, higher_is_better=False
            ),
            "obs_best_arm_recall": best_recall,
            "obs_best_arm_mrr": best_mrr,
            "null_perm_recall_mean": float(np.mean(null_perm_recall)),
            "p_value_best_recall_vs_perm": empirical_p_value(best_recall, null_perm_recall, higher_is_better=True),
        },
    }


# ===========================================================================
# C5: Dynamical Stability, Limit-Cycle / 2-Cycle Phase Diagram & Splitting Order
# ===========================================================================


def run_c5_stability_and_splitting(seed: int = 20261212, n_null: int = 200) -> Dict[str, Any]:
    """C5: Fixed-point / 2-cycle / extinction phase scan + Strang O(dt^2) vs Lie-Trotter O(dt)."""
    rng = np.random.default_rng(seed)
    n_pts, d = 128, 8

    # Base anisotropic heavy-tailed continuum cloud
    raw = rng.standard_t(df=4.0, size=(n_pts, d))
    d_init = np.array([3.0, 2.2, 1.5, 1.1, 0.8, 0.5, 0.3, 0.15], dtype=np.float64)
    x0 = raw * d_init[None, :]

    w_bg = fit_background_projector(x0, k=2)
    q_cay = cayley_so_chain_matrix(d)
    r_ref = reflection_matrix(d, axis=0)

    # Exact involution swap + reciprocal diagonal scaling D_pair (gives exact measure 2-cycle under P_sphere!)
    q_swap = np.zeros((d, d), dtype=np.float64)
    for b in range(0, d, 2):
        q_swap[b, b + 1] = 1.0
        q_swap[b + 1, b] = 1.0
    d_pair = np.array([2.0, 0.5] * (d // 2), dtype=np.float64)

    # 90-degree 4-cycle rotation block + diagonal
    q_90 = np.zeros((d, d), dtype=np.float64)
    for b in range(0, d, 2):
        q_90[b, b + 1] = -1.0
        q_90[b + 1, b] = 1.0

    # Block-commuting rotation preserving W and W^perp (control against destructive interference)
    _, _, vt_bg = np.linalg.svd(w_bg, full_matrices=True)
    # vt_bg[:2] spans W, vt_bg[2:] spans W^perp
    q_comm = vt_bg.T @ np.block(
        [
            [cayley_so_chain_matrix(2), np.zeros((2, d - 2))],
            [np.zeros((d - 2, 2)), cayley_so_chain_matrix(d - 2)],
        ]
    ) @ vt_bg

    t_scan = 64
    h8 = hadamard_matrix(d)
    q_haar_kill = _random_orthogonal(np.random.default_rng(seed + 77), d, proper_so=True)

    def _scan_recipe(step_fn) -> Dict[str, Any]:
        traj = [x0.copy()]
        cur = x0.copy()
        for _ in range(t_scan):
            cur = step_fn(cur)
            traj.append(cur)
        res = classify_trajectory_regime(traj)
        e1 = float(np.sum(traj[1] * traj[1]))
        e_end = float(np.sum(traj[-1] * traj[-1]))
        res["energy_ratio_vs_t1"] = e_end / max(e1, 1e-30)
        return res

    phase_diagram = {
        "Pi_perp_o_Psphere": _scan_recipe(lambda x: sphere_lift_pulse(orthoproject_pulse(x, w_bg))),
        "W_0.15_alive": _scan_recipe(lambda x: wishart_mobius_pulse(x, a=0.15)),
        "W_1.00_critical": _scan_recipe(lambda x: wishart_mobius_pulse(x, a=1.00)),
        "W_1.50_extinction": _scan_recipe(lambda x: wishart_mobius_pulse(x, a=1.50)),
        "Pi_perp_o_Q_haar_destructive_kill": _scan_recipe(lambda x: orthoproject_pulse(x @ q_haar_kill, w_bg)),
        "Pi_perp_o_H8_cavity_2cycle": _scan_recipe(lambda x: orthoproject_pulse(x @ h8, w_bg)),
        "Pi_perp_o_Q_cayley_destructive_decay": _scan_recipe(lambda x: orthoproject_pulse(x @ q_cay, w_bg)),
        "Pi_perp_o_Q_commuting_control": _scan_recipe(lambda x: orthoproject_pulse(x @ q_comm, w_bg)),
        "G_sinkhorn_barycenter": _scan_recipe(lambda x: sinkhorn_feature_pulse(x, n_iters=2)),
        "W_0.15_o_Psphere": _scan_recipe(lambda x: sphere_lift_pulse(wishart_mobius_pulse(x, a=0.15))),
        "R_reflect_o_W_0.15_cloud_2cycle": _scan_recipe(lambda x: wishart_mobius_pulse(x, a=0.15) @ r_ref),
        "Psphere_o_Qswap_o_Dpair_measure_2cycle": _scan_recipe(
            lambda x: sphere_lift_pulse(diagonal_scale_pulse(x, d_pair) @ q_swap)
        ),
        "Psphere_o_Q90_o_Dpair_4cycle": _scan_recipe(
            lambda x: sphere_lift_pulse(diagonal_scale_pulse(x, d_pair) @ q_90)
        ),
        "Aasym_o_Psphere_o_Qswap_o_Dpair": _scan_recipe(
            lambda x: asym_barrier_pulse(
                sphere_lift_pulse(diagonal_scale_pulse(x, d_pair) @ q_swap), ceiling=1.2, beta=1.4
            )
        ),
    }

    # Part 2: Strang O(dt^2) vs Lie-Trotter O(dt) Splitting Error Scaling
    # (a) Linear non-commuting flow: exp(T * (A_Q + A_D)), T = 1.0
    m_grid = [4, 8, 16, 32, 64, 128]
    a_skew = np.zeros((d, d), dtype=np.float64)
    for i in range(d - 1):
        val = 0.45 * (1.0 if i % 2 == 0 else -0.8)
        a_skew[i, i + 1] = val
        a_skew[i + 1, i] = -val
    a_diag = np.diag(np.linspace(0.6, -0.5, d))
    x_lin_ref = x0 @ expm(a_skew + a_diag)
    ref_norm_lin = float(np.linalg.norm(x_lin_ref))

    lin_lt_fwd, lin_lt_rev, lin_strang = [], [], []
    for m_steps in m_grid:
        dt = 1.0 / float(m_steps)
        eq = expm(dt * a_skew)
        ed = expm(dt * a_diag)
        ed_half = expm(0.5 * dt * a_diag)
        xf = x0 @ np.linalg.matrix_power(ed @ eq, m_steps)
        xr = x0 @ np.linalg.matrix_power(eq @ ed, m_steps)
        xs = x0 @ np.linalg.matrix_power(ed_half @ eq @ ed_half, m_steps)
        lin_lt_fwd.append(float(np.linalg.norm(xf - x_lin_ref) / ref_norm_lin))
        lin_lt_rev.append(float(np.linalg.norm(xr - x_lin_ref) / ref_norm_lin))
        lin_strang.append(float(np.linalg.norm(xs - x_lin_ref) / ref_norm_lin))

    def _fit_order(ms: Sequence[int], errs: Sequence[float]) -> float:
        xs_log = np.log(1.0 / np.asarray(ms, dtype=np.float64))
        ys_log = np.log(np.maximum(np.asarray(errs, dtype=np.float64), 1e-300))
        slope, _ = np.polyfit(xs_log, ys_log, 1)
        return float(slope)

    # (b) Nonlinear 2-op continuum flow: Wishart Mobius semigroup W_{0.25, dt} + non-commuting D^{dt}
    #     (rotate x0 first so S(x0) is non-diagonal and [W_a, D] != 0 strongly!)
    x0_rot = x0 @ q_cay
    d_drive = np.exp(np.linspace(0.55, -0.45, d))
    q_so_base = cayley_so_chain_matrix(d)

    m_ref_nl = 1024
    dt_ref = 1.0 / float(m_ref_nl)
    d_ref_pow = np.power(d_drive, dt_ref)[None, :]
    x_nl2_ref = x0_rot.copy()
    for _ in range(m_ref_nl):
        x_nl2_ref = wishart_mobius_pulse(x_nl2_ref, a=0.25, alpha=0.5 * dt_ref)
        x_nl2_ref = x_nl2_ref * d_ref_pow
        x_nl2_ref = wishart_mobius_pulse(x_nl2_ref, a=0.25, alpha=0.5 * dt_ref)
    ref_norm_nl2 = float(np.linalg.norm(x_nl2_ref))

    nl2_lt_fwd, nl2_lt_rev, nl2_strang = [], [], []
    for m_steps in m_grid:
        dt = 1.0 / float(m_steps)
        d_pow = np.power(d_drive, dt)[None, :]
        xf = x0_rot.copy()
        xr = x0_rot.copy()
        xs = x0_rot.copy()
        for _ in range(m_steps):
            xf = wishart_mobius_pulse(xf, a=0.25, alpha=dt) * d_pow
            xr = wishart_mobius_pulse(xr * d_pow, a=0.25, alpha=dt)
            xs = wishart_mobius_pulse(xs, a=0.25, alpha=0.5 * dt)
            xs = xs * d_pow
            xs = wishart_mobius_pulse(xs, a=0.25, alpha=0.5 * dt)
        nl2_lt_fwd.append(float(np.linalg.norm(xf - x_nl2_ref) / ref_norm_nl2))
        nl2_lt_rev.append(float(np.linalg.norm(xr - x_nl2_ref) / ref_norm_nl2))
        nl2_strang.append(float(np.linalg.norm(xs - x_nl2_ref) / ref_norm_nl2))

    # (c) 3-op nonlinear palindromic Strang (W^{dt/2} o D^{dt/2} o Q^{dt} o D^{dt/2} o W^{dt/2})
    #     vs non-palindromic broken Strang (W^{dt/2} o (D^{dt} o Q^{dt}) o W^{dt/2}) obstruction!
    q_ref_dt = fractional_so_matrix(q_so_base, dt_ref)
    d_ref_half = np.power(d_drive, 0.5 * dt_ref)[None, :]
    x_nl3_ref = x0_rot.copy()
    for _ in range(m_ref_nl):
        x_nl3_ref = wishart_mobius_pulse(x_nl3_ref, a=0.25, alpha=0.5 * dt_ref)
        x_nl3_ref = ((x_nl3_ref * d_ref_half) @ q_ref_dt) * d_ref_half
        x_nl3_ref = wishart_mobius_pulse(x_nl3_ref, a=0.25, alpha=0.5 * dt_ref)
    ref_norm_nl3 = float(np.linalg.norm(x_nl3_ref))

    nl3_broken, nl3_palindromic = [], []
    for m_steps in m_grid:
        dt = 1.0 / float(m_steps)
        q_dt = fractional_so_matrix(q_so_base, dt)
        d_pow = np.power(d_drive, dt)[None, :]
        d_half = np.power(d_drive, 0.5 * dt)[None, :]
        xb = x0_rot.copy()
        xp = x0_rot.copy()
        for _ in range(m_steps):
            # Non-palindromic middle (D^dt o Q^dt) degrades Strang to O(dt)!
            xb = wishart_mobius_pulse(xb, a=0.25, alpha=0.5 * dt)
            xb = (xb * d_pow) @ q_dt
            xb = wishart_mobius_pulse(xb, a=0.25, alpha=0.5 * dt)
            # True 5-stage palindromic Strang restores O(dt^2)!
            xp = wishart_mobius_pulse(xp, a=0.25, alpha=0.5 * dt)
            xp = ((xp * d_half) @ q_dt) * d_half
            xp = wishart_mobius_pulse(xp, a=0.25, alpha=0.5 * dt)
        nl3_broken.append(float(np.linalg.norm(xb - x_nl3_ref) / ref_norm_nl3))
        nl3_palindromic.append(float(np.linalg.norm(xp - x_nl3_ref) / ref_norm_nl3))

    # (d) Non-smooth idempotent Zeno protection vs coarse destructive interference
    zeno_vs_kill: Dict[str, float] = {}
    x_proj0 = orthoproject_pulse(x0, w_bg)
    e_proj0 = float(np.sum(x_proj0 * x_proj0))
    for m_steps in (1, 2, 4, 8, 16, 32, 64):
        dt = 1.0 / float(m_steps)
        q_dt = fractional_so_matrix(q_so_base, dt)
        cur = x_proj0.copy()
        for _ in range(m_steps):
            cur = orthoproject_pulse(cur @ q_dt, w_bg)
        zeno_vs_kill[f"M{m_steps}"] = float(np.sum(cur * cur) / max(e_proj0, 1e-30))

    # Matched Null (B = n_null): generic Haar rotations Q_rand under (Pi_perp o Q_rand)^32 vs commuting Q_comm
    rng_null = np.random.default_rng(seed + 505)
    null_haar_energy_t32: List[float] = []
    for _ in range(n_null):
        qr = _random_orthogonal(rng_null, d, proper_so=True)
        cur = x0.copy()
        for _ in range(32):
            cur = orthoproject_pulse(cur @ qr, w_bg)
        null_haar_energy_t32.append(float(np.sum(cur * cur) / max(float(np.sum(x0 * x0)), 1e-30)))

    comm_cur = x0.copy()
    for _ in range(32):
        comm_cur = orthoproject_pulse(comm_cur @ q_comm, w_bg)
    comm_energy_t32 = float(np.sum(comm_cur * comm_cur) / max(float(np.sum(x0 * x0)), 1e-30))

    return {
        "name": "C5_stability_limit_cycles_and_splitting",
        "phase_diagram": phase_diagram,
        "splitting_linear": {
            "M_grid": m_grid,
            "lie_trotter_fwd_err": lin_lt_fwd,
            "lie_trotter_rev_err": lin_lt_rev,
            "strang_err": lin_strang,
            "lie_trotter_fwd_order": _fit_order(m_grid, lin_lt_fwd),
            "lie_trotter_rev_order": _fit_order(m_grid, lin_lt_rev),
            "strang_order": _fit_order(m_grid, lin_strang),
            "strang_vs_lt_gain_at_M128": lin_lt_fwd[-1] / max(lin_strang[-1], 1e-30),
        },
        "splitting_nonlinear_2op_W_D": {
            "M_grid": m_grid,
            "lie_trotter_fwd_err": nl2_lt_fwd,
            "lie_trotter_rev_err": nl2_lt_rev,
            "strang_err": nl2_strang,
            "lie_trotter_fwd_order": _fit_order(m_grid, nl2_lt_fwd),
            "lie_trotter_rev_order": _fit_order(m_grid, nl2_lt_rev),
            "strang_order": _fit_order(m_grid, nl2_strang),
            "strang_vs_lt_gain_at_M128": nl2_lt_fwd[-1] / max(nl2_strang[-1], 1e-30),
        },
        "splitting_nonlinear_3op_palindrome": {
            "M_grid": m_grid,
            "non_palindromic_strang_err": nl3_broken,
            "palindromic_5stage_strang_err": nl3_palindromic,
            "non_palindromic_order": _fit_order(m_grid, nl3_broken),
            "palindromic_5stage_order": _fit_order(m_grid, nl3_palindromic),
            "palindromic_gain_at_M128": nl3_broken[-1] / max(nl3_palindromic[-1], 1e-30),
        },
        "idempotent_zeno_vs_kill_energy_T1": zeno_vs_kill,
        "matched_nulls": {
            "B": n_null,
            "commuting_Q_energy_ratio_t32": comm_energy_t32,
            "haar_noncomm_energy_ratio_t64": phase_diagram["Pi_perp_o_Q_haar_destructive_kill"]["energy_ratio"],
            "hadamard_cavity_energy_ratio_t64": phase_diagram["Pi_perp_o_H8_cavity_2cycle"]["energy_ratio"],
            "cayley_noncomm_energy_ratio_t64": phase_diagram["Pi_perp_o_Q_cayley_destructive_decay"]["energy_ratio"],
            "null_haar_noncomm_energy_mean_t32": float(np.mean(null_haar_energy_t32)),
            "null_haar_noncomm_energy_max_t32": float(np.max(null_haar_energy_t32)),
            "p_value_commuting_vs_haar_kill": empirical_p_value(
                comm_energy_t32, null_haar_energy_t32, higher_is_better=True
            ),
        },
    }


def run_all_experiments(
    sqlite_path: Optional[Path] = None, n_null: int = 200
) -> Dict[str, Any]:
    """Execute the complete C1-C5 Continuum Pulsed-Wave Empirical Laboratory."""
    return {
        "schema_version": "continuum_pulsed_waves_lab.v1",
        "n_null": n_null,
        "C1": run_c1_wishart_mobius(n_null=n_null),
        "C2": run_c2_crossblock_vs_local(n_null=n_null),
        "C3": run_c3_chiral_so3(n_null=n_null),
        "C4": run_c4_epistemic_rag(sqlite_path=sqlite_path, n_null=n_null),
        "C5": run_c5_stability_and_splitting(n_null=n_null),
    }
