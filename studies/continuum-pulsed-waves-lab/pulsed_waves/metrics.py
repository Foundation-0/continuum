"""Quantitative continuum wave metrics, quantization SQNR, retrieval metrics, and cycle detector."""

from __future__ import annotations

import math
from typing import Dict, List, Sequence

import numpy as np

from .operators import continuum_covariance


def spectral_metrics(x: np.ndarray, ridge_lambda: float = 1.0) -> Dict[str, float]:
    """Compute condition number, effective rank, trace energy, and Thomson-Schur resolvent trace."""
    s_mat = continuum_covariance(x)
    eigvals = np.maximum(np.linalg.eigvalsh(0.5 * (s_mat + s_mat.T)), 0.0)
    lam_max = float(eigvals[-1])
    pos = eigvals[eigvals > 1e-15]
    lam_min = float(pos[0]) if pos.size > 0 else 0.0
    kappa = (lam_max / lam_min) if lam_min > 0.0 else float("inf")
    trace_s = float(np.sum(eigvals))
    if trace_s > 1e-30:
        p = eigvals / trace_s
        p_pos = p[p > 1e-30]
        r_eff = float(math.exp(-float(np.sum(p_pos * np.log(p_pos)))))
    else:
        r_eff = 0.0
    resolvent_trace = float(np.sum(1.0 / (1.0 + float(ridge_lambda) * eigvals)))
    return {
        "lam_max": lam_max,
        "lam_min": lam_min,
        "kappa": kappa,
        "r_eff": r_eff,
        "trace_s": trace_s,
        "resolvent_trace": resolvent_trace,
    }


def incoherence_crest(x: np.ndarray) -> float:
    """Peak-to-RMS incoherence / crest factor mu_coh = sqrt(N*d) * max|X| / ||X||_F."""
    arr = np.asarray(x, dtype=np.float64)
    frob = float(np.linalg.norm(arr))
    if frob <= 1e-30:
        return 0.0
    return float(math.sqrt(float(arr.size)) * float(np.max(np.abs(arr))) / frob)


def uniform_quantize_3bit(x: np.ndarray, per_row: bool = False) -> np.ndarray:
    """Symmetric 3-bit uniform quantizer (levels {-3, -2, -1, 0, +1, +2, +3})."""
    arr = np.asarray(x, dtype=np.float64)
    qmax = 3.0
    if per_row:
        amax = np.max(np.abs(arr), axis=1, keepdims=True)
        scale = np.where(amax > 1e-30, amax / qmax, 1.0)
    else:
        amax = float(np.max(np.abs(arr)))
        scale = (amax / qmax) if amax > 1e-30 else 1.0
    q = np.clip(np.round(arr / scale), -qmax, qmax)
    return q * scale


def sqnr_db(x_ref: np.ndarray, x_hat: np.ndarray, col_weights: np.ndarray | None = None) -> float:
    """Signal-to-Quantization-Noise Ratio in dB (optionally weighted by diagonal col_weights)."""
    ref = np.asarray(x_ref, dtype=np.float64)
    hat = np.asarray(x_hat, dtype=np.float64)
    diff = ref - hat
    if col_weights is not None:
        w = np.asarray(col_weights, dtype=np.float64)[None, :]
        ref = ref * w
        diff = diff * w
    sig = float(np.sum(ref * ref))
    noise = float(np.sum(diff * diff))
    if sig <= 1e-30:
        return 0.0
    if noise <= 1e-30:
        return 120.0
    return float(10.0 * math.log10(sig / noise))


def quant_3bit_sqnr_db(x: np.ndarray, per_row: bool = False) -> float:
    """Direct 3-bit uniform quantization SQNR (dB) of continuum cloud X."""
    return sqnr_db(x, uniform_quantize_3bit(x, per_row=per_row))


def gini_coefficient(counts: np.ndarray) -> float:
    """Exact Gini coefficient in [0, 1] measuring hub concentration of non-negative counts."""
    arr = np.asarray(counts, dtype=np.float64)
    if arr.size == 0:
        return 0.0
    total = float(np.sum(arr))
    if total <= 1e-30:
        return 0.0
    sorted_vals = np.sort(arr)
    n = float(sorted_vals.size)
    idx = np.arange(1, sorted_vals.size + 1, dtype=np.float64)
    return float((2.0 * np.sum(idx * sorted_vals)) / (n * total) - (n + 1.0) / n)


def retrieval_metrics(
    sim_matrix: np.ndarray, relevant_sets: Sequence[set[int]], k: int = 5
) -> Dict[str, float]:
    """Compute Hit@k, Recall@k, MRR, and corpus top-k Hub Gini over non-empty labeled queries."""
    sim = np.asarray(sim_matrix, dtype=np.float64)
    n_queries, n_corpus = sim.shape
    if n_queries != len(relevant_sets):
        raise ValueError("sim_matrix rows must match len(relevant_sets)")
    order = np.argsort(-sim, axis=1)
    topk = order[:, :k]

    # Hub counts across ALL queries (including unlabeled ones) to measure full retrieval hubness
    hub_counts = np.bincount(topk.ravel(), minlength=n_corpus).astype(np.float64)
    hub_gini = gini_coefficient(hub_counts)
    max_hub_share = float(np.max(hub_counts) / float(max(n_queries, 1)))

    hits = []
    recalls = []
    rrs = []
    for q_idx, rel in enumerate(relevant_sets):
        if not rel:
            continue
        top_list = [int(j) for j in topk[q_idx]]
        n_hit = sum(1 for j in top_list if j in rel)
        hits.append(1.0 if n_hit > 0 else 0.0)
        recalls.append(float(n_hit) / float(min(k, len(rel))))
        rr = 0.0
        for rank, j in enumerate(order[q_idx], start=1):
            if int(j) in rel:
                rr = 1.0 / float(rank)
                break
        rrs.append(rr)

    return {
        "n_eval_queries": float(len(hits)),
        "hit_at_k": float(np.mean(hits)) if hits else 0.0,
        "recall_at_k": float(np.mean(recalls)) if recalls else 0.0,
        "mrr": float(np.mean(rrs)) if rrs else 0.0,
        "hub_gini": hub_gini,
        "max_hub_share": max_hub_share,
    }


def classify_trajectory_regime(
    traj: Sequence[np.ndarray],
    fp_tol: float = 1e-8,
    extinction_ratio: float = 1e-4,
    cycle_ratio: float = 1e-3,
) -> Dict[str, float | str | int]:
    """Classify dynamical regime of continuum trajectory X_0..X_T.

    Inspects both covariance-measure drift Delta_p(S) and point-cloud drift delta_p(X)
    at tail step T to detect:
      - 'extinction'   : energy collapse ||X_T||_F^2 / ||X_0||_F^2 < extinction_ratio
      - 'fixed_point'  : Delta_1 < fp_tol and delta_1 < fp_tol
      - 'cov_fixed_point_cloud_cycle' : S_t converges while X_t cycles (e.g. reflection/rotation)
      - '2_cycle'      : Delta_2 < cycle_ratio * Delta_1 (or delta_2 < cycle_ratio * delta_1)
      - 'p_cycle'      : higher-order periodic cycle p in {3, 4, 6, 8}
      - 'slow_decay_or_aperiodic' : algebraic critical decay or quasi-periodic orbit
    """
    if len(traj) < 10:
        raise ValueError("Need at least 10 steps in trajectory for dynamical classification")
    e0 = float(np.sum(traj[0] * traj[0]))
    e_end = float(np.sum(traj[-1] * traj[-1]))
    energy_ratio = e_end / max(e0, 1e-30)

    s_tail = [continuum_covariance(x) for x in traj[-10:]]
    x_tail = traj[-10:]

    def _rel_diff(a: np.ndarray, b: np.ndarray) -> float:
        denom = max(float(np.linalg.norm(b)), 1e-30)
        return float(np.linalg.norm(a - b) / denom)

    s_d1 = _rel_diff(s_tail[-1], s_tail[-2])
    s_d2 = _rel_diff(s_tail[-1], s_tail[-3])
    x_d1 = _rel_diff(x_tail[-1], x_tail[-2])
    x_d2 = _rel_diff(x_tail[-1], x_tail[-3])

    best_p_s = 1
    best_p_s_val = s_d1
    best_p_x = 1
    best_p_x_val = x_d1
    for p in (2, 3, 4, 6, 8):
        if len(s_tail) > p:
            vs = _rel_diff(s_tail[-1], s_tail[-1 - p])
            vx = _rel_diff(x_tail[-1], x_tail[-1 - p])
            if vs < best_p_s_val:
                best_p_s_val = vs
                best_p_s = p
            if vx < best_p_x_val:
                best_p_x_val = vx
                best_p_x = p

    if energy_ratio < extinction_ratio:
        regime = "extinction"
    elif s_d1 < fp_tol and x_d1 < fp_tol:
        regime = "fixed_point"
    elif s_d1 >= fp_tol and s_d2 < cycle_ratio * s_d1:
        regime = "2_cycle_measure"
    elif s_d1 < fp_tol and x_d1 >= fp_tol and x_d2 < cycle_ratio * x_d1:
        regime = "cov_fixed_point_cloud_2_cycle"
    elif x_d1 >= fp_tol and x_d2 < cycle_ratio * x_d1:
        regime = "2_cycle_cloud"
    elif s_d1 >= fp_tol and best_p_s > 2 and best_p_s_val < cycle_ratio * s_d1:
        regime = f"{best_p_s}_cycle_measure"
    elif s_d1 < fp_tol and x_d1 >= fp_tol:
        regime = "cov_fixed_point_cloud_drift"
    else:
        regime = "slow_decay_or_aperiodic"

    return {
        "regime": regime,
        "energy_ratio": energy_ratio,
        "cov_d1": s_d1,
        "cov_d2": s_d2,
        "cloud_d1": x_d1,
        "cloud_d2": x_d2,
        "best_cov_period": int(best_p_s),
        "best_cov_period_err": float(best_p_s_val),
        "best_cloud_period": int(best_p_x),
        "best_cloud_period_err": float(best_p_x_val),
    }


def empirical_p_value(obs: float, null_samples: Sequence[float], higher_is_better: bool = True) -> float:
    """Exact permutation / Monte Carlo p-value (1 + count(null >= obs)) / (B + 1)."""
    arr = np.asarray(null_samples, dtype=np.float64)
    if arr.size == 0:
        raise ValueError("null_samples must be non-empty")
    if higher_is_better:
        exceed = int(np.sum(arr >= float(obs) - 1e-15))
    else:
        exceed = int(np.sum(arr <= float(obs) + 1e-15))
    return float(exceed + 1) / float(arr.size + 1)
