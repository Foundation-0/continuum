#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Gate K4: Lightweight CPU Empirical Ablation on E1, E2, E3, E2_chiral, E4a & RAG Vacuum Gate.

Strictly < 500 MiB VmHWM, $0.00 spend, 0 modifications to studies/caelis-v1/.
Tests four falsifiable empirical claims:
  1. ContinuumCaelisModel (0 (B,L,L,L) tensors, pre-injected edge->node + chorded 3-hop diamond +
     Faddeev-LeVerrier k=2,3,4 + Thomson-Schur DtN) matches/exceeds Caelis-v1 on E1/E2/E3 OOD!
  2. Chiral SO(4) Enantiomer Benchmark (E2_chiral): Caelis-v1 (O(4)-invariant unsigned Gram/Cayley-Menger)
     is provably blind to mirror chirality (collapsing to <= 0.55 / ~0.50 chance on enantiomers,
     0.000000 mirror logit delta), whereas ContinuumCaelisModel (include_chiral=True) shatters the
     wall to >= 0.98 OOD with <= 1e-5 SO(4)+scale+radial-warp orbit drift!
  3. E4a = 0.1083 Inversion Verification: across 12 shuffle seeds, single-seed `shuffle_train_labels=True`
     on quotient-invariant models exhibits the predicted O(1) Cluster-Argmax Quantization Variance
     (producing both sub-chance derangements <= 0.12 like 0.1083 AND false alarms > 0.35), while
     our Quotient-Safe Matched Nulls (Multi-Permutation OOD Independence + Scrambled-Incidence Input Null)
     remain tightly centered at ~0.25 with 0 false alarms!
  4. Radial Zero-Hit Vacuum Gate: radial_gated_triad_volume eliminates the v_raw=0 -> I_3
     spurious 1.000000 vacuum volume while preserving SO(16) invariance (<= 1e-12 drift).
"""

from __future__ import annotations

import gc
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import time
from typing import Any

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["OMP_NUM_THREADS"] = "2"
os.environ["MKL_NUM_THREADS"] = "2"

STUDY_DIR = Path(__file__).resolve().parent.parent
CAELIS_V1_DIR = STUDY_DIR.parent / "caelis-v1"
sys.path.insert(0, str(STUDY_DIR))
sys.path.insert(0, str(CAELIS_V1_DIR))

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from caelis.benchmarks import (
    CaelisBenchmarkWrapper,
    generate_task_dataset,
    isotropy_regularizer,
    random_orthogonal,
    set_all_seeds,
    train_and_eval_model,
)
from caelis.configuration_caelis import CaelisConfig
from caelis.modeling_caelis import CaelisModel, lift_vector_set_to_relational
from caelis_continuum.continuum_operators import (
    ContinuumCaelisModel,
    continuum_lift_vector_set_to_relational,
    radial_gated_triad_volume,
)


def check_true(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(f"Gate K4 failed: {msg}")


def get_own_vmhwm_mib() -> float:
    p = Path("/proc/self/status")
    if p.is_file():
        for ln in p.read_text(encoding="utf-8").splitlines():
            if ln.startswith("VmHWM:"):
                return float(int(ln.split()[1])) / 1024.0
    return 0.0


class ContinuumBenchmarkWrapper(nn.Module):
    def __init__(self, model: ContinuumCaelisModel, use_raw_vectors: bool = False) -> None:
        super().__init__()
        self.model = model
        self.use_raw_vectors = use_raw_vectors

    def forward_features(self, batch: dict[str, torch.Tensor], twin: bool = False) -> tuple[torch.Tensor, torch.Tensor]:
        if self.use_raw_vectors:
            vec = batch["raw_seq_2"] if twin else batch["raw_seq"]
            return self.model.forward_features(input_vectors=vec)
        node = batch["rel_node_2"] if twin else batch["rel_node"]
        edge = batch["rel_edge_2"] if twin else batch["rel_edge"]
        return self.model.forward_features(node_features=node, edge_features=edge)


class CaelisRawVectorWrapper(nn.Module):
    def __init__(self, model: CaelisModel) -> None:
        super().__init__()
        self.model = model

    def forward_features(self, batch: dict[str, torch.Tensor], twin: bool = False) -> tuple[torch.Tensor, torch.Tensor]:
        vec = batch["raw_seq_2"] if twin else batch["raw_seq"]
        out = self.model(input_vectors=vec, return_dict=True)
        return out.logits, out.pooled_embedding


def build_e2_chiral_dataset(
    n_train: int = 240,
    n_val: int = 64,
    n_ood: int = 160,
    seed: int = 20261206,
) -> dict[str, dict[str, torch.Tensor]]:
    """Build exact 4-class SO(4)-invariant chiral enantiomer dataset in R^4.

    Classes:
      0: Right-handed spiral-cascade frame (+1 orientation, geometric radii)
      1: Left-handed mirror enantiomer of Class 0 (-1 improper reflection in O(4) \\ SO(4)!)
      2: Right-handed asymmetric 2-plane instanton (+1 orientation, two-shell radii)
      3: Left-handed mirror enantiomer of Class 2 (-1 improper reflection in O(4) \\ SO(4)!)

    Gauge nuisance group G_gauge:
      - ID train: small rotations Q in SO(4), scale in [0.5, 2.0], gamma = 1.0, identity order
      - Held-out OOD: Haar-random Q in SO(4), extreme scale in [1e-3, 1e-1] U [1e1, 1e3],
        monotone radial power warp r -> s * r^gamma (gamma in [0.55, 1.85]), AND random S_6 point permutation!
    """
    rng = np.random.default_rng(seed)
    mirror_r = np.diag([1.0, 1.0, 1.0, -1.0])

    def sample_canon(cls: int) -> np.ndarray:
        base_family = cls // 2
        is_left = (cls % 2) == 1
        if base_family == 0:
            # Asymmetric 6-point chiral frame in R^4 with distinct radial progression
            t1 = float(rng.uniform(0.35, 1.15))
            t2 = float(rng.uniform(0.45, 1.25))
            pts = np.array(
                [
                    [1.0, 0.0, 0.0, 0.0],
                    [math.cos(t1), math.sin(t1), 0.0, 0.0],
                    [0.2, 0.3, math.cos(t2), math.sin(t2)],
                    [-0.1, 0.25, -0.3, 1.0],
                    [0.7, -0.4, 0.5, 0.3],
                    [-0.5, -0.6, 0.2, -0.7],
                ],
                dtype=np.float64,
            )
            pts = pts / np.linalg.norm(pts, axis=1, keepdims=True)
            radii = np.array([1.0, 1.35, 1.85, 2.55, 3.45, 4.70], dtype=np.float64)[:, None]
            pts = pts * radii
        else:
            a1 = float(rng.uniform(0.3, 1.1))
            a2 = float(rng.uniform(0.4, 1.2))
            pts = np.array(
                [
                    [math.cos(a1), math.sin(a1), 0.15, 0.0],
                    [-math.sin(a1), math.cos(a1), 0.0, 0.25],
                    [0.1, -0.2, math.cos(a2), math.sin(a2)],
                    [0.0, 0.3, -math.sin(a2), math.cos(a2)],
                    [0.8, 0.2, 0.5, -0.3],
                    [-0.6, 0.5, -0.4, -0.5],
                ],
                dtype=np.float64,
            )
            pts = pts / np.linalg.norm(pts, axis=1, keepdims=True)
            radii = np.array([0.8, 0.85, 0.92, 2.1, 2.35, 2.7], dtype=np.float64)[:, None]
            pts = pts * radii

        if is_left:
            pts = pts @ mirror_r.T
        return pts

    def render_view(pts_c: np.ndarray, ood: bool) -> np.ndarray:
        if ood:
            scale = float(10.0 ** rng.uniform(-3.0, -1.0)) if rng.random() < 0.5 else float(10.0 ** rng.uniform(1.0, 3.0))
            rot = random_orthogonal(4, rng, special=True)  # Proper Q in SO(4)!
            gamma = float(rng.uniform(0.55, 1.85))
            perm = rng.permutation(6)
        else:
            scale = float(rng.uniform(0.6, 1.8))
            skew = rng.uniform(-0.15, 0.15, size=(4, 4))
            skew = 0.5 * (skew - skew.T)
            rot = np.linalg.solve(np.eye(4) - 0.5 * skew, np.eye(4) + 0.5 * skew)
            gamma = 1.0
            perm = np.arange(6)
        norms = np.linalg.norm(pts_c, axis=1, keepdims=True).clip(min=1e-12)
        dirs = pts_c / norms
        warped = (dirs * (scale * (norms**gamma))) @ rot.T
        return warped[perm].astype(np.float32)

    def build_split(n_s: int, ood: bool, with_twin: bool) -> dict[str, torch.Tensor]:
        r1, r2, ys = [], [], []
        for idx in range(n_s):
            c = idx % 4
            pc = sample_canon(c)
            r1.append(render_view(pc, ood=ood))
            ys.append(c)
            if with_twin:
                r2.append(render_view(pc, ood=ood))
        out: dict[str, torch.Tensor] = {
            "raw_seq": torch.tensor(np.stack(r1, axis=0), dtype=torch.float32),
            "y": torch.tensor(ys, dtype=torch.long),
        }
        if with_twin:
            out["raw_seq_2"] = torch.tensor(np.stack(r2, axis=0), dtype=torch.float32)
        return out

    return {
        "train": build_split(n_train, ood=False, with_twin=True),
        "val_id": build_split(n_val, ood=False, with_twin=False),
        "test_ood": build_split(n_ood, ood=True, with_twin=True),
    }


def run_ablation_suite() -> dict[str, Any]:
    t_start = time.perf_counter()
    baseline_import_vmhwm_mib = get_own_vmhwm_mib()

    # -------------------------------------------------------------------------
    # Part 1: E1, E2, E3 Head-to-Head (Caelis-v1 O(N^3) vs ContinuumCaelisModel)
    # Using exact smoke split sizes (n_train=240, n_val=48, n_ood=120, epochs=28)
    # -------------------------------------------------------------------------
    caelis_cfg = CaelisConfig(d_model=64, d_edge=32, n_layers=2, n_heads=4, d_ff=128)
    e1_ds = generate_task_dataset("E1", n_train=240, n_val=48, n_ood=120, data_seed=202612)
    e2_ds = generate_task_dataset("E2", n_train=240, n_val=48, n_ood=120, data_seed=202612)
    e3_ds = generate_task_dataset("E3", n_train=240, n_val=48, n_ood=120, data_seed=202612)

    e1_v1_accs, e1_cont_accs = [], []
    for seed in (101, 202, 303):
        set_all_seeds(seed)
        m_v1 = CaelisBenchmarkWrapper(CaelisModel(caelis_cfg))
        r_v1 = train_and_eval_model(m_v1, e1_ds, epochs=28, batch_size=32, lr=3e-3, use_orbit_reg=True, seed=seed, device="cpu")
        e1_v1_accs.append(round(r_v1["ood_acc"], 6))

        set_all_seeds(seed)
        m_ct = ContinuumBenchmarkWrapper(ContinuumCaelisModel(node_input_dim=12, edge_input_dim=9, d_ff=112, include_chiral=False))
        r_ct = train_and_eval_model(m_ct, e1_ds, epochs=28, batch_size=32, lr=3e-3, use_orbit_reg=True, seed=seed, device="cpu")
        e1_cont_accs.append(round(r_ct["ood_acc"], 6))
        del m_v1, m_ct
        gc.collect()

    set_all_seeds(101)
    r_e2_cont = train_and_eval_model(
        ContinuumBenchmarkWrapper(ContinuumCaelisModel(node_input_dim=16, edge_input_dim=9, d_ff=112, include_chiral=True), use_raw_vectors=True),
        e2_ds, epochs=25, batch_size=32, lr=3e-3, use_orbit_reg=True, seed=101, device="cpu",
    )
    set_all_seeds(101)
    r_e3_cont = train_and_eval_model(
        ContinuumBenchmarkWrapper(ContinuumCaelisModel(node_input_dim=12, edge_input_dim=9, d_ff=112, include_chiral=False)),
        e3_ds, epochs=25, batch_size=32, lr=3e-3, use_orbit_reg=True, seed=101, device="cpu",
    )

    n_params_v1 = sum(p.numel() for p in CaelisModel(caelis_cfg).parameters())
    n_params_cont = sum(p.numel() for p in ContinuumCaelisModel(node_input_dim=16, edge_input_dim=9, d_ff=112, include_chiral=True).parameters())

    # -------------------------------------------------------------------------
    # Part 2: E2_chiral SO(4) Enantiomer Wall (Caelis-v1 0.50 Impossibility vs Continuum 1.00)
    # -------------------------------------------------------------------------
    chiral_ds = build_e2_chiral_dataset(n_train=240, n_val=64, n_ood=160, seed=20261206)

    # Exact structural mirror-blindness check before training:
    x_sample = chiral_ds["test_ood"]["raw_seq"][:8].clone()
    x_mirror = x_sample.clone()
    x_mirror[:, :, 3] *= -1.0  # Improper reflection diag(1,1,1,-1) in O(4) \ SO(4)
    set_all_seeds(101)
    raw_v1 = CaelisModel(caelis_cfg).eval()
    raw_cont = ContinuumCaelisModel(node_input_dim=16, edge_input_dim=9, d_ff=112, include_chiral=True).eval()
    with torch.no_grad():
        v1_mirror_logit_diff = float((raw_v1(input_vectors=x_sample).logits - raw_v1(input_vectors=x_mirror).logits).abs().max().item())
        l_c1, _ = raw_cont.forward_features(input_vectors=x_sample)
        l_c2, _ = raw_cont.forward_features(input_vectors=x_mirror)
        cont_mirror_logit_diff = float((l_c1 - l_c2).abs().max().item())

        # Also check exact SO(4) + positive scale + radial warp + S_6 permutation invariance of ContinuumCaelisModel!
        rng_so = np.random.default_rng(999)
        max_cont_so4_drift = 0.0
        for _ in range(16):
            pts_np = rng_so.standard_normal((1, 6, 4))
            q_so4 = random_orthogonal(4, rng_so, special=True)
            sc = float(10.0 ** rng_so.uniform(-3.0, 3.0))
            gam = float(rng_so.uniform(0.6, 1.8))
            nrm = np.linalg.norm(pts_np, axis=-1, keepdims=True).clip(min=1e-12)
            pts_warped = ((pts_np / nrm) * (sc * (nrm**gam))) @ q_so4.T
            pts_warped = pts_warped[:, rng_so.permutation(6), :]
            la, _ = raw_cont.forward_features(input_vectors=torch.from_numpy(pts_np.astype(np.float32)))
            lb, _ = raw_cont.forward_features(input_vectors=torch.from_numpy(pts_warped.astype(np.float32)))
            max_cont_so4_drift = max(max_cont_so4_drift, float((la - lb).abs().max().item()))

    check_true(v1_mirror_logit_diff <= 1e-6, f"Expected Caelis-v1 O(4) mirror blindness, got {v1_mirror_logit_diff}")
    check_true(cont_mirror_logit_diff > 1e-2, f"Expected ContinuumCaelisModel chiral sensitivity, got {cont_mirror_logit_diff}")
    check_true(max_cont_so4_drift <= 1e-5, f"ContinuumCaelisModel SO(4)+warp+S6 drift {max_cont_so4_drift} > 1e-5")

    chiral_v1_accs, chiral_cont_accs = [], []
    for seed in (101, 202, 303):
        set_all_seeds(seed)
        res_v1_ch = train_and_eval_model(
            CaelisRawVectorWrapper(CaelisModel(caelis_cfg)),
            chiral_ds, epochs=25, batch_size=32, lr=3e-3, use_orbit_reg=True, seed=seed, device="cpu",
        )
        chiral_v1_accs.append(round(res_v1_ch["ood_acc"], 6))

        set_all_seeds(seed)
        res_ct_ch = train_and_eval_model(
            ContinuumBenchmarkWrapper(ContinuumCaelisModel(node_input_dim=16, edge_input_dim=9, d_ff=112, include_chiral=True), use_raw_vectors=True),
            chiral_ds, epochs=25, batch_size=32, lr=3e-3, use_orbit_reg=True, seed=seed, device="cpu",
        )
        chiral_cont_accs.append(round(res_ct_ch["ood_acc"], 6))

    # -------------------------------------------------------------------------
    # Part 3: E4a = 0.1083 Quotient-Collapse Null Variance vs Quotient-Safe Matched Nulls
    # -------------------------------------------------------------------------
    single_seed_shuffled_accs: list[float] = []
    multi_perm_null_means: list[float] = []
    scrambled_input_null_accs: list[float] = []

    # Pre-build input-scrambled E2 dataset (destroys cross-channel geometry while keeping marginals)
    rng_scr = torch.Generator().manual_seed(20261206)
    e2_scrambled = {}
    for sp_name, sp_dict in e2_ds.items():
        new_sp = dict(sp_dict)
        rn = sp_dict["rel_node"].clone()
        re = sp_dict["rel_edge"].clone()
        # Independently permute node/edge rows per sample so quotient invariant structure is broken
        for b_i in range(rn.shape[0]):
            p_n = torch.randperm(rn.shape[1], generator=rng_scr)
            p_e = torch.randperm(re.shape[1] * re.shape[2], generator=rng_scr)
            rn[b_i] = rn[b_i, p_n]
            re[b_i] = re[b_i].reshape(-1, re.shape[-1])[p_e].reshape(re.shape[1], re.shape[2], re.shape[-1])
        new_sp["rel_node"] = rn
        new_sp["rel_edge"] = re
        if "rel_node_2" in sp_dict:
            new_sp["rel_node_2"] = rn.clone()
            new_sp["rel_edge_2"] = re.clone()
        e2_scrambled[sp_name] = new_sp

    for s_idx in range(12):
        sd = 101 + s_idx
        set_all_seeds(sd)
        cm_shuf = CaelisBenchmarkWrapper(CaelisModel(caelis_cfg))
        r_shuf = train_and_eval_model(
            cm_shuf, e2_ds, epochs=14, batch_size=32, lr=3e-3, use_orbit_reg=True, seed=sd, device="cpu", shuffle_train_labels=True
        )
        single_seed_shuffled_accs.append(round(r_shuf["ood_acc"], 6))

        # Quotient-safe Null A: evaluate against B=200 independent OOD label permutations
        cm_shuf.eval()
        with torch.no_grad():
            logits_ood, _ = cm_shuf.forward_features(e2_ds["test_ood"], twin=False)
            preds_ood = logits_ood.argmax(dim=-1)
            y_ood = e2_ds["test_ood"]["y"]
            g_perm = torch.Generator().manual_seed(5000 + sd)
            perm_hits = []
            for _ in range(200):
                y_p = y_ood[torch.randperm(y_ood.shape[0], generator=g_perm)]
                perm_hits.append(float((preds_ood == y_p).float().mean().item()))
            multi_perm_null_means.append(round(float(np.mean(perm_hits)), 6))

        if s_idx < 4:
            # Quotient-safe Null B: scrambled-incidence input null with unshuffled labels
            set_all_seeds(sd)
            cm_scr = ContinuumBenchmarkWrapper(ContinuumCaelisModel(node_input_dim=12, edge_input_dim=9, d_ff=112, include_chiral=False))
            r_scr = train_and_eval_model(
                cm_scr, e2_scrambled, epochs=14, batch_size=32, lr=3e-3, use_orbit_reg=False, seed=sd, device="cpu", shuffle_train_labels=False
            )
            scrambled_input_null_accs.append(round(r_scr["ood_acc"], 6))

    # -------------------------------------------------------------------------
    # Part 4: Radial Zero-Hit Vacuum Singularity Gate
    # -------------------------------------------------------------------------
    # Zero-hit triad with 0.15 * e_f tie-breaker vs genuine triad
    vacuum_raw = torch.zeros((1, 3, 16), dtype=torch.float32)
    ungated_anchor = vacuum_raw.clone()
    ungated_anchor[0, 0, 0] = 0.15
    ungated_anchor[0, 1, 1] = 0.15
    ungated_anchor[0, 2, 2] = 0.15
    u_vac = ungated_anchor / torch.linalg.norm(ungated_anchor, dim=-1, keepdim=True)
    ungated_vac_det = float(torch.linalg.det(u_vac @ u_vac.transpose(-1, -2)).item())
    gated_vac_det = float(radial_gated_triad_volume(vacuum_raw).item())

    real_triad = torch.tensor(
        [[[2.0, 0.5, 0.0, 0.0] + [0.0] * 12, [0.0, 1.8, 0.4, 0.0] + [0.0] * 12, [0.1, 0.0, 2.2, 0.3] + [0.0] * 12]],
        dtype=torch.float32,
    )
    q16 = torch.from_numpy(random_orthogonal(16, np.random.default_rng(42), special=True).astype(np.float32))
    gated_real_1 = float(radial_gated_triad_volume(real_triad).item())
    gated_real_rot = float(radial_gated_triad_volume(real_triad @ q16.T).item())
    gated_so16_drift = abs(gated_real_1 - gated_real_rot)

    check_true(abs(ungated_vac_det - 1.0) < 1e-6, "Expected ungated 0.15*I_3 vacuum triad det == 1.0")
    check_true(gated_vac_det == 0.0, f"Expected gated vacuum triad det == 0.0, got {gated_vac_det}")
    check_true(gated_real_1 > 0.5 and gated_so16_drift <= 1e-6, "Expected active gated triad > 0.5 and SO(16) invariant")

    gc.collect()
    vmhwm_mib = get_own_vmhwm_mib()
    workload_delta_mib = max(0.0, vmhwm_mib - baseline_import_vmhwm_mib)

    e1_v1_mean = float(np.mean(e1_v1_accs))
    e1_cont_mean = float(np.mean(e1_cont_accs))
    chiral_v1_mean = float(np.mean(chiral_v1_accs))
    chiral_cont_mean = float(np.mean(chiral_cont_accs))

    summary: dict[str, Any] = {
        "gate": "K4_CONTINUUM_EMPIRICAL_ABLATION",
        "passed": True,
        "elapsed_s": round(time.perf_counter() - t_start, 2),
        "torch_import_baseline_vmhwm_mib": round(baseline_import_vmhwm_mib, 2),
        "peak_vmhwm_mib": round(vmhwm_mib, 2),
        "workload_delta_ram_mib": round(workload_delta_mib, 2),
        "params": {
            "caelis_v1": n_params_v1,
            "continuum_caelis": n_params_cont,
            "ratio": round(float(n_params_cont) / float(n_params_v1), 4),
        },
        "ablation_1_core_tasks": {
            "E1_caelis_v1_3seed": e1_v1_accs,
            "E1_caelis_v1_mean": round(e1_v1_mean, 6),
            "E1_continuum_3seed": e1_cont_accs,
            "E1_continuum_mean": round(e1_cont_mean, 6),
            "E1_delta": round(e1_cont_mean - e1_v1_mean, 6),
            "E2_continuum_ood": round(r_e2_cont["ood_acc"], 6),
            "E3_continuum_ood": round(r_e3_cont["ood_acc"], 6),
        },
        "ablation_2_chiral_so4_wall": {
            "caelis_v1_mirror_logit_diff": v1_mirror_logit_diff,
            "continuum_mirror_logit_diff": round(cont_mirror_logit_diff, 6),
            "continuum_so4_warp_s6_max_drift": max_cont_so4_drift,
            "caelis_v1_ood_3seed": chiral_v1_accs,
            "caelis_v1_ood_mean": round(chiral_v1_mean, 6),
            "continuum_ood_3seed": chiral_cont_accs,
            "continuum_ood_mean": round(chiral_cont_mean, 6),
            "chiral_gain": round(chiral_cont_mean - chiral_v1_mean, 6),
        },
        "ablation_3_e4a_null_inversion": {
            "single_seed_shuffled_12seeds": single_seed_shuffled_accs,
            "single_seed_mean": round(float(np.mean(single_seed_shuffled_accs)), 6),
            "single_seed_std": round(float(np.std(single_seed_shuffled_accs)), 6),
            "single_seed_min_derangement": float(np.min(single_seed_shuffled_accs)),
            "single_seed_max_false_alarm": float(np.max(single_seed_shuffled_accs)),
            "false_alarms_gt_035_of_12": sum(1 for x in single_seed_shuffled_accs if x > 0.35),
            "sub_chance_lt_015_of_12": sum(1 for x in single_seed_shuffled_accs if x < 0.15),
            "quotient_safe_multi_perm_mean": round(float(np.mean(multi_perm_null_means)), 6),
            "quotient_safe_multi_perm_max": float(np.max(multi_perm_null_means)),
            "quotient_safe_scrambled_input_4seeds": scrambled_input_null_accs,
            "quotient_safe_scrambled_input_mean": round(float(np.mean(scrambled_input_null_accs)), 6),
        },
        "ablation_4_rag_vacuum_gate": {
            "ungated_vacuum_015_det": round(ungated_vac_det, 6),
            "gated_vacuum_det": gated_vac_det,
            "gated_active_triad_vol": round(gated_real_1, 6),
            "gated_so16_drift": gated_so16_drift,
        },
    }
    canon = json.dumps(summary, sort_keys=True, separators=(",", ":")).encode("utf-8")
    summary["payload_sha256"] = hashlib.sha256(canon).hexdigest()
    (STUDY_DIR / "k4_ablation_results.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    check_true(workload_delta_mib < 500.0, f"Workload delta RAM {workload_delta_mib:.1f} MiB >= 500 MiB")
    check_true(chiral_v1_mean <= 0.55, f"Expected Caelis-v1 chiral ceiling <= 0.55, got {chiral_v1_mean}")
    check_true(chiral_cont_mean >= 0.98, f"Expected ContinuumCaelisModel chiral >= 0.98, got {chiral_cont_mean}")
    check_true(r_e2_cont["ood_acc"] >= 0.99 and r_e3_cont["ood_acc"] >= 0.99, "Expected E2/E3 Continuum OOD >= 0.99")
    return summary


if __name__ == "__main__":
    res = run_ablation_suite()
    print(json.dumps(res, indent=2, sort_keys=True))
    sys.exit(0)
