# SPDX-License-Identifier: Apache-2.0
"""Deterministic CPU unit, invariance, ablation, and guard tests for Caelis-v1."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["HF_HUB_OFFLINE"] = "1"

STUDY_DIR = Path(__file__).resolve().parent.parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

import numpy as np
import torch
from transformers import AutoConfig, AutoModel

from caelis.benchmarks import (
    magma_classify_exact,
    measure_so_d_orbit_drift,
    signed_graph_classify_exact,
)
from caelis.caelis_interpose import (
    compute_caelis_signature,
    operator_card_v1_to_triad,
    run_cross_domain_ablation,
    triad_to_vectors,
)
from caelis.configuration_caelis import CaelisConfig
from caelis.modeling_caelis import (
    CaelisModel,
    CayleyWoodburyR4,
    compute_cayley_triangle_invariants,
    safe_unit_norm,
)
import train_caelis_modal as modal_runner


class TestCaelisArchitectureAndInvariance(unittest.TestCase):
    def setUp(self) -> None:
        torch.manual_seed(202612)
        self.cfg = CaelisConfig(d_model=64, d_edge=32, n_layers=2, n_heads=4, d_ff=128)
        self.model = CaelisModel(self.cfg)
        self.model.eval()

    def test_01_config_validation(self) -> None:
        with self.assertRaises(ValueError):
            CaelisConfig(d_model=48)
        with self.assertRaises(ValueError):
            CaelisConfig(d_edge=24)
        with self.assertRaises(ValueError):
            CaelisConfig(d_model=64, cayley_rank=40)
        self.assertEqual(self.cfg.model_type, "caelis")
        self.assertIn("AutoModel", self.cfg.auto_map)

    def test_02_exact_so_d_and_rescale_invariance(self) -> None:
        drift = measure_so_d_orbit_drift(self.model, n_trials=24, seq_len=6, vec_dim=8, seed=202612)
        self.assertLessEqual(drift["max_logit_drift"], 1e-5)
        self.assertLessEqual(drift["max_emb_drift"], 1e-5)
        self.assertLessEqual(drift["max_prob_tv"], 1e-5)

    def test_03_exact_permutation_invariance(self) -> None:
        rng = np.random.default_rng(202612)
        x = torch.from_numpy(rng.standard_normal((2, 6, 8)).astype(np.float32))
        perm = torch.tensor([3, 0, 5, 1, 4, 2], dtype=torch.long)
        with torch.no_grad():
            o1 = self.model(input_vectors=x)
            o2 = self.model(input_vectors=x[:, perm, :])
        diff = float((o1.logits - o2.logits).abs().max().item())
        self.assertLessEqual(diff, 1e-5)

    def test_04_cayley_menger_triangle_properties(self) -> None:
        # Orthogonal triad (e0, e1, e2) -> det G = 1.0
        orth = torch.tensor([[[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]], dtype=torch.float32)
        _, p_o, det_o = compute_cayley_triangle_invariants(orth)
        self.assertAlmostEqual(float(det_o[0, 0, 1, 2].item()), 1.0, places=5)
        self.assertAlmostEqual(float(p_o[0, 0, 1, 2].item()), 0.0, places=5)

        # Coplanar triad (e0, e1, e0 + e1) -> det G = 0.0
        cop = torch.tensor([[[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [1.0, 1.0, 0.0]]], dtype=torch.float32)
        _, _, det_c = compute_cayley_triangle_invariants(cop)
        self.assertAlmostEqual(float(det_c[0, 0, 1, 2].item()), 0.0, places=5)

        # Non-negativity across random unit vectors
        u = safe_unit_norm(torch.randn(4, 8, 12), dim=-1)
        _, _, det_r = compute_cayley_triangle_invariants(u)
        self.assertGreaterEqual(float(det_r.min().item()), 0.0)

    def test_05_cayley_woodbury_norm_preservation(self) -> None:
        cw = CayleyWoodburyR4(d_model=64, rank=4, alpha=0.5)
        x = safe_unit_norm(torch.randn(8, 10, 64), dim=-1)
        with torch.no_grad():
            y = cw(x)
        err = float((y.norm(dim=-1) - x.norm(dim=-1)).abs().max().item())
        self.assertLessEqual(err, 1e-5)

    def test_06_safetensors_and_auto_model_roundtrip(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            self.model.save_pretrained(td_path, safe_serialization=True)
            shutil.copy2(STUDY_DIR / "caelis" / "configuration_caelis.py", td_path / "configuration_caelis.py")
            shutil.copy2(STUDY_DIR / "caelis" / "modeling_caelis.py", td_path / "modeling_caelis.py")

            self.assertTrue((td_path / "model.safetensors").is_file())
            self.assertTrue((td_path / "config.json").is_file())
            cfg_loaded = json.loads((td_path / "config.json").read_text(encoding="utf-8"))
            self.assertEqual(cfg_loaded["model_type"], "caelis")

            m_direct = CaelisModel.from_pretrained(td_path)
            cfg_auto = AutoConfig.from_pretrained(td_path, trust_remote_code=True)
            m_auto = AutoModel.from_pretrained(td_path, trust_remote_code=True)
            self.assertEqual(cfg_auto.model_type, "caelis")

            x = torch.randn(2, 6, 8)
            with torch.no_grad():
                ref = self.model(input_vectors=x).logits
                out_d = m_direct(input_vectors=x).logits
                out_a = m_auto(input_vectors=x).logits
            self.assertEqual(float((ref - out_d).abs().max().item()), 0.0)
            self.assertEqual(float((ref - out_a).abs().max().item()), 0.0)

    def test_07_exact_oracles_z4_vs_nonassoc_quasigroup(self) -> None:
        z4 = ((0, 1, 2, 3), (1, 2, 3, 0), (2, 3, 0, 1), (3, 0, 1, 2))
        mn = ((0, 1, 3, 2), (1, 0, 2, 3), (3, 2, 0, 1), (2, 3, 1, 0))
        self.assertEqual(magma_classify_exact(z4), 0)
        self.assertEqual(magma_classify_exact(mn), 1)
        tree = ((0, 1, 1), (1, 2, -1), (2, 3, 1), (3, 4, -1), (4, 5, 1))
        self.assertEqual(signed_graph_classify_exact(6, tree), 0)


class TestCaelisInterposeAndModalGuards(unittest.TestCase):
    def test_08_cross_domain_interpose_ablation_vs_cosine(self) -> None:
        torch.manual_seed(202612)
        m = CaelisModel(CaelisConfig(d_model=64, d_edge=32, n_layers=2, n_heads=4, d_ff=128))
        res = run_cross_domain_ablation(model=m, seed=202612)
        self.assertTrue(res["caelis_perfect_rotated_separation"])
        self.assertFalse(res["cosine_perfect_rotated_separation"])
        self.assertGreater(res["caelis_rotated_margin"], 0.10)
        self.assertLessEqual(res["max_caelis_so16_drift"], 1e-6)

    def test_09_operator_card_v1_conversion(self) -> None:
        sample_card = {
            "schema": "OPERATOR_CARD_V1",
            "card_id": "test:harrison_card",
            "title": "Harrison Gridiron Quadratic MTE",
            "pillar": "physical_engineering",
            "primitives": ["quadratic curvature obstruction", "exact-q certificate"],
            "regime_tags": ["wide perturbation"],
            "exact_operators": {"tags": ["cramer_nullspace"]},
            "locks_obstructions": [
                {
                    "obstruction_class": "quadratic_curvature",
                    "failing_hypothesis": "first-order linear cancellation fails on second-order drift",
                    "domain_regime": "nonlinear",
                }
            ],
            "keys_mechanisms": [
                {
                    "key_type": "three_term_cramer",
                    "mechanism_signature": "annihilates linear and quadratic curvature drift",
                    "assumptions_relaxed": ["linear_only"],
                    "exact_guarantee_q": "0/1",
                    "valid_regimes": ["all_T"],
                }
            ],
        }
        triad = operator_card_v1_to_triad(sample_card)
        vecs = triad_to_vectors(triad)
        self.assertEqual(vecs.shape, (4, 16))
        sig = compute_caelis_signature(vecs)
        self.assertGreaterEqual(sig["mean_cayley_det"], 0.0)

    def test_10_modal_fail_closed_guards(self) -> None:
        # Reject forbidden profile mlabs
        with self.assertRaises(SystemExit) as cm:
            modal_runner.enforce_modal_profile_guard("mlabs", check_live_cli=False)
        self.assertEqual(cm.exception.code, 2)

        # Reject legacy and Claude models
        for bad in ("Qwen/Qwen2.5-1.5B", "HuggingFaceTB/SmolLM2-360M", "anthropic/claude-opus"):
            with self.assertRaises(ValueError):
                modal_runner.validate_b2_model_id(bad)
        modal_runner.validate_b2_model_id("google/gemma-4-E2B-it")

        # Reject budget > $2.50
        with self.assertRaises(ValueError):
            modal_runner.check_analytical_budget("H200", 900, 3.00)
        b_ok = modal_runner.check_analytical_budget("L4", 900, 2.50)
        self.assertTrue(b_ok["within_budget"])
        self.assertLessEqual(b_ok["worst_case_usd"], 0.25)

        # Reject export inside expedition/ (repo-location independent)
        with self.assertRaises(ValueError):
            modal_runner.validate_export_dir_outside_expedition(Path("/tmp/expedition/bad_export"))

        # Verify Modal 1.7.0 fail-closed active entry filter (historical stopped=idle; ephemeral/nonzero-tasks=active)
        self.assertEqual(
            modal_runner._filter_active_modal_entries(
                "app", [{"app_id": "ap-1", "state": "stopped", "tasks": "0"}]
            ),
            [],
        )
        self.assertEqual(
            len(
                modal_runner._filter_active_modal_entries(
                    "app", [{"app_id": "ap-2", "state": "ephemeral", "tasks": "1"}]
                )
            ),
            1,
        )
        self.assertEqual(
            len(
                modal_runner._filter_active_modal_entries(
                    "app", [{"app_id": "ap-3", "state": "stopped", "tasks": "1"}]
                )
            ),
            1,
        )
        self.assertEqual(
            len(modal_runner._filter_active_modal_entries("container", [{"id": "ta-1"}])),
            1,
        )

        # Reject Claude reviewer in H4 receipt
        with tempfile.TemporaryDirectory() as td:
            bad_rcpt = Path(td) / "bad_h4.json"
            bad_rcpt.write_text(
                json.dumps(
                    {
                        "verdict": "CLEAR_FOR_LIVE_SPEND",
                        "p0_count": 0,
                        "p1_count": 0,
                        "reviewers": ["claude-opus-5-5"],
                        "prereg_json_sha256": "0" * 64,
                    }
                ),
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                modal_runner.verify_h4_clearance_receipt(bad_rcpt)

        # Verify subprocess --check-profile-guard passes at $0.00 spend
        proc = subprocess.run(
            [sys.executable, "-I", "-B", str(STUDY_DIR / "train_caelis_modal.py"), "--check-profile-guard"],
            capture_output=True,
            text=True,
            timeout=30,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, msg=proc.stderr)
        data = json.loads(proc.stdout)
        self.assertEqual(data["cloud_spend_usd"], 0.0)


if __name__ == "__main__":
    unittest.main()
