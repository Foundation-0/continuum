#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Deterministic unit & invariance test suite for caelis-continuum-inversion-v1 (R4 compliant)."""

from __future__ import annotations

import os
from pathlib import Path
import sys
import unittest

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["HF_HUB_OFFLINE"] = "1"

STUDY_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(STUDY_DIR))
sys.path.insert(0, str(STUDY_DIR / "scripts"))

import numpy as np
import torch

from caelis_continuum.continuum_operators import (
    ContinuumCaelisModel,
    continuum_chiral_signatures,
    continuum_faddeev_leverrier_torch,
    continuum_lift_vector_set_to_relational,
    continuum_pair_cayley_menger_torch,
    radial_gated_triad_volume,
)
from exact_q_continuum_oracle import verify_all_identities


def _haar_orth(d: int, rng: np.random.Generator, special: bool = True) -> np.ndarray:
    m = rng.standard_normal((d, d))
    q, r = np.linalg.qr(m)
    s = np.sign(np.diag(r))
    s[s == 0] = 1.0
    q = q * s
    if special and np.linalg.det(q) < 0:
        q[:, 0] *= -1.0
    if (not special) and np.linalg.det(q) > 0:
        q[:, 0] *= -1.0
    return q.astype(np.float64)


class TestCaelisContinuumInversion(unittest.TestCase):
    def test_01_exact_q_oracle_zero_discrepancy(self) -> None:
        res = verify_all_identities()
        self.assertTrue(bool(res["passed"]))
        self.assertGreaterEqual(int(res["exact_checks"]), 600)

    def test_02_faddeev_leverrier_matches_brute_3body_and_4body(self) -> None:
        rng = np.random.default_rng(101)
        raw = rng.standard_normal((2, 9, 4))
        u = torch.from_numpy((raw / np.linalg.norm(raw, axis=-1, keepdims=True)).astype(np.float64))
        w = torch.from_numpy(rng.dirichlet(np.ones(9), size=2).astype(np.float64))
        fl = continuum_faddeev_leverrier_torch(u, weights=w, max_order=4, ridge_lambda=0.7)

        # Brute-force 3-body per-node marginal on batch 0
        u0 = u[0].numpy()
        w0 = w[0].numpy()
        g0 = u0 @ u0.T
        for i in range(9):
            acc3 = 0.0
            for j in range(9):
                for k in range(9):
                    gij, gik, gjk = g0[i, j], g0[i, k], g0[j, k]
                    det3 = 1.0 + 2.0 * gij * gik * gjk - gij * gij - gik * gik - gjk * gjk
                    acc3 += w0[j] * w0[k] * det3
            self.assertAlmostEqual(0.5 * acc3, float(fl["node_marginals"][0, i, 2].item()), places=12)

        # Check Thomson-Schur DtN generating function identity on d=4:
        # det(I + lam S) * u^T (I + lam S)^{-1} u == sum_{m=0}^3 lam^m u^T B_m(S) u
        lam = 0.7
        s0 = fl["s_mat"][0].numpy()
        det_lam = float(np.linalg.det(np.eye(4) + lam * s0))
        for i in range(9):
            lhs = det_lam * float(fl["thomson_dtn"][0, i].item())
            rhs = sum((lam**m) * float(fl["node_marginals"][0, i, m].item()) for m in range(4))
            self.assertAlmostEqual(lhs, rhs, places=12)

    def test_03_pair_cayley_menger_matches_dense_tensor(self) -> None:
        torch.manual_seed(202)
        u = torch.randn(2, 12, 6, dtype=torch.float64)
        u = u / torch.linalg.norm(u, dim=-1, keepdim=True)
        gram, tri_mean, det_mean = continuum_pair_cayley_menger_torch(u, eps=0.0)
        g_ij = gram.unsqueeze(-1)
        g_ik = gram.unsqueeze(-2)
        g_kj = gram.transpose(-1, -2).unsqueeze(-3)
        tri_ref = (g_ij * g_ik * g_kj).mean(dim=-1)
        det_ref = (1.0 + 2.0 * g_ij * g_ik * g_kj - g_ij**2 - g_ik**2 - g_kj**2).mean(dim=-1)
        self.assertLessEqual(float((tri_mean - tri_ref).abs().max().item()), 1e-13)
        self.assertLessEqual(float((det_mean - det_ref).abs().max().item()), 1e-13)

    def test_04_chiral_signatures_so_d_invariant_and_reflection_chiral(self) -> None:
        rng = np.random.default_rng(303)
        pts = rng.standard_normal((2, 8, 4))
        radii = np.array([1.0, 1.2, 1.5, 1.9, 2.4, 3.0, 3.8, 4.7])[None, :, None]
        pts = (pts / np.linalg.norm(pts, axis=-1, keepdims=True)) * radii

        q_so4 = _haar_orth(4, rng, special=True)
        r_imp = _haar_orth(4, rng, special=False)
        perm = rng.permutation(8)
        norms = np.linalg.norm(pts, axis=-1, keepdims=True)
        pts_so4_warp = ((pts / norms) * (37.5 * (norms**1.35)))[:, perm, :] @ q_so4.T
        pts_mirror = pts @ r_imp.T

        s_base = continuum_chiral_signatures(torch.from_numpy(pts.astype(np.float32)))
        s_so4 = continuum_chiral_signatures(torch.from_numpy(pts_so4_warp.astype(np.float32)))
        s_mir = continuum_chiral_signatures(torch.from_numpy(pts_mirror.astype(np.float32)))

        self.assertLessEqual(float((s_base - s_so4).abs().max().item()), 1e-5)
        self.assertLessEqual(float((s_base + s_mir).abs().max().item()), 1e-5)
        self.assertGreater(float(s_base.abs().max().item()), 0.05)

    def test_05_continuum_model_so_d_invariance_and_chiral_separation(self) -> None:
        torch.manual_seed(404)
        model = ContinuumCaelisModel(node_input_dim=16, edge_input_dim=9, d_ff=112, include_chiral=True).eval()
        rng = np.random.default_rng(404)
        pts = rng.standard_normal((1, 7, 4))
        q_so4 = _haar_orth(4, rng, special=True)
        r_imp = _haar_orth(4, rng, special=False)
        with torch.no_grad():
            l0, _ = model.forward_features(input_vectors=torch.from_numpy(pts.astype(np.float32)))
            l_rot, _ = model.forward_features(input_vectors=torch.from_numpy((pts * 12.0 @ q_so4.T).astype(np.float32)))
            l_mir, _ = model.forward_features(input_vectors=torch.from_numpy((pts @ r_imp.T).astype(np.float32)))
        self.assertLessEqual(float((l0 - l_rot).abs().max().item()), 1e-5)
        self.assertGreater(float((l0 - l_mir).abs().max().item()), 1e-3)

    def test_06_radial_vacuum_gate_eliminates_zero_hit_artifact(self) -> None:
        vac = torch.zeros((2, 3, 16), dtype=torch.float32)
        self.assertEqual(float(radial_gated_triad_volume(vac).abs().max().item()), 0.0)
        active = torch.eye(3, 16, dtype=torch.float32).unsqueeze(0) * 3.0
        self.assertGreater(float(radial_gated_triad_volume(active).item()), 0.98)

    def test_07_continuum_lift_scales_to_large_n_without_n3_tensor(self) -> None:
        torch.manual_seed(505)
        x = torch.randn(1, 256, 8, dtype=torch.float32)
        nf, ef = continuum_lift_vector_set_to_relational(x, include_chiral=True)
        self.assertEqual(tuple(nf.shape), (1, 256, 16))
        self.assertEqual(tuple(ef.shape), (1, 256, 256, 9))
        self.assertTrue(bool(torch.isfinite(nf).all().item()))
        self.assertTrue(bool(torch.isfinite(ef).all().item()))


if __name__ == "__main__":
    unittest.main()
