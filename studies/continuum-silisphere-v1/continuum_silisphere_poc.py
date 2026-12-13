"""Ground-up Continuum-SiliSphere Extranumeric POC (EXP-CONTSPH-V1).

Strictly CPU-only (CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE=1, $0.00 cloud spend,
0 legacy Qwen2.5/SmolLM2). Compares matched-parameter models across 3 deterministic
seeds [101, 202, 303] on 4 exact-oracle extranumeric tasks (E1, E2, E3, E4):
  - B0: Discrete-Token Transformer (digit/char tokenizer)
  - B1: Euclidean Continuous Transformer
  - T1: SiliSphere-Core (unit sphere S^{d-1}, Had_64, CayleyWoodburyR4, spherical attn)
  - T2: Continuum-SiliSphere (SiliSphere-Core + Foundation-0/continuum coordinate-/unit-/
        radix-free relational/spectral lift + in-domain orbit & anti-collapse isotropy reg)
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import random
import sys
import time
from typing import Dict, List, Tuple

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

_STUDY_DIR = os.path.dirname(os.path.abspath(__file__))
if _STUDY_DIR not in sys.path:
    sys.path.append(_STUDY_DIR)
from extranumeric_oracle import magma_classify_exact, signed_graph_classify_exact


# =============================================================================
# 1. Deterministic Seeding & SiliSphere Mathematical Primitives
# =============================================================================

def set_all_seeds(seed: int) -> None:
    random.seed(seed)
    np.random.seed(seed)
    torch.manual_seed(seed)


def safe_unit_norm(x: torch.Tensor, dim: int = -1, eps: float = 1e-6) -> torch.Tensor:
    """Unit hypersphere S^{d-1} projection (modeling_silisphere_v2.py:241)."""
    return x * torch.rsqrt((x * x).sum(dim=dim, keepdim=True) + eps * eps)


def make_hadamard_matrix(d: int) -> torch.Tensor:
    """Exact orthonormal Walsh-Hadamard matrix H_d / sqrt(d) (d = power of 2)."""
    h = np.array([[1.0]], dtype=np.float32)
    while h.shape[0] < d:
        h = np.block([[h, h], [h, -h]])
    h = h / math.sqrt(float(d))
    return torch.from_numpy(h)


class CayleyWoodburyR4(nn.Module):
    """Skew-symmetric rank-r Woodbury-Cayley orthogonal transport on S^{d-1}.

    Exact architecture from modeling_silisphere_v2.py:620:
      U = [B, -A], V = [A, B], M = I - 0.5 * alpha * V^T U,
      y = x + alpha * U M^{-1} V^T x.
    Preserves ||y||_2 = ||x||_2 identically on the unit hypersphere.
    """

    def __init__(self, d_model: int = 64, rank: int = 4, alpha: float = 0.5) -> None:
        super().__init__()
        self.d_model = int(d_model)
        self.rank = int(rank)
        self.alpha = float(alpha)
        self.wb_a = nn.Parameter(torch.randn(d_model, rank) * (0.25 / math.sqrt(float(d_model))))
        self.wb_b = nn.Parameter(torch.randn(d_model, rank) * (0.25 / math.sqrt(float(d_model))))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        a = self.wb_a
        b = self.wb_b
        u_mat = torch.cat((b, -a), dim=1)
        v_mat = torch.cat((a, b), dim=1)
        eye = torch.eye(2 * self.rank, device=x.device, dtype=x.dtype)
        m_mat = eye - (0.5 * self.alpha) * (v_mat.transpose(0, 1) @ u_mat)
        p = x @ v_mat
        c = self.alpha * torch.linalg.solve(m_mat, p.transpose(-1, -2)).transpose(-1, -2)
        return x + (c @ u_mat.transpose(0, 1))


# =============================================================================
# 2. Exact-Oracle Extranumeric Benchmarks (E1, E2, E3, E4)
# =============================================================================

DISCRETE_ALPHABET = "0123456789ABCDEF.-+e|:;, "
CHAR_TO_ID = {ch: idx + 1 for idx, ch in enumerate(DISCRETE_ALPHABET)}
VOCAB_SIZE = len(DISCRETE_ALPHABET) + 2  # 0=PAD, last=UNK
MAX_TOK_LEN = 96


def tokenize_discrete(text: str, max_len: int = MAX_TOK_LEN) -> List[int]:
    unk = VOCAB_SIZE - 1
    ids = [CHAR_TO_ID.get(ch, unk) for ch in text[:max_len]]
    if len(ids) < max_len:
        ids.extend([0] * (max_len - len(ids)))
    return ids


def _int_to_base_str(n: int, base: int, width: int = 4) -> str:
    digits = "0123456789ABCDEF"
    out = []
    cur = n
    for _ in range(width):
        out.append(digits[cur % base])
        cur //= base
    out.reverse()
    return "".join(out)


# --- Task E1: Radix- & Symbol-Free Algebraic Law Recovery (Order-4 Magmas) ---

def _build_e1_canonical_pools() -> Dict[int, List[Tuple[Tuple[int, ...], ...]]]:
    """Generate exact-oracle pools of distinct order-4 Cayley tables per class."""
    rng = random.Random(202601)
    pools: Dict[int, List[Tuple[Tuple[int, ...], ...]]] = {0: [], 1: [], 2: [], 3: []}
    seen = set()

    # Exact algebraic seeds for Comm+Assoc (0) and NonComm+Assoc (2)
    # Comm+Assoc: Z4, V4, min-lattice, max-lattice, constant-c, zero-adjoined Z3, Z2xnull, etc.
    ca_seeds = [
        ((0, 1, 2, 3), (1, 2, 3, 0), (2, 3, 0, 1), (3, 0, 1, 2)),  # Z4
        ((0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)),  # V4
        ((0, 0, 0, 0), (0, 1, 1, 1), (0, 1, 2, 2), (0, 1, 2, 3)),  # min chain
        ((0, 1, 2, 3), (1, 1, 2, 3), (2, 2, 2, 3), (3, 3, 3, 3)),  # max chain
        ((0, 0, 0, 0), (0, 1, 0, 1), (0, 0, 2, 2), (0, 1, 2, 3)),  # boolean lattice 2x2
        ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2)),  # Z3 with zero 0
        ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 2, 3), (0, 0, 3, 2)),  # Z2 + 2-null
        ((0, 0, 0, 0), (0, 1, 1, 0), (0, 1, 1, 0), (0, 0, 0, 0)),  # rank-1 idempotent
        ((0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 2), (0, 1, 2, 3)),  # nilpotent + id
        ((0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 2, 0), (0, 0, 0, 3)),  # orthogonal idempotents
        ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),  # null semigroup
        ((0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 2, 2), (0, 1, 2, 2)),  # truncated sum
    ]
    # NonComm+Assoc: left-zero, right-zero, rectangular bands, zero-adjoined left/right, etc.
    nca_seeds = [
        ((0, 0, 0, 0), (1, 1, 1, 1), (2, 2, 2, 2), (3, 3, 3, 3)),  # left-zero
        ((0, 1, 2, 3), (0, 1, 2, 3), (0, 1, 2, 3), (0, 1, 2, 3)),  # right-zero
        ((0, 1, 0, 1), (0, 1, 0, 1), (2, 3, 2, 3), (2, 3, 2, 3)),  # 2x2 rectangular band
        ((0, 0, 2, 2), (1, 1, 3, 3), (0, 0, 2, 2), (1, 1, 3, 3)),  # transpose rect band
        ((0, 0, 0, 0), (0, 1, 1, 1), (0, 2, 2, 2), (0, 3, 3, 3)),  # 0 + left-zero(3)
        ((0, 0, 0, 0), (0, 1, 2, 3), (0, 1, 2, 3), (0, 1, 2, 3)),  # 0 + right-zero(3)
        ((0, 1, 2, 3), (1, 1, 1, 1), (2, 2, 2, 2), (3, 3, 3, 3)),  # id + left-zero(3)
        ((0, 1, 2, 3), (1, 1, 2, 3), (2, 1, 2, 3), (3, 1, 2, 3)),  # id + right-zero(3)
        ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 2, 2), (0, 0, 3, 3)),  # 2-null + left-zero(2)
        ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 2, 3), (0, 0, 2, 3)),  # 2-null + right-zero(2)
        ((0, 0, 0, 0), (0, 1, 1, 0), (0, 2, 2, 0), (0, 0, 0, 0)),  # 0-left-zero-0
        ((0, 0, 0, 0), (0, 1, 2, 0), (0, 1, 2, 0), (0, 0, 0, 0)),  # 0-right-zero-0
    ]

    perms = []
    # Generate all 24 permutations of (0,1,2,3)
    def _gen_perms(arr: List[int], l: int) -> None:
        if l == len(arr):
            perms.append(tuple(arr))
            return
        for i in range(l, len(arr)):
            arr[l], arr[i] = arr[i], arr[l]
            _gen_perms(arr, l + 1)
            arr[l], arr[i] = arr[i], arr[l]
    _gen_perms([0, 1, 2, 3], 0)

    def _conjugate(tbl: Tuple[Tuple[int, ...], ...], p: Tuple[int, ...]) -> Tuple[Tuple[int, ...], ...]:
        inv = [0] * 4
        for idx, val in enumerate(p):
            inv[val] = idx
        return tuple(tuple(p[tbl[inv[i]][inv[j]]] for j in range(4)) for i in range(4))

    for s in ca_seeds:
        for p in perms:
            t = _conjugate(s, p)
            if t not in seen and magma_classify_exact(t) == 0:
                seen.add(t)
                pools[0].append(t)
    for s in nca_seeds:
        for p in perms:
            t = _conjugate(s, p)
            if t not in seen and magma_classify_exact(t) == 2:
                seen.add(t)
                pools[2].append(t)

    # Sample diverse Comm+NonAssoc (1) and NonComm+NonAssoc (3)
    while len(pools[1]) < 160:
        grid = [[0] * 4 for _ in range(4)]
        for i in range(4):
            for j in range(i, 4):
                v = rng.randint(0, 3)
                grid[i][j] = v
                grid[j][i] = v
        t = tuple(tuple(r) for r in grid)
        if t not in seen and magma_classify_exact(t) == 1:
            seen.add(t)
            pools[1].append(t)

    while len(pools[3]) < 160:
        t = tuple(tuple(rng.randint(0, 3) for _ in range(4)) for _ in range(4))
        if t not in seen and magma_classify_exact(t) == 3:
            seen.add(t)
            pools[3].append(t)

    return pools


E1_POOLS = _build_e1_canonical_pools()


def render_e1_instance(
    tbl: Tuple[Tuple[int, ...], ...],
    rng: random.Random,
    ood: bool,
) -> Dict[str, object]:
    """Render an order-4 magma under train gauge (radices {2,10}, sym [10..99])
    or strictly held-out OOD gauge (radices {3,7,13}, sym [100..249], random triple order).
    """
    if ood:
        radix = rng.choice((3, 7, 13))
        syms = rng.sample(range(100, 250), 4)
        order = [(i, j) for i in range(4) for j in range(4)]
        rng.shuffle(order)
    else:
        radix = rng.choice((2, 10))
        syms = rng.sample(range(10, 100), 4)
        order = [(i, j) for i in range(4) for j in range(4)]

    triples_num = [(syms[i], syms[j], syms[tbl[i][j]]) for (i, j) in order]
    triples_str = [
        (_int_to_base_str(a, radix, 4), _int_to_base_str(b, radix, 4), _int_to_base_str(c, radix, 4))
        for (a, b, c) in triples_num
    ]
    # Compact discrete string representation for B0 (fits in 96 chars cleanly: 16 * 6 = 96 -> use 2-char suffix or 3-slot)
    # Wait: use full base-r strings separated by ":" and "|" (4 chars * 3 + 3 seps > 96 if all 16, so strip leading zeros!)
    parts = [f"{a.lstrip('0') or '0'}:{b.lstrip('0') or '0'}={c.lstrip('0') or '0'}" for (a, b, c) in triples_str]
    disc_str = "|".join(parts)
    disc_ids = tokenize_discrete(disc_str, MAX_TOK_LEN)

    # Raw numeric features for B1 & T1: (16, 3) normalized by train scale (~55, std ~26)
    raw_num = np.array(triples_num, dtype=np.float32)
    raw_num = (raw_num - 55.0) / 26.0

    # Generic Continuum Relational Lift for T2 (ZERO radix/value/label info: ONLY string equality!)
    # Edge tensor E[t, u, 9]: I(s_{t,alpha} == s_{u,beta}) for alpha,beta in {0,1,2}
    edge = np.zeros((16, 16, 9), dtype=np.float32)
    for t in range(16):
        st = triples_str[t]
        for u in range(16):
            su = triples_str[u]
            idx = 0
            for a_i in range(3):
                for b_i in range(3):
                    if st[a_i] == su[b_i]:
                        edge[t, u, idx] = 1.0
                    idx += 1
    # Permutation-invariant node relational summary: mean over u of E[t, u, :] (9) + self-matches (3) = 12 dims
    self_match = np.zeros((16, 3), dtype=np.float32)
    for t in range(16):
        a, b, c = triples_str[t]
        self_match[t, 0] = 1.0 if a == b else 0.0
        self_match[t, 1] = 1.0 if a == c else 0.0
        self_match[t, 2] = 1.0 if b == c else 0.0
    node_rel = np.concatenate((edge.mean(axis=1), self_match), axis=1)  # (16, 12)
    return {
        "disc_ids": disc_ids,
        "raw_seq": raw_num,      # (16, 3)
        "rel_node": node_rel,    # (16, 12)
        "rel_edge": edge,        # (16, 16, 9)
    }


# --- Task E2: Unit-/Scale-/Rotation-Free Dimensional & Cross-Ratio Law ---

def _random_o4(rng: np.random.Generator) -> np.ndarray:
    m = rng.standard_normal((4, 4))
    q, r = np.linalg.qr(m)
    signs = np.sign(np.diag(r))
    signs[signs == 0] = 1.0
    return (q * signs).astype(np.float64)


def sample_e2_canonical(cls: int, rng: np.random.Generator) -> np.ndarray:
    """Sample 6 canonical 4D points belonging to exact geometric invariant class 0..3."""
    if cls == 0:
        # Class 0: Constant-radius harmonic rotor shell (||p_i|| = R, orthogonal pairs)
        th1 = float(rng.uniform(0.2, 1.3))
        th2 = float(rng.uniform(0.2, 1.3))
        pts = np.array([
            [math.cos(th1), math.sin(th1), 0.0, 0.0],
            [-math.sin(th1), math.cos(th1), 0.0, 0.0],
            [0.0, 0.0, math.cos(th2), math.sin(th2)],
            [0.0, 0.0, -math.sin(th2), math.cos(th2)],
            [math.cos(th1) * 0.6, math.sin(th1) * 0.6, math.cos(th2) * 0.8, math.sin(th2) * 0.8],
            [-math.sin(th1) * 0.8, math.cos(th1) * 0.8, -math.sin(th2) * 0.6, math.cos(th2) * 0.6],
        ], dtype=np.float64)
        # Exact constant radius R = 1.0
        pts = pts / np.linalg.norm(pts, axis=1, keepdims=True)
        return pts
    if cls == 1:
        # Class 1: Exact geometric scale cascade (||p_{k+1}|| / ||p_k|| = alpha constant Pi-group)
        alpha = float(rng.uniform(1.22, 1.55))
        dirs = rng.standard_normal((6, 4))
        # Ensure full 4D span
        dirs[0] = np.array([1.0, 0.2, 0.0, 0.0])
        dirs[1] = np.array([0.0, 1.0, 0.2, 0.0])
        dirs[2] = np.array([0.0, 0.0, 1.0, 0.2])
        dirs[3] = np.array([0.2, 0.0, 0.0, 1.0])
        dirs = dirs / np.linalg.norm(dirs, axis=1, keepdims=True)
        radii = np.array([alpha ** k for k in range(6)], dtype=np.float64)[:, None]
        return dirs * radii
    if cls == 2:
        # Class 2: Split two-shell antipodal bipartite (3 at R1, 3 at R2 > R1, antipodal pairs)
        r_ratio = float(rng.uniform(1.6, 2.8))
        base = rng.standard_normal((3, 4))
        base[0] = np.array([1.0, 0.1, 0.1, 0.0])
        base[1] = np.array([0.0, 1.0, 0.1, 0.1])
        base[2] = np.array([0.1, 0.0, 1.0, 0.2])
        base = base / np.linalg.norm(base, axis=1, keepdims=True)
        pts = np.vstack([base, -base * r_ratio])
        return pts
    # Class 3: Rank-2 planar alternating projective cross-ratio geometry (strictly 2D subspace)
    angles = np.sort(rng.uniform(0.1, 2.8, size=6))
    radii = rng.uniform(0.7, 2.2, size=6)
    pts = np.zeros((6, 4), dtype=np.float64)
    for i in range(6):
        pts[i, 0] = radii[i] * math.cos(float(angles[i]))
        pts[i, 1] = radii[i] * math.sin(float(angles[i]))
    return pts


def render_e2_instance(
    pts_canon: np.ndarray,
    rng: np.random.Generator,
    ood: bool,
) -> Dict[str, object]:
    """Apply train gauge (s in [0.5,2.0], near-identity frame, gamma=1) or strictly
    held-out OOD gauge (s in [1e-3,1e3], Haar O(4) rotation, radial monotone warp r^gamma).
    """
    if ood:
        # Strictly outside [0.5, 2.0]: either tiny [1e-3, 0.1] or huge [10.0, 1e3]
        if rng.random() < 0.5:
            scale = float(10.0 ** rng.uniform(-3.0, -1.0))
        else:
            scale = float(10.0 ** rng.uniform(1.0, 3.0))
        rot = _random_o4(rng)
        gamma = float(rng.uniform(0.55, 1.85))
    else:
        scale = float(rng.uniform(0.5, 2.0))
        # Near-canonical frame (small jitter <= 0.08 rad)
        skew = rng.uniform(-0.08, 0.08, size=(4, 4))
        skew = 0.5 * (skew - skew.T)
        rot = np.linalg.solve(np.eye(4) - 0.5 * skew, np.eye(4) + 0.5 * skew)
        gamma = 1.0

    norms = np.linalg.norm(pts_canon, axis=1, keepdims=True)
    dirs = pts_canon / np.maximum(norms, 1e-12)
    warped_norms = scale * (np.maximum(norms, 1e-12) ** gamma)
    pts = (dirs * warped_norms) @ rot.T  # (6, 4)

    # Discrete string encoding for B0
    toks = []
    for i in range(6):
        row = ",".join(f"{pts[i, j]:+.1e}" for j in range(4))
        toks.append(row)
    disc_ids = tokenize_discrete("|".join(toks), MAX_TOK_LEN)

    # Raw continuous floats for B1 & T1 (clipped only at float32 range, unnormalized OOD!)
    raw_seq = pts.astype(np.float32)

    # Generic Continuum Geometric Lift for T2 (invariant to s>0, O(4), and r -> c * r^gamma!)
    r = np.linalg.norm(pts, axis=1)  # (6,)
    u_hat = pts / np.maximum(r[:, None], 1e-12)
    gram = np.clip(u_hat @ u_hat.T, -1.0, 1.0)  # (6, 6) exact O(4)+scale+radial-warp invariant!
    eig_g = np.sort(np.linalg.eigvalsh(gram)) / 6.0  # (6,) sorted Gram spectrum
    log_r = np.log(np.maximum(r, 1e-12))
    lr_centered = log_r - log_r.mean()
    lr_std = float(np.std(lr_centered))
    if lr_std < 1e-4:
        lr_norm = np.zeros(6, dtype=np.float64)
        non_const_flag = 0.0
    else:
        lr_norm = lr_centered / lr_std
        non_const_flag = 1.0
    # Pairwise log-radius order & normalized difference matrix
    diff_lr = lr_norm[:, None] - lr_norm[None, :]
    sgn_r = np.sign(np.where(np.abs(diff_lr) < 1e-4, 0.0, diff_lr))
    # Edge tensor (6, 6, 4): [gram_ij, gram_ij^2, diff_lr_ij, sgn_r_ij]
    edge = np.stack((gram, gram * gram, np.clip(diff_lr, -4.0, 4.0) / 4.0, sgn_r), axis=-1).astype(np.float32)
    # Node tensor (6, 12): [lr_norm_i, non_const_flag, mean(gram_i), std(gram_i), min(gram_i), max_off(gram_i), eig_g(6)]
    node_rel = np.zeros((6, 12), dtype=np.float32)
    for i in range(6):
        off = np.delete(gram[i], i)
        node_rel[i, 0] = float(lr_norm[i])
        node_rel[i, 1] = non_const_flag
        node_rel[i, 2] = float(off.mean())
        node_rel[i, 3] = float(off.std())
        node_rel[i, 4] = float(off.min())
        node_rel[i, 5] = float(off.max())
        node_rel[i, 6:12] = eig_g.astype(np.float32)

    return {
        "disc_ids": disc_ids,
        "raw_seq": raw_seq,    # (6, 4)
        "rel_node": node_rel,  # (6, 12)
        "rel_edge": edge,      # (6, 6, 4)
    }


# --- Task E3: Purely Extranumeric Topological / Signed-Cycle / Order-Type Invariant ---

def sample_e3_canonical(cls: int, rng: random.Random) -> Tuple[Tuple[Tuple[int, int, int], ...], List[float]]:
    """Sample a connected 6-node signed graph of exact oracle class 0..3 + node coords."""
    while True:
        # Start with a random spanning tree on 0..5
        edges: List[Tuple[int, int, int]] = []
        edge_set = set()
        for v in range(1, 6):
            u = rng.randint(0, v - 1)
            sgn = rng.choice((-1, 1))
            edges.append((u, v, sgn))
            edge_set.add((min(u, v), max(u, v)))
        all_non = [(i, j) for i in range(6) for j in range(i + 1, 6) if (i, j) not in edge_set]
        if cls in (1, 2):
            u, v = rng.choice(all_non)
            sgn = rng.choice((-1, 1))
            edges.append((u, v, sgn))
        elif cls == 3:
            k_extra = rng.choice((2, 3))
            for u, v in rng.sample(all_non, k_extra):
                edges.append((u, v, rng.choice((-1, 1))))
        et = tuple(edges)
        if signed_graph_classify_exact(6, et) == cls:
            z = [rng.uniform(-2.0, 2.0) for _ in range(6)]
            return et, z


def render_e3_instance(
    edges: Tuple[Tuple[int, int, int], ...],
    z_canon: List[float],
    rng: random.Random,
    ood: bool,
) -> Dict[str, object]:
    """Apply train gauge (canonical vertex IDs, small edge weights [0.5,2.0]) or OOD gauge
    (random vertex permutation S_6, nonlinear odd edge distortion, nonlinear monotone node warp).
    """
    n = 6
    if ood:
        perm = list(range(n))
        rng.shuffle(perm)
        p_exp = rng.uniform(0.5, 2.0)
        z_a = rng.uniform(0.5, 5.0)
        z_b = rng.uniform(0.5, 3.0)
        z_c = rng.uniform(-20.0, 20.0)
        z_d = rng.uniform(0.1, 2.0)
    else:
        perm = list(range(n))
        p_exp = 1.0
        z_a, z_b, z_c, z_d = 1.0, 1.0, 0.0, 0.0

    adj = np.zeros((n, n), dtype=np.float64)
    for u, v, sgn in edges:
        pu, pv = perm[u], perm[v]
        if ood:
            mag = rng.uniform(0.05, 40.0) * (rng.uniform(0.5, 2.5) ** p_exp)
        else:
            mag = rng.uniform(0.5, 2.0)
        w = float(sgn) * mag
        adj[pu, pv] = w
        adj[pv, pu] = w

    z_vec = np.zeros(n, dtype=np.float64)
    for i in range(n):
        zi = z_canon[i]
        if ood:
            zw = z_a * math.asinh(z_b * zi) + z_c + z_d * (zi * zi * zi)
        else:
            zw = zi
        z_vec[perm[i]] = zw

    # Discrete token string for B0
    toks = []
    for i in range(n):
        for j in range(i + 1, n):
            if abs(adj[i, j]) > 1e-9:
                toks.append(f"{i}-{j}:{adj[i, j]:+.1f}")
    disc_ids = tokenize_discrete("|".join(toks), MAX_TOK_LEN)

    # Raw continuous sequence for B1 & T1: (6, 7) = [adj row (6), z_i (1)]
    raw_seq = np.concatenate((adj, z_vec[:, None]), axis=1).astype(np.float32)

    # Generic Continuum Topological/Order Lift for T2 (100% invariant to S_6 & monotone warps!)
    sgn_adj = np.sign(np.where(np.abs(adj) > 1e-12, adj, 0.0))
    uns_adj = np.abs(sgn_adj)
    deg = uns_adj.sum(axis=1)
    lap_u = np.diag(deg) - uns_adj
    lap_s = np.diag(deg) - sgn_adj
    eig_u = np.sort(np.linalg.eigvalsh(lap_u)) / 6.0  # (6,)
    eig_s = np.sort(np.linalg.eigvalsh(lap_s)) / 6.0  # (6,)
    # Ordinal rank of z_vec (100% invariant to any strictly increasing warp)
    ranks = np.argsort(np.argsort(z_vec)).astype(np.float64) / 5.0

    # Edge tensor (6, 6, 5): [pos_edge, neg_edge, any_edge, z_i < z_j, z_i > z_j]
    pos_e = (sgn_adj > 0).astype(np.float32)
    neg_e = (sgn_adj < 0).astype(np.float32)
    any_e = (uns_adj > 0).astype(np.float32)
    ord_lt = (z_vec[:, None] < z_vec[None, :]).astype(np.float32)
    ord_gt = (z_vec[:, None] > z_vec[None, :]).astype(np.float32)
    edge = np.stack((pos_e, neg_e, any_e, ord_lt, ord_gt), axis=-1)

    # Node tensor (6, 14): [deg_i/5, rank_i, eig_u(6), eig_s(6)]
    node_rel = np.zeros((n, 14), dtype=np.float32)
    for i in range(n):
        node_rel[i, 0] = float(deg[i]) / 5.0
        node_rel[i, 1] = float(ranks[i])
        node_rel[i, 2:8] = eig_u.astype(np.float32)
        node_rel[i, 8:14] = eig_s.astype(np.float32)

    return {
        "disc_ids": disc_ids,
        "raw_seq": raw_seq,    # (6, 7)
        "rel_node": node_rel,  # (6, 14)
        "rel_edge": edge,      # (6, 6, 5)
    }


def generate_task_dataset(
    task: str,
    n_train: int = 640,
    n_val: int = 160,
    n_ood: int = 320,
    data_seed: int = 202612,
) -> Dict[str, Dict[str, torch.Tensor]]:
    """Generate deterministic train (ID), val (ID), OOD test, and OOD twin-gauge splits."""
    rng_py = random.Random(data_seed)
    rng_np = np.random.default_rng(data_seed)

    def _build_split(n_samples: int, ood: bool, with_twin: bool, split_offset: int) -> Dict[str, torch.Tensor]:
        disc_list, raw_list, node_list, edge_list, y_list = [], [], [], [], []
        disc2_list, raw2_list, node2_list, edge2_list = [], [], [], []

        for idx in range(n_samples):
            cls = idx % 4
            if task == "E1":
                pool = E1_POOLS[cls]
                # Disjoint table pools between train/val and OOD test where available
                if len(pool) >= 40:
                    half = (len(pool) * 3) // 4
                    sub = pool[half:] if ood else pool[:half]
                else:
                    sub = pool
                obj = sub[(idx + split_offset) % len(sub)]
                v1 = render_e1_instance(obj, rng_py, ood=ood)
                v2 = render_e1_instance(obj, rng_py, ood=ood) if with_twin else None
            elif task == "E2":
                obj = sample_e2_canonical(cls, rng_np)
                v1 = render_e2_instance(obj, rng_np, ood=ood)
                v2 = render_e2_instance(obj, rng_np, ood=ood) if with_twin else None
            elif task == "E3":
                edges, z_c = sample_e3_canonical(cls, rng_py)
                v1 = render_e3_instance(edges, z_c, rng_py, ood=ood)
                v2 = render_e3_instance(edges, z_c, rng_py, ood=ood) if with_twin else None
            else:
                raise ValueError("UNKNOWN_TASK:" + task)

            disc_list.append(v1["disc_ids"])
            raw_list.append(v1["raw_seq"])
            node_list.append(v1["rel_node"])
            edge_list.append(v1["rel_edge"])
            y_list.append(cls)

            if with_twin and v2 is not None:
                disc2_list.append(v2["disc_ids"])
                raw2_list.append(v2["raw_seq"])
                node2_list.append(v2["rel_node"])
                edge2_list.append(v2["rel_edge"])

        out: Dict[str, torch.Tensor] = {
            "disc_ids": torch.tensor(disc_list, dtype=torch.long),
            "raw_seq": torch.tensor(np.stack(raw_list, axis=0), dtype=torch.float32),
            "rel_node": torch.tensor(np.stack(node_list, axis=0), dtype=torch.float32),
            "rel_edge": torch.tensor(np.stack(edge_list, axis=0), dtype=torch.float32),
            "y": torch.tensor(y_list, dtype=torch.long),
        }
        if with_twin:
            out["disc_ids_2"] = torch.tensor(disc2_list, dtype=torch.long)
            out["raw_seq_2"] = torch.tensor(np.stack(raw2_list, axis=0), dtype=torch.float32)
            out["rel_node_2"] = torch.tensor(np.stack(node2_list, axis=0), dtype=torch.float32)
            out["rel_edge_2"] = torch.tensor(np.stack(edge2_list, axis=0), dtype=torch.float32)
        return out

    return {
        "train": _build_split(n_train, ood=False, with_twin=True, split_offset=0),
        "val_id": _build_split(n_val, ood=False, with_twin=False, split_offset=17),
        "test_ood": _build_split(n_ood, ood=True, with_twin=True, split_offset=53),
    }


# =============================================================================
# 3. Matched-Parameter Architectures: B0, B1, T1 (SiliSphere), T2 (Continuum-SiliSphere)
# =============================================================================

class EuclideanBlock(nn.Module):
    def __init__(self, d_model: int = 64, n_heads: int = 4, d_ff: int = 192) -> None:
        super().__init__()
        self.d_model = d_model
        self.n_heads = n_heads
        self.d_head = d_model // n_heads
        self.ln1 = nn.LayerNorm(d_model)
        self.qkv = nn.Linear(d_model, 3 * d_model)
        self.proj = nn.Linear(d_model, d_model)
        self.ln2 = nn.LayerNorm(d_model)
        self.ff1 = nn.Linear(d_model, d_ff)
        self.ff2 = nn.Linear(d_ff, d_model)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        bsz, seq, d = x.shape
        h = self.ln1(x)
        qkv = self.qkv(h).reshape(bsz, seq, 3, self.n_heads, self.d_head)
        q, k, v = qkv[:, :, 0].transpose(1, 2), qkv[:, :, 1].transpose(1, 2), qkv[:, :, 2].transpose(1, 2)
        scores = (q @ k.transpose(-1, -2)) / math.sqrt(float(self.d_head))
        attn = F.softmax(scores, dim=-1)
        out = (attn @ v).transpose(1, 2).reshape(bsz, seq, d)
        x = x + self.proj(out)
        x = x + self.ff2(F.gelu(self.ff1(self.ln2(x))))
        return x


class B0DiscreteTokenTransformer(nn.Module):
    """Baseline B0: standard discrete character/digit-tokenized Transformer."""

    def __init__(self, d_model: int = 64, n_layers: int = 2, n_heads: int = 4, d_ff: int = 192) -> None:
        super().__init__()
        self.tok_emb = nn.Embedding(VOCAB_SIZE, d_model)
        self.pos_emb = nn.Parameter(torch.randn(1, MAX_TOK_LEN, d_model) * 0.02)
        self.blocks = nn.ModuleList([EuclideanBlock(d_model, n_heads, d_ff) for _ in range(n_layers)])
        self.ln_f = nn.LayerNorm(d_model)
        self.head = nn.Linear(d_model, 4)

    def forward_features(self, batch: Dict[str, torch.Tensor], twin: bool = False) -> Tuple[torch.Tensor, torch.Tensor]:
        ids = batch["disc_ids_2"] if twin else batch["disc_ids"]
        x = self.tok_emb(ids) + self.pos_emb[:, : ids.shape[1], :]
        for blk in self.blocks:
            x = blk(x)
        z = self.ln_f(x.mean(dim=1))
        return self.head(z), z


class B1EuclideanContinuousTransformer(nn.Module):
    """Baseline B1: continuous float input, standard unconstrained Euclidean Transformer."""

    def __init__(
        self,
        raw_dim: int,
        seq_len: int,
        d_model: int = 64,
        n_layers: int = 2,
        n_heads: int = 4,
        d_ff: int = 208,
    ) -> None:
        super().__init__()
        self.in_proj = nn.Linear(raw_dim, d_model)
        self.pos_emb = nn.Parameter(torch.randn(1, seq_len, d_model) * 0.02)
        self.blocks = nn.ModuleList([EuclideanBlock(d_model, n_heads, d_ff) for _ in range(n_layers)])
        self.ln_f = nn.LayerNorm(d_model)
        self.head = nn.Linear(d_model, 4)

    def forward_features(self, batch: Dict[str, torch.Tensor], twin: bool = False) -> Tuple[torch.Tensor, torch.Tensor]:
        raw = batch["raw_seq_2"] if twin else batch["raw_seq"]
        x = self.in_proj(raw) + self.pos_emb[:, : raw.shape[1], :]
        for blk in self.blocks:
            x = blk(x)
        z = self.ln_f(x.mean(dim=1))
        return self.head(z), z


class SiliSphereBlock(nn.Module):
    """Ground-up SiliSphere-Core block on unit hypersphere S^{d-1}.

    Combines:
      - Spherical cosine attention (with optional Continuum relational edge bias/values),
      - Skew-symmetric CayleyWoodburyR4 orthogonal norm-preserving transport,
      - Exact Had_64 isotropic mixing + spherical SwiGLU residual update.
    """

    def __init__(
        self,
        d_model: int = 64,
        n_heads: int = 4,
        d_ff: int = 160,
        edge_dim: int = 0,
        rank: int = 4,
    ) -> None:
        super().__init__()
        self.d_model = d_model
        self.n_heads = n_heads
        self.d_head = d_model // n_heads
        self.edge_dim = edge_dim
        self.qkv = nn.Linear(d_model, 3 * d_model, bias=False)
        self.proj = nn.Linear(d_model, d_model, bias=False)
        self.cayley = CayleyWoodburyR4(d_model=d_model, rank=rank, alpha=0.5)
        self.ff_gate = nn.Linear(d_model, d_ff, bias=False)
        self.ff_up = nn.Linear(d_model, d_ff, bias=False)
        self.ff_down = nn.Linear(d_ff, d_model, bias=False)
        self.alpha_attn = nn.Parameter(torch.tensor(0.35))
        self.alpha_mlp = nn.Parameter(torch.tensor(0.35))
        self.logit_scale = nn.Parameter(torch.tensor(4.0))
        if edge_dim > 0:
            self.edge_bias = nn.Linear(edge_dim, n_heads)
            self.edge_val = nn.Linear(edge_dim, d_model, bias=False)
        else:
            self.edge_bias = None
            self.edge_val = None
        self.register_buffer("had_mat", make_hadamard_matrix(d_model))

    def _had(self, x: torch.Tensor) -> torch.Tensor:
        return x @ self.had_mat

    def forward(self, x: torch.Tensor, edge: torch.Tensor | None = None) -> torch.Tensor:
        bsz, seq, d = x.shape
        # Orthogonal Had_64 isotropic mixing before projections
        xh = self._had(x)
        qkv = self.qkv(xh).reshape(bsz, seq, 3, self.n_heads, self.d_head)
        q = safe_unit_norm(qkv[:, :, 0].transpose(1, 2), dim=-1)
        k = safe_unit_norm(qkv[:, :, 1].transpose(1, 2), dim=-1)
        v = safe_unit_norm(qkv[:, :, 2].transpose(1, 2), dim=-1)
        scale = torch.clamp(self.logit_scale, 1.0, 12.0)
        scores = scale * (q @ k.transpose(-1, -2))
        if self.edge_bias is not None and edge is not None:
            # (B, L, L, H) -> (B, H, L, L)
            scores = scores + self.edge_bias(edge).permute(0, 3, 1, 2)
        attn = F.softmax(scores, dim=-1)
        out = (attn @ v).transpose(1, 2).reshape(bsz, seq, d)
        if self.edge_val is not None and edge is not None:
            # Aggregate relational edge value messages weighted by mean attention
            attn_mean = attn.mean(dim=1)  # (B, L, L)
            e_msg = torch.einsum("bij,bije->bie", attn_mean, edge)
            out = out + self.edge_val(e_msg)
        attn_delta = safe_unit_norm(self._had(self.proj(out)), dim=-1)
        x = safe_unit_norm(x + torch.tanh(self.alpha_attn) * attn_delta, dim=-1)
        # Norm-preserving Cayley-Woodbury orthogonal transport on S^{d-1}
        x = safe_unit_norm(self.cayley(x), dim=-1)
        # Spherical SwiGLU FFN with Had_64 isotropic mixing
        xh2 = self._had(x)
        ff = self.ff_down(F.silu(self.ff_gate(xh2)) * self.ff_up(xh2))
        x = safe_unit_norm(x + torch.tanh(self.alpha_mlp) * safe_unit_norm(self._had(ff), dim=-1), dim=-1)
        return x


class T1SiliSphereCore(nn.Module):
    """Treatment T1: Ground-up SiliSphere-Core on raw continuous inputs (no Continuum lift)."""

    def __init__(
        self,
        raw_dim: int,
        seq_len: int,
        d_model: int = 64,
        n_layers: int = 2,
        n_heads: int = 4,
        d_ff: int = 160,
    ) -> None:
        super().__init__()
        self.in_proj = nn.Linear(raw_dim, d_model)
        self.pos_emb = nn.Parameter(torch.randn(1, seq_len, d_model) * 0.1)
        self.blocks = nn.ModuleList([SiliSphereBlock(d_model, n_heads, d_ff, edge_dim=0) for _ in range(n_layers)])
        self.cls_weight = nn.Parameter(torch.randn(4, d_model))
        self.cls_scale = nn.Parameter(torch.tensor(6.0))
        self.register_buffer("had_mat", make_hadamard_matrix(d_model))

    def forward_features(self, batch: Dict[str, torch.Tensor], twin: bool = False) -> Tuple[torch.Tensor, torch.Tensor]:
        raw = batch["raw_seq_2"] if twin else batch["raw_seq"]
        x = safe_unit_norm((self.in_proj(raw) + self.pos_emb[:, : raw.shape[1], :]) @ self.had_mat, dim=-1)
        for blk in self.blocks:
            x = blk(x, edge=None)
        z = safe_unit_norm(x.mean(dim=1), dim=-1)
        w = safe_unit_norm(self.cls_weight, dim=-1)
        logits = torch.clamp(self.cls_scale, 1.0, 20.0) * (z @ w.transpose(0, 1))
        return logits, z


class T2ContinuumSiliSphere(nn.Module):
    """Treatment T2: SiliSphere-Core + Foundation-0/continuum relational/spectral lift.

    Zero positional embeddings (100% permutation-invariant on relational lifts).
    """

    def __init__(
        self,
        node_dim: int,
        edge_dim: int,
        d_model: int = 64,
        n_layers: int = 2,
        n_heads: int = 4,
        d_ff: int = 160,
    ) -> None:
        super().__init__()
        self.in_proj = nn.Linear(node_dim, d_model)
        self.blocks = nn.ModuleList(
            [SiliSphereBlock(d_model, n_heads, d_ff, edge_dim=edge_dim) for _ in range(n_layers)]
        )
        self.cls_weight = nn.Parameter(torch.randn(4, d_model))
        self.cls_scale = nn.Parameter(torch.tensor(6.0))
        self.register_buffer("had_mat", make_hadamard_matrix(d_model))

    def forward_features(self, batch: Dict[str, torch.Tensor], twin: bool = False) -> Tuple[torch.Tensor, torch.Tensor]:
        node = batch["rel_node_2"] if twin else batch["rel_node"]
        edge = batch["rel_edge_2"] if twin else batch["rel_edge"]
        x = safe_unit_norm(self.in_proj(node) @ self.had_mat, dim=-1)
        for blk in self.blocks:
            x = blk(x, edge=edge)
        z = safe_unit_norm(x.mean(dim=1), dim=-1)
        w = safe_unit_norm(self.cls_weight, dim=-1)
        logits = torch.clamp(self.cls_scale, 1.0, 20.0) * (z @ w.transpose(0, 1))
        return logits, z


# =============================================================================
# 4. Isotropy / Non-Collapse Telemetry (holosphere#23 + EpiJEPA) & Evaluation
# =============================================================================

def compute_isotropy_metrics(z: torch.Tensor) -> Dict[str, float]:
    """Compute effective spectral rank r_eff, mean pairwise |cos|, and logdet isotropy."""
    zf = z.detach().float()
    zn = safe_unit_norm(zf, dim=-1, eps=1e-8)
    n, d = zn.shape
    gram_d = (zn.transpose(0, 1) @ zn) / float(max(n, 1))
    eigvals = torch.linalg.eigvalsh(gram_d).clamp(min=0.0)
    total = float(eigvals.sum().item())
    if total <= 1e-12:
        r_eff = 1.0
    else:
        p = (eigvals / total).clamp(min=1e-12)
        entropy = float(-(p * torch.log(p)).sum().item())
        r_eff = float(math.exp(entropy))
    cos_mat = zn @ zn.transpose(0, 1)
    mask = ~torch.eye(n, dtype=torch.bool, device=zn.device)
    mean_abs_cos = float(cos_mat[mask].abs().mean().item()) if n > 1 else 1.0
    # EpiJEPA log2 det(I + d * cov) / d
    eye_d = torch.eye(d, device=zn.device, dtype=torch.float32)
    _, logabsdet = torch.linalg.slogdet(eye_d + float(d) * gram_d)
    logdet_iso = float(logabsdet.item() / (math.log(2.0) * float(d)))
    collapse_detected = bool((r_eff < 1.5) or (mean_abs_cos > 0.98))
    return {
        "r_eff": round(r_eff, 6),
        "mean_abs_cos": round(mean_abs_cos, 6),
        "logdet_iso": round(logdet_iso, 6),
        "collapse_detected": collapse_detected,
    }


def isotropy_regularizer(z: torch.Tensor) -> torch.Tensor:
    """Anti-collapse covariance isotropy penalty on S^{d-1}."""
    zn = safe_unit_norm(z, dim=-1, eps=1e-6)
    n, d = zn.shape
    cov = (zn.transpose(0, 1) @ zn) / float(max(n, 1))
    target = torch.eye(d, device=zn.device, dtype=zn.dtype) / float(d)
    return ((cov - target) ** 2).sum()


def measure_cayley_and_sphere_drift(model: nn.Module, split: Dict[str, torch.Tensor]) -> Dict[str, float]:
    """Verify exact S^{d-1} unit-sphere norm & CayleyWoodburyR4 orthogonal conservation."""
    model.eval()
    with torch.no_grad():
        _, z = model.forward_features(split, twin=False)
        z_norms = torch.linalg.norm(z, dim=-1)
        sphere_drift = float((z_norms - 1.0).abs().max().item())
        max_cayley_drift = 0.0
        for mod in model.modules():
            if isinstance(mod, CayleyWoodburyR4):
                x_probe = safe_unit_norm(torch.randn(32, mod.d_model), dim=-1)
                y_probe = mod(x_probe)
                d_val = float((torch.linalg.norm(y_probe, dim=-1) - torch.linalg.norm(x_probe, dim=-1)).abs().max().item())
                if d_val > max_cayley_drift:
                    max_cayley_drift = d_val
    return {
        "max_sphere_norm_drift": sphere_drift,
        "max_cayley_norm_drift": max_cayley_drift,
    }


def train_and_eval_model(
    model_name: str,
    model: nn.Module,
    dataset: Dict[str, Dict[str, torch.Tensor]],
    seed: int,
    epochs: int = 28,
    batch_size: int = 64,
    lr: float = 2.5e-3,
    use_orbit_iso_reg: bool = False,
) -> Dict[str, object]:
    set_all_seeds(seed)
    optimizer = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=1e-4)
    scheduler = torch.optim.lr_scheduler.CosineAnnealingLR(optimizer, T_max=epochs)
    train_s = dataset["train"]
    n_train = int(train_s["y"].shape[0])

    model.train()
    for _ep in range(epochs):
        perm = torch.randperm(n_train)
        for start in range(0, n_train, batch_size):
            idx = perm[start : start + batch_size]
            sub = {k: v[idx] for k, v in train_s.items()}
            optimizer.zero_grad(set_to_none=True)
            logits1, z1 = model.forward_features(sub, twin=False)
            loss = F.cross_entropy(logits1, sub["y"])
            if use_orbit_iso_reg:
                # Strictly IN-DOMAIN twin gauges ONLY (zero OOD leakage!)
                logits2, z2 = model.forward_features(sub, twin=True)
                p1 = F.softmax(logits1, dim=-1)
                p2 = F.softmax(logits2, dim=-1)
                orbit_loss = ((p1 - p2) ** 2).mean() + (1.0 - (z1 * z2).sum(dim=-1)).mean()
                iso_loss = isotropy_regularizer(z1)
                loss = loss + 0.5 * orbit_loss + 0.15 * iso_loss
            loss.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(), 2.0)
            optimizer.step()
        scheduler.step()

    model.eval()
    with torch.no_grad():
        val_s = dataset["val_id"]
        val_logits, _ = model.forward_features(val_s, twin=False)
        val_acc = float((val_logits.argmax(dim=-1) == val_s["y"]).float().mean().item())

        ood_s = dataset["test_ood"]
        ood_logits1, ood_z1 = model.forward_features(ood_s, twin=False)
        ood_logits2, ood_z2 = model.forward_features(ood_s, twin=True)
        ood_acc = float((ood_logits1.argmax(dim=-1) == ood_s["y"]).float().mean().item())

        p1 = F.softmax(ood_logits1, dim=-1)
        p2 = F.softmax(ood_logits2, dim=-1)
        orbit_drift_tv = float((0.5 * (p1 - p2).abs().sum(dim=-1)).mean().item())
        pred_flip_rate = float((ood_logits1.argmax(dim=-1) != ood_logits2.argmax(dim=-1)).float().mean().item())
        rep_cos = (safe_unit_norm(ood_z1, dim=-1) * safe_unit_norm(ood_z2, dim=-1)).sum(dim=-1)
        rep_orbit_drift = float((1.0 - rep_cos).clamp(min=0.0).mean().item())

        # E4a Matched Null Control: deterministic label-permuted null on exact same OOD inputs
        null_rng = torch.Generator().manual_seed(seed + 9999)
        y_null = ood_s["y"][torch.randperm(ood_s["y"].shape[0], generator=null_rng)]
        null_acc = float((ood_logits1.argmax(dim=-1) == y_null).float().mean().item())

        # E4b Isotropy & Non-Collapse Telemetry
        iso = compute_isotropy_metrics(ood_z1)
        # Adversarial constant-vector collapse check
        const_z = torch.ones_like(ood_z1) / math.sqrt(float(ood_z1.shape[-1]))
        collapse_ctrl = compute_isotropy_metrics(const_z)

        geom_drift = (
            measure_cayley_and_sphere_drift(model, ood_s)
            if model_name in ("T1", "T2")
            else {"max_sphere_norm_drift": 0.0, "max_cayley_norm_drift": 0.0}
        )

    n_params = sum(int(p.numel()) for p in model.parameters() if p.requires_grad)
    return {
        "params": n_params,
        "val_id_acc": round(val_acc, 6),
        "ood_acc": round(ood_acc, 6),
        "orbit_drift_tv": round(orbit_drift_tv, 6),
        "pred_flip_rate": round(pred_flip_rate, 6),
        "rep_orbit_drift": round(rep_orbit_drift, 6),
        "e4a_null_acc": round(null_acc, 6),
        "e4b_isotropy": iso,
        "e4b_collapse_ctrl": collapse_ctrl,
        "sphere_norm_drift": geom_drift["max_sphere_norm_drift"],
        "cayley_norm_drift": geom_drift["max_cayley_norm_drift"],
    }


def build_model_for_task(model_name: str, task_ds: Dict[str, Dict[str, torch.Tensor]]) -> nn.Module:
    tr = task_ds["train"]
    seq_len = int(tr["raw_seq"].shape[1])
    raw_dim = int(tr["raw_seq"].shape[2])
    node_dim = int(tr["rel_node"].shape[2])
    edge_dim = int(tr["rel_edge"].shape[3])

    if model_name == "B0":
        return B0DiscreteTokenTransformer(d_model=64, n_layers=2, n_heads=4, d_ff=192)
    if model_name == "B1":
        return B1EuclideanContinuousTransformer(raw_dim=raw_dim, seq_len=seq_len, d_model=64, n_layers=2, n_heads=4, d_ff=208)
    if model_name == "T1":
        return T1SiliSphereCore(raw_dim=raw_dim, seq_len=seq_len, d_model=64, n_layers=2, n_heads=4, d_ff=176)
    if model_name == "T2":
        return T2ContinuumSiliSphere(node_dim=node_dim, edge_dim=edge_dim, d_model=64, n_layers=2, n_heads=4, d_ff=168)
    raise ValueError("UNKNOWN_MODEL:" + model_name)


def run_poc(seeds: Tuple[int, ...] = (101, 202, 303)) -> Dict[str, object]:
    torch.set_num_threads(4)
    t0 = time.monotonic()
    tasks = ("E1", "E2", "E3")
    models = ("B0", "B1", "T1", "T2")
    per_task: Dict[str, Dict[str, object]] = {}

    for task_idx, task in enumerate(tasks):
        ds = generate_task_dataset(task, n_train=640, n_val=160, n_ood=320, data_seed=202612 + task_idx * 100)
        task_out: Dict[str, object] = {}
        for mname in models:
            seed_runs = []
            for seed in seeds:
                set_all_seeds(seed)
                model = build_model_for_task(mname, ds)
                res = train_and_eval_model(
                    mname,
                    model,
                    ds,
                    seed=seed,
                    epochs=28,
                    batch_size=64,
                    lr=2.5e-3,
                    use_orbit_iso_reg=(mname == "T2"),
                )
                seed_runs.append({"seed": seed, **res})
            agg = {
                "params": seed_runs[0]["params"],
                "val_id_acc_mean": round(float(np.mean([r["val_id_acc"] for r in seed_runs])), 6),
                "ood_acc_mean": round(float(np.mean([r["ood_acc"] for r in seed_runs])), 6),
                "ood_acc_std": round(float(np.std([r["ood_acc"] for r in seed_runs])), 6),
                "orbit_drift_tv_mean": round(float(np.mean([r["orbit_drift_tv"] for r in seed_runs])), 6),
                "pred_flip_rate_mean": round(float(np.mean([r["pred_flip_rate"] for r in seed_runs])), 6),
                "rep_orbit_drift_mean": round(float(np.mean([r["rep_orbit_drift"] for r in seed_runs])), 6),
                "e4a_null_acc_mean": round(float(np.mean([r["e4a_null_acc"] for r in seed_runs])), 6),
                "e4b_r_eff_mean": round(float(np.mean([r["e4b_isotropy"]["r_eff"] for r in seed_runs])), 6),
                "e4b_mean_abs_cos_mean": round(float(np.mean([r["e4b_isotropy"]["mean_abs_cos"] for r in seed_runs])), 6),
                "e4b_logdet_iso_mean": round(float(np.mean([r["e4b_isotropy"]["logdet_iso"] for r in seed_runs])), 6),
                "e4b_collapse_ctrl_detected_all": all(bool(r["e4b_collapse_ctrl"]["collapse_detected"]) for r in seed_runs),
                "e4b_collapse_ctrl_max_r_eff": max(float(r["e4b_collapse_ctrl"]["r_eff"]) for r in seed_runs),
                "max_sphere_norm_drift": max(float(r["sphere_norm_drift"]) for r in seed_runs),
                "max_cayley_norm_drift": max(float(r["cayley_norm_drift"]) for r in seed_runs),
                "seed_runs": seed_runs,
            }
            task_out[mname] = agg
        per_task[task] = task_out

    elapsed = round(time.monotonic() - t0, 3)

    # Overall summary across E1, E2, E3
    summary: Dict[str, Dict[str, float]] = {}
    all_params: List[int] = []
    for mname in models:
        ood_vals = [float(per_task[t][mname]["ood_acc_mean"]) for t in tasks]
        id_vals = [float(per_task[t][mname]["val_id_acc_mean"]) for t in tasks]
        drift_vals = [float(per_task[t][mname]["orbit_drift_tv_mean"]) for t in tasks]
        flip_vals = [float(per_task[t][mname]["pred_flip_rate_mean"]) for t in tasks]
        null_vals = [float(per_task[t][mname]["e4a_null_acc_mean"]) for t in tasks]
        reff_vals = [float(per_task[t][mname]["e4b_r_eff_mean"]) for t in tasks]
        cos_vals = [float(per_task[t][mname]["e4b_mean_abs_cos_mean"]) for t in tasks]
        p_vals = [int(per_task[t][mname]["params"]) for t in tasks]
        all_params.extend(p_vals)
        summary[mname] = {
            "params_min": min(p_vals),
            "params_max": max(p_vals),
            "val_id_acc_mean": round(float(np.mean(id_vals)), 6),
            "ood_acc_mean": round(float(np.mean(ood_vals)), 6),
            "ood_acc_min_task": round(float(min(ood_vals)), 6),
            "orbit_drift_tv_mean": round(float(np.mean(drift_vals)), 6),
            "pred_flip_rate_mean": round(float(np.mean(flip_vals)), 6),
            "e4a_null_acc_max_task": round(float(max(null_vals)), 6),
            "e4b_r_eff_min_task": round(float(min(reff_vals)), 6),
            "e4b_mean_abs_cos_max_task": round(float(max(cos_vals)), 6),
            "max_sphere_norm_drift": max(float(per_task[t][mname]["max_sphere_norm_drift"]) for t in tasks),
            "max_cayley_norm_drift": max(float(per_task[t][mname]["max_cayley_norm_drift"]) for t in tasks),
        }

    param_ratio = round(float(max(all_params)) / float(min(all_params)), 6)
    return {
        "schema": "continuum_silisphere_poc_results.v1",
        "experiment_id": "EXP-CONTSPH-V1",
        "compute_mode": "CPU_ONLY",
        "cloud_spend_usd": 0,
        "legacy_models_used": [],
        "b2_frontier_llm_status": "DEFERRED_STAGE2_HOST_RAM_LT_12GIB_K06",
        "seeds": list(seeds),
        "wall_seconds": elapsed,
        "param_ratio_max_over_min": param_ratio,
        "summary_by_model": summary,
        "per_task": per_task,
    }


def main() -> int:
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    res = run_poc(seeds=(101, 202, 303))
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "poc_results.json")
    raw = json.dumps(res, indent=2, sort_keys=True, allow_nan=False) + "\n"
    tmp_path = out_path + ".tmp." + str(os.getpid())
    fd = os.open(tmp_path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o644)
    try:
        os.write(fd, raw.encode("utf-8"))
    finally:
        os.close(fd)
    os.replace(tmp_path, out_path)
    sha = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    sys.stdout.write(json.dumps({
        "status": "OK",
        "poc_results_sha256": sha,
        "wall_seconds": res["wall_seconds"],
        "param_ratio_max_over_min": res["param_ratio_max_over_min"],
        "summary_by_model": res["summary_by_model"],
    }, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
