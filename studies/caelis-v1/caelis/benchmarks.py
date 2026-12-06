# SPDX-License-Identifier: Apache-2.0
"""Exact-oracle extranumeric relational benchmarks (E1, E2, E3, E4) and baselines.

Provides deterministic, zero-leakage datasets and matched-parameter baselines
(B0 discrete-token Transformer, B1 Euclidean continuous Transformer) alongside
Caelis-v1, plus exact SO(d)+scale orbit drift and isotropy telemetry.
"""

from __future__ import annotations

import math
import random
from typing import Any

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from .configuration_caelis import CaelisConfig
from .modeling_caelis import (
    CaelisModel,
    lift_vector_set_to_relational,
    safe_unit_norm,
)

DISCRETE_ALPHABET = "0123456789ABCDEF.-+e|:;, "
CHAR_TO_ID = {ch: idx + 1 for idx, ch in enumerate(DISCRETE_ALPHABET)}
VOCAB_SIZE = len(DISCRETE_ALPHABET) + 2  # 0=PAD, last=UNK
MAX_TOK_LEN = 96


def set_all_seeds(seed: int) -> None:
    random.seed(seed)
    np.random.seed(seed)
    torch.manual_seed(seed)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(seed)


def tokenize_discrete(text: str, max_len: int = MAX_TOK_LEN) -> list[int]:
    unk = VOCAB_SIZE - 1
    ids = [CHAR_TO_ID.get(ch, unk) for ch in text[:max_len]]
    if len(ids) < max_len:
        ids.extend([0] * (max_len - len(ids)))
    return ids


def _int_to_base_str(n: int, base: int, width: int = 4) -> str:
    digits = "0123456789ABCDEF"
    if n == 0:
        return "0".rjust(width, "0")
    out: list[str] = []
    v = int(n)
    while v > 0:
        out.append(digits[v % base])
        v //= base
    return "".join(reversed(out)).rjust(width, "0")


def magma_classify_exact(tbl: tuple[tuple[int, ...], ...]) -> int:
    """Exact algebraic classifier for order-4 magmas (4 classes).

    0 = Commutative + Associative
    1 = Commutative + Non-Associative
    2 = Non-Commutative + Associative
    3 = Non-Commutative + Non-Associative
    """
    n = len(tbl)
    comm = all(tbl[i][j] == tbl[j][i] for i in range(n) for j in range(n))
    assoc = all(
        tbl[tbl[i][j]][k] == tbl[i][tbl[j][k]]
        for i in range(n)
        for j in range(n)
        for k in range(n)
    )
    if comm and assoc:
        return 0
    if comm and not assoc:
        return 1
    if (not comm) and assoc:
        return 2
    return 3


def signed_graph_classify_exact(n: int, edges: tuple[tuple[int, int, int], ...]) -> int:
    """Exact topological / Harary signed-balance classifier for connected signed graphs.

    0 = Tree (beta_1 = 0)
    1 = Unicyclic Balanced (beta_1 = 1, all cycles positive)
    2 = Unicyclic Frustrated (beta_1 = 1, negative cycle)
    3 = Multicyclic (beta_1 >= 2)
    """
    m = len(edges)
    beta1 = m - n + 1
    if beta1 <= 0:
        return 0
    if beta1 >= 2:
        return 3
    adj: list[list[tuple[int, int]]] = [[] for _ in range(n)]
    for u, v, sgn in edges:
        adj[u].append((v, sgn))
        adj[v].append((u, sgn))
    spin: dict[int, int] = {0: 1}
    stack = [0]
    balanced = True
    while stack and balanced:
        cur = stack.pop()
        for nxt, sgn in adj[cur]:
            expected = spin[cur] * sgn
            if nxt not in spin:
                spin[nxt] = expected
                stack.append(nxt)
            elif spin[nxt] != expected:
                balanced = False
                break
    return 1 if balanced else 2


def _build_e1_canonical_pools() -> dict[int, list[tuple[tuple[int, ...], ...]]]:
    """Generate deterministic pools of distinct order-4 Cayley tables per class."""
    rng = random.Random(202601)
    pools: dict[int, list[tuple[tuple[int, ...], ...]]] = {0: [], 1: [], 2: [], 3: []}
    seen: set[tuple[tuple[int, ...], ...]] = set()

    ca_seeds = [
        ((0, 1, 2, 3), (1, 2, 3, 0), (2, 3, 0, 1), (3, 0, 1, 2)),
        ((0, 1, 2, 3), (1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)),
        ((0, 0, 0, 0), (0, 1, 1, 1), (0, 1, 2, 2), (0, 1, 2, 3)),
        ((0, 1, 2, 3), (1, 1, 2, 3), (2, 2, 2, 3), (3, 3, 3, 3)),
        ((0, 0, 0, 0), (0, 1, 0, 1), (0, 0, 2, 2), (0, 1, 2, 3)),
        ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2)),
        ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 2, 3), (0, 0, 3, 2)),
        ((0, 0, 0, 0), (0, 1, 1, 0), (0, 1, 1, 0), (0, 0, 0, 0)),
        ((0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 0, 2), (0, 1, 2, 3)),
        ((0, 0, 0, 0), (0, 1, 0, 0), (0, 0, 2, 0), (0, 0, 0, 3)),
        ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)),
        ((0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 2, 2), (0, 1, 2, 2)),
    ]
    nca_seeds = [
        ((0, 0, 0, 0), (1, 1, 1, 1), (2, 2, 2, 2), (3, 3, 3, 3)),
        ((0, 1, 2, 3), (0, 1, 2, 3), (0, 1, 2, 3), (0, 1, 2, 3)),
        ((0, 1, 0, 1), (0, 1, 0, 1), (2, 3, 2, 3), (2, 3, 2, 3)),
        ((0, 0, 2, 2), (1, 1, 3, 3), (0, 0, 2, 2), (1, 1, 3, 3)),
        ((0, 0, 0, 0), (0, 1, 1, 1), (0, 2, 2, 2), (0, 3, 3, 3)),
        ((0, 0, 0, 0), (0, 1, 2, 3), (0, 1, 2, 3), (0, 1, 2, 3)),
        ((0, 1, 2, 3), (1, 1, 1, 1), (2, 2, 2, 2), (3, 3, 3, 3)),
        ((0, 1, 2, 3), (1, 1, 2, 3), (2, 1, 2, 3), (3, 1, 2, 3)),
        ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 2, 2), (0, 0, 3, 3)),
        ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 2, 3), (0, 0, 2, 3)),
        ((0, 0, 0, 0), (0, 1, 1, 0), (0, 2, 2, 0), (0, 0, 0, 0)),
        ((0, 0, 0, 0), (0, 1, 2, 0), (0, 1, 2, 0), (0, 0, 0, 0)),
    ]

    perms: list[tuple[int, ...]] = []

    def _gen_perms(arr: list[int], idx: int) -> None:
        if idx == len(arr):
            perms.append(tuple(arr))
            return
        for i in range(idx, len(arr)):
            arr[idx], arr[i] = arr[i], arr[idx]
            _gen_perms(arr, idx + 1)
            arr[idx], arr[i] = arr[i], arr[idx]

    _gen_perms([0, 1, 2, 3], 0)

    def _conjugate(tbl: tuple[tuple[int, ...], ...], p: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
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
    tbl: tuple[tuple[int, ...], ...],
    rng: random.Random,
    ood: bool,
) -> dict[str, Any]:
    """Render an order-4 magma under train gauge ({2,10}) or held-out OOD gauge ({3,7,13})."""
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
    parts = [f"{a.lstrip('0') or '0'}:{b.lstrip('0') or '0'}={c.lstrip('0') or '0'}" for (a, b, c) in triples_str]
    disc_str = "|".join(parts)
    disc_ids = tokenize_discrete(disc_str, MAX_TOK_LEN)

    raw_num = (np.array(triples_num, dtype=np.float32) - 55.0) / 26.0

    # Generic symbol-equality relational lift (zero radix/value/label info)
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
    self_match = np.zeros((16, 3), dtype=np.float32)
    for t in range(16):
        a, b, c = triples_str[t]
        self_match[t, 0] = 1.0 if a == b else 0.0
        self_match[t, 1] = 1.0 if a == c else 0.0
        self_match[t, 2] = 1.0 if b == c else 0.0
    node_rel = np.concatenate((edge.mean(axis=1), self_match), axis=1)  # (16, 12)
    return {
        "disc_ids": disc_ids,
        "disc_str": disc_str,
        "raw_seq": raw_num,
        "rel_node": node_rel,
        "rel_edge": edge,
    }


def random_orthogonal(dim: int, rng: np.random.Generator, special: bool = True) -> np.ndarray:
    """Sample a Haar-random matrix Q in SO(dim) (or O(dim) if special=False)."""
    m = rng.standard_normal((dim, dim))
    q, r = np.linalg.qr(m)
    signs = np.sign(np.diag(r))
    signs[signs == 0] = 1.0
    q = q * signs
    if special and np.linalg.det(q) < 0:
        q[:, 0] *= -1.0
    return q.astype(np.float64)


def sample_e2_canonical(cls: int, rng: np.random.Generator) -> np.ndarray:
    """Sample 6 canonical 4D points from geometric invariant class 0..3."""
    if cls == 0:
        th1 = float(rng.uniform(0.2, 1.3))
        th2 = float(rng.uniform(0.2, 1.3))
        pts = np.array(
            [
                [math.cos(th1), math.sin(th1), 0.0, 0.0],
                [-math.sin(th1), math.cos(th1), 0.0, 0.0],
                [0.0, 0.0, math.cos(th2), math.sin(th2)],
                [0.0, 0.0, -math.sin(th2), math.cos(th2)],
                [math.cos(th1) * 0.6, math.sin(th1) * 0.6, math.cos(th2) * 0.8, math.sin(th2) * 0.8],
                [-math.sin(th1) * 0.8, math.cos(th1) * 0.8, -math.sin(th2) * 0.6, math.cos(th2) * 0.6],
            ],
            dtype=np.float64,
        )
        return pts / np.linalg.norm(pts, axis=1, keepdims=True)
    if cls == 1:
        alpha = float(rng.uniform(1.22, 1.55))
        dirs = rng.standard_normal((6, 4))
        dirs[0] = np.array([1.0, 0.2, 0.0, 0.0])
        dirs[1] = np.array([0.0, 1.0, 0.2, 0.0])
        dirs[2] = np.array([0.0, 0.0, 1.0, 0.2])
        dirs[3] = np.array([0.2, 0.0, 0.0, 1.0])
        dirs = dirs / np.linalg.norm(dirs, axis=1, keepdims=True)
        radii = np.array([alpha**k for k in range(6)], dtype=np.float64)[:, None]
        return dirs * radii
    if cls == 2:
        r_ratio = float(rng.uniform(1.6, 2.8))
        base = rng.standard_normal((3, 4))
        base[0] = np.array([1.0, 0.1, 0.1, 0.0])
        base[1] = np.array([0.0, 1.0, 0.1, 0.1])
        base[2] = np.array([0.1, 0.0, 1.0, 0.2])
        base = base / np.linalg.norm(base, axis=1, keepdims=True)
        return np.vstack([base, -base * r_ratio])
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
) -> dict[str, Any]:
    """Render 6 points in R^4 under ID gauge or held-out OOD scale + SO(4)/O(4) + radial warp."""
    if ood:
        if rng.random() < 0.5:
            scale = float(10.0 ** rng.uniform(-3.0, -1.0))
        else:
            scale = float(10.0 ** rng.uniform(1.0, 3.0))
        rot = random_orthogonal(4, rng, special=False)
        gamma = float(rng.uniform(0.55, 1.85))
    else:
        scale = float(rng.uniform(0.5, 2.0))
        skew = rng.uniform(-0.08, 0.08, size=(4, 4))
        skew = 0.5 * (skew - skew.T)
        rot = np.linalg.solve(np.eye(4) - 0.5 * skew, np.eye(4) + 0.5 * skew)
        gamma = 1.0

    norms = np.linalg.norm(pts_canon, axis=1, keepdims=True)
    dirs = pts_canon / np.maximum(norms, 1e-12)
    warped_norms = scale * (np.maximum(norms, 1e-12) ** gamma)
    pts = (dirs * warped_norms) @ rot.T

    toks = [",".join(f"{pts[i, j]:+.1e}" for j in range(4)) for i in range(6)]
    disc_str = "|".join(toks)
    disc_ids = tokenize_discrete(disc_str, MAX_TOK_LEN)
    raw_seq = pts.astype(np.float32)

    pts_t = torch.from_numpy(pts).unsqueeze(0)
    node_t, edge_t = lift_vector_set_to_relational(pts_t)
    return {
        "disc_ids": disc_ids,
        "disc_str": disc_str,
        "raw_seq": raw_seq,
        "rel_node": node_t.squeeze(0).to(torch.float32).numpy(),  # (6, 12)
        "rel_edge": edge_t.squeeze(0).to(torch.float32).numpy(),  # (6, 6, 9)
    }


def sample_e3_canonical(cls: int, rng: random.Random) -> tuple[tuple[tuple[int, int, int], ...], list[float]]:
    """Sample a connected 6-node signed graph of exact class 0..3 + node coords."""
    while True:
        edges: list[tuple[int, int, int]] = []
        edge_set: set[tuple[int, int]] = set()
        for v in range(1, 6):
            u = rng.randint(0, v - 1)
            edges.append((u, v, rng.choice((-1, 1))))
            edge_set.add((min(u, v), max(u, v)))
        all_non = [(i, j) for i in range(6) for j in range(i + 1, 6) if (i, j) not in edge_set]
        if cls in (1, 2):
            u, v = rng.choice(all_non)
            edges.append((u, v, rng.choice((-1, 1))))
        elif cls == 3:
            for u, v in rng.sample(all_non, rng.choice((2, 3))):
                edges.append((u, v, rng.choice((-1, 1))))
        et = tuple(edges)
        if signed_graph_classify_exact(6, et) == cls:
            return et, [rng.uniform(-2.0, 2.0) for _ in range(6)]


def render_e3_instance(
    edges: tuple[tuple[int, int, int], ...],
    z_canon: list[float],
    rng: random.Random,
    ood: bool,
) -> dict[str, Any]:
    """Render signed graph under ID gauge or held-out S_6 permutation + monotone warp."""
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
        mag = rng.uniform(0.05, 40.0) * (rng.uniform(0.5, 2.5) ** p_exp) if ood else rng.uniform(0.5, 2.0)
        w = float(sgn) * mag
        adj[pu, pv] = w
        adj[pv, pu] = w

    z_vec = np.zeros(n, dtype=np.float64)
    for i in range(n):
        zi = z_canon[i]
        z_vec[perm[i]] = (z_a * math.asinh(z_b * zi) + z_c + z_d * (zi**3)) if ood else zi

    toks = [f"{i}-{j}:{adj[i, j]:+.1f}" for i in range(n) for j in range(i + 1, n) if abs(adj[i, j]) > 1e-9]
    disc_str = "|".join(toks)
    disc_ids = tokenize_discrete(disc_str, MAX_TOK_LEN)
    raw_seq = np.concatenate((adj, z_vec[:, None]), axis=1).astype(np.float32)

    sgn_adj = np.sign(np.where(np.abs(adj) > 1e-12, adj, 0.0))
    uns_adj = np.abs(sgn_adj)
    deg = uns_adj.sum(axis=1)
    lap_u = np.diag(deg) - uns_adj
    lap_s = np.diag(deg) - sgn_adj
    eig_u = np.sort(np.linalg.eigvalsh(lap_u)) / 6.0  # (6,), eig_u[0] == 0
    eig_s = np.sort(np.linalg.eigvalsh(lap_s)) / 6.0  # (6,)
    ranks = np.argsort(np.argsort(z_vec)).astype(np.float64) / 5.0

    # Unified 9-channel edge tensor (5 raw relational channels + eye + 3 zeros, no task shortcuts)
    pos_e = (sgn_adj > 0).astype(np.float32)
    neg_e = (sgn_adj < 0).astype(np.float32)
    any_e = (uns_adj > 0).astype(np.float32)
    ord_lt = (z_vec[:, None] < z_vec[None, :]).astype(np.float32)
    ord_gt = (z_vec[:, None] > z_vec[None, :]).astype(np.float32)
    eye = np.eye(n, dtype=np.float32)
    zpad = np.zeros((n, n), dtype=np.float32)
    edge = np.stack((pos_e, neg_e, any_e, ord_lt, ord_gt, eye, zpad, zpad, zpad), axis=-1)

    # Unified 12-channel node tensor: [deg/5, rank, eig_u[1:6](5), eig_s[0,1,2,4,5](5)]
    node_rel = np.zeros((n, 12), dtype=np.float32)
    eig_s_sel = np.array([eig_s[0], eig_s[1], eig_s[2], eig_s[4], eig_s[5]], dtype=np.float32)
    for i in range(n):
        node_rel[i, 0] = float(deg[i]) / 5.0
        node_rel[i, 1] = float(ranks[i])
        node_rel[i, 2:7] = eig_u[1:6].astype(np.float32)
        node_rel[i, 7:12] = eig_s_sel

    return {
        "disc_ids": disc_ids,
        "disc_str": disc_str,
        "raw_seq": raw_seq,
        "rel_node": node_rel,
        "rel_edge": edge,
    }


def generate_task_dataset(
    task: str,
    n_train: int = 640,
    n_val: int = 160,
    n_ood: int = 320,
    data_seed: int = 202612,
) -> dict[str, dict[str, Any]]:
    """Generate deterministic train (ID), val (ID), and held-out OOD + twin-gauge splits."""
    rng_py = random.Random(data_seed)
    rng_np = np.random.default_rng(data_seed)

    def _build_split(n_samples: int, ood: bool, with_twin: bool, split_offset: int) -> dict[str, Any]:
        disc_list, raw_list, node_list, edge_list, y_list, str_list = [], [], [], [], [], []
        disc2_list, raw2_list, node2_list, edge2_list, str2_list = [], [], [], [], []

        for idx in range(n_samples):
            cls = idx % 4
            if task == "E1":
                pool = E1_POOLS[cls]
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
                raise ValueError(f"Unknown task: {task}")

            disc_list.append(v1["disc_ids"])
            str_list.append(v1["disc_str"])
            raw_list.append(v1["raw_seq"])
            node_list.append(v1["rel_node"])
            edge_list.append(v1["rel_edge"])
            y_list.append(cls)

            if with_twin and v2 is not None:
                disc2_list.append(v2["disc_ids"])
                str2_list.append(v2["disc_str"])
                raw2_list.append(v2["raw_seq"])
                node2_list.append(v2["rel_node"])
                edge2_list.append(v2["rel_edge"])

        out: dict[str, Any] = {
            "disc_ids": torch.tensor(disc_list, dtype=torch.long),
            "disc_strs": str_list,
            "raw_seq": torch.tensor(np.stack(raw_list, axis=0), dtype=torch.float32),
            "rel_node": torch.tensor(np.stack(node_list, axis=0), dtype=torch.float32),
            "rel_edge": torch.tensor(np.stack(edge_list, axis=0), dtype=torch.float32),
            "y": torch.tensor(y_list, dtype=torch.long),
        }
        if with_twin:
            out["disc_ids_2"] = torch.tensor(disc2_list, dtype=torch.long)
            out["disc_strs_2"] = str2_list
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
# Baselines (B0 Discrete Token Transformer, B1 Euclidean Transformer)
# =============================================================================


class EuclideanBlock(nn.Module):
    def __init__(self, d_model: int = 64, n_heads: int = 4, d_ff: int = 160) -> None:
        super().__init__()
        self.d_model = d_model
        self.n_heads = n_heads
        self.d_head = d_model // n_heads
        self.ln1 = nn.LayerNorm(d_model)
        self.qkv = nn.Linear(d_model, 3 * d_model)
        self.proj = nn.Linear(d_model, d_model)
        self.ln2 = nn.LayerNorm(d_model)
        self.fc1 = nn.Linear(d_model, d_ff)
        self.fc2 = nn.Linear(d_ff, d_model)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        bsz, seq, d = x.shape
        h = self.ln1(x)
        qkv = self.qkv(h).reshape(bsz, seq, 3, self.n_heads, self.d_head)
        q = qkv[:, :, 0].transpose(1, 2)
        k = qkv[:, :, 1].transpose(1, 2)
        v = qkv[:, :, 2].transpose(1, 2)
        scores = (q @ k.transpose(-1, -2)) / math.sqrt(float(self.d_head))
        attn = F.softmax(scores, dim=-1)
        out = (attn @ v).transpose(1, 2).reshape(bsz, seq, d)
        x = x + self.proj(out)
        x = x + self.fc2(F.gelu(self.fc1(self.ln2(x))))
        return x


class B0DiscreteTokenTransformer(nn.Module):
    """Baseline B0: Discrete character/digit-token Transformer."""

    def __init__(self, d_model: int = 64, n_layers: int = 2, n_heads: int = 4, d_ff: int = 160) -> None:
        super().__init__()
        self.tok_emb = nn.Embedding(VOCAB_SIZE, d_model)
        self.pos_emb = nn.Parameter(torch.randn(1, MAX_TOK_LEN, d_model) * 0.02)
        self.blocks = nn.ModuleList([EuclideanBlock(d_model, n_heads, d_ff) for _ in range(n_layers)])
        self.ln_f = nn.LayerNorm(d_model)
        self.head = nn.Linear(d_model, 4)

    def forward_features(self, batch: dict[str, torch.Tensor], twin: bool = False) -> tuple[torch.Tensor, torch.Tensor]:
        ids = batch["disc_ids_2"] if twin else batch["disc_ids"]
        x = self.tok_emb(ids) + self.pos_emb[:, : ids.shape[1], :]
        for blk in self.blocks:
            x = blk(x)
        z = self.ln_f(x.mean(dim=1))
        return self.head(z), z


class B1EuclideanContinuousTransformer(nn.Module):
    """Baseline B1: Euclidean continuous Transformer on raw coordinates."""

    def __init__(self, raw_dim: int, seq_len: int, d_model: int = 64, n_layers: int = 2, n_heads: int = 4, d_ff: int = 160) -> None:
        super().__init__()
        self.in_proj = nn.Linear(raw_dim, d_model)
        self.pos_emb = nn.Parameter(torch.randn(1, seq_len, d_model) * 0.02)
        self.blocks = nn.ModuleList([EuclideanBlock(d_model, n_heads, d_ff) for _ in range(n_layers)])
        self.ln_f = nn.LayerNorm(d_model)
        self.head = nn.Linear(d_model, 4)

    def forward_features(self, batch: dict[str, torch.Tensor], twin: bool = False) -> tuple[torch.Tensor, torch.Tensor]:
        raw = batch["raw_seq_2"] if twin else batch["raw_seq"]
        x = self.in_proj(raw) + self.pos_emb[:, : raw.shape[1], :]
        for blk in self.blocks:
            x = blk(x)
        z = self.ln_f(x.mean(dim=1))
        return self.head(z), z


class CaelisBenchmarkWrapper(nn.Module):
    """Thin adapter exposing `forward_features(batch, twin)` on `CaelisModel`."""

    def __init__(self, model: CaelisModel) -> None:
        super().__init__()
        self.model = model

    def forward_features(self, batch: dict[str, torch.Tensor], twin: bool = False) -> tuple[torch.Tensor, torch.Tensor]:
        node = batch["rel_node_2"] if twin else batch["rel_node"]
        edge = batch["rel_edge_2"] if twin else batch["rel_edge"]
        out = self.model(node_features=node, edge_features=edge, return_dict=True)
        return out.logits, out.pooled_embedding


def compute_isotropy_metrics(z: torch.Tensor) -> dict[str, float]:
    """Compute effective spectral rank r_eff and mean off-diagonal |cos|."""
    zf = z.detach().float()
    zn = safe_unit_norm(zf, dim=-1, eps=1e-8)
    n = zn.shape[0]
    gram_d = (zn.transpose(0, 1) @ zn) / float(max(n, 1))
    eigvals = torch.linalg.eigvalsh(gram_d).clamp(min=0.0)
    total = float(eigvals.sum().item())
    if total <= 1e-12:
        r_eff = 1.0
    else:
        p = (eigvals / total).clamp(min=1e-12)
        ent = float(-(p * torch.log(p)).sum().item())
        r_eff = float(math.exp(ent))
    sub = zn[: min(n, 128)]
    sim = sub @ sub.transpose(0, 1)
    mask = ~torch.eye(sub.shape[0], dtype=torch.bool, device=sub.device)
    mean_abs_cos = float(sim[mask].abs().mean().item()) if sub.shape[0] > 1 else 1.0
    return {"r_eff": r_eff, "mean_abs_cos": mean_abs_cos}


def isotropy_regularizer(z: torch.Tensor) -> torch.Tensor:
    zn = safe_unit_norm(z, dim=-1, eps=1e-6)
    sim = zn @ zn.transpose(0, 1)
    eye = torch.eye(sim.shape[0], device=sim.device, dtype=sim.dtype)
    off = sim * (1.0 - eye)
    return (off * off).mean()


def measure_so_d_orbit_drift(
    model: CaelisModel,
    n_trials: int = 16,
    seq_len: int = 6,
    vec_dim: int = 8,
    seed: int = 202612,
    device: torch.device | str = "cpu",
) -> dict[str, float]:
    """Measure exact empirical FP32 drift of CaelisModel under random Q in SO(d) and rescaling."""
    model.eval()
    rng = np.random.default_rng(seed)
    max_logit_drift = 0.0
    max_emb_drift = 0.0
    max_prob_tv = 0.0
    with torch.no_grad():
        for _ in range(n_trials):
            x_np = rng.standard_normal((1, seq_len, vec_dim))
            q = random_orthogonal(vec_dim, rng, special=True)
            scale = float(10.0 ** rng.uniform(-3.0, 3.0))
            x_rot = (x_np * scale) @ q.T

            x1 = torch.from_numpy(x_np.astype(np.float32)).to(device)
            x2 = torch.from_numpy(x_rot.astype(np.float32)).to(device)
            o1 = model(input_vectors=x1)
            o2 = model(input_vectors=x2)

            ld = float((o1.logits - o2.logits).abs().max().item())
            ed = float((o1.pooled_embedding - o2.pooled_embedding).abs().max().item())
            p1 = F.softmax(o1.logits, dim=-1)
            p2 = F.softmax(o2.logits, dim=-1)
            tv = float((0.5 * (p1 - p2).abs().sum(dim=-1)).max().item())
            max_logit_drift = max(max_logit_drift, ld)
            max_emb_drift = max(max_emb_drift, ed)
            max_prob_tv = max(max_prob_tv, tv)
    return {
        "max_logit_drift": max_logit_drift,
        "max_emb_drift": max_emb_drift,
        "max_prob_tv": max_prob_tv,
    }


def _stage_split_to_device(split: dict[str, Any], device: torch.device) -> dict[str, torch.Tensor]:
    return {k: v.to(device) for k, v in split.items() if isinstance(v, torch.Tensor)}


def _slice_staged(staged: dict[str, torch.Tensor], idx: torch.Tensor) -> dict[str, torch.Tensor]:
    return {k: v[idx] for k, v in staged.items()}


def train_and_eval_model(
    model: nn.Module,
    dataset: dict[str, dict[str, Any]],
    *,
    epochs: int = 25,
    batch_size: int = 32,
    lr: float = 3e-3,
    use_orbit_reg: bool = False,
    skip_twin_train: bool = False,
    seed: int = 101,
    device: torch.device | str = "cpu",
    shuffle_train_labels: bool = False,
) -> dict[str, float]:
    """Train a model on ID train split and evaluate on ID val + held-out OOD + twin orbit drift."""
    set_all_seeds(seed)
    dev = torch.device(device)
    model = model.to(dev)
    opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=1e-4)
    scheduler = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=max(epochs, 1))

    train_split = _stage_split_to_device(dataset["train"], dev)
    n_train = int(train_split["y"].shape[0])
    y_train = train_split["y"].clone()
    if shuffle_train_labels:
        perm_lbl = torch.randperm(n_train, device=dev)
        y_train = y_train[perm_lbl]

    model.train()
    for _ in range(epochs):
        perm = torch.randperm(n_train, device=dev)
        for start in range(0, n_train, batch_size):
            idx = perm[start : start + batch_size]
            batch = _slice_staged(train_split, idx)
            yb = y_train[idx]
            opt.zero_grad(set_to_none=True)
            logits1, z1 = model.forward_features(batch, twin=False)
            loss = F.cross_entropy(logits1, yb)
            if use_orbit_reg:
                iso_loss = isotropy_regularizer(z1)
                if skip_twin_train:
                    loss = loss + 0.08 * iso_loss
                else:
                    logits2, z2 = model.forward_features(batch, twin=True)
                    p1 = F.softmax(logits1, dim=-1)
                    p2 = F.softmax(logits2, dim=-1)
                    orbit_loss = F.mse_loss(p1, p2) + F.mse_loss(z1, z2)
                    loss = loss + 0.25 * orbit_loss + 0.08 * iso_loss
            loss.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(), 2.0)
            opt.step()
        scheduler.step()

    model.eval()

    def _eval_split(split: dict[str, Any], with_twin: bool) -> dict[str, float]:
        staged = _stage_split_to_device(split, dev)
        n_s = int(staged["y"].shape[0])
        all_logits1, all_logits2, all_z1, all_y = [], [], [], []
        with torch.no_grad():
            for start in range(0, n_s, batch_size):
                idx = torch.arange(start, min(start + batch_size, n_s), device=dev)
                batch = _slice_staged(staged, idx)
                l1, z1 = model.forward_features(batch, twin=False)
                all_logits1.append(l1.cpu())
                all_z1.append(z1.cpu())
                all_y.append(batch["y"].cpu())
                if with_twin:
                    l2, _ = model.forward_features(batch, twin=True)
                    all_logits2.append(l2.cpu())
        l1_cat = torch.cat(all_logits1, dim=0)
        z1_cat = torch.cat(all_z1, dim=0)
        y_cat = torch.cat(all_y, dim=0)
        preds1 = l1_cat.argmax(dim=-1)
        acc = float((preds1 == y_cat).float().mean().item())
        res = {"acc": acc}
        res.update(compute_isotropy_metrics(z1_cat))
        if with_twin:
            l2_cat = torch.cat(all_logits2, dim=0)
            p1 = F.softmax(l1_cat, dim=-1)
            p2 = F.softmax(l2_cat, dim=-1)
            res["orbit_drift_tv"] = float((0.5 * (p1 - p2).abs().sum(dim=-1)).mean().item())
            res["pred_flip_rate"] = float((preds1 != l2_cat.argmax(dim=-1)).float().mean().item())
        return res

    val_res = _eval_split(dataset["val_id"], with_twin=False)
    ood_res = _eval_split(dataset["test_ood"], with_twin=True)
    return {
        "n_params": float(sum(p.numel() for p in model.parameters())),
        "val_id_acc": val_res["acc"],
        "ood_acc": ood_res["acc"],
        "ood_orbit_drift_tv": ood_res["orbit_drift_tv"],
        "ood_pred_flip_rate": ood_res["pred_flip_rate"],
        "ood_r_eff": ood_res["r_eff"],
        "ood_mean_abs_cos": ood_res["mean_abs_cos"],
    }


def format_b2_prompt(task: str, disc_str: str) -> str:
    """Format a self-contained zero-shot/few-shot relational classification prompt for Gemma-4."""
    if task == "E1":
        return (
            "You are given a 4-element binary operation table written as 16 triples a:b=c "
            "using opaque symbol strings in an arbitrary radix.\n"
            "Classify the magma into exactly one integer label:\n"
            "0 = Commutative and Associative\n"
            "1 = Commutative and Non-Associative\n"
            "2 = Non-Commutative and Associative\n"
            "3 = Non-Commutative and Non-Associative\n"
            f"Table: {disc_str}\n"
            "Reply with only a single digit (0, 1, 2, or 3):"
        )
    if task == "E2":
        return (
            "You are given 6 points in R^4 separated by '|' under an unknown rotation, scale, and radial power warp.\n"
            "Classify the geometric configuration into exactly one integer label:\n"
            "0 = Constant-radius harmonic shell\n"
            "1 = Geometric scale cascade\n"
            "2 = Two-shell antipodal bipartite\n"
            "3 = Rank-2 planar configuration\n"
            f"Points: {disc_str}\n"
            "Reply with only a single digit (0, 1, 2, or 3):"
        )
    return (
        "You are given a connected 6-node signed graph as weighted edges u-v:weight separated by '|'.\n"
        "Classify its signed cycle topology into exactly one integer label:\n"
        "0 = Tree (no cycles)\n"
        "1 = Unicyclic balanced (1 cycle, product of signs positive)\n"
        "2 = Unicyclic frustrated (1 cycle, product of signs negative)\n"
        "3 = Multicyclic (2 or more independent cycles)\n"
        f"Edges: {disc_str}\n"
        "Reply with only a single digit (0, 1, 2, or 3):"
    )
