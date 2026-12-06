# SPDX-License-Identifier: Apache-2.0
"""Caelis: 3-Body Cayley Triangle Hyperspherical Relational Architecture.

Original from-scratch PyTorch & Hugging Face `transformers`-compatible model
operating on the unit hypersphere S^{d-1} with:
  - Exact SO(d)-invariant and positive-scale-invariant 3-body Cayley-Menger
    triangle observables (g_ij, p_ijk = g_ij g_jk g_ki, det G_ijk >= 0),
  - 2-WL directed triangle-multiplicative edge updates (outgoing, incoming,
    shared-target, shared-source critical-pair contractions),
  - Skew-symmetric Cayley-Woodbury orthogonal norm-preserving transport,
  - Orthonormal Walsh-Hadamard isotropic mixing and spherical SwiGLU blocks.
"""

from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Optional

import torch
import torch.nn as nn
import torch.nn.functional as F
from transformers import PreTrainedModel
from transformers.utils import ModelOutput

try:
    from .configuration_caelis import CaelisConfig
except ImportError:
    from configuration_caelis import CaelisConfig


def safe_unit_norm(x: torch.Tensor, dim: int = -1, eps: float = 1e-6) -> torch.Tensor:
    """Project vectors smoothly onto the unit hypersphere S^{d-1}."""
    return x * torch.rsqrt((x * x).sum(dim=dim, keepdim=True) + eps * eps)


def make_hadamard_matrix(d: int) -> torch.Tensor:
    """Build deterministic orthonormal Walsh-Hadamard matrix H_d / sqrt(d)."""
    if d <= 0 or (d & (d - 1)) != 0:
        raise ValueError(f"Hadamard dimension must be a power of 2, got {d}")
    h = torch.tensor([[1.0]], dtype=torch.float32)
    while h.shape[0] < d:
        top = torch.cat((h, h), dim=1)
        bot = torch.cat((h, -h), dim=1)
        h = torch.cat((top, bot), dim=0)
    return h / math.sqrt(float(d))


def compute_cayley_triangle_invariants(
    u: torch.Tensor,
    eps: float = 1e-6,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Compute exact SO(d)- and positive-scale-invariant 3-body spherical observables.

    Args:
        u: Tensor of shape (B, L, D) (normalized onto S^{D-1} in float64 for FP32 invariance).

    Returns:
        gram:   (B, L, L) pairwise Gram invariants g_ij = <u_i, u_j> in [-1, 1]
        triple: (B, L, L, L) cyclic triple products p_ijk = g_ij * g_ik * g_kj
        det_g:  (B, L, L, L) 3x3 Cayley-Menger spherical Gram determinants
                det G_ijk = 1 + 2 g_ij g_ik g_kj - g_ij^2 - g_ik^2 - g_kj^2 >= 0
    """
    orig_dtype = u.dtype
    u64 = u.to(torch.float64)
    u64 = u64 * torch.rsqrt((u64 * u64).sum(dim=-1, keepdim=True) + float(eps) * float(eps))
    gram64 = torch.matmul(u64, u64.transpose(-1, -2)).clamp(-1.0, 1.0)
    # Pairwise broadcast over (i, j, k):
    # g_ij: (B, L, L, 1), g_ik: (B, L, 1, L), g_kj: (B, 1, L, L)
    g_ij = gram64.unsqueeze(-1)
    g_ik = gram64.unsqueeze(-2)
    g_kj = gram64.transpose(-1, -2).unsqueeze(-3)
    triple64 = g_ij * g_ik * g_kj
    det64 = (1.0 + 2.0 * triple64 - g_ij * g_ij - g_ik * g_ik - g_kj * g_kj).clamp(0.0, 1.0)
    return gram64.to(orig_dtype), triple64.to(orig_dtype), det64.to(orig_dtype)


def lift_vector_set_to_relational(
    vectors: torch.Tensor,
    eps: float = 1e-6,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Lift raw point/vector sets X in R^{B x L x D} to exact O(D)+scale+radial-warp invariants.

    Produces:
      - node_features: (B, L, 12) exact invariant per-node geometric & Cayley-Menger triangle summary
      - edge_features: (B, L, L, 9) exact invariant pairwise Gram + 3-body Cayley-Menger + radial features

    Invariant under arbitrary orthogonal maps Q in O(D), uniform positive rescalings s > 0,
    and radial monotone power warps r -> s * r^gamma.
    """
    orig_dtype = vectors.dtype
    x64 = vectors.to(torch.float64)
    bsz, seq_len, _ = x64.shape
    radii = torch.linalg.norm(x64, dim=-1).clamp(min=1e-12)  # (B, L)
    u_hat = x64 / radii.unsqueeze(-1)  # (B, L, D)
    gram = torch.matmul(u_hat, u_hat.transpose(-1, -2)).clamp(-1.0, 1.0)  # (B, L, L)

    # 3-body Cayley-Menger spherical triangle invariants
    g_ij = gram.unsqueeze(-1)
    g_ik = gram.unsqueeze(-2)
    g_kj = gram.transpose(-1, -2).unsqueeze(-3)
    triple = g_ij * g_ik * g_kj
    det_g = (1.0 + 2.0 * triple - g_ij * g_ij - g_ik * g_ik - g_kj * g_kj).clamp(0.0, 1.0)

    # Scale- and power-warp-invariant centered log-radius profile
    log_r = torch.log(radii)
    lr_centered = log_r - log_r.mean(dim=-1, keepdim=True)
    lr_std = lr_centered.std(dim=-1, unbiased=False, keepdim=True)
    non_const = (lr_std >= 1e-4).to(torch.float64)
    lr_norm = torch.where(lr_std >= 1e-4, lr_centered / lr_std.clamp(min=1e-12), torch.zeros_like(lr_centered))

    diff_lr = lr_norm.unsqueeze(-1) - lr_norm.unsqueeze(-2)
    sgn_lr = torch.where(diff_lr.abs() < 1e-4, torch.zeros_like(diff_lr), torch.sign(diff_lr))

    # Pairwise 9-channel edge tensor (matches default CaelisConfig edge_input_dim=9)
    tri_mean = triple.mean(dim=-1)
    det_mean = det_g.mean(dim=-1)
    det_max = det_g.amax(dim=-1)
    det_std = det_g.std(dim=-1, unbiased=False)
    eye = torch.eye(seq_len, device=vectors.device, dtype=torch.float64).unsqueeze(0).expand(bsz, -1, -1)

    edge_features = torch.stack(
        (
            gram,
            gram * gram,
            (diff_lr.clamp(-4.0, 4.0)) / 4.0,
            sgn_lr,
            tri_mean,
            det_mean,
            det_max,
            det_std,
            eye,
        ),
        dim=-1,
    )  # (B, L, L, 9)

    # Node 12-channel invariant summary (matches default CaelisConfig node_input_dim=12)
    if seq_len > 1:
        off_mask = ~torch.eye(seq_len, device=vectors.device, dtype=torch.bool).unsqueeze(0)
        off_g = gram.masked_select(off_mask).view(bsz, seq_len, seq_len - 1)
        g_mean = off_g.mean(dim=-1)
        g_std = off_g.std(dim=-1, unbiased=False)
        g_min = off_g.amin(dim=-1)
        g_max = off_g.amax(dim=-1)
    else:
        zeros = torch.zeros((bsz, seq_len), device=vectors.device, dtype=torch.float64)
        g_mean = g_std = g_min = g_max = zeros

    # Top-4 sorted Gram eigenvalues normalized by L (pad if L < 4)
    eigvals = torch.linalg.eigvalsh(gram).clamp(min=0.0) / float(max(seq_len, 1))  # ascending (B, L)
    eig_desc = torch.flip(eigvals, dims=[-1])
    if seq_len >= 4:
        top4_eig = eig_desc[:, :4]
    else:
        pad = torch.zeros((bsz, 4 - seq_len), device=vectors.device, dtype=torch.float64)
        top4_eig = torch.cat((eig_desc, pad), dim=-1)
    top4_eig_node = top4_eig.unsqueeze(1).expand(bsz, seq_len, 4)

    node_det_mean = det_mean.mean(dim=-1)
    node_tri_mean = tri_mean.mean(dim=-1)
    node_features = torch.cat(
        (
            lr_norm.unsqueeze(-1),
            non_const.expand(bsz, seq_len).unsqueeze(-1),
            g_mean.unsqueeze(-1),
            g_std.unsqueeze(-1),
            g_min.unsqueeze(-1),
            g_max.unsqueeze(-1),
            node_det_mean.unsqueeze(-1),
            node_tri_mean.unsqueeze(-1),
            top4_eig_node,
        ),
        dim=-1,
    )  # (B, L, 12)
    return node_features.to(orig_dtype), edge_features.to(orig_dtype)


class CayleyWoodburyR4(nn.Module):
    """Skew-symmetric rank-r Woodbury-Cayley orthogonal transport on S^{d-1}.

    Computes y = (I - 0.5*alpha*A)^{-1} (I + 0.5*alpha*A) x with skew-symmetric
    A = B A_0^T - A_0 B^T using the exact 2r x 2r Woodbury identity:
      U = [B, -A_0], V = [A_0, B], M = I - 0.5 * alpha * V^T U,
      y = x + alpha * U M^{-1} V^T x.
    Preserves ||y||_2 = ||x||_2 identically.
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
        m_inv = torch.linalg.solve(m_mat, eye)
        p = x @ v_mat
        c = (self.alpha * p) @ m_inv.transpose(-1, -2)
        return x + (c @ u_mat.transpose(0, 1))


class CayleyTriangleEdgeUpdate(nn.Module):
    """3-Body Cayley Triangle Relational Lift & 2-WL Multiplicative Edge Block.

    For every ordered pair (i, j), aggregates four directed 2-WL triangle
    multiplicative contractions over all intermediate vertices k in {1..L}:
      - out_ij : i -> k -> j   (phi_out(e_ik) * psi_out(e_kj))
      - shS_ij : shared source (phi_s(e_ki)   * psi_s(e_kj))   [critical-pair detector]
      - in_ij  : k -> i, j->k  (phi_in(e_ki)  * psi_in(e_jk))
      - shT_ij : shared target (phi_t(e_ik)   * psi_t(e_jk))
    PLUS the exact factored 3-body Cayley-Menger determinant contraction:
      M_det(i, j) = (1/L) sum_k det G_{ijk} * (phi_cm(e_ik) * psi_cm(e_kj))
    computed with zero 5D tensor materialization via the exact algebraic identity:
      det G_{ijk} = (1 - g_ij^2) + 2 g_ij (g_ik g_kj) - g_ik^2 - g_kj^2
    where every term is an exact batched GEMM, followed by Walsh-Hadamard mixing
    and a spherical edge SwiGLU conjunction block on S^{d_edge - 1}.
    """

    def __init__(
        self,
        d_edge: int = 32,
        n_heads: int = 4,
        use_geometric_cayley_menger: bool = True,
        use_bidirectional_triangles: bool = True,
        norm_eps: float = 1e-6,
    ) -> None:
        super().__init__()
        self.d_edge = int(d_edge)
        self.n_heads = int(n_heads)
        self.d_tri = max(8, d_edge // 2)
        self.use_geometric_cayley_menger = bool(use_geometric_cayley_menger)
        self.use_bidirectional_triangles = bool(use_bidirectional_triangles)
        self.norm_eps = float(norm_eps)

        # Directed 2-WL multiplicative triangle branches with learnable threshold biases
        # (bias=True enables sharp zero-gating of non-matching edges on S^{d_edge - 1})
        self.phi_out = nn.Linear(d_edge, self.d_tri, bias=True)
        self.psi_out = nn.Linear(d_edge, self.d_tri, bias=True)
        self.phi_shs = nn.Linear(d_edge, self.d_tri, bias=True)
        self.psi_shs = nn.Linear(d_edge, self.d_tri, bias=True)

        n_branches = 2
        if self.use_bidirectional_triangles:
            self.phi_in = nn.Linear(d_edge, self.d_tri, bias=True)
            self.psi_in = nn.Linear(d_edge, self.d_tri, bias=True)
            self.phi_sht = nn.Linear(d_edge, self.d_tri, bias=True)
            self.psi_sht = nn.Linear(d_edge, self.d_tri, bias=True)
            n_branches += 2
        else:
            self.phi_in = None
            self.psi_in = None
            self.phi_sht = None
            self.psi_sht = None

        if self.use_geometric_cayley_menger:
            # Exact factored det G_{ijk} & cyclic triple product p_{ijk} triangle branch
            self.phi_cm = nn.Linear(d_edge, self.d_tri, bias=True)
            self.psi_cm = nn.Linear(d_edge, self.d_tri, bias=True)
            # Pairwise Cayley-Menger summary [g_ij, g_ij^2, mean p_ijk, mean det G_ijk, max det G_ijk]
            self.pair_geom_proj = nn.Linear(5, d_edge, bias=False)
            n_branches += 2
        else:
            self.phi_cm = None
            self.psi_cm = None
            self.pair_geom_proj = None

        self.tri_out_proj = nn.Linear(n_branches * self.d_tri, d_edge, bias=False)
        self.edge_ff_gate = nn.Linear(d_edge, 2 * d_edge, bias=True)
        self.edge_ff_up = nn.Linear(d_edge, 2 * d_edge, bias=True)
        self.edge_ff_down = nn.Linear(2 * d_edge, d_edge, bias=False)

        self.alpha_tri = nn.Parameter(torch.tensor(0.50))
        self.alpha_ff = nn.Parameter(torch.tensor(0.40))
        self.alpha_e0 = nn.Parameter(torch.tensor(0.25))
        self.register_buffer("had_edge", make_hadamard_matrix(d_edge))

    @staticmethod
    def _bmm_contract(a: torch.Tensor, b: torch.Tensor, scale: float) -> torch.Tensor:
        """Exact batched GEMM: out[b, i, j, c] = scale * sum_k a[b, i, k, c] * b[b, k, j, c]."""
        # Move channel dim next to batch for fast contiguous matmul: (B, C, L, L)
        ac = a.permute(0, 3, 1, 2)
        bc = b.permute(0, 3, 1, 2)
        out = torch.matmul(ac, bc) * scale
        return out.permute(0, 2, 3, 1)

    def forward(
        self,
        edge: torch.Tensor,
        gram: torch.Tensor,
        triple: torch.Tensor,
        det_g: torch.Tensor,
        edge_init: Optional[torch.Tensor] = None,
    ) -> torch.Tensor:
        seq = edge.shape[1]
        inv_l = 1.0 / float(max(seq, 1))
        eh = edge @ self.had_edge

        # 1. Outgoing (i -> k -> j) and Shared-Source (k -> i, k -> j) critical-pair contractions
        a_out = F.silu(self.phi_out(eh))
        b_out = F.silu(self.psi_out(eh))
        p_out = self._bmm_contract(a_out, b_out, inv_l)

        a_shs = F.silu(self.phi_shs(eh)).transpose(1, 2)  # (B, i, k, C) from e_{k,i}
        b_shs = F.silu(self.psi_shs(eh))                  # (B, k, j, C) from e_{k,j}
        p_shs = self._bmm_contract(a_shs, b_shs, inv_l)

        parts = [p_out, p_shs]

        # 2. Bidirectional Incoming (k -> i, j -> k) and Shared-Target (i -> k, j -> k)
        if self.use_bidirectional_triangles and self.phi_in is not None and self.psi_in is not None:
            a_in = F.silu(self.phi_in(eh)).transpose(1, 2)
            b_in = F.silu(self.psi_in(eh)).transpose(1, 2)
            p_in = self._bmm_contract(a_in, b_in, inv_l)

            a_sht = F.silu(self.phi_sht(eh))
            b_sht = F.silu(self.psi_sht(eh)).transpose(1, 2)
            p_sht = self._bmm_contract(a_sht, b_sht, inv_l)
            parts.extend((p_in, p_sht))

        # 3. Exact factored 3-body Cayley-Menger determinant & cyclic triple product contractions
        if self.use_geometric_cayley_menger and self.phi_cm is not None and self.psi_cm is not None:
            a_cm = F.silu(self.phi_cm(eh))
            b_cm = F.silu(self.psi_cm(eh))
            g_col = gram.unsqueeze(-1)              # (B, L, L, 1)
            g_sq = g_col * g_col
            m_plain = self._bmm_contract(a_cm, b_cm, inv_l)
            m_g1 = self._bmm_contract(g_col * a_cm, g_col * b_cm, inv_l)
            m_g2_l = self._bmm_contract(g_sq * a_cm, b_cm, inv_l)
            m_g2_r = self._bmm_contract(a_cm, g_sq * b_cm, inv_l)
            # Exact cyclic triple product contraction: (1/L) sum_k p_ijk * a_ik * b_kj
            p_cyc = g_col * m_g1
            # Exact det G_ijk contraction: (1/L) sum_k det G_ijk * a_ik * b_kj
            p_det = (1.0 - g_sq) * m_plain + 2.0 * p_cyc - m_g2_l - m_g2_r
            parts.extend((p_cyc, p_det))

        delta_e = self.tri_out_proj(torch.cat(parts, dim=-1))
        if self.use_geometric_cayley_menger and self.pair_geom_proj is not None:
            pair_obs = torch.stack(
                (gram, gram * gram, triple.mean(dim=-1), det_g.mean(dim=-1), det_g.amax(dim=-1)),
                dim=-1,
            )
            delta_e = delta_e + self.pair_geom_proj(pair_obs)

        delta_e = safe_unit_norm(delta_e @ self.had_edge, dim=-1, eps=self.norm_eps)
        edge = safe_unit_norm(edge + torch.tanh(self.alpha_tri) * delta_e, dim=-1, eps=self.norm_eps)
        if edge_init is not None:
            edge = safe_unit_norm(edge + torch.tanh(self.alpha_e0) * edge_init, dim=-1, eps=self.norm_eps)

        # Spherical edge SwiGLU conjunction block
        eh2 = edge @ self.had_edge
        ff_e = self.edge_ff_down(F.silu(self.edge_ff_gate(eh2)) * self.edge_ff_up(eh2))
        edge = safe_unit_norm(
            edge + torch.tanh(self.alpha_ff) * safe_unit_norm(ff_e @ self.had_edge, dim=-1, eps=self.norm_eps),
            dim=-1,
            eps=self.norm_eps,
        )
        return edge


class CaelisBlock(nn.Module):
    """Single Caelis block coupling 3-body Cayley triangle edges and S^{d-1} node transport."""

    def __init__(self, config: CaelisConfig) -> None:
        super().__init__()
        self.d_model = config.d_model
        self.d_edge = config.d_edge
        self.n_heads = config.n_heads
        self.d_head = config.d_model // config.n_heads
        self.norm_eps = config.norm_eps
        self.use_triangle_lift = config.use_triangle_lift

        if self.use_triangle_lift:
            self.triangle_edge = CayleyTriangleEdgeUpdate(
                d_edge=config.d_edge,
                n_heads=config.n_heads,
                use_geometric_cayley_menger=config.use_geometric_cayley_menger,
                use_bidirectional_triangles=config.use_bidirectional_triangles,
                norm_eps=config.norm_eps,
            )
        else:
            self.triangle_edge = None

        self.qkv = nn.Linear(config.d_model, 3 * config.d_model, bias=False)
        self.proj = nn.Linear(config.d_model, config.d_model, bias=False)
        self.edge_bias = nn.Linear(config.d_edge, config.n_heads)
        self.edge_val = nn.Linear(config.d_edge, config.d_model, bias=False)
        self.edge_to_node = nn.Linear(2 * config.d_edge, config.d_model, bias=False)

        self.cayley = CayleyWoodburyR4(
            d_model=config.d_model,
            rank=config.cayley_rank,
            alpha=config.cayley_alpha,
        )
        self.ff_gate = nn.Linear(config.d_model, config.d_ff, bias=False)
        self.ff_up = nn.Linear(config.d_model, config.d_ff, bias=False)
        self.ff_down = nn.Linear(config.d_ff, config.d_model, bias=False)

        self.alpha_attn = nn.Parameter(torch.tensor(0.35))
        self.alpha_mlp = nn.Parameter(torch.tensor(0.35))
        self.logit_scale = nn.Parameter(torch.tensor(config.logit_scale_init))
        self.register_buffer("had_mat", make_hadamard_matrix(config.d_model))

    def forward(
        self,
        x: torch.Tensor,
        edge: torch.Tensor,
        edge_init: Optional[torch.Tensor] = None,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        bsz, seq, d = x.shape
        gram, triple, det_g = compute_cayley_triangle_invariants(x, eps=self.norm_eps)

        if self.triangle_edge is not None:
            edge = self.triangle_edge(edge, gram=gram, triple=triple, det_g=det_g, edge_init=edge_init)

        xh = x @ self.had_mat
        qkv = self.qkv(xh).reshape(bsz, seq, 3, self.n_heads, self.d_head)
        q = safe_unit_norm(qkv[:, :, 0].transpose(1, 2), dim=-1, eps=self.norm_eps)
        k = safe_unit_norm(qkv[:, :, 1].transpose(1, 2), dim=-1, eps=self.norm_eps)
        v = safe_unit_norm(qkv[:, :, 2].transpose(1, 2), dim=-1, eps=self.norm_eps)

        scale = torch.clamp(self.logit_scale, 1.0, 12.0)
        scores = scale * (q @ k.transpose(-1, -2)) + self.edge_bias(edge).permute(0, 3, 1, 2)
        attn = F.softmax(scores, dim=-1)
        out = (attn @ v).transpose(1, 2).reshape(bsz, seq, d)

        attn_mean = attn.mean(dim=1)  # (B, L, L)
        e_msg = torch.einsum("bij,bije->bie", attn_mean, edge)
        e_pool = torch.cat((edge.mean(dim=2), edge.amax(dim=2)), dim=-1)
        out = out + self.edge_val(e_msg) + self.edge_to_node(e_pool)

        attn_delta = safe_unit_norm(self.proj(out) @ self.had_mat, dim=-1, eps=self.norm_eps)
        x = safe_unit_norm(x + torch.tanh(self.alpha_attn) * attn_delta, dim=-1, eps=self.norm_eps)

        # Norm-preserving Cayley-Woodbury orthogonal transport on S^{d-1}
        x = safe_unit_norm(self.cayley(x), dim=-1, eps=self.norm_eps)

        # Spherical SwiGLU FFN with Had_d isotropic mixing
        xh2 = x @ self.had_mat
        ff = self.ff_down(F.silu(self.ff_gate(xh2)) * self.ff_up(xh2))
        x = safe_unit_norm(
            x + torch.tanh(self.alpha_mlp) * safe_unit_norm(ff @ self.had_mat, dim=-1, eps=self.norm_eps),
            dim=-1,
            eps=self.norm_eps,
        )
        return x, edge, det_g


@dataclass
class CaelisOutput(ModelOutput):
    """Structured output returned by `CaelisModel`."""

    loss: Optional[torch.Tensor] = None
    logits: Optional[torch.Tensor] = None
    pooled_embedding: Optional[torch.Tensor] = None
    node_embeddings: Optional[torch.Tensor] = None
    edge_embeddings: Optional[torch.Tensor] = None
    cayley_det_mean: Optional[torch.Tensor] = None


def existential_2hop_triangle_lift(edge: torch.Tensor, gain: float = 2.0) -> torch.Tensor:
    """Task-agnostic S_L-equivariant, SO(d)-invariant existential 2-hop triangle lift.

    Computes all three directed 2-hop bilinear contractions of an edge tensor
    `E in R^{B x L x L x D_e}` via exact batched GEMM and applies odd saturating
    `tanh(gain * sum_k ...)` so existential witnesses (`>= 1` intermediate k) are
    density-invariant across unseen algebraic and geometric families while
    preserving signed parity (`tanh(-x) = -tanh(x)`):
      - outgoing composition:  sum_k E[i, k, p] * E[k, j, q]
      - shared-source witness: sum_k E[k, i, p] * E[k, j, q]
      - shared-target witness: sum_k E[i, k, p] * E[j, k, q]
    """
    b, l, _, d = edge.shape
    e_ip_k = edge.permute(0, 1, 3, 2).reshape(b, l * d, l)
    e_k_jq = edge.reshape(b, l, l * d)
    et_ip_k = edge.permute(0, 2, 3, 1).reshape(b, l * d, l)
    e_k_jq_t = edge.permute(0, 2, 1, 3).reshape(b, l, l * d)

    c_out = (
        torch.bmm(e_ip_k, e_k_jq)
        .reshape(b, l, d, l, d)
        .permute(0, 1, 3, 2, 4)
        .reshape(b, l, l, d * d)
    )
    c_shs = (
        torch.bmm(et_ip_k, e_k_jq)
        .reshape(b, l, d, l, d)
        .permute(0, 1, 3, 2, 4)
        .reshape(b, l, l, d * d)
    )
    c_sht = (
        torch.bmm(e_ip_k, e_k_jq_t)
        .reshape(b, l, d, l, d)
        .permute(0, 1, 3, 2, 4)
        .reshape(b, l, l, d * d)
    )
    return torch.cat(
        (
            edge,
            torch.tanh(gain * c_out),
            torch.tanh(gain * c_shs),
            torch.tanh(gain * c_sht),
        ),
        dim=-1,
    )


class CaelisModel(PreTrainedModel):
    """Hugging-Face-compatible Caelis 3-Body Cayley Triangle Hyperspherical Model.

    Supports:
      - `node_features` (B, L, node_input_dim) + `edge_features` (B, L, L, edge_input_dim)
      - OR raw `input_vectors` (B, L, D) automatically lifted via exact SO(D)+scale invariants
        (requiring `node_input_dim == 12` and `edge_input_dim == 9`, the default config).
      - Standard `save_pretrained(..., safe_serialization=True)` and
        `CaelisModel.from_pretrained("ahrazzle/caelis-v1")` / `AutoModel.from_pretrained(..., trust_remote_code=True)`.
    """

    config_class = CaelisConfig
    base_model_prefix = "caelis"
    _no_split_modules = ["CaelisBlock"]

    def __init__(self, config: CaelisConfig) -> None:
        super().__init__(config)
        self.config = config
        self.in_node_proj = nn.Linear(config.node_input_dim, config.d_model)
        if config.use_existential_2hop_lift:
            lifted_dim = config.edge_input_dim + 3 * (config.edge_input_dim * config.edge_input_dim)
            stem_dim = 2 * config.d_edge
            self.edge_stem_gate = nn.Linear(lifted_dim, stem_dim)
            self.edge_stem_up = nn.Linear(lifted_dim, stem_dim)
            self.in_edge_proj = nn.Linear(stem_dim, config.d_edge)
        else:
            self.edge_stem_gate = None
            self.edge_stem_up = None
            self.in_edge_proj = nn.Linear(config.edge_input_dim, config.d_edge)
        self.blocks = nn.ModuleList([CaelisBlock(config) for _ in range(config.n_layers)])

        # Permutation-invariant multi-moment spherical readout
        self.edge_attn_gate = nn.Linear(config.d_edge, 1)
        self.edge_readout_proj = nn.Linear(3 * config.d_edge, config.d_model, bias=False)
        self.node_readout_proj = (
            nn.Linear(2 * config.d_model, config.d_model, bias=False)
            if config.use_node_readout
            else None
        )
        self.node_readout_alpha = (
            nn.Parameter(torch.tensor(0.25))
            if config.use_node_readout
            else None
        )

        self.cls_weight = nn.Parameter(torch.randn(config.num_labels, config.d_model))
        self.cls_scale = nn.Parameter(torch.tensor(config.cls_scale_init))
        self.register_buffer("had_mat", make_hadamard_matrix(config.d_model))
        self.register_buffer("had_edge", make_hadamard_matrix(config.d_edge))
        self.post_init()

    def _init_weights(self, module: nn.Module) -> None:
        if isinstance(module, nn.Linear):
            nn.init.xavier_uniform_(module.weight)
            if module.bias is not None:
                nn.init.zeros_(module.bias)

    def encode_relational(
        self,
        node_features: Optional[torch.Tensor] = None,
        edge_features: Optional[torch.Tensor] = None,
        input_vectors: Optional[torch.Tensor] = None,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        """Encode either relational tensors or raw vector sets onto S^{d-1}."""
        if input_vectors is not None:
            if node_features is not None or edge_features is not None:
                raise ValueError("Pass either input_vectors OR (node_features, edge_features), not both.")
            node_features, edge_features = lift_vector_set_to_relational(
                input_vectors, eps=self.config.norm_eps
            )
        if node_features is None or edge_features is None:
            raise ValueError("Must supply either input_vectors or both node_features and edge_features.")

        x = safe_unit_norm(self.in_node_proj(node_features) @ self.had_mat, dim=-1, eps=self.config.norm_eps)
        if (
            self.config.use_existential_2hop_lift
            and self.edge_stem_gate is not None
            and self.edge_stem_up is not None
        ):
            edge_lifted = existential_2hop_triangle_lift(edge_features)
            edge_conj = F.silu(self.edge_stem_gate(edge_lifted)) * self.edge_stem_up(edge_lifted)
            edge_init = safe_unit_norm(self.in_edge_proj(edge_conj) @ self.had_edge, dim=-1, eps=self.config.norm_eps)
        else:
            edge_init = safe_unit_norm(self.in_edge_proj(edge_features) @ self.had_edge, dim=-1, eps=self.config.norm_eps)
        edge = edge_init

        last_det = torch.zeros((), device=x.device, dtype=x.dtype)
        for blk in self.blocks:
            x, edge, det_g = blk(x, edge, edge_init=edge_init)
            last_det = det_g.mean()

        # Permutation-invariant multi-moment spherical readout
        bsz, seq, de = edge.shape[0], edge.shape[1], edge.shape[-1]
        edge_flat = edge.reshape(bsz, seq * seq, de)
        e_mean = edge_flat.mean(dim=1)
        e_max = edge_flat.amax(dim=1)
        e_w = F.softmax(self.edge_attn_gate(edge_flat), dim=1)
        e_attn = (e_w * edge_flat).sum(dim=1)
        e_read = self.edge_readout_proj(torch.cat((e_mean, e_max, e_attn), dim=-1))

        if self.config.use_node_readout and self.node_readout_proj is not None and self.node_readout_alpha is not None:
            n_read = self.node_readout_proj(torch.cat((x.mean(dim=1), x.amax(dim=1)), dim=-1))
            readout = e_read + torch.tanh(self.node_readout_alpha) * n_read
        else:
            readout = e_read
        pooled = safe_unit_norm(readout @ self.had_mat, dim=-1, eps=self.config.norm_eps)
        return pooled, x, edge, last_det

    def forward(
        self,
        node_features: Optional[torch.Tensor] = None,
        edge_features: Optional[torch.Tensor] = None,
        input_vectors: Optional[torch.Tensor] = None,
        labels: Optional[torch.Tensor] = None,
        return_dict: bool = True,
    ) -> CaelisOutput | tuple[torch.Tensor, ...]:
        pooled, node_emb, edge_emb, det_mean = self.encode_relational(
            node_features=node_features,
            edge_features=edge_features,
            input_vectors=input_vectors,
        )
        w = safe_unit_norm(self.cls_weight, dim=-1, eps=self.config.norm_eps)
        logits = torch.clamp(self.cls_scale, 1.0, 20.0) * (pooled @ w.transpose(0, 1))

        loss = None
        if labels is not None:
            loss = F.cross_entropy(logits, labels)

        if not return_dict:
            out = (logits, pooled, node_emb, edge_emb, det_mean)
            return (loss,) + out if loss is not None else out

        return CaelisOutput(
            logits=logits,
            pooled_embedding=pooled,
            node_embeddings=node_emb,
            edge_embeddings=edge_emb,
            cayley_det_mean=det_mean,
            loss=loss,
        )


CaelisModel.register_for_auto_class("AutoModel")
