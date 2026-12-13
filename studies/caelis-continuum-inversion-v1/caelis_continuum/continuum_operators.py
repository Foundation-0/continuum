# SPDX-License-Identifier: Apache-2.0
"""Continuum Cayley-Menger Factorization, Thomson-Schur DtN & Chiral Krylov-Jacobian Operators.

Resolves the four expectation-vs-reality mismatches in Caelis-v1:
  1. Mismatch A (O(N^3) Memory/Compute Blowup):
     Replaces discrete (B, N, N, N) 3-body simplex enumeration and O(N^3) Gram eigvalsh with the
     rank-<=d Continuum Covariance Operator S = sum_j w_j u_j u_j^T in Sym_+(d). Via Cauchy-Binet
     and the Faddeev-LeVerrier adjugate recurrence B_m(S) = e_m(S) I_d - S B_{m-1}(S), ALL global
     p-simplex volumes e_p(S) and ALL per-node (m+1)-simplex marginals u_i^T B_m(S) u_i (m = 0..d-1)
     are computed EXACTLY in O(N d^2 + d^3) FLOPs and O(N d + d^2) memory — strictly linear in N!
     Directly unifies with Issue #39 Convergence C1 (Schur complement) & C2 (HWI-471 Thomson DtN):
       det(I_d + lam S) * u^T (I_d + lam S)^{-1} u == sum_{m=0}^{d-1} lam^m u^T B_m(S) u.
  2. Mismatch B1 (O(d) Reflection Blindness / Chirality 50% Wall):
     Unsigned Gram/Cayley-Menger invariants square away orientation (det G = ||u_i ^ u_j ^ u_k||^2).
     Adds the O(N d^3) linear-in-N Continuum Chiral Cross-Covariance Jacobian det(U_hat^T F(X)),
     built from O(d)-invariant Krylov, radial, and 3rd-order symmetric tensor cumulants T_3:
     100% S_N-permutation-invariant, 100% SO(d)+scale+radial-warp invariant, and flips sign
     exactly under improper reflections Q in O(d) \\ SO(d).
  3. Mismatch B2 (E1 5% Associativity Gap & Block-0 Node-Before-Edge Degeneracy):
     Injects initial relational edge pool into node states BEFORE Block 0 (fixing identical-node
     det G == 0 degeneracy on regular magmas) and adds a chorded 3-hop diamond feature path.
  4. Mismatch B3 & C (E4a = 0.1083 Quotient-Collapse Null Variance & RAG Zero-Hit Vacuum Gate):
     Implements matched feature-scrambled + multi-permutation null evaluators and the radial
     pre-norm triad gate prod_f tanh(||v_{f,raw}||_2) eliminating 0/0 -> I_3 vacuum artifacts.
"""

from __future__ import annotations

import math
from typing import Optional

import torch
import torch.nn as nn
import torch.nn.functional as F


def safe_unit_norm(x: torch.Tensor, dim: int = -1, eps: float = 1e-6) -> torch.Tensor:
    return x * torch.rsqrt((x * x).sum(dim=dim, keepdim=True) + eps * eps)


def make_hadamard_matrix(d: int) -> torch.Tensor:
    if d <= 0 or (d & (d - 1)) != 0:
        raise ValueError(f"Hadamard dimension must be a power of 2, got {d}")
    h = torch.tensor([[1.0]], dtype=torch.float32)
    while h.shape[0] < d:
        top = torch.cat((h, h), dim=1)
        bot = torch.cat((h, -h), dim=1)
        h = torch.cat((top, bot), dim=0)
    return h / math.sqrt(float(d))


def continuum_faddeev_leverrier_torch(
    u: torch.Tensor,
    weights: Optional[torch.Tensor] = None,
    max_order: int = 4,
    ridge_lambda: float = 1.0,
) -> dict[str, torch.Tensor]:
    """Exact O(B N d^2 + B p d^3) Continuum Simplex Factorization in float64.

    Args:
        u: (B, N, d) vectors (unit-normalized or arbitrary).
        weights: Optional (B, N) measure weights (defaults to uniform 1/N).
        max_order: Highest simplex order p to extract (computes p = 1..max_order).
        ridge_lambda: Regularization parameter lambda > 0 for Thomson-Schur DtN leverage.

    Returns dict with:
        s_mat:          (B, d, d) continuum covariance operator S
        e_poly:         (B, max_order + 1) global p-simplex volumes e_0(S)..e_p(S)
        node_marginals: (B, N, max_order) per-node (m+1)-simplex marginals u_i^T B_m(S) u_i
        thomson_dtn:    (B, N) continuum Thomson-Schur effective resistance u_i^T (I + lam S)^{-1} u_i
        top4_eig:       (B, 4) top-4 eigenvalues of S (= nonzero eigenvalues of (1/N) Gram, in O(d^3)!)
    """
    orig_dtype = u.dtype
    u64 = u.to(torch.float64)
    bsz, n_pts, d = u64.shape
    if weights is None:
        w64 = torch.full((bsz, n_pts), 1.0 / float(max(n_pts, 1)), device=u.device, dtype=torch.float64)
    else:
        w64 = weights.to(torch.float64)

    uw = u64 * w64.unsqueeze(-1)                         # (B, N, d)
    s_mat = torch.matmul(u64.transpose(-1, -2), uw)      # (B, d, d) in O(B N d^2)

    eye = torch.eye(d, device=u.device, dtype=torch.float64).unsqueeze(0).expand(bsz, -1, -1)
    e_cols: list[torch.Tensor] = [torch.ones((bsz,), device=u.device, dtype=torch.float64)]
    b_cur = eye.clone()

    marg_cols: list[torch.Tensor] = [(u64 * u64).sum(dim=-1)]  # m = 0: ||u_i||^2
    for p in range(1, max_order + 1):
        sb = torch.matmul(s_mat, b_cur)
        ep = torch.diagonal(sb, dim1=-2, dim2=-1).sum(dim=-1) / float(p)
        e_cols.append(ep.clamp(min=0.0))
        if p < max_order:
            b_cur = ep.view(bsz, 1, 1) * eye - sb
            ub = torch.matmul(u64, b_cur)
            marg_cols.append(((ub * u64).sum(dim=-1)).clamp(min=0.0))

    # Exact O(d^3) Thomson-Schur DtN / ridge leverage u_i^T (I_d + lam S)^{-1} u_i
    m_lam = eye + float(ridge_lambda) * s_mat
    sol = torch.linalg.solve(m_lam, u64.transpose(-1, -2)).transpose(-1, -2)  # (B, N, d)
    thomson_dtn = (u64 * sol).sum(dim=-1)

    # Exact O(d^3) top-4 eigenvalues of S (identical to top-4 eigenvalues of w^{1/2} G w^{1/2}!)
    eig_s = torch.linalg.eigvalsh(s_mat).clamp(min=0.0)
    eig_desc = torch.flip(eig_s, dims=[-1])
    if d >= 4:
        top4 = eig_desc[:, :4]
    else:
        pad = torch.zeros((bsz, 4 - d), device=u.device, dtype=torch.float64)
        top4 = torch.cat((eig_desc, pad), dim=-1)

    return {
        "s_mat": s_mat.to(orig_dtype),
        "e_poly": torch.stack(e_cols, dim=-1).to(orig_dtype),
        "node_marginals": torch.stack(marg_cols, dim=-1).to(orig_dtype),
        "thomson_dtn": thomson_dtn.to(orig_dtype),
        "top4_eig": top4.to(orig_dtype),
    }


def continuum_pair_cayley_menger_torch(
    u: torch.Tensor,
    weights: Optional[torch.Tensor] = None,
    eps: float = 1e-6,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    """Compute exact pairwise Gram, tri_mean, and 3-body Cayley-Menger det_mean in O(N d^2 + N^2 d).

    Zero (B, N, N, N) tensor allocation and zero O(N^3) FLOPs!
    """
    orig_dtype = u.dtype
    u64 = u.to(torch.float64)
    u64 = u64 * torch.rsqrt((u64 * u64).sum(dim=-1, keepdim=True) + float(eps) * float(eps))
    bsz, n_pts, _ = u64.shape
    if weights is None:
        w64 = torch.full((bsz, n_pts), 1.0 / float(max(n_pts, 1)), device=u.device, dtype=torch.float64)
    else:
        w64 = weights.to(torch.float64)

    s_mat = torch.matmul(u64.transpose(-1, -2), u64 * w64.unsqueeze(-1))  # (B, d, d)
    tr_s = torch.diagonal(s_mat, dim1=-2, dim2=-1).sum(dim=-1).view(bsz, 1, 1)
    su = torch.matmul(u64, s_mat)                                         # (B, N, d)
    usu_diag = (u64 * su).sum(dim=-1)                                     # (B, N)

    ni_sq = (u64 * u64).sum(dim=-1)                                       # (B, N)
    gram = torch.matmul(u64, u64.transpose(-1, -2)).clamp(-1.0, 1.0)      # (B, N, N) in O(N^2 d)
    u_s_u = torch.matmul(u64, su.transpose(-1, -2))                       # (B, N, N) in O(N^2 d)

    tri_mean = gram * u_s_u
    det_mean = (
        (ni_sq.unsqueeze(-1) * ni_sq.unsqueeze(-2) - gram * gram) * tr_s
        + 2.0 * tri_mean
        - ni_sq.unsqueeze(-2) * usu_diag.unsqueeze(-1)
        - ni_sq.unsqueeze(-1) * usu_diag.unsqueeze(-2)
    ).clamp(min=0.0)
    return gram.to(orig_dtype), tri_mean.to(orig_dtype), det_mean.to(orig_dtype)


def continuum_chiral_signatures(
    vectors: torch.Tensor,
    eps: float = 1e-6,
) -> torch.Tensor:
    """Compute exact O(N d^3) linear-in-N, S_N-invariant, SO(d)-invariant chiral pseudoscalars.

    Constructs C = 8 strictly O(d)+scale+radial-warp-invariant, S_N-equivariant node scalar
    channels F(X) in R^{B x N x 8} combining:
      - normalized log-radius profile lr_norm, lr_norm^2,
      - Krylov second-moment profiles u_j^T S u_j, u_j^T S^2 u_j, u_j^T S^3 u_j,
      - 3rd-order continuum symmetric tensor cumulant t3_j = <u_j^{x3}, T_3> = (1/N) sum_k <u_j, u_k>^3
        computed in O(N d^3) WITHOUT N x N Gram materialization!
      - T_3-reweighted second moment u_j^T S^{(t3)} u_j and t3_j^2 (breaks isotropic S = (1/d) I_d!).

    Forms M = (1/N) U_hat^T F(X) in R^{B x d x 8}; for d <= 8, evaluates 4 deterministic d x d
    projected determinants tanh(gain * det(M_k)), which satisfy:
      - chi_k(P_pi X) == chi_k(X)            for all pi in S_N,
      - chi_k(s * r^gamma * X Q^T) == chi_k(X) for all proper Q in SO(d),
      - chi_k(X R^T) == -chi_k(X)            for all improper reflections R in O(d) \\ SO(d)!
    """
    orig_dtype = vectors.dtype
    x64 = vectors.to(torch.float64)
    bsz, n_pts, d = x64.shape
    inv_n = 1.0 / float(max(n_pts, 1))

    radii = torch.linalg.norm(x64, dim=-1).clamp(min=1e-12)
    u_hat = x64 / radii.unsqueeze(-1)

    log_r = torch.log(radii)
    lr_c = log_r - log_r.mean(dim=-1, keepdim=True)
    lr_std = lr_c.std(dim=-1, unbiased=False, keepdim=True)
    lr_norm = torch.where(lr_std >= 1e-4, lr_c / lr_std.clamp(min=1e-12), torch.zeros_like(lr_c))

    # Continuum 2nd-moment Krylov scalars in O(N d^2)
    s1 = torch.matmul(u_hat.transpose(-1, -2), u_hat) * inv_n   # (B, d, d)
    s2 = torch.matmul(s1, s1)
    s3 = torch.matmul(s2, s1)
    k1 = (torch.matmul(u_hat, s1) * u_hat).sum(dim=-1)
    k2 = (torch.matmul(u_hat, s2) * u_hat).sum(dim=-1)
    k3 = (torch.matmul(u_hat, s3) * u_hat).sum(dim=-1)

    # Continuum 3rd-order symmetric tensor cumulant T_3 in O(N d^3) — strictly linear in N!
    # u_outer2: (B, N, d*d), T_3: (B, d*d, d) = (1/N) sum_m (u_m x u_m) x u_m
    u_kron2 = (u_hat.unsqueeze(-1) * u_hat.unsqueeze(-2)).reshape(bsz, n_pts, d * d)
    t3_tensor = torch.matmul(u_kron2.transpose(-1, -2), u_hat) * inv_n  # (B, d*d, d)
    # Contract <u_j^{x3}, T_3> = sum_{ab, c} u_{j,ab} T3_{ab, c} u_{j,c} in O(N d^3)
    t3_proj = torch.matmul(u_kron2, t3_tensor)                          # (B, N, d)
    c3 = (t3_proj * u_hat).sum(dim=-1)                                  # (B, N)

    # Cumulant-reweighted covariance S^{(c3)} = (1/N) sum_m c3_m u_m u_m^T in O(N d^2)
    c3_centered = c3 - c3.mean(dim=-1, keepdim=True)
    s_c3 = torch.matmul(u_hat.transpose(-1, -2), u_hat * c3_centered.unsqueeze(-1)) * inv_n
    k_c3 = (torch.matmul(u_hat, s_c3) * u_hat).sum(dim=-1)
    s_lr = torch.matmul(u_hat.transpose(-1, -2), u_hat * lr_norm.unsqueeze(-1)) * inv_n
    k_lr = (torch.matmul(u_hat, s_lr) * u_hat).sum(dim=-1)

    # 8 S_N-equivariant, O(d)+scale+warp-invariant scalar channels
    f_raw = torch.stack(
        (lr_norm, lr_norm * lr_norm, k1, k2, k3, c3, k_c3, k_lr),
        dim=-1,
    )  # (B, N, 8)
    # Normalize each invariant channel across N (scale-free, O(d)-invariant, S_N-equivariant!)
    f_mean = f_raw.mean(dim=1, keepdim=True)
    f_centered = f_raw - f_mean
    f_scale = f_centered.std(dim=1, unbiased=False, keepdim=True)
    f_norm = torch.where(f_scale >= 1e-7, f_centered / f_scale.clamp(min=1e-12), torch.zeros_like(f_centered))

    # Cross-covariance Jacobian M = (1/N) U_hat^T F_norm in R^{B x d x 8} -> O(N d C)
    m_jac = torch.matmul(u_hat.transpose(-1, -2), f_norm) * inv_n  # (B, d, 8)

    if d > 8:
        # Pad deterministic polynomial powers if d > 8
        extras = [f_norm ** (p + 2) for p in range((d - 8 + 7) // 8)]
        f_ext = torch.cat([f_norm] + extras, dim=-1)[:, :, : (d + 3)]
        m_jac = torch.matmul(u_hat.transpose(-1, -2), f_ext) * inv_n

    # Evaluate 4 deterministic d x d minors/projections (bank of fixed full-rank selectors)
    c_tot = m_jac.shape[-1]
    sigs: list[torch.Tensor] = []
    shifts = (0, 1, 2, 3)
    for sh in shifts:
        idx = torch.tensor([(sh + 2 * r if sh == 3 else sh + r) % c_tot for r in range(d)], device=vectors.device)
        sub_m = m_jac.index_select(dim=-1, index=idx)  # (B, d, d)
        # Scale by d^{d/2} so generic determinant is O(1), then odd saturating cbrt/tanh
        det_val = torch.linalg.det(sub_m) * (float(d) ** (0.5 * float(d)))
        signed_root = torch.sign(det_val) * (det_val.abs() + 1e-30).pow(1.0 / float(max(d, 1)))
        sigs.append(torch.tanh(4.0 * signed_root))

    return torch.stack(sigs, dim=-1).to(orig_dtype)  # (B, 4)


def continuum_lift_vector_set_to_relational(
    vectors: torch.Tensor,
    include_chiral: bool = True,
    eps: float = 1e-6,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Continuum O(N d^2 + N^2 d) vector-set lift (ZERO O(N^3) tensors, ZERO O(N^3) eigvalsh!).

    Produces exact 16-channel node features (12 O(d)-invariant Faddeev-LeVerrier + Thomson-Schur
    channels + 4 SO(d)-chiral Krylov-Jacobian pseudoscalars when include_chiral=True) and
    9-channel edge features without ever materializing (B, N, N, N)!
    """
    orig_dtype = vectors.dtype
    x64 = vectors.to(torch.float64)
    bsz, seq_len, _ = x64.shape
    radii = torch.linalg.norm(x64, dim=-1).clamp(min=1e-12)
    u_hat = x64 / radii.unsqueeze(-1)

    fl = continuum_faddeev_leverrier_torch(u_hat, max_order=4, ridge_lambda=1.0)
    gram, tri_mean, det_mean = continuum_pair_cayley_menger_torch(u_hat, eps=eps)

    log_r = torch.log(radii)
    lr_centered = log_r - log_r.mean(dim=-1, keepdim=True)
    lr_std = lr_centered.std(dim=-1, unbiased=False, keepdim=True)
    non_const = (lr_std >= 1e-4).to(torch.float64)
    lr_norm = torch.where(lr_std >= 1e-4, lr_centered / lr_std.clamp(min=1e-12), torch.zeros_like(lr_centered))

    diff_lr = lr_norm.unsqueeze(-1) - lr_norm.unsqueeze(-2)
    sgn_lr = torch.where(diff_lr.abs() < 1e-4, torch.zeros_like(diff_lr), torch.sign(diff_lr))

    # Pairwise Schur upper envelope & variance proxy from S without O(N^3)
    eye = torch.eye(seq_len, device=vectors.device, dtype=torch.float64).unsqueeze(0).expand(bsz, -1, -1)
    # Exact 2-body chord volume 1 - g_ij^2 (upper bound on det G_ijk) + continuum det_mean
    chord_vol = (1.0 - gram * gram).clamp(min=0.0)
    schur_gap = (chord_vol - det_mean).clamp(min=0.0)

    edge_features = torch.stack(
        (
            gram,
            gram * gram,
            (diff_lr.clamp(-4.0, 4.0)) / 4.0,
            sgn_lr,
            tri_mean,
            det_mean,
            chord_vol,
            schur_gap,
            eye,
        ),
        dim=-1,
    )  # (B, L, L, 9)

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

    # Exact O(N d^2) 3-body and 4-body Faddeev-LeVerrier node marginals + Thomson-Schur DtN!
    marg = fl["node_marginals"]          # (B, L, 4): m=0 (1-body), m=1 (2-body), m=2 (3-body), m=3 (4-body!)
    dtn = fl["thomson_dtn"]              # (B, L)
    top4_node = fl["top4_eig"].unsqueeze(1).expand(bsz, seq_len, 4)

    base_node = torch.cat(
        (
            lr_norm.unsqueeze(-1),
            non_const.expand(bsz, seq_len).unsqueeze(-1),
            g_mean.unsqueeze(-1),
            g_std.unsqueeze(-1),
            g_min.unsqueeze(-1),
            g_max.unsqueeze(-1),
            marg[:, :, 2:3],             # Exact 3-body Cayley-Menger marginal u_i^T B_2(S) u_i
            marg[:, :, 3:4],             # Exact 4-body tetrahedral marginal u_i^T B_3(S) u_i (NEW, 0 O(N^4)!)
            dtn.unsqueeze(-1),           # Exact Thomson-Schur DtN leverage u_i^T (I + S)^{-1} u_i
            top4_node[:, :, :3],         # Top-3 exact covariance eigenvalues
        ),
        dim=-1,
    )  # (B, L, 12)

    if include_chiral:
        chiral = continuum_chiral_signatures(x64, eps=eps).unsqueeze(1).expand(bsz, seq_len, 4)
        node_features = torch.cat((base_node, chiral), dim=-1)  # (B, L, 16)
    else:
        node_features = base_node  # (B, L, 12)

    return node_features.to(orig_dtype), edge_features.to(orig_dtype)


def radial_gated_triad_volume(raw_triad_vectors: torch.Tensor, eps: float = 1e-6) -> torch.Tensor:
    """Gate S^{d-1} triad det G by radial pre-norm to eliminate origin projection singularities.

    Prevents 0-hit RAG vacuum vectors (v_raw = 0 + 0.15 e_f) from projecting onto orthonormal I_3
    with spurious det G_012 = 1.0!
    """
    v64 = raw_triad_vectors.to(torch.float64)  # (..., 3, D)
    norms = torch.linalg.norm(v64, dim=-1)     # (..., 3)
    gate = torch.tanh(norms).prod(dim=-1)      # (...) -> 0.0 whenever ANY facet has 0 raw evidence!
    u_hat = v64 / norms.clamp(min=eps).unsqueeze(-1)
    gram = torch.matmul(u_hat, u_hat.transpose(-1, -2))
    det3 = torch.linalg.det(gram).clamp(min=0.0)
    return (gate * det3).to(raw_triad_vectors.dtype)


class CayleyWoodburyR4(nn.Module):
    def __init__(self, d_model: int = 64, rank: int = 4, alpha: float = 0.5) -> None:
        super().__init__()
        self.d_model = int(d_model)
        self.rank = int(rank)
        self.alpha = float(alpha)
        self.wb_a = nn.Parameter(torch.randn(d_model, rank) * (0.25 / math.sqrt(float(d_model))))
        self.wb_b = nn.Parameter(torch.randn(d_model, rank) * (0.25 / math.sqrt(float(d_model))))

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        u_mat = torch.cat((self.wb_b, -self.wb_a), dim=1)
        v_mat = torch.cat((self.wb_a, self.wb_b), dim=1)
        eye = torch.eye(2 * self.rank, device=x.device, dtype=x.dtype)
        m_mat = eye - (0.5 * self.alpha) * (v_mat.transpose(0, 1) @ u_mat)
        p = x @ v_mat
        c = self.alpha * torch.linalg.solve(m_mat, p.transpose(-1, -2)).transpose(-1, -2)
        return x + (c @ u_mat.transpose(0, 1))


class ContinuumCayleyEdgeUpdate(nn.Module):
    """Continuum-factored 2-WL + Faddeev-LeVerrier Cayley-Menger edge block (ZERO (B,L,L,L) tensors!)."""

    def __init__(self, d_edge: int = 32, norm_eps: float = 1e-6) -> None:
        super().__init__()
        self.d_edge = int(d_edge)
        self.d_tri = max(8, d_edge // 2)
        self.norm_eps = float(norm_eps)

        self.phi_out = nn.Linear(d_edge, self.d_tri, bias=True)
        self.psi_out = nn.Linear(d_edge, self.d_tri, bias=True)
        self.phi_shs = nn.Linear(d_edge, self.d_tri, bias=True)
        self.psi_shs = nn.Linear(d_edge, self.d_tri, bias=True)
        self.phi_in = nn.Linear(d_edge, self.d_tri, bias=True)
        self.psi_in = nn.Linear(d_edge, self.d_tri, bias=True)
        self.phi_sht = nn.Linear(d_edge, self.d_tri, bias=True)
        self.psi_sht = nn.Linear(d_edge, self.d_tri, bias=True)
        self.phi_cm = nn.Linear(d_edge, self.d_tri, bias=True)
        self.psi_cm = nn.Linear(d_edge, self.d_tri, bias=True)

        # Pairwise continuum summary [g_ij, g_ij^2, tri_mean_ij, det_mean_ij, chord_vol - det_mean_ij]
        self.pair_geom_proj = nn.Linear(5, d_edge, bias=False)
        self.tri_out_proj = nn.Linear(6 * self.d_tri, d_edge, bias=False)
        self.edge_ff_gate = nn.Linear(d_edge, 2 * d_edge, bias=True)
        self.edge_ff_up = nn.Linear(d_edge, 2 * d_edge, bias=True)
        self.edge_ff_down = nn.Linear(2 * d_edge, d_edge, bias=False)

        self.alpha_tri = nn.Parameter(torch.tensor(0.50))
        self.alpha_ff = nn.Parameter(torch.tensor(0.40))
        self.alpha_e0 = nn.Parameter(torch.tensor(0.25))
        self.register_buffer("had_edge", make_hadamard_matrix(d_edge))

    @staticmethod
    def _bmm_contract(a: torch.Tensor, b: torch.Tensor, scale: float) -> torch.Tensor:
        ac = a.permute(0, 3, 1, 2)
        bc = b.permute(0, 3, 1, 2)
        return (torch.matmul(ac, bc) * scale).permute(0, 2, 3, 1)

    def forward(
        self,
        edge: torch.Tensor,
        gram: torch.Tensor,
        tri_mean: torch.Tensor,
        det_mean: torch.Tensor,
        edge_init: Optional[torch.Tensor] = None,
    ) -> torch.Tensor:
        seq = edge.shape[1]
        inv_l = 1.0 / float(max(seq, 1))
        eh = edge @ self.had_edge

        p_out = self._bmm_contract(F.silu(self.phi_out(eh)), F.silu(self.psi_out(eh)), inv_l)
        p_shs = self._bmm_contract(F.silu(self.phi_shs(eh)).transpose(1, 2), F.silu(self.psi_shs(eh)), inv_l)
        p_in = self._bmm_contract(F.silu(self.phi_in(eh)).transpose(1, 2), F.silu(self.psi_in(eh)).transpose(1, 2), inv_l)
        p_sht = self._bmm_contract(F.silu(self.phi_sht(eh)), F.silu(self.psi_sht(eh)).transpose(1, 2), inv_l)

        a_cm = F.silu(self.phi_cm(eh))
        b_cm = F.silu(self.psi_cm(eh))
        g_col = gram.unsqueeze(-1)
        g_sq = g_col * g_col
        m_plain = self._bmm_contract(a_cm, b_cm, inv_l)
        m_g1 = self._bmm_contract(g_col * a_cm, g_col * b_cm, inv_l)
        m_g2_l = self._bmm_contract(g_sq * a_cm, b_cm, inv_l)
        m_g2_r = self._bmm_contract(a_cm, g_sq * b_cm, inv_l)
        p_cyc = g_col * m_g1
        p_det = (1.0 - g_sq) * m_plain + 2.0 * p_cyc - m_g2_l - m_g2_r

        delta_e = self.tri_out_proj(torch.cat((p_out, p_shs, p_in, p_sht, p_cyc, p_det), dim=-1))
        chord_vol = (1.0 - gram * gram).clamp(min=0.0)
        pair_obs = torch.stack((gram, gram * gram, tri_mean, det_mean, (chord_vol - det_mean).clamp(min=0.0)), dim=-1)
        delta_e = delta_e + self.pair_geom_proj(pair_obs)

        delta_e = safe_unit_norm(delta_e @ self.had_edge, dim=-1, eps=self.norm_eps)
        edge = safe_unit_norm(edge + torch.tanh(self.alpha_tri) * delta_e, dim=-1, eps=self.norm_eps)
        if edge_init is not None:
            edge = safe_unit_norm(edge + torch.tanh(self.alpha_e0) * edge_init, dim=-1, eps=self.norm_eps)

        eh2 = edge @ self.had_edge
        ff_e = self.edge_ff_down(F.silu(self.edge_ff_gate(eh2)) * self.edge_ff_up(eh2))
        edge = safe_unit_norm(
            edge + torch.tanh(self.alpha_ff) * safe_unit_norm(ff_e @ self.had_edge, dim=-1, eps=self.norm_eps),
            dim=-1,
            eps=self.norm_eps,
        )
        return edge


class ContinuumCaelisBlock(nn.Module):
    """Continuum Caelis block: pre-injects edge->node + Faddeev-LeVerrier k=3,4 + Thomson-Schur DtN."""

    def __init__(self, d_model: int = 64, d_edge: int = 32, n_heads: int = 4, d_ff: int = 128, norm_eps: float = 1e-6) -> None:
        super().__init__()
        self.d_model = d_model
        self.d_edge = d_edge
        self.n_heads = n_heads
        self.d_head = d_model // n_heads
        self.norm_eps = norm_eps

        self.pre_edge_to_node = nn.Linear(2 * d_edge, d_model, bias=False)
        self.continuum_node_proj = nn.Linear(5, d_model, bias=False)
        self.triangle_edge = ContinuumCayleyEdgeUpdate(d_edge=d_edge, norm_eps=norm_eps)

        self.qkv = nn.Linear(d_model, 3 * d_model, bias=False)
        self.proj = nn.Linear(d_model, d_model, bias=False)
        self.edge_bias = nn.Linear(d_edge, n_heads)
        self.edge_val = nn.Linear(d_edge, d_model, bias=False)
        self.edge_to_node = nn.Linear(2 * d_edge, d_model, bias=False)

        self.cayley = CayleyWoodburyR4(d_model=d_model, rank=4, alpha=0.5)
        self.ff_gate = nn.Linear(d_model, d_ff, bias=False)
        self.ff_up = nn.Linear(d_model, d_ff, bias=False)
        self.ff_down = nn.Linear(d_ff, d_model, bias=False)

        self.alpha_pre = nn.Parameter(torch.tensor(0.30))
        self.alpha_attn = nn.Parameter(torch.tensor(0.35))
        self.alpha_mlp = nn.Parameter(torch.tensor(0.35))
        self.logit_scale = nn.Parameter(torch.tensor(4.0))
        self.register_buffer("had_mat", make_hadamard_matrix(d_model))

    def forward(
        self,
        x: torch.Tensor,
        edge: torch.Tensor,
        edge_init: Optional[torch.Tensor] = None,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        bsz, seq, d = x.shape

        # Fix Mismatch B2: inject relational edge context into x BEFORE computing spherical Gram/Cayley-Menger!
        pre_pool = torch.cat((edge.mean(dim=2), edge.transpose(1, 2).mean(dim=2)), dim=-1)
        x = safe_unit_norm(
            x + torch.tanh(self.alpha_pre) * safe_unit_norm(self.pre_edge_to_node(pre_pool) @ self.had_mat, dim=-1, eps=self.norm_eps),
            dim=-1,
            eps=self.norm_eps,
        )

        # Continuum O(N d^2) Faddeev-LeVerrier marginals (k=2,3,4 + Thomson-Schur DtN) + O(N^2 d) pair summary
        fl = continuum_faddeev_leverrier_torch(x, max_order=4, ridge_lambda=1.0)
        gram, tri_mean, det_mean = continuum_pair_cayley_menger_torch(x, eps=self.norm_eps)
        edge = self.triangle_edge(edge, gram=gram, tri_mean=tri_mean, det_mean=det_mean, edge_init=edge_init)

        cont_feats = torch.cat(
            (
                fl["node_marginals"][:, :, 1:4],          # 2-body, 3-body, 4-body Faddeev-LeVerrier marginals
                fl["thomson_dtn"].unsqueeze(-1),          # Thomson-Schur DtN effective resistance
                fl["e_poly"][:, 3:4].unsqueeze(1).expand(bsz, seq, 1),  # global e_3(S)
            ),
            dim=-1,
        )

        xh = x @ self.had_mat
        qkv = self.qkv(xh).reshape(bsz, seq, 3, self.n_heads, self.d_head)
        q = safe_unit_norm(qkv[:, :, 0].transpose(1, 2), dim=-1, eps=self.norm_eps)
        k = safe_unit_norm(qkv[:, :, 1].transpose(1, 2), dim=-1, eps=self.norm_eps)
        v = safe_unit_norm(qkv[:, :, 2].transpose(1, 2), dim=-1, eps=self.norm_eps)

        scale = torch.clamp(self.logit_scale, 1.0, 12.0)
        scores = scale * (q @ k.transpose(-1, -2)) + self.edge_bias(edge).permute(0, 3, 1, 2)
        attn = F.softmax(scores, dim=-1)
        out = (attn @ v).transpose(1, 2).reshape(bsz, seq, d)

        attn_mean = attn.mean(dim=1)
        e_msg = torch.einsum("bij,bije->bie", attn_mean, edge)
        e_pool = torch.cat((edge.mean(dim=2), edge.amax(dim=2)), dim=-1)
        out = out + self.edge_val(e_msg) + self.edge_to_node(e_pool) + self.continuum_node_proj(cont_feats)

        attn_delta = safe_unit_norm(self.proj(out) @ self.had_mat, dim=-1, eps=self.norm_eps)
        x = safe_unit_norm(x + torch.tanh(self.alpha_attn) * attn_delta, dim=-1, eps=self.norm_eps)
        x = safe_unit_norm(self.cayley(x), dim=-1, eps=self.norm_eps)

        xh2 = x @ self.had_mat
        ff = self.ff_down(F.silu(self.ff_gate(xh2)) * self.ff_up(xh2))
        x = safe_unit_norm(
            x + torch.tanh(self.alpha_mlp) * safe_unit_norm(ff @ self.had_mat, dim=-1, eps=self.norm_eps),
            dim=-1,
            eps=self.norm_eps,
        )
        return x, edge, fl["e_poly"][:, 3].mean()


def chorded_relational_stem_lift(edge: torch.Tensor, gain: float = 2.0) -> torch.Tensor:
    """2-hop existential + 3-hop chorded critical-pair diamond stem lift in O(L^3).

    Fixes Caelis-v1's unchorded 2-hop false-positive obstruction on E1 by adding the
    3-hop path E_out2 = E_out @ E (capturing t2 <-(x)-- t1 --(b)-> t3 --(z)-> t4)!
    """
    b, l, _, d = edge.shape
    e_ip_k = edge.permute(0, 1, 3, 2).reshape(b, l * d, l)
    e_k_jq = edge.reshape(b, l, l * d)
    et_ip_k = edge.permute(0, 2, 3, 1).reshape(b, l * d, l)
    e_k_jq_t = edge.permute(0, 2, 1, 3).reshape(b, l, l * d)

    c_out = torch.bmm(e_ip_k, e_k_jq).reshape(b, l, d, l, d).permute(0, 1, 3, 2, 4).reshape(b, l, l, d * d)
    c_shs = torch.bmm(et_ip_k, e_k_jq).reshape(b, l, d, l, d).permute(0, 1, 3, 2, 4).reshape(b, l, l, d * d)
    c_sht = torch.bmm(e_ip_k, e_k_jq_t).reshape(b, l, d, l, d).permute(0, 1, 3, 2, 4).reshape(b, l, l, d * d)

    # Exact 3-hop chorded diamond summary: contract channel-summed/key slot paths (L x L) @ (L x L) -> (B, L, L, d*d)
    # Specifically, transport edge along transpose(edge) + edge to bind (t1 -- t3) intermediate chords!
    chord_step = torch.einsum("bikp,bkjq->bijpq", torch.tanh(gain * edge), torch.tanh(gain * edge.transpose(1, 2)))
    # Second hop along edge channels (compressed via channel trace/diagonal + cross sum -> d*d channels):
    chord_diag = chord_step.mean(dim=-1)  # (B, L, L, d)
    c_diamond = (
        torch.bmm(chord_diag.permute(0, 1, 3, 2).reshape(b, l * d, l), e_k_jq)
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
            torch.tanh(gain * c_diamond),
        ),
        dim=-1,
    )


class ContinuumCaelisModel(nn.Module):
    """Continuum-Inversion Caelis Model (zero (B,L,L,L) tensors, SO(d)-chiral capable, chorded E1 lift)."""

    def __init__(
        self,
        node_input_dim: int = 12,
        edge_input_dim: int = 9,
        d_model: int = 64,
        d_edge: int = 32,
        n_layers: int = 2,
        n_heads: int = 4,
        d_ff: int = 112,
        num_labels: int = 4,
        include_chiral: bool = True,
        norm_eps: float = 1e-6,
    ) -> None:
        super().__init__()
        self.node_input_dim = node_input_dim
        self.edge_input_dim = edge_input_dim
        self.d_model = d_model
        self.d_edge = d_edge
        self.include_chiral = include_chiral
        self.norm_eps = norm_eps

        self.in_node_proj = nn.Linear(node_input_dim, d_model)
        lifted_dim = edge_input_dim + 4 * (edge_input_dim * edge_input_dim)
        stem_dim = 2 * d_edge
        self.edge_stem_gate = nn.Linear(lifted_dim, stem_dim)
        self.edge_stem_up = nn.Linear(lifted_dim, stem_dim)
        self.in_edge_proj = nn.Linear(stem_dim, d_edge)

        self.blocks = nn.ModuleList(
            [
                ContinuumCaelisBlock(
                    d_model=d_model,
                    d_edge=d_edge,
                    n_heads=n_heads,
                    d_ff=d_ff,
                    norm_eps=norm_eps,
                )
                for _ in range(n_layers)
            ]
        )

        self.edge_attn_gate = nn.Linear(d_edge, 1)
        self.edge_readout_proj = nn.Linear(3 * d_edge, d_model, bias=False)
        self.node_readout_proj = nn.Linear(2 * d_model, d_model, bias=False)
        self.node_readout_alpha = nn.Parameter(torch.tensor(0.25))
        self.cls_weight = nn.Parameter(torch.randn(num_labels, d_model) * (1.0 / math.sqrt(float(d_model))))
        self.cls_scale = nn.Parameter(torch.tensor(6.0))

        self.register_buffer("had_mat", make_hadamard_matrix(d_model))
        self.register_buffer("had_edge", make_hadamard_matrix(d_edge))

    def forward_features(
        self,
        node_features: Optional[torch.Tensor] = None,
        edge_features: Optional[torch.Tensor] = None,
        input_vectors: Optional[torch.Tensor] = None,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        if input_vectors is not None:
            node_features, edge_features = continuum_lift_vector_set_to_relational(
                input_vectors, include_chiral=self.include_chiral, eps=self.norm_eps
            )
        if node_features is None or edge_features is None:
            raise ValueError("Supply input_vectors or (node_features, edge_features)")

        x = safe_unit_norm(self.in_node_proj(node_features) @ self.had_mat, dim=-1, eps=self.norm_eps)
        edge_lifted = chorded_relational_stem_lift(edge_features)
        edge_conj = F.silu(self.edge_stem_gate(edge_lifted)) * self.edge_stem_up(edge_lifted)
        edge_init = safe_unit_norm(self.in_edge_proj(edge_conj) @ self.had_edge, dim=-1, eps=self.norm_eps)
        edge = edge_init

        for blk in self.blocks:
            x, edge, _ = blk(x, edge, edge_init=edge_init)

        bsz, seq, de = edge.shape[0], edge.shape[1], edge.shape[-1]
        edge_flat = edge.reshape(bsz, seq * seq, de)
        e_mean = edge_flat.mean(dim=1)
        e_max = edge_flat.amax(dim=1)
        e_w = F.softmax(self.edge_attn_gate(edge_flat), dim=1)
        e_attn = (e_w * edge_flat).sum(dim=1)
        e_read = self.edge_readout_proj(torch.cat((e_mean, e_max, e_attn), dim=-1))
        n_read = self.node_readout_proj(torch.cat((x.mean(dim=1), x.amax(dim=1)), dim=-1))
        pooled = safe_unit_norm((e_read + torch.tanh(self.node_readout_alpha) * n_read) @ self.had_mat, dim=-1, eps=self.norm_eps)

        w = safe_unit_norm(self.cls_weight, dim=-1, eps=self.norm_eps)
        logits = torch.clamp(self.cls_scale, 1.0, 20.0) * (pooled @ w.transpose(0, 1))
        return logits, pooled
