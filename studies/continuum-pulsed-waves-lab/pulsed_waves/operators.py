"""Seven empirical continuum wave operators and continuum geometric invariants.

Operators act on empirical continuum point clouds X in R^{N x d} representing
the empirical measure mu = (1/N) sum_{i=1}^N delta_{x_i} with second-moment
operator S(X) = (1/N) X^T X in Sym_+(d):

  1. W_a        : Wishart Mobius whitening pulse X -> X (S + a I)^{-1/2},
                  including exact fractional semigroup iterates W_a^{alpha}.
  2. D          : Heteroscedastic diagonal energy scaling X -> X diag(d^alpha).
  3. Q          : Isometric mixing pulses: exact rational Cayley SO(d),
                  Sylvester-Walsh Hadamard H_m (det = +-1), exact rational
                  circulant weighing CW(n, k), and improper reflection R in O(d)\\SO(d).
  4. P_sphere   : Hyperspheric radial-angular lift x_i -> x_i / max(||x_i||_2, eps).
  5. Pi_perp    : Strictly inductive background/hub orthoprojector X -> X (I - W^T W).
  6. G_sinkhorn : Log-mass gauge / symmetric Vande-Vate Sinkhorn barycenter pulse
                  (both feature-energy doubly-stochastic gauge and inductive kernel
                  dual-potential hub debiasing).
  7. A_asym     : Asymmetric sign-preserving rational soft-barrier semigroup
                  preserving sign(x) and zero strictly.

Zero bare asserts; pure NumPy/SciPy CPU float64 arithmetic.
"""

from __future__ import annotations

import math
from typing import Dict, Tuple

import numpy as np
from scipy.linalg import expm, logm

# Verified exact rational circulant weighing generators:
#   CW(4, 4)  : Q = W / 2, W^T W = 4 I_4
#   CW(7, 4)  : Q = W / 2, W^T W = 4 I_7
#   CW(13, 9) : Q = W / 3, W^T W = 9 I_13 (support = complement of Singer {0,1,3,9})
_CW4_ROW = (-1, 1, 1, 1)
_CW7_ROW = (1, 1, 0, 1, 0, 0, -1)
_CW13_ROW = (0, 0, 1, 0, 1, 1, 1, -1, -1, 0, 1, -1, 1)


def _as_cloud_f64(x: np.ndarray) -> np.ndarray:
    arr = np.asarray(x, dtype=np.float64)
    if arr.ndim != 2 or arr.shape[0] < 1 or arr.shape[1] < 1:
        raise ValueError(f"Expected 2D non-empty cloud (N, d), got shape {arr.shape}")
    if not np.all(np.isfinite(arr)):
        raise ValueError("Input continuum cloud contains non-finite values")
    return arr


def continuum_covariance(x: np.ndarray) -> np.ndarray:
    """Return empirical moment operator S(X) = (1/N) X^T X in float64."""
    arr = _as_cloud_f64(x)
    return (arr.T @ arr) / float(arr.shape[0])


# ---------------------------------------------------------------------------
# Operator 1: W_a — Wishart Mobius Whitening Pulse & Exact Semigroup
# ---------------------------------------------------------------------------


def mobius_eigenvalue_exact(lam0: np.ndarray, a: float, t: float) -> np.ndarray:
    """Exact closed-form Mobius iterate f_a^{(t)}(lam0) for f_a(lam) = lam / (lam + a).

    Satisfies exact semigroup law f_a^{(s)} o f_a^{(t)} = f_a^{(s + t)} for all
    real s, t >= 0 and all a > 0, with exact transcritical bifurcation at a_c = 1:
      - 0 < a < 1 : alive equalization limit lam_t -> 1 - a > 0
      - a == 1    : critical algebraic decay lam_t = lam0 / (1 + t * lam0)
      - a > 1     : exponential extinction lam_t ~ a^{-t} -> 0
    """
    if a <= 0.0:
        raise ValueError(f"Mobius ridge parameter a must be > 0, got {a}")
    if t < 0.0:
        raise ValueError(f"Pulse time t must be >= 0, got {t}")
    lam = np.asarray(lam0, dtype=np.float64)
    if t == 0.0:
        return lam.copy()
    if abs(a - 1.0) <= 1e-14:
        return lam / (1.0 + t * lam)
    at = float(a) ** float(t)
    coeff = (1.0 - at) / (1.0 - float(a))
    return lam / (at + coeff * lam)


def wishart_mobius_multiplier(s_mat: np.ndarray, a: float, alpha: float = 1.0) -> np.ndarray:
    """Compute symmetric PSD right-multiplier M_{a, alpha}(S) for W_a^{alpha}.

    For alpha = 1.0, M_{a, 1}(S) = (S + a I)^{-1/2}.
    For general alpha > 0, eigenvalues lam -> (a^alpha + ((1 - a^alpha)/(1 - a)) lam)^{-1/2}
    (or (1 + alpha * lam)^{-1/2} at a = 1), giving exact semigroup composition
    W_a^{alpha} o W_a^{beta} == W_a^{alpha + beta} on S!
    """
    if a <= 0.0:
        raise ValueError(f"a must be > 0, got {a}")
    if alpha < 0.0:
        raise ValueError(f"alpha must be >= 0, got {alpha}")
    sym = 0.5 * (s_mat + s_mat.T)
    eigvals, eigvecs = np.linalg.eigh(sym)
    lam = np.maximum(eigvals, 0.0)
    if alpha == 0.0:
        return np.eye(sym.shape[0], dtype=np.float64)
    if abs(alpha - 1.0) <= 1e-14:
        denom = lam + float(a)
    elif abs(a - 1.0) <= 1e-14:
        denom = 1.0 + float(alpha) * lam
    else:
        a_pow = float(a) ** float(alpha)
        coeff = (1.0 - a_pow) / (1.0 - float(a))
        denom = a_pow + coeff * lam
    inv_sqrt = 1.0 / np.sqrt(np.maximum(denom, 1e-300))
    return (eigvecs * inv_sqrt[None, :]) @ eigvecs.T


def wishart_mobius_pulse(x: np.ndarray, a: float = 0.15, alpha: float = 1.0) -> np.ndarray:
    """Apply Wishart Mobius whitening pulse X -> X M_{a, alpha}(S(X))."""
    arr = _as_cloud_f64(x)
    s_mat = continuum_covariance(arr)
    mult = wishart_mobius_multiplier(s_mat, a=a, alpha=alpha)
    return arr @ mult


def fit_wishart_mobius_operator(
    x_train: np.ndarray, a: float = 0.15, alpha: float = 1.0
) -> np.ndarray:
    """Fit inductive Wishart Mobius right-multiplier strictly on x_train."""
    s_train = continuum_covariance(x_train)
    return wishart_mobius_multiplier(s_train, a=a, alpha=alpha)


# ---------------------------------------------------------------------------
# Operator 2: D — Heteroscedastic Diagonal Energy Scaling
# ---------------------------------------------------------------------------


def diagonal_scale_pulse(x: np.ndarray, diag_scales: np.ndarray, alpha: float = 1.0) -> np.ndarray:
    """Apply heteroscedastic diagonal scaling X -> X diag(d_j^alpha)."""
    arr = _as_cloud_f64(x)
    scales = np.asarray(diag_scales, dtype=np.float64)
    if scales.ndim != 1 or scales.shape[0] != arr.shape[1]:
        raise ValueError(
            f"diag_scales shape {scales.shape} incompatible with feature dim {arr.shape[1]}"
        )
    if np.any(scales <= 0.0) or not np.all(np.isfinite(scales)):
        raise ValueError("diag_scales must be strictly positive and finite")
    powered = np.power(scales, float(alpha))
    return arr * powered[None, :]


# ---------------------------------------------------------------------------
# Operator 3: Q — Isometric Mixing Pulses (Cayley SO(d), Hadamard, CW, Reflection)
# ---------------------------------------------------------------------------


def cayley_so_chain_matrix(d: int, cos_num: int = 15, sin_num: int = -8, den: int = 17) -> np.ndarray:
    """Construct exact rational chained Pythagorean Givens rotation Q in SO(d).

    Uses two staggered layers of 2x2 rotations [[c, s], [-s, c]] where
    c = cos_num/den, s = sin_num/den, c^2 + s^2 = 1. Strictly det(Q) = +1.
    """
    if d < 2:
        raise ValueError(f"Dimension d must be >= 2, got {d}")
    if cos_num * cos_num + sin_num * sin_num != den * den:
        raise ValueError(f"Not a Pythagorean triple: {cos_num}^2 + {sin_num}^2 != {den}^2")
    c = float(cos_num) / float(den)
    s = float(sin_num) / float(den)
    q = np.eye(d, dtype=np.float64)
    for start in (0, 1):
        layer = np.eye(d, dtype=np.float64)
        for i in range(start, d - 1, 2):
            layer[i, i] = c
            layer[i, i + 1] = s
            layer[i + 1, i] = -s
            layer[i + 1, i + 1] = c
        q = q @ layer
    return q


def cayley_so3_matrix(p: float = 0.5, q_val: float = -1.0 / 3.0, r: float = 0.25) -> np.ndarray:
    """Construct exact Cayley rotation Q = (I - K)(I + K)^{-1} in SO(3).

    For rational (p, q_val, r), Q has exact rational entries, Q^T Q = I_3, det(Q) = +1.
    """
    k_mat = np.array(
        [
            [0.0, -r, q_val],
            [r, 0.0, -p],
            [-q_val, p, 0.0],
        ],
        dtype=np.float64,
    )
    eye = np.eye(3, dtype=np.float64)
    return np.linalg.solve(eye + k_mat, eye - k_mat)


def reflection_matrix(d: int, axis: int = 0) -> np.ndarray:
    """Construct exact improper reflection R in O(d) \\ SO(d) with det(R) = -1."""
    if d < 1:
        raise ValueError(f"Dimension d must be >= 1, got {d}")
    if not (0 <= axis < d):
        raise ValueError(f"axis {axis} out of bounds for d={d}")
    r = np.eye(d, dtype=np.float64)
    r[axis, axis] = -1.0
    return r


def hadamard_matrix(m: int, flip_first_row: bool = False) -> np.ndarray:
    """Normalized Sylvester-Walsh Hadamard matrix H_m in O(m).

    det(H_2) = -1; det(H_m) = +1 for power-of-two m >= 4.
    Setting flip_first_row=True negates row 0 to flip det(H_m) sign cleanly.
    """
    if m <= 0 or (m & (m - 1)) != 0:
        raise ValueError(f"Hadamard size must be a positive power of 2, got {m}")
    h = np.array([[1.0]], dtype=np.float64)
    while h.shape[0] < m:
        h = np.block([[h, h], [h, -h]])
    h = h / math.sqrt(float(m))
    if flip_first_row:
        h = h.copy()
        h[0, :] *= -1.0
    return h


def block_hadamard_matrix(d: int, block_size: int) -> np.ndarray:
    """Block-local orthogonal Hadamard matrix I_{d/b} (x) H_b."""
    if block_size <= 0 or (block_size & (block_size - 1)) != 0:
        raise ValueError(f"block_size must be power of 2, got {block_size}")
    if d <= 0 or d % block_size != 0:
        raise ValueError(f"d={d} must be divisible by block_size={block_size}")
    hb = hadamard_matrix(block_size)
    n_blocks = d // block_size
    return np.kron(np.eye(n_blocks, dtype=np.float64), hb)


def cw_matrix(n: int) -> np.ndarray:
    """Construct exact rational orthogonal Circulant Weighing matrix CW(n, k) / sqrt(k).

    Supported exact rational dimensions:
      - n = 4  : CW(4, 4),   Q = W / 2
      - n = 7  : CW(7, 4),   Q = W / 2
      - n = 13 : CW(13, 9),  Q = W / 3
      - n = 28 : CW(28, 16), Q = W / 4 (CRT product CW(7,4) x CW(4,4), hits 7/7 4-blocks)
      - n = 52 : CW(52, 36), Q = W / 6 (CRT product CW(13,9) x CW(4,4), hits 13/13 4-blocks)
    """
    if n == 4:
        row, scale = list(_CW4_ROW), 2.0
    elif n == 7:
        row, scale = list(_CW7_ROW), 2.0
    elif n == 13:
        row, scale = list(_CW13_ROW), 3.0
    elif n == 28:
        row = [_CW7_ROW[i % 7] * _CW4_ROW[i % 4] for i in range(28)]
        scale = 4.0
    elif n == 52:
        row = [_CW13_ROW[i % 13] * _CW4_ROW[i % 4] for i in range(52)]
        scale = 6.0
    else:
        raise ValueError(f"Unsupported exact rational CW dimension n={n}; choose from (4, 7, 13, 28, 52)")
    base = np.asarray(row, dtype=np.float64)
    mat = np.stack([np.roll(base, i) for i in range(n)], axis=0)
    return mat / scale


def fractional_so_matrix(q_so: np.ndarray, alpha: float) -> np.ndarray:
    """Compute exact real fractional power Q^alpha = exp(alpha * log(Q)) for Q in SO(d)."""
    q = np.asarray(q_so, dtype=np.float64)
    if q.ndim != 2 or q.shape[0] != q.shape[1]:
        raise ValueError(f"Expected square matrix, got {q.shape}")
    det_val = float(np.linalg.det(q))
    if det_val <= 0.0:
        raise ValueError(f"Fractional real SO(d) power requires det(Q) > 0, got {det_val:.6f}")
    if abs(alpha) <= 1e-15:
        return np.eye(q.shape[0], dtype=np.float64)
    if abs(alpha - 1.0) <= 1e-15:
        return q.copy()
    log_q = logm(q)
    skew = 0.5 * (np.real(log_q) - np.real(log_q).T)
    return np.real(expm(float(alpha) * skew))


# ---------------------------------------------------------------------------
# Operator 4: P_sphere — Hyperspheric Radial-Angular Lift
# ---------------------------------------------------------------------------


def sphere_lift_pulse(x: np.ndarray, eps: float = 1e-12, alpha: float = 1.0) -> np.ndarray:
    """Hyperspheric radial-angular lift x_i -> x_i / max(||x_i||_2, eps)^alpha.

    At alpha = 1.0, projects all nonzero vectors onto S^{d-1} while mapping 0 -> 0.
    For 0 < alpha < 1, contracts radial dispersion r -> r^{1 - alpha}.
    """
    arr = _as_cloud_f64(x)
    if eps <= 0.0:
        raise ValueError(f"eps must be > 0, got {eps}")
    if alpha < 0.0:
        raise ValueError(f"alpha must be >= 0, got {alpha}")
    if alpha == 0.0:
        return arr.copy()
    norms = np.linalg.norm(arr, axis=1, keepdims=True)
    denom = np.power(np.maximum(norms, float(eps)), float(alpha))
    return arr / denom


# ---------------------------------------------------------------------------
# Operator 5: Pi_perp — Strictly Inductive Background/Hub Orthoprojector
# ---------------------------------------------------------------------------


def fit_background_projector(x_train: np.ndarray, k: int) -> np.ndarray:
    """Fit orthonormal top-k background/hub subspace W in R^{k x d} strictly on x_train."""
    arr = _as_cloud_f64(x_train)
    d = arr.shape[1]
    if k < 0 or k >= d:
        raise ValueError(f"Projection rank k must satisfy 0 <= k < d ({d}), got {k}")
    if k == 0:
        return np.zeros((0, d), dtype=np.float64)
    s_train = continuum_covariance(arr)
    eigvals, eigvecs = np.linalg.eigh(0.5 * (s_train + s_train.T))
    order = np.argsort(eigvals)[::-1][:k]
    w_basis = eigvecs[:, order].T.copy()  # (k, d), W W^T = I_k
    return w_basis


def orthoproject_pulse(x: np.ndarray, w_basis: np.ndarray, alpha: float = 1.0) -> np.ndarray:
    """Apply inductive orthoprojector X -> X (I - alpha W^T W)."""
    arr = _as_cloud_f64(x)
    w = np.asarray(w_basis, dtype=np.float64)
    if w.ndim != 2 or w.shape[1] != arr.shape[1]:
        raise ValueError(f"w_basis shape {w.shape} incompatible with feature dim {arr.shape[1]}")
    if w.shape[0] == 0 or alpha == 0.0:
        return arr.copy()
    proj = (arr @ w.T) @ w
    return arr - float(alpha) * proj


# ---------------------------------------------------------------------------
# Operator 6: G_sinkhorn — Log-Mass Gauge / Symmetric Vande-Vate Sinkhorn Pulse
# ---------------------------------------------------------------------------


def _logsumexp(a: np.ndarray, axis: int) -> np.ndarray:
    amax = np.max(a, axis=axis, keepdims=True)
    res = amax + np.log(np.sum(np.exp(a - amax), axis=axis, keepdims=True))
    return np.squeeze(res, axis=axis)


def fit_sinkhorn_feature_gauge(
    x_train: np.ndarray, n_iters: int = 8, eps: float = 1e-8
) -> np.ndarray:
    """Fit log-domain symmetric Sinkhorn column gauge log_c on energy matrix E_ij = X_ij^2 + eps.

    Returns multiplicative column scales exp(0.5 * log_c) in R^d strictly from x_train,
    so held-out samples transform inductively with zero batch leakage across test rows.
    """
    arr = _as_cloud_f64(x_train)
    n_rows, d = arr.shape
    log_e = np.log(arr * arr + float(eps))
    log_r = np.zeros(n_rows, dtype=np.float64)
    log_c = np.zeros(d, dtype=np.float64)
    target_row = 0.0  # unit row energy (log 1 = 0)
    target_col = math.log(float(n_rows) / float(d))

    for _ in range(max(int(n_iters), 1)):
        # Symmetric damped log-mass update (Vande-Vate style simultaneous balancing)
        cur = log_e + log_r[:, None] + log_c[None, :]
        row_lse = _logsumexp(cur, axis=1)
        col_lse = _logsumexp(cur, axis=0)
        log_r = log_r + 0.5 * (target_row - row_lse)
        log_c = log_c + 0.5 * (target_col - col_lse)
        # Re-center gauge freedom (log_r + delta, log_c - delta leaves product invariant)
        shift = float(np.mean(log_c))
        log_c -= shift
        log_r += shift

    return np.exp(0.5 * log_c)


def sinkhorn_feature_pulse(
    x: np.ndarray,
    col_scales: np.ndarray | None = None,
    n_iters: int = 4,
    eps: float = 1e-8,
    alpha: float = 1.0,
) -> np.ndarray:
    """Apply log-mass Sinkhorn feature-energy equalization pulse.

    If col_scales is provided (inductive mode), uses the frozen training column
    gauge (col_scales^alpha) and strictly per-row independent energy normalization
    (zero leakage across test samples). If col_scales is None, computes one
    symmetric log-mass Sinkhorn step directly on X.
    """
    arr = _as_cloud_f64(x)
    if col_scales is None:
        col_scales = fit_sinkhorn_feature_gauge(arr, n_iters=n_iters, eps=eps)
    c_pow = np.power(np.asarray(col_scales, dtype=np.float64), float(alpha))
    scaled = arr * c_pow[None, :]
    row_energy = np.sum(scaled * scaled, axis=1, keepdims=True) + float(arr.shape[1]) * float(eps)
    row_scale = np.power(row_energy, -0.5 * float(alpha))
    return scaled * row_scale


def fit_sinkhorn_kernel_potentials(
    x_train: np.ndarray, tau: float = 0.25, n_iters: int = 30
) -> np.ndarray:
    """Fit symmetric Sinkhorn dual log-potentials b_j on train similarity kernel K_tr.

    On K_{ij} = exp(<x_i, x_j> / tau), finds symmetric log-potential vector b in R^{N_tr}
    so sum_i exp(K_log_{ij} - b_i - b_j) = 1. For any held-out query q, inductive
    hub-debiased retrieval scores s(q, x_j) = <q, x_j>/tau - b_j eliminate training hubs
    with zero test-set transductive leakage.
    """
    arr = _as_cloud_f64(x_train)
    if tau <= 0.0:
        raise ValueError(f"tau must be > 0, got {tau}")
    u = sphere_lift_pulse(arr, eps=1e-12)
    log_k = (u @ u.T) / float(tau)
    b = np.zeros(arr.shape[0], dtype=np.float64)
    for _ in range(max(int(n_iters), 1)):
        lse = _logsumexp(log_k - b[None, :], axis=1)
        b = 0.5 * (b + lse)
    return b


# ---------------------------------------------------------------------------
# Operator 7: A_asym — Asymmetric Sign-Preserving Rational Soft-Barrier Semigroup
# ---------------------------------------------------------------------------


def asym_barrier_pulse(
    x: np.ndarray, ceiling: float = 2.0, beta: float = 1.5, alpha: float = 1.0
) -> np.ndarray:
    """Asymmetric sign-preserving rational soft-barrier pulse:

      A_{c, beta, alpha}(z) = z / (1 + (alpha / c) * z)          for z >= 0
                            = z / (1 - (alpha * beta / c) * z)   for z <  0

    Exact properties:
      - Strictly preserves zero (A(0) = 0) and sign (sign(A(z)) = sign(z)).
      - Strictly monotone increasing with asymmetric ceilings (+c/alpha, -c/(alpha*beta)).
      - Exact composition semigroup: A_{alpha} o A_{gamma} == A_{alpha + gamma}!
    """
    arr = _as_cloud_f64(x)
    if ceiling <= 0.0 or beta <= 0.0 or alpha < 0.0:
        raise ValueError(f"Require ceiling>0, beta>0, alpha>=0; got ({ceiling}, {beta}, {alpha})")
    if alpha == 0.0:
        return arr.copy()
    pos_rate = float(alpha) / float(ceiling)
    neg_rate = float(alpha) * float(beta) / float(ceiling)
    denom = np.where(arr >= 0.0, 1.0 + pos_rate * arr, 1.0 - neg_rate * arr)
    return arr / denom


# ---------------------------------------------------------------------------
# Continuum Geometric & Chiral Invariants (O(N d^2 + d^3) & O(N d^3))
# ---------------------------------------------------------------------------


def continuum_faddeev_leverrier(
    x: np.ndarray, max_order: int = 3, ridge_lambda: float = 1.0, project_sphere: bool = False
) -> Dict[str, np.ndarray]:
    """Exact O(N d^2 + p d^3) continuum simplex moments and Thomson-Schur resolvent.

    Computes elementary symmetric polynomials e_p(S) (where e_3(S) equals
    (1/6) E[det G(x_i, x_j, x_k)] exact Cayley-Menger 3-simplex volume) and
    resolvent trace tr((I + lam S)^{-1}).
    """
    arr = _as_cloud_f64(x)
    u = sphere_lift_pulse(arr) if project_sphere else arr
    s_mat = continuum_covariance(u)
    d = s_mat.shape[0]
    eye = np.eye(d, dtype=np.float64)

    e_vals = [1.0]
    b_cur = eye.copy()
    for p in range(1, max_order + 1):
        sb = s_mat @ b_cur
        ep = float(np.trace(sb)) / float(p)
        e_vals.append(max(ep, 0.0))
        if p < max_order:
            b_cur = ep * eye - sb

    m_lam = eye + float(ridge_lambda) * s_mat
    inv_m = np.linalg.solve(m_lam, eye)
    resolvent_trace = float(np.trace(inv_m))
    return {
        "s_mat": s_mat,
        "e_poly": np.asarray(e_vals, dtype=np.float64),
        "resolvent_trace": np.array(resolvent_trace, dtype=np.float64),
    }


def continuum_chiral_pseudoscalar(x: np.ndarray, eps: float = 1e-12) -> Tuple[float, np.ndarray]:
    """O(N d^3) S_N-invariant, SO(d)-invariant, O(d)\\SO(d) sign-flipping chiral signature.

    Constructs O(d)+scale-invariant, S_N-equivariant node scalar channels F(X) from
    normalized log-radius, Krylov covariance profiles, and the 3rd-order continuum
    tensor cumulant T_3 = (1/N) sum_m u_m^{x3}. Forms M = (1/N) U^T F_norm in R^{d x C}
    and evaluates signed d x d minor determinants:
      chi(X Q^T) = det(Q) * chi(X) for all Q in O(d)!
    Returns (primary_signed_det, signature_vector_of_length_4).
    """
    arr = _as_cloud_f64(x)
    n_pts, d = arr.shape
    inv_n = 1.0 / float(n_pts)

    radii = np.maximum(np.linalg.norm(arr, axis=1), float(eps))
    u_hat = arr / radii[:, None]

    log_r = np.log(radii)
    lr_c = log_r - float(np.mean(log_r))
    lr_std = float(np.std(lr_c))
    lr_norm = lr_c / lr_std if lr_std >= 1e-6 else np.zeros_like(lr_c)

    s1 = (u_hat.T @ u_hat) * inv_n
    s2 = s1 @ s1
    s3 = s2 @ s1
    k1 = np.sum((u_hat @ s1) * u_hat, axis=1)
    k2 = np.sum((u_hat @ s2) * u_hat, axis=1)
    k3 = np.sum((u_hat @ s3) * u_hat, axis=1)

    u_kron2 = (u_hat[:, :, None] * u_hat[:, None, :]).reshape(n_pts, d * d)
    t3_tensor = (u_kron2.T @ u_hat) * inv_n
    c3 = np.sum((u_kron2 @ t3_tensor) * u_hat, axis=1)

    c3_c = c3 - float(np.mean(c3))
    s_c3 = (u_hat.T @ (u_hat * c3_c[:, None])) * inv_n
    k_c3 = np.sum((u_hat @ s_c3) * u_hat, axis=1)
    s_lr = (u_hat.T @ (u_hat * lr_norm[:, None])) * inv_n
    k_lr = np.sum((u_hat @ s_lr) * u_hat, axis=1)

    f_raw = np.stack((lr_norm, lr_norm * lr_norm, k1, k2, k3, c3, k_c3, k_lr), axis=1)
    f_c = f_raw - np.mean(f_raw, axis=0, keepdims=True)
    f_std = np.std(f_c, axis=0, keepdims=True)
    f_norm = np.where(f_std >= 1e-9, f_c / np.where(f_std >= 1e-9, f_std, 1.0), 0.0)

    m_jac = (u_hat.T @ f_norm) * inv_n  # (d, 8)
    c_tot = m_jac.shape[1]
    dets = []
    sigs = []
    scale = float(d) ** (0.5 * float(d))
    # 4 deterministic selectors: first 2 combine radial+angular, last 2 are strictly
    # pure-angular (k1, k2, k3, c3, k_c3) so chirality survives P_sphere radial collapse!
    selector_orders = (
        (0, 2, 5, 3, 6, 1, 4, 7),
        (1, 3, 6, 2, 5, 0, 4, 7),
        (2, 5, 6, 3, 4, 0, 1, 7),
        (3, 4, 5, 6, 2, 0, 1, 7),
    )
    for order in selector_orders:
        idx = [order[r % c_tot] for r in range(d)]
        det_val = float(np.linalg.det(m_jac[:, idx])) * scale
        dets.append(det_val)
        signed_root = math.copysign((abs(det_val) + 1e-30) ** (1.0 / float(d)), det_val) if det_val != 0.0 else 0.0
        sigs.append(math.tanh(4.0 * signed_root))
    return float(dets[2]), np.asarray(sigs, dtype=np.float64)
