#!/usr/bin/env python3
"""Zero-float exact quantum bootstrap & Hankel box-exclusion engine.

All mathematical calculations in this module use exact arbitrary-precision
integers (`int`) and rational numbers (`fractions.Fraction`). Floating-point
literals, `float()`, `eval()`, `exec()`, and bare `assert` statements are
strictly absent by construction.

Hamiltonian family (hbar = 1, [x, p] = i):
    H = p^2 + mu * x^2 + g * x^4

Eigenstate moment recursion (m_k = <psi|x^k|psi>, m_0 = 1, even parity m_{2k+1} = 0):
    4*(t + 2)*g * m_{t+3} + 4*(t + 1)*mu * m_{t+1}
        = 4*t*E * m_{t-1} + t*(t - 1)*(t - 2) * m_{t-3}   (t >= 0)

Hankel matrix convention:
    M^(K) has shape (K + 1) x (K + 1) with entries M^(K)_{i,j} = m_{i+j}
    for 0 <= i, j <= K (maximum moment m_{2K}). Because m_{odd} = 0, M^(K)
    decomposes exactly into the direct sum M_even (+) M_odd.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
import json
import math
import os
import re
from typing import Dict, List, Optional, Sequence, Tuple


class BootstrapError(RuntimeError):
    """Fail-closed error for exact quantum bootstrap operations."""


def require(cond: bool, code: str, msg: str) -> None:
    """Explicit fail-closed guard (zero bare assert statements)."""
    if not cond:
        raise BootstrapError(f"[{code}] {msg}")


_RAT_RE = re.compile(r"^-?\d+(?:/[1-9]\d*)?$")


def frac_to_str(x: Fraction) -> str:
    """Serialize an exact Fraction canonically as 'p/q' or 'p'."""
    require(isinstance(x, Fraction), "TYPE_FRAC", f"Expected Fraction, got {type(x).__name__}")
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def str_to_frac(s: str) -> Fraction:
    """Parse canonical exact rational string, rejecting floats/exponents."""
    require(isinstance(s, str), "TYPE_STR", f"Expected str, got {type(s).__name__}")
    cleaned = s.strip()
    require(bool(_RAT_RE.match(cleaned)), "BAD_RAT", f"Invalid exact rational literal: {s!r}")
    return Fraction(cleaned)


def to_exact_frac(val: object) -> Fraction:
    """Convert int, Fraction, or exact rational string to Fraction (never float)."""
    if isinstance(val, bool):
        raise BootstrapError("[BAD_RAT] Booleans are not rationals")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        return str_to_frac(val)
    raise BootstrapError(f"[BAD_RAT] Unsupported exact rational type: {type(val).__name__}")


def rat_round_nearest_int(x: Fraction) -> int:
    """Exact integer rounding (half-away-from-zero) using integer division only."""
    if x == 0:
        return 0
    neg = x < 0
    ax = -x if neg else x
    q = (2 * ax.numerator + ax.denominator) // (2 * ax.denominator)
    return -q if neg else q


# =============================================================================
# 1. Exact Heisenberg Moment Recursion & Rescaling Equivalences
# =============================================================================


def moments_anharmonic(
    E: Fraction,
    m2: Fraction,
    mu: Fraction,
    g: Fraction,
    K: int,
) -> List[Fraction]:
    """Compute exact even moments [m_0, m_2, ..., m_{2K}] for H = p^2 + mu*x^2 + g*x^4 (g != 0)."""
    require(isinstance(K, int) and not isinstance(K, bool) and K >= 0, "BAD_K", f"Invalid K={K}")
    require(g != 0, "ZERO_G", "moments_anharmonic requires g != 0")
    E = to_exact_frac(E)
    m2 = to_exact_frac(m2)
    mu = to_exact_frac(mu)
    g = to_exact_frac(g)

    m: List[Fraction] = [Fraction(1, 1)]
    if K == 0:
        return m
    m.append(m2)
    # r = 1 .. K-1 yields m_{2r+2} from t = 2r - 1
    for r in range(1, K):
        t = 2 * r - 1
        rhs = Fraction(4 * t, 1) * E * m[r - 1]
        if r >= 2:
            rhs += Fraction(t * (t - 1) * (t - 2), 1) * m[r - 2]
        rhs -= Fraction(8 * r, 1) * mu * m[r]
        denom = Fraction(4 * (2 * r + 1), 1) * g
        m.append(rhs / denom)
    return m


def moments_harmonic(E: Fraction, mu: Fraction, K: int) -> List[Fraction]:
    """Compute exact even moments [m_0, m_2, ..., m_{2K}] for harmonic H = p^2 + mu*x^2 (g = 0)."""
    require(isinstance(K, int) and not isinstance(K, bool) and K >= 0, "BAD_K", f"Invalid K={K}")
    E = to_exact_frac(E)
    mu = to_exact_frac(mu)
    require(mu > 0, "BAD_MU", "moments_harmonic requires mu > 0")

    m: List[Fraction] = [Fraction(1, 1)]
    # r = 1 .. K yields m_{2r} from t = 2r - 1
    for r in range(1, K + 1):
        t = 2 * r - 1
        rhs = Fraction(4 * t, 1) * E * m[r - 1]
        if r >= 2:
            rhs += Fraction(t * (t - 1) * (t - 2), 1) * m[r - 2]
        m.append(rhs / (Fraction(8 * r, 1) * mu))
    return m


def verify_heisenberg_master_identity(
    even_moments: Sequence[Fraction],
    E: Fraction,
    mu: Fraction,
    g: Fraction,
) -> bool:
    """Independently check 4(t+2)g m_{t+3} + 4(t+1)mu m_{t+1} == 4tE m_{t-1} + t(t-1)(t-2) m_{t-3}."""
    K = len(even_moments) - 1
    max_r = K - 1 if g != 0 else K
    for r in range(1, max_r + 1):
        t = 2 * r - 1
        lhs = Fraction(4 * (t + 1), 1) * mu * even_moments[r]
        if g != 0:
            lhs += Fraction(4 * (t + 2), 1) * g * even_moments[r + 1]
        rhs = Fraction(4 * t, 1) * E * even_moments[r - 1]
        if r >= 2:
            rhs += Fraction(t * (t - 1) * (t - 2), 1) * even_moments[r - 2]
        if lhs != rhs:
            return False
    return True


def verify_rescaling_equivalences(
    E: Fraction,
    m2: Fraction,
    mu: Fraction,
    g: Fraction,
    K: int,
    alpha: Fraction = Fraction(3, 2),
) -> Dict[str, object]:
    """Verify exact equivalence of H = p^2 + mu*x^2 + g*x^4 with:
    (1) H_half = (1/2)(p^2 + mu*x^2) + g_half*x^4 where g_half = g/2, E_half = E/2,
    (2) Canonical dilation x = alpha*x_hat, p = (1/alpha)*p_hat preserving [x,p] = i.
    """
    require(alpha > 0 and g != 0, "BAD_RESCALE", "Require alpha > 0 and g != 0")
    m = moments_anharmonic(E, m2, mu, g, K)
    require(verify_heisenberg_master_identity(m, E, mu, g), "MASTER_ID", "Master recursion failed")

    # (1) H_half = (1/2) p^2 + (1/2) mu x^2 + (g/2) x^4, eigenvalue E_half = E/2.
    # For H_half = (1/2) p^2 + V_half(x), the Heisenberg recursion is:
    #   2*(t+1) * <x^t V'_half> + 2*t * <x^{t-1} V_half> - ... specifically:
    #   (1/2) * [4(t+2)(2 g_half) m_{t+3} + 4(t+1) mu m_{t+1}]
    #     == 4 t E_half m_{t-1} + (1/2) t(t-1)(t-2) m_{t-3}
    E_half = E / 2
    g_half = g / 2
    half_ok = True
    for r in range(1, K):
        t = 2 * r - 1
        lhs = Fraction(4 * (t + 2), 1) * g_half * m[r + 1] + Fraction(2 * (t + 1), 1) * mu * m[r]
        rhs = Fraction(4 * t, 1) * E_half * m[r - 1]
        if r >= 2:
            rhs += Fraction(t * (t - 1) * (t - 2), 2) * m[r - 2]
        if lhs != rhs:
            half_ok = False
            break
    require(half_ok, "HALF_SCALE", "H = (1/2)(p^2 + mu x^2) + g_half x^4 equivalence failed")

    # (2) Canonical dilation: x = alpha * x_hat, p = alpha^{-1} * p_hat
    # H = alpha^{-2} (p_hat^2 + (alpha^4 mu) x_hat^2 + (alpha^6 g) x_hat^4)
    # => E_hat = alpha^2 E, m_hat_{2s} = alpha^{-2s} m_{2s}
    a2 = alpha * alpha
    a4 = a2 * a2
    a6 = a4 * a2
    m_hat = moments_anharmonic(a2 * E, m2 / a2, a4 * mu, a6 * g, K)
    a2_pow = Fraction(1, 1)
    for s in range(K + 1):
        require(m_hat[s] * a2_pow == m[s], "DILATION_SCALE", f"Dilation mismatch at s={s}")
        a2_pow *= a2

    return {
        "half_hamiltonian_exact_match": True,
        "canonical_dilation_exact_match": True,
        "alpha": frac_to_str(alpha),
        "K": K,
    }


def variational_gaussian_upper_bound(
    mu: Fraction,
    g: Fraction,
    alpha: Fraction,
    shift: Fraction = Fraction(0, 1),
) -> Fraction:
    """Exact Rayleigh-Ritz variational upper bound for E_0 using
    psi(x) = (alpha/pi)^(1/4) exp(-alpha (x - shift)^2 / 2):
        <p^2> = alpha / 2
        <x^2> = shift^2 + 1 / (2*alpha)
        <x^4> = shift^4 + 3*shift^2 / alpha + 3 / (4*alpha^2)
    """
    mu = to_exact_frac(mu)
    g = to_exact_frac(g)
    alpha = to_exact_frac(alpha)
    shift = to_exact_frac(shift)
    require(alpha > 0, "BAD_ALPHA", "Gaussian width parameter alpha must be > 0")
    s2 = shift * shift
    s4 = s2 * s2
    p2_exp = alpha / 2
    x2_exp = s2 + Fraction(1, 2) / alpha
    x4_exp = s4 + (3 * s2) / alpha + Fraction(3, 4) / (alpha * alpha)
    return p2_exp + mu * x2_exp + g * x4_exp


# =============================================================================
# 2. Exact Univariate Polynomial Compiler: m_{2s}(E, m_2) = A_s(E) + B_s(E) * m_2
# =============================================================================


Poly = List[Fraction]


def _poly_trim(p: Poly) -> Poly:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [Fraction(0, 1)]


def poly_add(a: Poly, b: Poly) -> Poly:
    n = max(len(a), len(b))
    out = [Fraction(0, 1)] * n
    for i in range(len(a)):
        out[i] += a[i]
    for i in range(len(b)):
        out[i] += b[i]
    return _poly_trim(out)


def poly_scale(a: Poly, c: Fraction) -> Poly:
    if c == 0:
        return [Fraction(0, 1)]
    return _poly_trim([x * c for x in a])


def poly_mul_x(a: Poly) -> Poly:
    if len(a) == 1 and a[0] == 0:
        return [Fraction(0, 1)]
    return _poly_trim([Fraction(0, 1)] + list(a))


def poly_eval(a: Poly, x: Fraction) -> Fraction:
    acc = Fraction(0, 1)
    for coeff in reversed(a):
        acc = acc * x + coeff
    return acc


def poly_shift(a: Poly, x0: Fraction) -> Poly:
    """Exact polynomial expansion of P(x0 + dx) in powers of dx using math.comb."""
    deg = len(a) - 1
    out = [Fraction(0, 1)] * (deg + 1)
    for k, ck in enumerate(a):
        if ck == 0:
            continue
        x0_pow = Fraction(1, 1)
        # ck * (x0 + dx)^k = sum_{j=0}^k ck * comb(k, j) * x0^{k-j} * dx^j
        # compute powers of x0 incrementally from j = k down to 0
        for j in range(k, -1, -1):
            out[j] += ck * Fraction(math.comb(k, j), 1) * x0_pow
            x0_pow *= x0
    return _poly_trim(out)


def compile_moment_polynomials_anharmonic(
    mu: Fraction,
    g: Fraction,
    K: int,
) -> Tuple[List[Poly], List[Poly]]:
    """Precompute exact A_s(E), B_s(E) in Q[E] such that m_{2s}(E, m2) = A_s(E) + B_s(E)*m2."""
    require(isinstance(K, int) and not isinstance(K, bool) and K >= 0, "BAD_K", f"Invalid K={K}")
    mu = to_exact_frac(mu)
    g = to_exact_frac(g)
    require(g != 0, "ZERO_G", "Anharmonic polynomial compiler requires g != 0")

    A: List[Poly] = [[Fraction(1, 1)]]
    B: List[Poly] = [[Fraction(0, 1)]]
    if K == 0:
        return A, B
    A.append([Fraction(0, 1)])
    B.append([Fraction(1, 1)])

    for r in range(1, K):
        t = 2 * r - 1
        inv_denom = Fraction(1, 4 * (2 * r + 1)) / g
        c_E = Fraction(4 * t, 1) * inv_denom
        c_mu = Fraction(-8 * r, 1) * mu * inv_denom
        c_prev2 = Fraction(t * (t - 1) * (t - 2), 1) * inv_denom

        next_A = poly_add(poly_scale(poly_mul_x(A[r - 1]), c_E), poly_scale(A[r], c_mu))
        next_B = poly_add(poly_scale(poly_mul_x(B[r - 1]), c_E), poly_scale(B[r], c_mu))
        if r >= 2 and c_prev2 != 0:
            next_A = poly_add(next_A, poly_scale(A[r - 2], c_prev2))
            next_B = poly_add(next_B, poly_scale(B[r - 2], c_prev2))
        A.append(next_A)
        B.append(next_B)
    return A, B


def compile_moment_polynomials_harmonic(mu: Fraction, K: int) -> List[Poly]:
    """Precompute exact H_s(E) in Q[E] such that m_{2s}(E) = H_s(E) for g = 0."""
    require(isinstance(K, int) and not isinstance(K, bool) and K >= 0, "BAD_K", f"Invalid K={K}")
    mu = to_exact_frac(mu)
    require(mu > 0, "BAD_MU", "Harmonic polynomial compiler requires mu > 0")
    H: List[Poly] = [[Fraction(1, 1)]]
    for r in range(1, K + 1):
        t = 2 * r - 1
        inv_denom = Fraction(1, 8 * r) / mu
        term1 = poly_scale(poly_mul_x(H[r - 1]), Fraction(4 * t, 1) * inv_denom)
        if r >= 2:
            term2 = poly_scale(H[r - 2], Fraction(t * (t - 1) * (t - 2), 1) * inv_denom)
            H.append(poly_add(term1, term2))
        else:
            H.append(term1)
    return H


def witness_moment_coeffs(v: Sequence[int], K: int) -> List[int]:
    """For v in Z^{K+1}, compute c_s = sum_{i+j=2s} v_i v_j for s = 0..K.
    Since m_{2k+1} = 0 identically, v^T M^(K) v == sum_{s=0}^K c_s m_{2s}.
    """
    require(len(v) == K + 1, "WIT_LEN", f"Witness length {len(v)} != K+1 ({K + 1})")
    c = [0] * (K + 1)
    for i, vi in enumerate(v):
        require(isinstance(vi, int) and not isinstance(vi, bool), "WIT_INT", "Witness entries must be int")
        if vi == 0:
            continue
        for j, vj in enumerate(v):
            if vj == 0:
                continue
            if (i + j) % 2 == 0:
                c[(i + j) // 2] += vi * vj
    return c


def witness_quadratic_polys(
    v: Sequence[int],
    A_polys: Sequence[Poly],
    B_polys: Sequence[Poly],
    K: int,
) -> Tuple[Poly, Poly]:
    """Compute exact (P_v(E), R_v(E)) such that v^T M^(K)(E, m2) v == P_v(E) + R_v(E) * m2."""
    c = witness_moment_coeffs(v, K)
    Pv: Poly = [Fraction(0, 1)]
    Rv: Poly = [Fraction(0, 1)]
    for s in range(K + 1):
        cs = c[s]
        if cs == 0:
            continue
        fcs = Fraction(cs, 1)
        Pv = poly_add(Pv, poly_scale(A_polys[s], fcs))
        Rv = poly_add(Rv, poly_scale(B_polys[s], fcs))
    return Pv, Rv


def box_upper_bound_anharmonic(
    v: Sequence[int],
    E_lo: Fraction,
    E_hi: Fraction,
    m2_lo: Fraction,
    m2_hi: Fraction,
    A_polys: Sequence[Poly],
    B_polys: Sequence[Poly],
    K: int,
) -> Tuple[Fraction, Fraction]:
    """Exact zero-float continuum upper bound on v^T M^(K)(E, m2) v over [E_lo, E_hi] x [m2_lo, m2_hi].

    Proof of soundness:
      Let E = E_c + dE (|dE| <= r_E) and m2 = m2_c + dm2 (|dm2| <= r_m).
      Exact centered Taylor expansion gives:
        Q_v(E, m2) = (p_0 + q_0*m2_c) + q_0*dm2
                     + sum_{d>=1} (p_d + q_d*m2_c) dE^d
                     + sum_{d>=1} q_d dE^d dm2
      By the triangle inequality, for EVERY real (E, m2) in the box:
        Q_v(E, m2) <= (p_0 + q_0*m2_c) + |q_0|*r_m
                      + sum_{d>=1} (|p_d + q_d*m2_c| + |q_d|*r_m) * r_E^d.
    """
    require(E_lo <= E_hi and m2_lo <= m2_hi, "BAD_BOX", "Box bounds must satisfy lo <= hi")
    E_c = (E_lo + E_hi) / 2
    r_E = (E_hi - E_lo) / 2
    m2_c = (m2_lo + m2_hi) / 2
    r_m = (m2_hi - m2_lo) / 2

    Pv, Rv = witness_quadratic_polys(v, A_polys, B_polys, K)
    p = poly_shift(Pv, E_c)
    q = poly_shift(Rv, E_c)
    deg = max(len(p), len(q)) - 1

    p0 = p[0] if len(p) > 0 else Fraction(0, 1)
    q0 = q[0] if len(q) > 0 else Fraction(0, 1)
    q_center = p0 + q0 * m2_c
    q_upper = q_center + abs(q0) * r_m

    rE_pow = r_E
    for d in range(1, deg + 1):
        pd = p[d] if d < len(p) else Fraction(0, 1)
        qd = q[d] if d < len(q) else Fraction(0, 1)
        lin_coeff = pd + qd * m2_c
        q_upper += (abs(lin_coeff) + abs(qd) * r_m) * rE_pow
        rE_pow *= r_E

    return q_upper, q_center


def box_upper_bound_harmonic(
    v: Sequence[int],
    E_lo: Fraction,
    E_hi: Fraction,
    H_polys: Sequence[Poly],
    K: int,
) -> Tuple[Fraction, Fraction]:
    """Exact zero-float continuum upper bound on v^T M^(K)(E) v over [E_lo, E_hi] for g = 0."""
    require(E_lo <= E_hi, "BAD_BOX", "Interval must satisfy E_lo <= E_hi")
    E_c = (E_lo + E_hi) / 2
    r_E = (E_hi - E_lo) / 2
    c = witness_moment_coeffs(v, K)
    Pv: Poly = [Fraction(0, 1)]
    for s in range(K + 1):
        if c[s] != 0:
            Pv = poly_add(Pv, poly_scale(H_polys[s], Fraction(c[s], 1)))
    p = poly_shift(Pv, E_c)
    q_center = p[0]
    q_upper = q_center
    rE_pow = r_E
    for d in range(1, len(p)):
        q_upper += abs(p[d]) * rE_pow
        rE_pow *= r_E
    return q_upper, q_center


# =============================================================================
# 3. Exact Rational Hankel Construction & Exact LDL^T PSD Certifier
# =============================================================================


def hankel_blocks(even_moments: Sequence[Fraction], K: int) -> Tuple[List[List[Fraction]], List[List[Fraction]]]:
    """Build exact even and odd diagonal blocks of M^(K) from [m_0, m_2, ..., m_{2K}]."""
    require(len(even_moments) >= K + 1, "MOM_LEN", "Insufficient even moments for K")
    n_even = (K // 2) + 1
    n_odd = (K + 1) // 2
    M_even = [[even_moments[a + b] for b in range(n_even)] for a in range(n_even)]
    M_odd = [[even_moments[a + b + 1] for b in range(n_odd)] for a in range(n_odd)]
    return M_even, M_odd


def full_hankel_matrix(even_moments: Sequence[Fraction], K: int) -> List[List[Fraction]]:
    """Build full (K+1)x(K+1) symmetric Hankel matrix M^(K)_{i,j} = m_{i+j} (0 if i+j odd)."""
    require(len(even_moments) >= K + 1, "MOM_LEN", "Insufficient even moments for K")
    zero = Fraction(0, 1)
    M: List[List[Fraction]] = []
    for i in range(K + 1):
        row = [even_moments[(i + j) // 2] if (i + j) % 2 == 0 else zero for j in range(K + 1)]
        M.append(row)
    return M


def exact_quad_form_matrix(M: Sequence[Sequence[Fraction]], v: Sequence[int]) -> Fraction:
    """Compute exact v^T M v directly from matrix M and integer vector v."""
    n = len(M)
    require(len(v) == n, "QUAD_LEN", f"Vector length {len(v)} != matrix dim {n}")
    acc = Fraction(0, 1)
    for i in range(n):
        vi = v[i]
        if vi == 0:
            continue
        row = M[i]
        for j in range(n):
            vj = v[j]
            if vj != 0:
                acc += Fraction(vi * vj, 1) * row[j]
    return acc


def exact_quad_form_moments(even_moments: Sequence[Fraction], v: Sequence[int], K: int) -> Fraction:
    """Compute exact v^T M^(K) v directly via collapsed moment coefficients c_s."""
    c = witness_moment_coeffs(v, K)
    acc = Fraction(0, 1)
    for s in range(K + 1):
        if c[s] != 0:
            acc += Fraction(c[s], 1) * even_moments[s]
    return acc


def _primitive_int_vector(y: Sequence[Fraction]) -> List[int]:
    """Scale rational vector y by positive rational to a primitive nonzero integer vector."""
    lcm_d = 1
    for val in y:
        lcm_d = math.lcm(lcm_d, val.denominator)
    ints = [int(val * lcm_d) for val in y]
    g = 0
    for iv in ints:
        g = math.gcd(g, abs(iv))
    require(g > 0, "ZERO_WIT", "Attempted to primitive-scale zero witness vector")
    ints = [iv // g for iv in ints]
    # Canonical sign: first nonzero entry > 0
    for iv in ints:
        if iv != 0:
            if iv < 0:
                ints = [-x for x in ints]
            break
    return ints


def _compress_witness_for_matrix(
    M: Sequence[Sequence[Fraction]],
    y_rat: Sequence[Fraction],
) -> List[int]:
    """Try compact small-integer witnesses rounded from y_rat; fall back to exact primitive."""
    max_abs = max((abs(v) for v in y_rat), default=Fraction(0, 1))
    require(max_abs > 0, "ZERO_Y", "Null witness direction")
    scales = (8, 32, 128, 512, 2048, 8192, 32768, 131072, 1048576, 16777216)
    for B in scales:
        cand = [rat_round_nearest_int(Fraction(B, 1) * val / max_abs) for val in y_rat]
        if any(cand):
            g = 0
            for iv in cand:
                g = math.gcd(g, abs(iv))
            if g > 1:
                cand = [iv // g for iv in cand]
            for iv in cand:
                if iv != 0:
                    if iv < 0:
                        cand = [-x for x in cand]
                    break
            if exact_quad_form_matrix(M, cand) < 0:
                return cand
    prim = _primitive_int_vector(y_rat)
    require(exact_quad_form_matrix(M, prim) < 0, "WIT_VERIFY", "Extracted witness failed exact v^T M v < 0")
    return prim


def _solve_upper_unit_transpose(
    L_cols: Sequence[Tuple[int, List[Fraction]]],
    rhs: List[Fraction],
) -> List[Fraction]:
    """Solve L^T y = rhs where L is product of unit lower-triangular step factors."""
    y = list(rhs)
    for k, col in reversed(L_cols):
        # Step k applied: row i <- row i - col[i] * row k (i > k),
        # so in congruence S_{new} = E S E^T with E = I - col * e_k^T:
        # y_{old} = E^T y_{new} => y_k <- y_k - sum_{i>k} col[i] * y_i
        s = Fraction(0, 1)
        for i in range(k + 1, len(y)):
            if col[i] != 0 and y[i] != 0:
                s += col[i] * y[i]
        y[k] -= s
    return y


@dataclass(frozen=True)
class PsdResult:
    is_psd: bool
    strict_pd: bool
    rank: int
    pivots: Tuple[Fraction, ...]
    witness: Optional[Tuple[int, ...]]
    witness_value: Optional[Fraction]


def exact_ldlt_all_witnesses(
    M_in: Sequence[Sequence[Fraction]],
    compress: bool = True,
) -> Tuple[PsdResult, List[Tuple[int, Tuple[int, ...], Fraction]]]:
    """Exact rational LDL^T returning BOTH the PSD verdict and ALL sequential negative witnesses.

    For every nonzero pivot d_k = S[k][k], the congruence L^{-1} A L^{-T} = D holds
    identically, so every d_k < 0 yields an exact witness y_k = L^{-T} e_k supported
    strictly on indices 0..k with y_k^T A y_k = d_k < 0. Continuing past negative
    pivots harvests stronger deeper witnesses when a shallow pivot sits near a zero-contour.
    Returns (PsdResult, [(support_idx_k, v_tuple, q_val), ...]).
    """
    n = len(M_in)
    if n == 0:
        return PsdResult(True, True, 0, (), None, None), []

    S = [[to_exact_frac(M_in[i][j]) for j in range(n)] for i in range(n)]
    L_steps: List[Tuple[int, List[Fraction]]] = []
    pivots: List[Fraction] = []
    witnesses: List[Tuple[int, Tuple[int, ...], Fraction]] = []
    rank = 0
    found_neg = False

    def _extract_from_rhs(rhs: List[Fraction], max_idx: int) -> Tuple[int, Tuple[int, ...], Fraction]:
        y = _solve_upper_unit_transpose(L_steps, rhs)
        v = _compress_witness_for_matrix(M_in, y) if compress else _primitive_int_vector(y)
        qval = exact_quad_form_matrix(M_in, v)
        require(qval < 0, "LDLT_WIT_FAIL", f"Extracted witness had v^T M v = {qval} >= 0")
        return (max_idx, tuple(v), qval)

    for k in range(n):
        piv = S[k][k]
        if piv == 0:
            # Check off-diagonals in active row k
            off_j = -1
            for j in range(k + 1, n):
                if S[k][j] != 0:
                    off_j = j
                    break
            if off_j != -1:
                b = S[k][off_j]
                c = S[off_j][off_j]
                # [t, 1] [[0, b], [b, c]] [t, 1]^T = 2*b*t + c = -1
                t_val = -(c + Fraction(1, 1)) / (Fraction(2, 1) * b)
                rhs = [Fraction(0, 1)] * n
                rhs[k] = t_val
                rhs[off_j] = Fraction(1, 1)
                witnesses.append(_extract_from_rhs(rhs, off_j))
                found_neg = True
                break
            # Entire active row/col k is identically 0
            pivots.append(Fraction(0, 1))
            continue

        pivots.append(piv)
        if piv < 0:
            found_neg = True
            rhs = [Fraction(0, 1)] * n
            rhs[k] = Fraction(1, 1)
            witnesses.append(_extract_from_rhs(rhs, k))
        else:
            rank += 1

        # Exact Schur update for any nonzero pivot (positive OR negative)
        col = [Fraction(0, 1)] * n
        for i in range(k + 1, n):
            lik = S[i][k] / piv
            col[i] = lik
            if lik != 0:
                for j in range(i, n):
                    S[i][j] -= lik * S[k][j]
                    S[j][i] = S[i][j]
            S[i][k] = Fraction(0, 1)
            S[k][i] = Fraction(0, 1)
        L_steps.append((k, col))

    if found_neg:
        require(len(witnesses) > 0, "NO_NEG_WIT", "found_neg true with empty witness list")
        _, first_v, first_q = witnesses[0]
        return PsdResult(False, False, rank, tuple(pivots), first_v, first_q), witnesses

    return (
        PsdResult(
            is_psd=True,
            strict_pd=(rank == n),
            rank=rank,
            pivots=tuple(pivots),
            witness=None,
            witness_value=None,
        ),
        [],
    )


def exact_psd_ldlt(M_in: Sequence[Sequence[Fraction]], compress: bool = True) -> PsdResult:
    """Exact rational symmetric LDL^T PSD decision & negative-witness extraction."""
    res, _ = exact_ldlt_all_witnesses(M_in, compress=compress)
    return res


def exact_hankel_psd_certify(
    even_moments: Sequence[Fraction],
    K: int,
    compress: bool = True,
) -> Dict[str, object]:
    """Exact PSD check for M^(K) via block decomposition M_even (+) M_odd.
    Returns full (K+1)-length integer witness v when infeasible, strictly verified
    against the full Hankel form v^T M^(K) v < 0.
    """
    M_even, M_odd = hankel_blocks(even_moments, K)
    res_e = exact_psd_ldlt(M_even, compress=compress)
    if not res_e.is_psd:
        require(res_e.witness is not None, "NO_WIT_E", "Missing even-block witness")
        v_full = [0] * (K + 1)
        for a, val in enumerate(res_e.witness):
            v_full[2 * a] = val
        qval = exact_quad_form_moments(even_moments, v_full, K)
        require(qval < 0, "FULL_WIT_E", "Embedded even witness failed v^T M^(K) v < 0")
        return {
            "is_psd": False,
            "strict_pd": False,
            "sector": "even",
            "witness": v_full,
            "witness_value": qval,
            "even_pivots": res_e.pivots,
            "odd_pivots": (),
        }

    res_o = exact_psd_ldlt(M_odd, compress=compress)
    if not res_o.is_psd:
        require(res_o.witness is not None, "NO_WIT_O", "Missing odd-block witness")
        v_full = [0] * (K + 1)
        for a, val in enumerate(res_o.witness):
            v_full[2 * a + 1] = val
        qval = exact_quad_form_moments(even_moments, v_full, K)
        require(qval < 0, "FULL_WIT_O", "Embedded odd witness failed v^T M^(K) v < 0")
        return {
            "is_psd": False,
            "strict_pd": False,
            "sector": "odd",
            "witness": v_full,
            "witness_value": qval,
            "even_pivots": res_e.pivots,
            "odd_pivots": res_o.pivots,
        }

    return {
        "is_psd": True,
        "strict_pd": bool(res_e.strict_pd and res_o.strict_pd),
        "sector": "both_psd",
        "witness": None,
        "witness_value": None,
        "even_pivots": res_e.pivots,
        "odd_pivots": res_o.pivots,
    }


# =============================================================================
# 4. Exact Continuum Box Branch-and-Prune Certifier (Zero-Float!)
# =============================================================================


@dataclass(frozen=True)
class Box2D:
    E_lo: Fraction
    E_hi: Fraction
    m2_lo: Fraction
    m2_hi: Fraction

    @property
    def area(self) -> Fraction:
        return (self.E_hi - self.E_lo) * (self.m2_hi - self.m2_lo)

    @property
    def center(self) -> Tuple[Fraction, Fraction]:
        return ((self.E_lo + self.E_hi) / 2, (self.m2_lo + self.m2_hi) / 2)

    def to_dict(self) -> Dict[str, str]:
        return {
            "E_lo": frac_to_str(self.E_lo),
            "E_hi": frac_to_str(self.E_hi),
            "m2_lo": frac_to_str(self.m2_lo),
            "m2_hi": frac_to_str(self.m2_hi),
        }


def _box_upper_bound_with_axis(
    v: Sequence[int],
    E_lo: Fraction,
    E_hi: Fraction,
    m2_lo: Fraction,
    m2_hi: Fraction,
    A_polys: Sequence[Poly],
    B_polys: Sequence[Poly],
    K: int,
) -> Tuple[Fraction, Fraction, str]:
    """Exact continuum upper bound plus dominant-slack axis ('E' or 'm2')."""
    E_c = (E_lo + E_hi) / 2
    r_E = (E_hi - E_lo) / 2
    m2_c = (m2_lo + m2_hi) / 2
    r_m = (m2_hi - m2_lo) / 2

    Pv, Rv = witness_quadratic_polys(v, A_polys, B_polys, K)
    p = poly_shift(Pv, E_c)
    q = poly_shift(Rv, E_c)
    deg = max(len(p), len(q)) - 1

    p0 = p[0] if len(p) > 0 else Fraction(0, 1)
    q0 = q[0] if len(q) > 0 else Fraction(0, 1)
    q_center = p0 + q0 * m2_c
    slack_m2 = abs(q0) * r_m
    slack_E = Fraction(0, 1)

    rE_pow = r_E
    for d in range(1, deg + 1):
        pd = p[d] if d < len(p) else Fraction(0, 1)
        qd = q[d] if d < len(q) else Fraction(0, 1)
        lin_coeff = pd + qd * m2_c
        slack_E += abs(lin_coeff) * rE_pow
        slack_m2 += abs(qd) * r_m * rE_pow
        rE_pow *= r_E

    q_upper = q_center + slack_m2 + slack_E
    axis = "m2" if slack_m2 >= slack_E else "E"
    return q_upper, q_center, axis


def _try_certify_box_anharmonic(
    box: Box2D,
    mu: Fraction,
    g: Fraction,
    K_schedule: Sequence[int],
    A_full: Sequence[Poly],
    B_full: Sequence[Poly],
) -> Tuple[Optional[Dict[str, object]], bool, Optional[str], Optional[Fraction]]:
    """Try to exclude the ENTIRE continuum box via staged K-escalation.

    Returns (cert_or_None, center_infeasible, preferred_split_axis_or_None, best_ratio_or_None).
    Staged escalation eliminates >90% of coarse boxes at K<=4 in microseconds
    before ever running higher-order exact LDL^T.
    """
    E_c, m2_c = box.center
    center_infeasible = False
    best_axis: Optional[str] = None
    best_ratio: Optional[Fraction] = None

    for K_tier in K_schedule:
        m_center = moments_anharmonic(E_c, m2_c, mu, g, K_tier)
        M_even, M_odd = hankel_blocks(m_center, K_tier)

        for compress_flag in (True, False):
            _, wits_e = exact_ldlt_all_witnesses(M_even, compress=compress_flag)
            _, wits_o = exact_ldlt_all_witnesses(M_odd, compress=compress_flag)

            candidates: List[Tuple[int, str, List[int]]] = []
            for k_idx, v_sub, _ in wits_e:
                k_eff = 2 * k_idx
                if k_eff <= K_tier:
                    v_full = [0] * (k_eff + 1)
                    for a in range(min(len(v_sub), k_idx + 1)):
                        v_full[2 * a] = v_sub[a]
                    if any(v_full):
                        candidates.append((k_eff, "even", v_full))
            for k_idx, v_sub, _ in wits_o:
                k_eff = 2 * k_idx + 1
                if k_eff <= K_tier:
                    v_full = [0] * (k_eff + 1)
                    for a in range(min(len(v_sub), k_idx + 1)):
                        v_full[2 * a + 1] = v_sub[a]
                    if any(v_full):
                        candidates.append((k_eff, "odd", v_full))

            if not candidates:
                # Center is PSD at this K_tier; no need for uncompressed pass
                break

            center_infeasible = True
            candidates.sort(key=lambda item: item[0])
            for k_eff, sector, v_cand in candidates:
                q_up, q_cen, axis = _box_upper_bound_with_axis(
                    v_cand,
                    box.E_lo,
                    box.E_hi,
                    box.m2_lo,
                    box.m2_hi,
                    A_full[: k_eff + 1],
                    B_full[: k_eff + 1],
                    k_eff,
                )
                if q_up < 0:
                    return (
                        {
                            "box": box.to_dict(),
                            "K": k_eff,
                            "sector": sector,
                            "witness": v_cand,
                            "q_center": frac_to_str(q_cen),
                            "q_upper": frac_to_str(q_up),
                        },
                        True,
                        None,
                        None,
                    )
                if q_cen < 0:
                    ratio = (q_up - q_cen) / (-q_cen)
                    if best_ratio is None or ratio < best_ratio:
                        best_ratio = ratio
                        best_axis = axis

    return None, center_infeasible, best_axis, best_ratio


def certify_region_anharmonic(
    mu: Fraction,
    g: Fraction,
    root_box: Box2D,
    K_max: int,
    target_dE: Fraction,
    target_dm2: Fraction,
    K_schedule: Optional[Sequence[int]] = None,
    max_boxes: int = 8000,
    boundary_refine_factor: int = 4,
    infeasible_polish_splits: int = 250,
) -> Dict[str, object]:
    """Adaptive BFS zero-float branch-and-prune continuum box certification over root_box.

    Partitions root_box EXACTLY into:
      - `excluded_certs`: boxes each carrying an explicit integer witness v in Z^{K+1}
        with exact rational continuum upper bound Q_upper(B) < 0 (ZERO eigenstates in B),
      - `surviving_boxes`: remaining boxes whose union is rigorously guaranteed to
        contain EVERY quantum eigenstate (E, m_2) inside root_box.
    """
    mu = to_exact_frac(mu)
    g = to_exact_frac(g)
    require(boundary_refine_factor >= 1, "BAD_REFINE", "boundary_refine_factor must be >= 1")
    if K_schedule is None:
        sched = [k for k in (4, 8, 12) if k < K_max] + [K_max]
    else:
        sched = sorted(set(K_schedule))
        require(sched[-1] == K_max, "SCHED_MAX", "K_schedule must end at K_max")

    A_full, B_full = compile_moment_polynomials_anharmonic(mu, g, K_max)

    excluded: List[Dict[str, object]] = []
    surviving_feasible: List[Box2D] = []
    surviving_infeasible: List[Tuple[Fraction, Box2D, Optional[str]]] = []
    work: deque[Box2D] = deque([root_box])
    splits = 0

    min_dE_boundary = target_dE / boundary_refine_factor
    min_dm2_boundary = target_dm2 / boundary_refine_factor

    while work:
        box = work.popleft()
        cert, center_inf, split_hint, best_ratio = _try_certify_box_anharmonic(
            box, mu, g, sched, A_full, B_full
        )
        if cert is not None:
            excluded.append(cert)
            continue

        dE = box.E_hi - box.E_lo
        dm2 = box.m2_hi - box.m2_lo
        eff_dE = min_dE_boundary if center_inf else target_dE
        eff_dm2 = min_dm2_boundary if center_inf else target_dm2
        can_split_E = dE > eff_dE
        can_split_m2 = dm2 > eff_dm2
        total_live = len(excluded) + len(surviving_feasible) + len(surviving_infeasible) + len(work)
        if (not can_split_E and not can_split_m2) or (total_live >= max_boxes):
            if center_inf and best_ratio is not None:
                surviving_infeasible.append((best_ratio, box, split_hint))
            else:
                surviving_feasible.append(box)
            continue

        splits += 1
        if split_hint == "E" and can_split_E:
            choose_E = True
        elif split_hint == "m2" and can_split_m2:
            choose_E = False
        else:
            choose_E = can_split_E and (not can_split_m2 or dE * target_dm2 >= dm2 * target_dE)

        if choose_E:
            mid = (box.E_lo + box.E_hi) / 2
            work.append(Box2D(box.E_lo, mid, box.m2_lo, box.m2_hi))
            work.append(Box2D(mid, box.E_hi, box.m2_lo, box.m2_hi))
        else:
            mid = (box.m2_lo + box.m2_hi) / 2
            work.append(Box2D(box.E_lo, box.E_hi, box.m2_lo, mid))
            work.append(Box2D(box.E_lo, box.E_hi, mid, box.m2_hi))

    # Post-BFS polish strictly on infeasible rim boxes sitting near zero-contour crossings.
    # Prioritize outer-hull outliers (furthest in E from the feasible core median) so isolated
    # zero-contour crossings collapse in a handful of bisections before touching interior rims.
    if surviving_feasible:
        e_mids = sorted((b.E_lo + b.E_hi) / 2 for b in surviving_feasible)
        e_anchor = e_mids[len(e_mids) // 2]
        surviving_infeasible.sort(
            key=lambda item: (-abs((item[1].E_lo + item[1].E_hi) / 2 - e_anchor), item[0])
        )
    else:
        surviving_infeasible.sort(key=lambda item: item[0])
    polish_queue: deque[Tuple[Box2D, Optional[str], int]] = deque(
        (b, hint, 0) for _, b, hint in surviving_infeasible
    )
    surviving: List[Box2D] = list(surviving_feasible)
    polish_used = 0
    max_polish_depth = 14
    while polish_queue:
        box, split_hint, depth = polish_queue.popleft()
        if depth > 0:
            cert, center_inf, split_hint, _ = _try_certify_box_anharmonic(
                box, mu, g, sched, A_full, B_full
            )
            if cert is not None:
                excluded.append(cert)
                continue
            if not center_inf:
                surviving.append(box)
                continue
        if polish_used >= infeasible_polish_splits or depth >= max_polish_depth:
            surviving.append(box)
            continue
        polish_used += 1
        splits += 1
        dE = box.E_hi - box.E_lo
        dm2 = box.m2_hi - box.m2_lo
        if split_hint == "E":
            choose_E = True
        elif split_hint == "m2":
            choose_E = False
        else:
            choose_E = dE * target_dm2 >= dm2 * target_dE
        if choose_E:
            mid = (box.E_lo + box.E_hi) / 2
            polish_queue.appendleft((Box2D(mid, box.E_hi, box.m2_lo, box.m2_hi), None, depth + 1))
            polish_queue.appendleft((Box2D(box.E_lo, mid, box.m2_lo, box.m2_hi), None, depth + 1))
        else:
            mid = (box.m2_lo + box.m2_hi) / 2
            polish_queue.appendleft((Box2D(box.E_lo, box.E_hi, mid, box.m2_hi), None, depth + 1))
            polish_queue.appendleft((Box2D(box.E_lo, box.E_hi, box.m2_lo, mid), None, depth + 1))

    # Exact area conservation check
    excl_area = Fraction(0, 1)
    for c in excluded:
        b = c["box"]
        require(isinstance(b, dict), "BOX_DICT", "Malformed excluded box")
        excl_area += (str_to_frac(b["E_hi"]) - str_to_frac(b["E_lo"])) * (
            str_to_frac(b["m2_hi"]) - str_to_frac(b["m2_lo"])
        )
    surv_area = sum((b.area for b in surviving), Fraction(0, 1))
    require(excl_area + surv_area == root_box.area, "AREA_MISMATCH", "Exact box partition area failed")

    # Group surviving boxes into connected components (touching boxes share an edge or corner)
    islands = _cluster_surviving_boxes(surviving)

    return {
        "mu": frac_to_str(mu),
        "g": frac_to_str(g),
        "K_max": K_max,
        "root_box": root_box.to_dict(),
        "target_dE": frac_to_str(target_dE),
        "target_dm2": frac_to_str(target_dm2),
        "splits": splits,
        "excluded_count": len(excluded),
        "surviving_count": len(surviving),
        "excluded_area": frac_to_str(excl_area),
        "surviving_area": frac_to_str(surv_area),
        "root_area": frac_to_str(root_box.area),
        "islands": islands,
        "excluded_certs": excluded,
        "surviving_boxes": [b.to_dict() for b in surviving],
    }


def _boxes_touch(a: Box2D, b: Box2D) -> bool:
    return (a.E_lo <= b.E_hi and b.E_lo <= a.E_hi) and (a.m2_lo <= b.m2_hi and b.m2_lo <= a.m2_hi)


def _cluster_surviving_boxes(boxes: Sequence[Box2D]) -> List[Dict[str, object]]:
    """Find connected components of surviving boxes (exact rational boundary touch)."""
    n = len(boxes)
    visited = [False] * n
    islands: List[Dict[str, object]] = []
    for i in range(n):
        if visited[i]:
            continue
        comp: List[Box2D] = []
        q: deque[int] = deque([i])
        visited[i] = True
        while q:
            u = q.popleft()
            comp.append(boxes[u])
            for v in range(n):
                if not visited[v] and _boxes_touch(boxes[u], boxes[v]):
                    visited[v] = True
                    q.append(v)
        E_lo = min(b.E_lo for b in comp)
        E_hi = max(b.E_hi for b in comp)
        m2_lo = min(b.m2_lo for b in comp)
        m2_hi = max(b.m2_hi for b in comp)
        islands.append({
            "box_count": len(comp),
            "E_lo": frac_to_str(E_lo),
            "E_hi": frac_to_str(E_hi),
            "E_width": frac_to_str(E_hi - E_lo),
            "m2_lo": frac_to_str(m2_lo),
            "m2_hi": frac_to_str(m2_hi),
            "m2_width": frac_to_str(m2_hi - m2_lo),
        })
    islands.sort(key=lambda d: str_to_frac(str(d["E_lo"])))
    return islands


def verify_region_certificate(cert_bundle: Dict[str, object]) -> Dict[str, object]:
    """Fail-closed independent verifier for an entire continuum box certificate bundle.

    Checks:
      1. Every excluded box has valid rational bounds (lo < hi), integer witness of length K+1,
         and independently recomputed continuum upper bound Q_upper < 0 (matching stored value).
      2. Exact geometric partition: sum of excluded + surviving areas equals root box area,
         and all boxes lie strictly within root_box with zero interior overlap!
      3. Every reported island strictly encloses all surviving boxes in its component.
    """
    mu = str_to_frac(str(cert_bundle["mu"]))
    g = str_to_frac(str(cert_bundle["g"]))
    K_max = int(cert_bundle["K_max"])
    rb = cert_bundle["root_box"]
    require(isinstance(rb, dict), "BAD_ROOT", "root_box must be dict")
    root = Box2D(
        str_to_frac(rb["E_lo"]),
        str_to_frac(rb["E_hi"]),
        str_to_frac(rb["m2_lo"]),
        str_to_frac(rb["m2_hi"]),
    )
    require(root.E_lo < root.E_hi and root.m2_lo < root.m2_hi, "BAD_ROOT_DIM", "Degenerate root box")

    A_full, B_full = compile_moment_polynomials_anharmonic(mu, g, K_max)

    all_boxes: List[Box2D] = []
    excluded_certs = cert_bundle["excluded_certs"]
    surviving_boxes = cert_bundle["surviving_boxes"]
    require(isinstance(excluded_certs, list) and isinstance(surviving_boxes, list), "BAD_LISTS", "Expected lists")
    if "excluded_count" in cert_bundle:
        require(
            isinstance(cert_bundle["excluded_count"], int)
            and not isinstance(cert_bundle["excluded_count"], bool)
            and cert_bundle["excluded_count"] == len(excluded_certs),
            "EXCL_COUNT_MISMATCH",
            "excluded_count does not match len(excluded_certs)",
        )
    if "surviving_count" in cert_bundle:
        require(
            isinstance(cert_bundle["surviving_count"], int)
            and not isinstance(cert_bundle["surviving_count"], bool)
            and cert_bundle["surviving_count"] == len(surviving_boxes),
            "SURV_COUNT_MISMATCH",
            "surviving_count does not match len(surviving_boxes)",
        )

    for idx, rec in enumerate(excluded_certs):
        require(isinstance(rec, dict), "BAD_REC", f"Record {idx} not dict")
        b = rec["box"]
        box = Box2D(
            str_to_frac(b["E_lo"]),
            str_to_frac(b["E_hi"]),
            str_to_frac(b["m2_lo"]),
            str_to_frac(b["m2_hi"]),
        )
        require(box.E_lo < box.E_hi and box.m2_lo < box.m2_hi, "DEGEN_BOX", f"Degenerate box {idx}")
        require(
            root.E_lo <= box.E_lo and box.E_hi <= root.E_hi
            and root.m2_lo <= box.m2_lo and box.m2_hi <= root.m2_hi,
            "BOX_OUTSIDE_ROOT",
            f"Excluded box {idx} outside root_box",
        )
        K_rec = int(rec["K"])
        require(1 <= K_rec <= K_max, "BAD_K_REC", f"Invalid K={K_rec} at record {idx}")
        wit = rec["witness"]
        require(isinstance(wit, list) and len(wit) == K_rec + 1, "BAD_WIT", f"Bad witness at {idx}")
        q_up, q_cen = box_upper_bound_anharmonic(
            wit,
            box.E_lo,
            box.E_hi,
            box.m2_lo,
            box.m2_hi,
            A_full[: K_rec + 1],
            B_full[: K_rec + 1],
            K_rec,
        )
        require(q_up < 0, "NOT_EXCLUDED", f"Box {idx} upper bound {q_up} is NOT < 0")
        require("q_upper" in rec, "MISSING_Q_UP", f"Missing q_upper at {idx}")
        require("q_center" in rec, "MISSING_Q_CEN", f"Missing q_center at {idx}")
        require(q_up == str_to_frac(str(rec["q_upper"])), "Q_UP_MISMATCH", f"q_upper mismatch at {idx}")
        require(q_cen == str_to_frac(str(rec["q_center"])), "Q_CEN_MISMATCH", f"q_center mismatch at {idx}")
        all_boxes.append(box)

    surv_objs: List[Box2D] = []
    for idx, b in enumerate(surviving_boxes):
        box = Box2D(
            str_to_frac(b["E_lo"]),
            str_to_frac(b["E_hi"]),
            str_to_frac(b["m2_lo"]),
            str_to_frac(b["m2_hi"]),
        )
        require(box.E_lo < box.E_hi and box.m2_lo < box.m2_hi, "DEGEN_SURV", f"Degenerate surviving box {idx}")
        require(
            root.E_lo <= box.E_lo and box.E_hi <= root.E_hi
            and root.m2_lo <= box.m2_lo and box.m2_hi <= root.m2_hi,
            "SURV_OUTSIDE_ROOT",
            f"Surviving box {idx} outside root_box",
        )
        surv_objs.append(box)
        all_boxes.append(box)

    # Exact area sum + pairwise zero-interior-overlap check (sweep-line on E_lo)
    total_area = sum((b.area for b in all_boxes), Fraction(0, 1))
    require(total_area == root.area, "AREA_PARTITION", f"Area sum {total_area} != root area {root.area}")

    ordered = sorted(all_boxes, key=lambda b: (b.E_lo, b.m2_lo))
    for i in range(len(ordered)):
        bi = ordered[i]
        for j in range(i + 1, len(ordered)):
            bj = ordered[j]
            if bj.E_lo >= bi.E_hi:
                break
            # E interiors overlap; m2 interiors must be disjoint!
            if bi.m2_lo < bj.m2_hi and bj.m2_lo < bi.m2_hi:
                raise BootstrapError(f"[BOX_OVERLAP] Interior overlap between boxes {i} and {j}")

    re_islands = _cluster_surviving_boxes(surv_objs)
    if "islands" in cert_bundle:
        require(re_islands == cert_bundle["islands"], "ISLAND_MISMATCH", "Recomputed islands differ from stored")

    return {
        "verified": True,
        "excluded_verified": len(excluded_certs),
        "surviving_verified": len(surv_objs),
        "island_count": len(re_islands),
    }


# =============================================================================
# 4b. Strict JSON & Sharded Continuum Box-Certificate I/O (Zero-Float)
# =============================================================================

MAX_SHARD_BYTES = 700_000


def _reject_duplicate_json_keys(pairs: List[Tuple[str, object]]) -> Dict[str, object]:
    """Fail-closed object_pairs_hook rejecting duplicate JSON object keys."""
    out: Dict[str, object] = {}
    for k, v in pairs:
        require(k not in out, "DUP_JSON_KEY", f"Duplicate JSON object key: {k!r}")
        out[k] = v
    return out


def read_json_strict(path: str) -> Dict[str, object]:
    """Read a JSON object from disk while rejecting duplicate keys."""
    with open(path, "r", encoding="utf-8") as fh:
        data = json.load(fh, object_pairs_hook=_reject_duplicate_json_keys)
    require(isinstance(data, dict), "JSON_ROOT", f"Expected JSON object in {path}")
    return data


def _json_compact_bytes(obj: object) -> bytes:
    return (json.dumps(obj, separators=(",", ":"), sort_keys=False) + "\n").encode("utf-8")


def write_sharded_box_bundle(
    results_dir: str,
    bundle_id: str,
    payload: Dict[str, object],
    max_shard_bytes: int = MAX_SHARD_BYTES,
) -> List[str]:
    """Serialize a box-certificate bundle into compact minified JSON shards < max_shard_bytes."""
    require(isinstance(max_shard_bytes, int) and max_shard_bytes >= 65536, "BAD_SHARD_CAP", "Invalid max_shard_bytes")
    require(payload.get("oracle_class") == "exact", "BAD_ORACLE", "Expected oracle_class='exact'")
    orig_cases = payload.get("cases")
    require(isinstance(orig_cases, list) and len(orig_cases) > 0, "EMPTY_CASES", "Expected non-empty cases list")

    header_cases: List[Dict[str, object]] = []
    case_excluded_lists: List[Tuple[str, List[Dict[str, object]]]] = []
    seen_ids: Dict[str, bool] = {}
    for case in orig_cases:
        require(isinstance(case, dict), "BAD_CASE", "Case must be dict")
        cid = str(case["case_id"])
        require(cid not in seen_ids, "DUP_CASE_ID", f"Duplicate case_id {cid!r}")
        seen_ids[cid] = True
        cert = case["certificate"]
        require(isinstance(cert, dict), "BAD_CERT", f"Case {cid} missing certificate")
        excl_list = cert["excluded_certs"]
        require(isinstance(excl_list, list), "BAD_EXCL", f"Case {cid} excluded_certs must be list")
        cert_hdr = dict(cert)
        cert_hdr["excluded_certs"] = []
        cert_hdr["excluded_count"] = len(excl_list)
        case_hdr = dict(case)
        case_hdr["certificate"] = cert_hdr
        header_cases.append(case_hdr)
        case_excluded_lists.append((cid, excl_list))

    # Reserve headroom for 2-digit shard_index/shard_count and newline.
    safety_margin = 64

    def _new_shard(idx: int, include_cases: bool) -> Dict[str, object]:
        obj: Dict[str, object] = {
            "oracle_class": "exact",
            "bundle_id": bundle_id,
            "shard_index": idx,
            "shard_count": 99,
        }
        if include_cases:
            obj["cases"] = header_cases
        obj["excluded_chunks"] = []
        return obj

    shards: List[Dict[str, object]] = [_new_shard(0, include_cases=True)]
    cur_shard = shards[0]
    cur_size = len(_json_compact_bytes(cur_shard))
    require(
        cur_size + safety_margin <= max_shard_bytes,
        "HEADER_OVERSIZE",
        f"{bundle_id} part00 header ({cur_size} B) exceeds max_shard_bytes ({max_shard_bytes} B)",
    )

    for cid, excl_list in case_excluded_lists:
        cur_chunk: Optional[Dict[str, object]] = None
        for idx, item in enumerate(excl_list):
            item_bytes = len(json.dumps(item, separators=(",", ":"), sort_keys=False).encode("utf-8"))
            if cur_chunk is None:
                chunk_stub = {"case_id": cid, "start_index": idx, "excluded_certs": []}
                stub_bytes = len(json.dumps(chunk_stub, separators=(",", ":"), sort_keys=False).encode("utf-8"))
                chunks_list = cur_shard["excluded_chunks"]
                sep_bytes = 1 if len(chunks_list) > 0 else 0
                if cur_size + sep_bytes + stub_bytes + item_bytes + safety_margin > max_shard_bytes:
                    cur_shard = _new_shard(len(shards), include_cases=False)
                    shards.append(cur_shard)
                    cur_size = len(_json_compact_bytes(cur_shard))
                    chunks_list = cur_shard["excluded_chunks"]
                    sep_bytes = 0
                cur_chunk = {"case_id": cid, "start_index": idx, "excluded_certs": [item]}
                chunks_list.append(cur_chunk)
                cur_size += sep_bytes + stub_bytes + item_bytes
            else:
                if cur_size + 1 + item_bytes + safety_margin > max_shard_bytes:
                    cur_shard = _new_shard(len(shards), include_cases=False)
                    shards.append(cur_shard)
                    cur_size = len(_json_compact_bytes(cur_shard))
                    chunk_stub = {"case_id": cid, "start_index": idx, "excluded_certs": []}
                    stub_bytes = len(json.dumps(chunk_stub, separators=(",", ":"), sort_keys=False).encode("utf-8"))
                    cur_chunk = {"case_id": cid, "start_index": idx, "excluded_certs": [item]}
                    cur_shard["excluded_chunks"].append(cur_chunk)
                    cur_size += stub_bytes + item_bytes
                else:
                    cur_chunk["excluded_certs"].append(item)
                    cur_size += 1 + item_bytes

    shard_count = len(shards)
    require(1 <= shard_count <= 64, "SHARD_COUNT_RANGE", f"Unexpected shard_count={shard_count}")

    os.makedirs(results_dir, exist_ok=True)
    # Remove any legacy monolithic file or stale shards for this bundle_id
    legacy_path = os.path.join(results_dir, f"{bundle_id}.json")
    if os.path.exists(legacy_path):
        os.remove(legacy_path)
    part_re = re.compile(rf"^{re.escape(bundle_id)}_part\d+\.json$")
    for existing in os.listdir(results_dir):
        if part_re.match(existing):
            os.remove(os.path.join(results_dir, existing))

    written: List[str] = []
    for s_idx, shard in enumerate(shards):
        shard["shard_index"] = s_idx
        shard["shard_count"] = shard_count
        raw = _json_compact_bytes(shard)
        require(
            len(raw) <= max_shard_bytes,
            "SHARD_OVERSIZE",
            f"{bundle_id}_part{s_idx:02d}.json size {len(raw)} > {max_shard_bytes}",
        )
        out_path = os.path.join(results_dir, f"{bundle_id}_part{s_idx:02d}.json")
        with open(out_path, "wb") as fh:
            fh.write(raw)
        written.append(out_path)
    return written


def load_sharded_box_bundle(results_dir: str, bundle_id: str) -> Dict[str, object]:
    """Fail-closed loader reassembling all exact shards of a continuum box bundle."""
    require(os.path.isdir(results_dir), "NO_RESULTS_DIR", f"Missing directory: {results_dir}")
    legacy_path = os.path.join(results_dir, f"{bundle_id}.json")
    require(
        not os.path.exists(legacy_path),
        "LEGACY_MONOLITH_PRESENT",
        f"Unexpected monolithic file present alongside sharded bundle: {legacy_path}",
    )

    part0_path = os.path.join(results_dir, f"{bundle_id}_part00.json")
    require(os.path.isfile(part0_path), "MISSING_PART00", f"Missing shard {part0_path}")
    part0 = read_json_strict(part0_path)
    require(part0.get("oracle_class") == "exact", "BAD_SHARD_ORACLE", f"{part0_path}: oracle_class != 'exact'")
    require(part0.get("bundle_id") == bundle_id, "BAD_BUNDLE_ID", f"{part0_path}: bundle_id mismatch")
    require(part0.get("shard_index") == 0, "BAD_SHARD_IDX", f"{part0_path}: shard_index != 0")
    shard_count = part0.get("shard_count")
    require(
        isinstance(shard_count, int) and not isinstance(shard_count, bool) and 1 <= shard_count <= 64,
        "BAD_SHARD_COUNT",
        f"{part0_path}: invalid shard_count={shard_count!r}",
    )

    # Verify exact shard filename set on disk (rejects missing or extra trailing shards)
    part_re = re.compile(rf"^{re.escape(bundle_id)}_part\d+\.json$")
    on_disk = sorted(fn for fn in os.listdir(results_dir) if part_re.match(fn))
    expected_files = [f"{bundle_id}_part{s:02d}.json" for s in range(shard_count)]
    require(
        on_disk == expected_files,
        "SHARD_SET_MISMATCH",
        f"{bundle_id}: disk shards {on_disk} != expected {expected_files}",
    )

    cases = part0.get("cases")
    require(isinstance(cases, list) and len(cases) > 0, "EMPTY_CASES", f"{part0_path}: missing cases")
    case_map: Dict[str, Dict[str, object]] = {}
    seen_excl: Dict[str, int] = {}
    expected_excl: Dict[str, int] = {}
    for case in cases:
        require(isinstance(case, dict), "BAD_CASE", f"{part0_path}: case must be dict")
        cid = case.get("case_id")
        require(isinstance(cid, str) and cid and cid not in case_map, "BAD_CASE_ID", f"Bad/dup case_id {cid!r}")
        cert = case.get("certificate")
        require(isinstance(cert, dict), "BAD_CERT", f"Case {cid} missing certificate")
        hdr_excl = cert.get("excluded_certs")
        require(
            isinstance(hdr_excl, list) and len(hdr_excl) == 0,
            "NONEMPTY_HEADER_EXCL",
            f"Case {cid} part00 certificate.excluded_certs must be empty []",
        )
        ecount = cert.get("excluded_count")
        require(
            isinstance(ecount, int) and not isinstance(ecount, bool) and ecount >= 0,
            "BAD_EXCL_COUNT",
            f"Case {cid} invalid excluded_count",
        )
        cert["excluded_certs"] = []
        case_map[cid] = case
        seen_excl[cid] = 0
        expected_excl[cid] = ecount

    for s_idx in range(shard_count):
        if s_idx == 0:
            shard = part0
            s_path = part0_path
        else:
            s_path = os.path.join(results_dir, f"{bundle_id}_part{s_idx:02d}.json")
            shard = read_json_strict(s_path)
            require(shard.get("oracle_class") == "exact", "BAD_SHARD_ORACLE", f"{s_path}: oracle_class != 'exact'")
            require(shard.get("bundle_id") == bundle_id, "BAD_BUNDLE_ID", f"{s_path}: bundle_id mismatch")
            require(shard.get("shard_index") == s_idx, "BAD_SHARD_IDX", f"{s_path}: shard_index mismatch")
            require(shard.get("shard_count") == shard_count, "BAD_SHARD_COUNT", f"{s_path}: shard_count mismatch")
            require("cases" not in shard, "UNEXPECTED_CASES", f"{s_path}: only part00 may carry cases")
        chunks = shard.get("excluded_chunks")
        require(isinstance(chunks, list), "BAD_CHUNKS", f"{s_path}: excluded_chunks must be list")
        for chunk in chunks:
            require(isinstance(chunk, dict), "BAD_CHUNK", f"{s_path}: chunk must be dict")
            cid = chunk.get("case_id")
            require(isinstance(cid, str) and cid in case_map, "UNKNOWN_CHUNK_CASE", f"{s_path}: unknown case_id {cid!r}")
            start_idx = chunk.get("start_index")
            require(
                isinstance(start_idx, int) and not isinstance(start_idx, bool) and start_idx == seen_excl[cid],
                "CHUNK_INDEX_GAP",
                f"{s_path}: case {cid} start_index {start_idx!r} != expected {seen_excl[cid]}",
            )
            items = chunk.get("excluded_certs")
            require(isinstance(items, list) and len(items) > 0, "EMPTY_CHUNK", f"{s_path}: empty excluded_certs chunk")
            case_map[cid]["certificate"]["excluded_certs"].extend(items)
            seen_excl[cid] += len(items)

    for cid, exp in expected_excl.items():
        require(
            seen_excl[cid] == exp,
            "EXCL_TOTAL_MISMATCH",
            f"{bundle_id}: case {cid} reassembled {seen_excl[cid]} excluded boxes != declared {exp}",
        )

    return {"oracle_class": "exact", "cases": cases}


# =============================================================================
# 5. Exact Analytic Null Controls (Harmonic Oscillator & Negative-Energy Theorem)
# =============================================================================


def run_analytic_null_controls(K_max: int = 12) -> Dict[str, object]:
    """Verify exact analytic null controls:
      1. Harmonic oscillator (mu = 1, g = 0): exact eigenstates E_n = 2n + 1
         (n = 0, 1, 2, 3, 4) satisfy M^(K)(E_n) > 0 strictly for ALL K = 1..K_max
         (0 false exclusions!), and exact Gaussian moment formula holds for E_0 = 1.
      2. Off-eigenstate harmonic energies (e.g. E = 0, 1/2, 2, 4, -1) are certified
         excluded with explicit integer witnesses v in Z^{K+1}, v^T M^(K) v < 0.
      3. Negative energy E < 0 exclusion for all mu >= 0, g > 0 via K = 2 exact LDL^T
         and virial identity E = 2*mu*m2 + 3*g*m4.
      4. Rescaling equivalences (H = 2*H_half and canonical dilation).
    """
    mu1 = Fraction(1, 1)
    eigenstate_checks: List[Dict[str, object]] = []
    for n in range(5):
        En = Fraction(2 * n + 1, 1)
        m = moments_harmonic(En, mu1, K_max)
        require(m[1] == En / 2, "HO_M2", f"Expected m_2 = E_n/2 at n={n}")
        require(verify_heisenberg_master_identity(m, En, mu1, Fraction(0, 1)), "HO_ID", "HO recursion failed")
        if n == 0:
            # Verify exact ground-state Gaussian moments m_{2s} = (2s-1)!! / 2^s
            dfact = 1
            for s in range(K_max + 1):
                expected = Fraction(dfact, 1 << s)
                require(m[s] == expected, "HO_GAUSS", f"Gaussian moment mismatch at s={s}")
                dfact *= (2 * s + 1)
        chk = exact_hankel_psd_certify(m, K_max, compress=True)
        require(bool(chk["is_psd"]) and bool(chk["strict_pd"]), "HO_FALSE_EXCL", f"False exclusion at E_{n}={En}")
        eigenstate_checks.append({
            "level_n": n,
            "E": frac_to_str(En),
            "m2": frac_to_str(m[1]),
            "K": K_max,
            "is_psd": True,
            "strict_pd": True,
            "min_even_pivot": frac_to_str(min(chk["even_pivots"])),
            "min_odd_pivot": frac_to_str(min(chk["odd_pivots"])),
        })

    # Off-eigenstate harmonic exclusions with explicit integer witnesses
    off_energies = [
        Fraction(-1, 1),
        Fraction(0, 1),
        Fraction(1, 2),
        Fraction(3, 2),
        Fraction(2, 1),
        Fraction(5, 2),
        Fraction(4, 1),
    ]
    off_exclusions: List[Dict[str, object]] = []
    H_polys = compile_moment_polynomials_harmonic(mu1, K_max)
    for E_off in off_energies:
        m = moments_harmonic(E_off, mu1, K_max)
        found = None
        for K_try in range(1, K_max + 1):
            chk = exact_hankel_psd_certify(m[: K_try + 1], K_try, compress=True)
            if not chk["is_psd"]:
                v = chk["witness"]
                require(isinstance(v, list), "HO_WIT", "Expected witness list")
                q_up, q_cen = box_upper_bound_harmonic(v, E_off, E_off, H_polys[: K_try + 1], K_try)
                require(q_up == q_cen and q_cen < 0, "HO_POLY_MATCH", "Polynomial eval mismatch")
                found = {
                    "E": frac_to_str(E_off),
                    "K_excluded": K_try,
                    "sector": chk["sector"],
                    "witness": v,
                    "witness_value": frac_to_str(q_cen),
                }
                break
        require(found is not None, "HO_NO_EXCL", f"Failed to exclude off-eigenstate E={E_off} by K={K_max}")
        off_exclusions.append(found)

    # Negative-energy exclusion sanity across (mu, g, E < 0, m2)
    neg_energy_checks: List[Dict[str, object]] = []
    for mu_val, g_val in [(Fraction(0, 1), Fraction(1, 1)), (Fraction(1, 1), Fraction(1, 1)), (Fraction(1, 1), Fraction(1, 10))]:
        for E_neg in (Fraction(-1, 100), Fraction(-1, 1)):
            for m2_test in (Fraction(-1, 2), Fraction(0, 1), Fraction(1, 4), Fraction(1, 1)):
                m = moments_anharmonic(E_neg, m2_test, mu_val, g_val, 2)
                # Verify virial identity E = 2*mu*m2 + 3*g*m4
                require(Fraction(2, 1) * mu_val * m[1] + Fraction(3, 1) * g_val * m[2] == E_neg, "VIRIAL", "Virial failed")
                chk = exact_hankel_psd_certify(m, 2, compress=True)
                require(not chk["is_psd"], "NEG_E_NOT_EXCL", f"Failed to exclude E={E_neg} at K=2")
                neg_energy_checks.append({
                    "mu": frac_to_str(mu_val),
                    "g": frac_to_str(g_val),
                    "E": frac_to_str(E_neg),
                    "m2": frac_to_str(m2_test),
                    "K": 2,
                    "witness": chk["witness"],
                    "witness_value": frac_to_str(chk["witness_value"]),
                })

    # Rescaling checks
    rescale_res = verify_rescaling_equivalences(
        E=Fraction(7, 5),
        m2=Fraction(18, 50),
        mu=Fraction(1, 1),
        g=Fraction(1, 1),
        K=K_max,
        alpha=Fraction(3, 2),
    )

    return {
        "K_max": K_max,
        "harmonic_eigenstates": eigenstate_checks,
        "harmonic_off_eigenstate_exclusions": off_exclusions,
        "negative_energy_k2_exclusions": neg_energy_checks,
        "rescaling_equivalence": rescale_res,
    }


def _selftest() -> None:
    res = run_analytic_null_controls(K_max=12)
    # Also test exact polynomial vs direct moment recursion agreement at K=10
    mu, g, K = Fraction(1, 1), Fraction(1, 1), 10
    A, B = compile_moment_polynomials_anharmonic(mu, g, K)
    E_t, m2_t = Fraction(139235, 100000), Fraction(36202, 100000)
    m_dir = moments_anharmonic(E_t, m2_t, mu, g, K)
    for s in range(K + 1):
        val = poly_eval(A[s], E_t) + poly_eval(B[s], E_t) * m2_t
        require(val == m_dir[s], "POLY_VS_DIR", f"Poly vs direct mismatch at s={s}")
    print(
        f"QBOOTSTRAP_EXACT_SELFTEST_OK "
        f"(ho_eigen={len(res['harmonic_eigenstates'])}, "
        f"ho_excl={len(res['harmonic_off_eigenstate_exclusions'])}, "
        f"negE_excl={len(res['negative_energy_k2_exclusions'])}, K=12)"
    )


if __name__ == "__main__":
    _selftest()
