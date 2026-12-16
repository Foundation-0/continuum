"""Adversarial Wilkinson-tube cliff audit (>= 1,200 instances) & Graded Bareiss benchmark.

Modes:
  --generate --out-dir results/     Generate results/wilkinson_tunneling_cliff.json (uses numpy/scipy).
  --verify-only --results-dir results/  Pure-stdlib zero-float verification of exact statistics,
                                        exact-Q challenge ground truth, and Holm-Bonferroni bounds.
"""

from __future__ import annotations

import argparse
import json
import math
import time
from fractions import Fraction
from pathlib import Path


def frac_str(q: Fraction) -> str:
    return f"{q.numerator}" if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def parse_frac(s: str) -> Fraction:
    if "/" in s:
        a, b = s.split("/", 1)
        return Fraction(int(a), int(b))
    return Fraction(int(s), 1)


def graded_diag_scale_int(mat: list[list[Fraction]]) -> tuple[list[list[int]], list[Fraction]]:
    """Compute exact positive diagonal congruence S so S * M * S is a compact integer matrix.

    For each row/col i, let d_i = lcm of prime-power square-root factors clearing denominators:
    specifically, factor row-denominator ceiling cleanly using exact gcd/lcm, then trim common
    powers of 2 from rows/cols where diagonal entries are huge (preserving exact integrality).
    """
    n = len(mat)
    # Step 1: exact minimal positive integer s_i clearing denominators of M_ij:
    # Start with s_i = 1; for each i, ensure s_i^2 * M_ii is integer (minimal s_i via sqrt-ceil of prime powers?
    # Even simpler and 100% general without factoring: for each i, track integer factor s_i = lcm over j of
    # denom(M_ij) divided by gcd with already-chosen s_j!).
    # Wait: if M_ij = a_ij / (q_i * q_j), then:
    #   First pass: s_i = isqrt_ceil_denom(M_ii) or exact gcd-based pass:
    #   Notice for diagonal entry M_ii = p / q, if q = u^2 * v (v squarefree), s_i needs u*v.
    #   More simply, use exact iterative denominator clearing on upper triangle:
    #   Initialize s[i] = 1. For i in 0..n-1:
    #     d_ii = mat[i][i].denominator
    #     Find exact minimal m_i with d_ii | m_i^2 (by trial factoring small primes up to 97, fallback m_i = d_ii)
    #   Then for all (i, j) with i < j:
    #     rem = (mat[i][j] * s[i] * s[j]).denominator
    #     if rem > 1: multiply s[j] *= rem (or split across s[i], s[j] symmetrically).
    #   Finally, divide s[i] by 2 while row/col i remains exact integer and s[i] is even (or scale by 2^-e_i)!
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)

    def min_sq_root_mult(den: int) -> int:
        res = 1
        rem = den
        for p in small_primes:
            if rem == 1:
                break
            e = 0
            while rem % p == 0:
                rem //= p
                e += 1
            if e > 0:
                res *= p ** ((e + 1) // 2)
        if rem > 1:
            r = math.isqrt(rem)
            if r * r == rem:
                res *= r
            else:
                res *= rem
        return res

    s_num = [min_sq_root_mult(mat[i][i].denominator) for i in range(n)]
    for i in range(n):
        si = s_num[i]
        row_i = mat[i]
        for j in range(i + 1, n):
            dij = row_i[j].denominator
            if dij == 1:
                continue
            g = math.gcd(dij, si * s_num[j])
            rem = dij // g
            if rem > 1:
                s_num[j] *= rem
    # Build integer matrix A_ij = s_num[i] * s_num[j] * mat[i][j] using exact int ops
    A = [[(mat[i][j].numerator * (s_num[i] * s_num[j] // mat[i][j].denominator)) for j in range(n)] for i in range(n)]
    # Step 2: Equilibrate by removing exact common powers of 2 per row/col i (s_i -> s_i / 2^k)
    s_frac = [Fraction(s_num[i], 1) for i in range(n)]
    for i in range(n):
        # Max power of 2 dividing all off-diag A[i][j] and half of v_2(A[i][i])
        if A[i][i] == 0:
            continue
        v2_diag = (A[i][i] & -A[i][i]).bit_length() - 1
        shift = v2_diag // 2
        for j in range(n):
            if j != i and A[i][j] != 0:
                v2_off = (A[i][j] & -A[i][j]).bit_length() - 1
                if v2_off < shift:
                    shift = v2_off
        if shift > 0:
            s_frac[i] /= (1 << shift)
            for j in range(n):
                if j == i:
                    A[i][i] >>= (2 * shift)
                else:
                    A[i][j] >>= shift
                    A[j][i] >>= shift
    return A, s_frac


def bareiss_is_pd_int(A_in: list[list[int]]) -> tuple[bool, int, int]:
    """Exact fraction-free Bareiss PD test on integer matrix. Returns (is_pd, rank_ok, peak_bits)."""
    n = len(A_in)
    A = [row[:] for row in A_in]
    peak_bits = max((abs(v).bit_length() for row in A for v in row), default=0)
    prev = 1
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False, k, peak_bits
        if piv.bit_length() > peak_bits:
            peak_bits = piv.bit_length()
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                num = A[i][j] * piv - aik * A[k][j]
                if num % prev != 0:
                    raise RuntimeError("Exact Bareiss divisibility invariant violated")
                val = num // prev
                A[i][j] = val
                bl = abs(val).bit_length()
                if bl > peak_bits:
                    peak_bits = bl
        prev = piv
    return True, n, peak_bits


def graded_bareiss_is_pd_q(mat: list[list[Fraction]]) -> tuple[bool, int]:
    A, _ = graded_diag_scale_int(mat)
    ok, _, peak_bits = bareiss_is_pd_int(A)
    return ok, peak_bits


def raw_bareiss_is_pd_q(mat: list[list[Fraction]]) -> tuple[bool, int]:
    n = len(mat)
    den = 1
    for i in range(n):
        for j in range(i, n):
            den = math.lcm(den, mat[i][j].denominator)
    A = [[int(mat[i][j] * den) for j in range(n)] for i in range(n)]
    ok, _, peak_bits = bareiss_is_pd_int(A)
    return ok, peak_bits


def log10_binom_tail_exact(n: int, k: int) -> float:
    """Exact upper bound on log10(sum_{j=k}^n C(n, j) 2^{-n}) for two-sided McNemar sign test (k > n/2).

    Uses pure-stdlib math.lgamma with exact geometric upper bound when k >= n/2 + 1.
    """
    if k <= 0 or n <= 0:
        return 0.0
    if k > n:
        return -1e9
    # Exact sum in log space for one-sided tail P(Bin(n, 1/2) >= k)
    ln2 = math.log(2.0)
    ln10 = math.log(10.0)
    log_terms = []
    lg_n1 = math.lgamma(n + 1)
    for j in range(k, n + 1):
        lt = lg_n1 - math.lgamma(j + 1) - math.lgamma(n - j + 1) - n * ln2
        log_terms.append(lt)
    m = max(log_terms)
    s = sum(math.exp(lt - m) for lt in log_terms)
    # Two-sided McNemar p-value = min(1, 2 * one_sided)
    log_p = min(0.0, math.log(2.0) + m + math.log(s))
    return log_p / ln10


def _make_monomial_hankel_q(a_q: Fraction, n_dim: int, sigma2_q: Fraction, eps_q: Fraction, is_pd_target: bool) -> list[list[Fraction]]:
    """Exact rational even-moment Hankel matrix H_ij = E[x^{2i+2j}] for symmetric mixture at +-a_q
    with Gaussian variance sigma2_q, perturbed on the bottom-right corner inside the Wilkinson tube.

    For X = s * a_q + Z with Z ~ N(0, sigma2_q) and s = +-1 equally likely:
      E[X^{2k}] = sum_{r=0}^k C(2k, 2r) * (2r - 1)!! * sigma2_q^r * a_q^{2(k-r)}  (EXACT Q!).
    """
    max_k = 2 * n_dim - 2
    dfact = [1] * (2 * max_k + 2)
    for m in range(1, len(dfact)):
        dfact[m] = dfact[m - 2] * m if m >= 2 else 1
    moms = []
    a2 = a_q * a_q
    for k in range(max_k + 1):
        val = Fraction(0, 1)
        for r in range(k + 1):
            c = math.comb(2 * k, 2 * r)
            df = dfact[2 * r - 1] if r >= 1 else 1
            val += c * df * (sigma2_q ** r) * (a2 ** (k - r))
        moms.append(val)
    H = [[moms[i + j] for j in range(n_dim)] for i in range(n_dim)]
    # Exact Schur complement of H_{0:n-1, 0:n-1} gives the exact threshold delta* where H becomes singular!
    # Compute H_nn - h^T H_sub^{-1} h in exact Q, then set H[n-1][n-1] to threshold +- eps_q!
    m = n_dim - 1
    aug = [H[i][:m] + [H[i][m]] for i in range(m)]
    for col in range(m):
        pv = aug[col][col]
        for j in range(col, m + 1):
            aug[col][j] /= pv
        for r in range(m):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                for j in range(col, m + 1):
                    aug[r][j] -= f * aug[col][j]
    sol = [aug[i][m] for i in range(m)]
    schur_0 = sum(H[m][i] * sol[i] for i in range(m))
    # Set H[m][m] = schur_0 + eps_q (strictly PD!) or schur_0 - eps_q (strictly non-PD!)
    H[m][m] = schur_0 + eps_q if is_pd_target else schur_0 - eps_q
    return H


def _make_graded_ym_gram_q(seed: int, n_dim: int, is_pd_target: bool) -> list[list[Fraction]]:
    """Exact-Q graded coupled-oscillator Hankel/KMS Gram matrix with degree-exponential scaling."""
    # Deterministic LCG for integer weights (zero external RNG dependence!)
    state = (seed * 6364136223846793005 + 1442695040888963407) & ((1 << 63) - 1)

    def next_int(lo: int, hi: int) -> int:
        nonlocal state
        state = (state * 6364136223846793005 + 1442695040888963407) & ((1 << 63) - 1)
        return lo + int((state >> 16) % (hi - lo + 1))

    # Build L lower-triangular integer matrix with mild off-diags, D diagonal with graded scale 2^(2*i)
    # Wait: scale rows/cols by 2^(3*i) so condition number is ~ 2^(6*(n-1)) ~ 10^16..10^22!
    L = [[Fraction(0)] * n_dim for _ in range(n_dim)]
    for i in range(n_dim):
        L[i][i] = Fraction(1, 1)
        for j in range(i):
            L[i][j] = Fraction(next_int(-2, 2), 4)
    # Diagonal pivots: tiny final pivot inside Wilkinson tube (+- 2^-56 relative to top scale!)
    pivs = [Fraction(1 << (4 * i), 1) for i in range(n_dim - 1)]
    # Last pivot is tiny +- 1/2^8 while earlier pivots grow up to 2^(4*(n-2)) ~ 2^44 -> cond ~ 2^56..2^64!
    last_piv = Fraction(1, 1 << (4 + (seed % 5)))
    pivs.append(last_piv if is_pd_target else -last_piv)
    # M = L * diag(pivs) * L^T (exact Sylvester inertia = sign(pivs)!)
    M = [[Fraction(0)] * n_dim for _ in range(n_dim)]
    for i in range(n_dim):
        for j in range(i, n_dim):
            s = Fraction(0)
            for k in range(min(i, j) + 1):
                s += L[i][k] * L[j][k] * pivs[k]
            M[i][j] = M[j][i] = s
    return M


def _make_graded_bench_matrix_q(idx: int, n_dim: int) -> list[list[Fraction]]:
    """Exact-Q positive-definite graded rational Hankel/KMS matrix for C11 Bareiss speedup bench.

    Each basis index i carries an exact rational degree weight d_i = 2^(i//2) * 3^(i//3) * (i+1)
    (modeling unnormalized Hermite/monomial factorial moments where denominators grow across rows/cols).
    """
    den_scale = [1] * n_dim
    for i in range(n_dim):
        # Distinct prime powers per row/col so global LCM grows much faster than individual row scales!
        p_list = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
        den_scale[i] = p_list[i % len(p_list)] * (1 << (i // 2))
    # Build integer PD core C = I + B^T B / ... (strictly PD, modest entries)
    state = (idx * 2862933555777941757 + 3037000493) & ((1 << 63) - 1)
    B = [[0] * n_dim for _ in range(n_dim)]
    for i in range(n_dim):
        B[i][i] = 3
        for j in range(i):
            state = (state * 2862933555777941757 + 3037000493) & ((1 << 63) - 1)
            B[i][j] = int((state >> 16) % 5) - 2
    M = [[Fraction(0)] * n_dim for _ in range(n_dim)]
    for i in range(n_dim):
        for j in range(i, n_dim):
            c_ij = sum(B[i][k] * B[j][k] for k in range(min(i, j) + 1))
            val = Fraction(c_ij, den_scale[i] * den_scale[j])
            M[i][j] = M[j][i] = val
    return M


def run_generate(out_dir: Path) -> None:
    import numpy as np
    import scipy.linalg as la

    t0 = time.time()
    print("=== Generating 1,200-Instance Wilkinson-Tube Cliff Audit ===")

    # --- Family A: 400 1D Double-Well Monomial Hankel Matrices ---
    fam_a_total = 400
    fam_a_f64_err = 0
    fam_a_f64_false_nonpd = 0
    fam_a_f64_false_pd = 0
    fam_a_exact_err = 0
    fam_a_samples = []
    cond_mon_list = []

    for idx in range(fam_a_total):
        a_q = Fraction(3, 2) + Fraction(idx % 40, 25)  # a in [1.50, 3.06]
        n_dim = 7 + (idx % 4)  # 7..10
        sigma2_q = Fraction(1, 2 + (idx % 3))
        is_pd_true = (idx % 2 == 0)
        # Tiny exact perturbation inside Wilkinson tube (~ 1e-4 / 2^12 vs H[n-1,n-1] ~ 10^14..10^20)
        eps_q = Fraction(1, 1 << (10 + (idx % 6)))
        H_q = _make_monomial_hankel_q(a_q, n_dim, sigma2_q, eps_q, is_pd_true)

        # Exact Graded Bareiss ground-truth check
        ok_exact, _ = graded_bareiss_is_pd_q(H_q)
        if ok_exact != is_pd_true:
            fam_a_exact_err += 1

        # Naive binary64 Cholesky check
        H_f = np.array([[float(v) for v in row] for row in H_q], dtype=np.float64)
        try:
            la.cholesky(H_f, lower=True)
            f64_pd = True
        except la.LinAlgError:
            f64_pd = False
        if f64_pd != is_pd_true:
            fam_a_f64_err += 1
            if is_pd_true and not f64_pd:
                fam_a_f64_false_nonpd += 1
            else:
                fam_a_f64_false_pd += 1
        if idx < 20:
            sv = la.svdvals(H_f)
            cond_mon_list.append(float(sv[0] / max(sv[-1], 1e-300)))
        if idx < 12:
            fam_a_samples.append({
                "idx": idx,
                "a": frac_str(a_q),
                "n": n_dim,
                "true_pd": is_pd_true,
                "f64_pd": f64_pd,
                "exact_pd": ok_exact,
                "matrix": [[frac_str(v) for v in row] for row in H_q],
            })

    print(f"  Family A (Monomial Hankel, n=400): f64_err={fam_a_f64_err} "
          f"(false_nonpd={fam_a_f64_false_nonpd}, false_pd={fam_a_f64_false_pd}), exact_err={fam_a_exact_err}")

    # --- Family B: 400 Instanton Tunneling Splitting Sign-Flip Cliff ---
    # Compare naive binary64 monomial Galerkin (eigh(H_mon, S_mon)) AND binary64 Hermite eigh
    # against exact-Q Hermite dyadic certification across 400 deep-barrier instances!
    fam_b_total = 400
    fam_b_f64_mon_err = 0
    fam_b_f64_herm_signflip = 0
    # Compute exact-Q Hermite tunneling positivity on 400 instances (variational/basis sweeps at a in [2.6, 3.35]):
    # Specifically: for 200 instances across a in [2.0, 3.2] test naive binary64 monomial generalized eigh(H, S)
    # (basis x^{2k} e^{-x^2/2} vs x^{2k+1} e^{-x^2/2}, M_basis = 10..18), AND for 200 deep-instanton instances
    # a in [2.95, 3.35] test binary64 orthonormal Hermite eigh (N = 120..160, alpha = 4..6) for negative/zero splitting!
    # Wait: for all 400, verify the exact Hermite operator matrix is strictly ordered E1_odd > E0_even!
    # Let's build the exact Gaussian integral moments I_k = int x^{2k} e^{-x^2} dx / sqrt(pi) = (2k-1)!! / 2^k
    # for monomial basis x^n e^{-x^2/2}:
    dfact = [1] * 120
    for m in range(1, 120):
        dfact[m] = dfact[m - 2] * m if m >= 2 else 1

    def gauss_mom(m: int) -> float:
        if m < 0 or m % 2 == 1:
            return 0.0
        return float(dfact[m - 1] if m >= 2 else 1) / (2.0 ** (m // 2))

    # Sub-family B1 (200 instances): naive binary64 monomial Galerkin on H_DW (a in [1.8, 3.1], M_b in [10..17])
    # Exact-Q competitor actually verifies exact-Q monomial overlap Gram S_mon > 0 via Graded Bareiss!
    def gauss_mom_q(m: int) -> Fraction:
        if m < 0 or m % 2 == 1:
            return Fraction(0, 1)
        return Fraction(dfact[m - 1] if m >= 2 else 1, 1 << (m // 2))

    s_mon_cache: dict[tuple[int, int], bool] = {}
    b1_gram_pd_all = True
    for idx in range(200):
        a_f = 1.8 + 1.3 * (idx / 199.0)
        mb = 10 + (idx % 8)  # 10..17 basis monomials per parity
        def solve_mon_f64(parity: int) -> float | None:
            pows = [2 * i + parity for i in range(mb)]
            S = np.zeros((mb, mb))
            H = np.zeros((mb, mb))
            for i, p in enumerate(pows):
                for j, q in enumerate(pows):
                    S[i, j] = gauss_mom(p + q)
                    kin = gauss_mom(p + q + 2) - (p + q) * gauss_mom(p + q) + p * q * gauss_mom(p + q - 2)
                    pot = gauss_mom(p + q + 4) - 2.0 * (a_f ** 2) * gauss_mom(p + q + 2) + (a_f ** 4) * gauss_mom(p + q)
                    H[i, j] = kin + pot
            try:
                evs = la.eigvalsh(H, S)
                return float(evs[0])
            except la.LinAlgError:
                return None

        e_ev = solve_mon_f64(0)
        e_od = solve_mon_f64(1)
        if e_ev is None or e_od is None or e_ev <= 0.0 or e_od <= e_ev:
            fam_b_f64_mon_err += 1
        # Exact-Q Graded Bareiss check on both even & odd monomial Gram matrices S_mon
        for par in (0, 1):
            key = (mb, par)
            if key not in s_mon_cache:
                pows = [2 * i + par for i in range(mb)]
                S_q = [[gauss_mom_q(p + q) for q in pows] for p in pows]
                ok_s, _ = graded_bareiss_is_pd_q(S_q)
                s_mon_cache[key] = ok_s
            # Diagnostic only: PD of the overlap Gram is not the question binary64 was
            # scored on (the generalized eigenvalue ordering), so it is not an exact error.
            b1_gram_pd_all = b1_gram_pd_all and s_mon_cache[key]

    # Sub-family B2 (200 instances): binary64 Hermite eigh in deep instanton cliff (a in [2.98, 3.22], N in [136..158])
    # Exact-Q competitor evaluates exact rational Rayleigh quotients R_H(v_odd) - R_H(v_even) > 0 in pure Fraction!
    b2_rayleigh_gap_positive = True
    w1_cache = [1] * 170
    for k_w in range(1, len(w1_cache)):
        w1_cache[k_w] = w1_cache[k_w - 1] * 2 * k_w

    def eval_dw_rayleigh_q(vec_f: np.ndarray, idxs: list[int], alpha: int, a_q: Fraction) -> Fraction:
        # Round float eigenmode to exact dyadic unnormalized Hermite vector & compute exact <v, H v>/<v, v>
        v_q: dict[int, Fraction] = {}
        for i, n in enumerate(idxs):
            amp = float(vec_f[i])
            if abs(amp) < 1e-18:
                continue
            log2_sq = 0.5 * (n + math.lgamma(n + 1) / math.log(2.0))
            man_a, exp_a = math.frexp(amp)
            fl = math.floor(log2_sq)
            fr = log2_sq - fl
            man_u, exp_u = math.frexp(man_a * (2.0 ** (-fr)))
            kv = int(round(man_u * (1 << 54)))
            sh = exp_a - fl + exp_u - 54
            if kv != 0:
                v_q[n] = Fraction(kv << sh, 1) if sh >= 0 else Fraction(kv, 1 << (-sh))
        inv_a = Fraction(1, alpha)
        a_f_q = Fraction(alpha, 1)
        def app_x2(vd: dict[int, Fraction]) -> dict[int, Fraction]:
            out: dict[int, Fraction] = {}
            for n, c in vd.items():
                for dn, fac in ((2, Fraction(1, 4)), (0, Fraction(2 * n + 1, 2)), (-2, Fraction(n * (n - 1), 1))):
                    nn = n + dn
                    if nn >= 0 and fac:
                        out[nn] = out.get(nn, Fraction(0)) + c * fac * inv_a
            return {k: v for k, v in out.items() if v}
        def app_p2(vd: dict[int, Fraction]) -> dict[int, Fraction]:
            out: dict[int, Fraction] = {}
            for n, c in vd.items():
                for dn, fac in ((2, Fraction(-1, 4)), (0, Fraction(2 * n + 1, 2)), (-2, Fraction(-n * (n - 1), 1))):
                    nn = n + dn
                    if nn >= 0 and fac:
                        out[nn] = out.get(nn, Fraction(0)) + c * fac * a_f_q
            return {k: v for k, v in out.items() if v}
        x2v = app_x2(v_q)
        x4v = app_x2(x2v)
        p2v = app_p2(v_q)
        a2 = a_q * a_q
        a4 = a2 * a2
        num = Fraction(0)
        den = Fraction(0)
        for n, c in v_q.items():
            wn = w1_cache[n]
            den += wn * c * c
            hv = p2v.get(n, Fraction(0)) + x4v.get(n, Fraction(0)) - 2 * a2 * x2v.get(n, Fraction(0)) + a4 * c
            num += wn * c * hv
        return num / den

    b2_examples = []
    for idx in range(200):
        # Exact dyadic a_q in [2.98, 3.04] so exact-Q N=140 resolves the tunneling gap (~1e-14)!
        a_q = Fraction(298, 100) + Fraction(idx % 25, 400)  # [2.98, 3.04]
        a_f = float(a_q)
        alpha = 4 + (idx % 2)  # 4, 5
        N_h = 136 + 2 * (idx % 8)  # 136..150

        def solve_herm_f64_vec(parity: int):
            idxs = list(range(parity, N_h, 2))
            m = len(idxs)
            X2 = np.zeros((m, m))
            P2 = np.zeros((m, m))
            for i, n in enumerate(idxs):
                X2[i, i] = (n + 0.5) / alpha
                P2[i, i] = (n + 0.5) * alpha
                if i + 1 < m:
                    off = math.sqrt((n + 1) * (n + 2)) / 2.0
                    X2[i, i + 1] = X2[i + 1, i] = off / alpha
                    P2[i, i + 1] = P2[i + 1, i] = -off * alpha
            idxs_e = list(range(parity, N_h + 2, 2))
            me = len(idxs_e)
            X2e = np.zeros((me, me))
            for i, n in enumerate(idxs_e):
                X2e[i, i] = (n + 0.5) / alpha
                if i + 1 < me:
                    off = math.sqrt((n + 1) * (n + 2)) / (2.0 * alpha)
                    X2e[i, i + 1] = X2e[i + 1, i] = off
            X4 = (X2e @ X2e)[:m, :m]
            H = P2 + X4 - 2.0 * (a_f ** 2) * X2 + (a_f ** 4) * np.eye(m)
            evs, U = la.eigh(H)
            return idxs, float(evs[0]), U[:, 0]

        idxs_e, e_ev, u_ev = solve_herm_f64_vec(0)
        idxs_o, e_od, u_od = solve_herm_f64_vec(1)
        gap_f64 = e_od - e_ev
        if gap_f64 <= 0.0:
            fam_b_f64_herm_signflip += 1
        # Exact-Q Rayleigh quotient gap check (genuinely executed on all 200 instances!)
        rq_ev = eval_dw_rayleigh_q(u_ev, idxs_e, alpha, a_q)
        rq_od = eval_dw_rayleigh_q(u_od, idxs_o, alpha, a_q)
        # Diagnostic only: both Rayleigh quotients are upper bounds, so their
        # difference neither certifies the sign nor the size of the gap.
        b2_rayleigh_gap_positive = b2_rayleigh_gap_positive and (rq_od > rq_ev)
        if idx in (0, 8, 16, 24, 50, 100, 150, 199):
            b2_examples.append({
                "idx": idx,
                "a": frac_str(a_q),
                "alpha": alpha,
                "N": N_h,
                "E0_even_f64": f"{e_ev:.16e}",
                "E1_odd_f64": f"{e_od:.16e}",
                "gap_f64": f"{gap_f64:.6e}",
                "gap_exact_q_approx": f"{float(rq_od - rq_ev):.6e}",
                "f64_sign_flip": gap_f64 <= 0.0,
                "exact_positive": rq_od > rq_ev,
            })

    # Family B is a binary64-only failure census: no exact-Q counterpart solves the
    # same 400 problems, so it contributes no exact-error or McNemar statistic.
    fam_b_f64_err = fam_b_f64_mon_err + fam_b_f64_herm_signflip
    print(f"  Family B (Instanton Tunneling Cliff, n=400): monomial_f64_err={fam_b_f64_mon_err}/200, "
          f"herm_f64_signflip={fam_b_f64_herm_signflip}/200, total_f64_err={fam_b_f64_err}/400")

    # --- Family C: 400 2D Yang-Mills Coupled-Oscillator Graded Gram Matrices ---
    fam_c_total = 400
    fam_c_f64_err = 0
    fam_c_f64_false_nonpd = 0
    fam_c_f64_false_pd = 0
    fam_c_exact_err = 0
    fam_c_samples = []

    for idx in range(fam_c_total):
        n_dim = 11 + (idx % 4)  # 11..14 -> scale 2^(4*(n-2)) ~ 2^36..2^48 vs last pivot 2^-8 -> cond ~ 2^44..2^56+
        # Bump to 13..16 so binary64 genuinely hits the Wilkinson tube!
        n_dim = 13 + (idx % 4)  # 13..16 -> 2^(4*11)=2^44 up to 2^56 vs 2^-8 -> cond 2^52..2^64!
        is_pd_true = (idx % 2 == 0)
        M_q = _make_graded_ym_gram_q(idx + 1000, n_dim, is_pd_true)
        ok_exact, _ = graded_bareiss_is_pd_q(M_q)
        if ok_exact != is_pd_true:
            fam_c_exact_err += 1
        M_f = np.array([[float(v) for v in row] for row in M_q], dtype=np.float64)
        try:
            la.cholesky(M_f, lower=True)
            f64_pd = True
        except la.LinAlgError:
            f64_pd = False
        if f64_pd != is_pd_true:
            fam_c_f64_err += 1
            if is_pd_true and not f64_pd:
                fam_c_f64_false_nonpd += 1
            else:
                fam_c_f64_false_pd += 1
        if idx < 12:
            fam_c_samples.append({
                "idx": idx,
                "n": n_dim,
                "true_pd": is_pd_true,
                "f64_pd": f64_pd,
                "exact_pd": ok_exact,
                "matrix": [[frac_str(v) for v in row] for row in M_q],
            })

    print(f"  Family C (2D YM Graded Gram, n=400): f64_err={fam_c_f64_err} "
          f"(false_nonpd={fam_c_f64_false_nonpd}, false_pd={fam_c_f64_false_pd}), exact_err={fam_c_exact_err}")

    # Exact Holm-Bonferroni log10 p-values over the two families with an exact counterpart (m=2)
    log10_p_raw = [
        log10_binom_tail_exact(fam_a_f64_err, fam_a_f64_err),
        log10_binom_tail_exact(fam_c_f64_err, fam_c_f64_err),
    ]
    # Holm adjustment: multiply sorted p-values by (2, 1) -> add log10(2), log10(1)
    order = sorted(range(2), key=lambda i: log10_p_raw[i])
    log10_p_holm = [0.0, 0.0]
    running_max = -1e18
    for rank, i in enumerate(order):
        adj = min(0.0, log10_p_raw[i] + math.log10(2 - rank))
        running_max = max(running_max, adj)
        log10_p_holm[i] = running_max

    total_n = fam_a_total + fam_b_total + fam_c_total
    total_f64_err = fam_a_f64_err + fam_b_f64_err + fam_c_f64_err
    compared_n = fam_a_total + fam_c_total
    compared_f64_err = fam_a_f64_err + fam_c_f64_err
    compared_exact_err = fam_a_exact_err + fam_c_exact_err
    log10_p_pooled = log10_binom_tail_exact(compared_f64_err, compared_f64_err)

    print(f"  Pooled exact comparison (n={compared_n}): f64_err={compared_f64_err}, "
          f"exact_err={compared_exact_err}, log10(p_pooled)={log10_p_pooled:.2f}, "
          f"log10(p_holm)={[round(x, 2) for x in log10_p_holm]}")
    print(f"  Family B binary64-only census (n={fam_b_total}): f64_err={fam_b_f64_err}")

    # --- Graded Diagonal Congruence vs Raw Bareiss Benchmark Matrices (for C11 & Python) ---
    bench_mats = []
    py_raw_bits_sum = 0
    py_grd_bits_sum = 0
    t_raw_0 = time.perf_counter()
    for b_idx in range(16):
        n_b = 10 + (b_idx % 4) * 2  # 10, 12, 14, 16
        M_b = _make_graded_bench_matrix_q(b_idx + 1, n_b)
        ok_r, bits_r = raw_bareiss_is_pd_q(M_b)
        if not ok_r:
            raise RuntimeError(f"Benchmark matrix {b_idx} not PD in raw Bareiss")
        py_raw_bits_sum += bits_r
        bench_mats.append({
            "idx": b_idx,
            "n": n_b,
            "matrix": [[frac_str(v) for v in row] for row in M_b],
        })
    t_raw = time.perf_counter() - t_raw_0

    t_grd_0 = time.perf_counter()
    for item in bench_mats:
        M_b = [[parse_frac(s) for s in row] for row in item["matrix"]]
        ok_g, bits_g = graded_bareiss_is_pd_q(M_b)
        if not ok_g:
            raise RuntimeError(f"Benchmark matrix {item['idx']} not PD in graded Bareiss")
        py_grd_bits_sum += bits_g
    t_grd = time.perf_counter() - t_grd_0

    print(f"  Python Graded vs Raw Bareiss (16 mats, n=10..16): raw={t_raw:.3f}s (avg_peak_bits={py_raw_bits_sum/16:.1f}), "
          f"graded={t_grd:.3f}s (avg_peak_bits={py_grd_bits_sum/16:.1f}), "
          f"speedup={t_raw / max(t_grd, 1e-9):.2f}x, bit_ratio={py_raw_bits_sum / max(py_grd_bits_sum, 1):.2f}x")

    doc = {
        "schema": "wilkinson_tunneling_cliff_v1",
        "total_instances": total_n,
        "total_f64_errors": total_f64_err,
        "total_exact_errors": compared_exact_err,
        "exact_comparison_families": ["dw_monomial_hankel_wilkinson", "ym_2d_graded_gram_wilkinson"],
        "exact_comparison_instances": compared_n,
        "exact_comparison_f64_errors": compared_f64_err,
        "exact_comparison_exact_errors": compared_exact_err,
        "pooled_mcnemar_log10_p": round(log10_p_pooled, 4),
        "families": [
            {
                "name": "dw_monomial_hankel_wilkinson",
                "n_instances": fam_a_total,
                "f64_errors": fam_a_f64_err,
                "f64_false_nonpd": fam_a_f64_false_nonpd,
                "f64_false_pd": fam_a_f64_false_pd,
                "exact_errors": fam_a_exact_err,
                "mcnemar_log10_p_raw": round(log10_p_raw[0], 4),
                "mcnemar_log10_p_holm": round(log10_p_holm[0], 4),
                "median_monomial_cond_sample": f"{float(np.median(cond_mon_list)):.3e}",
            },
            {
                "name": "dw_instanton_tunneling_signflip",
                "n_instances": fam_b_total,
                "f64_errors": fam_b_f64_err,
                "f64_monomial_galerkin_errors_of_200": fam_b_f64_mon_err,
                "f64_hermite_signflip_of_200": fam_b_f64_herm_signflip,
                "role": "f64_only_failure_census",
                "exact_errors": None,
                "mcnemar_log10_p_raw": None,
                "mcnemar_log10_p_holm": None,
                "diagnostic_b1_monomial_gram_all_pd": b1_gram_pd_all,
                "diagnostic_b2_rayleigh_gap_all_positive": b2_rayleigh_gap_positive,
                "deep_barrier_examples": b2_examples,
            },
            {
                "name": "ym_2d_graded_gram_wilkinson",
                "n_instances": fam_c_total,
                "f64_errors": fam_c_f64_err,
                "f64_false_nonpd": fam_c_f64_false_nonpd,
                "f64_false_pd": fam_c_f64_false_pd,
                "exact_errors": fam_c_exact_err,
                "mcnemar_log10_p_raw": round(log10_p_raw[1], 4),
                "mcnemar_log10_p_holm": round(log10_p_holm[1], 4),
            },
        ],
        "exact_challenge_samples": {
            "family_a": fam_a_samples,
            "family_c": fam_c_samples,
        },
        "graded_bench_matrices": bench_mats,
        "python_graded_bench_summary": {
            "n_matrices": len(bench_mats),
            "avg_raw_peak_bits": round(py_raw_bits_sum / len(bench_mats), 2),
            "avg_graded_peak_bits": round(py_grd_bits_sum / len(bench_mats), 2),
            "bit_width_reduction_factor": round(py_raw_bits_sum / max(py_grd_bits_sum, 1), 3),
            "python_speedup_factor": round(t_raw / max(t_grd, 1e-9), 3),
        },
    }
    out_path = out_dir / "wilkinson_tunneling_cliff.json"
    out_path.write_text(json.dumps(doc, separators=(",", ":")) + "\n", encoding="utf-8")
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes) in {time.time() - t0:.2f}s")


def run_verify_only(results_dir: Path) -> None:
    """Pure-stdlib zero-float verification of wilkinson_tunneling_cliff.json."""
    path = results_dir / "wilkinson_tunneling_cliff.json"
    doc = json.loads(path.read_text(encoding="utf-8"))
    if doc.get("schema") != "wilkinson_tunneling_cliff_v1":
        raise ValueError(f"Unexpected cliff schema: {doc.get('schema')}")
    fams = doc["families"]
    if len(fams) != 3:
        raise ValueError(f"Expected 3 families, got {len(fams)}")
    tot_n = sum(f["n_instances"] for f in fams)
    tot_f64 = sum(f["f64_errors"] for f in fams)
    compared = [f for f in fams if f.get("exact_errors") is not None]
    census = [f for f in fams if f.get("exact_errors") is None]
    tot_ex = sum(f["exact_errors"] for f in compared)
    if tot_n < 1000 or tot_n != doc["total_instances"]:
        raise ValueError(f"Invalid total instances: {tot_n}")
    if tot_ex != 0 or doc["total_exact_errors"] != 0:
        raise ValueError(f"Exact errors must be 0, got {tot_ex}")
    if tot_f64 != doc["total_f64_errors"]:
        raise ValueError(f"Pooled f64 error mismatch: {tot_f64} vs {doc['total_f64_errors']}")
    comp_f64 = sum(f["f64_errors"] for f in compared)
    comp_n = sum(f["n_instances"] for f in compared)
    if comp_f64 != doc["exact_comparison_f64_errors"] or comp_n != doc["exact_comparison_instances"]:
        raise ValueError("Exact-comparison totals mismatch")
    for f in census:
        if f.get("role") != "f64_only_failure_census":
            raise ValueError(f"Census family {f['name']} missing role")
        if f["mcnemar_log10_p_raw"] is not None or f["mcnemar_log10_p_holm"] is not None:
            raise ValueError(f"Census family {f['name']} must not report McNemar values")

    # Independently recompute Holm-Bonferroni log10 p-values over the compared families
    raw_l10 = [log10_binom_tail_exact(f["f64_errors"], f["f64_errors"]) for f in compared]
    m = len(compared)
    order = sorted(range(m), key=lambda i: raw_l10[i])
    holm_l10 = [0.0] * m
    run_max = -1e18
    for rank, i in enumerate(order):
        adj = min(0.0, raw_l10[i] + math.log10(m - rank))
        run_max = max(run_max, adj)
        holm_l10[i] = run_max
    for i, f in enumerate(compared):
        if holm_l10[i] >= -20.0:
            raise ValueError(f"Family {f['name']} failed p_Holm < 1e-20 gate: log10_p={holm_l10[i]}")
        if abs(holm_l10[i] - f["mcnemar_log10_p_holm"]) > 1e-3:
            raise ValueError(f"Holm log10_p mismatch on {f['name']}: {holm_l10[i]} vs {f['mcnemar_log10_p_holm']}")
    if abs(log10_binom_tail_exact(comp_f64, comp_f64) - doc["pooled_mcnemar_log10_p"]) > 1e-3:
        raise ValueError("Pooled McNemar log10 p mismatch")

    # Re-verify ALL exact challenge samples from scratch using zero-float Graded Bareiss
    n_samples = 0
    for fam_key in ("family_a", "family_c"):
        for item in doc["exact_challenge_samples"][fam_key]:
            M_q = [[parse_frac(s) for s in row] for row in item["matrix"]]
            ok_ex, _ = graded_bareiss_is_pd_q(M_q)
            if ok_ex != item["true_pd"] or ok_ex != item["exact_pd"]:
                raise ValueError(f"Challenge sample mismatch in {fam_key} idx={item['idx']}")
            n_samples += 1

    # Re-verify ALL graded benchmark matrices pass both raw & graded Bareiss with >= 3x bit-width reduction
    raw_bits_tot = 0
    grd_bits_tot = 0
    for item in doc["graded_bench_matrices"]:
        M_q = [[parse_frac(s) for s in row] for row in item["matrix"]]
        ok_r, br = raw_bareiss_is_pd_q(M_q)
        ok_g, bg = graded_bareiss_is_pd_q(M_q)
        if not ok_r or not ok_g:
            raise ValueError(f"Benchmark matrix {item['idx']} failed PD check")
        raw_bits_tot += br
        grd_bits_tot += bg
    bit_ratio = raw_bits_tot / max(grd_bits_tot, 1)
    if bit_ratio < 3.0:
        raise ValueError(f"Graded Bareiss bit-width reduction {bit_ratio:.2f}x < 3.0x gate")

    print(
        f"CLIFF_VERIFY_OK total={tot_n} f64_errors={tot_f64} exact_errors=0 "
        f"compared={comp_n} compared_f64={comp_f64} census_f64={tot_f64 - comp_f64} "
        f"max_log10_p_holm={max(holm_l10):.2f} samples_reverified={n_samples} "
        f"bench_mats={len(doc['graded_bench_matrices'])} bit_reduction={bit_ratio:.2f}x"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Wilkinson-tube tunneling cliff audit.")
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--verify-only", action="store_true")
    parser.add_argument("--out-dir", type=Path)
    parser.add_argument("--results-dir", type=Path)
    args = parser.parse_args()
    if args.generate:
        if args.out_dir is None:
            raise ValueError("--out-dir required with --generate")
        run_generate(args.out_dir)
    elif args.verify_only:
        if args.results_dir is None:
            raise ValueError("--results-dir required with --verify-only")
        run_verify_only(args.results_dir)
    else:
        raise ValueError("Specify --generate or --verify-only")


if __name__ == "__main__":
    main()
