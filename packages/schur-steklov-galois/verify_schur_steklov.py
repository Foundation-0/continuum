"""Independent exact-Q verifier and adversarial perturbation suite for SchurSteklov.

Exact fractions.Fraction and int arithmetic ONLY (0 float, 0 bare assert).
Verifies:
  - Part A: All-even-N odd-harmonic polynomial identities, exact cyclotomic-quotient
            sum rule sum_{d odd} csc^2(pi d / N) = N^2 / 4, exact odd spectrum
            2*min(m, N-m) + 1, exact Schur complement S_N = A_N / Odd for
            N in {2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24}, and exact N=12 vector
            [109/21, -8/7, -8/21, -2/7, -8/21, -8/7].
  - Part B: Exact Niven-Chebyshev finiteness classification N in {2, 4, 6, 8, 12},
            strict Galois descent N in {8, 12}, Steklov defect-ratio & Archimedes
            rational sandwiches for 2/(pi^2 d^2), continuum Schur symbol convergence
            4*xi*(1 - 2*xi), and Euler odd-Basel sum sandwich.
  - Part C: Clean-room verification of A2 (u=1 counterexample + interior/continuity
            repair) and A12(a) full exact-Q order-7 Picard-iteration ODE verification.
  - Live Lean 4.36.0 compilation, expanded banned-token scan, and exact exported-theorem
    #print axioms audit ([propext, Quot.sound] only).
  - Ten domain-valid negative perturbation controls.
"""

import sys

sys.dont_write_bytecode = True

import ast
import hashlib
import json
import os
import re
import subprocess
from fractions import Fraction


class VerifyError(ValueError):
    """Named semantic verification failure (never stripped by -O)."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def require(cond: bool, code: str, detail: str) -> None:
    if type(cond) is not bool:
        raise VerifyError("NON_BOOL_CONDITION", f"Expected bool, got {type(cond).__name__}")
    if not cond:
        raise VerifyError(code, detail)


def require_exact_q(val: object, label: str) -> Fraction:
    if type(val) is int:
        return Fraction(val, 1)
    if type(val) is Fraction:
        return val
    raise VerifyError("EXACT_Q_TYPE_ERROR", f"{label} has non-exact type {type(val).__name__}")


# ---------------------------------------------------------------------------
# Exact Q[x] polynomial arithmetic (zero float, zero external dependencies)
# ---------------------------------------------------------------------------

def poly_trim(p: list[Fraction]) -> list[Fraction]:
    out = [require_exact_q(c, "poly_coeff") for c in p]
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out if out else [Fraction(0)]


def poly_add(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    res = [(a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0)) for i in range(n)]
    return poly_trim(res)


def poly_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    n = max(len(a), len(b))
    res = [(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)]
    return poly_trim(res)


def poly_scale(c: Fraction, a: list[Fraction]) -> list[Fraction]:
    c_q = require_exact_q(c, "scale")
    if c_q == 0:
        return [Fraction(0)]
    return poly_trim([c_q * x for x in a])


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x == 0:
            continue
        for j, y in enumerate(b):
            res[i + j] += x * y
    return poly_trim(res)


def poly_divmod(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
    a = poly_trim(a)
    b = poly_trim(b)
    if b == [Fraction(0)]:
        raise VerifyError("POLY_DIV_ZERO", "Division by zero polynomial")
    deg_b = len(b) - 1
    lc_b = b[-1]
    rem = list(a)
    if len(rem) - 1 < deg_b:
        return [Fraction(0)], rem
    quot = [Fraction(0)] * (len(rem) - deg_b)
    while len(rem) - 1 >= deg_b and rem != [Fraction(0)]:
        shift = (len(rem) - 1) - deg_b
        coeff = rem[-1] / lc_b
        quot[shift] = coeff
        for i in range(deg_b + 1):
            rem[shift + i] -= coeff * b[i]
        rem = poly_trim(rem)
    return poly_trim(quot), poly_trim(rem)


def poly_exact_div(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    quot, rem = poly_divmod(a, b)
    require(rem == [Fraction(0)], "POLY_EXACT_DIV_ERR", f"Nonzero remainder {rem}")
    return quot


def poly_mod(a: list[Fraction], m: list[Fraction]) -> list[Fraction]:
    _, r = poly_divmod(a, m)
    return r


def poly_extgcd(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction], list[Fraction]]:
    r0, r1 = poly_trim(a), poly_trim(b)
    s0, s1 = [Fraction(1)], [Fraction(0)]
    t0, t1 = [Fraction(0)], [Fraction(1)]
    while r1 != [Fraction(0)]:
        q, r2 = poly_divmod(r0, r1)
        r0, r1 = r1, r2
        s0, s1 = s1, poly_sub(s0, poly_mul(q, s1))
        t0, t1 = t1, poly_sub(t0, poly_mul(q, t1))
    inv_lc = Fraction(1) / r0[-1]
    return poly_scale(inv_lc, r0), poly_scale(inv_lc, s0), poly_scale(inv_lc, t0)


def poly_inv_mod(a: list[Fraction], m: list[Fraction]) -> list[Fraction]:
    g, s, _ = poly_extgcd(a, m)
    if g != [Fraction(1)]:
        raise VerifyError("POLY_NOT_INVERTIBLE", f"gcd != 1: {g}")
    return poly_mod(s, m)


def poly_pow_mod(base: list[Fraction], exp: int, m: list[Fraction]) -> list[Fraction]:
    res = [Fraction(1)]
    cur = poly_mod(base, m)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, cur), m)
        cur = poly_mod(poly_mul(cur, cur), m)
        e >>= 1
    return res


def cyclotomic_poly(n: int) -> list[Fraction]:
    """Exact n-th cyclotomic polynomial Phi_n(x) in Q[x] via divisor division."""
    if type(n) is not int or n < 1:
        raise VerifyError("INVALID_CYCLOTOMIC_N", f"n={n}")
    cache: dict[int, list[Fraction]] = {}
    for d in range(1, n + 1):
        if n % d == 0:
            qd = [Fraction(-1)] + [Fraction(0)] * (d - 1) + [Fraction(1)]
            for k in range(1, d):
                if d % k == 0:
                    qd = poly_exact_div(qd, cache[k])
            cache[d] = qd
    return cache[n]


def poly_deriv(a: list[Fraction]) -> list[Fraction]:
    if len(a) <= 1:
        return [Fraction(0)]
    return poly_trim([a[i] * i for i in range(1, len(a))])


def poly_integ(a: list[Fraction]) -> list[Fraction]:
    if a == [Fraction(0)]:
        return [Fraction(0)]
    return poly_trim([Fraction(0)] + [a[i] / (i + 1) for i in range(len(a))])


def is_rational_const(p: list[Fraction]) -> bool:
    p = poly_trim(p)
    return len(p) == 1


# ---------------------------------------------------------------------------
# Part A: All-Even-N Exact Ring, Sum Rule, Eigenvalues, and Schur Complement
# ---------------------------------------------------------------------------

def verify_poly_identities_for_m(
    M: int,
    h_coeffs: list[Fraction] | None = None,
    k_coeffs: list[Fraction] | None = None,
    faul_rhs: int | None = None,
) -> None:
    """Verify odd-ring, Schur-symbol, and Faulhaber polynomial identities at size M."""
    require(type(M) is int and M >= 1, "INVALID_M", f"M={M}")
    H = [Fraction(M - 2 * m) for m in range(M)] if h_coeffs is None else h_coeffs
    one_minus_x_sq = [Fraction(1), Fraction(-2), Fraction(1)]
    lhs_H = poly_mul(one_minus_x_sq, H)
    one_plus_xM = [Fraction(1)] + [Fraction(0)] * (M - 1) + [Fraction(1)]
    rhs_H = poly_sub(poly_mul([Fraction(M), Fraction(2 - M)], one_plus_xM), [Fraction(0), Fraction(4)])
    require(lhs_H == rhs_H, "ODD_POLY_ID_FAIL", f"M={M}")

    K = [Fraction(m * (M - m)) for m in range(M)] if k_coeffs is None else k_coeffs
    lhs_K = poly_mul(one_minus_x_sq, K)
    G = [Fraction(1)] * M
    xM_minus_1 = [Fraction(-1)] + [Fraction(0)] * (M - 1) + [Fraction(1)]
    rhs_K = poly_add(
        poly_sub([Fraction(0), Fraction(2 * M)], poly_scale(Fraction(2), G)),
        poly_mul([Fraction(-2), Fraction(M - 1)], xM_minus_1),
    )
    require(lhs_K == rhs_K, "SCHUR_POLY_ID_FAIL", f"M={M}")

    faul = 6 * sum(m * (M - m) for m in range(M))
    exp_faul = M * (M * M - 1) if faul_rhs is None else faul_rhs
    require(faul == exp_faul, "FAULHABER_FAIL", f"M={M}")


def build_ring_cyclotomic(N: int) -> tuple[list[Fraction], dict[int, list[Fraction]]]:
    """Build exact odd couplings g_d^{(N)} in Q(zeta_N) = Q[x]/(Phi_N(x))."""
    require(type(N) is int and N >= 2 and N % 2 == 0, "EVEN_N_REQUIRED", f"N={N}")
    M = N // 2
    phi = cyclotomic_poly(N)
    x_poly = [Fraction(0), Fraction(1)]
    gs: dict[int, list[Fraction]] = {}
    for d in range(1, N, 2):
        xd = poly_pow_mod(x_poly, d, phi)
        one_minus_xd = poly_sub([Fraction(1)], xd)
        denom = poly_scale(Fraction(M), poly_mod(poly_mul(one_minus_xd, one_minus_xd), phi))
        inv_denom = poly_inv_mod(denom, phi)
        num = poly_scale(Fraction(-4), xd)
        gs[d] = poly_mod(poly_mul(num, inv_denom), phi)
    return phi, gs


def compute_schur_row(
    N: int,
    phi: list[Fraction],
    gs: dict[int, list[Fraction]],
) -> list[list[Fraction]]:
    """Compute exact first row of Schur complement S_N = (1 + M) I_M - (1/(1+M)) B_N B_N^T."""
    M = N // 2
    s_row: list[list[Fraction]] = []
    for k in range(M):
        bbt = [Fraction(0)]
        for s_idx in range(M):
            d1 = (2 * s_idx + 1) % N
            d2 = (2 * s_idx + 1 - 2 * k) % N
            bbt = poly_mod(poly_add(bbt, poly_mul(gs[d1], gs[d2])), phi)
        diag = [Fraction(1 + M)] if k == 0 else [Fraction(0)]
        entry = poly_sub(diag, poly_scale(Fraction(1, 1 + M), bbt))
        s_row.append(entry)
    return s_row


def verify_schur_row_properties(
    N: int,
    phi: list[Fraction],
    s_row: list[list[Fraction]],
) -> None:
    """Verify exact Schur diagonal formula and exact Schur eigenvalue spectrum."""
    M = N // 2
    x_poly = [Fraction(0), Fraction(1)]
    exp_s0 = Fraction(2 * M * M + 6 * M + 1, 3 * (M + 1))
    require(s_row[0] == [exp_s0], "SCHUR_DIAG_MISMATCH", f"N={N}: s0={s_row[0]}, expected {exp_s0}")

    xi_poly = poly_pow_mod(x_poly, 2, phi)
    for m in range(M):
        mu_acc = [Fraction(0)]
        for k in range(M):
            xmk = poly_pow_mod(xi_poly, (m * k) % M, phi)
            mu_acc = poly_mod(poly_add(mu_acc, poly_mul(s_row[k], xmk)), phi)
        exp_mu = Fraction((2 * m + 1) * (N + 1 - 2 * m), 1 + M)
        require(mu_acc == [exp_mu], "SCHUR_EIGENVALUE_MISMATCH", f"N={N}, m={m}: {mu_acc} != {exp_mu}")


def verify_ring_sum_and_spectrum(
    N: int,
    phi: list[Fraction],
    gs: dict[int, list[Fraction]],
    expected_csc_sum: Fraction,
) -> list[list[Fraction]]:
    """Verify exact sum rule, odd eigenvalues 2*min(m, N-m)+1, and exact Schur complement S_N."""
    M = N // 2
    x_poly = [Fraction(0), Fraction(1)]
    total_g = [Fraction(0)]
    for d in range(1, N, 2):
        total_g = poly_add(total_g, gs[d])
    csc_sum = poly_scale(Fraction(M), total_g)
    require(
        csc_sum == [expected_csc_sum],
        "SUM_RULE_MISMATCH",
        f"N={N}: csc^2 sum={csc_sum}, expected={[expected_csc_sum]}",
    )

    for m in range(N):
        acc = [Fraction(0)]
        for d in range(1, N, 2):
            xmd = poly_pow_mod(x_poly, (m * d) % N, phi)
            acc = poly_mod(poly_add(acc, poly_mul(gs[d], xmd)), phi)
        lam = poly_sub([Fraction(1 + M)], acc)
        exp_lam = Fraction(2 * min(m, N - m) + 1)
        require(lam == [exp_lam], "EIGENVALUE_MISMATCH", f"N={N}, m={m}: got {lam}, expected {exp_lam}")

    s_row = compute_schur_row(N, phi, gs)
    verify_schur_row_properties(N, phi, s_row)
    return s_row


def verify_odd_ring_rationality(N: int, gs: dict[int, list[Fraction]], claim_rational: bool) -> bool:
    """Verify whether all odd couplings g_d^{(N)} are pure-Q matches claim_rational."""
    a_is_rat = all(is_rational_const(v) for v in gs.values())
    require(a_is_rat == claim_rational, "A_RATIONALITY_MISMATCH", f"N={N}: got {a_is_rat}, expected {claim_rational}")
    return a_is_rat


def verify_galois_descent_claim(N: int, s_row: list[list[Fraction]], claim_rational: bool) -> None:
    """Verify whether S_N has 100% pure-Q entries matches claim_rational."""
    all_rat = all(is_rational_const(entry) for entry in s_row)
    if claim_rational:
        require(all_rat, "GALOIS_DESCENT_IRRATIONAL", f"N={N}: S_N has irrational entries {s_row}")
    else:
        require(not all_rat, "GALOIS_DESCENT_UNEXPECTED_RATIONAL", f"N={N}: expected irrational S_N")


def verify_strict_descent_set(observed: list[int], expected: list[int]) -> None:
    require(observed == expected, "STRICT_DESCENT_SET_MISMATCH", f"got {observed}, expected {expected}")


def verify_s12_exact_vector(s12_row: list[list[Fraction]], target_vec: list[Fraction]) -> None:
    require(len(s12_row) == len(target_vec), "SCHUR_S12_LEN_MISMATCH", "Length mismatch")
    for k, (got, exp) in enumerate(zip(s12_row, target_vec)):
        require(got == [exp], "SCHUR_S12_ENTRY_MISMATCH", f"k={k}: got {got}, expected {[exp]}")


EXPECTED_S12 = [
    Fraction(109, 21),
    Fraction(-8, 7),
    Fraction(-8, 21),
    Fraction(-2, 7),
    Fraction(-8, 21),
    Fraction(-8, 7),
]


def verify_part_a() -> dict[str, object]:
    for M in range(1, 21):
        verify_poly_identities_for_m(M)

    tested_Ns = [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24]
    expected_rational_S = {2, 4, 6, 8, 12}
    expected_rational_A = {2, 4, 6}
    s_rows_summary: dict[int, list[str]] = {}
    strict_descent_Ns: list[int] = []
    s12_row: list[list[Fraction]] = []

    for N in tested_Ns:
        phi, gs = build_ring_cyclotomic(N)
        s_row = verify_ring_sum_and_spectrum(N, phi, gs, Fraction(N * N, 4))
        a_is_rat = verify_odd_ring_rationality(N, gs, claim_rational=(N in expected_rational_A))
        verify_galois_descent_claim(N, s_row, claim_rational=(N in expected_rational_S))
        if (N in expected_rational_S) and not a_is_rat:
            strict_descent_Ns.append(N)
        if N in expected_rational_S:
            s_rows_summary[N] = [str(entry[0]) for entry in s_row]
        if N == 12:
            s12_row = s_row

    verify_strict_descent_set(strict_descent_Ns, [8, 12])
    verify_s12_exact_vector(s12_row, EXPECTED_S12)

    return {
        "poly_identities_M_range": [1, 20],
        "tested_even_N": tested_Ns,
        "rational_A_N": sorted(expected_rational_A),
        "rational_S_N": sorted(expected_rational_S),
        "strict_galois_descent_N": strict_descent_Ns,
        "rational_S_rows": s_rows_summary,
    }


# ---------------------------------------------------------------------------
# Part B: Niven-Chebyshev Finiteness & Steklov Rational Sandwich Bounds
# ---------------------------------------------------------------------------

def cheb_hom(n: int, p: int, q: int) -> int:
    if n == 0:
        return 2
    if n == 1:
        return p
    a, b = 2, p
    q2 = q * q
    for _ in range(2, n + 1):
        a, b = b, p * b - q2 * a
    return b


def has_exact_cheb_order(M: int, p: int, q: int) -> bool:
    if M < 1 or q < 1:
        return False
    if cheb_hom(M, p, q) != 2 * (q ** M):
        return False
    for k in range(1, M):
        if cheb_hom(k, p, q) == 2 * (q ** k):
            return False
    return True


def verify_niven_scan(
    expected_hits: list[tuple[int, int, int]],
    max_q: int = 8,
    max_abs_p: int = 12,
    max_m: int = 24,
) -> list[tuple[int, int, int]]:
    hits: list[tuple[int, int, int]] = []
    for q in range(1, max_q + 1):
        for p in range(-max_abs_p, max_abs_p + 1):
            if Fraction(p, q).denominator != q:
                continue
            for M in range(1, max_m + 1):
                if has_exact_cheb_order(M, p, q):
                    hits.append((M, p, q))
    require(sorted(hits) == sorted(expected_hits), "NIVEN_SCAN_MISMATCH", f"got {hits}")
    return hits


def certified_sin_sq_enclosure(t: Fraction, terms: int = 12) -> tuple[Fraction, Fraction]:
    """Certified exact-Q enclosure [lo, hi] of sin^2(theta) with t = theta^2, 0 < t < 3.

    sin^2(theta) = sum_{k>=1} (-1)^{k-1} a_k with a_k = 2^{2k-1} t^k / (2k)!. Because
    a_{k+1}/a_k = 4t/((2k+1)(2k+2)) < 1 for every k >= 1 when t < 3, the alternating-series
    (Leibniz) remainder theorem places the true value between consecutive partial sums
    S_terms and S_{terms+1}. The domain guard t < 3 gives a_{k+1}/a_k <= 4t/12 < 1, so the
    enclosure is a rigorous two-sided bound rather than a single truncation.
    """
    require(t > 0 and t < 3, "SINSQ_ENCLOSURE_DOMAIN", f"t={t}")
    require(terms >= 1, "SINSQ_ENCLOSURE_TERMS", f"terms={terms}")
    acc = Fraction(0)
    prev = Fraction(0)
    for k in range(1, terms + 2):
        a_k = Fraction(2 ** (2 * k - 1), _factorial(2 * k)) * t ** k
        prev = acc
        acc = acc + a_k if k % 2 == 1 else acc - a_k
    return (min(prev, acc), max(prev, acc))


def _factorial(n: int) -> int:
    out = 1
    for i in range(2, n + 1):
        out *= i
    return out


def verify_sinsq_bracket(t: Fraction, s_val: Fraction) -> None:
    """Verify exact alternating-series bracket t*(1-t/3) <= s <= t*(1-t/3+2*t^2/45)."""
    lo_s = t * (Fraction(1) - t / Fraction(3))
    hi_s = t * (Fraction(1) - t / Fraction(3) + Fraction(2, 45) * t * t)
    require(lo_s <= s_val and s_val <= hi_s, "SINSQ_BRACKET_FAIL", f"t={t}, s={s_val}")


def verify_steklov_defect_ratio(t: Fraction, s: Fraction, lower_coeff: Fraction) -> None:
    """Verify exact two-sided defect ratio bound: 1 + lower_coeff * t <= t/s <= 1 + t/(3 - t)."""
    require(t > 0 and t < 3, "STEKLOV_T_DOMAIN", f"t={t}")
    require(s > 0, "STEKLOV_S_POS", f"s={s}")
    ratio = t / s
    lo = Fraction(1) + lower_coeff * t
    hi = Fraction(1) + t / (Fraction(3) - t)
    require(lo <= ratio and ratio <= hi, "STEKLOV_SANDWICH_VIOLATION", f"t={t}: lo={lo}, ratio={ratio}, hi={hi}")


def verify_pi_riesz_envelope(pi_q: Fraction, d: int, riesz_val: Fraction | None = None) -> None:
    """Verify Archimedes rational pi bracket and 2/(pi_q^2 * d^2) Riesz envelope."""
    pi_lo = Fraction(223, 71)
    pi_hi = Fraction(22, 7)
    require(pi_lo <= pi_q and pi_q <= pi_hi, "PI_SANDWICH_FAIL", f"pi_q={pi_q}")
    riesz = Fraction(2) / (pi_q * pi_q * d * d) if riesz_val is None else riesz_val
    lo_r = Fraction(49, 242 * d * d)
    hi_r = Fraction(10082, 49729 * d * d)
    require(lo_r <= riesz and riesz <= hi_r, "RIESZ_ENVELOPE_FAIL", f"d={d}, riesz={riesz}")


def verify_schur_symbol_defect(M: int, m: int, diff_override: Fraction | None = None) -> None:
    """Verify uniform continuum Schur symbol convergence 1/(2M) <= diff < 1/M."""
    mu_scaled = Fraction((2 * m + 1) * (2 * M + 1 - 2 * m), 2 * M * (M + 1))
    xi = Fraction(m, 2 * M)
    sym = Fraction(4) * xi * (Fraction(1) - Fraction(2) * xi)
    diff = (mu_scaled - sym) if diff_override is None else diff_override
    require(
        Fraction(1, 2 * M) <= diff and diff < Fraction(1, M),
        "SCHUR_SYMBOL_CONV_FAIL",
        f"M={M}, m={m}, diff={diff}",
    )


def verify_euler_odd_basel_k(K: int, partial_override: Fraction | None = None) -> Fraction:
    """Verify concrete Archimedes odd-Basel sandwich at partial sum index K >= 1."""
    pi_lo = Fraction(223, 71)
    pi_hi = Fraction(22, 7)
    partial = sum(Fraction(1, (2 * j + 1) * (2 * j + 1)) for j in range(K)) if partial_override is None else partial_override
    lo_b = (pi_lo * pi_lo / Fraction(8)) * (Fraction(1) - Fraction(1, 2 * K))
    hi_b = pi_hi * pi_hi / Fraction(8)
    require(lo_b < partial and partial < hi_b, "EULER_BASEL_SANDWICH_FAIL", f"K={K}: {partial}")
    return partial


def verify_part_b() -> dict[str, object]:
    expected_hits = [(1, 2, 1), (2, -2, 1), (3, -1, 1), (4, 0, 1), (6, 1, 1)]
    hits = verify_niven_scan(expected_hits)

    test_ts = [Fraction(1, 100), Fraction(1, 16), Fraction(1, 4), Fraction(1), Fraction(2), Fraction(24, 10)]
    for t in test_ts:
        s_lo, s_hi = certified_sin_sq_enclosure(t)
        for s_end in (s_lo, s_hi):
            verify_sinsq_bracket(t, s_end)
            verify_steklov_defect_ratio(t, s_end, Fraction(1, 3))

    pi_q = Fraction(355, 113)
    for d in [1, 3, 5, 7, 11]:
        verify_pi_riesz_envelope(pi_q, d)

    for M in range(1, 21):
        for m in range(0, M + 1):
            verify_schur_symbol_defect(M, m)

    k32_val = Fraction(0)
    for K in [1, 2, 4, 8, 16, 32]:
        k32_val = verify_euler_odd_basel_k(K)

    return {
        "niven_hits": hits,
        "steklov_test_ts": [str(t) for t in test_ts],
        "euler_basel_K32": str(k32_val),
    }


# ---------------------------------------------------------------------------
# Part C: Clean-Room A2 Counterexample/Repair & A12(a) Order-7 Exact-Q ODE
# ---------------------------------------------------------------------------

def a2_tangency(u: Fraction, w: Fraction, f_val: Fraction) -> Fraction:
    return w * (u + f_val - w * w)


def standard_a2_boundary_points(max_n: int = 24) -> list[tuple[Fraction, Fraction]]:
    pts: list[tuple[Fraction, Fraction]] = [(Fraction(1), Fraction(0))]
    for n in range(1, max_n + 1):
        w = Fraction(1, n)
        u = Fraction(1) - w * w
        pts.append((u, w))
        pts.append((u, -w))
    return pts


def verify_a2_profile_on_boundary(
    profile_fn,
    pts: list[tuple[Fraction, Fraction]],
    check_u1_eq_neg1: bool,
) -> None:
    """Validate caller-supplied boundary points on {u + w^2 = 1} and check tangency / u=1 uniqueness."""
    for u, w in pts:
        require(u + w * w == Fraction(1), "A2_POINT_OFF_BOUNDARY", f"(u={u}, w={w})")
        val = a2_tangency(u, w, profile_fn(u))
        require(val == Fraction(0), "A2_INTERIOR_TANGENCY_FAIL", f"u={u}, w={w}, val={val}")
    if check_u1_eq_neg1:
        require(profile_fn(Fraction(1)) == Fraction(-1), "A2_U1_UNIQUENESS_FALSE", f"f(1)={profile_fn(Fraction(1))}")


def verify_a2_counterexample(c_val: Fraction, pts: list[tuple[Fraction, Fraction]]) -> None:
    """Verify that f_C(u) = (C if u=1 else 1-2u) satisfies tangency yet violates f(1) = -1."""
    f_bad = lambda u: c_val if u == Fraction(1) else Fraction(1) - Fraction(2) * u
    verify_a2_profile_on_boundary(f_bad, pts, check_u1_eq_neg1=False)
    require(f_bad(Fraction(1)) != Fraction(-1), "A2_CEX_INVALID", f"C={c_val}")


# Exact-Q order-7 truncated power series in alpha with Q[s] polynomial coefficients
JET_DEG = 7
ZPOLY = [Fraction(0)]
ONEPOLY = [Fraction(1)]


def j_zero() -> list[list[Fraction]]:
    return [ZPOLY[:] for _ in range(JET_DEG + 1)]


def j_const(p: list[Fraction]) -> list[list[Fraction]]:
    return [poly_trim(p)] + [ZPOLY[:] for _ in range(JET_DEG)]


def j_add(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [poly_add(A[k], B[k]) for k in range(JET_DEG + 1)]


def j_sub(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [poly_sub(A[k], B[k]) for k in range(JET_DEG + 1)]


def j_scale(c: Fraction, A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [poly_scale(c, A[k]) for k in range(JET_DEG + 1)]


def j_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    res = j_zero()
    for i in range(JET_DEG + 1):
        if A[i] == ZPOLY:
            continue
        for j in range(JET_DEG + 1 - i):
            if B[j] == ZPOLY:
                continue
            res[i + j] = poly_add(res[i + j], poly_mul(A[i], B[j]))
    return res


def j_shift(A: list[list[Fraction]], sh: int) -> list[list[Fraction]]:
    return [ZPOLY[:] for _ in range(sh)] + [A[k][:] for k in range(JET_DEG + 1 - sh)]


def j_int(A: list[list[Fraction]], init: list[Fraction]) -> list[list[Fraction]]:
    return [poly_add([init[k]], poly_integ(A[k])) for k in range(JET_DEG + 1)]


def j_inv_sqrt_1_minus(X: list[list[Fraction]]) -> list[list[Fraction]]:
    require(X[0] == ZPOLY, "INVSQRT_CONST_NONZERO", "X[0] must vanish")
    coeffs = [Fraction(1), Fraction(1, 2), Fraction(3, 8), Fraction(5, 16), Fraction(35, 128)]
    res = j_const(ONEPOLY)
    pw = j_const(ONEPOLY)
    for c in coeffs[1:]:
        pw = j_mul(pw, X)
        res = j_add(res, j_scale(c, pw))
    return res


def solve_a12_ode_7jet(
    j_poly: list[Fraction],
    k2: Fraction,
    k3: Fraction,
    k4: Fraction,
    mu: Fraction,
    modes: list[tuple[Fraction, Fraction, Fraction, Fraction]],
    affine: bool,
) -> tuple[list[list[Fraction]], list[list[Fraction]]]:
    """Exact-Q order-7 Picard iteration of coupled A12(a) ODE with V'(q) = k2*q + k3*q^2 + k4*q^3."""
    q = j_zero()
    p = j_zero()
    p[1] = [mu]
    Xs = [j_const([X0]) for (_, _, X0, _) in modes]
    Ys = [j_const([Y0]) for (_, _, _, Y0) in modes]
    H0 = sum((X0 * X0 + Y0 * Y0) / Fraction(2) for (_, _, X0, Y0) in modes)

    for _ in range(JET_DEG + 2):
        if affine:
            inv_v = j_zero()
            inv_v[1] = ONEPOLY[:]
        else:
            q2 = j_mul(q, q)
            q3 = j_mul(q2, q)
            q4 = j_mul(q2, q2)
            E_int = j_add(
                j_scale(Fraction(1, 2), j_mul(j_const(j_poly), j_mul(p, p))),
                j_add(
                    j_scale(k2 / Fraction(2), q2),
                    j_add(j_scale(k3 / Fraction(3), q3), j_scale(k4 / Fraction(4), q4)),
                ),
            )
            for X, Y in zip(Xs, Ys):
                E_int = j_add(E_int, j_scale(Fraction(1, 2), j_add(j_mul(X, X), j_mul(Y, Y))))
            dE = j_sub(E_int, j_const([H0]))
            Xarg = j_scale(Fraction(2), j_shift(dE, 2))
            inv_v = j_shift(j_inv_sqrt_1_minus(Xarg), 1)

        jp_prod = j_mul(j_const(j_poly), p)
        q_rhs = j_mul(jp_prod, inv_v)

        force = j_scale(-k2, q)
        if not affine:
            q2 = j_mul(q, q)
            q3 = j_mul(q2, q)
            force = j_sub(force, j_add(j_scale(k3, q2), j_scale(k4, q3)))
        for (_, b, _, _), X in zip(modes, Xs):
            force = j_add(force, j_scale(b, X))
        p_rhs = j_mul(force, inv_v)

        new_Xs, new_Ys = [], []
        for (om, b, X0, Y0), X, Y in zip(modes, Xs, Ys):
            X_rhs = j_sub(j_scale(om, j_mul(Y, inv_v)), j_scale(b, q_rhs))
            Y_rhs = j_scale(-om, j_mul(X, inv_v))
            new_Xs.append(j_int(X_rhs, [X0] + [Fraction(0)] * JET_DEG))
            new_Ys.append(j_int(Y_rhs, [Y0] + [Fraction(0)] * JET_DEG))

        q = j_int(q_rhs, [Fraction(0)] * (JET_DEG + 1))
        p = j_int(p_rhs, [Fraction(0), mu] + [Fraction(0)] * (JET_DEG - 1))
        Xs, Ys = new_Xs, new_Ys
    return q, p


def verify_a12_jet_diff(
    dq: list[list[Fraction]],
    dp: list[list[Fraction]],
    j_poly: list[Fraction],
    mu: Fraction,
    F_val: Fraction,
    int_p_mu_factor: Fraction = Fraction(1),
) -> None:
    """Check A12(a) order-0..4 vanishing, order-5 dp, and order-6 dq' against exact formula."""
    lin = [mu, F_val]
    P_mu = poly_sub(
        poly_scale(Fraction(1, 2), poly_mul(j_poly, poly_mul(lin, lin))),
        poly_scale(F_val, poly_integ(poly_mul(j_poly, lin))),
    )
    for k in range(6):
        require(dq[k] == ZPOLY, "A12_LOW_ORDER_DQ_NONZERO", f"dq[{k}] != 0")
    for k in range(5):
        require(dp[k] == ZPOLY, "A12_LOW_ORDER_DP_NONZERO", f"dp[{k}] != 0")

    pred_dp5 = poly_scale(F_val, poly_integ(P_mu))
    pred_dq6_prime = poly_mul(
        j_poly,
        poly_add(poly_mul(lin, P_mu), poly_scale(F_val * int_p_mu_factor, poly_integ(P_mu))),
    )
    require(dp[5] == pred_dp5, "A12_ALPHA5_DP_MISMATCH", f"dp[5] mismatch: {dp[5]} != {pred_dp5}")
    require(
        poly_deriv(dq[6]) == pred_dq6_prime,
        "A12_ALPHA6_DQ_MISMATCH",
        f"dq[6]' mismatch: {poly_deriv(dq[6])} != {pred_dq6_prime}",
    )


def verify_a12_7jet_instance(
    j_poly: list[Fraction],
    k2: Fraction,
    k3: Fraction,
    k4: Fraction,
    mu: Fraction,
    modes: list[tuple[Fraction, Fraction, Fraction, Fraction]],
    int_p_mu_factor: Fraction = Fraction(1),
) -> tuple[list[list[Fraction]], list[list[Fraction]]]:
    """Solve coupled A12(a) ODE to order 7 and verify against exact leading expansion."""
    F_val = sum(b * X0 for (_, b, X0, _) in modes)
    q_full, p_full = solve_a12_ode_7jet(j_poly, k2, k3, k4, mu, modes, affine=False)
    q_aff, p_aff = solve_a12_ode_7jet(j_poly, k2, Fraction(0), Fraction(0), mu, modes, affine=True)
    dq = j_sub(q_full, q_aff)
    dp = j_sub(p_full, p_aff)
    verify_a12_jet_diff(dq, dp, j_poly, mu, F_val, int_p_mu_factor=int_p_mu_factor)
    return dq, dp


def verify_a12_quartic_pair(
    dq_a: list[list[Fraction]],
    dp_a: list[list[Fraction]],
    dq_b: list[list[Fraction]],
    dp_b: list[list[Fraction]],
    q2: list[Fraction],
    dk4: Fraction,
) -> None:
    """Verify quartic invariance through alpha^6 and exact -dk4*q2^3 shift at dp[7]'."""
    for k in range(7):
        require(dq_a[k] == dq_b[k], "A12_QUARTIC_LEAK_DQ", f"k={k}")
        require(dp_a[k] == dp_b[k], "A12_QUARTIC_LEAK_DP", f"k={k}")
    q2_cubed = poly_mul(q2, poly_mul(q2, q2))
    dp7_diff = poly_deriv(poly_sub(dp_b[7], dp_a[7]))
    require(dp7_diff == poly_scale(-dk4, q2_cubed), "A12_QUARTIC_ALPHA7_SHIFT_ERR", "dp[7]' shift wrong")


def verify_a12_variational_identities(
    j_poly: list[Fraction],
    g_poly: list[Fraction],
    chi_override: list[Fraction] | None = None,
    lg_override: list[Fraction] | None = None,
) -> None:
    """Verify non-tautological calculus ODEs D(chi) = -s^2*D(j) and D(L_g) = s*D(j*g)."""
    s_poly = [Fraction(0), Fraction(1)]
    s2_poly = poly_mul(s_poly, s_poly)
    chi = (
        poly_sub(poly_scale(Fraction(2), poly_integ(poly_mul(s_poly, j_poly))), poly_mul(s2_poly, j_poly))
        if chi_override is None
        else chi_override
    )
    chi_ode_rhs = poly_scale(Fraction(-1), poly_mul(s2_poly, poly_deriv(j_poly)))
    require(poly_deriv(chi) == chi_ode_rhs and chi[0] == Fraction(0), "A12_CHI_ODE_FAIL", "chi' != -s^2*j'")

    Lg = (
        poly_sub(poly_mul(s_poly, poly_mul(j_poly, g_poly)), poly_integ(poly_mul(j_poly, g_poly)))
        if lg_override is None
        else lg_override
    )
    Lg_prime = poly_mul(s_poly, poly_deriv(poly_mul(j_poly, g_poly)))
    require(poly_deriv(Lg) == Lg_prime, "A12_LG_DERIV_FAIL", "L_g' mismatch")


BENCH_J_POLY = [Fraction(1), Fraction(2), Fraction(3)]
BENCH_MODES = [
    (Fraction(2), Fraction(3), Fraction(5), Fraction(7)),
    (Fraction(3), Fraction(-2), Fraction(11), Fraction(-4)),
]


def verify_part_c() -> dict[str, object]:
    pts = standard_a2_boundary_points(24)
    for C in [Fraction(0), Fraction(5), Fraction(-7, 3)]:
        verify_a2_counterexample(C, pts)

    f_true = lambda u: Fraction(1) - Fraction(2) * u
    verify_a2_profile_on_boundary(f_true, pts, check_u1_eq_neg1=True)

    dq_a, dp_a = verify_a12_7jet_instance(BENCH_J_POLY, Fraction(5), Fraction(0), Fraction(7), Fraction(3), BENCH_MODES)
    dq_b, dp_b = verify_a12_7jet_instance(BENCH_J_POLY, Fraction(5), Fraction(0), Fraction(19), Fraction(3), BENCH_MODES)

    q_aff, _ = solve_a12_ode_7jet(BENCH_J_POLY, Fraction(5), Fraction(0), Fraction(0), Fraction(3), BENCH_MODES, affine=True)
    verify_a12_quartic_pair(dq_a, dp_a, dq_b, dp_b, q_aff[2], Fraction(12))

    g_poly = [Fraction(-1), Fraction(2), Fraction(1)]
    verify_a12_variational_identities(BENCH_J_POLY, g_poly)

    return {
        "a2_counterexamples_verified": ["0", "5", "-7/3"],
        "a12_dq6_deg": len(dq_a[6]) - 1,
        "a12_quartic_invariance_orders": [0, 1, 2, 3, 4, 5, 6],
        "a12_quartic_enters_dp_order": 7,
    }


# ---------------------------------------------------------------------------
# Domain-Valid Negative Perturbation Controls (10 independent rejections)
# ---------------------------------------------------------------------------

def expect_fail(code: str, fn) -> str:
    try:
        fn()
    except VerifyError as exc:
        if exc.code != code:
            raise VerifyError(
                "CONTROL_WRONG_ERROR_CODE",
                f"Expected {code}, got {exc.code} ({exc.detail})",
            ) from exc
        return exc.code
    raise VerifyError("CONTROL_NOT_REJECTED", f"Expected failure {code} but check passed")


def run_negative_controls() -> dict[str, str]:
    results: dict[str, str] = {}
    pts = standard_a2_boundary_points(24)

    # 1. Perturb odd coupling g_1^{(12)} by +1/100 (breaks sum rule in real ring)
    def probe_weight() -> None:
        phi, gs = build_ring_cyclotomic(12)
        gs_bad = dict(gs)
        gs_bad[1] = poly_add(gs_bad[1], [Fraction(1, 100)])
        verify_ring_sum_and_spectrum(12, phi, gs_bad, Fraction(12 * 12, 4))

    results["PERTURB_ODD_WEIGHT_SUM"] = expect_fail("SUM_RULE_MISMATCH", probe_weight)

    # 2. Zero-mean coupling perturbation (g_1 + 1/100, g_11 - 1/100): passes sum rule, breaks spectrum!
    def probe_spectrum() -> None:
        phi, gs = build_ring_cyclotomic(12)
        gs_bad = dict(gs)
        gs_bad[1] = poly_add(gs_bad[1], [Fraction(1, 100)])
        gs_bad[11] = poly_sub(gs_bad[11], [Fraction(1, 100)])
        verify_ring_sum_and_spectrum(12, phi, gs_bad, Fraction(12 * 12, 4))

    results["PERTURB_ODD_SPECTRUM_ZERO_MEAN"] = expect_fail("EIGENVALUE_MISMATCH", probe_spectrum)

    # 3. Claim N=10 is in the pure-Q Galois-descent list
    def probe_galois_n10() -> None:
        phi, gs = build_ring_cyclotomic(10)
        s_row = verify_ring_sum_and_spectrum(10, phi, gs, Fraction(10 * 10, 4))
        verify_galois_descent_claim(10, s_row, claim_rational=True)

    results["PERTURB_GALOIS_LIST_N10"] = expect_fail("GALOIS_DESCENT_IRRATIONAL", probe_galois_n10)

    # 4. Perturb real N=12 couplings (g_1 + 1/10, g_3 - 1/10) -> recompute S_12 -> mismatches exact S_12 vector!
    def probe_s12_computed() -> None:
        phi, gs = build_ring_cyclotomic(12)
        gs_bad = dict(gs)
        gs_bad[1] = poly_add(gs_bad[1], [Fraction(1, 10)])
        gs_bad[3] = poly_sub(gs_bad[3], [Fraction(1, 10)])
        s12_bad = compute_schur_row(12, phi, gs_bad)
        verify_s12_exact_vector(s12_bad, EXPECTED_S12)

    results["PERTURB_S12_COMPUTED_ROW"] = expect_fail("SCHUR_S12_ENTRY_MISMATCH", probe_s12_computed)

    # 5. Perturb Steklov lower coefficient 1/3 -> 2/5 (too tight for t=1/4)
    def probe_steklov() -> None:
        t = Fraction(1, 4)
        s_lo, _s_hi = certified_sin_sq_enclosure(t)
        verify_steklov_defect_ratio(t, s_lo, Fraction(2, 5))

    results["PERTURB_STEKLOV_BOUND"] = expect_fail("STEKLOV_SANDWICH_VIOLATION", probe_steklov)

    # 6. Flip A2 sign 1 - 2u -> 1 + 2u on interior boundary points
    def probe_a2_sign() -> None:
        verify_a2_profile_on_boundary(lambda u: Fraction(1) + Fraction(2) * u, pts, check_u1_eq_neg1=False)

    results["PERTURB_A2_SIGN"] = expect_fail("A2_INTERIOR_TANGENCY_FAIL", probe_a2_sign)

    # 7. Assert u=1 uniqueness on valid boundary-tangent counterexample f_0
    def probe_a2_u1() -> None:
        f_zero = lambda u: Fraction(0) if u == Fraction(1) else Fraction(1) - Fraction(2) * u
        verify_a2_profile_on_boundary(f_zero, pts, check_u1_eq_neg1=True)

    results["PERTURB_A2_U1_CLAIM"] = expect_fail("A2_U1_UNIQUENESS_FALSE", probe_a2_u1)

    # 8. Supply off-boundary point (1/2, 1/2) to A2 boundary check
    def probe_a2_off_boundary() -> None:
        verify_a2_profile_on_boundary(
            lambda u: Fraction(1) - Fraction(2) * u,
            [(Fraction(1, 2), Fraction(1, 2))],
            check_u1_eq_neg1=False,
        )

    results["PERTURB_A2_OFF_BOUNDARY"] = expect_fail("A2_POINT_OFF_BOUNDARY", probe_a2_off_boundary)

    # 9. Break evenness of V(q) in A12(a) with cubic force k3 = 1 -> distinct dp[5] code
    def probe_a12_cubic() -> None:
        verify_a12_7jet_instance(BENCH_J_POLY, Fraction(5), Fraction(1), Fraction(7), Fraction(3), BENCH_MODES)

    results["PERTURB_A12_CUBIC_EVENNESS"] = expect_fail("A12_ALPHA5_DP_MISMATCH", probe_a12_cubic)

    # 10. Perturb A12(a) alpha^6 coefficient factor 1 -> 2 -> distinct dq[6]' code
    def probe_a12_coeff() -> None:
        verify_a12_7jet_instance(
            BENCH_J_POLY, Fraction(5), Fraction(0), Fraction(7), Fraction(3), BENCH_MODES, int_p_mu_factor=Fraction(2)
        )

    results["PERTURB_A12_ALPHA6_COEFF"] = expect_fail("A12_ALPHA6_DQ_MISMATCH", probe_a12_coeff)

    return results


# ---------------------------------------------------------------------------
# Self-AST Exact-Q Audit & Live Lean 4.36.0 Axiom Audit
# ---------------------------------------------------------------------------

def audit_self_exact_q(script_path: str) -> None:
    with open(script_path, "r", encoding="utf-8", newline="") as fh:
        src = fh.read()
    require("\r" not in src, "CRLF_FORBIDDEN", "Script contains CR characters")
    banned_type_names = frozenset({"fl" + "oat", "comp" + "lex"})
    banned_ident_names = frozenset({"fl" + "oat", "comp" + "lex", "ev" + "al", "ex" + "ec", "comp" + "ile"})
    tree = ast.parse(src, filename=script_path)
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise VerifyError("BARE_ASSERT_FORBIDDEN", f"Bare assert at line {node.lineno}")
        if isinstance(node, ast.Constant) and type(node.value).__name__ in banned_type_names:
            raise VerifyError("FLOAT_LITERAL_FORBIDDEN", f"Non-exact literal at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id in banned_ident_names:
            raise VerifyError("BANNED_NAME_FORBIDDEN", f"Banned name {node.id} at line {node.lineno}")


def strip_lean_comments(src: str) -> str:
    """Nested block-comment and line-comment lexer for Lean 4."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            else:
                if ch == '"':
                    in_str = False
                i += 1
        else:
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
            elif ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            else:
                out.append(ch)
                i += 1
    require(depth == 0, "UNCLOSED_LEAN_COMMENT", "Unclosed /- comment")
    return "".join(out)


DEFAULT_LEAN_MODULES: list[tuple[str, str]] = [
    ("SchurSteklov.PolyIdentity", "SchurSteklov/PolyIdentity.lean"),
    ("SchurSteklov.ConcreteRings", "SchurSteklov/ConcreteRings.lean"),
    ("SchurSteklov.GaloisDescent", "SchurSteklov/GaloisDescent.lean"),
    ("SchurSteklov.SteklovEnvelope", "SchurSteklov/SteklovEnvelope.lean"),
    ("SchurSteklov.AquariusA2", "SchurSteklov/AquariusA2.lean"),
    ("SchurSteklov.TaylorJet7A12", "SchurSteklov/TaylorJet7A12.lean"),
]

DEFAULT_LEAN_FILES: list[str] = [
    "SchurSteklov.lean",
    "SchurSteklov/PolyIdentity.lean",
    "SchurSteklov/ConcreteRings.lean",
    "SchurSteklov/GaloisDescent.lean",
    "SchurSteklov/SteklovEnvelope.lean",
    "SchurSteklov/AquariusA2.lean",
    "SchurSteklov/TaylorJet7A12.lean",
    "VerifyAxioms.lean",
]

LEAN_BANNED_TOKENS: list[str] = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\bnative_decide\b",
    r"\bimport\s+Mathlib\b",
    r"\bimport\s+(?:Lean|Std|Lake)\b",
    r"#eval\b",
    r"\baxiom\s+",
    r"\bset_option\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"\bextern\b",
    r"\bopaque\b",
    r"\bmacro\b",
    r"\belab\b",
    r"\bpartial\b",
    r"\bClassical\b",
    r"\bofReduceBool\b",
    r"\btrustCompiler\b",
    r"\bby_cases\b",
]


def extract_exported_theorems(cleaned_src: str, module_name: str) -> set[str]:
    """Return fully-qualified names of every top-level public theorem in cleaned Lean source."""
    return {
        f"{module_name}.{m.group(1)}"
        for m in re.finditer(r"^theorem\s+([A-Za-z0-9_.']+)", cleaned_src, re.MULTILINE)
    }


def audit_live_lean(
    root_dir: str,
    run_cmd=None,
    lean_files: list[str] | None = None,
    module_specs: list[tuple[str, str]] | None = None,
) -> dict[str, object]:
    runner = subprocess.run if run_cmd is None else run_cmd
    files_to_scan = DEFAULT_LEAN_FILES if lean_files is None else lean_files
    modules_to_index = DEFAULT_LEAN_MODULES if module_specs is None else module_specs

    file_hashes: dict[str, str] = {}
    cleaned_by_rel: dict[str, str] = {}
    for rel in files_to_scan:
        p = os.path.join(root_dir, rel)
        require(os.path.isfile(p), "MISSING_LEAN_FILE", rel)
        with open(p, "rb") as fh:
            raw = fh.read()
        require(b"\r" not in raw, "LEAN_CRLF_FORBIDDEN", rel)
        file_hashes[rel] = hashlib.sha256(raw).hexdigest()
        cleaned = strip_lean_comments(raw.decode("utf-8"))
        cleaned_by_rel[rel] = cleaned
        for pat in LEAN_BANNED_TOKENS:
            if re.search(pat, cleaned):
                raise VerifyError("LEAN_BANNED_TOKEN", f"{rel} matched {pat}")

    expected_theorems: set[str] = set()
    for mod_name, rel in modules_to_index:
        expected_theorems |= extract_exported_theorems(cleaned_by_rel[rel], mod_name)
    require(len(expected_theorems) >= 1, "NO_EXPORTED_THEOREMS", "Zero exported theorems found")

    proc_build = runner(
        ["lake", "build"],
        cwd=root_dir,
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc_build.returncode == 0, "LAKE_BUILD_FAILED", proc_build.stderr[:400])

    proc_ax = runner(
        ["lake", "env", "lean", "VerifyAxioms.lean"],
        cwd=root_dir,
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc_ax.returncode == 0, "VERIFY_AXIOMS_FAILED", proc_ax.stderr[:400])

    permitted = {"propext", "Quot.sound"}
    combined = re.sub(r"\n\s+", " ", proc_ax.stdout.strip())
    lines = [ln.strip() for ln in combined.splitlines() if ln.strip()]
    checked: dict[str, list[str]] = {}
    for ln in lines:
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", ln)
        if m_none:
            checked[m_none.group(1)] = []
            continue
        m_some = re.match(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$", ln)
        if m_some:
            axs = [a.strip() for a in m_some.group(2).split(",") if a.strip()]
            bad = [a for a in axs if a not in permitted]
            require(not bad, "FORBIDDEN_AXIOM_DETECTED", f"{m_some.group(1)}: {bad}")
            checked[m_some.group(1)] = axs
            continue
        raise VerifyError("UNEXPECTED_AXIOM_OUTPUT", ln)

    require(
        set(checked.keys()) == expected_theorems,
        "THEOREM_SET_MISMATCH",
        f"missing={sorted(expected_theorems - set(checked.keys()))[:5]}, extra={sorted(set(checked.keys()) - expected_theorems)[:5]}",
    )
    return {
        "lake_build_rc": proc_build.returncode,
        "verify_axioms_rc": proc_ax.returncode,
        "audited_theorem_count": len(checked),
        "unique_axioms_used": sorted({a for axs in checked.values() for a in axs}),
        "lean_file_sha256": file_hashes,
    }


def main() -> int:
    script_path = os.path.abspath(__file__)
    root_dir = os.path.dirname(script_path)
    audit_self_exact_q(script_path)

    part_a = verify_part_a()
    part_b = verify_part_b()
    part_c = verify_part_c()
    controls = run_negative_controls()
    lean_audit = audit_live_lean(root_dir)

    with open(script_path, "rb") as fh:
        verifier_sha = hashlib.sha256(fh.read()).hexdigest()

    report = {
        "status": "PASS",
        "exact_q_only": True,
        "part_a": part_a,
        "part_b": part_b,
        "part_c": part_c,
        "negative_controls": controls,
        "negative_control_count": len(controls),
        "lean_audit": lean_audit,
        "verifier_sha256": verifier_sha,
    }
    print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
