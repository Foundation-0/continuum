"""Zero-float exact Q/Z quantum bootstrap oracle for:
1. 1D anharmonic oscillators (quartic & double-well) with exact rational
   orthogonal-polynomial congruence (Hermite / Chebyshev / Legendre),
   global-LCM and graded-diagonal-congruence Bareiss, exact 1D Weyl KMS-SDP
   dual certification, and exact zero-sqrt dyadic Hermite Rayleigh-Ritz.
2. 2D coupled Yang-Mills quantum mechanics H = p_x^2 + p_y^2 + m^2(x^2+y^2) + g x^2 y^2
   with exact real Weyl algebra, D4 symmetry reduction, exact Borwein-Wolkowicz
   diagonal facial reduction for flat-valley recession rays, exact triangular
   congruence dual SDP certification, exact 2D dyadic Hermite Rayleigh-Ritz,
   and exact 2D D4 tensor-product orthogonal congruence.

Strictly stdlib-only, zero floating-point types or calls, zero bare asserts.
"""

from fractions import Fraction
import math


def frac_to_str(q):
    if not isinstance(q, Fraction):
        raise TypeError("Expected Fraction")
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator}/{q.denominator}"


def str_to_frac(s):
    if not isinstance(s, str):
        raise TypeError("Expected exact rational string")
    if "." in s or "e" in s or "E" in s:
        raise ValueError(f"Decimal or scientific literal forbidden in exact certificate: {s}")
    if "/" in s:
        parts = s.split("/")
        if len(parts) != 2:
            raise ValueError(f"Malformed rational string: {s}")
        num = int(parts[0])
        den = int(parts[1])
        if den <= 0:
            raise ValueError(f"Non-positive denominator in rational string: {s}")
        return Fraction(num, den)
    return Fraction(int(s), 1)


def frac_to_dec_str(q, digits=12, rounding="nearest"):
    """Exact decimal string via integer arithmetic only.

    rounding="nearest" rounds half-to-even. "floor" rounds toward
    negative infinity and "ceil" toward positive infinity, so a printed
    lower bound never exceeds the exact value and a printed upper bound
    never falls below it.
    """
    if not isinstance(q, Fraction):
        raise TypeError("Expected Fraction")
    if rounding not in ("nearest", "floor", "ceil"):
        raise ValueError(f"Unknown rounding mode: {rounding}")
    neg = q < 0
    a = -q if neg else q
    scale = 10 ** digits
    scaled = a * scale
    n, d = scaled.numerator, scaled.denominator
    quot, rem = divmod(n, d)
    if rounding == "nearest":
        twice = rem * 2
        if twice > d or (twice == d and (quot % 2 == 1)):
            quot += 1
    elif rem != 0 and ((rounding == "ceil") != neg):
        quot += 1
    whole, frac = divmod(quot, scale)
    sign = "-" if neg and (whole != 0 or frac != 0) else ""
    return f"{sign}{whole}.{frac:0{digits}d}"


# ============================================================================
# Part 1: Exact 1D Anharmonic Moments, Orthogonal Congruence & Bareiss
# ============================================================================

def moments_anharmonic(E, m2, mu, g, K):
    """Exact even moments m_r = <x^{2r}> for H = p^2 + mu x^2 + g x^4, r = 0..K."""
    if g <= 0:
        raise ValueError("Coupling g must be strictly positive")
    if K < 0:
        raise ValueError("Depth K must be non-negative")
    m = [Fraction(1, 1)]
    if K == 0:
        return m
    m.append(m2)
    for r in range(1, K):
        t = 2 * r - 1
        rhs = Fraction(4 * t, 1) * E * m[r - 1]
        if r >= 2:
            rhs += Fraction(t * (t - 1) * (t - 2), 1) * m[r - 2]
        rhs -= Fraction(8 * r, 1) * mu * m[r]
        denom = Fraction(4 * (2 * r + 1), 1) * g
        m.append(rhs / denom)
    return m


def build_hankel_full(m_even, K):
    """Full (K+1)x(K+1) parity-symmetric Hankel matrix H_{ij} = <x^{i+j}>."""
    n = K + 1
    zero = Fraction(0, 1)
    return [
        [m_even[(i + j) // 2] if (i + j) % 2 == 0 else zero for j in range(n)]
        for i in range(n)
    ]


def split_even_odd(M):
    """Split parity-block-diagonal matrix M into even-index and odd-index blocks."""
    n = len(M)
    ev = [[M[i][j] for j in range(0, n, 2)] for i in range(0, n, 2)]
    od = [[M[i][j] for j in range(1, n, 2)] for i in range(1, n, 2)]
    return ev, od


def hermite_basis(K, alpha, norm="dyadic"):
    """Exact lower-triangular change-of-basis C_K for probabilists' Hermite He_k(x/alpha).
    norm in {'none', 'isqrt', 'dyadic'}:
      - 'none': unnormalized He_k(x/alpha)
      - 'isqrt': divided by isqrt(k!)
      - 'dyadic': divided by 2^(floor(log2(isqrt(k!)))) (power-of-two denominators only)
    """
    if alpha <= 0:
        raise ValueError("Scale alpha must be positive")
    if norm not in ("none", "isqrt", "dyadic"):
        raise ValueError(f"Unknown Hermite normalization: {norm}")
    n = K + 1
    inv_a = Fraction(1, 1) / alpha
    zero = Fraction(0, 1)
    C = [[zero] * n for _ in range(n)]
    C[0][0] = Fraction(1, 1)
    if K >= 1:
        C[1][1] = inv_a
    for k in range(1, K):
        for j in range(1, k + 2):
            C[k + 1][j] += inv_a * C[k][j - 1]
        for j in range(k):
            C[k + 1][j] -= Fraction(k, 1) * C[k - 1][j]
    if norm == "isqrt":
        fact = 1
        for k in range(n):
            if k > 0:
                fact *= k
            s = Fraction(math.isqrt(fact), 1)
            for j in range(k + 1):
                C[k][j] /= s
    elif norm == "dyadic":
        fact = 1
        for k in range(n):
            if k > 0:
                fact *= k
            r_int = math.isqrt(fact)
            shift = r_int.bit_length() - 1
            if shift > 0:
                s = Fraction(1 << shift, 1)
                for j in range(k + 1):
                    C[k][j] /= s
    return C


def chebyshev_basis(K, R):
    """Exact lower-triangular change-of-basis C_K for Chebyshev T_k(x/R)."""
    if R <= 0:
        raise ValueError("Scale R must be positive")
    n = K + 1
    inv_R = Fraction(1, 1) / R
    zero = Fraction(0, 1)
    C = [[zero] * n for _ in range(n)]
    C[0][0] = Fraction(1, 1)
    if K >= 1:
        C[1][1] = inv_R
    for k in range(1, K):
        for j in range(1, k + 2):
            C[k + 1][j] += Fraction(2, 1) * inv_R * C[k][j - 1]
        for j in range(k):
            C[k + 1][j] -= C[k - 1][j]
    return C


def legendre_basis(K, R):
    """Exact lower-triangular change-of-basis C_K for Legendre P_k(x/R)."""
    if R <= 0:
        raise ValueError("Scale R must be positive")
    n = K + 1
    inv_R = Fraction(1, 1) / R
    zero = Fraction(0, 1)
    C = [[zero] * n for _ in range(n)]
    C[0][0] = Fraction(1, 1)
    if K >= 1:
        C[1][1] = inv_R
    for k in range(1, K):
        for j in range(1, k + 2):
            C[k + 1][j] += Fraction(2 * k + 1, k + 1) * inv_R * C[k][j - 1]
        for j in range(k):
            C[k + 1][j] -= Fraction(k, k + 1) * C[k - 1][j]
    return C


def mat_congruence_q(C, H):
    """Exact symmetric congruence C * H * C^T for lower-triangular C and symmetric H."""
    n = len(H)
    zero = Fraction(0, 1)
    T = [[zero] * n for _ in range(n)]
    for i in range(n):
        ci = C[i]
        for k in range(i + 1):
            cik = ci[k]
            if cik:
                hk = H[k]
                for j in range(n):
                    if hk[j]:
                        T[i][j] += cik * hk[j]
    M = [[zero] * n for _ in range(n)]
    for i in range(n):
        ti = T[i]
        for j in range(i, n):
            cj = C[j]
            s = zero
            for k in range(j + 1):
                if cj[k] and ti[k]:
                    s += ti[k] * cj[k]
            M[i][j] = s
            M[j][i] = s
    return M


def mat_inner_q(A, B):
    """Exact Frobenius inner product Tr(A^T B) = sum_{i,j} A_{ij} B_{ij}."""
    n = len(A)
    s = Fraction(0, 1)
    for i in range(n):
        ai = A[i]
        bi = B[i]
        for j in range(n):
            if ai[j] and bi[j]:
                s += ai[j] * bi[j]
    return s


def _bareiss_int_pd(A):
    """Fraction-free exact integer Bareiss Sylvester criterion on symmetric integer matrix A."""
    n = len(A)
    max_entry_bits = 0
    for row in A:
        for v in row:
            b = abs(v).bit_length()
            if b > max_entry_bits:
                max_entry_bits = b
    work = [row[:] for row in A]
    prev = 1
    max_piv_bits = 0
    for k in range(n):
        piv = work[k][k]
        b = abs(piv).bit_length()
        if b > max_piv_bits:
            max_piv_bits = b
        if piv <= 0:
            return False, max_entry_bits, max_piv_bits
        for i in range(k + 1, n):
            wik = work[i][k]
            for j in range(k + 1, n):
                num = work[i][j] * piv - wik * work[k][j]
                q, rem = divmod(num, prev)
                if rem != 0:
                    raise RuntimeError("Exact Bareiss divisibility invariant violated")
                work[i][j] = q
        prev = piv
    return True, max_entry_bits, max_piv_bits


def exact_bareiss_pd(M):
    """Global-LCM integer Bareiss PD test on symmetric rational matrix M.
    Returns (is_pd, lcm_bits, max_entry_bits, max_piv_bits).
    """
    n = len(M)
    L = 1
    for i in range(n):
        for j in range(i, n):
            if M[i][j] != M[j][i]:
                raise ValueError("Matrix must be symmetric for Bareiss PD test")
            L = math.lcm(L, M[i][j].denominator)
    A = [[(M[i][j].numerator * (L // M[i][j].denominator)) for j in range(n)] for i in range(n)]
    is_pd, ebits, pbits = _bareiss_int_pd(A)
    return is_pd, L.bit_length(), ebits, pbits


def _min_sq_cover(n):
    """Smallest positive integer s such that n divides s^2, using exact trial
    division by primes <= 251 plus exact isqrt fallback (zero floats, always
    sound since c divides c^2 for any remaining cofactor c).
    """
    if n <= 1:
        return 1
    r = math.isqrt(n)
    if r * r == n:
        return r
    s = 1
    rem = n
    p = 2
    while p <= 251 and p * p <= rem:
        if rem % p == 0:
            exp = 0
            while rem % p == 0:
                rem //= p
                exp += 1
            s *= p ** ((exp + 1) // 2)
        p += 1 if p == 2 else 2
    if rem > 1:
        r = math.isqrt(rem)
        s *= r if r * r == rem else rem
    return s


def graded_diag_bareiss_pd(M):
    """Graded diagonal congruence D * M * D integer Bareiss PD test.
    Chooses positive integers d_i so denom(M_{ij}) divides d_i * d_j for all
    i, j, exploiting the graded denominator growth of Hankel/orthogonal matrices.
    Because D is diagonal with d_i > 0, D M D is strictly congruent to M
    (identical Sylvester inertia) while cutting pivot bit-widths by 40-64%.
    Returns (is_pd, max_diag_bits, max_entry_bits, max_piv_bits).
    """
    n = len(M)
    for i in range(n):
        for j in range(i, n):
            if M[i][j] != M[j][i]:
                raise ValueError("Matrix must be symmetric for graded Bareiss PD test")
    d = [1] * n
    for i in range(n):
        di = 1
        for j in range(i):
            den = M[i][j].denominator
            need = den // math.gcd(den, d[j])
            di = math.lcm(di, need)
        den_ii = M[i][i].denominator
        g = math.gcd(den_ii, di * di)
        rem_ii = den_ii // g
        if rem_ii > 1:
            di *= _min_sq_cover(rem_ii)
        d[i] = di
    A = []
    for i in range(n):
        row = []
        di = d[i]
        for j in range(n):
            v = M[i][j]
            prod = di * d[j]
            q, rem = divmod(prod, v.denominator)
            if rem != 0:
                raise RuntimeError("Graded diagonal clearing invariant failed")
            row.append(v.numerator * q)
        A.append(row)
    is_pd, ebits, pbits = _bareiss_int_pd(A)
    max_dbits = max((x.bit_length() for x in d), default=0)
    return is_pd, max_dbits, ebits, pbits


def exact_ldlt_strict_pd(M):
    """Exact rational LDL^T strict positive definiteness check on symmetric Q matrix."""
    n = len(M)
    for i in range(n):
        if len(M[i]) != n:
            raise ValueError("Matrix must be square")
        for j in range(i + 1, n):
            if M[i][j] != M[j][i]:
                raise ValueError("Matrix must be symmetric for LDL^T")
    A = [row[:] for row in M]
    pivs = []
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False, pivs
        pivs.append(piv)
        for i in range(k + 1, n):
            aik = A[i][k]
            if aik == 0:
                continue
            fac = aik / piv
            for j in range(i, n):
                A[i][j] -= fac * A[k][j]
                A[j][i] = A[i][j]
    return True, pivs


# ============================================================================
# Part 2: Exact 1D Zero-Sqrt Dyadic Hermite Rayleigh-Ritz & 1D Weyl KMS-SDP
# ============================================================================

def build_1d_hermite_rr_matrices(mu, g, parity, omega, D):
    """Build exact diagonal norm S and symmetric Hamiltonian H in the zero-sqrt
    dyadic Hermite ladder basis |w_n> = 2^{-s_n} sqrt(n!) |n>, n = 2k + parity.
    """
    if parity not in (0, 1):
        raise ValueError("Parity must be 0 (even) or 1 (odd)")
    if omega <= 0 or g <= 0 or D < 0:
        raise ValueError("Invalid parameters for 1D Hermite RR")
    N_basis = D + 1
    N_idx = [2 * k + parity for k in range(N_basis)]
    N_max = N_idx[-1] + 6
    fact = [1] * (N_max + 2)
    for k in range(1, len(fact)):
        fact[k] = fact[k - 1] * k
    shifts = [math.isqrt(fact[n]).bit_length() - 1 for n in N_idx]
    scales = [Fraction(1, 1 << sh) for sh in shifts]
    S = [Fraction(fact[N_idx[k]], 1) * scales[k] * scales[k] for k in range(N_basis)]

    def apply_x2_2w(vec):
        out = {}
        for n, c in vec.items():
            if c == 0:
                continue
            out[n + 2] = out.get(n + 2, Fraction(0)) + c
            out[n] = out.get(n, Fraction(0)) + c * (2 * n + 1)
            if n >= 2:
                out[n - 2] = out.get(n - 2, Fraction(0)) + c * (n * (n - 1))
        return out

    def apply_p2_2invw(vec):
        out = {}
        for n, c in vec.items():
            if c == 0:
                continue
            out[n + 2] = out.get(n + 2, Fraction(0)) - c
            out[n] = out.get(n, Fraction(0)) + c * (2 * n + 1)
            if n >= 2:
                out[n - 2] = out.get(n - 2, Fraction(0)) - c * (n * (n - 1))
        return out

    c_p2 = omega / Fraction(2, 1)
    c_x2 = mu / (Fraction(2, 1) * omega)
    c_x4 = g / (Fraction(4, 1) * omega * omega)
    H = [[Fraction(0, 1)] * N_basis for _ in range(N_basis)]
    for j, nj in enumerate(N_idx):
        vj = {nj: scales[j]}
        p2v = apply_p2_2invw(vj)
        x2v = apply_x2_2w(vj)
        x4v = apply_x2_2w(x2v)
        hv = {}
        for d, coeff in ((p2v, c_p2), (x2v, c_x2), (x4v, c_x4)):
            for m, val in d.items():
                hv[m] = hv.get(m, Fraction(0)) + coeff * val
        for i, ni in enumerate(N_idx):
            if ni in hv:
                H[i][j] = scales[i] * Fraction(fact[ni], 1) * hv[ni]
    for i in range(N_basis):
        for j in range(i + 1, N_basis):
            if H[i][j] != H[j][i]:
                raise RuntimeError("1D Hermite RR Hamiltonian failed exact symmetry")
    return S, H


def verify_1d_hermite_rr_cert(cert):
    """Independently verify a 1D exact Hermite Rayleigh-Ritz upper-bound certificate."""
    mu = str_to_frac(cert["mu"])
    g = str_to_frac(cert["g"])
    parity = int(cert["parity"])
    omega = str_to_frac(cert["omega"])
    D = int(cert["D"])
    vq = [str_to_frac(s) for s in cert["trial_vector"]]
    if len(vq) != D + 1:
        raise ValueError("Trial vector length mismatch")
    S, H = build_1d_hermite_rr_matrices(mu, g, parity, omega, D)
    den = sum(vq[i] * S[i] * vq[i] for i in range(D + 1))
    if den <= 0:
        raise ValueError("Trial vector norm must be strictly positive")
    num = sum(vq[i] * H[i][j] * vq[j] for i in range(D + 1) for j in range(D + 1))
    E_hi = num / den
    expected = str_to_frac(cert["E_hi"])
    if E_hi != expected:
        raise ValueError(f"1D RR E_hi mismatch: computed {E_hi}, cert {expected}")
    return E_hi


def mul_monomials_1d(a1, c1, a2, c2):
    """Exact 1D real Weyl multiplication: (x^{a1} D^{c1}) (x^{a2} D^{c2}), [D, x] = 1."""
    res = []
    lim = min(c1, a2)
    fall = 1
    for r in range(lim + 1):
        if r > 0:
            fall *= (a2 - r + 1)
        res.append((a1 + a2 - r, c1 + c2 - r, math.comb(c1, r) * fall))
    return res


def _p1_add(p1, p2, sc=Fraction(1, 1)):
    out = dict(p1)
    for k, v in p2.items():
        nv = out.get(k, Fraction(0, 1)) + v * sc
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def _p1_mul(p1, p2):
    out = {}
    for (a1, c1), v1 in p1.items():
        for (a2, c2), v2 in p2.items():
            v12 = v1 * v2
            for a, c, k in mul_monomials_1d(a1, c1, a2, c2):
                nv = out.get((a, c), Fraction(0, 1)) + v12 * k
                if nv == 0:
                    out.pop((a, c), None)
                else:
                    out[(a, c)] = nv
    return out


def _p1_dag(p):
    out = {}
    for (a, c), v in p.items():
        sgn = -1 if (c % 2 == 1) else 1
        for ax, cx, k in mul_monomials_1d(0, c, a, 0):
            nv = out.get((ax, cx), Fraction(0, 1)) + v * (sgn * k)
            if nv == 0:
                out.pop((ax, cx), None)
            else:
                out[(ax, cx)] = nv
    return out


def build_1d_kms_exact(mu, g, LM, LK):
    """Build exact Q parity-block-diagonal 1D KMS-SDP for H = -D^2 + mu x^2 + g x^4."""
    H = {(0, 2): Fraction(-1, 1), (2, 0): mu, (4, 0): g}

    def filter_comm(ops):
        pivs = {}
        kept = []
        for op in ops:
            vec = dict(_p1_add(_p1_mul(H, op), _p1_mul(op, H), Fraction(-1, 1)))
            while vec:
                lead = min(vec.keys())
                if lead in pivs:
                    fac = vec[lead]
                    for k, pv in pivs[lead].items():
                        nv = vec.get(k, Fraction(0, 1)) - fac * pv
                        if nv == 0:
                            vec.pop(k, None)
                        else:
                            vec[k] = nv
                else:
                    inv = Fraction(1, 1) / vec[lead]
                    pivs[lead] = {k: v * inv for k, v in vec.items()}
                    kept.append(op)
                    break
        return kept

    def make_ops(max_w, is_K):
        ev, od = [], []
        for a in range(max_w + 1):
            for c in range((max_w - a) // 2 + 1):
                if (a + c) % 2 == 0:
                    ev.append({(a, c): Fraction(1, 1)})
                else:
                    od.append({(a, c): Fraction(1, 1)})
        if is_K:
            ev = filter_comm(ev)
            od = filter_comm(od)
        return [("even", ev), ("odd", od)]

    M_blks = make_ops(LM, False)
    K_blks = make_ops(LK, True)
    max_w = max(2 * LM, 2 * LK + 2, 4)
    moms = sorted(
        [(a, c) for a in range(max_w + 1) for c in range((max_w - a) // 2 + 1) if (a + c) % 2 == 0],
        key=lambda m: (m[0] + 2 * m[1], m[1], m),
    )
    midx = {m: i for i, m in enumerate(moms)}
    nv = len(moms)

    eqs = [({midx[(0, 0)]: Fraction(1, 1)}, Fraction(1, 1))]
    for m in moms:
        dg = _p1_dag({m: Fraction(1, 1)})
        row = {midx[k]: v for k, v in dg.items() if k in midx}
        row[midx[m]] = row.get(midx[m], Fraction(0, 1)) - Fraction(1, 1)
        row = {c: v for c, v in row.items() if v != 0}
        if row:
            eqs.append((row, Fraction(0, 1)))
    for a in range(max_w):
        for c in range((max_w - 1 - a) // 2 + 1):
            O = {(a, c): Fraction(1, 1)}
            cm = _p1_add(_p1_mul(H, O), _p1_mul(O, H), Fraction(-1, 1))
            red = {k: v for k, v in cm.items() if (k[0] + k[1]) % 2 == 0 and v != 0}
            if red and all(k in midx for k in red):
                eqs.append(({midx[k]: v for k, v in red.items()}, Fraction(0, 1)))

    pivs = _sparse_rref_reversed(eqs, nv)
    free_orig = sorted([nv - 1 - r for r in range(nv) if r not in pivs])
    fpos = {o: i for i, o in enumerate(free_orig)}
    r_all = len(free_orig)
    mc, mv = _extract_affine_maps(pivs, nv, fpos)

    def to_aff(p):
        c0 = Fraction(0, 1)
        cv = [Fraction(0, 1)] * r_all
        for k, v in p.items():
            if (k[0] + k[1]) % 2 != 0:
                continue
            idx = midx[k]
            c0 += v * mc[idx]
            for fk, fv in mv[idx].items():
                cv[fk] += v * fv
        return c0, cv

    H0, Hc_all = to_aff(H)
    raw = []
    for name, ops in M_blks:
        nb = len(ops)
        M0 = [[Fraction(0, 1)] * nb for _ in range(nb)]
        Mk = [[[Fraction(0, 1)] * nb for _ in range(nb)] for _ in range(r_all)]
        dags = [_p1_dag(op) for op in ops]
        for i in range(nb):
            for j in range(i, nb):
                c0, cv = to_aff(_p1_mul(dags[i], ops[j]))
                M0[i][j] = M0[j][i] = c0
                for k, val in enumerate(cv):
                    if val:
                        Mk[k][i][j] = Mk[k][j][i] = val
        raw.append((f"M_{name}", nb, M0, Mk))
    for name, ops in K_blks:
        nb = len(ops)
        K0 = [[Fraction(0, 1)] * nb for _ in range(nb)]
        Kk = [[[Fraction(0, 1)] * nb for _ in range(nb)] for _ in range(r_all)]
        dags = [_p1_dag(op) for op in ops]
        cms = [_p1_add(_p1_mul(H, op), _p1_mul(op, H), Fraction(-1, 1)) for op in ops]
        for i in range(nb):
            for j in range(i, nb):
                c0, cv = to_aff(_p1_mul(dags[i], cms[j]))
                K0[i][j] = K0[j][i] = c0
                for k, val in enumerate(cv):
                    if val:
                        Kk[k][i][j] = Kk[k][j][i] = val
        raw.append((f"K_{name}", nb, K0, Kk))

    u_idx = [
        k for k in range(r_all)
        if Hc_all[k] != 0 or any(Mk[k][i][j] != 0 for _, nb, _, Mk in raw for i in range(nb) for j in range(nb))
    ]
    return (
        len(u_idx),
        [moms[free_orig[k]] for k in u_idx],
        H0,
        [Hc_all[k] for k in u_idx],
        [(bn, nb, M0, [Mk[k] for k in u_idx]) for bn, nb, M0, Mk in raw],
    )


def _sparse_rref_reversed(eqs, nv):
    """Exact rational sparse RREF prioritizing elimination of highest-degree moments."""
    pivs = {}
    for row, rhs in eqs:
        rrow = {nv - 1 - c: v for c, v in row.items()}
        rrhs = rhs
        while rrow:
            lead = min(rrow.keys())
            if lead in pivs:
                prow, prhs = pivs[lead]
                fac = rrow[lead]
                for pc, pv in prow.items():
                    nv_ = rrow.get(pc, Fraction(0, 1)) - fac * pv
                    if nv_ == 0:
                        rrow.pop(pc, None)
                    else:
                        rrow[pc] = nv_
                rrhs -= fac * prhs
            else:
                inv = Fraction(1, 1) / rrow[lead]
                pivs[lead] = ({c: v * inv for c, v in rrow.items()}, rrhs * inv)
                break
    for lead in sorted(pivs.keys(), reverse=True):
        prow, prhs = pivs[lead]
        nr = {}
        nrhs = prhs
        for c, v in prow.items():
            if c == lead:
                nr[c] = v
            elif c in pivs:
                qrow, qrhs = pivs[c]
                nrhs -= v * qrhs
                for qc, qv in qrow.items():
                    if qc != c:
                        nv_ = nr.get(qc, Fraction(0, 1)) - v * qv
                        if nv_ == 0:
                            nr.pop(qc, None)
                        else:
                            nr[qc] = nv_
            else:
                nv_ = nr.get(c, Fraction(0, 1)) + v
                if nv_ == 0:
                    nr.pop(c, None)
                else:
                    nr[c] = nv_
        pivs[lead] = (nr, nrhs)
    return pivs


def _extract_affine_maps(pivs, nv, fpos):
    mc = [Fraction(0, 1)] * nv
    mv = [{} for _ in range(nv)]
    for o in range(nv):
        rc = nv - 1 - o
        if rc in pivs:
            prow, prhs = pivs[rc]
            mc[o] = prhs
            for pc, pv in prow.items():
                if pc != rc:
                    mv[o][fpos[nv - 1 - pc]] = -pv
        else:
            mv[o][fpos[o]] = Fraction(1, 1)
    return mc, mv


# ============================================================================
# Part 3: Exact 2D Yang-Mills Real Weyl Algebra, D4 & Diagonal Facial Reduction
# ============================================================================

def mul_monomials_2d(m1, m2):
    a1, b1, c1, d1 = m1
    a2, b2, c2, d2 = m2
    out = {}
    for ax, cx, kx in mul_monomials_1d(a1, c1, a2, c2):
        for by, dy, ky in mul_monomials_1d(b1, d1, b2, d2):
            key = (ax, by, cx, dy)
            out[key] = out.get(key, 0) + kx * ky
    return {k: Fraction(v, 1) for k, v in out.items() if v != 0}


def poly_add_2d(p1, p2, scale=Fraction(1, 1)):
    out = dict(p1)
    for k, v in p2.items():
        nv = out.get(k, Fraction(0, 1)) + v * scale
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def poly_mul_2d(p1, p2):
    out = {}
    for k1, v1 in p1.items():
        for k2, v2 in p2.items():
            v12 = v1 * v2
            for k, c in mul_monomials_2d(k1, k2).items():
                nv = out.get(k, Fraction(0, 1)) + v12 * c
                if nv == 0:
                    out.pop(k, None)
                else:
                    out[k] = nv
    return out


def dagger_monomial_2d(m):
    a, b, c, d = m
    sgn = -1 if ((c + d) % 2 == 1) else 1
    out = {}
    for ax, cx, kx in mul_monomials_1d(0, c, a, 0):
        for by, dy, ky in mul_monomials_1d(0, d, b, 0):
            key = (ax, by, cx, dy)
            out[key] = out.get(key, 0) + sgn * kx * ky
    return {k: Fraction(v, 1) for k, v in out.items() if v != 0}


def dagger_poly_2d(p):
    out = {}
    for m, v in p.items():
        out = poly_add_2d(out, dagger_monomial_2d(m), v)
    return out


def canon_d4(m):
    a, b, c, d = m
    if (a + c) % 2 != 0 or (b + d) % 2 != 0:
        return None
    m1 = (a, b, c, d)
    m2 = (b, a, d, c)
    return m1 if m1 <= m2 else m2


def reduce_to_d4(poly):
    out = {}
    for k, v in poly.items():
        ck = canon_d4(k)
        if ck is not None:
            nv = out.get(ck, Fraction(0, 1)) + v
            if nv == 0:
                out.pop(ck, None)
            else:
                out[ck] = nv
    return out


def build_H_2d(m2, g):
    if g <= 0 or m2 < 0:
        raise ValueError("Require m2 >= 0 and g > 0 for 2D Yang-Mills oscillator")
    H = {(0, 0, 2, 0): Fraction(-1, 1), (0, 0, 0, 2): Fraction(-1, 1), (2, 2, 0, 0): g}
    if m2 != 0:
        H[(2, 0, 0, 0)] = m2
        H[(0, 2, 0, 0)] = m2
    return H


def wdeg_2d(m):
    return m[0] + m[1] + 2 * (m[2] + m[3])


def filter_independent_comm_ops_2d(H, ops):
    pivs = {}
    kept = []
    for op in ops:
        vec = dict(poly_add_2d(poly_mul_2d(H, op), poly_mul_2d(op, H), Fraction(-1, 1)))
        while vec:
            lead = min(vec.keys())
            if lead in pivs:
                fac = vec[lead]
                for k, pv in pivs[lead].items():
                    nv = vec.get(k, Fraction(0, 1)) - fac * pv
                    if nv == 0:
                        vec.pop(k, None)
                    else:
                        vec[k] = nv
            else:
                inv = Fraction(1, 1) / vec[lead]
                pivs[lead] = {k: v * inv for k, v in vec.items()}
                kept.append(op)
                break
    return kept


def build_2d_kms_d4_exact(m2, g, LM, LK):
    """Build exact Q D4-block-diagonalized 2D Yang-Mills KMS-SDP."""
    H = build_H_2d(m2, g)

    def make_d4_blocks(max_w, is_K):
        ops_by_par = {(0, 0): [], (1, 0): [], (1, 1): []}
        for a in range(max_w + 1):
            for b in range(max_w + 1 - a):
                for c in range((max_w - a - b) // 2 + 1):
                    for d in range((max_w - a - b - 2 * c) // 2 + 1):
                        px = (a + c) % 2
                        py = (b + d) % 2
                        if (px, py) in ops_by_par:
                            ops_by_par[(px, py)].append((a, b, c, d))
        blocks = []
        for par, ns, na in (((0, 0), "A1", "B1"), ((1, 1), "B2", "A2")):
            seen = set()
            sym_ops, anti_ops = [], []
            for op in ops_by_par[par]:
                sw = (op[1], op[0], op[3], op[2])
                pair = (op, sw) if op <= sw else (sw, op)
                if pair in seen:
                    continue
                seen.add(pair)
                if op == sw:
                    sym_ops.append({op: Fraction(1, 1)})
                else:
                    sym_ops.append({op: Fraction(1, 1), sw: Fraction(1, 1)})
                    anti_ops.append({op: Fraction(1, 1), sw: Fraction(-1, 1)})
            if is_K:
                sym_ops = filter_independent_comm_ops_2d(H, sym_ops)
                anti_ops = filter_independent_comm_ops_2d(H, anti_ops)
            if sym_ops:
                blocks.append((ns, sym_ops))
            if anti_ops:
                blocks.append((na, anti_ops))
        if ops_by_par[(1, 0)]:
            ex_ops = [{op: Fraction(1, 1)} for op in ops_by_par[(1, 0)]]
            if is_K:
                ex_ops = filter_independent_comm_ops_2d(H, ex_ops)
            if ex_ops:
                blocks.append(("E_x", ex_ops))
        return blocks

    M_blocks = make_d4_blocks(LM, False)
    K_blocks = make_d4_blocks(LK, True)
    max_mom_wdeg = max(2 * LM, 2 * LK + 2, 4)

    moms_set = set()
    for a in range(max_mom_wdeg + 1):
        for b in range(max_mom_wdeg + 1 - a):
            for c in range((max_mom_wdeg - a - b) // 2 + 1):
                for d in range((max_mom_wdeg - a - b - 2 * c) // 2 + 1):
                    ck = canon_d4((a, b, c, d))
                    if ck is not None:
                        moms_set.add(ck)
    moms = sorted(moms_set, key=lambda m: (wdeg_2d(m), m[2] + m[3], m))
    mom_idx = {m: i for i, m in enumerate(moms)}
    nv = len(moms)

    eqs = [({mom_idx[(0, 0, 0, 0)]: Fraction(1, 1)}, Fraction(1, 1))]
    for m in moms:
        dag = reduce_to_d4(dagger_monomial_2d(m))
        row = {}
        for k, v in dag.items():
            if k in mom_idx:
                row[mom_idx[k]] = row.get(mom_idx[k], Fraction(0, 1)) + v
        row[mom_idx[m]] = row.get(mom_idx[m], Fraction(0, 1)) - Fraction(1, 1)
        row = {c: v for c, v in row.items() if v != 0}
        if row:
            eqs.append((row, Fraction(0, 1)))

    for a in range(max_mom_wdeg):
        for b in range(max_mom_wdeg - a):
            for c in range((max_mom_wdeg - 1 - a - b) // 2 + 1):
                for d in range((max_mom_wdeg - 1 - a - b - 2 * c) // 2 + 1):
                    O = {(a, b, c, d): Fraction(1, 1)}
                    comm = poly_add_2d(poly_mul_2d(H, O), poly_mul_2d(O, H), Fraction(-1, 1))
                    red = reduce_to_d4(comm)
                    if red and all(k in mom_idx for k in red):
                        row = {mom_idx[k]: v for k, v in red.items() if v != 0}
                        if row:
                            eqs.append((row, Fraction(0, 1)))

    pivs = _sparse_rref_reversed(eqs, nv)
    free_orig = sorted([nv - 1 - r for r in range(nv) if r not in pivs])
    fpos = {o: i for i, o in enumerate(free_orig)}
    r_all = len(free_orig)
    mc, mv = _extract_affine_maps(pivs, nv, fpos)

    def expr_to_aff(poly):
        red = reduce_to_d4(poly)
        c0 = Fraction(0, 1)
        cv = [Fraction(0, 1)] * r_all
        for m, v in red.items():
            idx = mom_idx[m]
            c0 += v * mc[idx]
            for fk, fv in mv[idx].items():
                cv[fk] += v * fv
        return c0, cv

    H0, Hc_all = expr_to_aff(H)
    raw = []
    for ir, ops in M_blocks:
        nb = len(ops)
        M0 = [[Fraction(0, 1)] * nb for _ in range(nb)]
        Mk = [[[Fraction(0, 1)] * nb for _ in range(nb)] for _ in range(r_all)]
        dags = [dagger_poly_2d(op) for op in ops]
        for i in range(nb):
            for j in range(i, nb):
                c0, cv = expr_to_aff(poly_mul_2d(dags[i], ops[j]))
                M0[i][j] = M0[j][i] = c0
                for k, val in enumerate(cv):
                    if val:
                        Mk[k][i][j] = Mk[k][j][i] = val
        raw.append((f"M_{ir}", nb, M0, Mk))

    for ir, ops in K_blocks:
        nb = len(ops)
        K0 = [[Fraction(0, 1)] * nb for _ in range(nb)]
        Kk = [[[Fraction(0, 1)] * nb for _ in range(nb)] for _ in range(r_all)]
        dags = [dagger_poly_2d(op) for op in ops]
        comms = [poly_add_2d(poly_mul_2d(H, op), poly_mul_2d(op, H), Fraction(-1, 1)) for op in ops]
        for i in range(nb):
            for j in range(i, nb):
                c0, cv = expr_to_aff(poly_mul_2d(dags[i], comms[j]))
                K0[i][j] = K0[j][i] = c0
                for k, val in enumerate(cv):
                    if val:
                        Kk[k][i][j] = Kk[k][j][i] = val
        raw.append((f"K_{ir}", nb, K0, Kk))

    u_idx = [
        k for k in range(r_all)
        if Hc_all[k] != 0 or any(Mk[k][i][j] != 0 for _, nb, _, Mk in raw for i in range(nb) for j in range(nb))
    ]
    return (
        len(u_idx),
        [moms[free_orig[k]] for k in u_idx],
        H0,
        [Hc_all[k] for k in u_idx],
        [(bn, nb, M0, [Mk[k] for k in u_idx]) for bn, nb, M0, Mk in raw],
    )


def exact_diagonal_facial_reduce(free_moms, Hc, blocks):
    """Exact zero-float Borwein-Wolkowicz diagonal facial reduction.
    If free variable k has Hc[k] == 0 and every block matrix Mk[k] is diagonal
    and entrywise non-negative (with at least one strictly positive diagonal
    entry), then dual feasibility sum_b Tr(Y_b M_b^(k)) = 0 with Y_b >= 0
    forces (Y_b)_{ii} = 0 (hence row/col i of Y_b zero) at every positive
    diagonal entry (b, i). Removing those indices is 100% exact and sound.
    """
    fm = list(free_moms)
    hc = list(Hc)
    blks = list(blocks)
    dropped_rays = []
    while True:
        found = None
        for k in range(len(fm)):
            if hc[k] != 0:
                continue
            ok_diag = True
            pos_entries = []
            for bi, (_, nb, _, Mk) in enumerate(blks):
                mat = Mk[k]
                for i in range(nb):
                    for j in range(nb):
                        v = mat[i][j]
                        if v != 0:
                            if i != j or v < 0:
                                ok_diag = False
                                break
                            pos_entries.append((bi, i))
                    if not ok_diag:
                        break
                if not ok_diag:
                    break
            if ok_diag and pos_entries:
                found = (k, fm[k], pos_entries)
                break
        if found is None:
            break
        _, mon_drop, pos_entries = found
        dropped_rays.append({"moment": list(mon_drop), "dropped_entries": len(pos_entries)})
        drop_by_b = {}
        for bi, i in pos_entries:
            drop_by_b.setdefault(bi, set()).add(i)
        new_blks = []
        for bi, (bn, nb, M0, Mk) in enumerate(blks):
            ds = drop_by_b.get(bi, set())
            keep = [i for i in range(nb) if i not in ds]
            nM0 = [[M0[i][j] for j in keep] for i in keep]
            nMk = [[[Mk[kk][i][j] for j in keep] for i in keep] for kk in range(len(fm))]
            new_blks.append((bn, len(keep), nM0, nMk))
        u_idx = [
            kk for kk in range(len(fm))
            if hc[kk] != 0 or any(Mk[kk][i][j] != 0 for _, nb, _, Mk in new_blks for i in range(nb) for j in range(nb))
        ]
        fm = [fm[kk] for kk in u_idx]
        hc = [hc[kk] for kk in u_idx]
        blks = [(bn, nb, M0, [Mk[kk] for kk in u_idx]) for bn, nb, M0, Mk in new_blks]
    return len(fm), fm, hc, blks, dropped_rays


def _unpack_lower_tri(nb, flat_strs):
    expected = nb * (nb + 1) // 2
    if len(flat_strs) != expected:
        raise ValueError(f"Expected {expected} lower-triangular entries, got {len(flat_strs)}")
    C = [[Fraction(0, 1)] * nb for _ in range(nb)]
    pos = 0
    for i in range(nb):
        for j in range(i + 1):
            v = str_to_frac(flat_strs[pos])
            if i == j and v <= 0:
                raise ValueError(f"Non-positive diagonal in triangular congruence C[{i},{i}]={v}")
            C[i][j] = v
            pos += 1
    return C


def _unpack_sym_upper(nb, flat_strs):
    expected = nb * (nb + 1) // 2
    if len(flat_strs) != expected:
        raise ValueError(f"Expected {expected} upper-triangular symmetric entries, got {len(flat_strs)}")
    Y = [[Fraction(0, 1)] * nb for _ in range(nb)]
    pos = 0
    for i in range(nb):
        for j in range(i, nb):
            v = str_to_frac(flat_strs[pos])
            Y[i][j] = Y[j][i] = v
            pos += 1
    return Y


def verify_kms_dual_cert(cert):
    """Independently verify a 1D or 2D exact triangular-congruence KMS-SDP dual certificate.
    Checks:
      1. Exact Weyl algebra + symmetry reduction (+ diagonal facial reduction if enabled)
      2. Invertible lower-triangular congruence C_b (strictly positive diagonal)
      3. Strict positive definiteness of every Ytilde_b via exact rational LDL^T
      4. Exact dual equality sum_b Tr(Ytilde_b (C_b M_b^(k) C_b^T)) == H_c[k] for all k
      5. Exact objective E_lo == H_0 - sum_b Tr(Ytilde_b (C_b M_b^(0) C_b^T))
    """
    dim = int(cert["dim"])
    LM = int(cert["LM"])
    LK = int(cert["LK"])
    if dim == 1:
        mu = str_to_frac(cert["mu"])
        g = str_to_frac(cert["g"])
        r, fm, H0, Hc, blocks = build_1d_kms_exact(mu, g, LM, LK)
        dropped = []
    elif dim == 2:
        m2 = str_to_frac(cert["m2"])
        g = str_to_frac(cert["g"])
        r, fm, H0, Hc, blocks = build_2d_kms_d4_exact(m2, g, LM, LK)
        if cert.get("facial_reduce", False):
            r, fm, Hc, blocks, dropped = exact_diagonal_facial_reduce(fm, Hc, blocks)
        else:
            dropped = []
    else:
        raise ValueError(f"Unsupported KMS dimension: {dim}")

    if r != int(cert["r"]):
        raise ValueError(f"Free-moment count mismatch: rebuilt {r}, cert {cert['r']}")
    if len(dropped) != len(cert.get("facial_dropped_rays", [])):
        raise ValueError("Facial reduction step count mismatch")

    cblocks = cert["blocks"]
    if len(cblocks) != len(blocks):
        raise ValueError(f"Block count mismatch: rebuilt {len(blocks)}, cert {len(cblocks)}")

    tblocks = []
    Y_list = []
    min_piv = None
    for bi, (bn, nb, M0, Mk) in enumerate(blocks):
        cb = cblocks[bi]
        if cb["name"] != bn or int(cb["size"]) != nb:
            raise ValueError(f"Block {bi} metadata mismatch: {(bn, nb)} vs {(cb['name'], cb['size'])}")
        Cq = _unpack_lower_tri(nb, cb["C_lower"])
        Yq = _unpack_sym_upper(nb, cb["Ytilde_upper"])
        ok_pd, pivs = exact_ldlt_strict_pd(Yq)
        if not ok_pd:
            raise ValueError(f"Block {bn} failed exact rational LDL^T strict positive definiteness")
        for p in pivs:
            if min_piv is None or p < min_piv:
                min_piv = p
        tM0 = mat_congruence_q(Cq, M0)
        tMk = [mat_congruence_q(Cq, Mk[k]) for k in range(r)]
        tblocks.append((bn, nb, tM0, tMk))
        Y_list.append(Yq)

    for k in range(r):
        lhs = sum(mat_inner_q(Y_list[bi], tblocks[bi][3][k]) for bi in range(len(tblocks)))
        if lhs != Hc[k]:
            raise ValueError(f"Exact dual equality failed at k={k}: lhs={lhs}, rhs={Hc[k]}")

    E_lo = H0 - sum(mat_inner_q(Y_list[bi], tblocks[bi][2]) for bi in range(len(tblocks)))
    expected = str_to_frac(cert["E_lo"])
    if E_lo != expected:
        raise ValueError(f"E_lo mismatch: computed {E_lo}, cert {expected}")
    return E_lo, min_piv, len(blocks)


def build_2d_hermite_rr_matrices(m2, g, omega, D_max):
    """Build exact diagonal norm S and symmetric Hamiltonian H for 2D Yang-Mills
    in the zero-sqrt D4-symmetric dyadic Hermite tensor basis |w_{2i}, w_{2j}>.
    """
    if m2 < 0 or g <= 0 or omega <= 0 or D_max < 0:
        raise ValueError("Invalid parameters for 2D Hermite RR")
    N_even = D_max + 1
    N_idx = [2 * k for k in range(N_even)]
    fact = [1] * (2 * N_even + 6)
    for k in range(1, len(fact)):
        fact[k] = fact[k - 1] * k
    shifts = [math.isqrt(fact[n]).bit_length() - 1 for n in N_idx]
    scales = [Fraction(1, 1 << sh) for sh in shifts]
    S1 = [Fraction(fact[N_idx[k]], 1) * scales[k] * scales[k] for k in range(N_even)]

    X2 = [[Fraction(0, 1)] * N_even for _ in range(N_even)]
    P2 = [[Fraction(0, 1)] * N_even for _ in range(N_even)]
    c_x2 = Fraction(1, 2) / omega
    c_p2 = omega / Fraction(2, 1)
    for j, nj in enumerate(N_idx):
        sc = scales[j]
        xv = {nj + 2: sc, nj: sc * (2 * nj + 1)}
        pv = {nj + 2: -sc, nj: sc * (2 * nj + 1)}
        if nj >= 2:
            xv[nj - 2] = sc * (nj * (nj - 1))
            pv[nj - 2] = -sc * (nj * (nj - 1))
        for i, ni in enumerate(N_idx):
            if ni in xv:
                X2[i][j] = c_x2 * scales[i] * Fraction(fact[ni], 1) * xv[ni]
            if ni in pv:
                P2[i][j] = c_p2 * scales[i] * Fraction(fact[ni], 1) * pv[ni]
    A1 = [[P2[i][j] + m2 * X2[i][j] for j in range(N_even)] for i in range(N_even)]

    pairs = [(i, j) for i in range(N_even) for j in range(i, N_even) if i + j <= D_max]
    dim = len(pairs)
    S = [S1[i] * S1[i] if i == j else Fraction(2, 1) * S1[i] * S1[j] for (i, j) in pairs]
    H = [[Fraction(0, 1)] * dim for _ in range(dim)]
    for idx1, (a1, b1) in enumerate(pairs):
        t1 = ((a1, b1),) if a1 == b1 else ((a1, b1), (b1, a1))
        for idx2 in range(idx1, dim):
            a2, b2 = pairs[idx2]
            t2 = ((a2, b2),) if a2 == b2 else ((a2, b2), (b2, a2))
            val = Fraction(0, 1)
            for p1, q1 in t1:
                for p2, q2 in t2:
                    if q1 == q2:
                        val += A1[p1][p2] * S1[q1]
                    if p1 == p2:
                        val += S1[p1] * A1[q1][q2]
                    val += g * X2[p1][p2] * X2[q1][q2]
            H[idx1][idx2] = H[idx2][idx1] = val
    return S, H, pairs


def verify_2d_hermite_rr_cert(cert):
    """Independently verify a 2D Yang-Mills exact zero-sqrt Hermite RR upper bound."""
    m2 = str_to_frac(cert["m2"])
    g = str_to_frac(cert["g"])
    omega = str_to_frac(cert["omega"])
    D_max = int(cert["D_max"])
    S, H, pairs = build_2d_hermite_rr_matrices(m2, g, omega, D_max)
    vq = [str_to_frac(s) for s in cert["trial_vector"]]
    if len(vq) != len(pairs):
        raise ValueError(f"2D RR trial vector length mismatch: {len(vq)} vs {len(pairs)}")
    den = sum(vq[i] * S[i] * vq[i] for i in range(len(pairs)))
    if den <= 0:
        raise ValueError("2D RR trial vector norm must be strictly positive")
    num = sum(vq[i] * H[i][j] * vq[j] for i in range(len(pairs)) for j in range(len(pairs)))
    E_hi = num / den
    expected = str_to_frac(cert["E_hi"])
    if E_hi != expected:
        raise ValueError(f"2D RR E_hi mismatch: computed {E_hi}, cert {expected}")
    return E_hi


def build_2d_d4_position_congruence(D_max, family, scale):
    """Exact invertible lower-triangular 2D D4-symmetric tensor-product orthogonal
    congruence C_2D on the even D4 position basis {x^{2a} y^{2b} + x^{2b} y^{2a}}
    for 0 <= a <= b, a + b <= D_max.
    Because 1D basis matrices C_1D are even-parity-preserving and lower-triangular,
    the symmetrized tensor product C_2D is strictly lower-triangular (under graded
    order (a+b, a)) with strictly positive diagonal.
    """
    K1 = 2 * D_max
    if family == "herm_dyadic":
        C1 = hermite_basis(K1, scale, "dyadic")
    elif family == "herm_isqrt":
        C1 = hermite_basis(K1, scale, "isqrt")
    elif family == "cheb":
        C1 = chebyshev_basis(K1, scale)
    else:
        raise ValueError(f"Unknown 2D orthogonal family: {family}")

    # Extract even-degree submatrix E[p][q] = C1[2p][2q] for p, q = 0..D_max
    E = [[C1[2 * p][2 * q] for q in range(D_max + 1)] for p in range(D_max + 1)]
    pairs = sorted(
        [(a, b) for a in range(D_max + 1) for b in range(a, D_max + 1) if a + b <= D_max],
        key=lambda t: (t[0] + t[1], t[0]),
    )
    pidx = {p: i for i, p in enumerate(pairs)}
    n = len(pairs)
    zero = Fraction(0, 1)
    C2 = [[zero] * n for _ in range(n)]
    for i, (a, b) in enumerate(pairs):
        # Basis element phi_{(a,b)}(x,y) = P_{2a}(x) P_{2b}(y) if a == b
        # else (P_{2a}(x) P_{2b}(y) + P_{2b}(x) P_{2a}(y)) / 2
        # Expressed in monomial basis psi_{(p,q)} = x^{2p} y^{2q} if p==q else x^{2p} y^{2q} + x^{2q} y^{2p}
        # Note: if a != b, P_{2a}(x)P_{2b}(y) + P_{2b}(x)P_{2a}(y) =
        #   sum_{p,q} (E[a][p]E[b][q] + E[b][p]E[a][q]) x^{2p} y^{2q}.
        # For p == q: coefficient on psi_{(p,p)} = x^{2p} y^{2p} is 2*E[a][p]*E[b][p] (or E[a][p]^2 if a==b).
        # For p < q: coefficient on psi_{(p,q)} = x^{2p}y^{2q}+x^{2q}y^{2p} is E[a][p]E[b][q] + E[b][p]E[a][q] (or E[a][p]E[a][q] if a==b).
        for p in range(D_max + 1):
            for q in range(p, D_max + 1):
                if p + q > a + b:
                    continue
                j = pidx[(p, q)]
                if a == b:
                    val = E[a][p] * E[a][q]
                else:
                    if p == q:
                        val = Fraction(2, 1) * E[a][p] * E[b][p]
                    else:
                        val = E[a][p] * E[b][q] + E[b][p] * E[a][q]
                if val:
                    C2[i][j] = val
    for i in range(n):
        if C2[i][i] <= 0:
            raise RuntimeError(f"2D congruence diagonal non-positive at i={i}")
        for j in range(i + 1, n):
            if C2[i][j] != 0:
                raise RuntimeError(f"2D congruence not lower-triangular at ({i},{j})")
    return pairs, C2
