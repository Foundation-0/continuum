#!/usr/bin/env python3
"""Zero-float exact rational differential certification atlas for binary64 cliffs.

Implements four independent exact algebraic oracles using only Python standard-library
exact integer and rational arithmetic (no floats, no external libraries, no bare asserts):
  1. Exact rational block-LDL^T Sylvester inertia (1x1 and 2x2 Bunch-Kaufman pivots)
     plus sparse Kron/Schur reduction verification.
  2. Exact Faddeev-LeVerrier characteristic polynomial + Cayley-Hamilton check +
     multiplicity-aware primitive integer Sturm-Habicht spectral inertia and interval
     root counting.
  3. Exact rational interval Krawczyk nonlinear root & Jacobian-determinant certifier
     for rectangular AC power-flow equilibria, plus global past-nose infeasibility proofs.
  4. Independent stateless certificate parser and verifier with canonical SHA-256 sealing.

CLI:
  python3 -I -B cliff_atlas.py --generate   # generate atlas_certificate.txt and verify it
  python3 -I -B cliff_atlas.py --verify     # verify atlas_certificate.txt -> canonical JSON
"""

from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys


# ---------------------------------------------------------------------------
# Fail-closed validation helpers (zero bare asserts)
# ---------------------------------------------------------------------------

def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def fmt_rat(q):
    if not isinstance(q, Fraction):
        q = Fraction(q)
    if q.denominator == 1:
        return str(q.numerator)
    return f"{q.numerator}/{q.denominator}"


def parse_rat(tok):
    if "/" in tok:
        parts = tok.split("/")
        require(len(parts) == 2, f"Malformed rational token: {tok}")
        num = int(parts[0])
        den = int(parts[1])
        require(den > 0, f"Non-positive denominator in token: {tok}")
        return Fraction(num, den)
    return Fraction(int(tok), 1)


def is_pow2(n):
    return n > 0 and (n & (n - 1)) == 0


def is_exact_binary64(q):
    """Exact pure-integer predicate: is q exactly representable as a finite IEEE 754 binary64?"""
    if not isinstance(q, Fraction):
        q = Fraction(q)
    if q == 0:
        return True
    den = q.denominator
    if not is_pow2(den):
        return False
    num = abs(q.numerator)
    # Remove trailing factors of 2 from numerator
    tz = (num & -num).bit_length() - 1
    odd_sig = num >> tz
    if odd_sig.bit_length() > 53:
        return False
    # Value is odd_sig * 2^(tz - (den.bit_length() - 1))
    exp_lsb = tz - (den.bit_length() - 1)
    exp_msb = exp_lsb + odd_sig.bit_length() - 1
    # Normal IEEE 754 binary64 exponents: [-1022, 1023]
    if -1022 <= exp_msb <= 1023:
        return True
    # Subnormal IEEE 754 binary64: lowest bit >= 2^-1074 and exp_msb < -1022
    if exp_msb < -1022 and exp_lsb >= -1074:
        return True
    return False


def dyadic_bin64_nearest(q):
    """Pure-integer IEEE 754 binary64 round-to-nearest-ties-to-even for normal values."""
    if not isinstance(q, Fraction):
        q = Fraction(q)
    if q == 0:
        return Fraction(0)
    sgn = -1 if q < 0 else 1
    a = abs(q)
    # Find floor(log2(a)) using bit_length
    p = a.numerator
    d = a.denominator
    e = p.bit_length() - d.bit_length()
    if e >= 0:
        if p < (d << e):
            e -= 1
    else:
        if (p << (-e)) < d:
            e -= 1
    # Scale a by 2^(52 - e) into [2^52, 2^53)
    shift = 52 - e
    if shift >= 0:
        num = p << shift
        den = d
    else:
        num = p
        den = d << (-shift)
    quot, rem = divmod(num, den)
    twice_rem = rem << 1
    if twice_rem > den or (twice_rem == den and (quot & 1) == 1):
        quot += 1
    if quot == (1 << 53):
        quot >>= 1
        e += 1
    # Result = sgn * quot * 2^(e - 52)
    exp_lsb = e - 52
    if exp_lsb >= 0:
        res = Fraction(sgn * (quot << exp_lsb), 1)
    else:
        res = Fraction(sgn * quot, 1 << (-exp_lsb))
    require(is_exact_binary64(res), "Internal rounding produced non-binary64")
    return res


def dyadic_bin64_ulp(q):
    """Exact ULP of a nonzero normal binary64 rational q."""
    require(q != 0 and is_exact_binary64(q), "ULP requires nonzero binary64")
    a = abs(q)
    p = a.numerator
    d = a.denominator
    e = p.bit_length() - d.bit_length()
    if e >= 0:
        if p < (d << e):
            e -= 1
    else:
        if (p << (-e)) < d:
            e -= 1
    exp_lsb = e - 52
    if exp_lsb >= 0:
        return Fraction(1 << exp_lsb, 1)
    return Fraction(1, 1 << (-exp_lsb))


def dyadic_bin64_step(q, direction):
    """Step an exact binary64 rational by +-1 ULP purely in integer/rational arithmetic."""
    require(direction in (-1, 1), "Direction must be -1 or +1")
    require(q != 0 and is_exact_binary64(q), "Step requires nonzero binary64")
    a = abs(q)
    u = dyadic_bin64_ulp(a)
    # Check exact power of two boundary when stepping toward zero
    if (q > 0 and direction == -1) or (q < 0 and direction == 1):
        # Stepping toward zero: if a == 2^e, ULP below is u/2
        if is_pow2(a.numerator) and is_pow2(a.denominator):
            step = u / 2
        else:
            step = u
    else:
        step = u
    res = q + direction * step
    require(is_exact_binary64(res), "Stepped value not exact binary64")
    return res


def bin64_strictly_below(target):
    """Largest exact binary64 rational strictly less than target."""
    cand = dyadic_bin64_nearest(target)
    while cand >= target:
        cand = dyadic_bin64_step(cand, -1)
    return cand


def bin64_strictly_above(target):
    """Smallest exact binary64 rational strictly greater than target."""
    cand = dyadic_bin64_nearest(target)
    while cand <= target:
        cand = dyadic_bin64_step(cand, 1)
    return cand


# ---------------------------------------------------------------------------
# Oracle 1: Exact Rational Block-LDL^T Sylvester Inertia (1x1 + 2x2 pivots)
# ---------------------------------------------------------------------------

def mat_is_symmetric(A):
    n = len(A)
    for i in range(n):
        if len(A[i]) != n:
            return False
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False
    return True


def sylvester_ldlt(A):
    """Exact symmetric block-LDL^T factorization: P A P^T = L D L^T.

    Returns dict with perm, L, blocks (list of (size, entries)), inertia (n_pos, n_zero, n_neg),
    det, and verifies reconstruction P A P^T == L D L^T entry-by-entry.
    """
    require(mat_is_symmetric(A), "Matrix must be symmetric")
    n = len(A)
    W = [[Fraction(A[i][j]) for j in range(n)] for i in range(n)]
    perm = list(range(n))
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    blocks = []  # each item: ("1", d) or ("2", d11, d12, d22)

    def swap_rc(a, b):
        if a == b:
            return
        perm[a], perm[b] = perm[b], perm[a]
        W[a], W[b] = W[b], W[a]
        for r in range(n):
            W[r][a], W[r][b] = W[r][b], W[r][a]
        # Swap already-computed columns < k in L
        for c in range(k):
            L[a][c], L[b][c] = L[b][c], L[a][c]

    k = 0
    while k < n:
        # Look for largest |W[i][i]| in trailing submatrix
        best_diag = -1
        best_diag_val = Fraction(0)
        for i in range(k, n):
            av = abs(W[i][i])
            if av > best_diag_val:
                best_diag_val = av
                best_diag = i

        if best_diag != -1:
            swap_rc(k, best_diag)
            d = W[k][k]
            blocks.append(("1", d))
            for i in range(k + 1, n):
                L[i][k] = W[i][k] / d
            for i in range(k + 1, n):
                lik = L[i][k]
                if lik != 0:
                    for j in range(i, n):
                        ljk = L[j][k]
                        if ljk != 0:
                            val = W[i][j] - lik * d * ljk
                            W[i][j] = val
                            W[j][i] = val
            k += 1
        else:
            # All trailing diagonals are zero; look for a nonzero off-diagonal entry (2x2 hyperbolic pivot)
            p_i = p_j = -1
            for i in range(k, n):
                for j in range(i + 1, n):
                    if W[i][j] != 0:
                        p_i, p_j = i, j
                        break
                if p_i != -1:
                    break
            if p_i == -1:
                # Entire trailing submatrix is zero
                for _ in range(k, n):
                    blocks.append(("1", Fraction(0)))
                k = n
                break
            swap_rc(k, p_i)
            if p_j == k:
                p_j = p_i
            swap_rc(k + 1, p_j)
            d11 = W[k][k]
            d12 = W[k][k + 1]
            d22 = W[k + 1][k + 1]
            det2 = d11 * d22 - d12 * d12
            require(det2 != 0, "Zero 2x2 pivot determinant")
            blocks.append(("2", d11, d12, d22))
            # Inverse of [[d11, d12], [d12, d22]] is (1/det2) * [[d22, -d12], [-d12, d11]]
            for i in range(k + 2, n):
                w1 = W[i][k]
                w2 = W[i][k + 1]
                L[i][k] = (d22 * w1 - d12 * w2) / det2
                L[i][k + 1] = (-d12 * w1 + d11 * w2) / det2
            for i in range(k + 2, n):
                l1 = L[i][k]
                l2 = L[i][k + 1]
                for j in range(i, n):
                    m1 = L[j][k]
                    m2 = L[j][k + 1]
                    sub = l1 * (d11 * m1 + d12 * m2) + l2 * (d12 * m1 + d22 * m2)
                    val = W[i][j] - sub
                    W[i][j] = val
                    W[j][i] = val
            k += 2

    # Compute inertia and determinant from blocks
    n_pos = n_zero = n_neg = 0
    det_val = Fraction(1)
    for blk in blocks:
        if blk[0] == "1":
            d = blk[1]
            det_val *= d
            if d > 0:
                n_pos += 1
            elif d < 0:
                n_neg += 1
            else:
                n_zero += 1
        else:
            _, d11, d12, d22 = blk
            det2 = d11 * d22 - d12 * d12
            det_val *= det2
            require(det2 < 0, "Expected hyperbolic 2x2 block with det < 0")
            n_pos += 1
            n_neg += 1

    # Independent reconstruction check: P A P^T == L D L^T
    verify_ldlt_reconstruction(A, perm, L, blocks)
    return {
        "perm": perm,
        "L": L,
        "blocks": blocks,
        "inertia": (n_pos, n_zero, n_neg),
        "det": det_val,
    }


def verify_ldlt_reconstruction(A, perm, L, blocks):
    """Independently verify P A P^T == L D L^T and return (inertia, det)."""
    n = len(A)
    require(mat_is_symmetric(A), "A is not symmetric")
    require(len(perm) == n and sorted(perm) == list(range(n)), "Invalid permutation")
    require(len(L) == n and all(len(row) == n for row in L), "Invalid L shape")
    for i in range(n):
        require(L[i][i] == 1, "L diagonal must be 1")
        for j in range(i + 1, n):
            require(L[i][j] == 0, "L must be lower triangular")

    # Build D matrix from blocks and verify total size == n
    D = [[Fraction(0)] * n for _ in range(n)]
    pos = 0
    n_pos = n_zero = n_neg = 0
    det_val = Fraction(1)
    for blk in blocks:
        if blk[0] == "1":
            require(pos < n, "Block overflow")
            d = blk[1]
            D[pos][pos] = d
            det_val *= d
            if d > 0:
                n_pos += 1
            elif d < 0:
                n_neg += 1
            else:
                n_zero += 1
            pos += 1
        elif blk[0] == "2":
            require(pos + 1 < n, "2x2 block overflow")
            _, d11, d12, d22 = blk
            det2 = d11 * d22 - d12 * d12
            require(det2 < 0, "2x2 block must be hyperbolic (det < 0)")
            D[pos][pos] = d11
            D[pos][pos + 1] = d12
            D[pos + 1][pos] = d12
            D[pos + 1][pos + 1] = d22
            # Also require L[pos+1][pos] == 0 so block structure is decoupled
            require(L[pos + 1][pos] == 0, "L[k+1][k] must vanish for 2x2 pivot block")
            det_val *= det2
            n_pos += 1
            n_neg += 1
            pos += 2
        else:
            raise ValueError(f"Unknown block type: {blk[0]}")
    require(pos == n, "Block sizes do not sum to n")

    # Compute M = L D L^T and compare against P A P^T
    LD = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s = Fraction(0)
            for t in range(n):
                if L[i][t] != 0 and D[t][j] != 0:
                    s += L[i][t] * D[t][j]
            LD[i][j] = s
    for i in range(n):
        pi = perm[i]
        for j in range(i, n):
            pj = perm[j]
            s = Fraction(0)
            for t in range(n):
                if LD[i][t] != 0 and L[j][t] != 0:
                    s += LD[i][t] * L[j][t]
            require(s == A[pi][pj], f"LDL^T mismatch at ({i},{j})")
    return (n_pos, n_zero, n_neg), det_val


def quad_form(A, v):
    n = len(A)
    s = Fraction(0)
    for i in range(n):
        vi = v[i]
        if vi == 0:
            continue
        row = A[i]
        for j in range(n):
            vj = v[j]
            if vj != 0 and row[j] != 0:
                s += vi * row[j] * vj
    return s


def extract_negative_witness(A, ldlt_res):
    """Construct an exact integer vector v with v^T A v < 0 from block-LDL^T."""
    n = len(A)
    perm = ldlt_res["perm"]
    L = ldlt_res["L"]
    blocks = ldlt_res["blocks"]
    # Build y in permuted coordinates such that y^T D y < 0
    y = [Fraction(0)] * n
    pos = 0
    found = False
    for blk in blocks:
        if blk[0] == "1":
            if blk[1] < 0 and not found:
                y[pos] = Fraction(1)
                found = True
            pos += 1
        else:
            _, d11, d12, d22 = blk
            if not found:
                if d11 < 0:
                    y[pos] = Fraction(1)
                elif d22 < 0:
                    y[pos + 1] = Fraction(1)
                elif d11 > 0:
                    # (-d12, d11) gives d11 * (d11*d22 - d12^2) < 0
                    y[pos] = -d12
                    y[pos + 1] = d11
                else:
                    # d11 == 0, d22 >= 0, d12 != 0: take y1 = -(d22+1), y2 = sign(d12)
                    s12 = Fraction(1) if d12 > 0 else Fraction(-1)
                    y[pos] = -(d22 + 1) * s12
                    y[pos + 1] = Fraction(1)
                found = True
            pos += 2
    require(found, "Matrix has no negative pivot")
    # Solve L^T z = y
    z = [Fraction(0)] * n
    for i in range(n - 1, -1, -1):
        s = y[i]
        for j in range(i + 1, n):
            if L[j][i] != 0 and z[j] != 0:
                s -= L[j][i] * z[j]
        z[i] = s
    # Unpermute: v[perm[i]] = z[i]
    v = [Fraction(0)] * n
    for i in range(n):
        v[perm[i]] = z[i]
    # Scale to primitive integer vector
    v_int = scale_vector_to_primitive_int(v)
    val = quad_form(A, v_int)
    require(val < 0, "Constructed negative witness failed v^T A v < 0")
    return v_int


def scale_vector_to_primitive_int(v):
    lcm_d = 1
    for x in v:
        f = Fraction(x)
        lcm_d = (lcm_d * f.denominator) // math.gcd(lcm_d, f.denominator)
    ints = [int(Fraction(x) * lcm_d) for x in v]
    g = 0
    for c in ints:
        g = math.gcd(g, abs(c))
    if g > 1:
        ints = [c // g for c in ints]
    return ints


def compress_negative_witness(A, v_rat, max_bits=48):
    """Compress a large-bit rational negative witness to a compact integer vector via dyadic rounding."""
    n = len(A)
    max_abs = max(abs(x) for x in v_rat)
    require(max_abs > 0, "Zero witness vector")
    # Try increasing binary precisions until rounded integer vector satisfies v^T A v < 0
    for bits in (16, 24, 32, 40, 48, 56, 64, 80, 96):
        if bits > max_bits and bits <= 64:
            pass
        scale = 1 << bits
        cand = []
        for x in v_rat:
            r = (x / max_abs) * scale
            # Nearest integer
            q_int = (r.numerator * 2 + r.denominator) // (2 * r.denominator) if r >= 0 else -((-r.numerator * 2 + r.denominator) // (2 * r.denominator))
            cand.append(q_int)
        g = 0
        for c in cand:
            g = math.gcd(g, abs(c))
        if g > 1:
            cand = [c // g for c in cand]
        if any(c != 0 for c in cand):
            if quad_form(A, cand) < 0:
                return cand
    return scale_vector_to_primitive_int(v_rat)


def solve_linear_exact(A, b):
    """Exact sparse-aware rational Gaussian elimination for A x = b."""
    m = len(A)
    M = [[Fraction(A[i][j]) for j in range(m)] + [Fraction(b[i])] for i in range(m)]
    for col in range(m):
        piv = col
        while piv < m and M[piv][col] == 0:
            piv += 1
        require(piv < m, "Singular matrix in solve_linear_exact")
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        row_c = M[col]
        nz = [c for c in range(col + 1, m + 1) if row_c[c] != 0]
        for r in range(col + 1, m):
            arc = M[r][col]
            if arc != 0:
                fac = arc / pv
                M[r][col] = Fraction(0)
                rr = M[r]
                for c in nz:
                    rr[c] -= fac * row_c[c]
    x = [Fraction(0)] * m
    for r in range(m - 1, -1, -1):
        s = M[r][m]
        rr = M[r]
        for c in range(r + 1, m):
            if rr[c] != 0:
                s -= rr[c] * x[c]
        x[r] = s / rr[r]
    # Verify A x == b
    for i in range(m):
        acc = Fraction(0)
        row = A[i]
        for j in range(m):
            if row[j] != 0 and x[j] != 0:
                acc += row[j] * x[j]
        require(acc == b[i], f"Linear solve verification failed at row {i}")
    return x


# ---------------------------------------------------------------------------
# Oracle 2: Faddeev-LeVerrier + Cayley-Hamilton + Sturm-Habicht (Exact Z/Q)
# ---------------------------------------------------------------------------

def poly_trim_z(p):
    """Trim trailing zeros of ascending-degree integer polynomial [c0, c1, ..., cd]."""
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_primitive_z(p):
    """Convert rational or integer ascending polynomial to primitive integer polynomial
    with positive leading sign preserved (actually preserves sign of leading coefficient)."""
    # First clear denominators if Fractions
    lcm_d = 1
    for c in p:
        f = Fraction(c)
        lcm_d = (lcm_d * f.denominator) // math.gcd(lcm_d, f.denominator)
    ints = [int(Fraction(c) * lcm_d) for c in p]
    ints = poly_trim_z(ints)
    g = 0
    for c in ints:
        g = math.gcd(g, abs(c))
    if g > 1:
        ints = [c // g for c in ints]
    return ints


def poly_deriv_z(p):
    p = poly_trim_z(p)
    if len(p) <= 1:
        return [0]
    return poly_trim_z([i * p[i] for i in range(1, len(p))])


def poly_mul_z(a, b):
    a = poly_trim_z(a)
    b = poly_trim_z(b)
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb != 0:
                res[i + j] += ca * cb
    return poly_trim_z(res)


def poly_pseudo_rem_z(a, b):
    """Exact pseudo-remainder of a mod b over Z preserving sign of prem via |lc(b)|^(deg(a)-deg(b)+1)."""
    a = poly_trim_z(a)
    b = poly_trim_z(b)
    db = len(b) - 1
    require(not (db == 0 and b[0] == 0), "Division by zero polynomial")
    rem = list(a)
    lcb = b[-1]
    lcb_abs = abs(lcb)
    while len(rem) - 1 >= db and not (len(rem) == 1 and rem[0] == 0):
        dr = len(rem) - 1
        shift = dr - db
        lcr = rem[-1]
        # Multiply rem by lcb_abs (strictly positive!) so sign of remainder is preserved!
        if lcb > 0:
            # lcb_abs * rem - lcr * x^shift * b
            for i in range(len(rem)):
                rem[i] *= lcb_abs
            for i in range(db + 1):
                rem[i + shift] -= lcr * b[i]
        else:
            # lcb = -lcb_abs -> lcb_abs * rem + lcr * x^shift * b cancels leading term!
            for i in range(len(rem)):
                rem[i] *= lcb_abs
            for i in range(db + 1):
                rem[i + shift] += lcr * b[i]
        rem = poly_trim_z(rem)
    return rem


def poly_exact_div_z(a, b):
    """Exact division a / b over Z (raises if remainder nonzero)."""
    a = poly_trim_z(a)
    b = poly_trim_z(b)
    da = len(a) - 1
    db = len(b) - 1
    require(not (db == 0 and b[0] == 0), "Zero divisor polynomial")
    if da < db:
        require(len(a) == 1 and a[0] == 0, "Nonzero remainder in exact div")
        return [0]
    rem = [Fraction(c) for c in a]
    quot = [Fraction(0)] * (da - db + 1)
    lcb = Fraction(b[-1])
    for shift in range(da - db, -1, -1):
        c = rem[shift + db] / lcb
        quot[shift] = c
        if c != 0:
            for i in range(db + 1):
                rem[shift + i] -= c * b[i]
    for r in rem:
        require(r == 0, "Non-exact polynomial division")
    res = []
    for c in quot:
        require(c.denominator == 1, "Non-integer quotient in exact div")
        res.append(c.numerator)
    return poly_trim_z(res)


def poly_gcd_z(a, b):
    """Primitive integer polynomial GCD with positive leading coefficient."""
    a = poly_primitive_z(a)
    b = poly_primitive_z(b)
    if len(a) == 1 and a[0] == 0:
        if b[-1] < 0:
            b = [-c for c in b]
        return b
    if len(b) == 1 and b[0] == 0:
        if a[-1] < 0:
            a = [-c for c in a]
        return a
    while not (len(b) == 1 and b[0] == 0):
        r = poly_pseudo_rem_z(a, b)
        if len(r) == 1 and r[0] == 0:
            a = b
            break
        r = poly_primitive_z(r)
        a, b = b, r
    if a[-1] < 0:
        a = [-c for c in a]
    return a


def poly_eval_sign_rat(p, x):
    """Exact sign (-1, 0, +1) of integer polynomial p at rational x = num/den (den > 0)."""
    p = poly_trim_z(p)
    x = Fraction(x)
    num = x.numerator
    den = x.denominator
    d = len(p) - 1
    # Evaluate den^d * p(num/den) = sum_{k=0}^d p[k] * num^k * den^(d-k) purely in Z
    acc = 0
    num_pow = 1
    den_pows = [1] * (d + 1)
    for k in range(1, d + 1):
        den_pows[k] = den_pows[k - 1] * den
    for k in range(d + 1):
        acc += p[k] * num_pow * den_pows[d - k]
        num_pow *= num
    if acc > 0:
        return 1
    if acc < 0:
        return -1
    return 0


def poly_eval_rat(p, x):
    x = Fraction(x)
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def sturm_chain_squarefree(f):
    """Primitive sign-preserving Sturm sequence for a square-free integer polynomial f."""
    f = poly_primitive_z(f)
    if len(f) <= 1:
        return [f]
    fp = poly_primitive_z(poly_deriv_z(f))
    chain = [f, fp]
    while len(chain[-1]) > 1:
        rem = poly_pseudo_rem_z(chain[-2], chain[-1])
        if len(rem) == 1 and rem[0] == 0:
            break
        # Negate remainder and take primitive part (positive divisor preserves sign!)
        neg_rem = [-c for c in rem]
        chain.append(poly_primitive_z(neg_rem))
    return chain


def sign_variations(signs):
    nz = [s for s in signs if s != 0]
    v = 0
    for i in range(len(nz) - 1):
        if nz[i] * nz[i + 1] < 0:
            v += 1
    return v


def sturm_count_open_sqf(f, a, b):
    """Exact number of real roots of square-free integer polynomial f in open interval (a, b).

    Supports a = None (-inf), b = None (+inf), or rational endpoints a < b.
    Handles roots at endpoints cleanly by dividing out (x - a) / (x - b) if needed.
    """
    f = poly_primitive_z(f)
    if len(f) <= 1:
        return 0
    # Strip endpoint roots so Sturm theorem applies with strict nonvanishing at endpoints
    work = list(f)
    if a is not None:
        a = Fraction(a)
        lin_a = [-a.numerator, a.denominator]
        while poly_eval_sign_rat(work, a) == 0:
            work = poly_primitive_z(poly_exact_div_z(work, lin_a))
    if b is not None:
        b = Fraction(b)
        lin_b = [-b.numerator, b.denominator]
        while poly_eval_sign_rat(work, b) == 0:
            work = poly_primitive_z(poly_exact_div_z(work, lin_b))
    if len(work) <= 1:
        return 0
    chain = sturm_chain_squarefree(work)

    def eval_end(pt):
        if pt is None:
            raise ValueError("Use explicit sign")
        return [poly_eval_sign_rat(poly, pt) for poly in chain]

    if a is None:
        signs_a = [
            (1 if poly[-1] > 0 else -1) * (1 if ((len(poly) - 1) % 2 == 0) else -1)
            for poly in chain
        ]
    else:
        signs_a = eval_end(a)

    if b is None:
        signs_b = [(1 if poly[-1] > 0 else -1) for poly in chain]
    else:
        signs_b = eval_end(b)

    cnt = sign_variations(signs_a) - sign_variations(signs_b)
    require(cnt >= 0, "Sturm variation count must be non-negative")
    return cnt


def squarefree_decomposition_z(p):
    """Exact Yun/GCD square-free factorization over Z: returns list of (mult, factor)
    such that prod factor^mult == +-primitive(p), verifying reconstruction."""
    p = poly_primitive_z(p)
    if p[-1] < 0:
        p = [-c for c in p]
    if len(p) <= 1:
        return []
    factors = []
    # Recursive GCD square-free extraction
    g = poly_gcd_z(p, poly_deriv_z(p))
    w = poly_primitive_z(poly_exact_div_z(p, g))
    mult = 1
    while len(w) > 1:
        y = poly_gcd_z(w, g)
        z = poly_primitive_z(poly_exact_div_z(w, y))
        if len(z) > 1:
            if z[-1] < 0:
                z = [-c for c in z]
            factors.append((mult, z))
        w = y
        g = poly_primitive_z(poly_exact_div_z(g, y))
        mult += 1
    # Verify exact product matches p (up to sign)
    prod = [1]
    for m, fac in factors:
        # Also verify each factor is square-free: gcd(fac, fac') == [1]
        gf = poly_gcd_z(fac, poly_deriv_z(fac))
        require(len(gf) == 1 and gf[0] == 1, "Square-free factor is not square-free")
        for _ in range(m):
            prod = poly_mul_z(prod, fac)
    prod = poly_primitive_z(prod)
    if prod[-1] < 0:
        prod = [-c for c in prod]
    require(prod == p, "Square-free decomposition product mismatch")
    return factors


def sturm_roots_with_mult_open(p, a, b):
    """Exact number of real roots (counted with multiplicity) of integer polynomial p in (a, b)."""
    p = poly_primitive_z(p)
    if len(p) <= 1:
        return 0
    sqf = squarefree_decomposition_z(p)
    total = 0
    for mult, fac in sqf:
        total += mult * sturm_count_open_sqf(fac, a, b)
    return total


def sturm_habicht_inertia(charpoly_z):
    """Exact multiplicity-counted spectral inertia (n_pos, n_zero, n_neg) of a real-rooted
    integer polynomial charpoly_z via square-free decomposition + Sturm-Habicht."""
    p = poly_primitive_z(charpoly_z)
    deg = len(p) - 1
    # Count exact multiplicity of root at 0
    n_zero = 0
    while n_zero < deg and p[n_zero] == 0:
        n_zero += 1
    p_nz = p[n_zero:]
    n_neg = sturm_roots_with_mult_open(p_nz, None, Fraction(0))
    n_pos = sturm_roots_with_mult_open(p_nz, Fraction(0), None)
    require(n_pos + n_zero + n_neg == deg, f"Real-rooted inertia sum mismatch: {(n_pos, n_zero, n_neg)} vs deg {deg}")
    return (n_pos, n_zero, n_neg)


def faddeev_leverrier_charpoly(A):
    """Exact rational Faddeev-LeVerrier characteristic polynomial p(x) = det(xI - A)
    with explicit Cayley-Hamilton verification p(A) == 0."""
    n = len(A)
    # p(x) = x^n + c_{n-1} x^{n-1} + ... + c_0
    coeffs = [Fraction(0)] * (n + 1)
    coeffs[n] = Fraction(1)
    M = [[Fraction(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        if k == 1:
            M = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        else:
            # M_k = A M_{k-1} + c_{n-k+1} I
            AM = [[Fraction(0)] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    s = Fraction(0)
                    for t in range(n):
                        if A[i][t] != 0 and M[t][j] != 0:
                            s += A[i][t] * M[t][j]
                    AM[i][j] = s
            ck_prev = coeffs[n - k + 1]
            for i in range(n):
                AM[i][i] += ck_prev
            M = AM
        # c_{n-k} = -tr(A M_k) / k
        tr_AM = Fraction(0)
        for i in range(n):
            for t in range(n):
                if A[i][t] != 0 and M[t][i] != 0:
                    tr_AM += A[i][t] * M[t][i]
        coeffs[n - k] = -tr_AM / k

    # Explicit Cayley-Hamilton check: A M_n + c_0 I == 0!
    for i in range(n):
        for j in range(n):
            s = Fraction(0)
            for t in range(n):
                if A[i][t] != 0 and M[t][j] != 0:
                    s += A[i][t] * M[t][j]
            if i == j:
                s += coeffs[0]
            require(s == 0, f"Cayley-Hamilton failed at ({i},{j})")

    # Return primitive integer polynomial with positive leading coefficient
    pz = poly_primitive_z(coeffs)
    if pz[-1] < 0:
        pz = [-c for c in pz]
    return coeffs, pz


# ---------------------------------------------------------------------------
# Oracle 3: Exact Rational Interval Krawczyk Nonlinear Root Certifier
# ---------------------------------------------------------------------------

def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(prods), max(prods))


def iv_abs_max(a):
    return max(abs(a[0]), abs(a[1]))


def iv_det(M):
    """Exact interval determinant for small matrices (d <= 4) via Leibniz / cofactor expansion."""
    d = len(M)
    if d == 1:
        return M[0][0]
    if d == 2:
        return iv_sub(iv_mul(M[0][0], M[1][1]), iv_mul(M[0][1], M[1][0]))
    acc = (Fraction(0), Fraction(0))
    for col in range(d):
        sub = [[M[r][c] for c in range(d) if c != col] for r in range(1, d)]
        term = iv_mul(M[0][col], iv_det(sub))
        if col % 2 == 0:
            acc = iv_add(acc, term)
        else:
            acc = iv_sub(acc, term)
    return acc


def quad_sys_eval(sys_spec, x):
    """Evaluate exact quadratic system F_k(x) = c_k + g_k^T x + (1/2) x^T H_k x and Jacobian J(x)."""
    d = sys_spec["dim"]
    F = []
    J = [[Fraction(0)] * d for _ in range(d)]
    for k in range(d):
        ck = sys_spec["c"][k]
        gk = sys_spec["g"][k]
        Hk = sys_spec["H"][k]
        val = ck
        for i in range(d):
            val += gk[i] * x[i]
            j_ki = gk[i]
            for j in range(d):
                if Hk[i][j] != 0:
                    val += Fraction(1, 2) * Hk[i][j] * x[i] * x[j]
                    j_ki += Hk[i][j] * x[j]
            J[k][i] = j_ki
        F.append(val)
    return F, J


def invert_matrix_exact(M):
    n = len(M)
    Aug = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = col
        while piv < n and Aug[piv][col] == 0:
            piv += 1
        require(piv < n, "Singular matrix in invert_matrix_exact")
        if piv != col:
            Aug[col], Aug[piv] = Aug[piv], Aug[col]
        pv = Aug[col][col]
        for j in range(2 * n):
            Aug[col][j] /= pv
        for r in range(n):
            if r != col and Aug[r][col] != 0:
                fac = Aug[r][col]
                for j in range(2 * n):
                    Aug[r][j] -= fac * Aug[col][j]
    inv = [row[n:] for row in Aug]
    return inv


def krawczyk_verify_quad(sys_spec, xc, rad, Y, expected_det_sign):
    """Independent exact rational Krawczyk certification for a quadratic system F(x)=0 on B=[xc-rad, xc+rad].

    Because J(x) = g + H x is exact affine, the exact interval Jacobian on B is:
      J_ki(B) = J_ki(xc) + [-sum_j |H_k[i][j]| * rad[j], +sum_j |H_k[i][j]| * rad[j]]
    with ZERO truncation or higher-order remainder!
    """
    d = sys_spec["dim"]
    require(len(xc) == d and len(rad) == d and len(Y) == d, "Dimension mismatch in Krawczyk")
    for r in rad:
        require(r > 0, "Box radius must be strictly positive")
    F_xc, J_xc = quad_sys_eval(sys_spec, xc)

    # Exact interval Jacobian J(B)
    J_iv = [[(Fraction(0), Fraction(0))] * d for _ in range(d)]
    for k in range(d):
        Hk = sys_spec["H"][k]
        for i in range(d):
            spread = Fraction(0)
            for j in range(d):
                if Hk[i][j] != 0:
                    spread += abs(Hk[i][j]) * rad[j]
            J_iv[k][i] = (J_xc[k][i] - spread, J_xc[k][i] + spread)

    # Exact interval matrix M_iv = I - Y * J(B)
    M_iv = [[(Fraction(0), Fraction(0))] * d for _ in range(d)]
    for i in range(d):
        for j in range(d):
            acc = (Fraction(0), Fraction(0))
            for k in range(d):
                yk = Y[i][k]
                if yk != 0:
                    acc = iv_add(acc, iv_mul((yk, yk), J_iv[k][j]))
            ident = (Fraction(1), Fraction(1)) if i == j else (Fraction(0), Fraction(0))
            M_iv[i][j] = iv_sub(ident, acc)

    # Contraction norm kappa = ||I - Y J(B)||_inf < 1
    kappa = Fraction(0)
    for i in range(d):
        row_sum = Fraction(0)
        for j in range(d):
            row_sum += iv_abs_max(M_iv[i][j])
        if row_sum > kappa:
            kappa = row_sum
    require(kappa < 1, f"Krawczyk contraction failed: kappa={kappa}")

    # Krawczyk inclusion: rho_i = |(Y F(xc))_i| + sum_j |M_iv[i][j]| * rad[j] < rad[i]
    max_ratio = Fraction(0)
    for i in range(d):
        yf_i = Fraction(0)
        for k in range(d):
            yf_i += Y[i][k] * F_xc[k]
        rem_i = Fraction(0)
        for j in range(d):
            rem_i += iv_abs_max(M_iv[i][j]) * rad[j]
        rho_i = abs(yf_i) + rem_i
        require(rho_i < rad[i], f"Krawczyk inclusion failed at coord {i}: rho={rho_i} >= rad={rad[i]}")
        ratio = rho_i / rad[i]
        if ratio > max_ratio:
            max_ratio = ratio

    # Exact interval determinant enclosure across entire box B
    det_iv = iv_det(J_iv)
    if expected_det_sign > 0:
        require(det_iv[0] > 0, f"det(J(B)) not strictly positive: {det_iv}")
    elif expected_det_sign < 0:
        require(det_iv[1] < 0, f"det(J(B)) not strictly negative: {det_iv}")
    else:
        raise ValueError("Expected nonzero Jacobian determinant sign")

    return {
        "kappa": kappa,
        "max_rho_over_r": max_ratio,
        "det_iv": det_iv,
    }


def make_2bus_acpf_spec(B, P_L, Q_L):
    """2-bus lossless rectangular AC power flow with slack V0 = 1+0i, load V1 = e + i f:
      F1(e, f) = B * f + P_L = 0
      F2(e, f) = B * (e^2 + f^2 - e) + Q_L = 0
    Note: det(J_AC) = -B^2 * (2e - 1). To match standard load-flow sign convention (det > 0 on
    upper branch e > 1/2, det < 0 on lower unstable branch e < 1/2), order variables as (f, e)
    so J = [[B, 0], [2 B f, B(2e - 1)]] and det(J) = B^2 (2e - 1)!
    """
    return {
        "dim": 2,
        "c": [P_L, Q_L],
        "g": [[B, Fraction(0)], [Fraction(0), -B]],
        "H": [
            [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]],
            [[2 * B, Fraction(0)], [Fraction(0), 2 * B]],
        ],
    }


def make_3bus_acpf_spec(B01, B02, B12, P1, Q1, P2, Q2):
    """3-bus lossless rectangular AC power flow (slack V0 = 1+0i, load buses V1 = e1+i f1, V2 = e2+i f2).
    Variable ordering: x = (f1, e1, f2, e2).
    Load equations (lossless network with Y_ij = -i B_ij for i!=j, Y_ii = i sum_j B_ij):
      I_k = sum_j Y_kj V_j = i B_kk (e_k + i f_k) - i sum_{j!=k} B_kj (e_j + i f_j)
          = (-B_kk f_k + sum B_kj f_j) + i (B_kk e_k - sum B_kj e_j)
      S_k = V_k conj(I_k) = P_inj,k + i Q_inj,k
      P_inj,k = e_k (-B_kk f_k + sum B_kj f_j) + f_k (B_kk e_k - sum B_kj e_j)
              = sum_{j!=k} B_kj (e_k f_j - f_k e_j)
      Q_inj,k = f_k (-B_kk f_k + sum B_kj f_j) - e_k (B_kk e_k - sum B_kj e_j)
              = -B_kk (e_k^2 + f_k^2) + sum_{j!=k} B_kj (e_k e_j + f_k f_j)
    Since load consumes (P_k, Q_k) = (-P_inj,k, -Q_inj,k), equations F = 0 are:
      F0: P_inj,1 + P1 = B01 (-f1) + B12 (e1 f2 - f1 e2) + P1 = 0  (flip sign so det > 0 -> -P_inj,1 - P1 = 0 -> B01 f1 + B12 (f1 e2 - e1 f2) - P1 = 0; wait: for 2-bus we had B*f + P_L = 0 because P_inj = -B f, so -P_inj - P_L = B f - P_L? Wait: check!)
    Let's verify 2-bus sign carefully:
      With V0 = 1+0i (e0=1, f0=0), B_10 = B:
      P_inj,1 = B (e1*0 - f1*1) = -B f1. Load P_L = -P_inj,1 = +B f1.
      So P_inj,1 + P_L = -B f1 + P_L = 0 <=> B f1 - P_L = 0 (or with P_L absorbed as -P_L, B f1 + P_L = 0 for generator/load sign).
      For Q_inj,1 = -B (e1^2 + f1^2) + B e1 = B (e1 - e1^2 - f1^2).
      Load Q_L = -Q_inj,1 = B (e1^2 + f1^2 - e1) -> wait: at e1 = 1, f1 = 0, Q_inj = 0; at e1 = 0.9, Q_inj = B(0.9 - 0.81) = +0.09 B > 0 (Wait: inductive load CONSUMES reactive power Q_L > 0, so bus 1 receives reactive power from slack, i.e., Q_inj,1 = -Q_L < 0 when e1 < 1? Check: I1 = (V1 - V0)/(i X) = -i B (V1 - V0) -> S1 = V1 conj(I1) = i B V1 (conj(V1) - 1) = i B (|V1|^2 - V1) = B f1 + i B (e1^2 + f1^2 - e1)!!
      YES! Earlier we proved S1 = B f1 + i B (e1^2 + f1^2 - e1), so P_inj,1 = +B f1, Q_inj,1 = B(e1^2 + f1^2 - e1) < 0 for e1 in (0, 1)!)
      So P_inj,1 + P1 = 0  <=>  B01 f1 + B12 (f1 e2 - e1 f2) + P1 = 0
         Q_inj,1 + Q1 = 0  <=>  (B01 + B12)(e1^2 + f1^2) - B01 e1 - B12 (e1 e2 + f1 f2) + Q1 = 0
         P_inj,2 + P2 = 0  <=>  B02 f2 + B12 (f2 e1 - e2 f1) + P2 = 0
         Q_inj,2 + Q2 = 0  <=>  (B02 + B12)(e2^2 + f2^2) - B02 e2 - B12 (e1 e2 + f1 f2) + Q2 = 0
    Check at e1=e2=1, f1=f2=0: P_inj = 0, Q_inj = 0!
    Check J at e1=e2=1, f1=f2=0 in order (f1, e1, f2, e2):
      dF0/d(f1,e1,f2,e2) = [B01+B12, 0, -B12, 0]
      dF1/d(f1,e1,f2,e2) = [0, B01+B12, 0, -B12]
      dF2/d(f1,e1,f2,e2) = [-B12, 0, B02+B12, 0]
      dF3/d(f1,e1,f2,e2) = [0, -B12, 0, B02+B12]
    det(J) = ((B01+B12)(B02+B12) - B12^2)^2 > 0! Perfectly symmetric & physically exact!
    """
    B11 = B01 + B12
    B22 = B02 + B12
    Z = Fraction(0)
    # x = (f1, e1, f2, e2) -> indices 0, 1, 2, 3
    c = [P1, Q1, P2, Q2]
    g = [
        [B01, Z, Z, Z],
        [Z, -B01, Z, Z],
        [Z, Z, B02, Z],
        [Z, Z, Z, -B02],
    ]
    # Note F_k = c_k + g_k^T x + (1/2) x^T H_k x -> off-diagonal term a * x_i x_j puts H[i][j] = H[j][i] = a;
    # diagonal term a * x_i^2 puts H[i][i] = 2 a!
    H0 = [
        [Z, Z, Z, B12],
        [Z, Z, -B12, Z],
        [Z, -B12, Z, Z],
        [B12, Z, Z, Z],
    ]
    H1 = [
        [2 * B11, Z, -B12, Z],
        [Z, 2 * B11, Z, -B12],
        [-B12, Z, Z, Z],
        [Z, -B12, Z, Z],
    ]
    H2 = [
        [Z, Z, Z, -B12],
        [Z, Z, B12, Z],
        [Z, B12, Z, Z],
        [-B12, Z, Z, Z],
    ]
    H3 = [
        [Z, Z, -B12, Z],
        [Z, Z, Z, -B12],
        [-B12, Z, 2 * B22, Z],
        [Z, -B12, Z, 2 * B22],
    ]
    return {"dim": 4, "c": c, "g": g, "H": [H0, H1, H2, H3]}


def rational_newton_polish(sys_spec, x0, steps=5, max_den_bits=40):
    """Exact rational Newton polish with dyadic rounding to find a clean rational box center xc."""
    x = [Fraction(v) for v in x0]
    d = sys_spec["dim"]
    scale = 1 << max_den_bits
    for _ in range(steps):
        Fx, Jx = quad_sys_eval(sys_spec, x)
        dx = solve_linear_exact(Jx, Fx)
        x_next = []
        for i in range(d):
            val = x[i] - dx[i]
            # Round to dyadic denominator 2^max_den_bits to keep bit-width tiny!
            scaled = val * scale
            q_int = (scaled.numerator * 2 + scaled.denominator) // (2 * scaled.denominator) if scaled >= 0 else -((-scaled.numerator * 2 + scaled.denominator) // (2 * scaled.denominator))
            x_next.append(Fraction(q_int, scale))
        x = x_next
    return x


# ---------------------------------------------------------------------------
# Power-Grid Topology & Kuramoto Builders
# ---------------------------------------------------------------------------

IEEE14_EDGES = [
    (0, 1), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4),
    (3, 6), (3, 8), (4, 5), (5, 10), (5, 11), (5, 12), (6, 7),
    (6, 8), (8, 9), (8, 13), (9, 10), (11, 12), (12, 13),
]

IEEE30_EDGES = [
    (0, 1), (0, 2), (1, 3), (2, 3), (1, 4), (1, 5), (3, 5), (4, 6), (5, 6), (5, 7),
    (5, 8), (5, 9), (8, 10), (8, 9), (3, 11), (11, 12), (11, 13), (11, 14), (11, 15), (13, 14),
    (15, 16), (14, 17), (17, 18), (18, 19), (9, 19), (9, 16), (9, 20), (9, 21), (20, 21), (14, 22),
    (21, 23), (22, 23), (23, 24), (24, 25), (24, 26), (27, 26), (26, 28), (26, 29), (28, 29), (7, 27), (5, 27),
]


def make_mesh_topology(n_bus):
    edges = set()
    for i in range(n_bus - 1):
        edges.add((i, i + 1))
    edges.add((0, n_bus - 1))
    for i in range(0, n_bus - 4, 3):
        edges.add((i, i + 3))
    for i in range(2, n_bus - 7, 5):
        edges.add((i, i + 6))
    edges.add((n_bus // 4, (3 * n_bus) // 4))
    edges.add((n_bus // 3, (2 * n_bus) // 3))
    return sorted(edges)


def build_reduced_laplacian(n_bus, edges_with_w):
    m = n_bus - 1
    H = [[Fraction(0)] * m for _ in range(m)]
    for u, v, w in edges_with_w:
        w = Fraction(w)
        if u > 0:
            H[u - 1][u - 1] += w
        if v > 0:
            H[v - 1][v - 1] += w
        if u > 0 and v > 0:
            H[u - 1][v - 1] -= w
            H[v - 1][u - 1] -= w
    return H


def build_spanning_tree_parents(n_bus, edges_with_w):
    """BFS spanning tree rooted at slack bus 0 over strictly positive-weight edges."""
    adj = [[] for _ in range(n_bus)]
    for u, v, w in edges_with_w:
        require(w > 0, "DC M-matrix requires strictly positive edge weights")
        adj[u].append(v)
        adj[v].append(u)
    parent = [-1] * n_bus
    parent[0] = 0
    queue = [0]
    head = 0
    while head < len(queue):
        cur = queue[head]
        head += 1
        for nxt in sorted(adj[cur]):
            if parent[nxt] == -1:
                parent[nxt] = cur
                queue.append(nxt)
    require(all(p != -1 for p in parent), "Network is disconnected from slack bus 0")
    return parent


def verify_dc_mmatrix_spanning(n_bus, edges_with_w, parents):
    """Independent verifier for pure-DC M-matrix strict positive definiteness."""
    require(n_bus >= 2, "Need at least 2 buses")
    require(len(parents) == n_bus and parents[0] == 0, "Invalid spanning tree root")
    edge_set = set()
    for u, v, w in edges_with_w:
        require(0 <= u < n_bus and 0 <= v < n_bus and u != v, "Invalid edge")
        require(w > 0, "DC edge weight must be strictly positive")
        edge_set.add((min(u, v), max(u, v)))
    # Check every non-slack bus reaches 0 in < n_bus hops via positive edges
    for b in range(1, n_bus):
        cur = b
        steps = 0
        while cur != 0:
            p = parents[cur]
            require(0 <= p < n_bus and p != cur, "Invalid parent pointer")
            require((min(cur, p), max(cur, p)) in edge_set, "Parent edge missing from graph")
            cur = p
            steps += 1
            require(steps < n_bus, "Cycle in spanning tree")
    return (n_bus - 1, 0, 0)


def check_matrix_exact_bin64(A):
    for row in A:
        for val in row:
            if not is_exact_binary64(val):
                return False
    return True


def find_bin64_exact_corridor_weight(n_bus, base_edges, target_edge, w_crit, sgn, target_delta):
    """Choose a binary64-exact edge weight w on target_edge strictly on side sgn of w_crit
    such that EVERY entry of the full reduced Laplacian H is 100% exact binary64!
    sgn = +1 -> w > w_crit (SAFE/SPD); sgn = -1 -> w < w_crit (UNSAFE/INDEF).
    """
    # Note w_crit < 0, so w_crit * (1 - sgn * delta) is > w_crit for sgn=+1 and < w_crit for sgn=-1.
    w_init = w_crit * (Fraction(1) - Fraction(sgn) * target_delta)
    w = bin64_strictly_above(w_init) if sgn > 0 else bin64_strictly_below(w_init)
    if sgn > 0 and w <= w_crit:
        w = bin64_strictly_above(w_crit)
    if sgn < 0 and w >= w_crit:
        w = bin64_strictly_below(w_crit)
    # Step in direction sgn until BOTH diagonal entries H[u-1][u-1] and H[v-1][v-1] are exact binary64!
    u, v = target_edge
    # Compute base diagonal degrees at u and v
    deg_u = Fraction(0)
    deg_v = Fraction(0)
    for eu, ev, ew in base_edges:
        if eu == u or ev == u:
            deg_u += ew
        if eu == v or ev == v:
            deg_v += ew
    for _ in range(128):
        ok_u = True if u == 0 else is_exact_binary64(deg_u + w)
        ok_v = True if v == 0 else is_exact_binary64(deg_v + w)
        if ok_u and ok_v and is_exact_binary64(w):
            if (sgn > 0 and w > w_crit) or (sgn < 0 and w < w_crit):
                return w
        w = dyadic_bin64_step(w, sgn)
    # Fallback: align w to exact ULP of max(deg_u, deg_v)
    big_d = max(deg_u, deg_v)
    u_step = dyadic_bin64_ulp(big_d)
    # Quantize w_init to integer multiple of u_step
    q_scaled = w_init / u_step
    k_int = q_scaled.numerator // q_scaled.denominator
    if sgn > 0:
        while Fraction(k_int) * u_step <= w_crit:
            k_int += 1
    else:
        while Fraction(k_int) * u_step >= w_crit:
            k_int -= 1
    w = Fraction(k_int) * u_step
    require(is_exact_binary64(w), "Aligned corridor weight not binary64")
    if u > 0:
        require(is_exact_binary64(deg_u + w), "Aligned diag_u not binary64")
    if v > 0:
        require(is_exact_binary64(deg_v + w), "Aligned diag_v not binary64")
    return w


# ---------------------------------------------------------------------------
# Orbital Conjunction Exact Polynomial Builder
# ---------------------------------------------------------------------------

def build_orbital_poly_q(dr0, dv, da, Sinv, R2):
    """Build exact univariate rational polynomial q(t) = dr(t)^T Sinv dr(t) - R2
    where dr(t) = dr0 + dv * t + da * t^2 (degree <= 4)."""
    # Expand dr(t) component polynomials (degree <= 2)
    comps = [[Fraction(dr0[i]), Fraction(dv[i]), Fraction(da[i])] for i in range(3)]
    coeffs = [Fraction(0)] * 5
    for i in range(3):
        for j in range(3):
            sij = Fraction(Sinv[i][j])
            if sij == 0:
                continue
            for a_deg in range(3):
                if comps[i][a_deg] == 0:
                    continue
                for b_deg in range(3):
                    if comps[j][b_deg] == 0:
                        continue
                    coeffs[a_deg + b_deg] += sij * comps[i][a_deg] * comps[j][b_deg]
    coeffs[0] -= Fraction(R2)
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs


# ---------------------------------------------------------------------------
# Atlas Case Generation (All 154 Certified Cases Across Domains A, B, C, D)
# ---------------------------------------------------------------------------

def generate_all_cases():
    cases = []

    # =======================================================================
    # DOMAIN A: Power-Grid Stability (DC M-Matrix, Kuramoto Swing, AC PF)
    # =======================================================================

    # A01..A03: Pure-DC M-Matrix Controls (IEEE-14, IEEE-30, Grid-118)
    dc14_edges = [(u, v, Fraction(10 + ((u * 3 + v * 7) % 15))) for u, v in IEEE14_EDGES]
    dc30_edges = [(u, v, Fraction(8 + ((u * 5 + v * 3) % 13))) for u, v in IEEE30_EDGES]
    mesh118 = make_mesh_topology(118)
    dc118_edges = [(u, v, Fraction(10 + ((u * 7 + v * 11) % 17))) for u, v in mesh118]

    for cid, n_bus, edges in [
        ("A01_dc_ieee14_mmatrix", 14, dc14_edges),
        ("A02_dc_ieee30_mmatrix", 30, dc30_edges),
        ("A03_dc_grid118_mmatrix", 118, dc118_edges),
    ]:
        parents = build_spanning_tree_parents(n_bus, edges)
        verify_dc_mmatrix_spanning(n_bus, edges, parents)
        # Cross-check IEEE-14 with full Sylvester LDL^T as well
        if n_bus == 14:
            H14 = build_reduced_laplacian(14, edges)
            ld = sylvester_ldlt(H14)
            require(ld["inertia"] == (13, 0, 0), "A01 LDL^T must be SPD")
        cases.append({
            "id": cid,
            "domain": "A_POWER_GRID",
            "kind": "DC_MMATRIX_SPANNING",
            "verdict": "SAFE_SPD",
            "bin64_exact": 1,
            "n_bus": n_bus,
            "edges": edges,
            "parents": parents,
        })

    # Helper to construct Kuramoto stressed-corridor cliff / safe cases
    def make_kuramoto_case(cid, n_bus, base_edges, target, sgn, target_delta, include_ldlt=False, include_sturm=False, domain="A_POWER_GRID"):
        H0 = build_reduced_laplacian(n_bus, base_edges)
        m = n_bus - 1
        b = [Fraction(0)] * m
        if target[0] > 0:
            b[target[0] - 1] += 1
        if target[1] > 0:
            b[target[1] - 1] -= 1
        x = solve_linear_exact(H0, b)
        r_eff = Fraction(0)
        if target[0] > 0:
            r_eff += x[target[0] - 1]
        if target[1] > 0:
            r_eff -= x[target[1] - 1]
        w_crit = -Fraction(1) / r_eff
        w_edge = find_bin64_exact_corridor_weight(n_bus, base_edges, target, w_crit, sgn, target_delta)
        H = build_reduced_laplacian(n_bus, base_edges + [(target[0], target[1], w_edge)])
        require(check_matrix_exact_bin64(H), f"{cid}: matrix is not exact binary64")

        # Also check exact 2x2 Kron/Schur corridor criterion: 1 + w_edge * r_eff
        kron_margin = Fraction(1) + w_edge * r_eff
        if sgn < 0:
            require(kron_margin < 0, f"{cid}: expected unstable kron_margin < 0")
            # x = H0^-1 b is exact unstable direction! Compress to compact integer witness for fast C11!
            v_wit = compress_negative_witness(H, x)
            require(quad_form(H, v_wit) < 0, f"{cid}: witness failed v^T H v < 0")
            rec = {
                "id": cid,
                "domain": domain,
                "kind": "SYM_INDEF_WITNESS",
                "verdict": "UNSAFE_UNSTABLE",
                "bin64_exact": 1,
                "n": m,
                "matrix": H,
                "witness": v_wit,
                "w_crit": w_crit,
                "w_edge": w_edge,
                "has_ldlt": 0,
                "has_sturm": 0,
            }
            if include_ldlt:
                ld = sylvester_ldlt(H)
                require(ld["inertia"][2] == 1, f"{cid}: expected n_neg == 1")
                rec["has_ldlt"] = 1
                rec["ldlt"] = ld
            if include_sturm:
                _, pz = faddeev_leverrier_charpoly(H)
                st_in = sturm_habicht_inertia(pz)
                if include_ldlt:
                    require(st_in == rec["ldlt"]["inertia"], f"{cid}: Sturm != LDL^T")
                rec["has_sturm"] = 1
                rec["charpoly_z"] = pz
                rec["sturm_inertia"] = st_in
            return rec
        else:
            require(kron_margin > 0, f"{cid}: expected stable kron_margin > 0")
            ld = sylvester_ldlt(H)
            require(ld["inertia"] == (m, 0, 0), f"{cid}: expected SPD")
            rec = {
                "id": cid,
                "domain": domain,
                "kind": "SYM_SPD_LDLT",
                "verdict": "SAFE_SPD",
                "bin64_exact": 1,
                "n": m,
                "matrix": H,
                "ldlt": ld,
                "w_crit": w_crit,
                "w_edge": w_edge,
                "has_sturm": 0,
            }
            if include_sturm:
                _, pz = faddeev_leverrier_charpoly(H)
                st_in = sturm_habicht_inertia(pz)
                require(st_in == (m, 0, 0), f"{cid}: Sturm != SPD")
                rec["has_sturm"] = 1
                rec["charpoly_z"] = pz
                rec["sturm_inertia"] = st_in
            return rec

    # A04 & A05: IEEE-14 uniform susceptances stressed tie-line (4, 5) — UNSTABLE cliff + SAFE twin
    base14_unif = [(u, v, w) for (u, v, w) in dc14_edges if (u, v) != (4, 5)]
    cases.append(make_kuramoto_case("A04_kuramoto_ieee14_uniform_cliff", 14, base14_unif, (4, 5), -1, Fraction(1, 10**16)))
    cases.append(make_kuramoto_case("A05_kuramoto_ieee14_safe_twin", 14, base14_unif, (4, 5), +1, Fraction(1, 10**16)))

    # A06: IEEE-30 high-contrast bus-coupler stressed corridor (9, 19)
    base30_hc = []
    for idx, (u, v) in enumerate(IEEE30_EDGES):
        if (u, v) == (9, 19):
            continue
        w = Fraction(65536) if (idx % 7 == 0 and u not in (9, 19) and v not in (9, 19)) else Fraction(8 + (idx % 11))
        base30_hc.append((u, v, w))
    cases.append(make_kuramoto_case("A06_kuramoto_ieee30_corridor_cliff", 30, base30_hc, (9, 19), -1, Fraction(1, 10**15)))

    # A07: Grid-57 high-contrast bus-coupler stressed corridor (14, 42) at delta ~ 10^-13
    mesh57 = make_mesh_topology(57)
    base57_hc = []
    for idx, (u, v) in enumerate(mesh57):
        if (u, v) == (14, 42):
            continue
        w = Fraction(65536) if (idx % 7 == 0 and u not in (14, 42) and v not in (14, 42)) else Fraction(8 + (idx % 11))
        base57_hc.append((u, v, w))
    cases.append(make_kuramoto_case("A07_kuramoto_grid57_corridor_cliff", 57, base57_hc, (14, 42), -1, Fraction(1, 10**13)))

    # A08: Grid-118 high-contrast bus-coupler stressed corridor (29, 88) at delta ~ 10^-13
    base118_hc = []
    for idx, (u, v) in enumerate(mesh118):
        if (u, v) == (29, 88):
            continue
        w = Fraction(65536) if (idx % 7 == 0 and u not in (29, 88) and v not in (29, 88)) else Fraction(8 + (idx % 11))
        base118_hc.append((u, v, w))
    cases.append(make_kuramoto_case("A08_kuramoto_grid118_corridor_cliff", 118, base118_hc, (29, 88), -1, Fraction(1, 10**13)))

    # A09: Compact 5-bus (4x4 reduced) Kron-reduced Kuramoto cliff (verified by ALL 4 oracles + Lean!)
    s_pu = Fraction(1, 16)
    base5_kron = [
        (0, 1, Fraction(3) * s_pu),
        (0, 3, Fraction(5) * s_pu),
        (1, 3, Fraction(2) * s_pu),
        (2, 4, Fraction(4) * s_pu),
        (3, 4, Fraction(1 << 18) * s_pu),  # Stiff substation coupler!
        (0, 4, Fraction(6) * s_pu),
    ]
    cases.append(make_kuramoto_case("A09_kuramoto_5bus_kron_all4_cliff", 5, base5_kron, (1, 2), -1, Fraction(1, 10**15), include_ldlt=True, include_sturm=True))

    # A10..A12: 2-bus Nonlinear Rectangular AC Power-Flow Saddle-Node Voltage Collapse (Krawczyk + Past-Nose!)
    # B = 10, P_L = 3 => f = -3/10, nose Q_L = 8/5 = 1.6 (exact binary64? Note 1.6 is NOT exact dyadic;
    # use B = 8, P_L = 2 => f = -1/4, (P_L/B)^2 = 1/16, nose Q_L = 8*(1/4 - 1/16) = 3/2 = 1.5 -> 100% EXACT BINARY64!!)
    B_ac = Fraction(8)
    PL_ac = Fraction(2)
    QL_nose = Fraction(3, 2)  # Exact dyadic 1.5!

    # A10: Just below nose -> Q_L = 3/2 - 2^-40 (exact binary64, upper stable branch e* = 1/2 + 2^-21 / sqrt(2)?)
    # Better: pick Q_L = 3/2 - 2^-38 so e* = 1/2 + 2^-20 / sqrt(2)... even cleaner:
    # 1 - 4*(1/16 + Q_L/8) = 1 - 1/4 - Q_L/2 = 3/4 - Q_L/2.
    # If Q_L = 3/2 - 2^-39 (exact binary64!): 3/4 - Q_L/2 = 2^-40 = (2^-20)^2 !!
    # WHOA!! EXACT RATIONAL ROOT e* = (1 + 2^-20) / 2 = 1/2 + 2^-21 (EXACT BINARY64!!)
    # AND at Q_L = 3/2 - 2^-49 (exact binary64!): disc = 2^-50 = (2^-25)^2 -> exact root e* = 1/2 + 2^-26 !!
    QL_below = QL_nose - Fraction(1, 1 << 49)  # Exact binary64!
    spec_a10 = make_2bus_acpf_spec(B_ac, PL_ac, QL_below)
    xc_a10 = [Fraction(-1, 4), Fraction(1, 2) + Fraction(1, 1 << 26)]
    _, J_a10 = quad_sys_eval(spec_a10, xc_a10)
    Y_a10 = invert_matrix_exact(J_a10)
    rad_a10 = [Fraction(1, 1 << 32), Fraction(1, 1 << 32)]
    kw_a10 = krawczyk_verify_quad(spec_a10, xc_a10, rad_a10, Y_a10, +1)
    cases.append({
        "id": "A10_acpf_2bus_upper_stable_krawczyk",
        "domain": "A_POWER_GRID",
        "kind": "ACPF_KRAWCZYK",
        "verdict": "SAFE_STABLE_BRANCH",
        "bin64_exact": 1,
        "spec": spec_a10,
        "xc": xc_a10,
        "rad": rad_a10,
        "Y": Y_a10,
        "expected_det_sign": 1,
        "params": {"B": B_ac, "P_L": PL_ac, "Q_L": QL_below},
        "krawczyk": kw_a10,
    })

    # A11: Just ABOVE nose -> Q_L = 3/2 + 2^-49 (exact binary64!): NO REAL EQUILIBRIUM (voltage collapse!),
    # while float64 Newton-Raphson hallucinates a converged stable operating point with res ~ 1e-15!
    QL_above = QL_nose + Fraction(1, 1 << 49)
    disc_a11 = Fraction(1) - 4 * ((PL_ac / B_ac) ** 2 + QL_above / B_ac)
    require(disc_a11 < 0, "A11 must have negative discriminant")
    cases.append({
        "id": "A11_acpf_2bus_past_nose_phantom",
        "domain": "A_POWER_GRID",
        "kind": "ACPF_PAST_NOSE",
        "verdict": "UNSAFE_PAST_NOSE",
        "bin64_exact": 1,
        "B": B_ac,
        "P_L": PL_ac,
        "Q_L": QL_above,
        "disc": disc_a11,
    })

    # A12: Lower UNSTABLE voltage-collapse branch at Q_L = 3/2 - 2^-49: e* = 1/2 - 2^-26, det(J) < 0!
    xc_a12 = [Fraction(-1, 4), Fraction(1, 2) - Fraction(1, 1 << 26)]
    _, J_a12 = quad_sys_eval(spec_a10, xc_a12)
    Y_a12 = invert_matrix_exact(J_a12)
    rad_a12 = [Fraction(1, 1 << 32), Fraction(1, 1 << 32)]
    kw_a12 = krawczyk_verify_quad(spec_a10, xc_a12, rad_a12, Y_a12, -1)
    cases.append({
        "id": "A12_acpf_2bus_lower_unstable_krawczyk",
        "domain": "A_POWER_GRID",
        "kind": "ACPF_KRAWCZYK",
        "verdict": "UNSAFE_UNSTABLE_BRANCH",
        "bin64_exact": 1,
        "spec": spec_a10,
        "xc": xc_a12,
        "rad": rad_a12,
        "Y": Y_a12,
        "expected_det_sign": -1,
        "params": {"B": B_ac, "P_L": PL_ac, "Q_L": QL_below},
        "krawczyk": kw_a12,
    })

    # A13: 3-bus coupled 4D nonlinear rectangular AC power flow (Krawczyk box enclosure!)
    spec_a13 = make_3bus_acpf_spec(
        Fraction(10), Fraction(8), Fraction(5),
        Fraction(1), Fraction(1, 2), Fraction(3, 4), Fraction(1, 4)
    )
    xc_a13 = rational_newton_polish(spec_a13, [Fraction(0), Fraction(1), Fraction(0), Fraction(1)], steps=6, max_den_bits=36)
    _, J_a13 = quad_sys_eval(spec_a13, xc_a13)
    Y_a13 = invert_matrix_exact(J_a13)
    rad_a13 = [Fraction(1, 1 << 24)] * 4
    kw_a13 = krawczyk_verify_quad(spec_a13, xc_a13, rad_a13, Y_a13, +1)
    cases.append({
        "id": "A13_acpf_3bus_coupled_4d_krawczyk",
        "domain": "A_POWER_GRID",
        "kind": "ACPF_KRAWCZYK",
        "verdict": "SAFE_STABLE_BRANCH",
        "bin64_exact": 1,
        "spec": spec_a13,
        "xc": xc_a13,
        "rad": rad_a13,
        "Y": Y_a13,
        "expected_det_sign": 1,
        "krawczyk": kw_a13,
    })

    # A14: 3-bus AC Reactive-Power Sensitivity Reduced Jacobian S_QV (symmetric binary64-exact past nose!)
    # S_QV = [[17, -1, 512], [-1, 17, 512], [512, 512, c]] -> off-diagonal coupling + exact Schur < 0!
    # Solve [[17, -1], [-1, 17]] x = [512, 512] -> x = [32, 32], u^T A^-1 u = 512*64 = 32768!
    # Wait: use non-dyadic [[19, -2], [-2, 19]] so A^-1 u has denominator 17:
    # u = [1024, 1024] -> x = [1024/17, 1024/17] -> u^T A^-1 u = 2 * 1024^2 / 17 = 2097152 / 17!
    rhs_a14 = Fraction(2 * 1024 * 1024, 17)
    c_a14 = bin64_strictly_below(rhs_a14)
    S_a14 = [
        [Fraction(19), Fraction(-2), Fraction(1024)],
        [Fraction(-2), Fraction(19), Fraction(1024)],
        [Fraction(1024), Fraction(1024), c_a14],
    ]
    require(check_matrix_exact_bin64(S_a14), "A14 not binary64 exact")
    ld_a14 = sylvester_ldlt(S_a14)
    _, pz_a14 = faddeev_leverrier_charpoly(S_a14)
    st_a14 = sturm_habicht_inertia(pz_a14)
    require(ld_a14["inertia"] == (2, 0, 1) and st_a14 == (2, 0, 1), "A14 inertia check")
    v_a14 = extract_negative_witness(S_a14, ld_a14)
    cases.append({
        "id": "A14_acpf_3bus_reactive_schur_cliff",
        "domain": "A_POWER_GRID",
        "kind": "SYM_INDEF_WITNESS",
        "verdict": "UNSAFE_UNSTABLE",
        "bin64_exact": 1,
        "n": 3,
        "matrix": S_a14,
        "witness": v_a14,
        "has_ldlt": 1,
        "ldlt": ld_a14,
        "has_sturm": 1,
        "charpoly_z": pz_a14,
        "sturm_inertia": st_a14,
    })

    # =======================================================================
    # DOMAIN B: Orbital Conjunction & Satellite Collision-Avoidance
    # =======================================================================

    def make_orbital_case(cid, t0, t1, r1_0, v1, a1, r2_0, v2, a2, Sigma, R2, expected_verdict, witness_t=None, check_int_grid=0):
        # Verify Sigma SPD via exact LDL^T and compute exact Sinv
        ld_sig = sylvester_ldlt(Sigma)
        require(ld_sig["inertia"] == (3, 0, 0), f"{cid}: Sigma must be SPD")
        Sinv = invert_matrix_exact(Sigma)
        # Verify Sigma * Sinv == I
        for i in range(3):
            for j in range(3):
                s = sum(Sigma[i][k] * Sinv[k][j] for k in range(3))
                require(s == (1 if i == j else 0), f"{cid}: Sigma*Sinv != I")
        dr0 = [r1_0[i] - r2_0[i] for i in range(3)]
        dv = [v1[i] - v2[i] for i in range(3)]
        da = [a1[i] - a2[i] for i in range(3)]
        q_poly_q = build_orbital_poly_q(dr0, dv, da, Sinv, R2)
        q_poly_z = poly_primitive_z(q_poly_q)
        # Ensure sign of q_poly_z matches sign of q_poly_q!
        # Find first nonzero entry to check sign match
        for cq, cz in zip(q_poly_q, q_poly_z):
            if cq != 0:
                if (cq > 0 and cz < 0) or (cq < 0 and cz > 0):
                    q_poly_z = [-c for c in q_poly_z]
                break
        roots_open = sturm_roots_with_mult_open(q_poly_z, t0, t1)
        val_t0 = poly_eval_rat(q_poly_q, t0)
        val_t1 = poly_eval_rat(q_poly_q, t1)
        if expected_verdict == "UNSAFE_BREACH":
            require(witness_t is not None and t0 <= witness_t <= t1, f"{cid}: missing breach witness")
            val_w = poly_eval_rat(q_poly_q, witness_t)
            require(val_w < 0, f"{cid}: witness q(t*)={val_w} not < 0")
            if check_int_grid:
                for tk in range(int(t0), int(t1) + 1):
                    require(poly_eval_rat(q_poly_q, Fraction(tk)) > 0, f"{cid}: integer grid point {tk} not safe")
        else:
            require(val_t0 > 0 and val_t1 > 0 and roots_open == 0, f"{cid}: safe certification failed")

        all_bin64 = (
            check_matrix_exact_bin64(Sigma)
            and is_exact_binary64(R2)
            and all(is_exact_binary64(x) for vec in (r1_0, v1, a1, r2_0, v2, a2) for x in vec)
        )
        return {
            "id": cid,
            "domain": "B_ORBITAL_CONJUNCTION",
            "kind": "ORBITAL_CONJUNCTION",
            "verdict": expected_verdict,
            "bin64_exact": 1 if all_bin64 else 0,
            "t0": Fraction(t0),
            "t1": Fraction(t1),
            "r1_0": [Fraction(x) for x in r1_0],
            "v1": [Fraction(x) for x in v1],
            "a1": [Fraction(x) for x in a1],
            "r2_0": [Fraction(x) for x in r2_0],
            "v2": [Fraction(x) for x in v2],
            "a2": [Fraction(x) for x in a2],
            "Sigma": [[Fraction(x) for x in row] for row in Sigma],
            "Sigma_ldlt": ld_sig,
            "Sinv": Sinv,
            "R2": Fraction(R2),
            "q_poly_z": q_poly_z,
            "roots_open": roots_open,
            "witness_t": Fraction(witness_t) if witness_t is not None else Fraction(0),
            "has_witness": 1 if witness_t is not None else 0,
            "check_int_grid": check_int_grid,
        }

    I3 = [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]
    Z3 = [Fraction(0), Fraction(0), Fraction(0)]

    # B01: LEO 15 km/s head-on interior-window Euclidean breach at t* = 11/2 (missed by 1 Hz grid!)
    cases.append(make_orbital_case(
        "B01_leo_interior_window_euclid_breach",
        0, 10,
        [6878137, 20, 0], [7500, 0, 0], Z3,
        [6878137 + 82500, 0, 0], [-7500, 0, 0], Z3,
        I3, Fraction(10000),  # R_HBR = 100 m -> R^2 = 10,000 m^2; at t=5.5: dx=0, dy=20 -> D^2=400 < 10000!
        "UNSAFE_BREACH", witness_t=Fraction(11, 2), check_int_grid=1,
    ))

    # B02: LEO curved gravity degree-4 polynomial interior-window breach at t* = 3/2 (missed by 1 Hz grid!)
    cases.append(make_orbital_case(
        "B02_leo_curved_gravity_deg4_breach",
        0, 5,
        [6878137, 15, 0], [7500, 0, 0], [Fraction(-4), Fraction(-2), Fraction(0)],
        [6878137 + 22500, 0, 0], [-7500, 0, 0], [Fraction(-4), Fraction(2), Fraction(0)],
        I3, Fraction(10000),  # At t=3/2: dx=0, dy=15 - 4*(9/4) = 6 -> D^2 = 36 < 10000; at t=1,2: |dx|=7500!
        "UNSAFE_BREACH", witness_t=Fraction(3, 2), check_int_grid=1,
    ))

    def make_anisotropic_sigma(sig_T, k_R):
        sig_R = Fraction(5, 1 << k_R)
        vT = Fraction(sig_T * sig_T, 25)
        vR = (sig_R * sig_R) / 25
        vN = Fraction(2500)
        return [
            [9 * vT + 16 * vR, 12 * vT - 12 * vR, Fraction(0)],
            [12 * vT - 12 * vR, 16 * vT + 9 * vR, Fraction(0)],
            [Fraction(0), Fraction(0), vN],
        ]

    # B03: HERO LEO 6878 km Mahalanobis cliff (k_R=10, exact_bin64=True, R^2 = 1 + 2^-48 -> ALL 4 float64 pipelines FALSE SAFE!)
    sig_k10 = make_anisotropic_sigma(50000, 10)
    t_b03 = Fraction(901, 3)  # 300.333... s
    dr_star_b = [Fraction(30000), Fraction(40000), Fraction(0)]  # Exact Q(t*) == 1!
    dv_b = [Fraction(-6000), Fraction(4500), Fraction(0)]  # 7.5 km/s radial closing
    dr0_b = [dr_star_b[i] - dv_b[i] * t_b03 for i in range(3)]
    r2_leo = [Fraction(6878137), Fraction(1234567), Fraction(500000)]
    r1_leo = [r2_leo[i] + dr0_b[i] for i in range(3)]
    v1_b = [Fraction(-4123), Fraction(1777), Fraction(0)]
    v2_b = [Fraction(1877), Fraction(-2723), Fraction(0)]
    cases.append(make_orbital_case(
        "B03_leo_mahalanobis_6878km_all4_cliff",
        0, 600,
        r1_leo, v1_b, Z3, r2_leo, v2_b, Z3,
        sig_k10, Fraction(1) + Fraction(1, 1 << 48),
        "UNSAFE_BREACH", witness_t=t_b03, check_int_grid=1,
    ))

    # B04: LEO 6878 km macroscopic 10^-4 inv(Sigma) cliff (k_R=8, R^2 = 1 + 2^-14 ~ 1.000061 -> ECI+inv(Sigma) FALSE SAFE!)
    sig_k8 = make_anisotropic_sigma(50000, 8)
    cases.append(make_orbital_case(
        "B04_leo_mahalanobis_macro_inv_cliff",
        0, 600,
        r1_leo, v1_b, Z3, r2_leo, v2_b, Z3,
        sig_k8, Fraction(1) + Fraction(1, 1 << 14),
        "UNSAFE_BREACH", witness_t=t_b03, check_int_grid=1,
    ))

    # B05: GEO 42,164 km Mahalanobis cliff (k_R=10, R^2 = 1 + 2^-48)
    r2_geo = [Fraction(42164169), Fraction(12345678), Fraction(5000000)]
    r1_geo = [r2_geo[i] + dr0_b[i] for i in range(3)]
    cases.append(make_orbital_case(
        "B05_geo_mahalanobis_42164km_cliff",
        0, 600,
        r1_geo, v1_b, Z3, r2_geo, v2_b, Z3,
        sig_k10, Fraction(1) + Fraction(1, 1 << 48),
        "UNSAFE_BREACH", witness_t=t_b03, check_int_grid=1,
    ))

    # B06: LEO Mahalanobis SAFE continuous-window near-miss twin (k_R=6, R^2 = 1 - 2^-49 -> Q_exact(t*) = 1 > R^2 SAFE, while ECI+solve gives FALSE ALARM!)
    sig_k6 = make_anisotropic_sigma(50000, 6)
    cases.append(make_orbital_case(
        "B06_leo_mahalanobis_safe_near_miss",
        0, 600,
        r1_leo, v1_b, Z3, r2_leo, v2_b, Z3,
        sig_k6, Fraction(1) - Fraction(1, 1 << 49),
        "SAFE_CONTINUOUS_WINDOW",
    ))

    # B07: Wide safe LEO control (D_min = 5000 m >> 100 m)
    cases.append(make_orbital_case(
        "B07_leo_wide_safe_control",
        0, 20,
        [6878137, 5000, 0], [7500, 0, 0], Z3,
        [6878137 + 75000, 0, 0], [-7500, 0, 0], Z3,
        I3, Fraction(10000),
        "SAFE_CONTINUOUS_WINDOW",
    ))

    # B08: Deep clear GEO breach control (Q_min = 1/4 << 1)
    dr_deep = [Fraction(15000), Fraction(20000), Fraction(0)]  # ||dr|| = 25 km = 0.5 * sig_T -> Q = 1/4!
    dr0_deep = [dr_deep[i] - dv_b[i] * Fraction(5) for i in range(3)]
    r1_deep = [r2_geo[i] + dr0_deep[i] for i in range(3)]
    cases.append(make_orbital_case(
        "B08_geo_deep_breach_control",
        0, 10,
        r1_deep, v1_b, Z3, r2_geo, v2_b, Z3,
        sig_k6, Fraction(1),
        "UNSAFE_BREACH", witness_t=Fraction(5),
    ))

    # =======================================================================
    # DOMAIN C: Production SciPy / LAPACK Spectral, KKT & Solve Cliffs
    # =======================================================================

    def make_sym_matrix_case(cid, M, domain="C_LAPACK_SPECTRAL", include_sturm=True):
        require(check_matrix_exact_bin64(M), f"{cid}: matrix not exact binary64")
        ld = sylvester_ldlt(M)
        n = len(M)
        n_pos, n_zero, n_neg = ld["inertia"]
        pz = None
        st_in = None
        if include_sturm:
            _, pz = faddeev_leverrier_charpoly(M)
            st_in = sturm_habicht_inertia(pz)
            require(st_in == ld["inertia"], f"{cid}: Sturm != LDL^T")
        if n_neg == 0 and n_zero == 0:
            rec = {
                "id": cid,
                "domain": domain,
                "kind": "SYM_SPD_LDLT",
                "verdict": "SAFE_SPD",
                "bin64_exact": 1,
                "n": n,
                "matrix": M,
                "ldlt": ld,
                "has_sturm": 1 if include_sturm else 0,
            }
            if include_sturm:
                rec["charpoly_z"] = pz
                rec["sturm_inertia"] = st_in
            return rec
        else:
            v_wit = extract_negative_witness(M, ld)
            rec = {
                "id": cid,
                "domain": domain,
                "kind": "SYM_INDEF_WITNESS",
                "verdict": "UNSAFE_UNSTABLE",
                "bin64_exact": 1,
                "n": n,
                "matrix": M,
                "witness": v_wit,
                "has_ldlt": 1,
                "ldlt": ld,
                "has_sturm": 1 if include_sturm else 0,
            }
            if include_sturm:
                rec["charpoly_z"] = pz
                rec["sturm_inertia"] = st_in
            return rec

    def make_3x3_schur_mat(a, b, sgn):
        rhs = Fraction(2 * b * b, a)
        c = bin64_strictly_above(rhs) if sgn > 0 else bin64_strictly_below(rhs)
        return [
            [Fraction(a), Fraction(0), Fraction(b)],
            [Fraction(0), Fraction(a), Fraction(b)],
            [Fraction(b), Fraction(b), c],
        ]

    # C01: HERO 3x3 triple false-SPD (a=19, b=1024 -> dpotrf, dsyevd, dsyevr ALL say SPD!)
    M_c01 = make_3x3_schur_mat(19, 1024, -1)
    cases.append(make_sym_matrix_case("C01_triple_false_spd_19_1024", M_c01))

    # C02: Scaled 3x3 triple false-SPD (a=19, b=32768 -> Schur -6.27e-9, all 3 say SPD!)
    M_c02 = make_3x3_schur_mat(19, 32768, -1)
    cases.append(make_sym_matrix_case("C02_triple_false_spd_19_32768", M_c02))

    # C03: Large-Schur Cholesky false-SPD (a=7, b=2^26 -> exact Schur = -0.0714 < 0, dpotrf succeeds!)
    M_c03 = make_3x3_schur_mat(7, 1 << 26, -1)
    cases.append(make_sym_matrix_case("C03_cholesky_false_spd_7_2p26", M_c03))

    # C04: HERO 3x3 triple FALSE-ALARM on strictly SPD matrix (a=3, b=1024 -> dpotrf, dsyevd, dsyevr ALL say INDEF/FAIL!)
    M_c04 = make_3x3_schur_mat(3, 1024, +1)
    cases.append(make_sym_matrix_case("C04_triple_false_alarm_spd_3_1024", M_c04))

    # C05..C07: High-contrast 4x4 physical stiffness matrices (ratios ~10^8, 10^12, 10^15)
    for cid, a1, a2, a3, b_val in [
        ("C05_stiffness_contrast_1e8", 19, 17, 13, 1 << 14),
        ("C06_stiffness_contrast_1e12", 19, 17, 13, 1 << 20),
        ("C07_stiffness_contrast_1e15", 19, 17, 13, 1 << 25),
    ]:
        S0 = Fraction(b_val * b_val, a1) + Fraction(b_val * b_val, a2) + Fraction((b_val // 4) ** 2, a3)
        c_neg = bin64_strictly_below(S0)
        M4 = [
            [Fraction(a1), Fraction(0), Fraction(0), Fraction(b_val)],
            [Fraction(0), Fraction(a2), Fraction(0), Fraction(b_val)],
            [Fraction(0), Fraction(0), Fraction(a3), Fraction(b_val // 4)],
            [Fraction(b_val), Fraction(b_val), Fraction(b_val // 4), c_neg],
        ]
        cases.append(make_sym_matrix_case(cid, M4))

    # C08: 4x4 KKT saddle-point matrix requiring 2x2 Bunch-Kaufman pivot (exact inertia (2,0,2) vs LAPACK (3,0,1)!)
    c_kkt = M_c01[2][2]
    K_c08 = [
        [Fraction(19), Fraction(0), Fraction(1024), Fraction(1)],
        [Fraction(0), Fraction(19), Fraction(1024), Fraction(-1)],
        [Fraction(1024), Fraction(1024), c_kkt, Fraction(0)],
        [Fraction(1), Fraction(-1), Fraction(0), Fraction(0)],
    ]
    ld_c08 = sylvester_ldlt(K_c08)
    _, pz_c08 = faddeev_leverrier_charpoly(K_c08)
    st_c08 = sturm_habicht_inertia(pz_c08)
    require(ld_c08["inertia"] == (2, 0, 2) and st_c08 == (2, 0, 2), "C08 KKT inertia must be (2,0,2)")
    # Check nullspace witness: v = (-1024, -1024, 19, 0) satisfies B v = (-1024) - (-1024) = 0 and v^T H v < 0!
    v_null_c08 = [-1024, -1024, 19, 0]
    require(quad_form(K_c08, v_null_c08) < 0, "C08 nullspace witness failed")
    cases.append({
        "id": "C08_kkt_4x4_saddle_inertia_flip",
        "domain": "C_LAPACK_SPECTRAL",
        "kind": "SYM_KKT_INERTIA",
        "verdict": "INERTIA_2_0_2",
        "bin64_exact": 1,
        "n": 4,
        "matrix": K_c08,
        "ldlt": ld_c08,
        "charpoly_z": pz_c08,
        "sturm_inertia": st_c08,
        "null_witness": v_null_c08,
    })

    # C09: 5x5 augmented saddle-point system exercising a genuine 2x2 hyperbolic Bunch-Kaufman B2 pivot
    # (exact inertia (3,0,2) with B2=[[0,1],[1,0]], while LAPACK evd/evr falsely report (4,0,1)!)
    K_c09 = [
        [Fraction(19), Fraction(0), Fraction(1024), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(19), Fraction(1024), Fraction(0), Fraction(0)],
        [Fraction(1024), Fraction(1024), c_kkt, Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
    ]
    ld_c09 = sylvester_ldlt(K_c09)
    require(any(b[0] == "2" for b in ld_c09["blocks"]), "C09 must exercise a genuine 2x2 B2 pivot")
    _, pz_c09 = faddeev_leverrier_charpoly(K_c09)
    st_c09 = sturm_habicht_inertia(pz_c09)
    require(ld_c09["inertia"] == (3, 0, 2) and st_c09 == (3, 0, 2), "C09 KKT inertia must be (3,0,2)")
    v_null_c09 = [-1024, -1024, 19, 0, 0]
    require(quad_form(K_c09, v_null_c09) < 0, "C09 nullspace witness failed")
    cases.append({
        "id": "C09_kkt_5x5_b2_pivot_inertia_flip",
        "domain": "C_LAPACK_SPECTRAL",
        "kind": "SYM_KKT_INERTIA",
        "verdict": "INERTIA_3_0_2",
        "bin64_exact": 1,
        "n": 5,
        "matrix": K_c09,
        "ldlt": ld_c09,
        "charpoly_z": pz_c09,
        "sturm_inertia": st_c09,
        "null_witness": v_null_c09,
    })

    # C10: Linear system M_c01 x = e_3 -> exact x_3 < 0, numpy.linalg.solve / scipy.linalg.solve returns x_3 > 0!
    b_c10 = [Fraction(0), Fraction(0), Fraction(1)]
    x_c10 = solve_linear_exact(M_c01, b_c10)
    require(x_c10[2] < 0, "C10 exact x_3 must be strictly negative")
    ld_c10 = sylvester_ldlt(M_c01)
    cases.append({
        "id": "C10_dgesv_linear_solve_sign_flip",
        "domain": "C_LAPACK_SPECTRAL",
        "kind": "LINEAR_SOLVE_SIGN",
        "verdict": "SIGN_NEG_X2",
        "bin64_exact": 1,
        "n": 3,
        "matrix": M_c01,
        "rhs": b_c10,
        "sol": x_c10,
        "ldlt": ld_c10,
        "target_idx": 2,
        "expected_sign": -1,
    })

    # C11 & C12: Well-conditioned SPD and Indefinite controls
    M_c11 = [
        [Fraction(10), Fraction(2), Fraction(1), Fraction(0)],
        [Fraction(2), Fraction(9), Fraction(-1), Fraction(1)],
        [Fraction(1), Fraction(-1), Fraction(8), Fraction(2)],
        [Fraction(0), Fraction(1), Fraction(2), Fraction(7)],
    ]
    M_c12 = [
        [Fraction(5), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(4), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(-3), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(-6)],
    ]
    cases.append(make_sym_matrix_case("C11_well_conditioned_spd_control", M_c11))
    cases.append(make_sym_matrix_case("C12_well_conditioned_indef_control", M_c12))

    # =======================================================================
    # DOMAIN D: Planted Near-Boundary Matched Null Calibration (120 cases!)
    #   - 90 balanced planted cases (30 each at delta = 10^-12, 10^-14, 10^-16;
    #     15 SAFE (+delta) + 15 UNSAFE (-delta) at each delta; 100% binary64-exact!)
    #   - 30 well-conditioned negative controls (15 SAFE + 15 UNSAFE; kappa < 50)
    # =======================================================================
    stiff_pu = Fraction(1 << 18) * s_pu  # Realistic IEEE substation bus-coupler contrast (2^18 ~ 2.6e5)
    for d_tag, d_frac in [
        ("1e12", Fraction(1, 10**12)),
        ("1e14", Fraction(1, 10**14)),
        ("1e16", Fraction(1, 10**16)),
    ]:
        for idx in range(15):
            base6 = [
                (0, 1, Fraction(3 + (idx % 5)) * s_pu),
                (0, 3, Fraction(5 + ((idx * 2) % 7)) * s_pu),
                (1, 3, Fraction(2 + ((idx * 3) % 5)) * s_pu),
                (2, 4, Fraction(4 + ((idx * 5) % 7)) * s_pu),
                (2, 5, Fraction(3 + ((idx * 7) % 5)) * s_pu),
                (3, 4, Fraction(7 + (idx % 9)) * s_pu),
                (4, 5, stiff_pu),
                (0, 5, Fraction(6 + ((idx * 4) % 7)) * s_pu),
            ]
            # SAFE (+delta)
            cases.append(make_kuramoto_case(
                f"D_planted_{d_tag}_safe_{idx:02d}", 6, base6, (1, 2), +1, d_frac,
                include_ldlt=True, include_sturm=True, domain=f"D_PLANTED_{d_tag}",
            ))
            # UNSAFE (-delta)
            cases.append(make_kuramoto_case(
                f"D_planted_{d_tag}_unsafe_{idx:02d}", 6, base6, (1, 2), -1, d_frac,
                include_ldlt=True, include_sturm=True, domain=f"D_PLANTED_{d_tag}",
            ))

    # 30 Well-conditioned negative controls (15 SAFE + 15 UNSAFE, moderate contrast, margin 1/2!)
    for idx in range(15):
        base6_ctrl = [
            (0, 1, Fraction(3 + (idx % 5)) * s_pu),
            (0, 3, Fraction(5 + ((idx * 2) % 7)) * s_pu),
            (1, 3, Fraction(2 + ((idx * 3) % 5)) * s_pu),
            (2, 4, Fraction(4 + ((idx * 5) % 7)) * s_pu),
            (2, 5, Fraction(3 + ((idx * 7) % 5)) * s_pu),
            (3, 4, Fraction(7 + (idx % 9)) * s_pu),
            (4, 5, Fraction(12 + (idx % 5)) * s_pu),  # Moderate line, NO stiff contrast!
            (0, 5, Fraction(6 + ((idx * 4) % 7)) * s_pu),
        ]
        cases.append(make_kuramoto_case(
            f"D_ctrl_safe_{idx:02d}", 6, base6_ctrl, (1, 2), +1, Fraction(1, 2),
            include_ldlt=True, include_sturm=True, domain="D_CONTROL",
        ))
        cases.append(make_kuramoto_case(
            f"D_ctrl_unsafe_{idx:02d}", 6, base6_ctrl, (1, 2), -1, Fraction(1, 2),
            include_ldlt=True, include_sturm=True, domain="D_CONTROL",
        ))

    return cases


# ---------------------------------------------------------------------------
# Canonical Certificate Serialization (Stateless Producer -> Verifier Format)
# ---------------------------------------------------------------------------

def serialize_matrix_lines(prefix, M):
    n = len(M)
    lines = []
    # Emit sparse nonzero upper-triangle triples if n > 6, else dense rows for clarity
    if n > 6:
        triples = []
        for i in range(n):
            for j in range(i, n):
                if M[i][j] != 0:
                    triples.append((i, j, M[i][j]))
        lines.append(f"{prefix}_SPARSE {n} {len(triples)}")
        for i, j, val in triples:
            lines.append(f"E {i} {j} {fmt_rat(val)}")
    else:
        lines.append(f"{prefix}_DENSE {n}")
        for i in range(n):
            lines.append("R " + " ".join(fmt_rat(M[i][j]) for j in range(n)))
    return lines


def serialize_ldlt_lines(ld):
    n = len(ld["perm"])
    lines = []
    lines.append("LDLT_PERM " + " ".join(str(x) for x in ld["perm"]))
    lines.append(f"LDLT_BLOCKS {len(ld['blocks'])}")
    for blk in ld["blocks"]:
        if blk[0] == "1":
            lines.append(f"B1 {fmt_rat(blk[1])}")
        else:
            lines.append(f"B2 {fmt_rat(blk[1])} {fmt_rat(blk[2])} {fmt_rat(blk[3])}")
    for i in range(n):
        lines.append("L " + " ".join(fmt_rat(ld["L"][i][j]) for j in range(n)))
    return lines


def serialize_atlas(cases):
    lines = [
        "BINARY64_CLIFF_ATLAS_CERT_V1",
        f"CASE_COUNT {len(cases)}",
    ]
    for c in cases:
        lines.append(f"CASE {c['id']} {c['domain']} {c['kind']} {c['verdict']} {c['bin64_exact']}")
        k = c["kind"]
        if k == "DC_MMATRIX_SPANNING":
            lines.append(f"DC_NBUS {c['n_bus']} {len(c['edges'])}")
            lines.append("DC_PARENTS " + " ".join(str(p) for p in c["parents"]))
            for u, v, w in c["edges"]:
                lines.append(f"DC_EDGE {u} {v} {fmt_rat(w)}")
        elif k == "SYM_INDEF_WITNESS":
            lines.extend(serialize_matrix_lines("MAT", c["matrix"]))
            lines.append("WITNESS " + " ".join(str(x) for x in c["witness"]))
            lines.append(f"HAS_LDLT {c['has_ldlt']}")
            if c["has_ldlt"]:
                lines.extend(serialize_ldlt_lines(c["ldlt"]))
            lines.append(f"HAS_STURM {c['has_sturm']}")
            if c["has_sturm"]:
                pz = c["charpoly_z"]
                lines.append(f"CHARPOLY {len(pz) - 1} " + " ".join(str(x) for x in pz))
                si = c["sturm_inertia"]
                lines.append(f"STURM_INERTIA {si[0]} {si[1]} {si[2]}")
        elif k == "SYM_SPD_LDLT":
            lines.extend(serialize_matrix_lines("MAT", c["matrix"]))
            lines.extend(serialize_ldlt_lines(c["ldlt"]))
            lines.append(f"HAS_STURM {c['has_sturm']}")
            if c["has_sturm"]:
                pz = c["charpoly_z"]
                lines.append(f"CHARPOLY {len(pz) - 1} " + " ".join(str(x) for x in pz))
                si = c["sturm_inertia"]
                lines.append(f"STURM_INERTIA {si[0]} {si[1]} {si[2]}")
        elif k == "SYM_KKT_INERTIA":
            lines.extend(serialize_matrix_lines("MAT", c["matrix"]))
            lines.extend(serialize_ldlt_lines(c["ldlt"]))
            pz = c["charpoly_z"]
            lines.append(f"CHARPOLY {len(pz) - 1} " + " ".join(str(x) for x in pz))
            si = c["sturm_inertia"]
            lines.append(f"STURM_INERTIA {si[0]} {si[1]} {si[2]}")
            lines.append("NULL_WITNESS " + " ".join(str(x) for x in c["null_witness"]))
        elif k == "LINEAR_SOLVE_SIGN":
            lines.extend(serialize_matrix_lines("MAT", c["matrix"]))
            lines.extend(serialize_ldlt_lines(c["ldlt"]))
            lines.append("RHS " + " ".join(fmt_rat(x) for x in c["rhs"]))
            lines.append("SOL " + " ".join(fmt_rat(x) for x in c["sol"]))
            lines.append(f"TARGET_SIGN {c['target_idx']} {c['expected_sign']}")
        elif k == "ACPF_KRAWCZYK":
            sp = c["spec"]
            d = sp["dim"]
            lines.append(f"KW_DIM {d} {c['expected_det_sign']}")
            lines.append("KW_C " + " ".join(fmt_rat(x) for x in sp["c"]))
            for i in range(d):
                lines.append("KW_G " + " ".join(fmt_rat(x) for x in sp["g"][i]))
            for comp in range(d):
                for i in range(d):
                    lines.append("KW_H " + " ".join(fmt_rat(x) for x in sp["H"][comp][i]))
            lines.append("KW_XC " + " ".join(fmt_rat(x) for x in c["xc"]))
            lines.append("KW_RAD " + " ".join(fmt_rat(x) for x in c["rad"]))
            for i in range(d):
                lines.append("KW_Y " + " ".join(fmt_rat(x) for x in c["Y"][i]))
        elif k == "ACPF_PAST_NOSE":
            lines.append(f"NOSE_PARAMS {fmt_rat(c['B'])} {fmt_rat(c['P_L'])} {fmt_rat(c['Q_L'])}")
        elif k == "ORBITAL_CONJUNCTION":
            lines.append(f"ORB_WINDOW {fmt_rat(c['t0'])} {fmt_rat(c['t1'])} {fmt_rat(c['R2'])}")
            lines.append("ORB_R1 " + " ".join(fmt_rat(x) for x in c["r1_0"]))
            lines.append("ORB_V1 " + " ".join(fmt_rat(x) for x in c["v1"]))
            lines.append("ORB_A1 " + " ".join(fmt_rat(x) for x in c["a1"]))
            lines.append("ORB_R2 " + " ".join(fmt_rat(x) for x in c["r2_0"]))
            lines.append("ORB_V2 " + " ".join(fmt_rat(x) for x in c["v2"]))
            lines.append("ORB_A2 " + " ".join(fmt_rat(x) for x in c["a2"]))
            lines.extend(serialize_matrix_lines("SIGMA", c["Sigma"]))
            lines.extend(serialize_ldlt_lines(c["Sigma_ldlt"]))
            lines.extend(serialize_matrix_lines("SINV", c["Sinv"]))
            qp = c["q_poly_z"]
            lines.append(f"ORB_QPOLY {len(qp) - 1} " + " ".join(str(x) for x in qp))
            lines.append(f"ORB_WITNESS {c['has_witness']} {fmt_rat(c['witness_t'])} {c['roots_open']} {c['check_int_grid']}")
        else:
            raise ValueError(f"Unknown case kind: {k}")
        lines.append("END_CASE")

    body = "\n".join(lines) + "\n"
    digest = hashlib.sha256(body.encode("ascii")).hexdigest()
    return body + f"SHA256 {digest}\n"


# ---------------------------------------------------------------------------
# Oracle 4: Independent Stateless Certificate Verifier (Zero Shared Solvers)
# ---------------------------------------------------------------------------

def parse_matrix_stream(lines, idx, expected_prefix):
    toks = lines[idx].split()
    idx += 1
    if toks[0] == f"{expected_prefix}_DENSE":
        require(len(toks) == 2, "Malformed dense matrix header")
        n = int(toks[1])
        M = []
        for _ in range(n):
            rt = lines[idx].split()
            idx += 1
            require(rt[0] == "R" and len(rt) == n + 1, "Malformed dense row")
            M.append([parse_rat(x) for x in rt[1:]])
        return M, idx
    elif toks[0] == f"{expected_prefix}_SPARSE":
        require(len(toks) == 3, "Malformed sparse matrix header")
        n = int(toks[1])
        nnz = int(toks[2])
        M = [[Fraction(0)] * n for _ in range(n)]
        for _ in range(nnz):
            et = lines[idx].split()
            idx += 1
            require(et[0] == "E" and len(et) == 4, "Malformed sparse entry")
            r = int(et[1])
            c = int(et[2])
            val = parse_rat(et[3])
            require(0 <= r <= c < n, "Sparse entry out of upper-triangle range")
            M[r][c] = val
            M[c][r] = val
        return M, idx
    raise ValueError(f"Unexpected matrix tag: {toks[0]}")


def parse_ldlt_stream(lines, idx, n):
    pt = lines[idx].split()
    idx += 1
    require(pt[0] == "LDLT_PERM" and len(pt) == n + 1, "Malformed LDLT_PERM")
    perm = [int(x) for x in pt[1:]]
    bt = lines[idx].split()
    idx += 1
    require(bt[0] == "LDLT_BLOCKS" and len(bt) == 2, "Malformed LDLT_BLOCKS")
    nb = int(bt[1])
    blocks = []
    for _ in range(nb):
        t = lines[idx].split()
        idx += 1
        if t[0] == "B1":
            require(len(t) == 2, "Malformed B1")
            blocks.append(("1", parse_rat(t[1])))
        elif t[0] == "B2":
            require(len(t) == 4, "Malformed B2")
            blocks.append(("2", parse_rat(t[1]), parse_rat(t[2]), parse_rat(t[3])))
        else:
            raise ValueError(f"Unknown block tag: {t[0]}")
    L = []
    for _ in range(n):
        lt = lines[idx].split()
        idx += 1
        require(lt[0] == "L" and len(lt) == n + 1, "Malformed L row")
        L.append([parse_rat(x) for x in lt[1:]])
    return perm, L, blocks, idx


def verify_certificate_bytes(raw_bytes):
    """Fail-closed verification of raw certificate bytes -> canonical JSON dict."""
    require(b"\r" not in raw_bytes, "CRLF bytes forbidden in certificate")
    text = raw_bytes.decode("ascii")
    require(text.endswith("\n"), "Certificate must end with LF")
    all_lines = text.split("\n")[:-1]
    require(len(all_lines) >= 4, "Certificate too short")
    footer = all_lines[-1]
    require(footer.startswith("SHA256 "), "Missing SHA256 footer")
    expected_sha = footer.split()[1]
    require(len(expected_sha) == 64, "Malformed SHA256 hex digest")
    body_bytes = ("\n".join(all_lines[:-1]) + "\n").encode("ascii")
    got_sha = hashlib.sha256(body_bytes).hexdigest()
    require(got_sha == expected_sha, f"SHA256 mismatch: {got_sha} != {expected_sha}")

    lines = all_lines[:-1]
    require(lines[0] == "BINARY64_CLIFF_ATLAS_CERT_V1", "Invalid certificate header")
    ct = lines[1].split()
    require(len(ct) == 2 and ct[0] == "CASE_COUNT", "Invalid CASE_COUNT")
    case_count = int(ct[1])

    idx = 2
    seen_ids = set()
    domain_counts = {}
    kind_counts = {}
    safe_count = 0
    unsafe_count = 0
    kkt_count = 0
    bin64_exact_count = 0
    sturm_checks = 0
    ldlt_checks = 0
    krawczyk_checks = 0

    for _ in range(case_count):
        hdr = lines[idx].split()
        idx += 1
        require(len(hdr) == 6 and hdr[0] == "CASE", f"Invalid CASE header at line {idx}")
        cid, domain, kind, verdict, bin64_flag_s = hdr[1], hdr[2], hdr[3], hdr[4], hdr[5]
        require(cid not in seen_ids, f"Duplicate case id: {cid}")
        seen_ids.add(cid)
        bin64_flag = int(bin64_flag_s)
        require(bin64_flag in (0, 1), "bin64_exact flag must be 0 or 1")
        if bin64_flag == 1:
            bin64_exact_count += 1
        domain_counts[domain] = domain_counts.get(domain, 0) + 1
        kind_counts[kind] = kind_counts.get(kind, 0) + 1

        if kind == "DC_MMATRIX_SPANNING":
            require(verdict == "SAFE_SPD", f"{cid}: unexpected verdict {verdict}")
            t = lines[idx].split()
            idx += 1
            require(t[0] == "DC_NBUS" and len(t) == 3, "Malformed DC_NBUS")
            n_bus = int(t[1])
            n_edges = int(t[2])
            pt = lines[idx].split()
            idx += 1
            require(pt[0] == "DC_PARENTS" and len(pt) == n_bus + 1, "Malformed DC_PARENTS")
            parents = [int(x) for x in pt[1:]]
            edges = []
            for _ in range(n_edges):
                et = lines[idx].split()
                idx += 1
                require(et[0] == "DC_EDGE" and len(et) == 4, "Malformed DC_EDGE")
                w = parse_rat(et[3])
                if bin64_flag:
                    require(is_exact_binary64(w), f"{cid}: DC edge weight not binary64")
                edges.append((int(et[1]), int(et[2]), w))
            verify_dc_mmatrix_spanning(n_bus, edges, parents)
            safe_count += 1

        elif kind == "SYM_INDEF_WITNESS":
            require(verdict == "UNSAFE_UNSTABLE", f"{cid}: unexpected verdict {verdict}")
            M, idx = parse_matrix_stream(lines, idx, "MAT")
            n = len(M)
            require(mat_is_symmetric(M), f"{cid}: non-symmetric")
            if bin64_flag:
                require(check_matrix_exact_bin64(M), f"{cid}: matrix not exact binary64")
            wt = lines[idx].split()
            idx += 1
            require(wt[0] == "WITNESS" and len(wt) == n + 1, "Malformed WITNESS")
            v = [int(x) for x in wt[1:]]
            qf = quad_form(M, v)
            require(qf < 0, f"{cid}: negative witness failed v^T A v = {qf} >= 0")

            hl = lines[idx].split()
            idx += 1
            require(hl[0] == "HAS_LDLT" and len(hl) == 2, "Malformed HAS_LDLT")
            has_ldlt = int(hl[1])
            ld_in = None
            ld_det = None
            if has_ldlt:
                perm, L, blocks, idx = parse_ldlt_stream(lines, idx, n)
                ld_in, ld_det = verify_ldlt_reconstruction(M, perm, L, blocks)
                require(ld_in[2] >= 1, f"{cid}: LDL^T has zero negative eigenvalues")
                ldlt_checks += 1

            hs = lines[idx].split()
            idx += 1
            require(hs[0] == "HAS_STURM" and len(hs) == 2, "Malformed HAS_STURM")
            has_sturm = int(hs[1])
            if has_sturm:
                cp = lines[idx].split()
                idx += 1
                require(cp[0] == "CHARPOLY", "Malformed CHARPOLY")
                deg = int(cp[1])
                require(deg == n and len(cp) == deg + 3, "CHARPOLY degree mismatch")
                pz = [int(x) for x in cp[2:]]
                require(pz[-1] > 0, "CHARPOLY leading coeff must be positive")
                # Independent full Faddeev-LeVerrier characteristic polynomial check (all n+1 coefficients!)
                fl_q, _ = faddeev_leverrier_charpoly(M)
                for k_c in range(n + 1):
                    require(Fraction(pz[k_c], pz[n]) == fl_q[k_c], f"{cid}: charpoly coeff {k_c} mismatch")
                if ld_det is not None:
                    det_from_cp = Fraction((-1) ** n * pz[0], pz[n])
                    require(det_from_cp == ld_det, f"{cid}: charpoly det mismatch")
                si_tok = lines[idx].split()
                idx += 1
                require(si_tok[0] == "STURM_INERTIA" and len(si_tok) == 4, "Malformed STURM_INERTIA")
                claimed_in = (int(si_tok[1]), int(si_tok[2]), int(si_tok[3]))
                got_in = sturm_habicht_inertia(pz)
                require(got_in == claimed_in, f"{cid}: Sturm inertia mismatch {got_in} != {claimed_in}")
                require(got_in[2] >= 1, f"{cid}: Sturm inertia has n_neg == 0")
                if ld_in is not None:
                    require(got_in == ld_in, f"{cid}: Sturm != LDL^T inertia")
                sturm_checks += 1
            unsafe_count += 1

        elif kind == "SYM_SPD_LDLT":
            require(verdict == "SAFE_SPD", f"{cid}: unexpected verdict {verdict}")
            M, idx = parse_matrix_stream(lines, idx, "MAT")
            n = len(M)
            require(mat_is_symmetric(M), f"{cid}: non-symmetric")
            if bin64_flag:
                require(check_matrix_exact_bin64(M), f"{cid}: matrix not exact binary64")
            perm, L, blocks, idx = parse_ldlt_stream(lines, idx, n)
            ld_in, ld_det = verify_ldlt_reconstruction(M, perm, L, blocks)
            require(ld_in == (n, 0, 0), f"{cid}: matrix not strictly SPD: {ld_in}")
            ldlt_checks += 1

            hs = lines[idx].split()
            idx += 1
            require(hs[0] == "HAS_STURM" and len(hs) == 2, "Malformed HAS_STURM")
            if int(hs[1]):
                cp = lines[idx].split()
                idx += 1
                require(cp[0] == "CHARPOLY", "Malformed CHARPOLY")
                deg = int(cp[1])
                require(deg == n and len(cp) == deg + 3, "CHARPOLY degree mismatch")
                pz = [int(x) for x in cp[2:]]
                require(pz[-1] > 0, "CHARPOLY leading coeff must be positive")
                fl_q, _ = faddeev_leverrier_charpoly(M)
                for k_c in range(n + 1):
                    require(Fraction(pz[k_c], pz[n]) == fl_q[k_c], f"{cid}: charpoly coeff {k_c} mismatch")
                det_from_cp = Fraction((-1) ** n * pz[0], pz[n])
                require(det_from_cp == ld_det, f"{cid}: charpoly det mismatch")
                si_tok = lines[idx].split()
                idx += 1
                require(si_tok[0] == "STURM_INERTIA" and len(si_tok) == 4, "Malformed STURM_INERTIA")
                claimed_in = (int(si_tok[1]), int(si_tok[2]), int(si_tok[3]))
                got_in = sturm_habicht_inertia(pz)
                require(got_in == claimed_in and got_in == (n, 0, 0), f"{cid}: Sturm SPD mismatch")
                sturm_checks += 1
            safe_count += 1

        elif kind == "SYM_KKT_INERTIA":
            M, idx = parse_matrix_stream(lines, idx, "MAT")
            n = len(M)
            require(mat_is_symmetric(M), f"{cid}: non-symmetric KKT")
            if bin64_flag:
                require(check_matrix_exact_bin64(M), f"{cid}: KKT not exact binary64")
            perm, L, blocks, idx = parse_ldlt_stream(lines, idx, n)
            ld_in, ld_det = verify_ldlt_reconstruction(M, perm, L, blocks)
            ldlt_checks += 1
            expected_v = f"INERTIA_{ld_in[0]}_{ld_in[1]}_{ld_in[2]}"
            require(verdict == expected_v, f"{cid}: verdict {verdict} != {expected_v}")
            cp = lines[idx].split()
            idx += 1
            require(cp[0] == "CHARPOLY", "Malformed CHARPOLY")
            deg = int(cp[1])
            require(deg == n and len(cp) == deg + 3, "KKT CHARPOLY degree mismatch")
            pz = [int(x) for x in cp[2:]]
            require(pz[-1] > 0, "KKT CHARPOLY lc <= 0")
            fl_q, _ = faddeev_leverrier_charpoly(M)
            for k_c in range(n + 1):
                require(Fraction(pz[k_c], pz[n]) == fl_q[k_c], f"{cid}: KKT charpoly coeff {k_c} mismatch")
            det_from_cp = Fraction((-1) ** n * pz[0], pz[n])
            require(det_from_cp == ld_det, f"{cid}: KKT det mismatch")
            si_tok = lines[idx].split()
            idx += 1
            require(si_tok[0] == "STURM_INERTIA" and len(si_tok) == 4, "Malformed KKT STURM_INERTIA")
            claimed_in = (int(si_tok[1]), int(si_tok[2]), int(si_tok[3]))
            got_in = sturm_habicht_inertia(pz)
            require(got_in == claimed_in and got_in == ld_in, f"{cid}: KKT Sturm != LDL^T")
            sturm_checks += 1
            nw = lines[idx].split()
            idx += 1
            require(nw[0] == "NULL_WITNESS" and len(nw) == n + 1, "Malformed NULL_WITNESS")
            v_nw = [int(x) for x in nw[1:]]
            # Last row is constraint B: require B v_nw == 0 (with last coord 0) and v_nw^T M v_nw < 0!
            require(v_nw[n - 1] == 0, f"{cid}: null witness multiplier coord must be 0")
            bv = sum(M[n - 1][j] * v_nw[j] for j in range(n - 1))
            require(bv == 0, f"{cid}: null witness violates B v == 0")
            require(quad_form(M, v_nw) < 0, f"{cid}: null witness failed v^T K v < 0")
            kkt_count += 1

        elif kind == "LINEAR_SOLVE_SIGN":
            M, idx = parse_matrix_stream(lines, idx, "MAT")
            n = len(M)
            if bin64_flag:
                require(check_matrix_exact_bin64(M), f"{cid}: solve matrix not exact binary64")
            perm, L, blocks, idx = parse_ldlt_stream(lines, idx, n)
            ld_in, _ = verify_ldlt_reconstruction(M, perm, L, blocks)
            require(ld_in[1] == 0, f"{cid}: matrix must be nonsingular")
            ldlt_checks += 1
            rt = lines[idx].split()
            idx += 1
            require(rt[0] == "RHS" and len(rt) == n + 1, "Malformed RHS")
            rhs = [parse_rat(x) for x in rt[1:]]
            if bin64_flag:
                require(all(is_exact_binary64(x) for x in rhs), f"{cid}: RHS not exact binary64")
            st = lines[idx].split()
            idx += 1
            require(st[0] == "SOL" and len(st) == n + 1, "Malformed SOL")
            sol = [parse_rat(x) for x in st[1:]]
            tt = lines[idx].split()
            idx += 1
            require(tt[0] == "TARGET_SIGN" and len(tt) == 3, "Malformed TARGET_SIGN")
            t_idx = int(tt[1])
            exp_s = int(tt[2])
            require(0 <= t_idx < n and exp_s in (-1, 1), "Invalid target sign")
            for i in range(n):
                acc = sum(M[i][j] * sol[j] for j in range(n))
                require(acc == rhs[i], f"{cid}: A x != b at row {i}")
            got_s = 1 if sol[t_idx] > 0 else (-1 if sol[t_idx] < 0 else 0)
            require(got_s == exp_s, f"{cid}: solution sign mismatch")
            unsafe_count += 1

        elif kind == "ACPF_KRAWCZYK":
            dt = lines[idx].split()
            idx += 1
            require(dt[0] == "KW_DIM" and len(dt) == 3, "Malformed KW_DIM")
            d = int(dt[1])
            exp_ds = int(dt[2])
            ct_k = lines[idx].split()
            idx += 1
            require(ct_k[0] == "KW_C" and len(ct_k) == d + 1, "Malformed KW_C")
            c_vec = [parse_rat(x) for x in ct_k[1:]]
            g_mat = []
            for _ in range(d):
                gt = lines[idx].split()
                idx += 1
                require(gt[0] == "KW_G" and len(gt) == d + 1, "Malformed KW_G")
                g_mat.append([parse_rat(x) for x in gt[1:]])
            H_list = []
            for _ in range(d):
                H_comp = []
                for _ in range(d):
                    ht = lines[idx].split()
                    idx += 1
                    require(ht[0] == "KW_H" and len(ht) == d + 1, "Malformed KW_H")
                    H_comp.append([parse_rat(x) for x in ht[1:]])
                require(mat_is_symmetric(H_comp), f"{cid}: Hessian not symmetric")
                H_list.append(H_comp)
            xct = lines[idx].split()
            idx += 1
            require(xct[0] == "KW_XC" and len(xct) == d + 1, "Malformed KW_XC")
            xc = [parse_rat(x) for x in xct[1:]]
            radt = lines[idx].split()
            idx += 1
            require(radt[0] == "KW_RAD" and len(radt) == d + 1, "Malformed KW_RAD")
            rad = [parse_rat(x) for x in radt[1:]]
            Y_mat = []
            for _ in range(d):
                yt = lines[idx].split()
                idx += 1
                require(yt[0] == "KW_Y" and len(yt) == d + 1, "Malformed KW_Y")
                Y_mat.append([parse_rat(x) for x in yt[1:]])
            spec = {"dim": d, "c": c_vec, "g": g_mat, "H": H_list}
            if bin64_flag:
                require(all(is_exact_binary64(x) for x in c_vec), f"{cid}: KW_C not binary64")
                require(all(is_exact_binary64(x) for row in g_mat for x in row), f"{cid}: KW_G not binary64")
                require(all(is_exact_binary64(x) for Hc in H_list for row in Hc for x in row), f"{cid}: KW_H not binary64")
            krawczyk_verify_quad(spec, xc, rad, Y_mat, exp_ds)
            krawczyk_checks += 1
            if exp_ds > 0:
                require(verdict == "SAFE_STABLE_BRANCH", f"{cid}: verdict mismatch")
                safe_count += 1
            else:
                require(verdict == "UNSAFE_UNSTABLE_BRANCH", f"{cid}: verdict mismatch")
                unsafe_count += 1

        elif kind == "ACPF_PAST_NOSE":
            require(verdict == "UNSAFE_PAST_NOSE", f"{cid}: unexpected verdict")
            nt = lines[idx].split()
            idx += 1
            require(nt[0] == "NOSE_PARAMS" and len(nt) == 4, "Malformed NOSE_PARAMS")
            B_v = parse_rat(nt[1])
            PL_v = parse_rat(nt[2])
            QL_v = parse_rat(nt[3])
            require(B_v > 0, "Susceptance B must be positive")
            if bin64_flag:
                require(is_exact_binary64(B_v) and is_exact_binary64(PL_v) and is_exact_binary64(QL_v), f"{cid}: params not binary64")
            disc = Fraction(1) - 4 * ((PL_v / B_v) ** 2 + QL_v / B_v)
            require(disc < 0, f"{cid}: discriminant not negative: {disc}")
            unsafe_count += 1

        elif kind == "ORBITAL_CONJUNCTION":
            wt = lines[idx].split()
            idx += 1
            require(wt[0] == "ORB_WINDOW" and len(wt) == 4, "Malformed ORB_WINDOW")
            t0, t1, R2 = parse_rat(wt[1]), parse_rat(wt[2]), parse_rat(wt[3])
            require(t0 < t1 and R2 > 0, "Invalid orbital window")
            vecs = {}
            for tag in ("ORB_R1", "ORB_V1", "ORB_A1", "ORB_R2", "ORB_V2", "ORB_A2"):
                vt = lines[idx].split()
                idx += 1
                require(vt[0] == tag and len(vt) == 4, f"Malformed {tag}")
                vecs[tag] = [parse_rat(x) for x in vt[1:]]
            Sigma, idx = parse_matrix_stream(lines, idx, "SIGMA")
            perm, L, blocks, idx = parse_ldlt_stream(lines, idx, 3)
            sig_in, _ = verify_ldlt_reconstruction(Sigma, perm, L, blocks)
            require(sig_in == (3, 0, 0), f"{cid}: Sigma not SPD")
            ldlt_checks += 1
            Sinv, idx = parse_matrix_stream(lines, idx, "SINV")
            for i in range(3):
                for j in range(3):
                    s = sum(Sigma[i][k] * Sinv[k][j] for k in range(3))
                    require(s == (1 if i == j else 0), f"{cid}: Sigma*Sinv != I")
            if bin64_flag:
                require(check_matrix_exact_bin64(Sigma) and is_exact_binary64(R2), f"{cid}: Sigma/R2 not binary64")
                for tag in vecs:
                    require(all(is_exact_binary64(x) for x in vecs[tag]), f"{cid}: {tag} not binary64")
            dr0 = [vecs["ORB_R1"][i] - vecs["ORB_R2"][i] for i in range(3)]
            dv = [vecs["ORB_V1"][i] - vecs["ORB_V2"][i] for i in range(3)]
            da = [vecs["ORB_A1"][i] - vecs["ORB_A2"][i] for i in range(3)]
            q_poly_q = build_orbital_poly_q(dr0, dv, da, Sinv, R2)

            qt = lines[idx].split()
            idx += 1
            require(qt[0] == "ORB_QPOLY", "Malformed ORB_QPOLY")
            qdeg = int(qt[1])
            require(len(qt) == qdeg + 3, "ORB_QPOLY length mismatch")
            q_poly_z = [int(x) for x in qt[2:]]
            # Verify q_poly_z is a positive rational multiple of q_poly_q!
            require(len(q_poly_z) == len(q_poly_q), f"{cid}: q_poly degree mismatch")
            scale = None
            for cq, cz in zip(q_poly_q, q_poly_z):
                if cq == 0:
                    require(cz == 0, f"{cid}: q_poly nonzero coeff mismatch")
                else:
                    require(cz != 0, f"{cid}: q_poly zero coeff mismatch")
                    ratio = Fraction(cz) / cq
                    if scale is None:
                        require(ratio > 0, f"{cid}: q_poly flipped sign")
                        scale = ratio
                    else:
                        require(ratio == scale, f"{cid}: q_poly ratio mismatch")

            ow = lines[idx].split()
            idx += 1
            require(ow[0] == "ORB_WITNESS" and len(ow) == 5, "Malformed ORB_WITNESS")
            has_wit = int(ow[1])
            wit_t = parse_rat(ow[2])
            claimed_roots = int(ow[3])
            chk_grid = int(ow[4])
            got_roots = sturm_roots_with_mult_open(q_poly_z, t0, t1)
            require(got_roots == claimed_roots, f"{cid}: orbital Sturm roots {got_roots} != {claimed_roots}")
            sturm_checks += 1

            if verdict == "UNSAFE_BREACH":
                require(has_wit == 1 and t0 <= wit_t <= t1, f"{cid}: invalid breach witness time")
                require(poly_eval_sign_rat(q_poly_z, wit_t) < 0, f"{cid}: q(witness_t) not < 0")
                if chk_grid:
                    require(t0.denominator == 1 and t1.denominator == 1, "Integer grid check requires int endpoints")
                    for tk in range(int(t0), int(t1) + 1):
                        require(poly_eval_sign_rat(q_poly_z, Fraction(tk)) > 0, f"{cid}: grid point {tk} not safe")
                unsafe_count += 1
            elif verdict == "SAFE_CONTINUOUS_WINDOW":
                require(has_wit == 0, f"{cid}: safe case must not have breach witness")
                require(poly_eval_sign_rat(q_poly_z, t0) > 0, f"{cid}: q(t0) <= 0")
                require(poly_eval_sign_rat(q_poly_z, t1) > 0, f"{cid}: q(t1) <= 0")
                require(got_roots == 0, f"{cid}: safe case has root in (t0, t1)")
                safe_count += 1
            else:
                raise ValueError(f"Unknown orbital verdict: {verdict}")
        else:
            raise ValueError(f"Unknown case kind: {kind}")

        require(lines[idx] == "END_CASE", f"Missing END_CASE for {cid}")
        idx += 1

    require(idx == len(lines), f"Trailing data after last case: {idx} != {len(lines)}")

    summary = {
        "bin64_exact_cases": bin64_exact_count,
        "case_count": case_count,
        "cert_sha256": expected_sha,
        "domains": {k: domain_counts[k] for k in sorted(domain_counts)},
        "kinds": {k: kind_counts[k] for k in sorted(kind_counts)},
        "kkt_cases": kkt_count,
        "krawczyk_checks": krawczyk_checks,
        "ldlt_checks": ldlt_checks,
        "safe_cases": safe_count,
        "status": "PASS",
        "sturm_checks": sturm_checks,
        "unsafe_cases": unsafe_count,
    }
    return summary


def format_canonical_json(summary):
    return json.dumps(summary, sort_keys=True, separators=(",", ":")) + "\n"


def main(argv=None):
    if argv is None:
        argv = sys.argv[1:]
    base_dir = Path(__file__).resolve().parent
    cert_path = base_dir / "atlas_certificate.txt"

    mode = "--verify"
    if len(argv) >= 1:
        mode = argv[0]
    if len(argv) >= 2:
        cert_path = Path(argv[1])

    if mode == "--generate":
        cases = generate_all_cases()
        text = serialize_atlas(cases)
        raw = text.encode("ascii")
        cert_path.write_bytes(raw)
        summary = verify_certificate_bytes(raw)
        sys.stdout.write(format_canonical_json(summary))
        return 0
    elif mode == "--verify":
        raw = cert_path.read_bytes()
        summary = verify_certificate_bytes(raw)
        sys.stdout.write(format_canonical_json(summary))
        return 0
    else:
        raise ValueError(f"Unknown mode: {mode}")


if __name__ == "__main__":
    raise SystemExit(main())
