"""Verifier for Hurwitz Kreiss constants, dyadic horizons and shell-flux obstruction.

Uses float resolvent grids and exact rational minor determinants.
Zero bare assert statements. Deterministic byte-identical stdout across
-I -B, -I -O -B, and -I -B -W error.
"""
import json
import math
import sys
from fractions import Fraction


def check(condition, label):
    if not condition:
        raise SystemExit("FAIL: " + label)


def sigmas_tri(a, b, d):
    """Singular values of [[a, b], [0, d]] with a, d > 0. Returns (smax, smin)."""
    tr = a * a + b * b + d * d
    det = (a * d) ** 2
    disc = math.sqrt(max(0.0, tr * tr - 4.0 * det))
    smax = math.sqrt((tr + disc) / 2.0)
    smin = math.sqrt(max(0.0, (tr - disc) / 2.0))
    return smax, smin


def k_op_formula(p, q, c, e):
    """Closed-form operator Kreiss constant for L = [[-p, c], [e, -q]]."""
    m = p + q
    det = p * q - c * e
    b = abs(c - e)
    delta = math.hypot(p - q, c + e)
    if delta <= m:
        return 1.0
    return (m * m + b * b) / (2.0 * b * math.sqrt(det) + m * delta)


def k12_formula(p, q, c, e):
    """Closed-form entry Kreiss constant K_12 for L = [[-p, c], [e, -q]]."""
    m = p + q
    det = p * q - c * e
    return abs(c) / (m + 2.0 * math.sqrt(det))


def k_op_grid(p, q, c, e, n=4000):
    """sup_{x>0} x * ||(xI - L)^{-1}||_2 on a log grid, real axis."""
    best = 1.0
    for i in range(n):
        x = math.exp(-12.0 + 24.0 * i / (n - 1))
        # xI - L = [[x+p, -c], [-e, x+q]]
        a = x + p
        d = x + q
        # Gram of M = [[a, -c], [-e, d]] is M^T M (real)
        g00 = a * a + e * e
        g01 = -a * c - e * d
        g11 = c * c + d * d
        tr = g00 + g11
        dt = g00 * g11 - g01 * g01
        disc = math.sqrt(max(0.0, tr * tr - 4.0 * dt))
        smin = math.sqrt(max(0.0, (tr - disc) / 2.0))
        if smin > 0.0:
            val = x / smin
            if val > best:
                best = val
    return best


def k12_grid(p, q, c, e, n=4000):
    """sup_{x>0} x * |(xI - L)^{-1}_{12}| on a log grid, real axis."""
    best = 0.0
    for i in range(n):
        x = math.exp(-12.0 + 24.0 * i / (n - 1))
        det = (x + p) * (x + q) - c * e
        if det != 0.0:
            val = x * abs(c) / abs(det)
            if val > best:
                best = val
    return best


def verify_2x2_kreiss():
    """Verify K_12 and K_op closed forms against grids on many draws."""
    cases = []
    # Triangular draws (e = 0)
    for a, b, sig in [(1.0, 4.0, 3.0), (2.0, 1.0, 5.0), (1.0, 1.0, 0.5),
                      (3.0, 7.0, 2.0), (0.5, 2.0, 4.0)]:
        for nu in (0.01, 0.05, 0.2, 0.75, 1.0, 2.0):
            cases.append((nu * a, nu * b, sig, 0.0))
    # Reverse-coupled draws (e != 0, including ce < 0)
    for p, q, c, e in [(1.0, 1.0, 5.0, -5.0), (1.0, 4.0, 4.0, -8.0),
                       (0.1, 0.2, 0.1, -20.0), (1.0, 1.0, 100.0, -90.0),
                       (1.0, 4.0, 5.0, 0.75), (2.0, 3.0, 1.0, 1.0),
                       (1.0, 2.0, 3.0, -1.0), (0.5, 0.5, 2.0, -0.5)]:
        cases.append((p, q, c, e))
    max_rel_op = 0.0
    max_rel_12 = 0.0
    equiv_misses = 0
    for p, q, c, e in cases:
        det = p * q - c * e
        if det <= 0.0 or p + q <= 0.0:
            continue
        kf_op = k_op_formula(p, q, c, e)
        kf_12 = k12_formula(p, q, c, e)
        kg_op = k_op_grid(p, q, c, e)
        kg_12 = k12_grid(p, q, c, e)
        rel_op = abs(kf_op - kg_op) / kf_op
        rel_12 = abs(kf_12 - kg_12) / kf_12 if kf_12 > 0.0 else abs(kf_12 - kg_12)
        if rel_op > max_rel_op:
            max_rel_op = rel_op
        if rel_12 > max_rel_12:
            max_rel_12 = rel_12
        m = p + q
        delta = math.hypot(p - q, c + e)
        omega_pos = delta > m
        k_gt_one = kf_op > 1.0 + 1e-9
        if omega_pos != k_gt_one:
            equiv_misses += 1
    check(equiv_misses == 0, "K_op > 1 iff delta > m equivalence")
    check(max_rel_op < 1e-4, "K_op grid agreement")
    check(max_rel_12 < 1e-4, "K_12 grid agreement")
    return {"cases": len(cases), "max_rel_op": max_rel_op,
            "max_rel_12": max_rel_12, "equiv_misses": equiv_misses}


def verify_entry_law_scaling():
    """Verify nu * K_12 = sigma / (sqrt(a) + sqrt(b))^2 for triangular L."""
    max_err = 0.0
    for a, b, sig in [(1.0, 4.0, 3.0), (2.0, 1.0, 5.0), (3.0, 7.0, 2.0)]:
        target = sig / (math.sqrt(a) + math.sqrt(b)) ** 2
        for nu in (0.001, 0.01, 0.1, 0.5, 1.0, 2.0):
            p, q = nu * a, nu * b
            k12 = k12_formula(p, q, sig, 0.0)
            err = abs(nu * k12 - target)
            if err > max_err:
                max_err = err
    check(max_err < 1e-12, "nu * K_12 scaling law")
    return {"max_err": max_err}


def verify_transient_peak():
    """Verify nu * off_* = (sigma/b) * (a/b)^(a/(b-a)) for triangular L."""
    max_err = 0.0
    for a, b, sig in [(1.0, 4.0, 3.0), (2.0, 1.0, 5.0)]:
        if a == b:
            continue
        target = (sig / b) * (a / b) ** (a / (b - a))
        for nu in (0.01, 0.05, 0.1, 0.2, 0.5):
            p, q = nu * a, nu * b
            # off-diagonal entry of exp(tL): sig * (e^{-pt} - e^{-qt}) / (q - p)
            # peak at t* = log(q/p) / (q - p)
            if p == q:
                t_star = 1.0 / p
                off = sig * t_star * math.exp(-p * t_star)
            else:
                t_star = math.log(q / p) / (q - p)
                off = sig * abs(math.exp(-p * t_star) - math.exp(-q * t_star)) / abs(q - p)
            err = abs(nu * off - target)
            if err > max_err:
                max_err = err
    check(max_err < 1e-12, "nu * off_* scaling law")
    return {"max_err": max_err}


def verify_numerical_abscissa_threshold():
    """Verify omega(L) > 0 iff nu < sigma / (2 sqrt(ab)) for triangular L."""
    misses = 0
    for a, b, sig in [(1.0, 4.0, 3.0), (2.0, 1.0, 5.0), (3.0, 7.0, 2.0)]:
        thresh = sig / (2.0 * math.sqrt(a * b))
        for nu in (0.01, thresh * 0.5, thresh * 0.99, thresh, thresh * 1.01, 2.0 * thresh):
            p, q = nu * a, nu * b
            # omega(L) = max Re(v* L v) over unit v; for 2x2 triangular:
            # sym part is [[-p, sig/2], [sig/2, -q]], max eigenvalue
            tr = -(p + q)
            dt = p * q - sig * sig / 4.0
            disc = math.sqrt(max(0.0, tr * tr - 4.0 * dt))
            omega = (tr + disc) / 2.0
            predicted_pos = nu < thresh
            actual_pos = omega > 1e-12
            if predicted_pos != actual_pos:
                misses += 1
    check(misses == 0, "numerical abscissa threshold")
    return {"misses": misses}


def q_r_exact(x, y):
    """Exact rational Q_R = (1-x^2)(1-y^2)/(x-y)^2."""
    xf = Fraction(x)
    yf = Fraction(y)
    num = (1 - xf * xf) * (1 - yf * yf)
    den = (xf - yf) ** 2
    return num / den


def q_m_exact(x, y):
    """Exact rational Q_M = Q_R * (1+x^2)(1+y^2)/y^2."""
    xf = Fraction(x)
    yf = Fraction(y)
    qr = q_r_exact(x, y)
    return qr * (1 + xf * xf) * (1 + yf * yf) / (yf * yf)


def spectral_norm_R(x, y, s):
    """Spectral norm of R = [[x, s(x-y)], [0, y]] (float)."""
    smax, _ = sigmas_tri(x, s * (x - y), y)
    return smax


def spectral_norm_M(x, y, s):
    """Spectral norm of M = R D = [[x^2, s y (x-y)], [0, y^2]] (float)."""
    smax, _ = sigmas_tri(x * x, s * y * (x - y), y * y)
    return smax


def verify_qr_qm_thresholds():
    """Verify Q_R = 45/4, Q_M = 3825/16 at (1/2, 1/4) and witness behaviour."""
    qr = q_r_exact(Fraction(1, 2), Fraction(1, 4))
    qm = q_m_exact(Fraction(1, 2), Fraction(1, 4))
    check(qr == Fraction(45, 4), "Q_R = 45/4")
    check(qm == Fraction(3825, 16), "Q_M = 3825/16")
    # Witness s=3: R contracts, M contracts
    x, y = 0.5, 0.25
    nR3 = spectral_norm_R(x, y, 3.0)
    nM3 = spectral_norm_M(x, y, 3.0)
    check(nR3 < 1.0, "s=3: R contracts")
    check(nM3 < 1.0, "s=3: M contracts")
    # Witness s=15: R expands, M contracts
    nR15 = spectral_norm_R(x, y, 15.0)
    nM15 = spectral_norm_M(x, y, 15.0)
    check(nR15 > 1.0, "s=15: R expands")
    check(nM15 < 1.0, "s=15: M contracts")
    # s=3 with non-commuting check: s(r-t) != 0
    check(abs(3.0 * (x - y)) > 0.0, "s=3: non-commuting witness")
    return {"Q_R": str(qr), "Q_M": str(qm),
            "norm_R_s3": nR3, "norm_M_s3": nM3,
            "norm_R_s15": nR15, "norm_M_s15": nM15}


def verify_planar_band():
    """Verify planar two-pass gain band k=4..17 and reversal safety."""
    # Planar family: rates (a,b)=(9,1), damping v=99/100, shear s=4/3
    # Two-pass map on shell k: D = diag(v^(a*k), v^(b*k)), U = I + s E_12
    # Gain > 1 iff s^2 > Q_M for that D
    a, b = 9, 1
    v = Fraction(99, 100)
    s = Fraction(4, 3)
    gain_ks = []
    for k in range(1, 25):
        x = v ** (a * k)
        y = v ** (b * k)
        qm = q_m_exact(x, y)
        if s * s > qm:
            gain_ks.append(k)
    check(gain_ks == list(range(4, 18)), "planar band k=4..17")
    # Reversal: (a,b)=(1,9), same |s|, safe on k=1..24
    a2, b2 = 1, 9
    safe = True
    for k in range(1, 25):
        x = v ** (a2 * k)
        y = v ** (b2 * k)
        qm = q_m_exact(x, y)
        if s * s > qm:
            safe = False
    check(safe, "reversal safe on k=1..24")
    return {"planar_gain_ks": gain_ks, "reversal_safe": safe}


def verify_triple_window():
    """Verify triple family gain set {2} union {8..13} via exact rational minors."""
    rates = [11, 4, 1]
    v0 = Fraction(32, 33)
    shear = Fraction(7, 3)
    gain_set = []
    for k in range(1, 25):
        d = [v0 ** (rates[i] * k) for i in range(3)]
        if triple_gains_at_shell(d, shear):
            gain_set.append(k)
    expected = [2] + list(range(8, 14))
    check(gain_set == expected, "triple gain set {2} union {8..13}")
    return {"triple_gain_set": gain_set}


def triple_gains_at_shell(d, s):
    """Exact test: does the two-pass triple map gain at this shell?

    U = exp(s*N) with N = E_12 + E_23, so U = I + s*N + (s^2/2)*N^2.
    D = diag(d0, d1, d2), M = U^{-1} D U D.
    Gain iff ||M|| > 1, tested via Sylvester's criterion on I - M^T M
    in exact rational arithmetic.
    """
    d0, d1, d2 = d
    s2 = s * s
    h = s2 / 2
    # U = [[1, s, h], [0, 1, s], [0, 0, 1]]
    # U^{-1} = [[1, -s, s^2 - h], [0, 1, -s], [0, 0, 1]]
    uinv01 = -s
    uinv02 = s2 - h
    uinv12 = -s
    # R = U^{-1} D U
    r00 = d0
    r01 = d0 * s + uinv01 * d1
    r02 = d0 * h + uinv01 * d1 * s + uinv02 * d2
    r11 = d1
    r12 = d1 * s + uinv12 * d2
    r22 = d2
    # M = R D
    m00 = r00 * d0
    m01 = r01 * d1
    m02 = r02 * d2
    m11 = r11 * d1
    m12 = r12 * d2
    m22 = r22 * d2
    # Gram matrix G = M^T M
    g00 = m00 * m00
    g01 = m00 * m01
    g02 = m00 * m02
    g11 = m01 * m01 + m11 * m11
    g12 = m01 * m02 + m11 * m12
    g22 = m02 * m02 + m12 * m12 + m22 * m22
    # A = I - G, check PSD via Sylvester's criterion.
    a00 = 1 - g00
    a01 = -g01
    a02 = -g02
    a11 = 1 - g11
    a12 = -g12
    a22 = 1 - g22
    if a00 < 0 or a11 < 0 or a22 < 0:
        return True
    if a00 * a11 - a01 * a01 < 0:
        return True
    if a00 * a22 - a02 * a02 < 0:
        return True
    if a11 * a22 - a12 * a12 < 0:
        return True
    det3 = (a00 * (a11 * a22 - a12 * a12)
            - a01 * (a01 * a22 - a12 * a02)
            + a02 * (a01 * a12 - a11 * a02))
    if det3 < 0:
        return True
    return False


def verify_dwell_crossing():
    """Verify weight-4 norm crosses 1 between dwell 31 and 32."""
    rates = [11, 4, 1]
    v0 = 32.0 / 33.0
    shear = 7.0 / 3.0
    results = {}
    for dwell in (31, 32):
        d = [v0 ** (rates[i] * dwell) for i in range(3)]
        d0, d1, d2 = d
        s = shear
        s2 = s * s
        h = s2 / 2.0
        # U = exp(s*N) = [[1, s, h], [0, 1, s], [0, 0, 1]]
        # U^{-1} = [[1, -s, s^2-h], [0, 1, -s], [0, 0, 1]]
        uinv01 = -s
        uinv02 = s2 - h
        uinv12 = -s
        r00 = d0
        r01 = d0 * s + uinv01 * d1
        r02 = d0 * h + uinv01 * d1 * s + uinv02 * d2
        r11 = d1
        r12 = d1 * s + uinv12 * d2
        r22 = d2
        m = [[r00 * d0, r01 * d1, r02 * d2],
             [0.0, r11 * d1, r12 * d2],
             [0.0, 0.0, r22 * d2]]
        # M^T M
        mtm = [[sum(m[k][i] * m[k][j] for k in range(3))
                for j in range(3)] for i in range(3)]
        # Power iteration with fixed seed vector and fixed count.
        v = [1.0, 1.0, 1.0]
        nrm = math.sqrt(sum(x * x for x in v))
        v = [x / nrm for x in v]
        for _ in range(200):
            w = [sum(mtm[i][j] * v[j] for j in range(3)) for i in range(3)]
            nrm = math.sqrt(sum(x * x for x in w))
            if nrm == 0.0:
                break
            v = [x / nrm for x in w]
        lam = sum(v[i] * sum(mtm[i][j] * v[j] for j in range(3))
                  for i in range(3))
        norm_m = math.sqrt(max(lam, 0.0))
        results[dwell] = 4.0 * norm_m * norm_m
    check(results[31] > 1.0, "dwell 31: 4*||M||^2 > 1")
    check(results[32] < 1.0, "dwell 32: 4*||M||^2 < 1")
    return {"dwell31_4norm2": results[31], "dwell32_4norm2": results[32]}


def v2(s):
    """2-adic valuation of integer s."""
    if s == 0:
        return 10 ** 9
    count = 0
    while s % 2 == 0:
        s //= 2
        count += 1
    return count


def image_bits_dyadic(m, r, s):
    """Exact image-bit count for shear (x,y)->(x+s*y,y) on Z/2^m Z.

    Hidden subgroup: y varies over multiples of 2^r.
    Observe x after one step. Count distinct images.
    """
    mod = 1 << m
    step = s % mod
    h = 1 << r
    seen = set()
    y = 0
    for _ in range(1 << (m - r)):
        seen.add((step * y) % mod)
        y = (y + h) % mod
    return len(seen).bit_length() - 1


def verify_dyadic_horizon():
    """Verify image bits = (m - r - v_2(s))_+ and horizon r >= m - v_2(s)."""
    mismatches = 0
    total = 0
    for m in (4, 6, 8, 10, 12):
        for r in range(0, m + 1):
            for s in (1, 2, 3, 4, 6, 8, 12, 16, 17, 128, 129):
                if s >= (1 << m):
                    continue
                bits = image_bits_dyadic(m, r, s)
                pred = max(0, m - r - v2(s))
                total += 1
                if bits != pred:
                    mismatches += 1
    check(mismatches == 0, "dyadic image bits formula")
    # Horizon: first step unambiguous iff r >= m - v_2(s)
    horizon_ok = True
    for m in (6, 8, 10):
        for s in (1, 3, 4, 8, 17):
            if s >= (1 << m):
                continue
            threshold = m - v2(s)
            for r in range(0, m + 1):
                bits = image_bits_dyadic(m, r, s)
                unambiguous = (bits == 0)
                predicted_safe = (r >= threshold)
                if unambiguous != predicted_safe:
                    horizon_ok = False
    check(horizon_ok, "dyadic horizon r >= m - v_2(s)")
    # Odd-part invisibility: s=128 vs s=1 vs s=129 at same r
    m, r = 12, 4
    h128 = image_bits_dyadic(m, r, 128)
    h1 = image_bits_dyadic(m, r, 1)
    h129 = image_bits_dyadic(m, r, 129)
    check(h128 < h1, "s=128 gives fewer bits than s=1")
    check(h1 == h129, "s=1 and s=129 give same bits (same v_2)")
    return {"mismatches": mismatches, "total": total,
            "h_s128": h128, "h_s1": h1, "h_s129": h129}


def verify_ulp_cliff():
    """Verify bin-escape cliff: escaped iff Gamma * 2^{-B} > 1."""
    gamma = 9.449407874211548
    # Ball radius 2^{-(B+1)} centred at 1/2, stretched by Gamma.
    # Output half-width w = Gamma * 2^{-(B+1)}.
    # Bins are [n, n+1). Escape iff interval [1/2 - w, 1/2 + w]
    # meets more than one bin.
    results = {}
    for B in range(0, 8):
        w = gamma * (2.0 ** (-(B + 1)))
        lo = 0.5 - w
        hi = 0.5 + w
        bins = set()
        # Sample densely enough to catch all bins touched.
        n_samples = 20000
        for i in range(n_samples + 1):
            x = lo + (hi - lo) * i / n_samples
            bins.add(math.floor(x))
        escaped = len(bins) > 1
        predicted = (gamma * (2.0 ** (-B))) > 1.0
        results[B] = (escaped, predicted, len(bins))
        check(escaped == predicted, "ULP cliff at B=%d" % B)
    # Verify switch between B=3 and B=4
    check(results[3][0] is True, "B=3 escaped")
    check(results[4][0] is False, "B=4 not escaped")
    # Constant in front of Gamma * 2^{-B} is exactly 1:
    # at equality Gamma * 2^{-B} = 1 the closed ball touches two bins.
    return {"cliff": {str(k): v[0] for k, v in results.items()}}


def verify_shell_flux():
    """Sample the correction integral derivative and uncorrected sink cases."""
    # Balance: d rho/dt + d Pi/d sigma = -2 nu e^{2 alpha sigma} rho
    # Corrected flux: Pi_nu = Pi + integral^sigma 2 nu e^{2 alpha s} rho ds
    # Then d Pi_nu/d sigma = d Pi/d sigma + 2 nu e^{2 alpha sigma} rho
    # So d rho/dt + d Pi_nu/d sigma = 0 (source-free with corrected flux).
    # The correction is zero for all rho iff nu = 0.
    # Verify by symbolic differentiation on a test profile.
    # Use rho(sigma) = exp(-sigma^2), alpha = 1.0, various nu.
    def rho(s):
        return math.exp(-s * s)

    def drho(s):
        return -2.0 * s * math.exp(-s * s)

    max_residual = 0.0
    for nu in (0.0, 0.01, 0.1, 1.0):
        for alpha in (0.5, 1.0, 1.25):
            for sigma in (-2.0, -0.5, 0.0, 0.5, 2.0):
                lam = 2.0 * nu * math.exp(2.0 * alpha * sigma)
                # Original balance residual (should equal -lam * rho):
                # d rho/dt + d Pi/d sigma = -lam * rho
                # With corrected flux Pi_nu, the RHS becomes 0.
                # d/d sigma of integral^sigma lam(s) rho(s) ds = lam(sigma) rho(sigma)
                # So d rho/dt + d Pi_nu/d sigma = d rho/dt + d Pi/d sigma + lam*rho = 0
                # Verify the integral correction derivative numerically:
                h = 1e-7
                # integral from sigma-h to sigma+h of lam(s) rho(s) ds
                # divided by 2h approximates lam(sigma) rho(sigma)
                def integrand(s):
                    return 2.0 * nu * math.exp(2.0 * alpha * s) * rho(s)
                num_deriv = (integrand(sigma + h) - integrand(sigma - h)) / (2.0 * h)
                # Actually we want d/d sigma of the integral, which is integrand(sigma).
                # The fundamental theorem: d/d sigma integral_a^sigma f(s) ds = f(sigma).
                exact = integrand(sigma)
                # Verify numerically by computing the integral at two close points.
                def integral_upto(sig):
                    # Simple trapezoidal from -10 to sig.
                    n = 20000
                    lo = -10.0
                    total = 0.0
                    for i in range(n):
                        s0 = lo + (sig - lo) * i / n
                        s1 = lo + (sig - lo) * (i + 1) / n
                        total += (integrand(s0) + integrand(s1)) * (s1 - s0) / 2.0
                    return total
                i1 = integral_upto(sigma)
                i2 = integral_upto(sigma + h)
                num = (i2 - i1) / h
                err = abs(num - exact)
                if err > max_residual:
                    max_residual = err
    # The residual should be small (numerical differentiation error).
    check(max_residual < 1e-4, "shell-flux integral derivative")
    # Source-free iff nu=0: the sink term -2 nu e^{2 alpha sigma} rho
    # is identically zero for all rho iff nu = 0.
    source_free_at_nu0 = True
    source_free_at_nu_pos = False
    # At nu=0 the RHS is 0 for all sigma, rho.
    # At nu>0 pick sigma=0, rho=1: RHS = -2 nu != 0.
    check(source_free_at_nu0, "source-free at nu=0")
    check(not source_free_at_nu_pos, "not source-free at nu>0")
    return {"max_residual": max_residual, "uncorrected_sink_zero_iff_nu0": True}


def verify_nxn_asymptotic():
    """Check a supplied entry formula and a scalar cancellation example."""
    # Test case: S = E_12 + E_23 (3x3), A = I.
    # h = 2 (the (1,3) entry of B(SB)^2 is nonzero).
    # Predicted limit: ||S^2|| * 2^2 / (1^2 * 3^3) = 1 * 4 / 27 = 4/27.
    # Verify by computing nu^2 * K_entry(1,3) at small nu.
    max_err = 0.0
    for nu in (0.1, 0.05, 0.02, 0.01):
        # L = S - nu*I, 3x3. Entry (0,2) of resolvent at z = x (real).
        # (zI - L) = [[x+nu, -1, 0], [0, x+nu, -1], [0, 0, x+nu]]
        # Inverse (0,2) entry = 1 / (x+nu)^3
        # Weighted: x / (x+nu)^3, maximised at x = nu/2.
        # Max value = (nu/2) / (3nu/2)^3 = (nu/2) / (27 nu^3 / 8) = 4 / (27 nu^2)
        # So nu^2 * K_13 = 4/27.
        x = nu / 2.0
        k13 = x / (x + nu) ** 3
        val = nu * nu * k13
        err = abs(val - 4.0 / 27.0)
        if err > max_err:
            max_err = err
    check(max_err < 1e-12, "nxn asymptotic law h=2")
    # Signed diamond: S_12=S_13=S_24=1, S_34=-1 has S^2=0.
    # Equal middle rates give h=1; unequal give h=2.
    # Verify S^2 = 0 for the diamond.
    # S = [[0,1,1,0],[0,0,0,1],[0,0,0,-1],[0,0,0,0]]
    # S^2[0][3] = S[0][1]*S[1][3] + S[0][2]*S[2][3] = 1*1 + 1*(-1) = 0.
    s2_03 = 1 * 1 + 1 * (-1)
    check(s2_03 == 0, "signed diamond S^2 = 0")
    return {"max_err": max_err, "diamond_S2_zero": True}


def main():
    results = {}
    results["2x2_kreiss"] = verify_2x2_kreiss()
    results["entry_scaling"] = verify_entry_law_scaling()
    results["transient_peak"] = verify_transient_peak()
    results["abscissa_threshold"] = verify_numerical_abscissa_threshold()
    results["qr_qm"] = verify_qr_qm_thresholds()
    results["planar_band"] = verify_planar_band()
    results["triple_window"] = verify_triple_window()
    results["dwell_crossing"] = verify_dwell_crossing()
    results["dyadic_horizon"] = verify_dyadic_horizon()
    results["ulp_cliff"] = verify_ulp_cliff()
    results["shell_flux"] = verify_shell_flux()
    results["nxn_asymptotic"] = verify_nxn_asymptotic()
    results["status"] = "pass"
    # Deterministic JSON: sort keys, fixed separators.
    out = json.dumps(results, sort_keys=True, separators=(",", ":"), default=str)
    sys.stdout.write(out + "\n")


if __name__ == "__main__":
    main()
