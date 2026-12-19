#!/usr/bin/env python3
"""
Exact Binary64 Cliff Atlas Wave 2: Zero-Float Generator & Independent Verifier.

Strictly zero floating-point types, literals, or conversions (pure int/Fraction
arithmetic only), zero third-party imports, and zero bare assert statements.

Generates and independently verifies 10,600 exact IEEE-754 binary64 test cases
across five suites:
  - S1 (1,600): Dense 3x3 Schur, 4x4 Hadamard, 5x5 coupled cliffs + 12-bin
                Wilkinson discriminant tube phase-transition sweep.
  - S2 (1,000): IEEE 14/30-bus canonical & 57/118-bus meshed Kuramoto corridor
                continuation curves (800) + 2-bus rectangular AC-PF nose sweep (200).
  - S3 (5,000): Continuous-time LEO/MEO/GEO orbital conjunction trajectories
                (2,500 linear deg-2 + 2,500 gravity-curved deg-4, anisotropic Sigma).
  - S4 (2,000): Matched well-conditioned null controls (1,000 SPD, 800 indefinite,
                200 positive-weight DC M-matrix power-grid Laplacians).
  - S5 (1,000): Realistic 29x29 IEEE-30 operational latency stream (975 interior
                states + 25 [2.5%] Wilkinson-tube cliffs).

CLI modes:
  --generate-full <out.txt>
  --generate-golden <out.txt>
  --generate-shard <idx> <total_shards> <out.txt>
  --verify <manifest.txt>
"""

from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import sys

# ===========================================================================
# Strict Fail-Closed Guard (Zero Bare Asserts)
# ===========================================================================


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


# ===========================================================================
# Deterministic Integer SplitMix64 PRNG (Zero Floats, Version-Invariant)
# ===========================================================================


MASK64 = (1 << 64) - 1


class DetRng:
    def __init__(self, seed):
        self.state = seed & MASK64

    def next_u64(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64

    def randint(self, lo, hi):
        require(lo <= hi, "DetRng randint invalid range")
        return lo + (self.next_u64() % (hi - lo + 1))

    def choice(self, seq):
        return seq[self.next_u64() % len(seq)]


# ===========================================================================
# Exact IEEE-754 Binary64 Representability & Formatting (Zero Floats)
# ===========================================================================


def ctz_int(n):
    require(n > 0, "ctz_int requires positive integer")
    return (n & -n).bit_length() - 1


def is_exact_bin64(r):
    """Exact zero-float predicate: True iff Fraction r is representable exactly
    as a finite IEEE-754 binary64 number (normal, subnormal, or zero)."""
    r = Fraction(r)
    if r == 0:
        return True
    den = r.denominator
    if den & (den - 1) != 0:
        return False
    den_tz = den.bit_length() - 1
    num_abs = abs(r.numerator)
    num_tz = ctz_int(num_abs)
    odd_sig = num_abs >> num_tz
    sig_bits = odd_sig.bit_length()
    if sig_bits > 53:
        return False
    exp_lsb = num_tz - den_tz
    exp_msb = exp_lsb + sig_bits - 1
    if -1022 <= exp_msb <= 1023:
        return True
    if exp_msb < -1022 and exp_lsb >= -1074:
        return True
    return False


def fmt_rat(r):
    r = Fraction(r)
    if r.denominator == 1:
        return str(r.numerator)
    return f"{r.numerator}/{r.denominator}"


def parse_rat_strict(tok):
    if "/" not in tok:
        return Fraction(int(tok), 1)
    parts = tok.split("/")
    require(len(parts) == 2, f"Malformed rational token: {tok}")
    num = int(parts[0])
    den = int(parts[1])
    require(den > 0, f"Non-positive denominator: {tok}")
    return Fraction(num, den)


def floor_div_pow2(x, exp_lsb):
    """Return exact integer floor(x / 2^exp_lsb) using pure integer arithmetic."""
    x = Fraction(x)
    if exp_lsb >= 0:
        den = x.denominator << exp_lsb
        return x.numerator // den
    num = x.numerator << (-exp_lsb)
    return num // x.denominator


# ===========================================================================
# Exact Algebraic Oracles (Independent Zero-Float Reference Implementation)
# ===========================================================================


def sym_inertia_ldlt(A):
    """Exact rational block-LDL^T inertia (1x1 D1 and 2x2 hyperbolic B2)."""
    n = len(A)
    W = [[Fraction(A[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            require(W[i][j] == W[j][i], "Matrix is not symmetric")

    n_pos = 0
    n_zero = 0
    n_neg = 0
    k = 0
    while k < n:
        piv = -1
        for i in range(k, n):
            if W[i][i] != 0:
                piv = i
                break
        if piv != -1:
            if piv != k:
                W[k], W[piv] = W[piv], W[k]
                for i in range(n):
                    W[i][k], W[i][piv] = W[i][piv], W[i][k]
            d = W[k][k]
            if d > 0:
                n_pos += 1
            else:
                n_neg += 1
            for i in range(k + 1, n):
                if W[i][k] == 0:
                    continue
                mult = W[i][k] / d
                for j in range(i, n):
                    if W[k][j] == 0:
                        continue
                    W[i][j] -= mult * W[k][j]
                    if i != j:
                        W[j][i] = W[i][j]
            k += 1
            continue

        p1 = -1
        p2 = -1
        for i in range(k, n):
            for j in range(i + 1, n):
                if W[i][j] != 0:
                    p1, p2 = i, j
                    break
            if p1 != -1:
                break
        if p1 == -1:
            n_zero += n - k
            break
        if p1 != k:
            W[k], W[p1] = W[p1], W[k]
            for i in range(n):
                W[i][k], W[i][p1] = W[i][p1], W[i][k]
            if p2 == k:
                p2 = p1
        if p2 != k + 1:
            W[k + 1], W[p2] = W[p2], W[k + 1]
            for i in range(n):
                W[i][k + 1], W[i][p2] = W[i][p2], W[i][k + 1]
        b = W[k][k + 1]
        n_pos += 1
        n_neg += 1
        for i in range(k + 2, n):
            u0 = W[i][k]
            u1 = W[i][k + 1]
            if u0 == 0 and u1 == 0:
                continue
            c0 = u1 / b
            c1 = u0 / b
            for j in range(i, n):
                v0 = W[k][j]
                v1 = W[k + 1][j]
                if v0 == 0 and v1 == 0:
                    continue
                W[i][j] -= c0 * v0 + c1 * v1
                if i != j:
                    W[j][i] = W[i][j]
        k += 2
    return (n_pos, n_zero, n_neg)


def poly_norm_z(p):
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_prim_pos_z(p):
    out = poly_norm_z(p)
    if len(out) == 1 and out[0] == 0:
        return [0]
    g = 0
    for c in out:
        if c != 0:
            g = math.gcd(g, abs(c))
    if g > 1:
        out = [c // g for c in out]
    return out


def poly_deriv_z(p):
    if len(p) <= 1:
        return [0]
    return poly_norm_z([i * p[i] for i in range(1, len(p))])


def poly_prem_pos_z(a, b):
    """Sign-preserving positive-leading pseudo-remainder over Z."""
    r = poly_norm_z(a)
    b = poly_norm_z(b)
    require(not (len(b) == 1 and b[0] == 0), "Polynomial division by zero")
    db = len(b) - 1
    lc_b = b[db]
    scale_lc = abs(lc_b)
    neg_lc = lc_b < 0
    while len(r) - 1 >= db and not (len(r) == 1 and r[0] == 0):
        shift = (len(r) - 1) - db
        lc_r = r[-1]
        r = [c * scale_lc for c in r]
        factor = -lc_r if neg_lc else lc_r
        for i in range(db + 1):
            r[i + shift] -= factor * b[i]
        r = poly_prim_pos_z(r)
    return poly_prim_pos_z(r)


def poly_gcd_prim_z(a, b):
    u = poly_prim_pos_z(a)
    v = poly_prim_pos_z(b)
    while not (len(v) == 1 and v[0] == 0):
        r = poly_prem_pos_z(u, v)
        u, v = v, r
    u = poly_prim_pos_z(u)
    if u[-1] < 0:
        u = [-c for c in u]
    return u


def poly_exact_div_prim_z(a, b):
    r = poly_norm_z(a)
    b = poly_norm_z(b)
    db = len(b) - 1
    dr = len(r) - 1
    require(dr >= db, "poly_exact_div_prim_z degree error")
    q = [0] * (dr - db + 1)
    lc_b = b[db]
    abs_lc_b = abs(lc_b)
    for shift in range(dr - db, -1, -1):
        lc_r = r[db + shift]
        q = [c * abs_lc_b for c in q]
        r = [c * abs_lc_b for c in r]
        qterm = -lc_r if lc_b < 0 else lc_r
        q[shift] = qterm
        for i in range(db + 1):
            r[i + shift] -= qterm * b[i]
    r = poly_norm_z(r)
    require(len(r) == 1 and r[0] == 0, "Non-zero remainder in poly_exact_div_prim_z")
    return poly_prim_pos_z(q)


def poly_eval_sign_rat(p, x):
    p = poly_norm_z(p)
    deg = len(p) - 1
    if deg == 0:
        return 1 if p[0] > 0 else (-1 if p[0] < 0 else 0)
    n = x.numerator
    d = x.denominator
    n_pow = [1] * (deg + 1)
    d_pow = [1] * (deg + 1)
    for i in range(1, deg + 1):
        n_pow[i] = n_pow[i - 1] * n
        d_pow[i] = d_pow[i - 1] * d
    acc = 0
    for k in range(deg + 1):
        if p[k] != 0:
            acc += p[k] * n_pow[k] * d_pow[deg - k]
    return 1 if acc > 0 else (-1 if acc < 0 else 0)


def sturm_variations(signs):
    var = 0
    prev = 0
    for s in signs:
        if s == 0:
            continue
        if prev != 0 and s != prev:
            var += 1
        prev = s
    return var


def sturm_chain_sqf(sf):
    chain = [sf, poly_prim_pos_z(poly_deriv_z(sf))]
    while len(chain[-1]) > 1:
        rem = poly_prem_pos_z(chain[-2], chain[-1])
        if len(rem) == 1 and rem[0] == 0:
            break
        chain.append([-c for c in rem])
    return chain


def sturm_roots_open_interval(coeff_z, lo, hi):
    cur = poly_prim_pos_z(coeff_z)
    if len(cur) <= 1:
        return 0
    lin_lo = [-lo.numerator, lo.denominator]
    while len(cur) > 1 and poly_eval_sign_rat(cur, lo) == 0:
        cur = poly_exact_div_prim_z(cur, lin_lo)
    lin_hi = [-hi.numerator, hi.denominator]
    while len(cur) > 1 and poly_eval_sign_rat(cur, hi) == 0:
        cur = poly_exact_div_prim_z(cur, lin_hi)
    if len(cur) <= 1:
        return 0
    g = poly_gcd_prim_z(cur, poly_deriv_z(cur))
    sf = poly_exact_div_prim_z(cur, g) if len(g) > 1 else cur
    chain = sturm_chain_sqf(sf)
    slo = [poly_eval_sign_rat(poly, lo) for poly in chain]
    shi = [poly_eval_sign_rat(poly, hi) for poly in chain]
    cnt = sturm_variations(slo) - sturm_variations(shi)
    require(cnt >= 0, "Sturm variation count cannot be negative")
    return cnt


def sym_inertia_sturm(A):
    """Exact Faddeev-LeVerrier + multiplicity-aware Sturm inertia (n <= 5)."""
    n = len(A)
    require(1 <= n <= 5, "sym_inertia_sturm requires 1 <= n <= 5")
    char_c = [Fraction(0)] * (n + 1)
    char_c[0] = Fraction(1)
    B = [[Fraction(A[i][j]) for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        if k > 1:
            M = [
                [B[i][j] + (char_c[k - 1] if i == j else Fraction(0)) for j in range(n)]
                for i in range(n)
            ]
            B = [
                [sum(A[i][r] * M[r][j] for r in range(n)) for j in range(n)]
                for i in range(n)
            ]
        tr = sum(B[i][i] for i in range(n))
        char_c[k] = tr / Fraction(-k)

    lcm_d = 1
    for c in char_c:
        lcm_d = lcm_d * (c.denominator // math.gcd(lcm_d, c.denominator))
    pz = [0] * (n + 1)
    for k in range(n + 1):
        pz[n - k] = char_c[k].numerator * (lcm_d // char_c[k].denominator)
    pz = poly_prim_pos_z(pz)

    n_zero = 0
    while n_zero < len(pz) - 1 and pz[n_zero] == 0:
        n_zero += 1
    rem_p = pz[n_zero:]

    n_pos = 0
    n_neg = 0
    while len(rem_p) > 1:
        g = poly_gcd_prim_z(rem_p, poly_deriv_z(rem_p))
        sf = poly_exact_div_prim_z(rem_p, g) if len(g) > 1 else rem_p
        chain = sturm_chain_sqf(sf)
        s0 = [1 if poly[0] > 0 else (-1 if poly[0] < 0 else 0) for poly in chain]
        sp = [1 if poly[-1] > 0 else -1 for poly in chain]
        sn = [
            -(1 if poly[-1] > 0 else -1) if ((len(poly) - 1) & 1) else (1 if poly[-1] > 0 else -1)
            for poly in chain
        ]
        n_pos += sturm_variations(s0) - sturm_variations(sp)
        n_neg += sturm_variations(sn) - sturm_variations(s0)
        if len(g) <= 1:
            break
        rem_p = g
    require(n_pos + n_zero + n_neg == n, "Sturm inertia sum mismatch")
    return (n_pos, n_zero, n_neg)


def acpf_2bus_certify(v_sq, p_load, q_load, g_line, b_line):
    y2 = g_line * g_line + b_line * b_line
    if y2 <= 0 or v_sq <= 0:
        return "UNSAFE_PAST_NOSE"
    mid = y2 * v_sq - 2 * (g_line * p_load + b_line * q_load)
    disc = mid * mid - 4 * y2 * (p_load * p_load + q_load * q_load)
    if mid > 0 and disc > 0:
        return "SAFE_PRE_NOSE"
    if mid > 0 and disc == 0:
        return "SINGULAR_BOUNDARY"
    return "UNSAFE_PAST_NOSE"


def orbital_certify_cov(r0, v0, c2, Sigma, tau2, t0, t1):
    in_s = sym_inertia_ldlt(Sigma)
    require(in_s == (3, 0, 0), f"Orbital covariance Sigma not SPD: {in_s}")
    require(tau2 > 0 and t0 < t1, "Invalid orbital threshold or window")

    adj = [[Fraction(0)] * 3 for _ in range(3)]
    for i in range(3):
        r1 = 1 if i == 0 else 0
        r2 = 1 if i == 2 else 2
        for j in range(3):
            c1 = 1 if j == 0 else 0
            c2i = 1 if j == 2 else 2
            cof = Sigma[r1][c1] * Sigma[r2][c2i] - Sigma[r1][c2i] * Sigma[r2][c1]
            if (i + j) & 1:
                cof = -cof
            adj[j][i] = cof
    det = sum(Sigma[0][j] * adj[0][j] for j in range(3))
    require(det > 0, "Orbital covariance det <= 0")

    vecs = [r0, v0, c2]
    pc = [Fraction(0)] * 5
    for a in range(3):
        for b in range(3):
            k = a + b
            for i in range(3):
                if vecs[a][i] == 0:
                    continue
                for j in range(3):
                    if vecs[b][j] == 0 or adj[i][j] == 0:
                        continue
                    pc[k] += vecs[a][i] * adj[i][j] * vecs[b][j]
    pc[0] -= tau2 * det

    lcm_d = 1
    for c in pc:
        lcm_d = lcm_d * (c.denominator // math.gcd(lcm_d, c.denominator))
    coeff_z = [c.numerator * (lcm_d // c.denominator) for c in pc]
    coeff_z = poly_norm_z(coeff_z)

    s0 = poly_eval_sign_rat(coeff_z, t0)
    s1 = poly_eval_sign_rat(coeff_z, t1)
    if s0 <= 0 or s1 <= 0:
        return "UNSAFE_BREACH"
    n_roots = sturm_roots_open_interval(coeff_z, t0, t1)
    if n_roots > 0:
        return "UNSAFE_BREACH"
    return "SAFE_CONTINUOUS_WINDOW"


def dc_mmatrix_certify(n_bus, edges, parents):
    require(n_bus >= 2 and len(edges) >= n_bus - 1, "Invalid DC M-matrix dimensions")
    edge_set = set()
    for u, v, w in edges:
        require(0 <= u < n_bus and 0 <= v < n_bus and u != v, "Invalid edge endpoint")
        require(w > 0, "Non-positive edge weight in DC M-matrix")
        edge_set.add((u, v))
        edge_set.add((v, u))
    require(parents[0] == 0, "Root bus 0 must have parent 0")
    for v in range(1, n_bus):
        p = parents[v]
        require(0 <= p < n_bus and p != v, "Invalid parent index")
        require((v, p) in edge_set, "Parent pointer is not a graph edge")
        cur = v
        steps = 0
        while cur != 0 and steps < n_bus:
            cur = parents[cur]
            steps += 1
        require(cur == 0, "Parent pointers contain a cycle")
    return "SAFE_SPD"


def verify_griddef_exact(n_bus, base_edges, parents, target_u, target_v, x_sol):
    dc_mmatrix_certify(n_bus, base_edges, parents)
    require(0 <= target_u < n_bus and 0 <= target_v < n_bus and target_u != target_v, "Invalid corridor")
    require(x_sol[0] == 0, "Slack bus potential x_sol[0] must be 0")
    res = [Fraction(0)] * n_bus
    for u, v, w in base_edges:
        flux = w * (x_sol[u] - x_sol[v])
        if u > 0:
            res[u] += flux
        if v > 0:
            res[v] -= flux
    for i in range(1, n_bus):
        exp = Fraction(1) if i == target_u else (Fraction(-1) if i == target_v else Fraction(0))
        require(res[i] == exp, f"H0 * x_sol mismatch at bus {i}")
    r_eff = x_sol[target_u] - x_sol[target_v]
    require(r_eff > 0, "Non-positive R_eff")
    return r_eff


# ===========================================================================
# Sparse Exact Rational Solver & Power-Grid Topology Builders
# ===========================================================================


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


def build_bfs_parents(n_bus, edges):
    adj = [[] for _ in range(n_bus)]
    for u, v, _ in edges:
        adj[u].append(v)
        adj[v].append(u)
    parents = [-1] * n_bus
    parents[0] = 0
    queue = [0]
    head = 0
    while head < len(queue):
        u = queue[head]
        head += 1
        for v in sorted(adj[u]):
            if parents[v] == -1:
                parents[v] = u
                queue.append(v)
    require(all(p != -1 for p in parents), "Grid base graph is disconnected")
    return parents


def solve_laplacian_exact(n_bus, base_edges, target_u, target_v):
    """Exact sparse rational solve for reduced grounded Laplacian H0 * x = e_u - e_v."""
    n = n_bus - 1
    rows = [dict() for _ in range(n)]
    rhs = [Fraction(0)] * n
    for u, v, w in base_edges:
        if u > 0:
            rows[u - 1][u - 1] = rows[u - 1].get(u - 1, Fraction(0)) + w
        if v > 0:
            rows[v - 1][v - 1] = rows[v - 1].get(v - 1, Fraction(0)) + w
        if u > 0 and v > 0:
            rows[u - 1][v - 1] = rows[u - 1].get(v - 1, Fraction(0)) - w
            rows[v - 1][u - 1] = rows[v - 1].get(u - 1, Fraction(0)) - w
    if target_u > 0:
        rhs[target_u - 1] = Fraction(1)
    if target_v > 0:
        rhs[target_v - 1] = Fraction(-1)

    # Sparse Gaussian elimination with minimum-degree pivot selection
    col_perm = list(range(n))
    used_rows = [False] * n
    pivot_order = []
    for _ in range(n):
        best_r = -1
        best_c = -1
        best_deg = 10**9
        for r in range(n):
            if used_rows[r]:
                continue
            deg = len(rows[r])
            if deg < best_deg:
                # Choose diagonal if present, else smallest key
                cand_c = r if r in rows[r] else min(rows[r].keys())
                best_deg = deg
                best_r = r
                best_c = cand_c
                if deg <= 2:
                    break
        require(best_r != -1 and rows[best_r].get(best_c, 0) != 0, "Singular reduced Laplacian")
        used_rows[best_r] = True
        pivot_order.append((best_r, best_c))
        piv_val = rows[best_r][best_c]
        piv_row = rows[best_r]
        piv_rhs = rhs[best_r]
        for r in range(n):
            if used_rows[r] or best_c not in rows[r]:
                continue
            factor = rows[r].pop(best_c) / piv_val
            if factor == 0:
                continue
            rhs[r] -= factor * piv_rhs
            target_row = rows[r]
            for c, val in piv_row.items():
                if c == best_c:
                    continue
                nv = target_row.get(c, Fraction(0)) - factor * val
                if nv == 0:
                    target_row.pop(c, None)
                else:
                    target_row[c] = nv
    _ = col_perm
    sol_red = [Fraction(0)] * n
    for r, c in reversed(pivot_order):
        acc = rhs[r]
        for col, val in rows[r].items():
            if col != c:
                acc -= val * sol_red[col]
        sol_red[c] = acc / rows[r][c]
    return [Fraction(0)] + sol_red


def build_all_grids():
    """Construct exact binary64 base grids for IEEE 14/30 (canonical) and 57/118 (meshed).

    Each grid places a realistic stiff substation tie (B_tx = 2^24 pu) 1 hop away from
    the stressed corridor (target_u, target_v) so corridor matrix entries retain full
    binary64 resolution (2^-46) while global spectral condition number triggers realistic
    Schur/eigensolver blind zones approaching collapse.
    """
    specs = [
        ("IEEE14", 14, IEEE14_EDGES, (8, 13), (3, 6), 24),
        ("IEEE30", 30, IEEE30_EDGES, (9, 20), (5, 8), 24),
        ("IEEE57", 57, make_mesh_topology(57), (15, 18), (12, 13), 24),
        ("IEEE118", 118, make_mesh_topology(118), (30, 33), (27, 28), 24),
    ]
    grids = []
    for gid, n_bus, raw_edges, corridor, stiff_edge, stiff_pow in specs:
        cu, cv = corridor
        su, sv = stiff_edge
        base_edges = []
        for idx, (u, v) in enumerate(raw_edges):
            if (u == cu and v == cv) or (u == cv and v == cu):
                continue
            if (u == su and v == sv) or (u == sv and v == su):
                w = Fraction(1 << stiff_pow)
            else:
                w = Fraction(2 + ((idx * 5 + u + v) % 7))
            require(is_exact_bin64(w), f"Grid edge weight not exact bin64 in {gid}")
            base_edges.append((u, v, w))
        parents = build_bfs_parents(n_bus, base_edges)
        x_sol = solve_laplacian_exact(n_bus, base_edges, cu, cv)
        r_eff = verify_griddef_exact(n_bus, base_edges, parents, cu, cv, x_sol)
        grids.append({
            "id": gid,
            "n_bus": n_bus,
            "base_edges": base_edges,
            "parents": parents,
            "target_u": cu,
            "target_v": cv,
            "x_sol": x_sol,
            "r_eff": r_eff,
            "stiff_pow": stiff_pow,
        })
    return grids


# ===========================================================================
# Suite Generators (10,600 Deterministic Exact Binary64 Cases)
# ===========================================================================


def pack_lower_tri(A):
    n = len(A)
    out = []
    for i in range(n):
        for j in range(i + 1):
            require(is_exact_bin64(A[i][j]), f"Dense entry ({i},{j}) not exact bin64")
            out.append(fmt_rat(A[i][j]))
    return out


def make_schur3_case(rng, idx, want_spd):
    """3x3 graded non-square rank-1 + coupled Schur binary64 cliff matrix."""
    p = rng.choice([3, 5, 7, 11])
    v0 = rng.randint(10000, 16000)
    v1 = rng.randint(100, 240)
    v = [v0, v1, 1]
    c = Fraction(p * (1 << 26))
    d1 = 16
    e12 = 4
    # Exact Schur complement of A[0][0] is S = [[16, 4], [4, f_val]], boundary f_star = 1.
    f_star = Fraction(1)
    step_lsb = -20
    shift_ticks = rng.choice([1, 2, 4, 8, 16])
    f_val = f_star + Fraction(shift_ticks, 1 << (-step_lsb)) if want_spd else f_star - Fraction(shift_ticks, 1 << (-step_lsb))
    S = [
        [Fraction(d1), Fraction(e12)],
        [Fraction(e12), f_val],
    ]
    A = [[Fraction(0)] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            val = c * Fraction(v[i] * v[j])
            if i >= 1 and j >= 1:
                val += S[i - 1][j - 1]
            A[i][j] = val
    inertia = sym_inertia_ldlt(A)
    verdict = "SAFE_SPD" if inertia[2] == 0 and inertia[1] == 0 else "UNSAFE_UNSTABLE"
    require((verdict == "SAFE_SPD") == want_spd, "S1_SCHUR3 sign mismatch")
    cid = f"S1_SCHUR3_{idx:04d}"
    return (cid, "S1_SCHUR3", "SYM", (3, verdict, inertia, pack_lower_tri(A)))


H4 = [
    [1, 1, 1, 1],
    [1, -1, 1, -1],
    [1, 1, -1, -1],
    [1, -1, -1, 1],
]


def make_had4_case(rng, idx, want_spd):
    """4x4 fully-dense ungraded Hadamard-conjugated coupled-mode binary64 cliff matrix."""
    # A = (H4/2) * block_diag(d0, d1, [[d2, e], [e, f_val]]) * (H4/2).
    # Every entry has magnitude ~ p * 2^47 (MSB <= 49) and LSB >= -2 (<= 52 bits -> exact bin64),
    # while the coupled (2,3) block has f_star = e^2 / d2 = d2 * k^2 and lambda_min ~ +-1 / (1 + k^2) << u * ||A||.
    p = rng.choice([5, 7])
    d0 = p * (1 << 49) + 4 * rng.randint(1, 1024)
    d1 = (1 << 26) + 4 * rng.randint(1, 1024)
    d2 = 4 * rng.choice([1, 2, 3, 4])
    k = rng.randint(16, 31)
    e = d2 * k
    f_star = d2 * k * k
    delta = 1 if want_spd else -1
    f_val = f_star + delta
    M = [
        [Fraction(d0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(d1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(d2), Fraction(e)],
        [Fraction(0), Fraction(0), Fraction(e), Fraction(f_val)],
    ]
    A = [[Fraction(0)] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            s = Fraction(0)
            for a in range(4):
                for b in range(4):
                    if M[a][b] != 0:
                        s += Fraction(H4[i][a] * H4[j][b]) * M[a][b]
            A[i][j] = s / Fraction(4)
    inertia = sym_inertia_ldlt(A)
    verdict = "SAFE_SPD" if inertia[2] == 0 and inertia[1] == 0 else "UNSAFE_UNSTABLE"
    require((verdict == "SAFE_SPD") == want_spd, "S1_HAD4 sign mismatch")
    cid = f"S1_HAD4_{idx:04d}"
    return (cid, "S1_HAD4", "SYM", (4, verdict, inertia, pack_lower_tri(A)))


def make_coup5_case(rng, idx, want_spd):
    """5x5 graded non-square rank-1 + coupled tridiagonal Schur cliff matrix."""
    p = rng.choice([3, 5, 7, 11])
    v0 = rng.randint(10000, 16000)
    v1 = rng.randint(100, 240)
    v2 = rng.randint(20, 60)
    v3 = rng.randint(4, 16)
    v = [v0, v1, v2, v3, 1]
    c = Fraction(p * (1 << 26))
    d1 = 16
    d2 = 16
    d3 = 16
    e12 = 4
    e23 = 4
    e34 = 4
    p1 = Fraction(d1)
    p2 = Fraction(d2) - Fraction(e12 * e12) / p1
    p3 = Fraction(d3) - Fraction(e23 * e23) / p2
    require(p1 > 0 and p2 > 0 and p3 > 0, "5x5 upper block not SPD")
    s4_star = Fraction(e34 * e34) / p3
    step_lsb = -20
    q_fl = floor_div_pow2(s4_star, step_lsb)
    shift_ticks = rng.choice([1, 2, 4, 8, 16])
    s4_val = Fraction(q_fl + 1 + shift_ticks, 1 << 20) if want_spd else Fraction(q_fl - shift_ticks, 1 << 20)
    S = [
        [Fraction(d1), Fraction(e12), Fraction(0), Fraction(0)],
        [Fraction(e12), Fraction(d2), Fraction(e23), Fraction(0)],
        [Fraction(0), Fraction(e23), Fraction(d3), Fraction(e34)],
        [Fraction(0), Fraction(0), Fraction(e34), s4_val],
    ]
    A = [[Fraction(0)] * 5 for _ in range(5)]
    for i in range(5):
        for j in range(5):
            val = c * Fraction(v[i] * v[j])
            if i >= 1 and j >= 1:
                val += S[i - 1][j - 1]
            A[i][j] = val
    inertia = sym_inertia_ldlt(A)
    verdict = "SAFE_SPD" if inertia[2] == 0 and inertia[1] == 0 else "UNSAFE_UNSTABLE"
    require((verdict == "SAFE_SPD") == want_spd, "S1_COUP5 sign mismatch")
    cid = f"S1_COUP5_{idx:04d}"
    return (cid, "S1_COUP5", "SYM", (5, verdict, inertia, pack_lower_tri(A)))


TUBE_BIN_DELTAS = [
    Fraction(1, 1 << 20),  # B00: 2^-20 (deep inside LAPACK + unanimous flip core)
    Fraction(1, 1 << 19),  # B01: 2^-19
    Fraction(1, 1 << 18),  # B02: 2^-18
    Fraction(1, 1 << 17),  # B03: 2^-17
    Fraction(1, 1 << 16),  # B04: 2^-16 (LAPACK flip decay boundary)
    Fraction(1, 1 << 14),  # B05: 2^-14
    Fraction(1, 1 << 8),   # B06: 2^-8  (inside certified Rump escalation tube)
    Fraction(1, 1),        # B07: 2^0
    Fraction(16, 1),       # B08: 2^4   (approaching Rump shift alpha ~ 35..135)
    Fraction(64, 1),       # B09: 2^6   (crossing Rump escalation boundary)
    Fraction(256, 1),      # B10: 2^8   (exiting Rump escalation boundary)
    Fraction(1024, 1),     # B11: 2^10  (cleanly outside tube -> 0% escalation)
]


def make_tube_case(rng, bin_idx, local_idx, want_spd):
    """4x4 graded coupled Schur cliff parameterized across 12 log-spaced Wilkinson-tube bins."""
    p = rng.choice([3, 5, 7])
    v0 = rng.randint(10000, 16000)
    v1 = rng.randint(100, 240)
    v2 = rng.randint(10, 40)
    v = [v0, v1, v2, 1]
    c = Fraction(p * (1 << 26))
    delta = TUBE_BIN_DELTAS[bin_idx]
    base_d = max(16, int(2 * delta) if delta >= 8 else 16)
    p1 = Fraction(base_d)
    p2 = Fraction(base_d) - Fraction(16) / p1
    f_star = Fraction(16) / p2
    q_fl = floor_div_pow2(f_star, -20)
    if want_spd:
        f_val = Fraction(q_fl + 1, 1 << 20) + delta
    else:
        f_val = Fraction(q_fl, 1 << 20) - delta
    S = [
        [Fraction(base_d), Fraction(4), Fraction(0)],
        [Fraction(4), Fraction(base_d), Fraction(4)],
        [Fraction(0), Fraction(4), f_val],
    ]
    A = [[Fraction(0)] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            val = c * Fraction(v[i] * v[j])
            if i >= 1 and j >= 1:
                val += S[i - 1][j - 1]
            A[i][j] = val
    inertia = sym_inertia_ldlt(A)
    verdict = "SAFE_SPD" if inertia[2] == 0 and inertia[1] == 0 else "UNSAFE_UNSTABLE"
    require((verdict == "SAFE_SPD") == want_spd, "S1_TUBE sign mismatch")
    cid = f"S1_TUBE_B{bin_idx:02d}_{local_idx:03d}"
    return (cid, "S1_TUBE", "SYM", (4, verdict, inertia, pack_lower_tri(A)))


def make_grid_continuation_cases(gd, suite_name, n_cases):
    """Generate 200-step Kuramoto corridor continuation curve across w* = -1/R_eff."""
    # Corridor diagonals are O(10) (< 2^6), so 2^-46 ticks guarantee diag_u + w_edge fits in <= 52 bits (exact bin64)!
    exp_lsb = -46
    w_star = -Fraction(1) / gd["r_eff"]
    q_fl = floor_div_pow2(w_star, exp_lsb)  # q_fl * 2^exp_lsb <= w_star < (q_fl+1)*2^exp_lsb
    step_unit = Fraction(1, 1 << (-exp_lsb))

    # Build symmetric log-spaced + fine-tick offsets around w_star spanning 14 orders of magnitude (2^-46 to ~0.25):
    half = n_cases // 2
    offsets = [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64]
    cur = 96
    max_off = 1 << 44  # 0.25
    while len(offsets) < half:
        offsets.append(min(cur, max_off))
        nxt = (cur * 135) // 100
        if nxt <= cur:
            nxt = cur + 1
        cur = min(nxt, max_off)
    offsets = sorted(set(offsets))
    extra = 5
    while len(offsets) < half:
        if extra not in offsets:
            offsets.append(extra)
        extra += 2
    offsets = sorted(offsets)[:half]

    cases = []
    idx = 0
    # Pre-collapse approach (large safe margin down to 1 tick above w_star)
    for off in reversed(offsets):
        w = Fraction(q_fl + off) * step_unit
        if w <= w_star:
            w += step_unit
        require(is_exact_bin64(w), "Continuation w_edge not exact bin64")
        kron = Fraction(1) + w * gd["r_eff"]
        require(kron > 0, "Expected SAFE_SPD in pre-collapse sweep")
        cid = f"{suite_name}_{idx:04d}"
        cases.append((cid, suite_name, "KRON", (gd["id"], "SAFE_SPD", fmt_rat(w))))
        idx += 1
    # Past-collapse departure (1 tick below w_star down to large unstable margin)
    for off in offsets:
        w = Fraction(q_fl - (off - 1)) * step_unit
        if w >= w_star:
            w -= step_unit
        require(is_exact_bin64(w), "Continuation w_edge not exact bin64")
        kron = Fraction(1) + w * gd["r_eff"]
        require(kron < 0, "Expected UNSAFE_UNSTABLE in post-collapse sweep")
        cid = f"{suite_name}_{idx:04d}"
        cases.append((cid, suite_name, "KRON", (gd["id"], "UNSAFE_UNSTABLE", fmt_rat(w))))
        idx += 1
    return cases


def make_acpf2_cases(n_cases):
    """200-step 2-bus rectangular AC-PF nose continuation across irrational P_max.

    With V1^2 = 1, G = 1, B = 8, Q = 1/4: Y2 = 65, Y2*V1^2 - 2*B*Q = 61, and
    Y2*V1^2 - 4*B*Q = 57 (square-free), so P_max = (-61 + 65*sqrt(57)) / 128 ~ 3.35752...
    is irrational.
    """
    v_sq = Fraction(1)
    q_load = Fraction(1, 4)
    g_line = Fraction(1)
    b_line = Fraction(8)
    scale = 1 << 50
    lo_int = 3 * scale
    hi_int = 4 * scale
    while hi_int - lo_int > 1:
        mid_int = (lo_int + hi_int) >> 1
        p_mid = Fraction(mid_int, scale)
        if acpf_2bus_certify(v_sq, p_mid, q_load, g_line, b_line) == "SAFE_PRE_NOSE":
            lo_int = mid_int
        else:
            hi_int = mid_int
    # lo_int / 2^50 is SAFE_PRE_NOSE, hi_int / 2^50 is UNSAFE_PAST_NOSE!
    half = n_cases // 2
    # Span 14 orders of magnitude: 1 ULP (2^-50 ~ 8.9e-16) through NR phantom window (1e-12..1e-7) to ~0.25 pu
    ticks = [1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64]
    cur = 96
    max_tick = 1 << 48  # 0.25 pu so p stays strictly in [3.0, 3.8] (52-bit exact bin64!)
    while len(ticks) < half:
        ticks.append(min(cur, max_tick))
        nxt = (cur * 136) // 100
        if nxt <= cur:
            nxt = cur + 1
        cur = min(nxt, max_tick)
        if ticks[-1] == max_tick and len(ticks) < half:
            # Spread remaining linearly below max_tick if capped
            ticks[-1] = max_tick - (half - len(ticks)) * (1 << 40)
    ticks = sorted(set(ticks))
    # Guarantee exact count == half
    extra = 5
    while len(ticks) < half:
        if extra not in ticks:
            ticks.append(extra)
        extra += 2
    ticks = sorted(ticks)[:half]

    cases = []
    idx = 0
    for tk in reversed(ticks):
        p = Fraction(lo_int - (tk - 1), scale)
        require(is_exact_bin64(p), "ACPF2 pre-nose p not exact bin64")
        v = acpf_2bus_certify(v_sq, p, q_load, g_line, b_line)
        require(v == "SAFE_PRE_NOSE", "ACPF2 expected SAFE_PRE_NOSE")
        cid = f"S2_ACPF2_{idx:04d}"
        cases.append((cid, "S2_ACPF2", "ACPF2", (v, [fmt_rat(v_sq), fmt_rat(p), fmt_rat(q_load), fmt_rat(g_line), fmt_rat(b_line)])))
        idx += 1
    for tk in ticks:
        p = Fraction(hi_int + (tk - 1), scale)
        require(is_exact_bin64(p), "ACPF2 past-nose p not exact bin64")
        v = acpf_2bus_certify(v_sq, p, q_load, g_line, b_line)
        require(v == "UNSAFE_PAST_NOSE", "ACPF2 expected UNSAFE_PAST_NOSE")
        cid = f"S2_ACPF2_{idx:04d}"
        cases.append((cid, "S2_ACPF2", "ACPF2", (v, [fmt_rat(v_sq), fmt_rat(p), fmt_rat(q_load), fmt_rat(g_line), fmt_rat(b_line)])))
        idx += 1
    return cases


def make_anisotropic_sigma(rng, extreme):
    """Build exact binary64 anisotropic SPD 3x3 covariance Sigma = L * D * L^T."""
    if not extreme:
        # Moderate realistic orbital anisotropy (kappa ~ 10^6 - 10^8)
        d0 = Fraction(1 << rng.choice([20, 22, 24]))
        d1 = Fraction(1 << rng.choice([10, 12, 14]))
        d2 = Fraction(1 << rng.choice([0, 2, 4]))
        l10 = Fraction(rng.choice([-1, 1]), rng.choice([2, 4]))
        l20 = Fraction(rng.choice([-1, 1]), rng.choice([4, 8]))
        l21 = Fraction(rng.choice([-1, 1]), rng.choice([2, 4]))
    else:
        # Extreme non-power-of-2 orbital pancake/cigar ellipsoid (kappa ~ 10^14):
        # non-dyadic p0, p1 and non-unit-power-of-2 L entries prevent exact float64 inversion.
        p0 = rng.choice([3, 5, 7])
        p1 = rng.choice([3, 5, 7])
        d0 = Fraction(p0 * (1 << 44))
        d1 = Fraction(p1 * (1 << 22))
        d2 = Fraction(1)
        l10 = Fraction(rng.choice([-1, 1]) * 3, 4)
        l20 = Fraction(rng.choice([-1, 1]) * 5, 8)
        l21 = Fraction(rng.choice([-1, 1]) * 7, 8)

    L = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [l10, Fraction(1), Fraction(0)],
        [l20, l21, Fraction(1)],
    ]
    D = [d0, d1, d2]
    S = [[Fraction(0)] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            S[i][j] = sum(L[i][k] * D[k] * L[j][k] for k in range(3))
            require(is_exact_bin64(S[i][j]), "Orbital Sigma entry not exact bin64")
    return S, L, D


def make_orbital_case(rng, idx, regime, deg, stratum):
    """Construct exact binary64 orbital conjunction trajectory in LEO/MEO/GEO.

    strata:
      0 = clear safe passage (SAFE_CONTINUOUS_WINDOW)
      1 = clear macroscopic breach visible on 1Hz grid (UNSAFE_BREACH)
      2 = sub-second interior breach missed by 1Hz grid (UNSAFE_BREACH)
      3 = anisotropic/ECI cliff grazing SAFE (SAFE_CONTINUOUS_WINDOW)
      4 = anisotropic/ECI cliff grazing BREACH (UNSAFE_BREACH)
    """
    t0 = Fraction(0)
    t1 = Fraction(10)
    tau2 = Fraction(1)

    if regime == "LEO":
        eci_scale = 1 << 23  # ~8,388 km ECI
        v_base = 8000
    elif regime == "MEO":
        eci_scale = (1 << 24) + (1 << 23)  # ~25,165 km ECI
        v_base = 4000
    else:
        eci_scale = (1 << 25) + (1 << 23)  # ~41,943 km ECI
        v_base = 2000

    eci = [
        Fraction(eci_scale + rng.randint(-500000, 500000)),
        Fraction(eci_scale // 2 + rng.randint(-500000, 500000)),
        Fraction(eci_scale // 4 + rng.randint(-200000, 200000)),
    ]

    extreme = stratum in (3, 4)
    S, L, D = make_anisotropic_sigma(rng, extreme)

    # Choose closest-approach time t_star in [0, 10]
    if stratum == 2:
        # Strictly halfway between 1Hz integer ticks: t_star = k + 1/2
        t_star = Fraction(2 * rng.randint(1, 8) + 1, 2)
    else:
        t_star = Fraction(rng.randint(2, 8)) if stratum == 1 else Fraction(2 * rng.randint(1, 8) + 1, 2)

    # Build local-frame closest-approach vector z_star = L^{-1} r(t_star) so r(t_star)^T S^{-1} r(t_star) = sum z_k^2 / D_k!
    # Notice: since L is unit lower triangular with exact dyadic entries, r_star = L * z_star is exact dyadic!
    # Pick radial component along D[2] (tightest axis, sigma_R = sqrt(D[2]) in {1, 2, 4} m!)
    # and velocity along the same tight axis (or mixed) so r(t) = r_star + v0*(t - t_star) + c2*(t - t_star)^2!
    d2_int = int(D[2])
    if d2_int == 1:
        sig2 = Fraction(1)
    elif d2_int == 2:
        sig2 = Fraction(1)  # z2^2 / 2
    elif d2_int == 4:
        sig2 = Fraction(2)
    else:
        sig2 = Fraction(4)

    if stratum == 0:
        # Clear safe: z2 = 4*sig2 -> d^2 >= 16 >> 1
        z_star = [Fraction(rng.randint(-16, 16)), Fraction(rng.randint(-8, 8)), 4 * sig2]
        vz = [Fraction(rng.choice([-1, 1]) * (v_base // 4)), Fraction(rng.choice([-1, 1]) * 64), Fraction(0)]
    elif stratum == 1:
        # Clear breach at integer t_star: z_star = 0 -> d^2(t_star) = 0 < 1
        z_star = [Fraction(0), Fraction(0), Fraction(0)]
        vz = [Fraction(rng.choice([-1, 1]) * (v_base // 2)), Fraction(rng.choice([-1, 1]) * 64), Fraction(rng.choice([-1, 1]) * 16)]
    elif stratum == 2:
        # Sub-second interior breach: at t_star = k + 1/2, z_star = 0 (breach!),
        # while at |t - t_star| >= 1/2, velocity vz[2] = 16*sig2 -> |z2(t_tick)| >= 8*sig2 -> d^2 >= 64 >> 1!
        z_star = [Fraction(0), Fraction(0), Fraction(0)]
        vz = [Fraction(rng.choice([-1, 1]) * v_base), Fraction(rng.choice([-1, 1]) * 256), Fraction(rng.choice([-1, 1]) * 16) * sig2]
    elif stratum in (3, 4):
        # Grazing SAFE (stratum 3) or BREACH (stratum 4) cliff on extreme anisotropic ellipsoid.
        # Non-zero along-track + cross-track coordinates z0 = +-2^22, z1 = +-2^11 couple the
        # ill-conditioned 10^14 covariance inverse into the tight radial threshold d^2 = 1 +- eps.
        p0 = int(D[0]) >> 44
        p1 = int(D[1]) >> 22
        rem = Fraction(1) - Fraction(1, p0) - Fraction(1, p1)
        require(rem > 0, "Orbital extreme ellipsoid rem <= 0")
        q_fl = math.isqrt((rem.numerator << 40) // rem.denominator)
        tick = rng.choice([1, 4, 16, 64])
        z2 = Fraction(q_fl + 1 + tick, 1 << 20) if stratum == 3 else Fraction(q_fl - tick, 1 << 20)
        s0 = rng.choice([-1, 1])
        s1 = rng.choice([-1, 1])
        z_star = [Fraction(s0 * (1 << 22)), Fraction(s1 * (1 << 11)), z2]
        # Exact D^{-1}-orthogonal velocity (z_star^T D^{-1} vz == 0) so t_star is the exact global minimum!
        kv = rng.choice([1, 2])
        vz = [Fraction(s0 * p0 * (1 << 11) * kv), Fraction(-s1 * p1 * kv), Fraction(0)]

    if deg == 4:
        # Add realistic gravity-gradient curvature along radial/cross-track so r(t) is degree 2 -> P(t) degree 4!
        # On strata 0 and 3/4, pure positive radial curvature preserves t_star as exact global minimum.
        if stratum in (0, 3, 4):
            az = [Fraction(0), Fraction(0), Fraction(1, 8)]
        else:
            az = [Fraction(rng.choice([-1, 1]), 2), Fraction(rng.choice([-1, 1]), 4), Fraction(1, 8)]
    else:
        az = [Fraction(0), Fraction(0), Fraction(0)]

    # Expand z(t) = z_star + vz*(t - t_star) + az*(t - t_star)^2 into power basis z0 + zv*t + zc2*t^2
    z0 = [z_star[k] - vz[k] * t_star + az[k] * t_star * t_star for k in range(3)]
    zv = [vz[k] - 2 * az[k] * t_star for k in range(3)]
    zc2 = list(az)

    # Transform back to ECI relative frame: r(t) = L * z(t)
    r0 = [sum(L[i][k] * z0[k] for k in range(3)) for i in range(3)]
    v0 = [sum(L[i][k] * zv[k] for k in range(3)) for i in range(3)]
    c2 = [sum(L[i][k] * zc2[k] for k in range(3)) for i in range(3)]

    # Verify all 21 numbers AND (eci + r0) are exact binary64!
    all_vals = [t0, t1, tau2] + eci + r0 + v0 + c2 + [S[0][0], S[0][1], S[0][2], S[1][1], S[1][2], S[2][2]]
    for val in all_vals:
        require(is_exact_bin64(val), f"Orbital entry not exact bin64: {val}")
    for k in range(3):
        require(is_exact_bin64(eci[k] + r0[k]), "Orbital ECI + r0 not exact bin64")

    verdict = orbital_certify_cov(r0, v0, c2, S, tau2, t0, t1)
    if stratum in (0, 3):
        require(verdict == "SAFE_CONTINUOUS_WINDOW", f"Orbital stratum {stratum} expected SAFE")
    else:
        require(verdict == "UNSAFE_BREACH", f"Orbital stratum {stratum} expected BREACH")

    cid = f"S3_ORB_{regime}_D{deg}_ST{stratum}_{idx:04d}"
    return (cid, "S3_ORB", "ORB", (regime, deg, verdict, [fmt_rat(v) for v in all_vals]))


def make_ctrl_spd_case(rng, idx):
    """Well-conditioned symmetric SPD matched null control (n in {3,4,5,8})."""
    n = [3, 4, 5, 8][idx % 4]
    # Build A = L * D * L^T with small integer L and D_ii in [8, 32] -> kappa <= 200
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i):
            L[i][j] = Fraction(rng.randint(-2, 2), 2)
    D = [Fraction(rng.randint(8, 32)) for _ in range(n)]
    A = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            A[i][j] = sum(L[i][k] * D[k] * L[j][k] for k in range(n))
    inertia = sym_inertia_ldlt(A)
    require(inertia == (n, 0, 0), "S4_CTRL_SPD not SPD")
    cid = f"S4_CTRL_SPD_{idx:04d}"
    return (cid, "S4_CTRL_SPD", "SYM", (n, "SAFE_SPD", inertia, pack_lower_tri(A)))


def make_ctrl_ind_case(rng, idx):
    """Well-conditioned symmetric indefinite matched null control (n in {3,4,5,8})."""
    n = [3, 4, 5, 8][idx % 4]
    if idx % 2 == 0:
        # Negative-diagonal branch (tests Tier-1 O(n) exact negative witness)
        L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i):
                L[i][j] = Fraction(rng.randint(-1, 1), 2)
        D = [Fraction(rng.randint(4, 16)) for _ in range(n)]
        D[0] = Fraction(-rng.randint(4, 16))
        A = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                A[i][j] = sum(L[i][k] * D[k] * L[j][k] for k in range(n))
    else:
        # Positive-diagonal indefinite branch (tests Tier-1 Schur Rayleigh negative witness!)
        L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i):
                L[i][j] = Fraction(rng.randint(-1, 1), 2)
        D = [Fraction(rng.randint(8, 16)) for _ in range(n)]
        # Make last pivot negative while adding strong positive L_{n-1, 0} so A_{n-1,n-1} > 0!
        L[n - 1][0] = Fraction(2)
        D[n - 1] = Fraction(-rng.randint(2, 6))
        A = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                A[i][j] = sum(L[i][k] * D[k] * L[j][k] for k in range(n))
        require(all(A[i][i] > 0 for i in range(n)), "Expected positive diagonals on odd S4_CTRL_IND")
    inertia = sym_inertia_ldlt(A)
    require(inertia[2] > 0, "S4_CTRL_IND not indefinite")
    cid = f"S4_CTRL_IND_{idx:04d}"
    return (cid, "S4_CTRL_IND", "SYM", (n, "UNSAFE_UNSTABLE", inertia, pack_lower_tri(A)))


def make_s4_dcmat_cases(grids):
    """200 positive-weight DC M-matrix matched null controls (50 per grid)."""
    cases = []
    idx = 0
    for gd in grids:
        for k in range(50):
            w_pos = Fraction(1 + (k % 16), 1)
            cid = f"S4_DCMAT_{gd['id']}_{idx:04d}"
            cases.append((cid, "S4_DCMAT", "DCMAT", (gd["id"], "SAFE_SPD", fmt_rat(w_pos))))
            idx += 1
    return cases


def make_s5_latency_cases(ieee30_grid):
    """1,000-case IEEE-30 (29x29) operational stream: 975 interior + 25 (2.5%) cliffs."""
    gd = ieee30_grid
    exp_lsb = -46
    w_star = -Fraction(1) / gd["r_eff"]
    q_fl = floor_div_pow2(w_star, exp_lsb)
    step_unit = Fraction(1, 1 << (-exp_lsb))

    cases = []
    # 25 cliffs placed evenly every 40th case deep inside the float64 blind zone (1..16 ticks of 2^-46!)
    cliff_positions = set(range(19, 1000, 40))
    require(len(cliff_positions) == 25, "Expected exactly 25 cliff slots in S5_LATENCY")
    cliff_idx = 0
    for i in range(1000):
        if i in cliff_positions:
            tick = 1 + (cliff_idx % 8)
            want_spd = (cliff_idx % 2 == 0)
            if want_spd:
                w = Fraction(q_fl + tick) * step_unit
                if w <= w_star:
                    w += step_unit
                verdict = "SAFE_SPD"
            else:
                w = Fraction(q_fl - (tick - 1)) * step_unit
                if w >= w_star:
                    w -= step_unit
                verdict = "UNSAFE_UNSTABLE"
            cliff_idx += 1
        else:
            # 975 interior operational states: 950 clearly safe (+0.05..+8.0 above w_star),
            # 25 clearly unstable (-0.25..-2.0 below w_star)
            if i % 39 == 0:
                delta = Fraction(20 + (i % 100), 64)
                w = Fraction(q_fl) * step_unit - delta
                verdict = "UNSAFE_UNSTABLE"
            else:
                delta = Fraction(8 + (i % 256), 32)
                w = Fraction(q_fl + 1) * step_unit + delta
                verdict = "SAFE_SPD"
        require(is_exact_bin64(w), "S5 w_edge not exact bin64")
        kron = Fraction(1) + w * gd["r_eff"]
        require((kron > 0) == (verdict == "SAFE_SPD"), "S5 Kron sign mismatch")
        cid = f"S5_LAT_{i:04d}"
        cases.append((cid, "S5_LATENCY", "KRON", (gd["id"], verdict, fmt_rat(w))))
    return cases


def build_full_dataset():
    rng = DetRng(0xA1E7E1A20261214)
    grids = build_all_grids()
    cases = []

    # Suite S1 (1,600)
    for i in range(400):
        cases.append(make_schur3_case(rng, i, i % 2 == 0))
    for i in range(300):
        cases.append(make_had4_case(rng, i, i % 2 == 0))
    for i in range(300):
        cases.append(make_coup5_case(rng, i, i % 2 == 0))
    for b in range(12):
        for j in range(50):
            cases.append(make_tube_case(rng, b, j, j % 2 == 0))

    # Suite S2 (1,000)
    for gd, sname in [
        (grids[0], "S2_IEEE14"),
        (grids[1], "S2_IEEE30"),
        (grids[2], "S2_IEEE57"),
        (grids[3], "S2_IEEE118"),
    ]:
        cases.extend(make_grid_continuation_cases(gd, sname, 200))
    cases.extend(make_acpf2_cases(200))

    # Suite S3 (5,000): 2000 LEO + 1500 MEO + 1500 GEO; half deg-2, half deg-4
    # Strata distribution: 2000 clear safe (0), 1000 clear breach (1), 1000 1Hz interior miss (2),
    # 500 anisotropic cliff safe (3), 500 anisotropic cliff breach (4)
    orb_idx = 0
    regimes = [("LEO", 2000), ("MEO", 1500), ("GEO", 1500)]
    for regime, count in regimes:
        # Proportional strata inside each regime: 40% st0, 20% st1, 20% st2, 10% st3, 10% st4
        strata_counts = [
            (0, (count * 40) // 100),
            (1, (count * 20) // 100),
            (2, (count * 20) // 100),
            (3, (count * 10) // 100),
            (4, (count * 10) // 100),
        ]
        for stratum, scnt in strata_counts:
            for k in range(scnt):
                deg = 2 if (k % 2 == 0) else 4
                cases.append(make_orbital_case(rng, orb_idx, regime, deg, stratum))
                orb_idx += 1
    require(orb_idx == 5000, f"Expected 5000 orbital cases, got {orb_idx}")

    # Suite S4 (2,000)
    for i in range(1000):
        cases.append(make_ctrl_spd_case(rng, i))
    for i in range(800):
        cases.append(make_ctrl_ind_case(rng, i))
    cases.extend(make_s4_dcmat_cases(grids))

    # Suite S5 (1,000)
    cases.extend(make_s5_latency_cases(grids[1]))

    require(len(cases) == 10600, f"Expected 10600 total cases, got {len(cases)}")
    return grids, cases


def build_golden_subset(grids, full_cases):
    """Stratified 168-case golden subset covering every suite, grid, bin, and stratum."""
    by_suite = {}
    for item in full_cases:
        by_suite.setdefault(item[1], []).append(item)

    chosen = []
    # 12 from each dense cliff family (6 SPD + 6 UNSTABLE)
    for s in ("S1_SCHUR3", "S1_HAD4", "S1_COUP5"):
        chosen.extend(by_suite[s][:12])
    # 2 from each of the 12 Wilkinson-tube bins (24 total)
    for b in range(12):
        chosen.extend(by_suite["S1_TUBE"][b * 50 : b * 50 + 2])
    # 8 from each power-grid continuation & AC-PF (4 pre-collapse near cliff + 4 past-collapse near cliff)
    for s in ("S2_IEEE14", "S2_IEEE30", "S2_IEEE57", "S2_IEEE118", "S2_ACPF2"):
        arr = by_suite[s]
        chosen.extend(arr[96:104])
    # 30 orbital cases spanning all 3 regimes x 5 strata x deg 2/4
    orb_arr = by_suite["S3_ORB"]
    seen_buckets = {}
    for item in orb_arr:
        cid = item[0]
        parts = cid.split("_")
        # S3_ORB_<REG>_D<deg>_ST<st>_<idx>
        key = (parts[2], parts[3], parts[4])
        if key not in seen_buckets:
            seen_buckets[key] = item
    for key in sorted(seen_buckets.keys()):
        chosen.append(seen_buckets[key])
    # 10 from each null control suite (30 total)
    chosen.extend(by_suite["S4_CTRL_SPD"][:10])
    chosen.extend(by_suite["S4_CTRL_IND"][:10])
    for g_off in (0, 50, 100, 150):
        chosen.extend(by_suite["S4_DCMAT"][g_off : g_off + 2])
    # 10 from S5_LATENCY (8 interior + 2 cliffs)
    s5 = by_suite["S5_LATENCY"]
    chosen.extend(s5[15:25])

    return grids, chosen


# ===========================================================================
# Manifest Writer & Independent Verifier
# ===========================================================================


def write_manifest(out_path, grids, cases):
    lines = [f"W2_ATLAS_V1 {len(cases)}"]
    for gd in grids:
        lines.append(
            f"GRIDDEF {gd['id']} {gd['n_bus']} {len(gd['base_edges'])} {gd['target_u']} {gd['target_v']}"
        )
        lines.append("PARENTS " + " ".join(str(p) for p in gd["parents"]))
        edge_toks = []
        for u, v, w in gd["base_edges"]:
            edge_toks.extend([str(u), str(v), fmt_rat(w)])
        lines.append("EDGES " + " ".join(edge_toks))
        lines.append("XSOL " + " ".join(fmt_rat(x) for x in gd["x_sol"]))

    for cid, suite, kind, payload in cases:
        if kind == "SYM":
            n, verdict, (np_, nz_, nn_), tri = payload
            lines.append(f"CASE {cid} {suite} SYM {n} {verdict} {np_} {nz_} {nn_}")
            lines.append("MAT " + " ".join(tri))
        elif kind == "KRON":
            gid, verdict, w_str = payload
            lines.append(f"CASE {cid} {suite} KRON {gid} {verdict} {w_str}")
        elif kind == "DCMAT":
            gid, verdict, w_str = payload
            lines.append(f"CASE {cid} {suite} DCMAT {gid} {verdict} {w_str}")
        elif kind == "ACPF2":
            verdict, vals = payload
            lines.append(f"CASE {cid} {suite} ACPF2 {verdict}")
            lines.append("ACPF " + " ".join(vals))
        elif kind == "ORB":
            regime, deg, verdict, vals = payload
            lines.append(f"CASE {cid} {suite} ORB {regime} {deg} {verdict}")
            lines.append("ORB_DATA " + " ".join(vals))
        else:
            raise RuntimeError(f"Unknown kind: {kind}")

    Path(out_path).write_text("\n".join(lines) + "\n", encoding="utf-8")


def verify_manifest(manifest_path):
    raw_lines = Path(manifest_path).read_text(encoding="utf-8").splitlines()
    lines = [ln.strip() for ln in raw_lines if ln.strip() and not ln.strip().startswith("#")]
    require(len(lines) >= 1, "Empty manifest")
    hdr = lines[0].split()
    require(len(hdr) == 2 and hdr[0] == "W2_ATLAS_V1", "Invalid manifest header")
    expected_total = int(hdr[1])

    grids = {}
    suite_counts = {}
    verdict_counts = {}
    sha = hashlib.sha256()
    total_cases = 0

    idx = 1
    while idx < len(lines):
        toks = lines[idx].split()
        idx += 1
        rec = toks[0]
        if rec == "GRIDDEF":
            require(len(toks) == 6, "Malformed GRIDDEF header")
            gid = toks[1]
            n_bus = int(toks[2])
            n_edges = int(toks[3])
            tu = int(toks[4])
            tv = int(toks[5])

            p_toks = lines[idx].split()
            idx += 1
            require(p_toks[0] == "PARENTS" and len(p_toks) == n_bus + 1, "Malformed PARENTS")
            parents = [int(x) for x in p_toks[1:]]

            e_toks = lines[idx].split()
            idx += 1
            require(e_toks[0] == "EDGES" and len(e_toks) == 3 * n_edges + 1, "Malformed EDGES")
            base_edges = []
            for e in range(n_edges):
                u = int(e_toks[1 + 3 * e])
                v = int(e_toks[2 + 3 * e])
                w = parse_rat_strict(e_toks[3 + 3 * e])
                require(is_exact_bin64(w), f"GRIDDEF edge weight not exact bin64 in {gid}")
                base_edges.append((u, v, w))

            x_toks = lines[idx].split()
            idx += 1
            require(x_toks[0] == "XSOL" and len(x_toks) == n_bus + 1, "Malformed XSOL")
            x_sol = [parse_rat_strict(x) for x in x_toks[1:]]

            r_eff = verify_griddef_exact(n_bus, base_edges, parents, tu, tv, x_sol)
            # Precompute base diagonal/off-diagonal incident sums for exact binary64 matrix check
            diag_u = sum((w for u, v, w in base_edges if u == tu or v == tu), Fraction(0))
            diag_v = sum((w for u, v, w in base_edges if u == tv or v == tv), Fraction(0))
            off_uv = -sum((w for u, v, w in base_edges if (u == tu and v == tv) or (u == tv and v == tu)), Fraction(0))
            grids[gid] = {
                "n_bus": n_bus,
                "base_edges": base_edges,
                "parents": parents,
                "target_u": tu,
                "target_v": tv,
                "x_sol": x_sol,
                "r_eff": r_eff,
                "diag_u": diag_u,
                "diag_v": diag_v,
                "off_uv": off_uv,
            }
            continue

        require(rec == "CASE" and len(toks) >= 4, f"Unexpected record: {rec}")
        cid, suite, kind = toks[1], toks[2], toks[3]

        if kind == "SYM":
            require(len(toks) == 9, f"Malformed SYM header in {cid}")
            n = int(toks[4])
            expected_v = toks[5]
            exp_in = (int(toks[6]), int(toks[7]), int(toks[8]))
            m_toks = lines[idx].split()
            idx += 1
            require(m_toks[0] == "MAT" and len(m_toks) == (n * (n + 1)) // 2 + 1, f"Malformed MAT in {cid}")
            A = [[Fraction(0)] * n for _ in range(n)]
            pos = 1
            for i in range(n):
                for j in range(i + 1):
                    val = parse_rat_strict(m_toks[pos])
                    pos += 1
                    require(is_exact_bin64(val), f"Non-bin64 MAT entry in {cid}")
                    A[i][j] = val
                    A[j][i] = val
            in_ldlt = sym_inertia_ldlt(A)
            if n <= 5:
                in_sturm = sym_inertia_sturm(A)
                require(in_ldlt == in_sturm, f"LDL^T vs Sturm mismatch in {cid}")
            require(in_ldlt == exp_in, f"Inertia mismatch in {cid}: {in_ldlt} vs {exp_in}")
            if in_ldlt[2] > 0:
                exact_v = "UNSAFE_UNSTABLE"
            elif in_ldlt[1] > 0:
                exact_v = "SINGULAR_BOUNDARY"
            else:
                exact_v = "SAFE_SPD"
        elif kind == "KRON":
            require(len(toks) == 7, f"Malformed KRON in {cid}")
            gid, expected_v = toks[4], toks[5]
            w_edge = parse_rat_strict(toks[6])
            require(gid in grids, f"Unknown grid {gid} in {cid}")
            require(is_exact_bin64(w_edge), f"Non-bin64 w_edge in {cid}")
            gd = grids[gid]
            if gd["target_u"] > 0:
                require(is_exact_bin64(gd["diag_u"] + w_edge), f"Modified diag_u not bin64 in {cid}")
            if gd["target_v"] > 0:
                require(is_exact_bin64(gd["diag_v"] + w_edge), f"Modified diag_v not bin64 in {cid}")
            if gd["target_u"] > 0 and gd["target_v"] > 0:
                require(is_exact_bin64(gd["off_uv"] - w_edge), f"Modified off_uv not bin64 in {cid}")
            kron = Fraction(1) + w_edge * gd["r_eff"]
            if kron > 0:
                exact_v = "SAFE_SPD"
            elif kron < 0:
                exact_v = "UNSAFE_UNSTABLE"
            else:
                exact_v = "SINGULAR_BOUNDARY"
        elif kind == "DCMAT":
            require(len(toks) == 7, f"Malformed DCMAT in {cid}")
            gid, expected_v = toks[4], toks[5]
            w_pos = parse_rat_strict(toks[6])
            require(gid in grids and w_pos > 0 and is_exact_bin64(w_pos), f"Invalid DCMAT in {cid}")
            gd = grids[gid]
            exact_v = dc_mmatrix_certify(
                gd["n_bus"],
                gd["base_edges"] + [(gd["target_u"], gd["target_v"], w_pos)],
                gd["parents"],
            )
        elif kind == "ACPF2":
            require(len(toks) == 5, f"Malformed ACPF2 in {cid}")
            expected_v = toks[4]
            a_toks = lines[idx].split()
            idx += 1
            require(a_toks[0] == "ACPF" and len(a_toks) == 6, f"Malformed ACPF line in {cid}")
            vals = [parse_rat_strict(x) for x in a_toks[1:]]
            for v in vals:
                require(is_exact_bin64(v), f"Non-bin64 ACPF value in {cid}")
            exact_v = acpf_2bus_certify(vals[0], vals[1], vals[2], vals[3], vals[4])
        elif kind == "ORB":
            require(len(toks) == 7, f"Malformed ORB in {cid}")
            deg_exp = int(toks[5])
            expected_v = toks[6]
            require(deg_exp in (2, 4), f"Invalid ORB degree in {cid}")
            o_toks = lines[idx].split()
            idx += 1
            require(o_toks[0] == "ORB_DATA" and len(o_toks) == 22, f"Malformed ORB_DATA in {cid}")
            vals = [parse_rat_strict(x) for x in o_toks[1:]]
            for v in vals:
                require(is_exact_bin64(v), f"Non-bin64 ORB_DATA value in {cid}")
            for k in range(3):
                require(is_exact_bin64(vals[3 + k] + vals[6 + k]), f"Non-bin64 ECI+r0 in {cid}")
            r0 = vals[6:9]
            v0 = vals[9:12]
            c2 = vals[12:15]
            S = [
                [vals[15], vals[16], vals[17]],
                [vals[16], vals[18], vals[19]],
                [vals[17], vals[19], vals[20]],
            ]
            exact_v = orbital_certify_cov(r0, v0, c2, S, vals[2], vals[0], vals[1])
        else:
            raise RuntimeError(f"Unknown CASE kind {kind} in {cid}")

        require(exact_v == expected_v, f"Verdict mismatch in {cid}: exact={exact_v} vs expected={expected_v}")
        vrec = f"{cid}|{suite}|{kind}|{exact_v}\n".encode("ascii")
        sha.update(vrec)
        total_cases += 1
        suite_counts[suite] = suite_counts.get(suite, 0) + 1
        verdict_counts[exact_v] = verdict_counts.get(exact_v, 0) + 1

    require(total_cases == expected_total, f"Case count mismatch: {total_cases} vs {expected_total}")
    result = {
        "cases_verified": total_cases,
        "suite_counts": {k: suite_counts[k] for k in sorted(suite_counts)},
        "verdict_counts": {k: verdict_counts[k] for k in sorted(verdict_counts)},
        "verdict_sha256": sha.hexdigest(),
    }
    print(json.dumps(result, sort_keys=True))


def main(argv):
    if len(argv) < 3:
        sys.stderr.write(
            "Usage: exact_cliff_guard.py "
            "[--generate-full <out> | --generate-golden <out> | "
            "--generate-shard <i> <n> <out> | --verify <manifest>]\n"
        )
        return 2
    cmd = argv[1]
    if cmd == "--generate-full":
        grids, cases = build_full_dataset()
        write_manifest(argv[2], grids, cases)
        return 0
    if cmd == "--generate-golden":
        grids, full_cases = build_full_dataset()
        g_grids, g_cases = build_golden_subset(grids, full_cases)
        write_manifest(argv[2], g_grids, g_cases)
        return 0
    if cmd == "--generate-shard":
        require(len(argv) == 5, "Expected --generate-shard <idx> <total> <out>")
        s_idx = int(argv[2])
        s_tot = int(argv[3])
        require(0 <= s_idx < s_tot, "Invalid shard index/total")
        grids, full_cases = build_full_dataset()
        shard_cases = [c for i, c in enumerate(full_cases) if i % s_tot == s_idx]
        write_manifest(argv[4], grids, shard_cases)
        return 0
    if cmd == "--verify":
        verify_manifest(argv[2])
        return 0
    sys.stderr.write(f"Unknown command: {cmd}\n")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
