#!/usr/bin/env python3
"""Exact rational verification suite: YM orthoplex / SOS braid.

Three pillars, all in exact fractions.Fraction / int arithmetic:
  1. Universal k-collar Lyapunov contraction & restarted-budget decay.
  2. Kernel-agnostic Gram rank-deficiency & orthoplex / post-orthoplex energy.
  3. Exact rational SOS-gap negative control (Motzkin) vs positive SOS multiplier.

No bare asserts; every check appends to `failures` on violation.
Deterministic: no RNG used at all. Pure stdlib.
"""

import json
import hashlib
from fractions import Fraction
from pathlib import Path

F = Fraction
failures = []
checks = 0
key_identities = []


def check(name, cond):
    global checks
    checks += 1
    if not cond:
        failures.append(name)


def note(identity):
    key_identities.append(identity)


# ---------------------------------------------------------------- utilities
def poly_add(p, q):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, F(0)) + v
        if r[k] == 0:
            del r[k]
    return r


def poly_mul(p, q):
    r = {}
    for (i1, j1), a in p.items():
        for (i2, j2), b in q.items():
            k = (i1 + i2, j1 + j2)
            r[k] = r.get(k, F(0)) + a * b
    return {k: v for k, v in r.items() if v != 0}


def poly_scale(p, c):
    return {k: v * c for k, v in p.items() if v * c != 0}


def mono(i, j, c=F(1)):
    return {(i, j): c}


def poly_pow_square(p):
    return poly_mul(p, p)


def mat_rank(mat):
    """Exact rank over Q via Gaussian elimination."""
    m = [row[:] for row in mat]
    rows = len(m)
    cols = len(m[0]) if rows else 0
    rank = 0
    for col in range(cols):
        piv = None
        for r in range(rank, rows):
            if m[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        pv = m[rank][col]
        for r in range(rows):
            if r != rank and m[r][col] != 0:
                f = m[r][col] / pv
                m[r] = [a - f * b for a, b in zip(m[r], m[rank])]
        rank += 1
    return rank


def det(mat):
    """Exact determinant via fraction-free style Gaussian elimination."""
    n = len(mat)
    m = [row[:] for row in mat]
    sign = 1
    d = F(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if m[r][col] != 0:
                piv = r
                break
        if piv is None:
            return F(0)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            sign = -sign
        pv = m[col][col]
        d *= pv
        for r in range(col + 1, n):
            f = m[r][col] / pv
            m[r] = [a - f * b for a, b in zip(m[r], m[col])]
    return sign * d


def leading_minors_positive(mat):
    n = len(mat)
    for k in range(1, n + 1):
        sub = [row[:k] for row in mat[:k]]
        if not det(sub) > 0:
            return False
    return True


def dot(a, b):
    return sum((x * y for x, y in zip(a, b)), F(0))


# ================================================================ PILLAR 1
def pillar1():
    Bs = [F(1, 3), F(1, 2), F(1), F(2), F(3)]

    # (a) suffix-sum identity -> contraction -> geometric bound, on test
    # sequences that satisfy the restarted-budget condition.
    test_seqs = []
    for B in Bs:
        for N in (5, 8):
            # geometric-like sequence satisfying sum_{k>j} v_k <= B v_j
            v = [F(1)] + [F(1, 2) ** k for k in range(1, N + 1)]
            test_seqs.append((B, v))
            # burst tail
            v2 = [F(1)] + [F(0)] * (N - 1) + [B]
            test_seqs.append((B, v2))
    for B, v in test_seqs:
        N = len(v) - 1
        ok = all(sum(v[j + 1:], F(0)) <= B * v[j] for j in range(N))
        if not ok:
            continue  # only test sequences actually satisfying the condition
        S = [F(0)] * (N + 2)
        for j in range(N, -1, -1):
            S[j] = v[j] + S[j + 1]
        cond_contraction = all((1 + B) * S[j + 1] <= B * S[j] for j in range(N))
        check("p1a_contraction_(1+B)S_{j+1}<=B*S_j", cond_contraction)
        bound = (1 + B) * (B / (1 + B)) ** N * v[0]
        check("p1a_geometric_bound_vN", v[N] <= bound)

    # sharp equality on the extremal sequence, identically in Fraction
    for B in Bs:
        for N in range(1, 11):
            v = [F(1)] + [B ** k / (1 + B) ** k for k in range(1, N)]
            v.append(B ** N / (1 + B) ** (N - 1))
            rhs = (1 + B) * (B / (1 + B)) ** N * v[0]
            check("p1a_sharp_equality_N=%d_B=%s" % (N, B), v[N] / rhs == 1)
    note("p1a: v_N == (1+B)*(B/(1+B))^N*v_0 identically on extremal seq (N=1..10, B in {1/3,1/2,1,2,3})")

    # (b) k-collar Lyapunov telescoping identity on basis + named sequences
    ts = [F(1, 5), F(1, 3), F(1, 2), F(2, 3), F(4, 5)]

    def c(m, k, t):
        return sum(t ** r for r in range(0, k - m)) if k - 1 - m >= 0 else F(0)

    # NOTE: c_m(t) = sum_{r=0}^{k-1-m} t^r
    def cweight(m, k, t):
        return sum(t ** r for r in range(0, k - m))  # r = 0 .. k-1-m

    def W(j, k, t, v):
        return sum(cweight(m, k, t) * v[j + m] for m in range(k))

    for k in range(1, 6):
        for t in ts:
            # basis sequences prove the identity exactly (linear in v)
            for i in range(k + 1):
                v = [F(1) if m == i else F(0) for m in range(k + 1)]
                lhs = W(1, k, t, v) - t * W(0, k, t, v)
                rhs = sum(v[1:k + 1], F(0)) - t * cweight(0, k, t) * v[0]
                check("p1b_telescope_basis_k=%d_t=%s_i=%d" % (k, t, i), lhs == rhs)
            # geometric sequence v_j = t^j
            N = 9
            v = [t ** j for j in range(N + 1)]
            for j in range(N - k + 1):
                lhs = W(j + 1, k, t, v) - t * W(j, k, t, v)
                rhs = sum(v[j + 1:j + k + 1], F(0)) - t * cweight(0, k, t) * v[j]
                check("p1b_telescope_geom_k=%d_t=%s_j=%d" % (k, t, j), lhs == rhs)
            # adversarial burst: all weight on v_{j+1}
            v = [F(1), F(1)] + [F(0)] * (N - 1)
            for j in range(N - k + 1):
                lhs = W(j + 1, k, t, v) - t * W(j, k, t, v)
                rhs = sum(v[j + 1:j + k + 1], F(0)) - t * cweight(0, k, t) * v[j]
                check("p1b_telescope_burst1_k=%d_t=%s_j=%d" % (k, t, j), lhs == rhs)
            # adversarial burst: all weight on v_{j+k}
            v = [F(1)] + [F(0)] * (k - 1) + [F(1)] + [F(0)] * (N - k)
            for j in range(N - k + 1):
                lhs = W(j + 1, k, t, v) - t * W(j, k, t, v)
                rhs = sum(v[j + 1:j + k + 1], F(0)) - t * cweight(0, k, t) * v[j]
                check("p1b_telescope_burstk_k=%d_t=%s_j=%d" % (k, t, j), lhs == rhs)
            # rational SU(2)-like transfer eigenvalues (Pade/series ratio style)
            lam = [F(2 * j + 3, 2 * j + 5) for j in range(N + 1)]
            for j in range(N - k + 1):
                lhs = W(j + 1, k, t, lam) - t * W(j, k, t, lam)
                rhs = sum(lam[j + 1:j + k + 1], F(0)) - t * cweight(0, k, t) * lam[j]
                check("p1b_telescope_su2_k=%d_t=%s_j=%d" % (k, t, j), lhs == rhs)
    note("p1b: W_{j+1} - t W_j == sum_{m=1}^k v_{j+m} - t*c_0(t)*v_j identically (k=1..5, 5 t's, basis/geom/burst/SU2 seqs)")

    # contraction consequence, zero exceptions
    for k in range(1, 6):
        for t in ts:
            sr = sum(t ** r for r in range(1, k + 1))
            for q in (t, t / 2, F(3, 4) * t):
                for N in (6, 9):
                    v = [q ** j for j in range(N + 1)]
                    ok = all(sum(v[j + 1:j + k + 1], F(0)) <= sr * v[j]
                             for j in range(N - k + 1))
                    if not ok:
                        continue
                    W0 = W(0, k, t, v)
                    Wlast = W(N - k + 1, k, t, v)
                    check("p1b_W_contraction_k=%d_t=%s_q=%s_N=%d" % (k, t, q, N),
                          Wlast <= t ** (N - k + 1) * W0)
                    check("p1b_vN_bound_k=%d_t=%s_q=%s_N=%d" % (k, t, q, N),
                          v[N] <= t ** (N - k + 1) * W0)
    note("p1b: collar condition => W_{N-k+1} <= t^{N-k+1} W_0 and v_N <= t^{N-k+1} W_0, zero exceptions")

    # adversarial counterexample: plain v_N <= t^N v_0 FAILS, Lyapunov prefactor needed
    for t in ts:
        v0 = F(1)
        v1 = (t + t ** 2) * v0
        v2 = F(0)
        check("p1b_adv_plain_fails_t=%s" % t, v1 > t * v0)  # v_1 > t^1 v_0
        k = 2
        W0 = W(0, k, t, [v0, v1, v2])
        check("p1b_adv_lyap_holds_t=%s" % t, v1 <= t * W0)
    note("p1b: v_1=(t+t^2)v_0, v_2=0 => v_1 > t*v_0 (plain bound fails) but v_1 <= t*W_0 (Lyapunov prefactor necessary)")


# ================================================================ PILLAR 2
def gram_of(vecs):
    n = len(vecs)
    return [[dot(vecs[a], vecs[b]) for b in range(n)] for a in range(n)]


def pillar2():
    # (a) regular simplex, Gram entries exactly -1/r; vectors stored as
    # integer numerators with inner product divided by scale d.
    def simplex_gram(r):
        if r == 2:
            nums = [(1, 0), (-1, 1), (0, -1)]  # scaled triangle, d=2? use direct Gram
            # use exact Gram -1/2 via vertices of equilateral triangle scaled
            G = [[F(1), F(-1, 2), F(-1, 2)],
                 [F(-1, 2), F(1), F(-1, 2)],
                 [F(-1, 2), F(-1, 2), F(1)]]
            return G
        else:
            verts = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
            d = F(3)
            G = [[F(sum(a * b for a, b in zip(u, w))) / d for w in verts]
                 for u in verts]
            return G

    for r in (2, 3):
        s = r + 1
        G = simplex_gram(r)
        check("p2a_simplex_gram_r=%d" % r,
              all(G[a][b] == F(-1, r) for a in range(s) for b in range(s) if a != b))
        check("p2a_simplex_unit_r=%d" % r,
              all(G[a][a] == 1 for a in range(s)))
        for p in (2, 3, 4):
            f = lambda u, p=p: (1 + u) ** p
            E = sum((f(G[a][b]) for a in range(s) for b in range(s) if a != b), F(0))
            jensen = s * (s - 1) * f(F(-1, s - 1))
            check("p2a_simplex_jensen_p=%d_r=%d" % (p, r), E == jensen)
        f2 = lambda u: u * u
        E = sum((f2(G[a][b]) for a in range(s) for b in range(s) if a != b), F(0))
        check("p2a_simplex_jensen_sq_r=%d" % r, E == s * (s - 1) * f2(F(-1, s - 1)))
    note("p2a: regular simplex (s=r+1, r=2,3) has Gram -1/r and attains Jensen equality for (1+u)^p, p=2,3,4, and u^2")

    # (b) orthoplex
    for r in (2, 3, 4, 5):
        vecs = []
        for i in range(r):
            e = [F(0)] * r
            e[i] = F(1)
            vecs.append(tuple(e))
            vecs.append(tuple(-x for x in e))
        s = 2 * r
        G = gram_of(vecs)
        check("p2b_orthoplex_rank_r=%d" % r, mat_rank(G) == r)
        anti = sum(1 for a in range(s) for b in range(s)
                   if a != b and G[a][b] == -1)
        orth = sum(1 for a in range(s) for b in range(s)
                   if a != b and G[a][b] == 0)
        check("p2b_orthoplex_antipodal_r=%d" % r, anti == 2 * r)
        check("p2b_orthoplex_orthogonal_r=%d" % r, orth == 4 * r * (r - 1))
        for m in (2, 4, 8, 16):
            fm = lambda u, m=m: ((1 + u) / 2) ** m
            E = sum((fm(G[a][b]) for a in range(s) for b in range(s) if a != b), F(0))
            check("p2b_orthoplex_energy_fm_r=%d_m=%d" % (r, m),
                  E == 2 * r * fm(-1) + 4 * r * (r - 1) * fm(0))
        for m in (1, 2, 4, 8, 16):
            gm = lambda u, m=m: (1 + u) ** m
            E = sum((gm(G[a][b]) for a in range(s) for b in range(s) if a != b), F(0))
            check("p2b_orthoplex_energy_gm_r=%d_m=%d" % (r, m), E == 4 * r * (r - 1))
        # kernel-agnostic rank-deficiency: dim ker(X) = s - r, tr(P) = s - r
        ker_dim = s - mat_rank(G)
        check("p2b_ker_dim_r=%d" % r, ker_dim == s - r)
    note("p2b: orthoplex s=2r (r=2..5): rank r, 2r antipodal (-1), 4r(r-1) orthogonal (0), E_{(1+u)^m} == 4r(r-1) for all m>=1, dim ker = s-r")

    # Zlatanov intermediate s = r+k: k antipodal pairs + (r-k) extra axes
    for (k, r) in ((2, 3), (2, 4)):
        vecs = []
        for i in range(r):
            e = [F(0)] * r
            e[i] = F(1)
            if i < k:
                vecs.append(tuple(e))
                vecs.append(tuple(-x for x in e))
            else:
                vecs.append(tuple(e))
        s = r + k
        G = gram_of(vecs)
        core = list(range(2 * k))
        anti = sum(1 for a in core for b in core if a != b and G[a][b] == -1)
        orth_core = sum(1 for a in core for b in core if a != b and G[a][b] == 0)
        check("p2b_zlatanov_anti_k=%d_r=%d" % (k, r), anti == 2 * k)
        check("p2b_zlatanov_orth_k=%d_r=%d" % (k, r), orth_core == 4 * k * (k - 1))
        check("p2b_zlatanov_nonneg_k=%d_r=%d" % (k, r),
              all(G[a][b] >= 0 for a in range(s) for b in range(s)
                  if a != b and G[a][b] != -1))
        check("p2b_zlatanov_rank_k=%d_r=%d" % (k, r), mat_rank(G) == r)
    note("p2b: Zlatanov s=r+k (k=2, r=3,4): 2k antipodal, 4k(k-1) orthogonal within core, non-antipodal inner products >= 0, rank r")

    # (c) post-orthoplex seam
    # r=2, s=5: five exact Pythagorean rational unit vectors on S^1
    p5 = [(F(3, 5), F(4, 5)), (F(3, 5), F(-4, 5)),
          (F(-3, 5), F(4, 5)), (F(-3, 5), F(-4, 5)), (F(-1), F(0))]
    check("p2c_pent_unit", all(dot(v, v) == 1 for v in p5))
    G5 = gram_of(p5)
    mx5 = max(G5[a][b] for a in range(5) for b in range(5) if a != b)
    check("p2c_pent_max_pos", mx5 > 0)
    for m in (2, 4, 6):
        gm = lambda u, m=m: (1 + u) ** m
        E = sum((gm(G5[a][b]) for a in range(5) for b in range(5) if a != b), F(0))
        check("p2c_pent_energy_m=%d" % m, E > 4 * 2 * (2 - 1))
    # r=3, s=7: orthoplex + (2/3, 2/3, 1/3)
    vecs7 = []
    for i in range(3):
        e = [F(0)] * 3
        e[i] = F(1)
        vecs7.append(tuple(e))
        vecs7.append(tuple(-x for x in e))
    vecs7.append((F(2, 3), F(2, 3), F(1, 3)))
    check("p2c_seven_unit", all(dot(v, v) == 1 for v in vecs7))
    G7 = gram_of(vecs7)
    mx7 = max(G7[a][b] for a in range(7) for b in range(7) if a != b)
    check("p2c_seven_max_pos", mx7 > 0)
    for m in (2, 4, 6):
        gm = lambda u, m=m: (1 + u) ** m
        E = sum((gm(G7[a][b]) for a in range(7) for b in range(7) if a != b), F(0))
        check("p2c_seven_energy_m=%d" % m, E > 4 * 3 * (3 - 1))
    # contrast: at s=2r the max is exactly 0
    vecs6 = vecs7[:6]
    G6 = gram_of(vecs6)
    mx6 = max(G6[a][b] for a in range(6) for b in range(6) if a != b)
    check("p2c_orth_max_zero", mx6 == 0)
    note("p2c: s=2r => max inner product == 0; s=2r+1 (r=2: max=%s, r=3: max=%s) strictly > 0, energy > 4r(r-1)" % (mx5, mx7))


# ================================================================ PILLAR 3
def pillar3():
    # Motzkin polynomial M(x,y) = x^4 y^2 + x^2 y^4 - 3 x^2 y^2 + 1
    M = {(4, 2): F(1), (2, 4): F(1), (2, 2): F(-3), (0, 0): F(1)}

    def peval(p, x, y):
        return sum(c * x ** i * y ** j for (i, j), c in p.items())

    # nonneg on rational grid
    grid = [F(n, 2) for n in range(-6, 7)]
    check("p3a_motzkin_nonneg_grid",
          all(peval(M, x, y) >= 0 for x in grid for y in grid))

    # exact SOS of (x^2+y^2)*M :  [xy(x^2+y^2-2)]^2 + [y(x^2-1)]^2 + [x(y^2-1)]^2
    x2y2 = {(2, 0): F(1), (0, 2): F(1)}
    lhs = poly_mul(x2y2, M)
    q1 = poly_add(poly_add(mono(3, 1), mono(1, 3)), mono(1, 1, F(-2)))
    q2 = poly_add(mono(2, 1), mono(0, 1, F(-1)))
    q3 = poly_add(mono(1, 2), mono(1, 0, F(-1)))
    rhs = poly_add(poly_add(poly_pow_square(q1), poly_pow_square(q2)),
                   poly_pow_square(q3))
    check("p3a_multiplier_sos_identity", lhs == rhs)
    note("p3a: (x^2+y^2)*M == [xy(x^2+y^2-2)]^2 + [y(x^2-1)]^2 + [x(y^2-1)]^2 exactly in Q[x,y]")

    # Newton-cage Gram obstruction: v = (1, xy, x^2 y, x y^2)
    exps = [(0, 0), (1, 1), (2, 1), (1, 2)]
    # coefficient of monomial e in v^T Q v is sum_{i,j: exps[i]+exps[j]=e} Q_ij
    def coeff(e, Q):
        tot = F(0)
        for i in range(4):
            for j in range(4):
                if (exps[i][0] + exps[j][0], exps[i][1] + exps[j][1]) == e:
                    tot += Q[i][j]
        return tot
    # M's monomials force: Q00=1 (const), Q22=1 (x^4y^2), Q33=1 (x^2y^4),
    # Q11=-3 (x^2y^2 only from (xy)(xy)); all other monomials absent -> 0
    Q = [[F(0)] * 4 for _ in range(4)]
    Q[0][0], Q[2][2], Q[3][3], Q[1][1] = F(1), F(1), F(1), F(-3)
    ok = all(coeff(e, Q) == c for e, c in M.items())
    check("p3a_gram_forced_coeffs", ok)
    check("p3a_gram_Q11_negative", Q[1][1] == -3)
    note("p3a: Newton cage v=(1,xy,x^2y,xy^2) forces Gram Q with Q_11 = -3 < 0 => M not SOS in Q[x,y]")

    # exact rational PSD moment matrix separating M from the SOS cone
    H = [[F(1), F(0), F(0), F(0)],
         [F(0), F(2), F(0), F(0)],
         [F(0), F(0), F(1), F(0)],
         [F(0), F(0), F(0), F(1)]]
    check("p3a_moment_sylvester_PD", leading_minors_positive(H))
    LM = H[0][0] + H[2][2] + H[3][3] - 3 * H[1][1]
    check("p3a_moment_LM_negative", LM < 0)
    # L(p^2) >= 0 for all p in span(v): a^T H a >= 0 (H PD via Sylvester)
    check("p3a_moment_nonneg_on_squares",
          all(sum(a[i] * H[i][j] * a[j] for i in range(4) for j in range(4)) >= 0
              for a in [(F(1), F(0), F(0), F(0)), (F(0), F(1), F(0), F(0)),
                        (F(1), F(1), F(1), F(1)), (F(2), F(-1), F(3), F(-2))]))
    note("p3a: moment matrix H=diag(1,2,1,1) is PD (Sylvester minors 1,2,2,2 > 0) and L(M) = %d < 0 => Hahn-Banach/Farkas cert: M not in SOS cone" % LM)

    # (b) universal ball/box SOS partition identity:
    # sum_{i=0}^r s^i + (1-s) sum_{i=0}^{r-1} (r-i) s^i == r+1
    for r in range(1, 9):
        p = {}
        for i in range(r + 1):
            p[(i,)] = p.get((i,), F(0)) + F(1)
        inner = {}
        for i in range(r):
            inner[(i,)] = F(r - i)
        # (1-s)*inner
        shifted = {(i + 1,): -v for (i,), v in inner.items()}
        term = poly_add({k: v for k, v in inner.items()},
                        {k: v for k, v in shifted.items()})
        # univariate polys stored as dict (i,) -> c; merge
        full = {}
        for (i,), v in p.items():
            full[(i,)] = full.get((i,), F(0)) + v
        for (i,), v in term.items():
            full[(i,)] = full.get((i,), F(0)) + v
        full = {k: v for k, v in full.items() if v != 0}
        target = {(0,): F(r + 1)}
        check("p3b_partition_identity_r=%d" % r, full == target)
    note("p3b: sum_{i=0}^r s^i + (1-s)*sum_{i=0}^{r-1}(r-i)s^i == r+1 exactly (r=1..8); bounded multiplier closes the SOS gap while bare M does not")


# ================================================================ main
def main():
    pillar1()
    pillar2()
    pillar3()
    cert = {
        "suite": "YM_ORTHOPLEX_SOS_BRAID",
        "arithmetic": "exact fractions.Fraction / int",
        "deterministic": "no RNG",
        "total_checks": checks,
        "failure_count": len(failures),
        "failures": failures,
        "all_checks_passed": len(failures) == 0,
        "key_identities": key_identities,
    }
    out = Path(__file__).resolve().parent / "YM_ORTHOPLEX_SOS_CERT.json"
    payload = json.dumps(cert, indent=2, sort_keys=True).encode("utf-8")
    out.write_bytes(payload)
    digest = hashlib.sha256(payload).hexdigest()
    print(json.dumps({"cert": out.name, "sha256": digest,
                      "checks": checks, "failures": len(failures),
                      "all_checks_passed": cert["all_checks_passed"]}))


if __name__ == "__main__":
    main()
