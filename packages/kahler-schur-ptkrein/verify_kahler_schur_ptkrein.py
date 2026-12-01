#!/usr/bin/env python3
"""
SPDX-License-Identifier: MIT

Exact Q(i) cross-check of the KahlerSchurPTKrein Lean bundle.

- Exact arithmetic only (`fractions.Fraction`); no float, complex or sqrt.
- Every check goes through `require`, which raises and survives `python -O`.
- Every gated predicate is named `ok_*`; within this file every `ok_*` call
  is the direct argument of `require(...)` / `require(not ...)`, one call per
  line (the unit test suite calls predicates via `expect`/`expect_refusal`); the
  companion test `test_kahler_schur_ptkrein_r5.py` inverts each such call in
  turn and confirms the suite refuses.
- R5 must-fail controls feed genuinely failing inputs (explicit negative
  quadratic-form witnesses, range-violating blocks) to the real verifiers.
"""

from fractions import Fraction
from math import gcd
import json
import os
import re
import subprocess
import time


class VerificationError(RuntimeError):
    """Fail-closed verification exception (never stripped by -O)."""


def require(cond, code, detail=""):
    if not cond:
        raise VerificationError(f"FAIL [{code}]" + (f": {detail}" if detail else ""))


def check_int(val, name="value"):
    if type(val) is not int:
        raise VerificationError(f"TYPE_ERROR [{name}]: expected int, got {type(val).__name__}")
    return val


def check_gauss_int(val, name="value"):
    """Fail closed unless val is a QI with exact integer real and imaginary parts (Z[i])."""
    if type(val) is not QI:
        raise VerificationError(f"TYPE_ERROR [{name}]: expected QI, got {type(val).__name__}")
    if val.re.denominator != 1 or val.im.denominator != 1:
        raise VerificationError(f"TYPE_ERROR [{name}]: expected Gaussian integer, got {val!r}")
    return val


# =============================================================================
# 1. Exact Q(i) arithmetic and linear algebra
# =============================================================================

class QI:
    """Exact element of Q(i) = Fraction + i * Fraction."""
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        if type(re) is bool or type(im) is bool:
            raise VerificationError("TYPE_ERROR [QI]: bool not allowed")
        if not isinstance(re, (int, Fraction)) or not isinstance(im, (int, Fraction)):
            raise VerificationError("TYPE_ERROR [QI]: only int or Fraction allowed")
        self.re = Fraction(re)
        self.im = Fraction(im)

    def __add__(self, other):
        return QI(self.re + other.re, self.im + other.im)

    def __sub__(self, other):
        return QI(self.re - other.re, self.im - other.im)

    def __neg__(self):
        return QI(-self.re, -self.im)

    def __mul__(self, other):
        return QI(self.re * other.re - self.im * other.im, self.re * other.im + self.im * other.re)

    def conj(self):
        return QI(self.re, -self.im)

    def norm_sq(self):
        return self.re * self.re + self.im * self.im

    def l1_norm(self):
        return abs(self.re) + abs(self.im)

    def inv(self):
        ns = self.norm_sq()
        if ns == 0:
            raise VerificationError("ZERO_INVERSE: QI(0) has no inverse")
        return QI(self.re / ns, -self.im / ns)

    def __truediv__(self, other):
        return self * other.inv()

    def __eq__(self, other):
        return isinstance(other, QI) and self.re == other.re and self.im == other.im

    __hash__ = None

    def is_zero(self):
        return self.re == 0 and self.im == 0

    def __repr__(self):
        return f"QI({self.re}, {self.im})"


Z0 = QI(0)
Z1 = QI(1)
ZI = QI(0, 1)


def qi_mat_zero(m, n):
    return [[Z0 for _ in range(n)] for _ in range(m)]


def qi_mat_eye(n):
    return [[Z1 if i == j else Z0 for j in range(n)] for i in range(n)]


def qi_mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def qi_mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def qi_mat_smul(s, A):
    qs = s if isinstance(s, QI) else QI(s)
    return [[qs * x for x in row] for row in A]


def qi_mat_mul(A, B):
    k, n = len(B), len(B[0])
    out = []
    for row in A:
        out_row = []
        for j in range(n):
            acc = Z0
            for t in range(k):
                acc = acc + row[t] * B[t][j]
            out_row.append(acc)
        out.append(out_row)
    return out


def qi_mat_ct(A):
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]


def qi_mat_vec(A, v):
    out = []
    for row in A:
        acc = Z0
        for a, x in zip(row, v):
            acc = acc + a * x
        out.append(acc)
    return out


def qi_inner(u, v):
    acc = Z0
    for a, b in zip(u, v):
        acc = acc + a.conj() * b
    return acc


def qi_quad_form(G, v):
    return qi_inner(v, qi_mat_vec(G, v))


def qi_is_hermitian(G):
    n = len(G)
    for i in range(n):
        if len(G[i]) != n:
            return False
        for j in range(n):
            if G[j][i] != G[i][j].conj():
                return False
    return True


def qi_mat_is_zero(A):
    return all(x.is_zero() for row in A for x in row)


def qi_vec_eq(u, v):
    return len(u) == len(v) and all(a == b for a, b in zip(u, v))


def qi_mat_eq(A, B):
    if len(A) != len(B):
        return False
    for ra, rb in zip(A, B):
        if len(ra) != len(rb):
            return False
    return all(a == b for ra, rb in zip(A, B) for a, b in zip(ra, rb))


def qi_hstack(A, B):
    return [ra + rb for ra, rb in zip(A, B)]


def qi_vstack(A, B):
    return A + B


def qi_mat_inv(A):
    n = len(A)
    eye = qi_mat_eye(n)
    aug = [A[i][:] + eye[i] for i in range(n)]
    for col in range(n):
        piv = next((row for row in range(col, n) if not aug[row][col].is_zero()), None)
        if piv is None:
            raise VerificationError("SINGULAR_MATRIX: qi_mat_inv called on singular matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for row in range(n):
            f = aug[row][col]
            if row != col and not f.is_zero():
                aug[row] = [aug[row][j] - f * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def qi_rref_factor(A):
    """Exact full-rank factorization A = B * C over Q(i); returns (B, C, rank)."""
    m, n = len(A), len(A[0])
    M = [row[:] for row in A]
    pivots = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if not M[i][c].is_zero()), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(m):
            f = M[i][c]
            if i != r and not f.is_zero():
                M[i] = [M[i][j] - f * M[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
    B = [[A[i][c] for c in pivots] for i in range(m)]
    return B, M[:r], r


def qi_moore_penrose(A):
    """Exact Moore-Penrose pseudoinverse A^+ = C*(CC*)^-1 (B*B)^-1 B* over Q(i)."""
    B, C, r = qi_rref_factor(A)
    if r == 0:
        return qi_mat_zero(len(A[0]), len(A))
    Bh, Ch = qi_mat_ct(B), qi_mat_ct(C)
    return qi_mat_mul(
        qi_mat_mul(Ch, qi_mat_inv(qi_mat_mul(C, Ch))),
        qi_mat_mul(qi_mat_inv(qi_mat_mul(Bh, B)), Bh),
    )


def qi_det_exact(A):
    """Exact determinant over Q(i) by Gaussian elimination."""
    n = len(A)
    M = [row[:] for row in A]
    det = Z1
    for col in range(n):
        piv = next((row for row in range(col, n) if not M[row][col].is_zero()), None)
        if piv is None:
            return Z0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det = det * pv
        for row in range(col + 1, n):
            f = M[row][col] / pv
            M[row] = [M[row][j] - f * M[col][j] for j in range(n)]
    return det


def qi_cleared_adjugate(D):
    """Exact (d, D_adj) with D * D_adj = d * I for D with nonzero real determinant."""
    det_val = qi_det_exact(D)
    require(det_val.im == 0 and det_val.re != 0, "ADJ_DET", f"non-real or zero det {det_val}")
    d = det_val.re
    return d, qi_mat_smul(QI(d), qi_mat_inv(D))


class DetRNG:
    """Deterministic 64-bit LCG (explicitly seeded, no global state)."""

    def __init__(self, seed):
        self.state = seed & ((1 << 64) - 1)

    def next_u64(self):
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return self.state

    def randint(self, lo, hi):
        return lo + (self.next_u64() >> 11) % (hi - lo + 1)

    def rand_qi(self, lo=-2, hi=2):
        return QI(self.randint(lo, hi), self.randint(lo, hi))

    def rand_herm(self, n, lo=-2, hi=2):
        M = qi_mat_zero(n, n)
        for i in range(n):
            M[i][i] = QI(self.randint(lo, hi))
            for j in range(i + 1, n):
                v = self.rand_qi(lo, hi)
                M[i][j] = v
                M[j][i] = v.conj()
        return M


# =============================================================================
# 2. Gated predicates (`ok_*`): pure functions returning bool
# =============================================================================

def ok_counts_exact(counts, expected):
    return counts == expected


def ok_mat_eq(A, B):
    return qi_mat_eq(A, B)


def ok_mat_zero(A):
    return qi_mat_is_zero(A)


def ok_hermitian(G):
    return qi_is_hermitian(G)


def ok_vec_eq(u, v):
    return qi_vec_eq(u, v)


def ok_qi_eq(a, b):
    return a == b


def ok_lagrange_sos(w_mu, w_nu):
    """4(|u|^2|v|^2 - Re<u,v>^2) - (2 Im<u,v>)^2 == 4 * sum_{p<q} |u_p v_q - u_q v_p|^2 >= 0."""
    n_mu = sum((z.norm_sq() for z in w_mu), Fraction(0))
    n_nu = sum((z.norm_sq() for z in w_nu), Fraction(0))
    inn = qi_inner(w_mu, w_nu)
    lhs = 4 * (n_mu * n_nu - inn.re * inn.re) - (2 * inn.im) ** 2
    d = len(w_mu)
    plucker = sum(
        ((w_mu[p] * w_nu[q] - w_mu[q] * w_nu[p]).norm_sq() for p in range(d) for q in range(p + 1, d)),
        Fraction(0),
    )
    return lhs == 4 * plucker and lhs >= 0


def ok_kahler_saturated(w0, w1):
    """Kahler bound is saturated (LHS of Lagrange identity is exactly 0)."""
    n0 = sum((z.norm_sq() for z in w0), Fraction(0))
    n1 = sum((z.norm_sq() for z in w1), Fraction(0))
    inn = qi_inner(w0, w1)
    return 4 * (n0 * n1 - inn.re * inn.re) - (2 * inn.im) ** 2 == 0


def check_kahler_2x2_uncertainty(G):
    """Hermitian 2x2 Kahler bound: g00, g11 >= 0 and 4(g00 g11 - g01^2) >= Omega01^2."""
    if len(G) != 2 or not qi_is_hermitian(G):
        return False
    g00, g11, g01 = G[0][0].re, G[1][1].re, G[0][1].re
    om01 = 2 * G[0][1].im
    return g00 >= 0 and g11 >= 0 and 4 * (g00 * g11 - g01 * g01) >= om01 * om01


def ok_kahler_2x2(G):
    return check_kahler_2x2_uncertainty(G)


def det_g2(M):
    return M[0][0].re * M[1][1].re - M[0][1].re * M[0][1].re


def omega01(M):
    return 2 * M[0][1].im


def ok_schur_congruence(G_full, Sd, D, Dadj, Bh, d, x, y):
    """d^2 Q_G(x, y) == d Q_{S_d}(x) + Q_D(d y + D_adj B* x)."""
    lhs = QI(d * d) * qi_quad_form(G_full, x + y)
    DBx = qi_mat_vec(Dadj, qi_mat_vec(Bh, x))
    z = [QI(d) * yt + w for yt, w in zip(y, DBx)]
    return lhs == QI(d) * qi_quad_form(Sd, x) + qi_quad_form(D, z)


def ok_det_superadditive(A, Sd, Ld, d):
    return d * d * det_g2(A) >= det_g2(Sd) + det_g2(Ld)


def ok_split_kahler_bound(A, Sd, Ld, d):
    return 4 * d * d * det_g2(A) >= omega01(Sd) ** 2 + omega01(Ld) ** 2


def ok_berry_split(A, Sd, Ld, d):
    return d * omega01(A) == omega01(Sd) + omega01(Ld)


def ok_positive_scalar(d):
    return d > 0


def bargmann_tri(u, v, w):
    return qi_inner(u, v) * qi_inner(v, w) * qi_inner(w, u)


# =============================================================================
# 3. Part A(1): Kahler-Schur SOS, block congruence, split bound, Bargmann product
# =============================================================================

OCTA_VERTS = {"N": [Z1, Z0], "S": [Z0, Z1], "+x": [Z1, Z1], "+y": [Z1, ZI], "-x": [Z1, -Z1], "-y": [Z1, -ZI]}
OCTA_TRIS = [
    ("N", "+x", "+y"), ("N", "+y", "-x"), ("N", "-x", "-y"), ("N", "-y", "+x"),
    ("S", "+y", "+x"), ("S", "-x", "+y"), ("S", "-y", "-x"), ("S", "+x", "-y"),
]


def verify_part_a1(n_lagrange=25, n_block=15):
    rng = DetRNG(2026120101)
    lagrange_cases = 0
    for d in (2, 3, 4, 6):
        for _ in range(n_lagrange):
            w_mu = [rng.rand_qi(-4, 4) for _ in range(d)]
            w_nu = [rng.rand_qi(-4, 4) for _ in range(d)]
            require(ok_lagrange_sos(w_mu, w_nu), "LAGRANGE_SOS", f"d={d}")
            lagrange_cases += 1
        w0 = [rng.rand_qi(-3, 3) for _ in range(d)]
        w1 = [QI(2, -3) * z for z in w0]
        require(ok_kahler_saturated(w0, w1), "KAHLER_SAT", f"d={d}")

    block_cases = 0
    for k in (1, 2, 3):
        for _ in range(n_block):
            m = 2
            V = [[rng.rand_qi(-2, 2) for _ in range(m + k)] for _ in range(m + k + 1)]
            G_full = qi_mat_add(qi_mat_mul(qi_mat_ct(V), V), qi_mat_eye(m + k))
            A = [row[:m] for row in G_full[:m]]
            B = [row[m:] for row in G_full[:m]]
            D = [row[m:] for row in G_full[m:]]
            Bh = qi_mat_ct(B)
            d, Dadj = qi_cleared_adjugate(D)
            require(ok_positive_scalar(d), "BLOCK_DET_POS", f"d={d}")
            require(ok_mat_eq(qi_mat_mul(D, Dadj), qi_mat_smul(d, qi_mat_eye(k))), "ADJ_ID")
            Ld = qi_mat_mul(B, qi_mat_mul(Dadj, Bh))
            Sd = qi_mat_sub(qi_mat_smul(d, A), Ld)
            require(ok_hermitian(Sd), "SCHUR_HERM_SD")
            require(ok_hermitian(Ld), "SCHUR_HERM_LD")
            x = [rng.rand_qi(-2, 2) for _ in range(m)]
            y = [rng.rand_qi(-2, 2) for _ in range(k)]
            require(ok_schur_congruence(G_full, Sd, D, Dadj, Bh, d, x, y), "SCHUR_CONGRUENCE")
            require(ok_kahler_2x2(Sd), "KAHLER_SD")
            require(ok_kahler_2x2(Ld), "KAHLER_LD")
            require(ok_det_superadditive(A, Sd, Ld, d), "DET_SUPERADD")
            require(ok_split_kahler_bound(A, Sd, Ld, d), "KAHLER_SPLIT_BOUND")
            require(ok_berry_split(A, Sd, Ld, d), "BERRY_SPLIT")
            block_cases += 1

    prod4 = Z1
    prod8 = Z1
    for idx, (a, b, c) in enumerate(OCTA_TRIS):
        barg = bargmann_tri(OCTA_VERTS[a], OCTA_VERTS[b], OCTA_VERTS[c])
        require(ok_qi_eq(barg, QI(1, 1)), "BARGMANN_PLAQUETTE", f"idx={idx} barg={barg}")
        prod8 = prod8 * barg
        prod4 = prod8 if idx == 3 else prod4
    require(ok_qi_eq(prod4, QI(-4)), "BARGMANN_PROD4", f"p4={prod4}")
    require(ok_qi_eq(prod8, QI(16)), "BARGMANN_PROD8", f"p8={prod8}")

    return {"lagrange_sos_cases": lagrange_cases, "block_congruence_cases": block_cases, "bargmann_product_8": "16"}


# =============================================================================
# 4. Part A(2): singular 3-block associator, 4x4 witness, singular congruence
# =============================================================================

def check_dark_cross_zero(MCD, MDC, MDD, Dp):
    """Returns (U == 0 and V == 0, U, V) with U = M_CD (I - D^+ M_DD), V = (I - M_DD D^+) M_DC."""
    ID = qi_mat_eye(len(MDD))
    U = qi_mat_mul(MCD, qi_mat_sub(ID, qi_mat_mul(Dp, MDD)))
    V = qi_mat_mul(qi_mat_sub(ID, qi_mat_mul(MDD, Dp)), MDC)
    return qi_mat_is_zero(U) and qi_mat_is_zero(V), U, V


def split_blocks(M, nA, nC):
    """Split a square matrix into the 9 blocks of a (nA, nC, nD) partition."""
    cuts = [(0, nA), (nA, nA + nC), (nA + nC, len(M))]
    names = "ACD"
    return {names[r] + names[c]: [row[c0:c1] for row in M[r0:r1]]
            for r, (r0, r1) in enumerate(cuts) for c, (c0, c1) in enumerate(cuts)}


def associator_report(M, nA, nC):
    """Nested-vs-joint Schur associator with Moore-Penrose inverses, plus closed-form prediction."""
    b = split_blocks(M, nA, nC)
    nD = len(M) - nA - nC
    MAA, MAC, MAD, MCA, MCC, MCD, MDA, MDC, MDD = (b[k] for k in ("AA", "AC", "AD", "CA", "CC", "CD", "DA", "DC", "DD"))
    Dp = qi_moore_penrose(MDD)
    Cp = qi_mat_sub(MCC, qi_mat_mul(MCD, qi_mat_mul(Dp, MDC)))
    Cpp = qi_moore_penrose(Cp)
    Ap = qi_mat_sub(MAA, qi_mat_mul(MAD, qi_mat_mul(Dp, MDA)))
    BACp = qi_mat_sub(MAC, qi_mat_mul(MAD, qi_mat_mul(Dp, MDC)))
    BCAp = qi_mat_sub(MCA, qi_mat_mul(MCD, qi_mat_mul(Dp, MDA)))
    nested = qi_mat_sub(Ap, qi_mat_mul(BACp, qi_mat_mul(Cpp, BCAp)))
    MBB = qi_vstack(qi_hstack(MCC, MCD), qi_hstack(MDC, MDD))
    MAB = qi_hstack(MAC, MAD)
    MBA = qi_vstack(MCA, MDA)
    MBBp = qi_moore_penrose(MBB)
    assoc = qi_mat_sub(nested, qi_mat_sub(MAA, qi_mat_mul(MAB, qi_mat_mul(MBBp, MBA))))
    range_ok = (qi_mat_eq(MAB, qi_mat_mul(MAB, qi_mat_mul(MBBp, MBB)))
                and qi_mat_eq(MBA, qi_mat_mul(MBB, qi_mat_mul(MBBp, MBA))))
    dcz, U, V = check_dark_cross_zero(MCD, MDC, MDD, Dp)
    IC, ID = qi_mat_eye(nC), qi_mat_eye(nD)
    L_inv = qi_vstack(qi_hstack(IC, qi_mat_mul(MCD, Dp)), qi_hstack(qi_mat_zero(nD, nC), ID))
    R_inv = qi_vstack(qi_hstack(IC, qi_mat_zero(nC, nD)), qi_hstack(qi_mat_mul(Dp, MDC), ID))
    Yt = qi_mat_mul(qi_mat_mul(MAB, MBBp), L_inv)
    Zt = qi_mat_mul(R_inv, qi_mat_mul(MBBp, MBA))
    YtC, YtD = [r[:nC] for r in Yt], [r[nC:] for r in Yt]
    ZtC, ZtD = Zt[:nC], Zt[nC:]
    QC = qi_mat_sub(IC, qi_mat_mul(Cp, Cpp))
    PC = qi_mat_sub(IC, qi_mat_mul(Cpp, Cp))
    pred = qi_mat_sub(
        qi_mat_add(qi_mat_mul(YtC, qi_mat_mul(qi_mat_mul(QC, U), ZtD)),
                   qi_mat_mul(YtD, qi_mat_mul(qi_mat_mul(V, PC), ZtC))),
        qi_mat_mul(YtD, qi_mat_mul(qi_mat_mul(V, qi_mat_mul(Cpp, U)), ZtD)),
    )
    return {"assoc": assoc, "pred": pred, "range_ok": range_ok, "dark_cross_zero": dcz}


def ok_associator_closed_form(M, nA, nC):
    """Closed-form associator verifier: requires range inclusion AND exact formula match."""
    rep = associator_report(M, nA, nC)
    return rep["range_ok"] and qi_mat_eq(rep["assoc"], rep["pred"])


def ok_associator_vanishes(M, nA, nC):
    return qi_mat_is_zero(associator_report(M, nA, nC)["assoc"])


def ok_dark_cross_zero(M, nA, nC):
    return associator_report(M, nA, nC)["dark_cross_zero"]


def random_3block(rng, t):
    nA, nC, nD = 2, 1 + (t % 2), 1 + ((t // 2) % 2)
    if t % 5 == 0:
        MDD = qi_mat_zero(nD, nD)
    elif nD == 2 and t % 5 != 4:
        v = [rng.rand_qi(-1, 1) for _ in range(2)]
        sgn = QI(1 if t % 2 == 0 else -1)
        MDD = [[sgn * v[i] * v[j].conj() for j in range(2)] for i in range(2)]
    else:
        MDD = rng.rand_herm(nD, -1, 1)
    MCC = rng.rand_herm(nC, -1, 1)
    MAA = rng.rand_herm(nA, -2, 2)
    MAC = [[rng.rand_qi(-1, 1) for _ in range(nC)] for _ in range(nA)]
    MAD = [[rng.rand_qi(-1, 1) for _ in range(nD)] for _ in range(nA)]
    MCD = [[rng.rand_qi(-1, 1) for _ in range(nD)] for _ in range(nC)]
    top = qi_hstack(qi_hstack(MAA, MAC), MAD)
    mid = qi_hstack(qi_hstack(qi_mat_ct(MAC), MCC), MCD)
    bot = qi_hstack(qi_hstack(qi_mat_ct(MAD), qi_mat_ct(MCD)), MDD)
    return top + mid + bot, nA, nC


BERRY_M4 = [
    [QI(2), Z0, Z1, Z0],
    [Z0, QI(2), Z0, ZI],
    [Z1, Z0, Z0, Z1],
    [Z0, -ZI, Z1, Z0],
]
# M4 = V^* diag(2, 2, 1, -3) V: inertia (3, 1), V invertible (det V = -1/2).
KREIN_ETA4 = [[QI(2), Z0, Z0, Z0], [Z0, QI(2), Z0, Z0], [Z0, Z0, Z1, Z0], [Z0, Z0, Z0, QI(-3)]]
KREIN_V4 = [
    [Z1, Z0, QI(Fraction(1, 2)), Z0],
    [Z0, Z1, Z0, QI(0, Fraction(1, 2))],
    [Z0, Z0, QI(Fraction(1, 2)), QI(Fraction(1, 2))],
    [Z0, Z0, QI(Fraction(1, 2)), QI(Fraction(-1, 2))],
]


# Exact, deterministic Part A(2) category counts (seeded LCG), keyed by the number of cases.
A2_EXPECTED_COUNTS = {
    1000: {"range_included": 852, "dark_cross_zero": 293, "nonzero_leakage": 557, "isotropic_cancel": 2},
    12: {"range_included": 10, "dark_cross_zero": 2, "nonzero_leakage": 8, "isotropic_cancel": 0},
}


def verify_part_a2(n_cases=1000):
    require(n_cases in A2_EXPECTED_COUNTS, "A2_UNPINNED_CASE_COUNT", f"n_cases={n_cases}")
    rng = DetRNG(2026120102)
    counts = {"range_included": 0, "dark_cross_zero": 0, "nonzero_leakage": 0, "isotropic_cancel": 0}
    for t in range(n_cases):
        M, nA, nC = random_3block(rng, t)
        rep = associator_report(M, nA, nC)
        if rep["range_ok"]:
            require(ok_mat_eq(rep["assoc"], rep["pred"]), "ASSOC_FORMULA_RESIDUAL", f"t={t}")
            counts["range_included"] += 1
            if rep["dark_cross_zero"]:
                require(ok_mat_zero(rep["assoc"]), "DARK_CROSS_ZERO_VIOLATION", f"t={t}")
                counts["dark_cross_zero"] += 1
            elif qi_mat_is_zero(rep["assoc"]):
                counts["isotropic_cancel"] += 1
            else:
                counts["nonzero_leakage"] += 1
    require(ok_counts_exact(counts, A2_EXPECTED_COUNTS[n_cases]), "A2_EXACT_COUNTS", f"{counts}")

    require(ok_hermitian(BERRY_M4), "M4_HERM")
    require(ok_mat_eq(qi_mat_mul(qi_mat_ct(KREIN_V4), qi_mat_mul(KREIN_ETA4, KREIN_V4)), BERRY_M4), "M4_KREIN_GRAM")
    require(ok_qi_eq(qi_det_exact(KREIN_V4), QI(Fraction(-1, 2))), "M4_V_INVERTIBLE")
    rep4 = associator_report(BERRY_M4, 2, 1)
    require(ok_mat_eq(rep4["assoc"], [[Z0, QI(0, -1)], [ZI, Z0]]), "M4_BERRY_LEAKAGE")
    require(ok_associator_closed_form(BERRY_M4, 2, 1), "M4_CLOSED_FORM")

    u = [Z1, ZI]
    D_s = [[u[i] * u[j].conj() for j in range(2)] for i in range(2)]
    Dp_s = qi_moore_penrose(D_s)
    B_s = [[QI(2, 1) * u[j].conj() for j in range(2)], [QI(-1, 3) * u[j].conj() for j in range(2)]]
    Bh_s = qi_mat_ct(B_s)
    require(ok_mat_eq(qi_mat_mul(D_s, qi_mat_mul(Dp_s, Bh_s)), Bh_s), "SING_RANGE_INC")
    Ld_s = qi_mat_mul(B_s, qi_mat_mul(Dp_s, Bh_s))
    A_s = qi_mat_add(Ld_s, qi_mat_eye(2))
    G_s = qi_vstack(qi_hstack(A_s, B_s), qi_hstack(Bh_s, D_s))
    S_s = qi_mat_sub(A_s, Ld_s)
    require(ok_schur_congruence(G_s, S_s, D_s, Dp_s, Bh_s, 1, [QI(3, -1), QI(2, 4)], [QI(-2, 1), QI(1, -3)]),
            "SING_CONGRUENCE")
    out = {"tested_3block": n_cases, "witness_4x4_delta_omega_01": -2, "witness_4x4_inertia": "(3,1)"}
    out.update(counts)
    return out


# =============================================================================
# 5. Part B: CholeskyDD / HermCholeskyDD verifiers and rational LDL^T certificates
# =============================================================================

def check_cholesky_dd_int(Z, L, D_diag, d_scale):
    """Real symmetric integer CholeskyDD: R = d*Z - L diag(D) L^T must be diagonally dominant."""
    check_int(d_scale, "d_scale")
    if d_scale <= 0:
        return False
    n = len(Z)
    if not all(len(row) == n for row in Z):
        return False
    for i in range(n):
        for j in range(n):
            check_int(Z[i][j], f"Z[{i}][{j}]")
    r = len(D_diag)
    if len(L) != n or any(len(row) != r for row in L):
        return False
    for i in range(n):
        for k in range(r):
            check_int(L[i][k], f"L[{i}][{k}]")
    for k in range(r):
        check_int(D_diag[k], f"D[{k}]")
        if D_diag[k] < 0:
            return False
    for i in range(n):
        for j in range(n):
            if Z[i][j] != Z[j][i]:
                return False
    for i in range(n):
        R_row = [d_scale * Z[i][j] - sum(D_diag[k] * L[i][k] * L[j][k] for k in range(r)) for j in range(n)]
        off_abs = sum(abs(R_row[j]) for j in range(n) if j != i)
        if R_row[i] < off_abs:
            return False
    return True


def check_herm_cholesky_dd_zi(M, L, D_diag, d_scale):
    """Hermitian Z[i] CholeskyDD: R = d*M - L diag(D) L^* must be l1-diagonally dominant."""
    check_int(d_scale, "d_scale")
    if d_scale <= 0:
        return False
    n = len(M)
    if not all(len(row) == n for row in M):
        return False
    for i in range(n):
        for j in range(n):
            check_gauss_int(M[i][j], f"M[{i}][{j}]")
    if not qi_is_hermitian(M):
        return False
    r = len(D_diag)
    if len(L) != n or any(len(row) != r for row in L):
        return False
    for i in range(n):
        for k in range(r):
            check_gauss_int(L[i][k], f"L[{i}][{k}]")
    for k in range(r):
        check_int(D_diag[k], f"D[{k}]")
        if D_diag[k] < 0:
            return False
    for i in range(n):
        R_row = [QI(d_scale) * M[i][j] - sum((QI(D_diag[k]) * L[i][k] * L[j][k].conj() for k in range(r)), Z0)
                 for j in range(n)]
        off_l1 = sum((R_row[j].l1_norm() for j in range(n) if j != i), Fraction(0))
        if R_row[i].re < off_l1:
            return False
    return True


def rational_ldlt_cleared_int(M):
    """Rational LDL^T of a square integer matrix with denominators cleared afterwards
    (plain rational elimination, not a fraction-free scheme). Returns (d_scale, L_int, D_int)
    with d_scale * M = L diag(D) L^T, or None if a non-positive pivot occurs (M not positive
    definite). Fails closed (VerificationError) on any non-`int` entry (bool, float, Fraction)
    and on a non-square or non-symmetric input."""
    n = len(M)
    for i in range(n):
        require(len(M[i]) == n, "LDLT_NOT_SQUARE", f"row {i}")
        for j in range(n):
            check_int(M[i][j], f"M[{i}][{j}]")
    for i in range(n):
        for j in range(i):
            require(M[i][j] == M[j][i], "LDLT_NOT_SYMMETRIC", f"M[{i}][{j}] != M[{j}][{i}]")
    A = [[Fraction(x) for x in row] for row in M]
    Lq = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    Dq = []
    for k in range(n):
        pv = A[k][k]
        if pv <= 0:
            return None
        Dq.append(pv)
        for i in range(k + 1, n):
            Lq[i][k] = A[i][k] / pv
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = A[i][j] - Lq[i][k] * pv * Lq[j][k]
    col_den = []
    for k in range(n):
        den = 1
        for i in range(n):
            q = Lq[i][k].denominator
            den = den // gcd(den, q) * q
        col_den.append(den)
    D_rat = [Dq[k] / (col_den[k] * col_den[k]) for k in range(n)]
    d_scale = 1
    for dr in D_rat:
        d_scale = d_scale // gcd(d_scale, dr.denominator) * dr.denominator
    L_int = [[int(Lq[i][k] * col_den[k]) for k in range(n)] for i in range(n)]
    D_int = [int(D_rat[k] * d_scale) for k in range(n)]
    return d_scale, L_int, D_int


def ok_cholesky_dd(Z, L, D_diag, d_scale):
    return check_cholesky_dd_int(Z, L, D_diag, d_scale)


def ok_herm_cholesky_dd(M, L, D_diag, d_scale):
    return check_herm_cholesky_dd_zi(M, L, D_diag, d_scale)


def is_ldlt_exact(M, cert):
    d_scale, L, D = cert
    n = len(M)
    return all(d_scale * M[i][j] == sum(D[k] * L[i][k] * L[j][k] for k in range(n)) for i in range(n) for j in range(n))


def ok_ldlt_certificate(M):
    cert = rational_ldlt_cleared_int(M)
    return cert is not None and is_ldlt_exact(M, cert) and check_cholesky_dd_int(M, cert[1], cert[2], cert[0])


def ok_int_quad_nonneg(Z, x):
    return sum(Z[i][j] * x[i] * x[j] for i in range(len(x)) for j in range(len(x))) >= 0


def ok_herm_quad_nonneg(M, x):
    q = qi_quad_form(M, x)
    return q.im == 0 and q.re >= 0


def ok_within_budget(elapsed_ns, budget_ns):
    return elapsed_ns < budget_ns


REAL4_Z = [[6, 2, 1, 0], [2, 6, 2, 1], [1, 2, 6, 2], [0, 1, 2, 6]]
REAL4_L = [[2, 0, 0, 0], [1, 2, 0, 0], [0, 1, 2, 0], [0, 0, 1, 2]]
HERM4_M = [
    [QI(7), QI(2, 2), QI(1), Z0],
    [QI(2, -2), QI(7), QI(2, 2), QI(1)],
    [QI(1), QI(2, -2), QI(7), QI(2, 2)],
    [Z0, QI(1), QI(2, -2), QI(7)],
]
HERM4_L = [[QI(2), Z0, Z0, Z0], [QI(1, -1), QI(2), Z0, Z0], [Z0, QI(1, -1), QI(2), Z0], [Z0, Z0, QI(1, -1), QI(2)]]


def verify_part_b(dims=(4, 8, 16, 24), herm_dims=(4, 8, 12), n_qf=20):
    """Computed LDL^T certificates (genuine checks) plus RUNTIME BENCHMARKS.

    The Z = L L^T + R_dd and Hermitian stress matrices pass by construction: they measure the
    checker's running time and exercise it at size, but are NOT independent evidence of
    soundness (that is the Lean theorem). Timings are integer nanoseconds."""
    rng = DetRNG(2026120103)
    hankel6 = [[sum(j ** (r + c) for j in range(1, 7)) for c in range(6)] for r in range(6)]
    require(ok_ldlt_certificate(hankel6), "LDLT_HANKEL6")

    runtime_benchmark_us = {}
    for n in dims:
        ts = time.perf_counter_ns()
        # Computed (not constructed) certificate on a PD Gram matrix A^T A + I.
        A = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(n)]
        gram = [[sum(A[t][i] * A[t][j] for t in range(n)) + int(i == j) for j in range(n)] for i in range(n)]
        require(ok_ldlt_certificate(gram), "LDLT_GRAM", f"n={n}")
        # Runtime benchmark (passes by construction): Z = L L^T + R with R diagonally dominant.
        L = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(n)]
        R = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                R[i][j] = R[j][i] = rng.randint(-1, 1)
        for i in range(n):
            R[i][i] = sum(abs(R[i][j]) for j in range(n) if j != i) + 2
        Z = [[sum(L[i][k] * L[j][k] for k in range(n)) + R[i][j] for j in range(n)] for i in range(n)]
        require(ok_cholesky_dd(Z, L, [1] * n, 1), "CHOLESKY_DD_N", f"n={n}")
        elapsed = time.perf_counter_ns() - ts
        require(ok_within_budget(elapsed, 60_000_000_000), "KILL_GATE_TIME", f"n={n} ns={elapsed}")
        runtime_benchmark_us[f"n={n}"] = elapsed // 1000
        for _ in range(n_qf):
            xv = [rng.randint(-5, 5) for _ in range(n)]
            require(ok_int_quad_nonneg(Z, xv), "CHOLESKY_DD_QF", f"n={n}")

    for n in herm_dims:
        # Runtime benchmark (passes by construction): M = L diag(D) L^* + R_dd.
        Lh = [[rng.rand_qi(-2, 2) for _ in range(n)] for _ in range(n)]
        Dh = [1 + (k % 3) for k in range(n)]
        Rh = rng.rand_herm(n, -1, 1)
        for i in range(n):
            Rh[i][i] = QI(sum((Rh[i][j].l1_norm() for j in range(n) if j != i), Fraction(0)) + 3)
        Ldlt = [[sum((QI(Dh[k]) * Lh[i][k] * Lh[j][k].conj() for k in range(n)), Z0) for j in range(n)]
                for i in range(n)]
        Mh = qi_mat_add(Ldlt, Rh)
        require(ok_herm_cholesky_dd(Mh, Lh, Dh, 1), "HERM_CHOLESKY_DD", f"n={n}")
        for _ in range(n_qf):
            require(ok_herm_quad_nonneg(Mh, [rng.rand_qi(-3, 3) for _ in range(n)]), "HERM_CHOLESKY_QF", f"n={n}")

    require(ok_cholesky_dd(REAL4_Z, REAL4_L, [1, 1, 1, 1], 1), "LEAN_WITNESS_REAL4")
    require(ok_herm_cholesky_dd(HERM4_M, HERM4_L, [1, 1, 1, 1], 1), "LEAN_WITNESS_HERM4")
    return {"runtime_benchmark_us_not_a_proof": runtime_benchmark_us, "herm_benchmark_dims": list(herm_dims)}


# =============================================================================
# 6. Part C: PTKrein spectral laws, 2x2 phase diagram, Schur intertwining preservation
# =============================================================================

SIGMA_X = [[Z0, Z1], [Z1, Z0]]


def pt_ham2(gamma, kappa):
    return [[QI(0, gamma), QI(kappa)], [QI(kappa), QI(0, -gamma)]]


def pt_metric2(gamma, kappa):
    return [[QI(kappa), QI(0, -gamma)], [QI(0, gamma), QI(kappa)]]


def check_pt_unbroken_posdef(gamma, kappa):
    """Sylvester criterion for strict positive definiteness of G_PT(gamma, kappa)."""
    G = pt_metric2(gamma, kappa)
    return G[0][0].re > 0 and G[0][0].re * G[1][1].re - G[0][1].norm_sq() > 0


def ok_pt_unbroken_posdef(gamma, kappa):
    return check_pt_unbroken_posdef(gamma, kappa)


def ok_intertwines(eta, H):
    return qi_mat_eq(qi_mat_mul(eta, H), qi_mat_mul(qi_mat_ct(H), eta))


def ok_eigvec(H, v, lam):
    return qi_vec_eq(qi_mat_vec(H, v), [lam * x for x in v])


def ok_krein_pair(eta, u, v, value):
    return qi_inner(u, qi_mat_vec(eta, v)) == value


def ok_quad_negative(G, v):
    q = qi_quad_form(G, v)
    return q.im == 0 and q.re < 0


def verify_part_c(n_schur=15):
    rng = DetRNG(2026120104)
    require(ok_mat_eq(qi_mat_mul(SIGMA_X, SIGMA_X), qi_mat_eye(2)), "ETA_INVOL")
    require(ok_hermitian(SIGMA_X), "ETA_HERM")

    H_unb = pt_ham2(3, 5)
    require(ok_intertwines(SIGMA_X, H_unb), "PT_INTER_P")
    require(ok_intertwines(pt_metric2(3, 5), H_unb), "PT_INTER_G")
    require(ok_pt_unbroken_posdef(3, 5), "PT_UNBROKEN_PD")
    v_plus, v_minus = [QI(5), QI(4, -3)], [QI(5), QI(-4, -3)]
    require(ok_eigvec(H_unb, v_plus, QI(4)), "UNB_EIG_PLUS")
    require(ok_eigvec(H_unb, v_minus, QI(-4)), "UNB_EIG_MINUS")
    require(ok_krein_pair(SIGMA_X, v_plus, v_minus, Z0), "UNB_ETA_ORTHO")
    require(ok_krein_pair(SIGMA_X, v_plus, v_plus, QI(40)), "UNB_KREIN_POS")
    require(ok_krein_pair(SIGMA_X, v_minus, v_minus, QI(-40)), "UNB_KREIN_NEG")

    H_brk = pt_ham2(5, 3)
    v_b1, v_b2 = [QI(3), QI(0, -1)], [QI(1), QI(0, -3)]
    require(ok_eigvec(H_brk, v_b1, QI(0, 4)), "BRK_EIG_1")
    require(ok_eigvec(H_brk, v_b2, QI(0, -4)), "BRK_EIG_2")
    require(ok_krein_pair(SIGMA_X, v_b1, v_b1, Z0), "BRK_NULL_1")
    require(ok_krein_pair(SIGMA_X, v_b2, v_b2, Z0), "BRK_NULL_2")
    require(not ok_krein_pair(SIGMA_X, v_b1, v_b2, Z0), "BRK_CONJ_PAIRING")

    H_ep2 = pt_ham2(4, 4)
    require(ok_mat_zero(qi_mat_mul(H_ep2, H_ep2)), "EP2_NILPOTENT")
    require(not ok_mat_zero(H_ep2), "EP2_DEFECTIVE_NONZERO")
    w_ep2 = [Z1, Z0]
    v_ep2 = qi_mat_vec(H_ep2, w_ep2)
    require(ok_vec_eq(v_ep2, [QI(0, 4), QI(4)]), "EP2_EIGENVEC")
    require(ok_krein_pair(SIGMA_X, v_ep2, v_ep2, Z0), "EP2_NULL_NORM")
    require(ok_krein_pair(SIGMA_X, v_ep2, w_ep2, QI(4)), "EP2_CROSS_PAIRING")
    require(ok_vec_eq(qi_mat_vec(pt_metric2(4, 4), v_ep2), [Z0, Z0]), "EP2_METRIC_DARK_MODE")

    schur_cases = 0
    for m, k in ((2, 2), (3, 2), (2, 3)):
        for _ in range(n_schur):
            etaA = [[QI(1 - 2 * (i % 2)) if i == j else Z0 for j in range(m)] for i in range(m)]
            etaD = [[QI(1 - 2 * (i % 2)) if i == j else Z0 for j in range(k)] for i in range(k)]
            K_A = rng.rand_herm(m, -2, 2)
            K_D = qi_mat_add(rng.rand_herm(k, -2, 2), qi_mat_smul(QI(10), qi_mat_eye(k)))
            K_B = [[rng.rand_qi(-2, 2) for _ in range(k)] for _ in range(m)]
            H_A, H_B = qi_mat_mul(etaA, K_A), qi_mat_mul(etaA, K_B)
            H_C, H_D = qi_mat_mul(etaD, qi_mat_ct(K_B)), qi_mat_mul(etaD, K_D)
            H_full = qi_vstack(qi_hstack(H_A, H_B), qi_hstack(H_C, H_D))
            eta_full = qi_vstack(qi_hstack(etaA, qi_mat_zero(m, k)), qi_hstack(qi_mat_zero(k, m), etaD))
            require(ok_intertwines(eta_full, H_full), "BLOCK_PT_INTER")
            d_D, D_adj = qi_cleared_adjugate(H_D)
            S_d = qi_mat_sub(qi_mat_smul(d_D, H_A), qi_mat_mul(H_B, qi_mat_mul(D_adj, H_C)))
            require(ok_intertwines(etaA, S_d), "PTKREIN_SCHUR_INTERTWINING", f"m={m} k={k}")
            schur_cases += 1
    return {"pt2_regimes": ["unbroken(3,5)", "ep2(4,4)", "broken(5,3)"], "ptkrein_schur_intertwining_cases": schur_cases}


# =============================================================================
# 7. R5 must-fail controls: genuinely failing inputs fed to the real verifiers
# =============================================================================

def perturbed(M, i, j, val, conj=False):
    out = [row[:] for row in M]
    out[i][j] = val
    out[j][i] = val.conj() if conj else val
    return out


def verify_r5_must_fail_controls():
    refused = {}

    # R5-1: real symmetric integer matrix that is NOT PSD: x = (1,0,0,-1) gives x^T Z x = -2.
    z_bad = perturbed(REAL4_Z, 0, 3, 7)
    x_bad = [1, 0, 0, -1]
    require(not ok_int_quad_nonneg(z_bad, x_bad), "R5_1_NEG_WITNESS")
    require(not ok_cholesky_dd(z_bad, REAL4_L, [1, 1, 1, 1], 1), "R5_1_DD_REFUSED")
    require(not ok_ldlt_certificate(z_bad), "R5_1_LDLT_REFUSED")
    refused["R5-1_REAL_NON_PSD"] = True

    # R5-2: Hermitian Z[i] matrix that is NOT PSD: x = (1, i, 0, 0) gives x^* M x = -2.
    m_bad = perturbed(HERM4_M, 0, 1, QI(2, 8), conj=True)
    xh_bad = [Z1, ZI, Z0, Z0]
    require(ok_hermitian(m_bad), "R5_2_STILL_HERMITIAN")
    require(not ok_herm_quad_nonneg(m_bad, xh_bad), "R5_2_NEG_WITNESS")
    require(not ok_herm_cholesky_dd(m_bad, HERM4_L, [1, 1, 1, 1], 1), "R5_2_HERM_DD_REFUSED")
    refused["R5-2_HERM_NON_PSD"] = True

    # R5-3a: zero out the C-D coupling of the 4x4 witness: M_BB = 0 so M_AB is outside its
    # row space (range inclusion fails); the closed-form associator verifier must refuse.
    m4_range_bad = perturbed(BERRY_M4, 2, 3, Z0)
    require(ok_hermitian(m4_range_bad), "R5_3A_STILL_HERMITIAN")
    require(not ok_associator_closed_form(m4_range_bad, 2, 1), "R5_3A_RANGE_VIOLATION_REFUSED")
    # R5-3b: on the witness itself DarkCrossZero fails, and the claim "associator = 0" must be refused.
    require(not ok_dark_cross_zero(BERRY_M4, 2, 1), "R5_3B_DCZ_REFUSED")
    require(not ok_associator_vanishes(BERRY_M4, 2, 1), "R5_3B_VANISHING_REFUSED")
    refused["R5-3_ASSOCIATOR_RANGE_AND_DCZ"] = True

    # R5-4: broken PT regime (5, 3): PD check refuses and a negative-norm witness exists.
    require(not ok_pt_unbroken_posdef(5, 3), "R5_4_PT_BROKEN_REFUSED")
    require(ok_quad_negative(pt_metric2(5, 3), [QI(0, 5), QI(3)]), "R5_4_NEG_NORM_WITNESS")
    refused["R5-4_PT_BROKEN_REGIME"] = True

    # R5-5: indefinite Hermitian 2x2 (x = (0,1) gives -1) must fail the Kahler bound check.
    g_indef = [[QI(1), QI(0, 2)], [QI(0, -2), QI(-1)]]
    require(ok_quad_negative(g_indef, [Z0, Z1]), "R5_5_NEG_WITNESS")
    require(not ok_kahler_2x2(g_indef), "R5_5_KAHLER_REFUSED")
    refused["R5-5_DROP_PSD_KAHLER"] = True

    # R5-6: EP2 metric G_PT(4,4) has kernel vector (i, 1); strict PD must be refused.
    require(not ok_pt_unbroken_posdef(4, 4), "R5_6_EP2_NOT_PD")
    refused["R5-6_EP2_METRIC_SINGULAR"] = True
    return refused


# =============================================================================
# 8. Bundle hygiene, public-theorem coverage and live axiom audit
# =============================================================================

EXPECTED_BUNDLE_FILES = (
    "ATTRIBUTION.md",
    "KahlerSchurPTKrein.lean",
    "KahlerSchurPTKrein/CholeskyDD.lean",
    "KahlerSchurPTKrein/GaussInt.lean",
    "KahlerSchurPTKrein/KahlerSchur.lean",
    "KahlerSchurPTKrein/PTKrein.lean",
    "KahlerSchurPTKrein/SingularAssociator.lean",
    "LICENSE",
    "VERIFICATION_RECEIPT.md",
    "VerifyAxioms.lean",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
    "test_kahler_schur_ptkrein_r5.py",
    "verify_kahler_schur_ptkrein.py",
)
ALLOWED_SUFFIXES = (".lean", ".py", ".md", ".toml", ".json")
ALLOWED_PLAIN_NAMES = ("LICENSE", "lean-toolchain")
NO_SPDX_HEADER_FILES = ("LICENSE", "lean-toolchain", "lake-manifest.json")
SPDX_TAG = "SPDX-License-Identifier: MIT"
SKIPPED_DIRS = (".lake", ".git", "__pycache__")
EXPECTED_LEAN_FILES = 7
SAFE_REL_PATH_RE = re.compile(r"[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*")
# Host-path leak detector. The pattern is assembled from pieces so that this source file
# never contains a literal host path itself.
HOST_PATH_RE = re.compile(r"/(?:" + "ho" + r"me|" + "Us" + r"ers|" + "ro" + r"ot)/|\$" + "HO" + "ME")
FORBIDDEN_LEAN_WORDS = (
    "sorry", "admit", "axiom", "native_decide", "unsafe", "extern", "implemented_by", "opaque",
    "partial", "macro", "macro_rules", "elab", "elab_rules", "Classical.choice", "Lean.ofReduceBool",
    "Lean.trustCompiler",
)
FORBIDDEN_LEAN_RES = tuple(re.compile(r"\b" + re.escape(w) + r"\b") for w in FORBIDDEN_LEAN_WORDS) + (
    re.compile(r"^\s*import\s+Mathlib\b", re.MULTILINE),
    re.compile(r"^\s*import\s+Lean\b", re.MULTILINE),
)
IMPORT_RE = re.compile(r"^\s*import\s+(\S+)", re.MULTILINE)
PROJECT_IMPORT_RE = re.compile(r"KahlerSchurPTKrein(?:\.[A-Za-z]+)*")
CHAR_LITERAL_RE = re.compile(r"'(?:\\.|[^\\'\n])'")
THEOREM_DECL_RE = re.compile(r"\s*(?:(private|protected)\s+)?theorem\s+([^\s({\[:]+)")
ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
EXPECTED_PUBLIC_THEOREMS = 266  # 131 GaussInt + 19 KahlerSchur + 81 SingularAssociator + 21 CholeskyDD + 14 PTKrein


def strip_lean_comments(text):
    """Character-level Lean 4 lexer pass: removes nested `/- ... -/` block comments (any depth,
    including doc comments) and `-- ...` line comments, and blanks the contents of string and
    character literals (escapes honoured). Comments become a single space so tokens never fuse.
    Fails closed on an unterminated block comment or string literal."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if depth > 0:
            if two == "/-":
                depth += 1
                i += 2
            elif two == "-/":
                depth -= 1
                i += 2
                if depth == 0:
                    out.append(" ")
            else:
                i += 1
        elif two == "/-":
            depth = 1
            i += 2
        elif two == "--":
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            require(j < n, "LEAN_UNTERMINATED_STRING", f"offset {i}")
            out.append('""')
            i = j + 1
        else:
            m = CHAR_LITERAL_RE.match(text, i) if text[i] == "'" else None
            prev = text[i - 1] if i > 0 else " "
            if m is not None and not (prev.isalnum() or prev in "_'!?"):
                out.append("' '")
                i = m.end()
            else:
                out.append(text[i])
                i += 1
    require(depth == 0, "LEAN_UNTERMINATED_COMMENT", f"depth={depth}")
    return "".join(out)


def bundle_files(track_dir):
    """Every regular file under track_dir (build/VCS/cache directories skipped), sorted."""
    found = []
    for root, dirs, files in os.walk(track_dir):
        dirs[:] = sorted(d for d in dirs if d not in SKIPPED_DIRS)
        found.extend(os.path.join(root, fn) for fn in sorted(files))
    return found


def rel_name(fp, track_dir):
    return os.path.relpath(fp, track_dir).replace(os.sep, "/")


def filename_allowed(rel):
    base = rel.rsplit("/", 1)[-1]
    return base.endswith(ALLOWED_SUFFIXES) or base in ALLOWED_PLAIN_NAMES


def check_lean_code(rel, text):
    code = strip_lean_comments(text)
    for pat in FORBIDDEN_LEAN_RES:
        require(pat.search(code) is None, "HYGIENE_FORBIDDEN_TOKEN", f"{rel}: {pat.pattern}")
    for mod in IMPORT_RE.findall(code):
        require(PROJECT_IMPORT_RE.fullmatch(mod) is not None, "HYGIENE_FOREIGN_IMPORT", f"{rel}: {mod}")
    return code


def verify_bundle_hygiene(track_dir):
    """Filename + content hygiene over the whole bundle (fail closed)."""
    with open(os.path.join(track_dir, "lake-manifest.json"), encoding="utf-8") as f:
        manifest = json.load(f)
    require(manifest.get("packages") == [], "HYGIENE_PURE_INIT_MANIFEST")
    with open(os.path.join(track_dir, "lean-toolchain"), encoding="utf-8") as f:
        toolchain = f.read().strip()
    require(toolchain == "leanprover/lean4:v4.36.0", "HYGIENE_TOOLCHAIN", toolchain)
    lean_count = 0
    rels = []
    for fp in bundle_files(track_dir):
        rel = rel_name(fp, track_dir)
        rels.append(rel)
        require(SAFE_REL_PATH_RE.fullmatch(rel) is not None, "HYGIENE_FILENAME", repr(rel))
        require(filename_allowed(rel), "HYGIENE_SUFFIX", rel)
        with open(fp, "rb") as f:
            data = f.read()
        require(b"\r" not in data, "HYGIENE_CRLF", rel)
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError as exc:
            raise VerificationError(f"FAIL [HYGIENE_NOT_UTF8]: {rel}") from exc
        require(HOST_PATH_RE.search(text) is None, "HYGIENE_LEAK", rel)
        if rel not in NO_SPDX_HEADER_FILES:
            require(SPDX_TAG in "\n".join(text.split("\n")[:3]), "HYGIENE_SPDX", rel)
        if rel.endswith(".lean"):
            lean_count += 1
            check_lean_code(rel, text)
    require(lean_count == EXPECTED_LEAN_FILES, "HYGIENE_LEAN_COUNT", f"count={lean_count}")
    require(sorted(rels) == sorted(EXPECTED_BUNDLE_FILES), "HYGIENE_BUNDLE_MANIFEST",
            f"extra={sorted(set(rels) - set(EXPECTED_BUNDLE_FILES))} "
            f"missing={sorted(set(EXPECTED_BUNDLE_FILES) - set(rels))}")
    return {"files_scanned": len(rels), "lean_files": lean_count}


def public_theorems(code):
    """Fully qualified names of all non-private `theorem` declarations in comment-free Lean code,
    tracking `namespace` / `section` / `end` scopes (fails closed on unbalanced scopes)."""
    scopes = []
    names = []
    for line in code.split("\n"):
        toks = line.split()
        if not toks:
            continue
        if toks[0] in ("namespace", "section"):
            scopes.append((toks[0], toks[1] if len(toks) > 1 else ""))
        elif toks[0] == "end":
            label = toks[1] if len(toks) > 1 else ""
            require(len(scopes) > 0 and scopes[-1][1] == label, "LEAN_SCOPE_MISMATCH", line.strip())
            scopes.pop()
        else:
            m = THEOREM_DECL_RE.match(line)
            if m is not None and m.group(1) != "private":
                names.append(".".join([lbl for kind, lbl in scopes if kind == "namespace"] + [m.group(2)]))
    require(len(scopes) == 0, "LEAN_SCOPE_UNCLOSED", f"{scopes}")
    return names


def collect_public_theorems(track_dir, expected_count):
    """Static inventory of every public theorem in the library modules."""
    names = []
    lib = [os.path.join(track_dir, "KahlerSchurPTKrein.lean")]
    lib_dir = os.path.join(track_dir, "KahlerSchurPTKrein")
    lib.extend(os.path.join(lib_dir, fn) for fn in sorted(os.listdir(lib_dir)) if fn.endswith(".lean"))
    for fp in lib:
        with open(fp, encoding="utf-8") as f:
            names.extend(public_theorems(strip_lean_comments(f.read())))
    require(len(set(names)) == len(names), "THEOREM_DUPLICATE")
    require(len(names) == expected_count, "THEOREM_COUNT", f"found={len(names)}")
    return names


def expected_axiom_targets(verify_axioms_text):
    return re.findall(r"^#print axioms\s+(\S+)", strip_lean_comments(verify_axioms_text), flags=re.MULTILINE)


def parse_axiom_output(out):
    """Map theorem name -> set of axioms, handling both Lean output forms (wrapped lines too)."""
    found = {}
    for name, axs in re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", out):
        found[name] = {a.strip() for a in axs.split(",") if a.strip()}
    for name in re.findall(r"'([^']+)'\s+does not depend on any axioms", out):
        found[name] = set()
    return found


def check_build(returncode, out):
    require(returncode == 0, "LAKE_BUILD_RC", out[-2000:])
    require("warning" not in out.lower(), "LAKE_BUILD_WARNING", out[-2000:])


def check_axiom_audit(returncode, out, targets, theorems):
    """Set equality: static public theorems == `#print axioms` targets == live Lean output,
    and every theorem's axioms are within {propext, Quot.sound}."""
    require(returncode == 0, "LIVE_LEAN_RC", out[-2000:])
    require(len(set(targets)) == len(targets), "AXIOM_TARGET_DUPLICATE")
    require(sorted(targets) == sorted(theorems), "AXIOM_TARGET_COVERAGE",
            f"unlisted={sorted(set(theorems) - set(targets))[:5]} unknown={sorted(set(targets) - set(theorems))[:5]}")
    found = parse_axiom_output(out)
    require(sorted(found) == sorted(targets), "AXIOM_PARSE_MISMATCH", f"parsed={len(found)}")
    for name, axs in found.items():
        require(axs <= ALLOWED_AXIOMS, "FORBIDDEN_AXIOM", f"{name}: {sorted(axs)}")
    return len(found)


def run_live_axiom_audit(track_dir):
    build = subprocess.run(["lake", "build"], cwd=track_dir, capture_output=True, text=True,
                           timeout=3600, check=False)
    check_build(build.returncode, build.stdout + build.stderr)
    theorems = collect_public_theorems(track_dir, EXPECTED_PUBLIC_THEOREMS)
    proc = subprocess.run(["lake", "env", "lean", "VerifyAxioms.lean"], cwd=track_dir,
                          capture_output=True, text=True, timeout=1200, check=False)
    with open(os.path.join(track_dir, "VerifyAxioms.lean"), encoding="utf-8") as f:
        targets = expected_axiom_targets(f.read())
    return check_axiom_audit(proc.returncode, proc.stdout + proc.stderr, targets, theorems)


def main():
    track_dir = os.path.dirname(os.path.abspath(__file__))
    t0 = time.perf_counter_ns()
    summary = {
        "part_a1_kahler_schur": verify_part_a1(),
        "part_a2_singular_associator": verify_part_a2(),
        "part_b_cholesky_dd": verify_part_b(),
        "part_c_ptkrein": verify_part_c(),
        "r5_must_fail_controls": verify_r5_must_fail_controls(),
        "bundle_hygiene": verify_bundle_hygiene(track_dir),
        "live_axioms_verified": run_live_axiom_audit(track_dir),
    }
    summary["elapsed_ms"] = (time.perf_counter_ns() - t0) // 1_000_000
    summary["status"] = "PASS"
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
