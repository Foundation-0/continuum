#!/usr/bin/env python3
"""Reproduce exact rational tests of projection, metric and orientation invariants."""

import hashlib
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent
CERT_PATH = OUT_DIR / "PLATONIC_WHITENING_CERT.json"

F0 = Fraction(0)
F1 = Fraction(1)
F2 = Fraction(2)


# ---------------------------------------------------------------- matrices

def zeros(n, m):
    return [[F0] * m for _ in range(n)]


def eye(n):
    return [[F1 if i == j else F0 for j in range(n)] for i in range(n)]


def transpose(A):
    return [list(col) for col in zip(*A)]


def matmul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    out = zeros(n, m)
    for i in range(n):
        row_i = A[i]
        Oi = out[i]
        for t in range(k):
            a = row_i[t]
            if a == 0:
                continue
            Bt = B[t]
            for j in range(m):
                Oi[j] += a * Bt[j]
    return out


def matadd(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def matsub(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def scale(A, c):
    return [[c * a for a in row] for row in A]


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def det(A):
    """Exact determinant by rational Gaussian elimination."""
    n = len(A)
    M = [row[:] for row in A]
    sign = 1
    d = F1
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return F0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            sign = -sign
        p = M[col][col]
        d *= p
        for r in range(col + 1, n):
            if M[r][col] != 0:
                f = M[r][col] / p
                for c in range(col, n):
                    M[r][c] -= f * M[col][c]
    return sign * d


def inv(A):
    """Exact inverse via Gauss-Jordan over Q."""
    n = len(A)
    M = [row[:] + eye(n)[i] for i, row in enumerate(A)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("singular matrix")
        M[col], M[piv] = M[piv], M[col]
        p = M[col][col]
        M[col] = [x / p for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f * b for a, b in zip(M[r], M[col])]
    return [row[n:] for row in M]


def max_abs_diff(A, B):
    if len(A) != len(B) or any(len(a) != len(b) for a, b in zip(A, B)):
        raise ValueError("matrix shape mismatch")
    return max((abs(a - b) for ra, rb in zip(A, B) for a, b in zip(ra, rb)),
               default=F0)


def projector(X):
    """Pi_X = X (X^T X)^{-1} X^T, exact over Q."""
    Xt = transpose(X)
    return matmul(matmul(X, inv(matmul(Xt, X))), Xt)


def gram_rows(X):
    """Pairwise row Gram G = X X^T (N x N)."""
    return matmul(X, transpose(X))


def faddeev_leverrier(S):
    """Elementary symmetric invariants e_1..e_d of eigenvalues of S."""
    d = len(S)
    I = eye(d)
    M = zeros(d, d)
    c = [F0] * (d + 1)
    c[d] = F1
    for k in range(1, d + 1):
        M = matadd(matmul(S, M), scale(I, c[d - k + 1]))
        c[d - k] = -trace(matmul(S, M)) / k
    return [((-1) ** k) * c[d - k] for k in range(1, d + 1)]


def cm_sq_dists(X):
    """Exact squared-distance matrix D_ij = ||x_i - x_j||^2 (rational)."""
    G = gram_rows(X)
    n = len(X)
    return [[G[i][i] + G[j][j] - 2 * G[i][j] for j in range(n)] for i in range(n)]


def cayley_menger_triple(D, i, j, k):
    """4x4 Cayley-Menger determinant on squared distances (bordered)."""
    idx = (i, j, k)
    M = zeros(4, 4)
    for a in range(3):
        for b in range(3):
            M[a][b] = D[idx[a]][idx[b]]
        M[a][3] = F1
        M[3][a] = F1
    return det(M)


def gram_triple_det(pts, i, j, k):
    """det of 3x3 Gram matrix of the three given points."""
    u, v, w = pts[i], pts[j], pts[k]
    G = [[sum(a * b for a, b in zip(p, q)) for q in (u, v, w)] for p in (u, v, w)]
    return det(G)


def align_score(X, Y):
    """Exact linear CKA: tr(Gx Gy)^2 / (tr(Gx^2) tr(Gy^2)) over Q."""
    Gx, Gy = gram_rows(X), gram_rows(Y)
    num = trace(matmul(Gx, Gy)) ** 2
    den = trace(matmul(Gx, Gx)) * trace(matmul(Gy, Gy))
    return num / den


# ------------------------------------------------------- rational geometry

def stereographic_point(p):
    """u(p) = (2p, ||p||^2 - 1) / (||p||^2 + 1) in Q^d, ||u||^2 = 1 exactly."""
    q = sum(x * x for x in p)
    den = q + 1
    return [2 * x / den for x in p] + [(q - 1) / den]


def sphere_points(d, count):
    pts = []
    base = [Fraction(i + 1, i + 2) for i in range(d - 1)]
    for n in range(count):
        p = [base[i] + Fraction(n * (i + 1), 7 + n) for i in range(d - 1)]
        pts.append(stereographic_point(p))
    return pts


def cayley_orthogonal(K):
    """Q = (I - K)(I + K)^{-1} in SO_d(Q) for skew-symmetric K."""
    d = len(K)
    I = eye(d)
    return matmul(matsub(I, K), inv(matadd(I, K)))


def householder(v):
    """H = I - 2 v v^T / (v^T v), det = -1."""
    d = len(v)
    vv = sum(x * x for x in v)
    H = eye(d)
    for i in range(d):
        for j in range(d):
            H[i][j] -= F2 * v[i] * v[j] / vv
    return H


def skew_from_seed(seed, d):
    K = zeros(d, d)
    for i in range(d):
        for j in range(i + 1, d):
            K[i][j] = Fraction(seed + i * d + j, 3 + (seed + i + j) % 5)
            K[j][i] = -K[i][j]
    return K


def det3_cols(u, v, w):
    """det[u, v, w] for three d=3 vectors."""
    return det([[u[0], v[0], w[0]],
                [u[1], v[1], w[1]],
                [u[2], v[2], w[2]]])


def det_perm(N, a, b):
    """Deterministic permutation: i -> (a*i + b) mod N, gcd(a, N) = 1."""
    return [(a * i + b) % N for i in range(N)]


def permute_rows(X, perm):
    return [X[perm[i]] for i in range(len(X))]


# ------------------------------------------------------------- check store

CHECKS = []


def check(suite, name, ok, detail=""):
    CHECKS.append({
        "suite": suite,
        "check": name,
        "status": "pass" if ok else "fail",
        "detail": detail,
    })
    return ok


# ---------------------------------------------------------------- builders

def build_X(N=12, d=4, salt=0):
    return [[Fraction((i * 7 + j * 3 + 1 + salt) % 11 + 1, (i + j + salt) % 5 + 2)
             for j in range(d)] for i in range(N)]


def build_A_gl4():
    return [[Fraction(2, 1), Fraction(1, 3), F0, Fraction(1, 5)],
            [Fraction(1, 2), Fraction(3, 1), Fraction(1, 7), F0],
            [F0, Fraction(1, 4), Fraction(2, 1), Fraction(1, 2)],
            [Fraction(1, 6), F0, Fraction(1, 3), Fraction(5, 2)]]


def build_W(d, k):
    return [[Fraction((i + 2 * j + 1), (i + j) % 4 + 3) for j in range(k)]
            for i in range(d)]


# ------------------------------------------------------------------- suites

def suite_A():
    X = build_X()
    d = 4
    A = build_A_gl4()
    Wx = build_W(d, 2)  # rank-2 readout => r = 2 < d = 4
    T = matmul(X, Wx)
    PiT = projector(T)

    # Case 1: pure gauge, no nuisance
    Y1 = matmul(X, A)
    PiX = projector(X)
    PiY1 = projector(Y1)
    check("A", "no-nuisance Pi_X == Pi_Y exactly (0/1 drift)",
          max_abs_diff(PiX, PiY1) == 0,
          "max|Pi_X - Pi_Y| = %s" % max_abs_diff(PiX, PiY1))
    check("A", "Pi_X idempotent (Pi^2 = Pi)",
          max_abs_diff(matmul(PiX, PiX), PiX) == 0)
    check("A", "Pi_X symmetric",
          max_abs_diff(transpose(PiX), PiX) == 0)
    check("A", "tr(Pi_X) = d exactly", trace(PiX) == d,
          "tr = %s" % trace(PiX))

    # Case 2: nuisance in complement of task readout, with Y W_Y = T
    Wy = matmul(inv(A), Wx)
    Z = build_X(12, 4, salt=5)
    # Nuisance orthogonal to col(T) and annihilated by W_Y: project each row
    # of Z off col(W_Y) in R^d, then lift into the complement of col(T).
    PiWY_d = projector(Wy)  # d x d projector onto col(W_Y)
    Zproj = [list(matmul([row], matsub(eye(d), PiWY_d))[0]) for row in Z]
    Nperp = matmul(matsub(eye(12), PiT), Zproj)
    check("A", "T^T N_perp = 0 exactly",
          max_abs_diff(matmul(transpose(T), Nperp), zeros(2, d)) == 0)
    Y2 = matadd(matmul(X, A), Nperp)
    TY = matmul(Y2, Wy)
    check("A", "Y W_Y = T exactly (task readout preserved)",
          max_abs_diff(TY, T) == 0)
    PiY2 = projector(Y2)
    PiT_Y = projector(TY)
    check("A", "task projector Pi_T preserved across frames with nuisance",
          max_abs_diff(PiT, PiT_Y) == 0)
    drift = max_abs_diff(PiX, PiY2)
    check("A", "full projector Pi_X != Pi_Y with nuisance (diverges)",
          drift > 0, "max drift = %s" % drift)


def suite_B():
    d = 4
    # isotropic cloud: X^T X = I exactly (rational orthogonal rows)
    K = skew_from_seed(1, d)
    Q = cayley_orthogonal(K)
    X = Q  # 4x4, X^T X = I
    S = matmul(transpose(X), X)
    e = faddeev_leverrier(S)
    check("B", "isotropic cloud has X^T X = I (kappa^2 = 1)",
          max_abs_diff(S, eye(d)) == 0,
          "e(S) = %s" % [str(x) for x in e])

    shears = [ [[Fraction(v) if i == j else F0 for j in range(d)]
                for i, v in enumerate([1, 2, 5, 10])] ]
    # dense non-orthogonal GL_4 shears with det != +-1
    for s in (2, 3, 5, 7, 11, 13):
        A = [[Fraction(1 if i == j else (s + i + j) % 3, 1 if i == j else (i + j + s) % 4 + 2)
              for j in range(d)] for i in range(d)]
        if det(A) not in (F0, F1, -F1):
            shears.append(A)

    pts = sphere_points(d, 8)
    D0 = cm_sq_dists(pts)
    cm0 = {(i, j, k): cayley_menger_triple(D0, i, j, k)
           for i, j, k in itertools.combinations(range(len(pts)), 3)}

    blind = 0
    detects = 0
    for A in shears:
        XA = matmul(X, A)
        PiX, PiXA = projector(X), projector(XA)
        if max_abs_diff(PiX, PiXA) == 0:
            blind += 1
        SA = matmul(transpose(XA), XA)
        eA = faddeev_leverrier(SA)
        S0 = matmul(transpose(X), X)
        e0 = faddeev_leverrier(S0)
        fl_detect = any(a != b for a, b in zip(e0, eA))
        ptsA = matmul(pts, transpose(A))  # shear the sphere points
        DA = cm_sq_dists(ptsA)
        cm_detect = any(cayley_menger_triple(DA, *t) != v for t, v in cm0.items())
        if fl_detect and cm_detect:
            detects += 1
    check("B", "hard whitening blind to all tested maps (Pi_XA == Pi_X)",
          blind == len(shears), "%d/%d shears" % (blind, len(shears)))
    check("B", "FL + 3-body CM invariants detect each tested map",
          detects == len(shears), "%d/%d shears" % (detects, len(shears)))
    return blind, detects


def suite_C():
    total_drift = F0
    for d in (3, 4):
        pts = sphere_points(d, 6)
        # sanity: unit norm exactly
        unit_ok = all(sum(x * x for x in u) == 1 for u in pts)
        check("C", "d=%d stereographic points on S^{d-1} with ||u||^2 = 1 in Q" % d,
              unit_ok)
        G0 = gram_rows(pts)
        S0 = matmul(transpose(pts), pts)
        e0 = faddeev_leverrier(S0)
        cm0 = [gram_triple_det(pts, *t)
               for t in itertools.combinations(range(len(pts)), 3)]
        for s in range(1, 4):
            Q = cayley_orthogonal(skew_from_seed(s, d))
            if det(Q) != 1:
                check("C", "d=%d Cayley Q det = +1" % d, False)
                continue
            ptsQ = matmul(pts, transpose(Q))
            GQ = gram_rows(ptsQ)
            SQ = matmul(transpose(ptsQ), ptsQ)
            eQ = faddeev_leverrier(SQ)
            cmQ = [gram_triple_det(ptsQ, *t)
                   for t in itertools.combinations(range(len(pts)), 3)]
            drift = max(max_abs_diff(G0, GQ),
                        max((abs(a - b) for a, b in zip(e0, eQ)), default=F0),
                        max((abs(a - b) for a, b in zip(cm0, cmQ)), default=F0))
            total_drift = max(total_drift, drift)
        v = [Fraction(1, 1 + i) for i in range(d)]
        H = householder(v)
        if det(H) != -1:
            check("C", "d=%d Householder det = -1" % d, False)
        ptsH = matmul(pts, transpose(H))
        GH = gram_rows(ptsH)
        SH = matmul(transpose(ptsH), ptsH)
        eH = faddeev_leverrier(SH)
        cmH = [gram_triple_det(ptsH, *t)
               for t in itertools.combinations(range(len(pts)), 3)]
        driftH = max(max_abs_diff(G0, GH),
                     max((abs(a - b) for a, b in zip(e0, eH)), default=F0),
                     max((abs(a - b) for a, b in zip(cm0, cmH)), default=F0))
        total_drift = max(total_drift, driftH)
    check("C", "O(d) invariance of Gram/CM/FL invariants: 0 drift",
          total_drift == 0, "max drift = %s" % total_drift)

    # chiral separation in d = 3
    pts = sphere_points(3, 4)
    i, j, k = 0, 1, 2
    o0 = det3_cols(pts[i], pts[j], pts[k])
    Q = cayley_orthogonal(skew_from_seed(9, 3))
    ptsQ = matmul(pts, transpose(Q))
    oQ = det3_cols(ptsQ[i], ptsQ[j], ptsQ[k])
    H = householder([Fraction(1), Fraction(2), Fraction(3)])
    ptsH = matmul(pts, transpose(H))
    oH = det3_cols(ptsH[i], ptsH[j], ptsH[k])
    check("C", "chiral: det[u,v,w] invariant (+1x) under SO(3)", oQ == o0,
          "%s -> %s" % (o0, oQ))
    check("C", "chiral: det[u,v,w] flips sign (-1x) under Householder O(3)\\SO(3)",
          o0 != 0 and oH == -o0, "%s -> %s" % (o0, oH))


def suite_D():
    X = build_X()
    d = 4
    Q = cayley_orthogonal(skew_from_seed(4, d))
    Yrot = matmul(X, Q)
    a_rot = align_score(X, Yrot)
    check("D", "O(d)-rotated frame: Align = 1 exactly", a_rot == 1,
          "Align = %s" % a_rot)

    A = build_A_gl4()
    Yshear = matmul(X, A)
    a_raw = align_score(X, Yshear)
    check("D", "GL_d-sheared frame: Align_raw < 1", a_raw < 1,
          "Align_raw = %s" % a_raw)
    PiX, PiY = projector(X), projector(Yshear)
    a_w = align_score(PiX, PiY)
    check("D", "whitened projectors: Align_whitened = 1 exactly", a_w == 1,
          "Align_w = %s" % a_w)

    N = len(X)
    perms = [(a, b) for a in (5, 7, 11) for b in range(5)]
    perms += [(1, b) for b in range(1, 6)]
    perms = perms[:20]
    wins = 0
    for (a, b) in perms:
        Yn = permute_rows(Yshear, det_perm(N, a, b))
        if align_score(X, Yn) < a_raw:
            wins += 1
    check("D", "20/20 scrambled-row nulls: Align_null < Align_true", wins == 20,
          "%d/20" % wins)
    return wins


def suite_E():
    X = build_X(salt=3)
    A = [[Fraction(x) if i == j else F0 for j, x in enumerate([100, 30, 5, 1])]
         for i in range(4)]
    Y = matmul(X, A)
    a_raw = align_score(X, Y)
    PiX, PiY = projector(X), projector(Y)
    a_w = align_score(PiX, PiY)
    check("E", "strong GL_4 reparam: Align_raw < 1/2", a_raw < Fraction(1, 2),
          "Align_raw = %s" % a_raw)
    check("E", "whitened Grassmannian alignment = 1 exactly (Pi_X = Pi_Y)",
          max_abs_diff(PiX, PiY) == 0 and a_w == 1, "Align_w = %s" % a_w)


def suite_F():
    """Check normalized actions and the full-rank boundary directly."""
    for rows in (2, 3, 4):
        X = build_X(rows, 2)
        P = projector(X)
        G = gram_rows(X)
        for k in (Fraction(-3, 2), F0, Fraction(2, 3)):
            for A in ([[F1, k], [F0, F1]], [[F2, F0], [F0, k or -F1]]):
                Y = matmul(X, A)
                B = matmul(inv(matmul(transpose(X), X)), matmul(transpose(X), Y))
                check("F", "coordinate recovery and Gram separation",
                      projector(Y) == P and B == A and det(B) != 0 and
                      (gram_rows(Y) == G) == (gram_rows(A) == eye(2)),
                      f"rows={rows}, A={[[str(x) for x in row] for row in A]}")
    for d in (2, 3):
        X = build_X(d, d)
        for Q, sign in ((cayley_orthogonal(skew_from_seed(2, d)), 1),
                        (householder([Fraction(1, i+1) for i in range(d)]), -1)):
            Y = matmul(X, Q)
            check("F", f"d={d} orthogonal action with determinant {sign}",
                  gram_rows(Q) == eye(d) and det(Q) == sign and
                  gram_rows(Y) == gram_rows(X) and det(X) != 0 and det(Y) == sign * det(X))
    X = [[F1, F0], [F0, F0]]
    D = [[F1, F0], [F0, F2]]
    check("F", "rank deficiency can hide metric distortion",
          gram_rows(D) != eye(2) and matmul(X, D) == X)


def main():
    CHECKS.clear()
    suite_A()
    n_blind, n_detects = suite_B()
    suite_C()
    n_null = suite_D()
    suite_E()
    suite_F()

    failures = sum(1 for c in CHECKS if c["status"] == "fail")
    cert = {
        "experiment": "platonic whitening vs Cayley-Menger O(d) invariants",
        "arithmetic": "exact Q (fractions.Fraction), zero floats",
        "summary": {
            "total_checks": len(CHECKS),
            "failures": failures,
            "whitening_blind_shears": n_blind,
            "caelis_shear_detects": n_detects,
            "null_dominance": "%d/20" % n_null,
        },
        "checks": CHECKS,
    }
    payload = (json.dumps(cert, sort_keys=True, indent=2) + "\n").encode("utf-8")
    CERT_PATH.write_bytes(payload)
    sha = hashlib.sha256(payload).hexdigest()
    print("checks=%d failures=%d cert_sha256=%s" % (len(CHECKS), failures, sha))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
