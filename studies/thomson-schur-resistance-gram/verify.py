#!/usr/bin/env python3
"""Exact-Z/Q verification suite: Thomson-Dirichlet duality, Kron/Schur reduction,
Foster's theorem, Sherman-Morrison Rayleigh updates, resistance-distance
Gram embeddability, and Faddeev-LeVerrier resolvent identities.

Pure stdlib. All arithmetic is exact fractions.Fraction; no floats anywhere.
Deterministic: no randomness, no timestamps, sorted JSON keys.
"""

import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent
CERT_PATH = OUT_DIR / "THOMSON_SCHUR_GRAM_CERT.json"

total = 0
failures = 0
failure_labels = []


def check(cond, label):
    global total, failures
    total += 1
    if not cond:
        failures += 1
        failure_labels.append(label)


# ---------------------------------------------------------------- exact linalg

def zeros(r, c):
    return [[Fraction(0)] * c for _ in range(r)]


def eye(n):
    m = zeros(n, n)
    for i in range(n):
        m[i][i] = Fraction(1)
    return m


def matmul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    out = zeros(r, c)
    for i in range(r):
        for j in range(c):
            s = Fraction(0)
            for t in range(k):
                s += A[i][t] * B[t][j]
            out[i][j] = s
    return out


def matvec(A, x):
    return [sum((A[i][j] * x[j] for j in range(len(x))), Fraction(0)) for i in range(len(A))]


def transpose(A):
    return [list(row) for row in zip(*A)]


def add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def scale(A, s):
    return [[x * s for x in row] for row in A]


def quad(A, x):
    """x^T A x"""
    return sum((x[i] * A[i][j] * x[j] for i in range(len(x)) for j in range(len(x))), Fraction(0))


def solve(A, b):
    """Exact Gauss-Jordan solve of A x = b (A square, nonsingular)."""
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("singular matrix")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
    return [M[i][n] for i in range(n)]


def inverse(A):
    n = len(A)
    cols = []
    for i in range(n):
        e = [Fraction(0)] * n
        e[i] = Fraction(1)
        cols.append(solve(A, e))
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def det(A):
    n = len(A)
    M = [list(row) for row in A]
    d = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            d = -d
        d *= M[col][col]
        pv = M[col][col]
        for r in range(col + 1, n):
            if M[r][col] != 0:
                f = M[r][col] / pv
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
    return d


def rank(A):
    n = len(A)
    m = len(A[0])
    M = [list(row) for row in A]
    r = 0
    for c in range(m):
        piv = None
        for rr in range(r, n):
            if M[rr][c] != 0:
                piv = rr
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for rr in range(n):
            if rr != r and M[rr][c] != 0:
                f = M[rr][c]
                M[rr] = [x - f * y for x, y in zip(M[rr], M[r])]
        r += 1
        if r == n:
            break
    return r


def nullspace(B):
    """Basis of {x : B x = 0}; B is n x m."""
    n = len(B)
    m = len(B[0])
    M = [list(row) for row in B]
    pivots = []
    r = 0
    for c in range(m):
        piv = None
        for rr in range(r, n):
            if M[rr][c] != 0:
                piv = rr
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for rr in range(n):
            if rr != r and M[rr][c] != 0:
                f = M[rr][c]
                M[rr] = [x - f * y for x, y in zip(M[rr], M[r])]
        pivots.append(c)
        r += 1
        if r == n:
            break
    free = [c for c in range(m) if c not in pivots]
    basis = []
    for f in free:
        v = [Fraction(0)] * m
        v[f] = Fraction(1)
        for i, c in enumerate(pivots):
            v[c] = -M[i][f]
        basis.append(v)
    return basis


def faddeev_leverrier(A):
    """B_0..B_{n-1} with adj(I - lam A) = sum_{k=0}^{n-1} lam^k B_k."""
    n = len(A)
    Bs = [eye(n)]
    for k in range(1, n):
        AB = matmul(A, Bs[k - 1])
        tr = sum(AB[i][i] for i in range(n))
        c = -tr / k
        Bs.append(add(AB, scale(eye(n), c)))
    return Bs


def cayley_menger_sq(d2):
    """Cayley-Menger determinant; d2[i][j] is the SQUARED distance."""
    k = len(d2)
    M = zeros(k + 1, k + 1)
    for i in range(1, k + 1):
        M[0][i] = Fraction(1)
        M[i][0] = Fraction(1)
        for j in range(1, k + 1):
            M[i][j] = d2[i - 1][j - 1]
    return det(M)


# ---------------------------------------------------------------- graph model

def laplacian(n, edges):
    L = zeros(n, n)
    for (u, w), c in edges:
        L[u][u] += c
        L[w][w] += c
        L[u][w] -= c
        L[w][u] -= c
    return L


def incidence(n, edges):
    B = zeros(n, len(edges))
    for e, ((u, w), _) in enumerate(edges):
        B[u][e] = Fraction(1)
        B[w][e] = Fraction(-1)
    return B


def harmonic_potential(n, edges, s, t):
    """Solve L v = e_s - e_t with v[t] = 0; return (v, L)."""
    L = laplacian(n, edges)
    keep = [i for i in range(n) if i != t]
    Lr = [[L[i][j] for j in keep] for i in keep]
    rhs = [Fraction(1) if i == s else Fraction(0) for i in keep]
    vr = solve(Lr, rhs)
    v = [Fraction(0)] * n
    for idx, i in enumerate(keep):
        v[i] = vr[idx]
    return v, L


def r_eff_direct(n, edges, s, t):
    v, _ = harmonic_potential(n, edges, s, t)
    return v[s] - v[t]


def edge_currents(edges, v):
    return [c * (v[u] - v[w]) for (u, w), c in edges]


def energy(i, edges):
    return sum((ie * ie / c for ie, ((_, _), c) in zip(i, edges)), Fraction(0))


# ---------------------------------------------------------------- networks

F = Fraction
NETWORKS = [
    ("wheatstone_bridge", 4, [
        ((0, 1), F(2)), ((1, 2), F(3)), ((2, 3), F(5)), ((3, 0), F(7)), ((0, 2), F(11)),
    ]),
    ("complete_K4", 4, [
        ((0, 1), F(1, 2)), ((0, 2), F(3, 2)), ((0, 3), F(2)), ((1, 2), F(5, 2)),
        ((1, 3), F(3)), ((2, 3), F(7, 2)),
    ]),
    ("wheel_W5", 5, [
        ((0, 1), F(2)), ((0, 2), F(3)), ((0, 3), F(5)), ((0, 4), F(7)),
        ((1, 2), F(11)), ((2, 3), F(13)), ((3, 4), F(1, 2)), ((4, 1), F(3, 2)),
    ]),
    ("triangular_prism", 6, [
        ((0, 1), F(2)), ((1, 2), F(3)), ((2, 0), F(5)),
        ((3, 4), F(7)), ((4, 5), F(11)), ((5, 3), F(13)),
        ((0, 3), F(1, 2)), ((1, 4), F(3, 2)), ((2, 5), F(5, 2)),
    ]),
    ("two_shell_ladder", 6, [
        ((0, 1), F(2)), ((1, 2), F(3)), ((2, 3), F(5)), ((3, 0), F(7)),
        ((0, 4), F(11)), ((2, 5), F(13)), ((4, 5), F(1, 2)), ((1, 4), F(2, 3)),
    ]),
]


def energy_and_reduction(name, n, edges):
    ok_thomson = True
    ok_pyth = True
    ok_kron2 = True
    pairs = 0
    B = incidence(n, edges)
    cycles = nullspace(B)
    check(len(cycles) > 0, f"{name}: cycle space nonempty")
    delta = cycles[0]
    check(any(x != 0 for x in delta), f"{name}: circulation delta nonzero")
    check(all(x == 0 for x in matvec(B, delta)), f"{name}: B delta = 0")
    for s in range(n):
        for t in range(s + 1, n):
            pairs += 1
            v, L = harmonic_potential(n, edges, s, t)
            R = v[s] - v[t]
            i = edge_currents(edges, v)
            thom = (quad(L, v) == R) and (energy(i, edges) == R)
            ok_thomson = ok_thomson and thom
            check(thom, f"{name}: Thomson-Dirichlet pair ({s},{t})")
            if delta:
                lhs = energy([ie + de for ie, de in zip(i, delta)], edges)
                rhs = R + energy(delta, edges)
                p = (lhs == rhs) and (rhs > R)
                ok_pyth = ok_pyth and p
                check(p, f"{name}: Pythagorean excess pair ({s},{t})")
            # Kron/Schur 2-terminal
            Bn = [s, t]
            I = [i for i in range(n) if i not in Bn]
            LBB = [[L[a][b] for b in Bn] for a in Bn]
            LBI = [[L[a][b] for b in I] for a in Bn]
            LIB = [[L[a][b] for b in Bn] for a in I]
            LII = [[L[a][b] for b in I] for a in I]
            Lam = sub(LBB, matmul(matmul(LBI, inverse(LII)), LIB))
            inv = Fraction(1) / R
            target = [[inv, -inv], [-inv, inv]]
            k2 = (Lam == target)
            ok_kron2 = ok_kron2 and k2
            check(k2, f"{name}: Kron 2x2 identity pair ({s},{t})")
    # multi-terminal Kron |B| = 3
    Bn = [0, 1, 2]
    I = [i for i in range(n) if i not in Bn]
    L = laplacian(n, edges)
    LBB = [[L[a][b] for b in Bn] for a in Bn]
    LBI = [[L[a][b] for b in I] for a in Bn]
    LIB = [[L[a][b] for b in Bn] for a in I]
    LII = [[L[a][b] for b in I] for a in I]
    Lam3 = sub(LBB, matmul(matmul(LBI, inverse(LII)), LIB))
    vB = [F(1), F(-1), F(2)]
    vI = [-x for x in matvec(inverse(LII), matvec(LIB, vB))]
    vfull = [Fraction(0)] * n
    for idx, b in enumerate(Bn):
        vfull[b] = vB[idx]
    for idx, ii in enumerate(I):
        vfull[ii] = vI[idx]
    e_full = quad(L, vfull)
    e_red = quad(Lam3, vB)
    check(e_full == e_red, f"{name}: Kron 3-terminal energy preservation")
    return {"n": n, "m": len(edges), "terminal_pairs": pairs,
            "thomson_dirichlet": ok_thomson, "pythagorean_excess": ok_pyth,
            "kron_schur_2x2_identity": ok_kron2, "kron_3terminal_energy": e_full == e_red}


def foster_and_updates(name, n, edges):
    # Foster's first theorem
    ssum = sum((c * r_eff_direct(n, edges, u, w) for (u, w), c in edges), Fraction(0))
    foster_ok = (ssum == n - 1)
    check(foster_ok, f"{name}: Foster sum = n-1")
    # Sherman-Morrison Rayleigh update for pair (0, n-1), every edge
    s, t = 0, n - 1
    v, _ = harmonic_potential(n, edges, s, t)
    R0 = v[s] - v[t]
    sm_ok = True
    for (u, w), c in edges:
        dc = F(1, 2)
        edges2 = [((a, b), (cc + dc if (a, b) == (u, w) else cc)) for (a, b), cc in edges]
        R_new = r_eff_direct(n, edges2, s, t)
        Ruw = r_eff_direct(n, edges, u, w)
        R_formula = R0 - dc * (v[u] - v[w]) ** 2 / (1 + dc * Ruw)
        eq = (R_new == R_formula)
        mono = (R_new <= R0) and (R_new < R0 if v[u] != v[w] else True)
        sm_ok = sm_ok and eq and mono
        check(eq, f"{name}: SM exact edge {(u,w)}")
        check(mono, f"{name}: SM monotonicity edge {(u,w)}")
    return {"foster_sum": ssum, "foster_exact": foster_ok, "sherman_morrison_exact": sm_ok}


def geometry_and_resolvent(name, n, edges):
    L = laplacian(n, edges)
    J = [[Fraction(1)] * n for _ in range(n)]
    M = add(L, scale(J, Fraction(1, n)))
    Lp = sub(inverse(M), scale(J, Fraction(1, n)))
    one = [Fraction(1)] * n
    mp1 = (matmul(matmul(L, Lp), L) == L)
    mp2 = (matmul(matmul(Lp, L), Lp) == Lp)
    mp3 = (matvec(Lp, one) == [Fraction(0)] * n)
    check(mp1, f"{name}: L L+ L = L")
    check(mp2, f"{name}: L+ L L+ = L+")
    check(mp3, f"{name}: L+ 1 = 0")
    rmap = {}
    all_pairs_ok = True
    for i in range(n):
        for j in range(n):
            rij = Lp[i][i] + Lp[j][j] - 2 * Lp[i][j]
            rd = r_eff_direct(n, edges, i, j)
            rmap[(i, j)] = rij
            all_pairs_ok = all_pairs_ok and (rij == rd)
            check(rij == rd, f"{name}: R_eff({i},{j}) via L+")
    # triple checks
    tri_ok = True
    gram_ok = True
    schoen_ok = True
    for i, j, k in itertools.combinations(range(n), 3):
        Rij, Rik, Rjk = rmap[(i, j)], rmap[(i, k)], rmap[(j, k)]
        tri_ok = tri_ok and (Rik <= Rij + Rjk) and (Rij <= Rik + Rjk) and (Rjk <= Rij + Rik)
        G = [[Lp[a][b] for b in (i, j, k)] for a in (i, j, k)]
        gram_ok = gram_ok and (det(G) >= 0)
        x = (Rij + Rik - Rjk) / 2
        S2 = [[Rij, x], [x, Rik]]
        schoen_ok = schoen_ok and (det(S2) >= 0)
        check((Rik <= Rij + Rjk) and (Rij <= Rik + Rjk) and (Rjk <= Rij + Rik), f"{name}: resistance triangle ({i},{j},{k})")
        check(det(G) >= 0, f"{name}: Gram minor ({i},{j},{k})")
        check(det(S2) >= 0, f"{name}: Schoenberg minor ({i},{j},{k})")
    # Faddeev-LeVerrier resolvent identity
    C = faddeev_leverrier(scale(L, F(-1)))     # adj(I + lam L) = sum_m lam^m C_m
    fl_ok = True
    probes = [one, [Fraction(1) if i == 0 else Fraction(0) for i in range(n)],
              [Fraction(i + 1) for i in range(n)]]
    for lam in (F(1, 7), F(1, 2), F(2), F(5, 3)):
        IL = add(eye(n), scale(L, lam))
        d = det(IL)
        for u in probes:
            lhs = d * sum((u[i] * x for i, x in enumerate(solve(IL, u))), Fraction(0))
            rhs = sum((lam ** m * quad(C[m], u) for m in range(n)), Fraction(0))
            fl_ok = fl_ok and (lhs == rhs)
            check(lhs == rhs, f"{name}: FL resolvent lam={lam}")
    return {"pinv_moore_penrose": mp1 and mp2 and mp3,
            "resistance_via_pinv_all_pairs": all_pairs_ok,
            "triangle_inequality_all_triples": tri_ok,
            "gram_minors_psd": gram_ok, "schoenberg_minors_psd": schoen_ok,
            "faddeev_leverrier_resolvent": fl_ok}


def capacity_kernel():
    out = {}
    prev = None
    mono = True
    sandwich = True
    for d in range(2, 13):
        K = Fraction(d ** d, 4 * (d - 1) ** (d - 1))
        out[str(d)] = K
        if prev is not None:
            mono = mono and (K > prev)
        if d >= 3:
            sandwich = sandwich and (Fraction(d, 2) < K < Fraction(3, 4) * d)
        prev = K
    expected = {"2": F(1), "3": F(27, 16), "4": F(64, 27), "5": F(3125, 1024)}
    exact_vals = all(out[k] == v for k, v in expected.items())
    check(exact_vals, "K_d closed forms d=2..5")
    check(mono, "K_d strictly increasing d=2..12")
    check(sandwich, "d/2 < K_d < 3d/4 for d=3..12")
    return {"values": {k: str(v) for k, v in sorted(out.items(), key=lambda kv: int(kv[0]))},
            "closed_forms_exact": exact_vals, "strictly_increasing": mono,
            "sandwich_d_over_2_lt_K_lt_3d_over_4": sandwich}


def negative_controls():
    res = {}
    # 1) signed conductance on the Wheatstone bridge
    neg_edges = [((0, 1), F(2)), ((1, 2), F(3)), ((2, 3), F(5)), ((3, 0), F(7)), ((0, 2), F(-11))]
    neg_R = [r_eff_direct(4, neg_edges, s, t) for s in range(4) for t in range(s + 1, 4)]
    neg_control = any(r <= 0 for r in neg_R)
    check(neg_control, "neg-control: signed conductance breaks positivity")
    res["signed_conductance_breaks_positivity"] = neg_control
    # 2) disconnected K2 + K2: nullity 2
    disc_edges = [((0, 1), F(1)), ((2, 3), F(1))]
    Ld = laplacian(4, disc_edges)
    r = rank(Ld)
    disc_ok = (r == 2)
    check(disc_ok, "neg-control: disconnected nullity = 2")
    res["disconnected_nullity_2"] = disc_ok
    # 3) K_{1,3}: shortest-path metric vs resistance metric Cayley-Menger contrast
    star_edges = [((0, 1), F(1)), ((0, 2), F(2)), ((0, 3), F(3))]
    n = 4
    R = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            R[i][j] = r_eff_direct(n, star_edges, i, j)
    cm_res = cayley_menger_sq(R)  # R_ij is already the squared distance in the L+ embedding
    D = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                d = Fraction(1) if (i == 0 or j == 0) else Fraction(2)
                D[i][j] = d * d
    cm_sp = cayley_menger_sq(D)
    # adversarial 4-point metric: triangle inequality holds, CM < 0
    A = [[Fraction(0), F(1), F(1), F(1)],
         [F(1), Fraction(0), F(2), F(2)],
         [F(1), F(2), Fraction(0), F(2)],
         [F(1), F(2), F(2), Fraction(0)]]
    tri = all(A[i][k] <= A[i][j] + A[j][k] for i in range(4) for j in range(4) for k in range(4))
    cm_adv = cayley_menger_sq([[x * x for x in row] for row in A])
    contrast = (cm_res > 0) and (cm_sp < 0) and tri and (cm_adv < 0)
    check(cm_res > 0, "neg-control: K1,3 resistance metric embeddable (CM>0)")
    check(cm_sp < 0, "neg-control: K1,3 shortest-path metric not embeddable (CM<0)")
    check(tri and cm_adv < 0, "neg-control: four-point metric satisfies triangle but CM<0")
    res["k13_resistance_cm"] = str(cm_res)
    res["k13_shortest_path_cm"] = str(cm_sp)
    res["adversarial_cm"] = str(cm_adv)
    res["k13_contrast"] = contrast
    return res


def main():
    net_report = {}
    for name, n, edges in NETWORKS:
        p1 = energy_and_reduction(name, n, edges)
        p2 = foster_and_updates(name, n, edges)
        p3 = geometry_and_resolvent(name, n, edges)
        net_report[name] = {
            "nodes": n,
            "edges": len(edges),
            "energy_and_reduction": p1,
            "foster_and_updates": {"foster_sum_exact": str(p2["foster_sum"]),
                        "foster_exact": p2["foster_exact"],
                        "sherman_morrison_exact": p2["sherman_morrison_exact"]},
            "geometry_and_resolvent": p3,
        }
    kd = capacity_kernel()
    neg = negative_controls()
    cert = {
        "suite": CERT_PATH.stem.removesuffix("_CERT").lower(),
        "arithmetic": "exact fractions.Fraction, zero floating-point",
        "totals": {"checks": total, "failures": failures},
        "failure_labels": failure_labels,
        "networks": net_report,
        "capacity_kernel_K_d": kd,
        "negative_controls": neg,
    }
    text = json.dumps(cert, sort_keys=True, indent=2) + "\n"
    CERT_PATH.write_text(text, encoding="utf-8")
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    print(f"checks={total} failures={failures}")
    print(f"cert_sha256={digest}")
    if failures:
        for lab in failure_labels:
            print("FAIL:", lab)
        raise SystemExit(1)


if __name__ == "__main__":
    main()
