#!/usr/bin/env python3
"""Exact verifier for studies/gain-realizability-hagedorn-tail.

Three questions, all decided in exact arithmetic over Z, Q and Q(sqrt 3):

  1. Rank-one conductance gain on passive resistor networks: the Sherman-Morrison
     envelope g = G tau/(1+tau), what three observations identify, which pairs
     (G, rho) any passive network can produce, and how many vertices are needed.
     For a bundle of added edges the one-free-vertex identity F*Y = U separates
     three vertices from four.
  2. The degree-12 truncation of q_4a(y_H) in studies/schur-hagedorn-cutoff-counterterm:
     why y_H = 2 - sqrt 3 is a unit, the exact Q(sqrt 3) value of the prefix, and
     which tail hypotheses do or do not certify the interval (-74/100, -72/100).
  3. Sign decisions from a stored matrix B and a Frobenius radius rho: the exact
     region where the enclosure decides, and forced abstention outside it.

Usage:
  python3 -I -B verify.py           print the canonical JSON certificate
  python3 -I -B verify.py --check   regenerate and compare with CERT.json

Standard library only. No floating point, no assert statements. Exit status 1 on
any failed check or certificate mismatch.
"""

from __future__ import annotations

import ast
import hashlib
import json
import math
import os
import sys
from fractions import Fraction as Q

CHECKS: dict[str, int] = {}
FAILURES: list[str] = []
_SECTION = ["setup"]


def section(name: str) -> None:
    _SECTION[0] = name
    CHECKS.setdefault(name, 0)


def require(cond: bool, label: str) -> None:
    CHECKS[_SECTION[0]] = CHECKS.get(_SECTION[0], 0) + 1
    if not cond:
        FAILURES.append(f"{_SECTION[0]}: {label}")


def qs(x) -> str:
    return str(Q(x))


def is_rational_square(x: Q) -> bool:
    if x < 0:
        return False
    a, b = x.numerator, x.denominator
    return math.isqrt(a) ** 2 == a and math.isqrt(b) ** 2 == b


def rational_sqrt(x: Q) -> Q:
    return Q(math.isqrt(x.numerator), math.isqrt(x.denominator))


# ----------------------------------------------------------------- exact linear algebra
def solve(A, b):
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        if piv is None:
            raise ValueError("singular system")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
    return [M[i][n] for i in range(n)]


def matmul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), Q(0)) for j in range(len(B[0]))]
            for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def identity(n):
    return [[Q(1) if i == j else Q(0) for j in range(n)] for i in range(n)]


def inverse(A):
    n = len(A)
    cols = [solve(A, [Q(1) if i == j else Q(0) for i in range(n)]) for j in range(n)]
    return [[cols[j][i] for j in range(n)] for i in range(n)]


def inertia(A):
    """Exact (n_plus, n_minus, n_zero) of a rational symmetric matrix.

    Symmetric Gaussian elimination with 2x2 pivots when a zero diagonal meets a
    nonzero off-diagonal (Sylvester's law of inertia, each step a Schur complement).
    """
    M = [list(r) for r in A]
    pos = neg = zero = 0
    while M:
        n = len(M)
        k = next((i for i in range(n) if M[i][i] != 0), None)
        if k is not None:
            p = M[k][k]
            if p > 0:
                pos += 1
            else:
                neg += 1
            rest = [i for i in range(n) if i != k]
            M = [[M[i][j] - M[i][k] * M[k][j] / p for j in rest] for i in rest]
            continue
        pair = next(((i, j) for i in range(n) for j in range(i + 1, n) if M[i][j] != 0), None)
        if pair is None:
            zero += n
            break
        i, j = pair
        # a 2x2 block [[0, b], [b, 0]] has one positive and one negative eigenvalue
        pos += 1
        neg += 1
        b = M[i][j]
        rest = [r for r in range(n) if r not in (i, j)]
        Pinv = [[Q(0), 1 / b], [1 / b, Q(0)]]
        C = [[M[r][i], M[r][j]] for r in rest]
        CP = matmul(C, Pinv)
        M = [[M[r][c] - (CP[a][0] * M[i][c] + CP[a][1] * M[j][c]) for c in rest]
             for a, r in enumerate(rest)]
    return pos, neg, zero


def is_pd(A) -> bool:
    p, _, _ = inertia(A)
    return p == len(A)


def frob2(A, B):
    return sum(((A[i][j] - B[i][j]) ** 2 for i in range(len(A)) for j in range(len(A))), Q(0))


# ----------------------------------------------------------------- resistor networks
def laplacian(n, edges):
    L = [[Q(0)] * n for _ in range(n)]
    for (u, w), c in edges:
        L[u][u] += c
        L[w][w] += c
        L[u][w] -= c
        L[w][u] -= c
    return L


def current_potential(n, edges, s, t):
    """Potentials for unit current from s to t, grounded at t."""
    L = laplacian(n, edges)
    keep = [i for i in range(n) if i != t]
    x = solve([[L[i][j] for j in keep] for i in keep], [Q(1) if i == s else Q(0) for i in keep])
    v = [Q(0)] * n
    for k, i in enumerate(keep):
        v[i] = x[k]
    return v


def r_eff(n, edges, s, t):
    v = current_potential(n, edges, s, t)
    return v[s] - v[t]


def pinned_potential(n, edges, pins):
    """Weakly harmonic extension; vertices on components without a pin are set to zero."""
    adj = {i: set() for i in range(n)}
    for (u, w), c in edges:
        if c != 0:
            adj[u].add(w)
            adj[w].add(u)
    seen, stack = set(), list(pins)
    while stack:
        x = stack.pop()
        if x not in seen:
            seen.add(x)
            stack.extend(adj[x])
    allpins = dict(pins)
    for i in range(n):
        if i not in seen:
            allpins[i] = Q(0)
    free = [i for i in range(n) if i not in allpins]
    v = [allpins.get(i, Q(0)) for i in range(n)]
    if free:
        L = laplacian(n, edges)
        x = solve([[L[i][j] for j in free] for i in free],
                  [-sum((L[i][j] * allpins[j] for j in allpins), Q(0)) for i in free])
        for k, i in enumerate(free):
            v[i] = x[k]
    return v


def energy(edges, p):
    return sum((c * (p[u] - p[w]) ** 2 for (u, w), c in edges), Q(0))


def bilinear(edges, p, q):
    return sum((c * (p[u] - p[w]) * (q[u] - q[w]) for (u, w), c in edges), Q(0))


def scaled(edges, k):
    return [(e, c * k) for e, c in edges]


F = Q
# Verbatim from studies/thomson-schur-resistance-gram/verify.py (edge weights are conductances).
NETWORKS = [
    ("wheatstone_bridge", 4, [((0, 1), F(2)), ((1, 2), F(3)), ((2, 3), F(5)), ((3, 0), F(7)), ((0, 2), F(11))]),
    ("complete_K4", 4, [((0, 1), F(1, 2)), ((0, 2), F(3, 2)), ((0, 3), F(2)), ((1, 2), F(5, 2)),
                        ((1, 3), F(3)), ((2, 3), F(7, 2))]),
    ("wheel_W5", 5, [((0, 1), F(2)), ((0, 2), F(3)), ((0, 3), F(5)), ((0, 4), F(7)),
                     ((1, 2), F(11)), ((2, 3), F(13)), ((3, 4), F(1, 2)), ((4, 1), F(3, 2))]),
    ("triangular_prism", 6, [((0, 1), F(2)), ((1, 2), F(3)), ((2, 0), F(5)),
                             ((3, 4), F(7)), ((4, 5), F(11)), ((5, 3), F(13)),
                             ((0, 3), F(1, 2)), ((1, 4), F(3, 2)), ((2, 5), F(5, 2))]),
    ("two_shell_ladder", 6, [((0, 1), F(2)), ((1, 2), F(3)), ((2, 3), F(5)), ((3, 0), F(7)),
                             ((0, 4), F(11)), ((2, 5), F(13)), ((4, 5), F(1, 2)), ((1, 4), F(2, 3))]),
]
CONTRASTS = (Q(3, 7), Q(1, 2), Q(1), Q(5), Q(11))


def gain_data(n, edges, s, t, u, w):
    v = current_potential(n, edges, s, t)
    R0 = v[s] - v[t]
    Ruw = r_eff(n, edges, u, w)
    d = v[u] - v[w]
    return v, R0, Ruw, d


def recover_from_two(a1, g1, a2, g2):
    """(G, sigma) from g = G sigma a/(1 + sigma a) at two contrasts."""
    G = g1 * g2 * (a1 - a2) / (a1 * g2 - a2 * g1)
    sigma = (a1 * g2 - a2 * g1) / (a1 * a2 * (g1 - g2))
    return G, sigma


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def consistency_det(obs):
    return det3([[a * g, g, a] for a, g in obs])


def cross_ratio(z1, z2, z3, z4):
    return ((z3 - z1) * (z4 - z2)) / ((z3 - z2) * (z4 - z1))


def triangle_for(G, rho):
    """3-vertex network (s,t,m)=(0,1,2), probed edge (s,m), realizing (G, rho).

    Returns conductances (c_st, c_sm, c_tm) or None if the pair is outside the
    3-vertex region 0 < G <= rho, G*rho < 1, G*rho a rational square.
    """
    if not (0 < G and G <= rho and G * rho < 1 and is_rational_square(G * rho)):
        return None
    q = rational_sqrt(G * rho)          # = gamma/(beta+gamma) < 1
    p = G / q                            # = gamma/(alpha+gamma) <= 1
    gamma = Q(1)
    alpha = 1 / p - 1
    beta = 1 / q - 1
    return alpha, beta, gamma


def triangle_edges(alpha, beta, gamma):
    edges = [((0, 2), beta), ((1, 2), gamma)]
    if alpha != 0:
        edges.append(((0, 1), alpha))
    return edges


def four_cycle_for(G, rho):
    """4-cycle s-u-w-t-s with (s,t,u,w)=(0,1,2,3), probed edge (u,w) disjoint from terminals."""
    if not (0 < G and G < rho and G * rho < 1 and is_rational_square(G * rho)):
        return None
    r = rational_sqrt(G * rho)
    s_ = G / r
    e = (1 - r) / (2 * r)
    f = (1 - s_) / (2 * s_)
    return [((0, 2), Q(1)), ((2, 3), e), ((3, 1), Q(1)), ((1, 0), f)]


def pair_of(n, edges, s, t, u, w):
    _, R0, Ruw, d = gain_data(n, edges, s, t, u, w)
    return d * d / (R0 * Ruw), Ruw / R0


# ----------------------------------------------------------------- section 1
def sec_envelope():
    section("rank_one_envelope")
    out = {"instances": 0, "terminal_edge_instances": 0, "zero_coupling_instances": 0,
           "equality_G_eq_min_rho_cases_nonterminal": 0}
    pairs = []
    for name, n, edges in NETWORKS:
        foster = sum((c * r_eff(n, edges, u, w) for (u, w), c in edges), Q(0))
        require(foster == n - 1, f"{name}: Foster sum")
        for s in range(n):
            for t in range(s + 1, n):
                v = current_potential(n, edges, s, t)
                R0 = v[s] - v[t]
                require(all(v[t] <= x <= v[s] for x in v), f"{name}: maximum principle ({s},{t})")
                for (u, w), c in edges:
                    Ruw = r_eff(n, edges, u, w)
                    d = v[u] - v[w]
                    G = d * d / (R0 * Ruw)
                    rho = Ruw / R0
                    out["instances"] += 1
                    terminal = {u, w} == {s, t}
                    out["terminal_edge_instances"] += int(terminal)
                    out["zero_coupling_instances"] += int(d == 0)
                    require(abs(d) <= R0 and abs(d) <= Ruw, f"{name}: |d| <= min(R0,Ruw)")
                    require(G <= rho and G <= 1 / rho, f"{name}: G <= min(rho,1/rho)")
                    require((G == 1) == terminal, f"{name}: G = 1 iff terminal edge")
                    require((G == 1 / rho) == terminal, f"{name}: G = 1/rho iff terminal edge")
                    require(is_rational_square(G * rho), f"{name}: G*rho rational square")
                    if not terminal and (G == rho or G == 1 / rho):
                        out["equality_G_eq_min_rho_cases_nonterminal"] += 1
                    prev = Q(0)
                    for dc in CONTRASTS:
                        e2 = [((a, b), (cc + dc if (a, b) == (u, w) else cc)) for (a, b), cc in edges]
                        Rn = r_eff(n, e2, s, t)
                        tau = dc * Ruw
                        require(Rn == R0 - dc * d * d / (1 + tau), f"{name}: Sherman-Morrison")
                        g = (R0 - Rn) / R0
                        require(g == G * tau / (1 + tau), f"{name}: gain envelope")
                        require(g >= prev and (g > prev or d == 0), f"{name}: monotone gain")
                        require(g < G or d == 0, f"{name}: strict approach")
                        # conductance side: Delta C / C0 = G tau / (1 + (1-G) tau)
                        require(R0 / Rn - 1 == G * tau / (1 + (1 - G) * tau), f"{name}: conductance Mobius")
                        prev = g
                    # ceiling equals the shorting certificate R_short = R0 - d^2/Ruw
                    require(G == 1 - (R0 - d * d / Ruw) / R0, f"{name}: ceiling = shorting gain")
                    pairs.append((name, s, t, (u, w), G, rho, terminal, d))
    gains = [p[4] for p in pairs]
    out["gain_ceiling_min"] = qs(min(gains))
    out["gain_ceiling_max"] = qs(max(gains))
    return out, pairs


# ----------------------------------------------------------------- section 2
def sec_identifiability(pairs):
    section("three_observation_identifiability")
    a1, a2, a3 = Q(1, 2), Q(1), Q(5)
    out = {"identified": 0, "degenerate_zero_coupling": 0, "perturbed_third_rejected": 0}
    for name, s, t, (u, w), G, rho, terminal, d in pairs:
        n, edges = next((nn, ee) for nm, nn, ee in NETWORKS if nm == name)
        _, R0, Ruw, _ = gain_data(n, edges, s, t, u, w)
        obs = []
        for a in (a1, a2, a3):
            e2 = [((x, y), (cc + a if (x, y) == (u, w) else cc)) for (x, y), cc in edges]
            obs.append((a, (R0 - r_eff(n, e2, s, t)) / R0))
        # linear system for (R0, R_uw, K) from the raw resistances is singular iff d = 0
        sysm = [[Q(1), a, -a * (R0 * (1 - g))] for a, g in obs]
        if d == 0:
            out["degenerate_zero_coupling"] += 1
            require(all(g == 0 for _, g in obs), f"{name}: zero coupling gives zero gain")
            require(det3(sysm) == 0, f"{name}: zero coupling leaves the scale unidentified")
            continue
        require(det3(sysm) != 0, f"{name}: three resistances identify (R0, R_uw, K)")
        Gr, sig = recover_from_two(obs[0][0], obs[0][1], obs[1][0], obs[1][1])
        require(Gr == G and sig == Ruw, f"{name}: two gains recover (G, R_uw)")
        require(consistency_det(obs) == 0, f"{name}: consistency determinant vanishes")
        require(cross_ratio(Q(0), obs[0][0], obs[1][0], obs[2][0])
                == cross_ratio(Q(0), obs[0][1], obs[1][1], obs[2][1]), f"{name}: cross-ratio invariant")
        # Lineweaver-Burk line: 1/g = 1/G + (1/(G sigma)) (1/a)
        require(all(1 / g == 1 / G + 1 / (G * Ruw * a) for a, g in obs), f"{name}: reciprocal line")
        bad = [obs[0], obs[1], (obs[2][0], obs[2][1] + Q(1, 10 ** 6))]
        rejected = consistency_det(bad) != 0 and cross_ratio(Q(0), a1, a2, a3) != cross_ratio(
            Q(0), bad[0][1], bad[1][1], bad[2][1])
        require(rejected, f"{name}: perturbed third observation rejected")
        out["perturbed_third_rejected"] += int(rejected)
        out["identified"] += 1
    # single-edge bundle form: A D = B^2 and F X = L (zero-width interval)
    section("single_edge_bundle_link")
    cnt = 0
    h = Q(1, 2)
    m, nn = 2, 3
    for name, n, edges in NETWORKS:
        for s, t in ((0, 1), (0, n - 1)):
            pins = {s: Q(1), t: Q(0)}
            for (u, w), _c in edges:
                H = [((u, w), h)]
                p = pinned_potential(n, edges, pins)
                q = pinned_potential(n, edges + H, pins)
                r = pinned_potential(n, scaled(edges, m) + scaled(H, nn), pins)
                A, B, D = energy(H, p), energy(edges + H, q) - energy(edges, p), energy(H, q)
                Fv = energy(scaled(edges, m) + scaled(H, nn), r) - m * energy(edges, p)
                X = m * D + nn * (B - D)
                L = m * nn * B * B
                require(A * D == B * B, f"{name}: single edge A D = B^2")
                require(Fv * X == L, f"{name}: single edge F X = L")
                _, R0, Ruw, d = gain_data(n, edges, s, t, u, w)
                G = d * d / (R0 * Ruw)
                tau = Q(nn, m) * h * Ruw
                require(Fv / m == (1 / R0) * G * tau / (1 + (1 - G) * tau), f"{name}: F/m = SM conductance gain")
                cnt += 1
    out["single_edge_bundle_cases"] = cnt
    return out


# ----------------------------------------------------------------- section 3
def sec_realizability(pairs):
    section("rank_one_realizability")
    out = {}
    tri_ok = cyc_ok = cyc_n = 0
    for name, s, t, e, G, rho, terminal, d in pairs:
        if terminal or d == 0:
            continue
        # orient so that the region reads G <= rho (swap roles if needed: the bound is symmetric)
        tri = triangle_for(G, rho)
        require(tri is not None, f"{name}: repo pair inside 3-vertex region")
        if tri is None:
            continue
        al, be, ga = tri
        require(al >= 0 and be > 0 and ga > 0, f"{name}: triangle conductances admissible")
        Gt, rt = pair_of(3, triangle_edges(al, be, ga), 0, 1, 0, 2)
        require(Gt == G and rt == rho, f"{name}: triangle reproduces (G,rho)")
        tri_ok += 1
        if G < rho:
            cyc = four_cycle_for(G, rho)
            require(cyc is not None and all(c > 0 for _, c in cyc), f"{name}: 4-cycle admissible")
            Gc, rc = pair_of(4, cyc, 0, 1, 2, 3)
            require(Gc == G and rc == rho, f"{name}: 4-cycle reproduces (G,rho) on a disjoint edge")
            cyc_ok += int(Gc == G and rc == rho)
            cyc_n += 1
    out["repo_pairs_on_triangle"] = tri_ok
    out["repo_pairs_on_4cycle_disjoint_edge"] = cyc_ok
    # the Wheatstone witness
    W = NETWORKS[0][2]
    Gw, rw = pair_of(4, W, 0, 1, 1, 2)
    require(Gw == Q(27889, 38773) and rw == Q(191, 203), "Wheatstone witness (G, rho)")
    al, be, ga = triangle_for(Gw, rw)
    scale = 167
    wit_tri = [qs(al * scale), qs(be * scale), qs(ga * scale)]
    require(wit_tri == ["24", "36", "167"], "Wheatstone witness triangle (24, 36, 167)")
    Gx, rx = pair_of(3, triangle_edges(al * scale, be * scale, ga * scale), 0, 1, 0, 2)
    require(Gx == Gw and rx == rw, "scaled triangle keeps (G, rho)")
    cyc = four_cycle_for(Gw, rw)
    wit_cyc = [qs(c) for _, c in cyc]
    out["wheatstone_witness"] = {"G": qs(Gw), "rho": qs(rw), "triangle_c_st_c_sm_c_tm": wit_tri,
                                 "four_cycle_su_uw_wt_ts": wit_cyc}
    # rational grid: every admissible pair is realized, every inadmissible one is refused
    grid = sorted({Q(a, b) for b in range(1, 13) for a in range(1, 3 * b) if Q(a, b) <= 3})
    realized = refused_geometry = refused_arith = 0
    for G in grid:
        if G >= 1:
            continue
        for rho in grid:
            tri = triangle_for(G, rho)
            sq = is_rational_square(G * rho)
            inside = G <= rho and G * rho < 1
            if inside and sq:
                Gt, rt = pair_of(3, triangle_edges(*tri), 0, 1, 0, 2)
                require(Gt == G and rt == rho, "grid triangle realization")
                realized += 1
            elif not sq:
                require(tri is None, "non-square G*rho refused")
                refused_arith += 1
            else:
                require(tri is None, "outside region refused")
                refused_geometry += 1
    out["grid_pairs_realized_on_triangle"] = realized
    out["grid_pairs_refused_nonsquare"] = refused_arith
    out["grid_pairs_refused_outside_region"] = refused_geometry
    # every rational G in (0,1) alone: path s-m-t (no s-t edge), G = gamma/(beta+gamma) = rho
    singles = 0
    for G in [g for g in grid if g < 1]:
        be, ga = 1 - G, G
        Gt, rt = pair_of(3, [((0, 2), be), ((1, 2), ga)], 0, 1, 0, 2)
        require(Gt == G and rt == G, "path realizes any rational G with rho = G")
        singles += 1
    out["every_rational_G_on_3_vertices"] = singles
    # 4-vertex universal: rho = G k^2 with 1 < k < 1/G, k the midpoint
    four = 0
    for G in [g for g in grid if g < 1]:
        k = (1 + 1 / G) / 2
        rho = G * k * k
        cyc = four_cycle_for(G, rho)
        require(cyc is not None, "4-cycle exists for every rational G")
        Gc, rc = pair_of(4, cyc, 0, 1, 2, 3)
        require(Gc == G and rc == rho, "4-cycle realizes every rational G")
        four += 1
    out["every_rational_G_on_4cycle_disjoint_edge"] = four
    # sharp boundary witnesses: G = rho on a path (pendant terminal), G = 1/rho only at the terminal edge
    path = [((0, 2), Q(1)), ((2, 3), Q(2)), ((3, 1), Q(3))]
    Gp, rp = pair_of(4, path, 0, 1, 2, 3)
    require(Gp == rp, "path s-u-w-t attains G = rho on a disjoint edge")
    out["boundary_G_eq_rho_path"] = qs(Gp)
    # irrational obstruction: (1/2, 1) needs gamma/(alpha+gamma) = sqrt(1/2)
    require(triangle_for(Q(1, 2), Q(1)) is None and not is_rational_square(Q(1, 2)),
            "(1/2,1) has no rational-conductance realization")
    return out


# ----------------------------------------------------------------- section 4
def bundle_observations(n, G, H, m, nn, pins):
    p = pinned_potential(n, G, pins)
    q = pinned_potential(n, G + H, pins)
    r = pinned_potential(n, scaled(G, m) + scaled(H, nn), pins)
    A = energy(H, p)
    B = energy(G + H, q) - energy(G, p)
    D = energy(H, q)
    Fv = energy(scaled(G, m) + scaled(H, nn), r) - m * energy(G, p)
    W = scaled(G, m) + scaled(H, nn)
    a = [x - y for x, y in zip(p, r)]
    b = [x - y for x, y in zip(q, p)]
    gram = energy(W, a) * energy(W, b) - bilinear(W, a, b) ** 2
    return A, B, D, Fv, gram


def interval_data(m, nn, A, B, D):
    X = m * D + nn * (B - D)
    Y = m * (B - D) + nn * (A - 2 * B + D)
    L = m * nn * B * B
    U = nn * A * Y - nn * nn * (A - B) ** 2
    return X, Y, L, U


def feasible(m, nn, A, B, D, Fv):
    X, Y, L, U = interval_data(m, nn, A, B, D)
    return (0 <= D <= B <= A and B * B <= A * D and (B != D or Fv == nn * D)
            and L <= Fv * X and Fv * Y <= U)


def sec_bundle():
    section("bundle_three_vs_four")
    out = {}
    pins = {0: Q(1), 1: Q(0)}
    # defect identity U - F Y = Gram(p - r, q - p) on deterministic 4- and 5-vertex bundles
    weights = [Q(1), Q(2), Q(1, 2), Q(3), Q(5, 3), Q(7, 2)]
    nid = 0
    for n in (4, 5):
        allpairs = [(u, w) for u in range(n) for w in range(u + 1, n)]
        for seed in range(12):
            G = [((u, w), weights[(seed + 3 * i) % 6]) for i, (u, w) in enumerate(allpairs)
                 if (seed + i) % 3 != 0]
            G += [((i, i + 1), Q(1)) for i in range(n - 1)]
            H = [((u, w), weights[(seed + i) % 6]) for i, (u, w) in enumerate(allpairs)
                 if (seed * 7 + i) % 4 == 0]
            if not H:
                continue
            m, nn = 1 + seed % 3, 1 + (seed * 5) % 4
            A, B, D, Fv, gram = bundle_observations(n, G, H, m, nn, pins)
            X, Y, L, U = interval_data(m, nn, A, B, D)
            require(U - Fv * Y == gram, f"defect identity n={n} seed={seed}")
            require(feasible(m, nn, A, B, D, Fv), f"necessity n={n} seed={seed}")
            if B != D and X != 0 and Y != 0:
                require(U / Y - L / X == Q(nn * (nn - m) ** 2) * (B - D) * (A * D - B * B) / (X * Y),
                        f"width identity n={n} seed={seed}")
            nid += 1
    out["defect_identity_instances"] = nid
    # every 3-vertex two-terminal bundle: one free vertex, so F Y = U
    vals = (Q(0), Q(1), Q(2), Q(1, 3))
    three = 0
    edges3 = [(0, 1), (0, 2), (1, 2)]
    for g01 in vals:
        for g02 in vals:
            for g12 in vals:
                for h02 in vals[1:]:
                    for h12 in vals:
                        G = [(e, c) for e, c in zip(edges3, (g01, g02, g12)) if c != 0]
                        H = [((0, 2), h02)] + ([((1, 2), h12)] if h12 != 0 else [])
                        for m, nn in ((1, 2), (3, 1), (2, 5)):
                            A, B, D, Fv, gram = bundle_observations(3, G, H, m, nn, pins)
                            X, Y, L, U = interval_data(m, nn, A, B, D)
                            require(gram == 0 and Fv * Y == U, "3-vertex bundle forces F Y = U")
                            three += 1
    out["three_vertex_bundles_with_FY_eq_U"] = three
    # explicit separation: (A, B, D) = (5, 2, 1), t = n/m = 2
    A, B, D, m, nn = Q(5), Q(2), Q(1), 1, 2
    X, Y, L, U = interval_data(m, nn, A, B, D)
    lo, hi = L / X, U / Y
    require((lo, hi) == (Q(8, 3), Q(14, 5)), "interval [8/3, 14/5]")
    kmax = (A * D - B * B) / (A - 2 * B + D)
    realized = []
    for k in (Q(0), kmax / 4, kmax / 2, 3 * kmax / 4, kmax):
        Gb = [((2, 1), (B - k) ** 2 / (B - D))]
        Hb = [((0, 2), (B - k) ** 2 / (D - k)), ((0, 1), k), ((0, 3), A - k - (B - k) ** 2 / (D - k))]
        a_, b_, d_, f_, _ = bundle_observations(4, [e for e in Gb if e[1] != 0],
                                                [e for e in Hb if e[1] != 0], m, nn, pins)
        require((a_, b_, d_) == (A, B, D), f"4-vertex witness keeps (A,B,D) at k={k}")
        require(lo <= f_ <= hi and feasible(m, nn, a_, b_, d_, f_), f"4-vertex gain inside interval k={k}")
        realized.append((k, f_, [c for _, c in Gb + Hb]))
    require(realized[0][1] == lo and realized[-1][1] == hi, "endpoints realized")
    kq, fq, cq = realized[1]
    require(fq == Q(62, 23) and all(c > 0 for c in cq), "interior target realized with positive conductances")
    require(fq * Y != U, "interior target violates the one-free-vertex identity, so 3 vertices fail")
    out["separation_example"] = {"A": "5", "B": "2", "D": "1", "t": "2", "interval": [qs(lo), qs(hi)],
                                 "interior_F": qs(fq), "k": qs(kq),
                                 "conductances_21_02_01_03": [qs(c) for c in cq],
                                 "three_vertex_forced_F": qs(U / Y)}
    out["four_vertex_sweep_F"] = [qs(f) for _, f, _ in realized]
    return out


# ----------------------------------------------------------------- section 5
def sec_signed_null():
    section("signed_conductance_null")
    neg = [((0, 1), F(2)), ((1, 2), F(3)), ((2, 3), F(5)), ((3, 0), F(7)), ((0, 2), F(-11))]
    Rs = {(s, t): r_eff(4, neg, s, t) for s in range(4) for t in range(s + 1, 4)}
    require(min(Rs.values()) == Q(-60, 413), "min resistance -60/413")
    broken = 0
    for (s, t), R0 in Rs.items():
        v = current_potential(4, neg, s, t)
        for (u, w), _c in neg:
            Ruw = Rs[tuple(sorted((u, w)))]
            d = v[u] - v[w]
            if R0 * Ruw <= 0:
                broken += 1
                continue
            G = d * d / (R0 * Ruw)
            if not (G <= Ruw / R0 and G <= R0 / Ruw):
                broken += 1
    require(broken > 0, "signed conductance breaks the passive region")
    return {"min_resistance": "-60/413", "instances_outside_passive_region": broken}


# ----------------------------------------------------------------- Q(sqrt 3)
class R3:
    """a + b sqrt(3) with a, b rational."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Q(a), Q(b)

    @staticmethod
    def lift(o):
        return o if isinstance(o, R3) else R3(o)

    def __add__(self, o):
        o = R3.lift(o)
        return R3(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return R3(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-R3.lift(o))

    def __rsub__(self, o):
        return R3.lift(o) - self

    def __mul__(self, o):
        o = R3.lift(o)
        return R3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def norm(self):
        return self.a * self.a - 3 * self.b * self.b

    def conj(self):
        return R3(self.a, -self.b)

    def inv(self):
        nm = self.norm()
        return R3(self.a / nm, -self.b / nm)

    def __truediv__(self, o):
        return self * R3.lift(o).inv()

    def __rtruediv__(self, o):
        return R3.lift(o) * self.inv()

    def __eq__(self, o):
        o = R3.lift(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def sign(self):
        a, b = self.a, self.b
        if a >= 0 and b >= 0:
            return 0 if (a == 0 and b == 0) else 1
        if a <= 0 and b <= 0:
            return -1
        if a > 0:
            return 1 if a * a > 3 * b * b else -1
        return 1 if 3 * b * b > a * a else -1

    def __lt__(self, o):
        return (self - o).sign() < 0

    def __gt__(self, o):
        return (self - o).sign() > 0

    def text(self):
        return f"{self.a} + ({self.b})*sqrt(3)"


def pell(k):
    A, B = 1, 0
    for _ in range(k):
        A, B = 2 * A + 3 * B, A + 2 * B
    return A, B


def bracket(x: R3, k=40):
    """Rational interval [lo, hi] containing x, from Pell brackets 3B/A < sqrt3 < A/B."""
    A, B = pell(k)
    lo3, hi3 = Q(3 * B, A), Q(A, B)
    if x.b >= 0:
        return x.a + x.b * lo3, x.a + x.b * hi3
    return x.a + x.b * hi3, x.a + x.b * lo3


def decimal(x: Q, places=8) -> str:
    sgn = "-" if x < 0 else ""
    x = abs(x)
    scaled_ = x.numerator * 10 ** places // x.denominator
    ip, fp = divmod(scaled_, 10 ** places)
    return f"{sgn}{ip}.{fp:0{places}d}"


def poly_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_rev(p, deg):
    p = list(p) + [0] * (deg + 1 - len(p))
    return list(reversed(p))


def poly_eval(p, x):
    acc = R3(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


A_TERMS = ((6, Q(-450)), (7, Q(-2184)), (8, Q(-6246)), (9, Q(-13632)),
           (10, Q(-231931, 9)), (11, Q(-132776, 3)), (12, Q(-5104045, 72)))
REPO_PREFIX_BRACKET = (
    "-4768814011125800403409106793420971759185866759292481/6553600000000000000000000000000000000000000000000000",
    "-3492683854139216585791455368863873490760208785417942097348789841682832403/"
    "4800000000000000000000000000000000000000000000000000000000000000000000000",
)


def sec_hagedorn():
    section("hagedorn_unit")
    out = {}
    y = R3(2, -1)
    require(y.norm() == 1 and y * y.conj() == R3(1), "y_H is a unit of norm 1")
    require(y * y - 4 * y + 1 == R3(0), "y_H^2 - 4 y_H + 1 = 0")
    require(y * y == R3(7, -4), "x_H = 7 - 4 sqrt3")
    require(R3(0) < y and y < R3(1), "0 < y_H < 1")
    # y_H = tan(pi/12): the double-angle value 2y/(1-y^2) equals tan(pi/6) = 1/sqrt3
    require(2 * y / (1 - y * y) == R3(0, Q(1, 3)), "2y/(1-y^2) = 1/sqrt3, so y_H = tan(pi/12)")
    samples = [R3(2, -1), R3(7, -4), R3(1, 1), R3(-3, 2), R3(Q(5, 2), Q(-1, 3))]
    require(all((u * v).norm() == u.norm() * v.norm() for u in samples for v in samples), "norm multiplicative")
    # single-letter numerators in y = sqrt(x); denominator D = (1 - y^2)^3
    D = [1, 0, -3, 0, 3, 0, -1]
    NS = [0, 0, 6, 0, 6, 0, 0]          # six real scalars: 6 (x + x^2)
    NV = [0, 0, 0, 0, 6, 0, -2]         # vector: 6 x^2 - 2 x^3
    NF = [0, 0, 0, 16, 0, 0, 0]         # fermions: 16 x^(3/2)
    N = [a + b + c for a, b, c in zip(NS, NV, NF)]
    require(poly_rev(D, 6) == [-c for c in D], "D is anti-palindromic: D(1/y) y^6 = -D(y)")
    require(poly_rev(NS, 6) == NS and poly_rev(NF, 6) == NF, "scalars and fermions are odd under y -> 1/y")
    require([a - b for a, b in zip(NV, poly_rev(NV, 6))] == [2 * c for c in D], "vector: z_V(y) + z_V(1/y) = 2")
    require([a - b for a, b in zip(N, poly_rev(N, 6))] == [2 * c for c in D], "total: z(y) + z(1/y) = 2")
    hag = [a - b for a, b in zip(D, N)]
    require(poly_rev(hag, 6) == hag, "Hagedorn polynomial D - N is palindromic")
    fac = poly_mul(poly_mul(poly_mul([1, 1], [1, 1]), poly_mul([1, 1], [1, 1])), [1, -4, 1])
    require(poly_trim(fac) == poly_trim(hag), "D - N = (y+1)^4 (y^2 - 4y + 1)")
    cubic = poly_mul([1, 1], [1, -4, 1])
    require(cubic == [1, -3, -3, 1], "repo cubic (1-y)^3 - 2y^2(3-y) = (y+1)(y^2-4y+1)")
    for root in (y, y.inv()):
        require(poly_eval(N, root) == poly_eval(D, root), "z = 1 at y_H and at 1/y_H")
    require(y.inv() == y.conj(), "mirror root 1/y_H = 2 + sqrt3 is the Galois conjugate")
    out["hagedorn_polynomial"] = "(y+1)^4 (y^2 - 4y + 1)"
    out["reciprocity"] = "z(y) + z(1/y) = 2, carried entirely by the vector letter"
    # Pell / Chebyshev brackets
    section("pell_brackets")
    prev = None
    for k in range(1, 31):
        A, B = pell(k)
        require(A * A - 3 * B * B == 1, f"Pell k={k}")
        require((3 * B) ** 2 < 3 * A * A and 3 * B * B < A * A, f"3B/A < sqrt3 < A/B k={k}")
        yk = R3(1)
        for _ in range(k):
            yk = yk * y
        require(yk == R3(A, -B), f"y_H^k = A_k - B_k sqrt3 k={k}")
        if prev is not None:
            require(A == 4 * prev[0] - prev[1], f"Chebyshev recurrence k={k}")
        prev = (A, prev[0] if prev else 1)
    # degree-12 prefix
    section("hagedorn_tail")
    yp = [R3(1)]
    for _ in range(60):
        yp.append(yp[-1] * y)
    P = R3(0)
    for k, c in A_TERMS:
        P = P + c * yp[k]
    require(P == R3(Q(-2479248084397, 8), Q(1610318867525, 9)), "exact prefix in Q(sqrt3)")
    ylo, yhi = Q(267949, 1000000), Q(5359, 20000)
    plo = sum((c * yhi ** k for k, c in A_TERMS), Q(0))
    phi = sum((c * ylo ** k for k, c in A_TERMS), Q(0))
    require((qs(plo), qs(phi)) == REPO_PREFIX_BRACKET, "reproduces the repo's degree-12 bracket strings")
    require(R3(ylo) < y and y < R3(yhi), "repo y_H bracket contains y_H")
    require(R3(plo) < P and P < R3(phi), "repo bracket contains the exact prefix")
    lo_P, hi_P = bracket(P)
    out_t = {"prefix_exact": P.text(), "prefix_decimal": decimal(lo_P)}
    # T0: the coefficients through y^12 do not constrain the tail
    for a13, side in ((Q(-10 ** 6), "below"), (Q(10 ** 6), "above")):
        val = P + a13 * yp[13]
        if side == "below":
            require(val < R3(Q(-74, 100)), "one continuation exits below -74/100")
        else:
            require(val > R3(Q(-72, 100)), "one continuation exits above -72/100")
    # T1: sign hypothesis (a_n <= 0 for n >= 13) gives the upper edge outright
    require(P < R3(Q(-72, 100)), "sign hypothesis: q_4a(y_H) <= prefix < -72/100")
    # T2: ratio hypothesis |a_{n+1}| <= r |a_n| for n >= 12 with r = a_12/a_11
    a11, a12 = Q(-132776, 3), Q(-5104045, 72)
    r11 = a12 / a11
    require(r11 == Q(5104045, 3186624), "observed last ratio a_12/a_11")
    ratios = [A_TERMS[i + 1][1] / A_TERMS[i][1] for i in range(len(A_TERMS) - 1)]
    require(all(ratios[i] > ratios[i + 1] for i in range(len(ratios) - 1)), "observed ratios decrease")
    require(r11 * y < R3(1), "geometric majorant converges")
    tail_r = -a12 * yp[12] * (r11 * y) / (1 - r11 * y)
    low_r = P - tail_r
    require(low_r > R3(Q(-74, 100)), "ratio hypothesis: q_4a(y_H) > -74/100")
    M = P + Q(74, 100)
    rho_star = M / (y * (-a12 * yp[12] + M))
    require(R3(r11) < rho_star, "observed ratio below the critical ratio")
    # check rho_star is critical: the bound at rho_star hits -74/100 exactly
    require(P - (-a12 * yp[12] * (rho_star * y) / (1 - rho_star * y)) == R3(Q(-74, 100)), "critical ratio exact")
    # T3: polynomial hypothesis |a_n| <= C n^5 for n >= 13 (Eulerian-polynomial closed form)
    one_m = 1 - y
    E5 = y * (1 + 26 * y + 66 * yp[2] + 26 * yp[3] + yp[4]) / (one_m * one_m * one_m * one_m * one_m * one_m)
    head = R3(0)
    for k in range(1, 13):
        head = head + k ** 5 * yp[k]
    T5 = E5 - head
    # independent check: partial sums of n^5 y^n from 13 to 60 stay below T5 and approach it
    part = R3(0)
    for k in range(13, 61):
        part = part + k ** 5 * yp[k]
    require(part < T5 and T5 - part < R3(Q(1, 10 ** 20)), "Eulerian tail matches partial sums")
    C_star = M / T5
    obs = [-c / k ** 5 for k, c in A_TERMS]
    require(all(obs[i] < obs[i + 1] for i in range(len(obs) - 1)), "observed |a_n|/n^5 increases")
    require(R3(obs[-1]) < C_star, "observed |a_12|/12^5 below critical C")
    # consistency with the source's quoted full value -0.7340(1)
    require(R3(Q(-7341, 10000)) > low_r and R3(Q(-7339, 10000)) < P, "source value -0.7340(1) inside the ratio bracket")
    lo_low, _ = bracket(low_r)
    rs_lo, _ = bracket(rho_star)
    cs_lo, _ = bracket(C_star)
    tr_lo, tr_hi = bracket(tail_r)
    out_t.update({
        "ratio_hypothesis_r": qs(r11),
        "ratio_hypothesis_tail_upper": decimal(tr_hi),
        "ratio_hypothesis_interval": [decimal(lo_low), decimal(hi_P)],
        "critical_ratio_lower": decimal(rs_lo),
        "critical_C_lower": decimal(cs_lo),
        "observed_abs_a12_over_12_pow5": decimal(obs[-1]),
        "unconditional": "no bound; a_13 = -10^6 or +10^6 leaves (-74/100, -72/100)",
    })
    out.update(out_t)
    return out


# ----------------------------------------------------------------- section 7
def cayley_orthogonal(S):
    n = len(S)
    I = identity(n)
    return matmul([[I[i][j] - S[i][j] for j in range(n)] for i in range(n)],
                  inverse([[I[i][j] + S[i][j] for j in range(n)] for i in range(n)]))


def conj_diag(Qm, lam):
    n = len(lam)
    Dm = [[lam[i] if i == j else Q(0) for j in range(n)] for i in range(n)]
    return matmul(matmul(Qm, Dm), transpose(Qm))


def classify(lam, rho):
    """Exact region of the closed Frobenius ball of radius rho > 0 around B with spectrum lam."""
    if min(lam) > rho:
        return "certified_pd"
    if sum((x * x for x in lam if x < 0), Q(0)) >= rho * rho:
        return "certified_not_pd"
    return "forced_abstain"


def decide_2x2(B, rho):
    """Rational decision for a general 2x2 symmetric B (no eigenvectors needed)."""
    I2 = identity(2)
    if is_pd([[B[i][j] - rho * I2[i][j] for j in range(2)] for i in range(2)]):
        return "certified_pd"
    _, nm, _ = inertia(B)
    if nm == 2:
        tr2 = B[0][0] ** 2 + 2 * B[0][1] ** 2 + B[1][1] ** 2
        return "certified_not_pd" if tr2 >= rho * rho else "forced_abstain"
    if nm == 1:
        return "certified_not_pd" if not is_pd([[B[i][j] + rho * I2[i][j] for j in range(2)]
                                                for i in range(2)]) else "forced_abstain"
    return "forced_abstain"


def sec_enclosure():
    section("inertia_enclosure")
    out = {"cases": 0, "certified_pd": 0, "certified_not_pd": 0, "forced_abstain": 0,
           "repo_guard_abstains_but_decidable": 0, "repo_guard_unsound": 0}
    Q2 = [[Q(3, 5), Q(-4, 5)], [Q(4, 5), Q(3, 5)]]
    Q3 = cayley_orthogonal([[Q(0), Q(1, 2), Q(1)], [Q(-1, 2), Q(0), Q(2, 3)], [Q(-1), Q(-2, 3), Q(0)]])
    require(matmul(Q2, transpose(Q2)) == identity(2), "Pythagorean rotation orthogonal")
    require(matmul(Q3, transpose(Q3)) == identity(3), "Cayley rotation orthogonal")
    spectra2 = [(a, b) for a in (Q(-2), Q(-4, 5), Q(-3, 5), Q(0), Q(1, 2), Q(2), Q(3))
                for b in (Q(-1), Q(-3, 5), Q(1, 4), Q(1), Q(5, 2)) if a <= b]
    spectra3 = [(Q(-3, 5), Q(-4, 5), Q(2)), (Q(-1, 2), Q(-1, 2), Q(-1, 2)), (Q(1, 2), Q(1), Q(4)),
                (Q(-1), Q(1, 3), Q(2)), (Q(0), Q(1), Q(1)), (Q(-1, 3), Q(-1, 3), Q(5))]
    radii = (Q(1, 4), Q(1, 2), Q(1), Q(3, 2))
    for Qm, spectra in ((Q2, spectra2), (Q3, spectra3)):
        n = len(Qm)
        I = identity(n)
        for lam in spectra:
            B = conj_diag(Qm, list(lam))
            require(inertia(B) == (sum(1 for x in lam if x > 0), sum(1 for x in lam if x < 0),
                                   sum(1 for x in lam if x == 0)), "exact inertia matches spectrum")
            for rho in radii:
                cls = classify(lam, rho)
                out["cases"] += 1
                out[cls] += 1
                pd_guard = is_pd([[B[i][j] - rho * I[i][j] for j in range(n)] for i in range(n)])
                npd_guard = not is_pd([[B[i][j] + rho * I[i][j] for j in range(n)] for i in range(n)])
                require(pd_guard == (cls == "certified_pd"), "B - rho I test is sharp")
                if npd_guard and cls != "certified_not_pd":
                    out["repo_guard_unsound"] += 1
                require(not npd_guard or cls == "certified_not_pd", "B + rho I test is sound")
                nneg = sum(1 for x in lam if x < 0)
                if nneg <= 1:
                    require(npd_guard == (cls == "certified_not_pd"), "B + rho I sharp when n_- <= 1")
                if cls == "certified_not_pd" and not npd_guard:
                    out["repo_guard_abstains_but_decidable"] += 1
                    require(nneg >= 2, "guard gap needs two negative eigenvalues")
                if n == 2:
                    require(decide_2x2(B, rho) == cls, "rational 2x2 decision agrees")
                # witnesses
                if cls in ("forced_abstain", "certified_not_pd"):
                    k = min(range(n), key=lambda i: lam[i])
                    lam_m = list(lam)
                    if lam_m[k] > 0:
                        lam_m[k] = Q(0)
                    Hm = conj_diag(Qm, lam_m)
                    require(frob2(Hm, B) <= rho * rho and not is_pd(Hm), "non-PD witness in the ball")
                if cls in ("forced_abstain", "certified_pd"):
                    eps = rho
                    while sum(((eps - x) ** 2 for x in lam if x < eps), Q(0)) > rho * rho:
                        eps = eps / 2
                    Hp = conj_diag(Qm, [x if x >= eps else eps for x in lam])
                    require(frob2(Hp, B) <= rho * rho and is_pd(Hp), "PD witness in the ball")
                if cls == "certified_not_pd":
                    # the PSD projection is the unique nearest PSD point and is singular
                    Pp = conj_diag(Qm, [x if x > 0 else Q(0) for x in lam])
                    require(frob2(Pp, B) == sum((x * x for x in lam if x < 0), Q(0)) and not is_pd(Pp),
                            "nearest PSD point singular")
    # the guard gap in its smallest form: spectrum (-3/5, -4/5), rho = 1
    B = conj_diag(Q2, [Q(-4, 5), Q(-3, 5)])
    I2 = identity(2)
    require(is_pd([[B[i][j] + I2[i][j] for j in range(2)] for i in range(2)]), "B + I is PD (guard abstains)")
    require(classify([Q(-4, 5), Q(-3, 5)], Q(1)) == "certified_not_pd", "yet every H in the ball is not PD")
    out["gap_example"] = {"spectrum": ["-4/5", "-3/5"], "rho": "1", "B": [[qs(x) for x in r] for r in B]}
    # repeated eigenvalue versus simple zero (the repo's discriminant remark)
    for M_, det_, disc_ in (([[Q(1), Q(1)], [Q(1), Q(1)]], Q(0), Q(4)), ([[Q(1), Q(0)], [Q(0), Q(1)]], Q(1), Q(0))):
        dd = M_[0][0] * M_[1][1] - M_[0][1] ** 2
        di = (M_[0][0] - M_[1][1]) ** 2 + 4 * M_[0][1] ** 2
        require(dd == det_ and di == disc_, "det and discriminant are independent events")
    return out


# ----------------------------------------------------------------- hygiene
def sec_hygiene():
    section("source_hygiene")
    path = os.path.abspath(__file__)
    with open(path, "rb") as fh:
        src = fh.read().decode("utf-8")
    tree = ast.parse(src)
    floats = sum(1 for nd in ast.walk(tree) if isinstance(nd, ast.Constant) and isinstance(nd.value, float))
    asserts = sum(1 for nd in ast.walk(tree) if isinstance(nd, ast.Assert))
    float_calls = sum(1 for nd in ast.walk(tree) if isinstance(nd, ast.Call)
                      and isinstance(nd.func, ast.Name) and nd.func.id == "float")
    require(floats == 0, "no float literals")
    require(asserts == 0, "no assert statements")
    require(float_calls == 0, "no float() calls")
    return {"float_literals": floats, "assert_statements": asserts, "float_calls": float_calls}


def build():
    env, pairs = sec_envelope()
    ident = sec_identifiability(pairs)
    real = sec_realizability(pairs)
    bund = sec_bundle()
    null = sec_signed_null()
    hag = sec_hagedorn()
    enc = sec_enclosure()
    hyg = sec_hygiene()
    payload = {
        "study": "gain-realizability-hagedorn-tail",
        "arithmetic": "exact int, Fraction and Q(sqrt3); zero floats; zero assert statements",
        "rank_one_envelope": env,
        "identifiability": ident,
        "realizability": real,
        "bundle_three_vs_four": bund,
        "signed_conductance_null": null,
        "hagedorn": hag,
        "inertia_enclosure": enc,
        "hygiene": hyg,
        "checks": dict(sorted(CHECKS.items())),
        "total_checks": sum(CHECKS.values()),
        "failures": FAILURES,
        "status": "PASS" if not FAILURES else "FAIL",
    }
    blob = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    payload["payload_sha256"] = hashlib.sha256(blob).hexdigest()
    return payload


def main(argv):
    payload = build()
    text = json.dumps(payload, sort_keys=True, indent=2) + "\n"
    if "--check" in argv:
        cert = os.path.join(os.path.dirname(os.path.abspath(__file__)), "CERT.json")
        with open(cert, "r", encoding="utf-8") as fh:
            stored = fh.read()
        same = stored == text
        print(f"{payload['status']} checks={payload['total_checks']} cert_match={'yes' if same else 'no'}")
        return 0 if (same and not FAILURES) else 1
    sys.stdout.write(text)
    return 0 if not FAILURES else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
