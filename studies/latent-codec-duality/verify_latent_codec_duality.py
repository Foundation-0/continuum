#!/usr/bin/env python3
"""Exact boundary and per-step codec checks over integers and fractions."""

import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

RECORDS = []


def _require(cond, msg):
    if not cond:
        RECORDS.append({"check": msg, "result": "FAIL"})
        raise ValueError("VERIFICATION FAILED: " + msg)
    RECORDS.append({"check": msg, "result": "PASS"})


def frac_str(x):
    return str(Fraction(x))


def mat_mul(A, B):
    n, k, m = len(A), len(B), len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]


def mat_T(A):
    return [list(row) for row in zip(*A)]


def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def identity(n):
    return [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def diag(d):
    return [
        [Fraction(d[i]) if i == j else Fraction(0) for j in range(len(d))] for i in range(len(d))
    ]


def det2(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def norm2(v):
    return sum(x * x for x in v)


def round_half_up_frac(x):
    """Round Fraction x to nearest integer, ties towards positive infinity."""
    return Fraction((2 * x.numerator + x.denominator) // (2 * x.denominator))


def quantize(x, delta):
    return round_half_up_frac(x / delta) * delta


def power(M, t):
    """Binary powering, independent of the stepwise trajectory."""
    value = identity(len(M))
    while t:
        if t % 2:
            value = mat_mul(value, M)
        M = mat_mul(M, M)
        t //= 2
    return value


def rank(M):
    rows = [list(map(Fraction, row)) for row in M]
    r = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][col]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        rows[r] = [x / rows[r][col] for x in rows[r]]
        for i in range(r + 1, len(rows)):
            rows[i] = [x - rows[i][col] * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def codec_checks(Q, P, z0):
    I = identity(4)
    # A redundant fifth coordinate stores the sum. D reads the first four.
    E = I + [[1] * 4]
    D = [row + [0] for row in I]
    B = mat_mul(E, mat_mul(Q, D))
    _require(mat_mul(D, E) == I, "codec left inverse")
    _require(mat_mul(B, E) == mat_mul(E, Q), "codec intertwines the step")
    _require(rank(B) == 4, "encoded dynamics have rank four in five coordinates")
    A = mat_mul(P, Q)
    _require(A != mat_mul(Q, P), "projection and rotation do not commute")
    _require(mat_mul(P, P) == P, "projection is idempotent")
    hidden = [4, 3, 0, 0]
    other = [x + y for x, y in zip(z0, hidden)]
    z = z0
    for t in range(1, 13):
        z = mat_vec(Q, z)
        L, U = power(Q, t), power(A, t)
        _require(mat_vec(L, z0) == z, f"power matches iteration at {t}")
        _require(mat_mul(D, mat_mul(power(B, t), E)) == L, f"decoded operator at {t}")
        _require(rank(L) == 4 and rank(U) == 2, f"rank four versus two at {t}")
        _require(mat_vec(U, z0) == mat_vec(U, other), f"token collision at {t}")
        _require(mat_vec(L, z0) != mat_vec(L, other), f"latent separation at {t}")
        _require(power(mat_mul(P, P), t) == power(P, t), f"singular core null at {t}")
    _require(
        mat_vec(P, mat_vec(power(Q, 2), z0)) != mat_vec(power(A, 2), z0),
        "second visible readout detects the discarded coordinates",
    )
    # A singular boundary alone also loses information.
    _require(
        rank(mat_mul(P, L)) == 2 and rank(mat_mul(L, P)) == 2,
        "deficient output and input codecs both cap rank",
    )
    _require(
        mat_vec(mat_mul(P, Q), hidden) == [0] * 4 and mat_vec(Q, hidden) != [0] * 4,
        "deficient readout kills a nonzero rotated state",
    )
    return {"latent_rank": rank(L), "token_rank": rank(U), "kernel_vector": hidden}


# ---------------- Pillar 1 ----------------
def rotation_checks():
    R = [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]]
    Q = [[Fraction(0)] * 4 for _ in range(4)]
    for i in range(2):
        for j in range(2):
            Q[i][j] = R[i][j]
            Q[i + 2][j + 2] = R[i][j]
    QT = mat_T(Q)
    _require(mat_mul(QT, Q) == identity(4), "P1: Q^T Q == I_4 exactly")
    _require(det2(R) == Fraction(1) and det2(R) * det2(R) == Fraction(1), "P1: det Q == 1 exactly")

    P = diag([1, 0, 1, 0])
    z0 = [Fraction(1), Fraction(0), Fraction(1), Fraction(0)]
    _require(norm2(z0) == 2, "P1: ||z0||^2 == 2")

    # Latent core: exact conservation + invertibility
    z = list(z0)
    QTt = identity(4)
    for t in range(13):
        _require(norm2(z) == 2, f"P1: latent ||z_{t}||^2 == 2 (0 drift)")
        _require(mat_vec(QTt, z) == z0, f"P1: (Q^T)^{t} z_{t} == z0 (exact invertibility)")
        z = mat_vec(Q, z)
        QTt = mat_mul(QT, QTt)

    # Token bottleneck: closed-form exponential decay
    zt = list(z0)
    for t in range(13):
        expect = 2 * Fraction(9, 25) ** t
        _require(norm2(zt) == expect, f"P1: token ||z~_{t}||^2 == 2*(9/25)^{t} exactly")
        zt = mat_vec(P, mat_vec(Q, zt))
    ratio = Fraction(25, 9) ** 12
    _require(ratio > 200000, "P1: (25/9)^12 > 200000 exact")
    _require(
        2 * Fraction(9, 25) ** 12 < Fraction(2, 100000),
        "P1: token energy at t=12 < 1/100000 of initial",
    )
    return {"amnesia_ratio_t12": frac_str(ratio), "codec": codec_checks(Q, P, z0)}


# ---------------- Pillar 2 ----------------
def rounding_checks():
    Delta = Fraction(1, 16)
    T = 16
    z0 = Fraction(1)

    # Neutral transport rho=1, drive=1/32
    true_T = z0 + T * Fraction(1, 32)
    _require(true_T == Fraction(3, 2), "P2: true z_16 == 3/2")
    # boundary-only codec: single quantize at the end
    err_lat = abs(quantize(true_T, Delta) - true_T)
    _require(err_lat <= Delta / 2, "P2: boundary codec error <= 1/32 (constant in T)")
    # per-step token re-quantization
    x = z0
    for t in range(1, T + 1):
        x = quantize(x + Fraction(1, 32), Delta)
        err_t = abs(x - (z0 + t * Fraction(1, 32)))
        _require(
            err_t == Fraction(t, 32),
            f"P2: token cumulative error at step {t} == {t}/32 (linear in T)",
        )
    err_tok = abs(x - true_T)
    _require(err_tok == Fraction(T, 32), "P2: token error at T=16 == 16/32 == 1/2")
    _require(err_tok / (Delta / 2) >= 8, "P2: error_tok / (Delta/2) >= 8x")

    # Expanding dynamics rho=3/2: step-1 rounding error amplified by (3/2)^(T-1)
    rho = Fraction(3, 2)
    eps1 = Fraction(1, 32)
    x0 = Fraction(1, 16)
    z_clean = [x0]
    x_tok = [x0]
    for t in range(1, 17):
        z_clean.append(rho * z_clean[-1])
        x_tok.append(quantize(rho * x_tok[-1], Delta))
    _require(abs(x_tok[1] - z_clean[1]) == eps1, "P2: step-1 token rounding error == 1/32 exactly")
    for Tt in (2, 4, 8, 16):
        amp = eps1 * rho ** (Tt - 1)
        err = abs(x_tok[Tt] - z_clean[Tt])
        _require(err >= amp, f"P2: error at T={Tt} >= (1/32)*(3/2)^(T-1) == {frac_str(amp)}")
    _require(err_lat == 0, "neutral boundary lands on the grid")
    _require(quantize(-Delta / 2, Delta) == 0, "negative tie goes up")
    clean = token = z0
    for t in range(1, 17):
        clean += Delta
        token = quantize(token + Delta, Delta)
        _require(token == clean, f"grid-aligned drive null at {t}")
        residual = x_tok[t] - z_clean[t]
        local = x_tok[t] - rho * x_tok[t - 1]
        _require(
            0 <= local <= Delta / 2 and residual == rho * (x_tok[t - 1] - z_clean[t - 1]) + local,
            f"signed residual recurrence at {t}",
        )
    return {"token_err_T16": frac_str(err_tok), "latent_bound": frac_str(Delta / 2)}


# ---------------- Pillar 3 ----------------
def cost_checks():
    d = 64
    V = 32768
    asymptote = 1 + Fraction(2 * V, d)
    _require(asymptote == 1025, "P3: asymptote 1 + 2V/d == 1025")
    Ts = [1, 2, 4, 8, 16, 64, 256, 1024]
    S = {}
    for T in Ts:
        c_lat = T * d * d + 2 * d * V
        c_tok = T * (d * d + 2 * d * V)
        S[T] = Fraction(c_tok, c_lat)
    _require(S[1] == 1, "P3: S(1) == 1 exactly (T* = 1 crossover)")
    for a, b in itertools.pairwise(Ts):
        _require(S[a] < S[b], f"P3: S({a}) < S({b}) strict monotone")
    for T in Ts:
        _require(S[T] < 1025, f"P3: S({T}) < 1025 asymptote")
    _require(S[1024] == Fraction(1025, 2), "P3: S(1024) == 1025/2 exactly")
    return {"S_values": {str(T): frac_str(S[T]) for T in Ts}}


# ---------------- Pillar 4 ----------------
def score_checks():
    w = [Fraction(4, 10), Fraction(3, 10), Fraction(2, 10), Fraction(1, 10)]
    z0 = list(w)
    H = diag([Fraction(1, 2), Fraction(1), Fraction(2), Fraction(5)])
    HH = mat_mul(H, H)  # diag(1/4, 1, 4, 25)
    zT = mat_vec(HH, z0)
    lambdas = [Fraction(1, 4), Fraction(1), Fraction(4), Fraction(25)]
    for i in range(4):
        score = zT[i]  # e_i^T zT
        _require(
            score == lambdas[i] * w[i],
            f"P4: e_{i + 1}^T H2 H1 z0 == lambda_{i + 1}^2 * w_{i + 1} (zero cross-talk)",
        )
    score4 = zT[3]
    score1 = zT[0]
    _require(score4 == Fraction(5, 2), "P4: true winner e_4 score == 5/2")
    _require(score1 == Fraction(1, 10), "P4: prior-argmax e_1 score == 1/10")
    _require(score4 / score1 == 25, "P4: exact 25x margin")
    # 1-hot collapse at step 0 picks e_1 (highest prior 4/10); e_4 score forever 0
    _require(w[0] == max(w) and w.count(w[0]) == 1, "P4: argmax prior is e_1")
    winner = max(range(4), key=w.__getitem__)
    target = max(range(4), key=zT.__getitem__)
    _require(winner == 0 and target == 3 and zT.count(score4) == 1, "unique posterior reversal")
    collapsed = identity(4)[winner]
    for t in range(1, 13):
        collapsed = mat_vec(H, collapsed)
        _require(collapsed[target] == 0 and collapsed[winner] > 0, f"lost channel at {t}")
    return {"winner_margin": "25x", "latent_recovery": "100%", "onehot_recovery": "0%"}


# ---------------- Pillar 5 ----------------
def control_checks():
    T = 20
    # Boundary 1: digital repeater beats continuous latent under bounded noise
    x = Fraction(1)
    for t in range(T):
        x = x + Fraction(1, 8)
    _require(x == Fraction(7, 2), "P5: continuous latent x_20 == 7/2")
    _require(abs(x - 1) == Fraction(5, 2), "P5: continuous error == 5/2 (linear in T)")
    xd = Fraction(1)
    for t in range(T):
        _require(
            quantize(xd + Fraction(1, 8), Fraction(1)) == 1,
            f"P5: digital repeater snaps to 1 at step {t + 1}",
        )
        xd = quantize(xd + Fraction(1, 8), Fraction(1))
    _require(xd == 1, "P5: digital repeater error == 0 across all 20 steps")
    # sharp threshold probe: eta = 5/8 > 1/2
    xm = Fraction(1)
    for t in range(T):
        xm = quantize(xm + Fraction(5, 8), Fraction(1))
    _require(xm == 21, "P5: at eta=5/8 > 1/2 repeater advances each step (x_20 == 21)")

    for noise, expected in ((3, 1), (4, 21)):
        y = Fraction(1)
        for _ in range(T):
            y = quantize(y + Fraction(noise, 8), Fraction(1))
        _require(y == expected, f"threshold probe at {noise}/8")

    # Boundary 2: T=1 zero speedup (checked in P3) + aligned subspace invariance
    R = [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]]
    Qa = [[Fraction(0)] * 4 for _ in range(4)]
    Qa[0][0] = Fraction(1)  # visible coord 1 fixed
    Qa[2][2] = Fraction(1)  # visible coord 3 fixed
    Qa[1][1], Qa[1][3] = R[0][0], R[0][1]  # rotation on latent coords (2,4)
    Qa[3][1], Qa[3][3] = R[1][0], R[1][1]
    P = diag([1, 0, 1, 0])
    QaP = mat_mul(Qa, P)
    _require(mat_mul(P, Qa) == QaP, "aligned rotation commutes with projection")
    PQaP = mat_mul(P, QaP)
    _require(PQaP == QaP, "P5: P_V Q_aligned P_V == Q_aligned P_V (V strictly invariant)")
    z = [Fraction(1), Fraction(0), Fraction(1), Fraction(0)]
    for t in range(13):
        _require(norm2(z) == 2, f"P5: aligned dynamics ||z_{t}||^2 == 2 (0 energy loss)")
        z = mat_vec(P, mat_vec(Qa, z))
    return {"digital_repeater": "error 0 vs continuous 5/2", "aligned": "0 loss"}


def main():
    RECORDS.clear()
    p1 = rotation_checks()
    p2 = rounding_checks()
    p3 = cost_checks()
    p4 = score_checks()
    p5 = control_checks()
    failures = sum(r["result"] == "FAIL" for r in RECORDS)
    cert = {
        "title": "Latent Codec Duality Certificate",
        "arithmetic": "exact int / fractions.Fraction (zero floats)",
        "pillars": {"pillar1": p1, "pillar2": p2, "pillar3": p3, "pillar4": p4, "pillar5": p5},
        "total_checks": len(RECORDS),
        "failures": failures,
        "records": RECORDS,
    }
    out = Path(__file__).resolve().parent / "LATENT_CODEC_DUALITY_CERT.json"
    text = json.dumps(cert, sort_keys=True, indent=2) + "\n"
    out.write_text(text, encoding="utf-8")
    digest = hashlib.sha256(text.encode("utf-8")).hexdigest()
    print(f"total_checks={len(RECORDS)} failures={failures}")
    print(f"cert={out.name}")
    print(f"cert_sha256={digest}")
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
