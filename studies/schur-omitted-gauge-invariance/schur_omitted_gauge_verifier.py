"""Exact pure-Q and cleared-denominator integer verifier for omitted-variable
Schur-complement attenuation and orthogonal gauge invariance.

Zero floats, zero bare asserts, zero `/` or `**` operators; safe under
`-I -B`, `-I -O -B`, and `-I -B -W error`.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


class ExactFail(Exception):
    """Exact-arithmetic or verification refusal with a stable semantic code."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(code + ": " + detail)
        self.code = code
        self.detail = detail


# ----------------------------------------------------------------------------- Exact-Q linear algebra & gauge invariance

def dot(u: list, v: list) -> Fraction:
    return sum((Fraction(x) * y for x, y in zip(u, v)), Fraction(0))


def outer_sum(pairs: list) -> list:
    d = len(pairs[0][0])
    return [[sum((Fraction(p[i]) * q[j] for p, q in pairs), Fraction(0)) for j in range(d)] for i in range(d)]


def shadow(lam: Fraction, sigma2: Fraction, u: list, v: list) -> list:
    spike = outer_sum([(u, u), (v, v)])
    d = len(u)
    return [[lam * spike[i][j] + (sigma2 if i == j else 0) for j in range(d)] for i in range(d)]


def quad(M: list, w: list) -> Fraction:
    return dot(w, [dot(row, w) for row in M])


def gauge_rotate(a: int, b: int, c: int, u: list, v: list) -> tuple:
    """Exact Pythagorean gauge R(a/c, b/c) on span{u, v}; refuses non-orthogonal gauges."""
    if c == 0 or a * a + b * b != c * c:
        raise ExactFail("NON_ORTHOGONAL_GAUGE", str((a, b, c)))
    ca = Fraction(a, c)
    sa = Fraction(b, c)
    u2 = [ca * x + sa * y for x, y in zip(u, v)]
    v2 = [-sa * x + ca * y for x, y in zip(u, v)]
    return u2, v2


def require_orthonormal(u: list, v: list) -> None:
    if dot(u, u) != 1 or dot(v, v) != 1 or dot(u, v) != 0:
        raise ExactFail("NOT_ORTHONORMAL_SPIKE", "spike pair must be orthonormal")


def gauge_report(
    a: int,
    b: int,
    c: int,
    u: list,
    v: list,
    lam: Fraction,
    sigma2: Fraction,
    bulk: list,
    probe: list,
) -> dict:
    require_orthonormal(u, v)
    u2, v2 = gauge_rotate(a, b, c, u, v)
    M = shadow(lam, sigma2, u, v)
    M2 = shadow(lam, sigma2, u2, v2)
    P2 = outer_sum([(u2, u2), (v2, v2)])
    frob = sum((x * x for row in M2 for x in row), Fraction(0))
    captured = dot(probe, u2) * dot(probe, u2) + dot(probe, v2) * dot(probe, v2)
    captured0 = dot(probe, u) * dot(probe, u) + dot(probe, v) * dot(probe, v)
    schur = M2[0][0] * M2[2][2] - M2[0][2] * M2[0][2]
    return {
        "shadow_equal": M2 == M,
        "axis_moved": u2 != u,
        "trace": str(P2[0][0] + P2[1][1] + P2[2][2]),
        "frobenius": str(frob),
        "bulk_energy": str(quad(M2, bulk)),
        "captured": str(captured),
        "captured_invariant": captured == captured0,
        "schur": str(schur),
    }


# ----------------------------------------------------------------------------- Exact-Q omitted-variable Schur complement

def schur_omitted2(a: int, b: int, c: int, beta: int, gamma: int) -> dict:
    if a <= 0 or a * c - b * b <= 0:
        raise ExactFail("NOT_POSITIVE_DEFINITE", str((a, b, c)))
    cov = beta * a + gamma * b
    var = beta * beta * a + 2 * beta * gamma * b + gamma * gamma * c
    excess = var - Fraction(cov * cov, a)
    return {
        "bias": str(Fraction(cov, a) - beta),
        "excess": str(excess),
        "gamma2_schur": str(gamma * gamma * (c - Fraction(b * b, a))),
    }


def schur_omitted3(S: list, beta: list, gamma: int) -> dict:
    p, q, s = S[0]
    r, t, c = S[1][1], S[1][2], S[2][2]
    det_a = p * r - q * q
    det_s = p * (r * c - t * t) - q * (q * c - t * s) + s * (q * t - r * s)
    if p <= 0 or det_a <= 0 or det_s <= 0:
        raise ExactFail("NOT_POSITIVE_DEFINITE", "3x3 block")
    inv = [[Fraction(r, det_a), Fraction(-q, det_a)], [Fraction(-q, det_a), Fraction(p, det_a)]]
    g = [p * beta[0] + q * beta[1] + gamma * s, q * beta[0] + r * beta[1] + gamma * t]
    bvec = [s, t]
    var = (
        beta[0] * beta[0] * p
        + 2 * beta[0] * beta[1] * q
        + beta[1] * beta[1] * r
        + 2 * gamma * (beta[0] * s + beta[1] * t)
        + gamma * gamma * c
    )
    explained = sum((g[i] * inv[i][j] * g[j] for i in range(2) for j in range(2)), Fraction(0))
    schur = c - sum((bvec[i] * inv[i][j] * bvec[j] for i in range(2) for j in range(2)), Fraction(0))
    return {"excess": str(var - explained), "gamma2_schur": str(gamma * gamma * schur)}


# ----------------------------------------------------------------------------- Independent cleared-denominator integer oracle

def _gcd(a: int, b: int) -> int:
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def _q(num: int, den: int) -> str:
    if den == 0:
        raise ZeroDivisionError("zero denominator")
    if den < 0:
        num, den = -num, -den
    g = _gcd(num, den)
    num, den = num // g, den // g
    return str(num) if den == 1 else str(num) + "/" + str(den)


def _vdot(a: list, b: list) -> int:
    return sum(x * y for x, y in zip(a, b))


def _sq(x: int) -> int:
    return x * x


def _gauge_oracle(a: int, b: int, c: int, U: list, V: list, D: int, W: list, P: list) -> dict:
    if c == 0 or a * a + b * b != c * c:
        raise ExactFail("NON_ORTHOGONAL_GAUGE", str((a, b, c)))
    if D <= 0 or _vdot(U, U) != D * D or _vdot(V, V) != D * D or _vdot(U, V) != 0:
        raise ExactFail("NOT_ORTHONORMAL_SPIKE", "spike pair must be orthonormal")
    E = c * D
    U2 = [a * x + b * y for x, y in zip(U, V)]
    V2 = [-b * x + a * y for x, y in zip(U, V)]
    lam2 = 10  # 2 * lambda with lambda = 5, sigma^2 = 1/2 -> common denominator 2
    N2 = [[lam2 * (U2[i] * U2[j] + V2[i] * V2[j]) + (E * E if i == j else 0) for j in range(3)] for i in range(3)]
    N = [[lam2 * (U[i] * U[j] + V[i] * V[j]) + (D * D if i == j else 0) for j in range(3)] for i in range(3)]
    den2 = 2 * E * E
    shadow_equal = all(N2[i][j] * (2 * D * D) == N[i][j] * den2 for i in range(3) for j in range(3))
    axis_moved = any(U2[i] * D != U[i] * E for i in range(3))
    cap2 = _sq(_vdot(P, U2)) + _sq(_vdot(P, V2))
    cap0 = _sq(_vdot(P, U)) + _sq(_vdot(P, V))
    bulk_num = sum(W[i] * N2[i][j] * W[j] for i in range(3) for j in range(3))
    return {
        "shadow_equal": shadow_equal,
        "axis_moved": axis_moved,
        "trace": _q(sum(_sq(U2[i]) + _sq(V2[i]) for i in range(3)), E * E),
        "frobenius": _q(sum(_sq(N2[i][j]) for i in range(3) for j in range(3)), den2 * den2),
        "bulk_energy": _q(bulk_num, D * D * den2),
        "captured": _q(cap2, E * E),
        "captured_invariant": cap2 * D * D == cap0 * E * E,
        "schur": _q(N2[0][0] * N2[2][2] - _sq(N2[0][2]), den2 * den2),
    }


def _schur2_oracle(a: int, b: int, c: int, beta: int, gamma: int) -> dict:
    if a <= 0 or a * c - b * b <= 0:
        raise ExactFail("NOT_POSITIVE_DEFINITE", str((a, b, c)))
    closed = _q(gamma * gamma * (a * c - b * b), a)
    return {"bias": _q(gamma * b, a), "excess": closed, "gamma2_schur": closed}


def _schur3_oracle(S: list, gamma: int) -> dict:
    det_a = S[0][0] * S[1][1] - S[0][1] * S[1][0]
    det_s = (
        S[0][0] * (S[1][1] * S[2][2] - S[1][2] * S[2][1])
        - S[0][1] * (S[1][0] * S[2][2] - S[1][2] * S[2][0])
        + S[0][2] * (S[1][0] * S[2][1] - S[1][1] * S[2][0])
    )
    if S[0][0] <= 0 or det_a <= 0 or det_s <= 0:
        raise ExactFail("NOT_POSITIVE_DEFINITE", "3x3 block")
    closed = _q(gamma * gamma * det_s, det_a)
    return {"excess": closed, "gamma2_schur": closed}


THIRD = Fraction(1, 3)
SPIKES_Q = {
    "axes": ([1, 0, 0], [0, 1, 0], [0, 0, 1]),
    "skew": ([2 * THIRD, 2 * THIRD, THIRD], [-2 * THIRD, THIRD, 2 * THIRD], [THIRD, -2 * THIRD, 2 * THIRD]),
}
SPIKES_INT = {
    "axes": ([1, 0, 0], [0, 1, 0], 1, [0, 0, 1]),
    "skew": ([2, 2, 1], [-2, 1, 2], 3, [1, -2, 2]),
}
TRIPLES = [(3, 4, 5), (5, 12, 13), (8, 15, 17), (20, 21, 29)]
SCHUR2_CASES = [(2, 1, 2, 1, 1), (3, 1, 1, 2, -1), (5, 0, 2, 1, 3), (4, 2, 3, 1, 0)]
SCHUR3_CASE = ([[2, 1, 1], [1, 2, 1], [1, 1, 2]], [1, -1], 2)


def exact_summary() -> dict:
    lam = Fraction(5)
    sigma2 = Fraction(1, 2)
    probe = [1, 2, 3]
    gauge = {}
    for name, (u, v, w) in SPIKES_Q.items():
        for a, b, c in TRIPLES:
            gauge[name + ":" + str(a) + "," + str(b) + "," + str(c)] = gauge_report(
                a, b, c, u, v, lam, sigma2, w, probe
            )
    return {
        "gauge": gauge,
        "schur2": [schur_omitted2(*t) for t in SCHUR2_CASES],
        "schur3": schur_omitted3(*SCHUR3_CASE),
    }


def oracle_summary() -> dict:
    gauge = {}
    for name, (U, V, D, W) in SPIKES_INT.items():
        for a, b, c in TRIPLES:
            gauge[name + ":" + str(a) + "," + str(b) + "," + str(c)] = _gauge_oracle(
                a, b, c, U, V, D, W, [1, 2, 3]
            )
    return {
        "gauge": gauge,
        "schur2": [_schur2_oracle(*t) for t in SCHUR2_CASES],
        "schur3": _schur3_oracle(SCHUR3_CASE[0], SCHUR3_CASE[2]),
    }


def strict_json_eq(a: object, b: object) -> bool:
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        return len(a) == len(b) and all(strict_json_eq(x, y) for x, y in zip(a, b))
    return a == b


def _parse_axioms(stdout: str) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    for line in stdout.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.startswith("'") and s.endswith("' does not depend on any axioms"):
            name = s[1 : -len("' does not depend on any axioms")]
            out[name] = []
        elif s.startswith("'") and "' depends on axioms: [" in s and s.endswith("]"):
            idx = s.index("' depends on axioms: [")
            name = s[1:idx]
            raw = s[idx + len("' depends on axioms: [") : -1]
            out[name] = sorted(x.strip() for x in raw.split(",") if x.strip())
    return out


def verify_live_lean(study_dir: Path) -> dict:
    lean_bin = shutil.which("lean")
    lake_bin = shutil.which("lake")
    if lean_bin is None or lake_bin is None:
        raise ExactFail("LEAN_MISSING", "lean and lake must be on PATH for --live-lean")
    allowed = {"propext", "Quot.sound"}
    with tempfile.TemporaryDirectory() as td:
        proj = Path(td).joinpath("leanproj")
        shutil.copytree(study_dir, proj, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
        b_res = subprocess.run([lake_bin, "build"], cwd=proj, capture_output=True, text=True, check=False)
        if b_res.returncode != 0:
            raise ExactFail("LAKE_BUILD_FAIL", (b_res.stdout + b_res.stderr)[:300])
        theorems: dict[str, list[str]] = {}
        for mod in ("SchurOmitted", "GaugeShadow"):
            lc_res = subprocess.run(
                [lake_bin, "env", "leanchecker", "--fresh", mod],
                cwd=proj,
                capture_output=True,
                text=True,
                check=False,
            )
            if lc_res.returncode != 0:
                raise ExactFail("LEANCHECKER_FAIL", mod + ": " + (lc_res.stdout + lc_res.stderr)[:200])
            l_res = subprocess.run(
                [lean_bin, mod + ".lean"],
                cwd=proj,
                capture_output=True,
                text=True,
                check=False,
            )
            if l_res.returncode != 0:
                raise ExactFail("LEAN_FILE_FAIL", mod + ": " + (l_res.stdout + l_res.stderr)[:200])
            theorems.update(_parse_axioms(l_res.stdout))
        axiom_union = sorted({ax for axs in theorems.values() for ax in axs})
        forbidden = sorted(set(axiom_union) - allowed)
        if forbidden:
            raise ExactFail("FORBIDDEN_AXIOM", ",".join(forbidden))
        if len(theorems) != 40:
            raise ExactFail("THEOREM_COUNT_MISMATCH", str(len(theorems)))
        return {
            "live_lean_checked": True,
            "lean_live_mode": "LIVE_LEAN_4_36_0_PASS",
            "theorems_verified": len(theorems),
            "axiom_union": axiom_union,
        }


def run_check(live_lean: bool = False) -> dict:
    core = exact_summary()
    oracle = oracle_summary()
    if not strict_json_eq(core, oracle):
        raise ExactFail("ORACLE_MISMATCH", "exact core and integer oracle diverged")
    checks = {
        "exact_vs_integer_oracle_parity": True,
        "all_gauges_shadow_invariant": all(v["shadow_equal"] for v in core["gauge"].values()),
        "all_gauges_axis_unidentifiable": all(v["axis_moved"] for v in core["gauge"].values()),
        "all_gauges_captured_invariant": all(v["captured_invariant"] for v in core["gauge"].values()),
        "schur2_attenuation_exact": all(row["excess"] == row["gamma2_schur"] for row in core["schur2"]),
        "schur2_zero_gamma_equality": core["schur2"][3]["excess"] == "0",
        "schur3_attenuation_exact": core["schur3"]["excess"] == core["schur3"]["gamma2_schur"],
    }
    lean_bundle: dict = {"live_lean_checked": False, "lean_live_mode": "STATIC_ONLY"}
    if live_lean:
        lean_bundle = verify_live_lean(Path(__file__).resolve().parent)
        checks["live_lean_constructive_40"] = lean_bundle["live_lean_checked"]
    overall_pass = all(checks.values())
    if not overall_pass:
        raise ExactFail("CHECK_FAILED", json.dumps(checks, sort_keys=True))
    return {
        "schema": "schur_omitted_gauge_invariance.v1",
        "overall_pass": overall_pass,
        "checks": checks,
        "summary": core,
        "lean_bundle": lean_bundle,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Verify Schur omitted-variable attenuation and gauge invariance.")
    parser.add_argument("--check", action="store_true", help="Run exact verification checks")
    parser.add_argument("--live-lean", action="store_true", help="Also run Lean 4.36.0 lake build and leanchecker")
    args = parser.parse_args(argv)
    if not args.check:
        parser.print_help()
        return 2
    payload = run_check(live_lean=args.live_lean)
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
