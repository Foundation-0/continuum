#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 The ContinuumCore Authors
"""ContinuumCore verification gate.

Every check on the verification path lives here, and verify_continuum_core.py imports this
module instead of keeping its own copies. test_continuum_core_gate.py mutation-tests the module.

Arithmetic uses fractions.Fraction and int only (no float). Every failure raises
VerificationError with a named code (no bare assert, so python -O cannot strip a check).
Computation and checking are kept apart: each check takes the value it judges as an
argument, so a tampered value can be fed to it directly.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import json
import re
from typing import Any, Callable, Dict, List, Sequence, Tuple


class VerificationError(RuntimeError):
    """Named fail-closed verification error."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def require(cond: bool, code: str, detail: str) -> None:
    if not cond:
        raise VerificationError(code, detail)


def ceil_nat_q(x: Fraction) -> int:
    """Smallest natural number >= x (0 for x <= 0), as RatQ.ceilNat."""
    return max(0, -((-x.numerator) // x.denominator))


# =============================================================================
# Exact rational intervals
# =============================================================================

@dataclass(frozen=True)
class IntervalQ:
    lo: Fraction
    hi: Fraction

    def __post_init__(self) -> None:
        require(self.lo <= self.hi, "ERR_INVALID_INTERVAL_ORDER", f"lo={self.lo} > hi={self.hi}")

    @property
    def width(self) -> Fraction:
        return self.hi - self.lo

    def contains(self, x: Fraction) -> bool:
        return self.lo <= x <= self.hi


def iadd(a: IntervalQ, b: IntervalQ) -> IntervalQ:
    return IntervalQ(a.lo + b.lo, a.hi + b.hi)


def ineg(a: IntervalQ) -> IntervalQ:
    return IntervalQ(-a.hi, -a.lo)


def isub(a: IntervalQ, b: IntervalQ) -> IntervalQ:
    return iadd(a, ineg(b))


def imul(a: IntervalQ, b: IntervalQ) -> IntervalQ:
    corners = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
    return IntervalQ(min(corners), max(corners))


def iinv(a: IntervalQ) -> IntervalQ:
    require(a.lo > 0, "ERR_NONPOSITIVE_RECIPROCAL_INTERVAL", f"lo={a.lo} must be > 0")
    return IntervalQ(Fraction(1) / a.hi, Fraction(1) / a.lo)


def isq(a: IntervalQ) -> IntervalQ:
    lo2, hi2 = a.lo * a.lo, a.hi * a.hi
    if a.lo >= 0:
        return IntervalQ(lo2, hi2)
    if a.hi <= 0:
        return IntervalQ(hi2, lo2)
    return IntervalQ(Fraction(0), max(lo2, hi2))


def require_contains(iv: IntervalQ, x: Fraction, code: str) -> None:
    require(iv.lo <= x, code, f"{x} < lo={iv.lo}")
    require(x <= iv.hi, code, f"{x} > hi={iv.hi}")


# =============================================================================
# Towers, regularity and the Machin interval tower
# =============================================================================

def check_strictly_nested(ivs: Sequence[IntervalQ]) -> None:
    for k in range(len(ivs) - 1):
        require(ivs[k].lo < ivs[k + 1].lo, "ERR_NOT_STRICTLY_NESTED", f"lo at level {k}")
        require(ivs[k + 1].hi < ivs[k].hi, "ERR_NOT_STRICTLY_NESTED", f"hi at level {k}")


def check_width_rate(iv: IntervalQ, n: int) -> None:
    require(iv.width <= Fraction(1, n + 1), "ERR_WIDTH_RATE_EXCEEDED", f"width {iv.width} at n={n}")


def check_strict_bracket(lo_bound: Fraction, iv: IntervalQ, hi_bound: Fraction, code: str) -> None:
    require(lo_bound < iv.lo, code, f"lower bound {lo_bound} not below lo={iv.lo}")
    require(iv.hi < hi_bound, code, f"upper bound {hi_bound} not above hi={iv.hi}")


def check_regular(seq: Sequence[Fraction]) -> int:
    """Bishop regularity |x_m - x_n| <= 1/(m+1) + 1/(n+1) on every listed pair."""
    for m in range(len(seq)):
        for n in range(len(seq)):
            bound = Fraction(1, m + 1) + Fraction(1, n + 1)
            require(abs(seq[m] - seq[n]) <= bound, "ERR_NOT_REGULAR", f"m={m}, n={n}")
    return len(seq) * len(seq)


def regreal_add(x: Callable[[int], Fraction], y: Callable[[int], Fraction]) -> Callable[[int], Fraction]:
    """RegReal.add: approx n = x.approx (2n+1) + y.approx (2n+1)."""
    return lambda n: x(2 * n + 1) + y(2 * n + 1)


def regreal_neg(x: Callable[[int], Fraction]) -> Callable[[int], Fraction]:
    """RegReal.neg: approx n = -(x.approx n)."""
    return lambda n: -x(n)


def arctan_sum(x: Fraction, m: int) -> Fraction:
    acc = Fraction(0)
    for j in range(m):
        term = x ** (2 * j + 1) / (2 * j + 1)
        acc = acc + term if j % 2 == 0 else acc - term
    return acc


def pi_machin_interval(k: int) -> IntervalQ:
    """piMachinInterval k = 16 * arctanInterval(1/5, k) - 4 * arctanInterval(1/239, k)."""
    a5 = IntervalQ(arctan_sum(Fraction(1, 5), 2 * k), arctan_sum(Fraction(1, 5), 2 * k + 1))
    a239 = IntervalQ(arctan_sum(Fraction(1, 239), 2 * k), arctan_sum(Fraction(1, 239), 2 * k + 1))
    return isub(IntervalQ(16 * a5.lo, 16 * a5.hi), IntervalQ(4 * a239.lo, 4 * a239.hi))


def pi_machin_tower(n: int) -> IntervalQ:
    """piMachinTower.iv n = piMachinInterval (n + 1)."""
    return pi_machin_interval(n + 1)


# =============================================================================
# Maclaurin sine and the Steklov coupling enclosure
# =============================================================================

def sin_term(x: Fraction, j: int) -> Fraction:
    """sinTerm x j = x^(2j+1)/(2j+1)!, by the exact term ratio x^2/((2j+2)(2j+3))."""
    t = x
    for i in range(j):
        t = t * (x * x) / ((2 * i + 2) * (2 * i + 3))
    return t


def sin_partial(x: Fraction, n: int) -> Fraction:
    """sinPartial x n = sum_{j<n} (-1)^j sinTerm x j."""
    acc = Fraction(0)
    for j in range(n):
        acc = acc + sin_term(x, j) if j % 2 == 0 else acc - sin_term(x, j)
    return acc


def check_sin_bracket(x: Fraction, s: Fraction) -> None:
    """sinPartial_bracket: x - x^3/6 <= S_(n+2)(x) <= x - x^3/6 + x^5/120 for 0 <= x, x^2 <= 1."""
    require(0 <= x, "ERR_SIN_X_NEGATIVE", f"x={x}")
    require(x * x <= 1, "ERR_SIN_X_SQ_GT_1", f"x={x}")
    lo = x - sin_term(x, 1)
    require(lo <= s, "ERR_SIN_BELOW_BRACKET", f"s={s} < {lo}")
    require(s <= lo + sin_term(x, 2), "ERR_SIN_ABOVE_BRACKET", f"s={s} above bracket")


def check_steklov_sandwich(t: Fraction, s: Fraction) -> Tuple[Fraction, Fraction, Fraction]:
    """steklov_defect_ratio_sandwich hypotheses; returns (1 + t/3, t/s, 1 + t/(3 - t))."""
    require(0 < t, "ERR_STEKLOV_T_NONPOS", f"t={t}")
    require(t < 3, "ERR_STEKLOV_T_GE_3", f"t={t}")
    require(s > 0, "ERR_STEKLOV_S_NONPOS", f"s={s}")
    s_lo = t * (1 - t / 3)
    s_hi = t * (1 - t / 3 + Fraction(2, 45) * t * t)
    require(s_lo <= s, "ERR_STEKLOV_S_BELOW_BRACKET", f"s={s} < {s_lo}")
    require(s <= s_hi, "ERR_STEKLOV_S_ABOVE_BRACKET", f"s={s} > {s_hi}")
    return (1 + t / 3, t / s, 1 + t / (3 - t))


def riesz_limit_interval(d: int, pi_iv: IntervalQ) -> IntervalQ:
    """rieszLimitInterval: [2/(pi_hi^2 d^2), 2/(pi_lo^2 d^2)]."""
    require(d >= 1, "ERR_STEKLOV_D_LT_1", f"d={d}")
    require(pi_iv.lo > 0, "ERR_PI_INTERVAL_NONPOS", f"lo={pi_iv.lo}")
    return IntervalQ(Fraction(2) / (pi_iv.hi ** 2 * d * d), Fraction(2) / (pi_iv.lo ** 2 * d * d))


def steklov_coupling_interval(d: int, N: int, pi_iv: IntervalQ) -> IntervalQ:
    """steklovCouplingInterval: Riesz interval times [1 + t_lo/3, 1 + t_hi/(3 - t_hi)]."""
    require(N >= 4 * d, "ERR_STEKLOV_N_LT_4D", f"N={N}, d={d}")
    r_iv = riesz_limit_interval(d, pi_iv)
    t_lo = (pi_iv.lo * Fraction(d, N)) ** 2
    t_hi = (pi_iv.hi * Fraction(d, N)) ** 2
    return IntervalQ(r_iv.lo * (1 + t_lo / 3), r_iv.hi * (1 + t_hi / (3 - t_hi)))


def steklov_coupling_at(d: int, N: int, p: Fraction, n: int) -> Fraction:
    """steklovCouplingAt d N p n = 2 / (N^2 * S_n(p d / N)^2)."""
    s = sin_partial(p * Fraction(d, N), n)
    require(s > 0, "ERR_STEKLOV_SIN_NONPOS", f"S_n={s}")
    return Fraction(2) / (N * N * s * s)


def check_coupling_enclosed(enclosure: IntervalQ, pi_iv: IntervalQ, p: Fraction, g: Fraction) -> None:
    """steklovCouplingAt_mem: for p in the Machin interval, the coupling lies in the enclosure."""
    require(pi_iv.contains(p), "ERR_PI_CANDIDATE_OUTSIDE", f"p={p}")
    require_contains(enclosure, g, "ERR_STEKLOV_COUPLING_OUTSIDE_ENCLOSURE")


def steklov_modulus(d: int, eps: Fraction) -> int:
    """steklovModulus d eps = max(4d, ceil(4/eps) + 1)."""
    require(d >= 1, "ERR_STEKLOV_D_LT_1", f"d={d}")
    require(eps > 0, "ERR_EPS_NONPOS", f"eps={eps}")
    return max(4 * d, ceil_nat_q(Fraction(4) / eps) + 1)


def check_eps_close(value: Fraction, target: Fraction, eps: Fraction, code: str) -> None:
    require(eps > 0, "ERR_EPS_NONPOS", f"eps={eps}")
    require(abs(value - target) <= eps, code, f"|{value} - {target}| > {eps}")


# =============================================================================
# Bruhat-Tits Schur recurrence
# =============================================================================

def schur_res(p: int, rho: Fraction, L: int) -> Fraction:
    """schurRes: R_0 = 0, R_(L+1) = 1 + (rho/p) R_L."""
    acc = Fraction(0)
    for _ in range(L):
        acc = 1 + (rho / p) * acc
    return acc


def bruhat_tits_modulus(p: int, rho: Fraction, eps: Fraction) -> int:
    """bruhatModulus = max(1, ceil(p rho / (eps (p - rho)^2))) in the subcritical regime."""
    require(p >= 2, "ERR_BRUHAT_P_LT_2", f"p={p}")
    require(0 <= rho, "ERR_BRUHAT_RHO_NEG", f"rho={rho}")
    require(rho < p, "ERR_BRUHAT_CRITICAL_PINCH", f"rho={rho} >= p={p}")
    require(eps > 0, "ERR_EPS_NONPOS", f"eps={eps}")
    return max(1, ceil_nat_q(p * rho / (eps * (p - rho) ** 2)))


def check_schur_cleared(p: int, rho: Fraction, L: int, r_l: Fraction) -> None:
    """schurRes_cleared_closed_form: (p - rho) R_L = p (1 - (rho/p)^L)."""
    require((p - rho) * r_l == p * (1 - (rho / p) ** L), "ERR_BRUHAT_CLEARED_ID", f"L={L}")


def check_pinch_lower(p: int, rho: Fraction, L: int, r_l: Fraction) -> None:
    """bruhat_tits_critical_lower: R_L >= L whenever rho >= p."""
    require(rho >= p, "ERR_BRUHAT_NOT_PINCH", f"rho={rho} < p={p}")
    require(r_l >= L, "ERR_BRUHAT_PINCH_LOWER", f"R_L={r_l} < L={L}")


# =============================================================================
# Bridge oracles
# =============================================================================

def check_no_rational_root(b: int, c: int, x: Fraction) -> None:
    """quadEval b c x = x^2 - b x - c is nonzero at the rational x."""
    require(x * x - b * x - c != 0, "ERR_QUADRATIC_RATIONAL_ROOT", f"x={x} is a root")


def plucker_terms(w: Sequence[Fraction]) -> Tuple[Fraction, Fraction]:
    """Returns (g00 g11 - |<w0,w1>|^2, |det|^2) for 8 coordinates (a0 b0 c0 d0 a1 b1 c1 d1)."""
    a0, b0, c0, d0, a1, b1, c1, d1 = w
    g00 = a0 * a0 + b0 * b0 + c0 * c0 + d0 * d0
    g11 = a1 * a1 + b1 * b1 + c1 * c1 + d1 * d1
    re_ip = (a0 * a1 + b0 * b1) + (c0 * c1 + d0 * d1)
    im_ip = (a0 * b1 - b0 * a1) + (c0 * d1 - d0 * c1)
    det_re = (a0 * c1 - b0 * d1) - (c0 * a1 - d0 * b1)
    det_im = (a0 * d1 + b0 * c1) - (c0 * b1 + d0 * a1)
    return (g00 * g11 - (re_ip * re_ip + im_ip * im_ip), det_re * det_re + det_im * det_im)


def check_plucker_identity(lhs: Fraction, rhs: Fraction) -> None:
    """kahler_lagrange_plucker_sos_2d / kahlerPluckerDefect_zero: lhs - rhs = 0."""
    require(lhs == rhs, "ERR_PLUCKER_SOS_MISMATCH", f"{lhs} != {rhs}")


def chain_apply(P: Sequence[Sequence[Fraction]], f: Sequence[Fraction]) -> List[Fraction]:
    """chainApply: (P f) i = sum_j P i j * f j."""
    return [sum((P[i][j] * f[j] for j in range(4)), Fraction(0)) for i in range(4)]


def block_lift(st: Tuple[Fraction, Fraction]) -> List[Fraction]:
    return [st[0], st[0], st[1], st[1]]


def lump_step(r: Fraction, s: Fraction, st: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
    return ((1 - r) * st[0] + r * st[1], s * st[0] + (1 - s) * st[1])


def check_lumpable_rows(P: Sequence[Sequence[Fraction]], r: Fraction, s: Fraction) -> None:
    """IsLumpable2 for the partition {0,1} | {2,3}, plus nonnegative entries."""
    for i in range(4):
        for j in range(4):
            require(P[i][j] >= 0, "ERR_LUMP_NEGATIVE_ENTRY", f"P[{i}][{j}]={P[i][j]}")
    for i in (0, 1):
        require(P[i][0] + P[i][1] == 1 - r, "ERR_LUMP_ROW_A_STAY", f"row {i}")
        require(P[i][2] + P[i][3] == r, "ERR_LUMP_ROW_A_EXIT", f"row {i}")
    for i in (2, 3):
        require(P[i][0] + P[i][1] == s, "ERR_LUMP_ROW_B_EXIT", f"row {i}")
        require(P[i][2] + P[i][3] == 1 - s, "ERR_LUMP_ROW_B_STAY", f"row {i}")


def check_lift_matches_quotient(lifted: Sequence[Fraction], st: Tuple[Fraction, Fraction]) -> None:
    """two_block_markov_lumpability_exact at one k: lifted evolution = lift of quotient."""
    require(list(lifted) == block_lift(st), "ERR_LUMP_EVOLUTION_DRIFT", f"{list(lifted)} vs {st}")


def check_d4_moments(roots: Sequence[Sequence[int]]) -> None:
    """d4_fourth_moment_isotropic: 24 roots and sum x_i^4 = 3 sum x_i^2 x_j^2 for i != j."""
    require(len(roots) == 24, "ERR_D4_ROOT_COUNT", f"{len(roots)} roots")
    for i in range(4):
        m4 = sum(r[i] ** 4 for r in roots)
        for j in range(4):
            if j != i:
                m22 = sum(r[i] ** 2 * r[j] ** 2 for r in roots)
                require(m4 == 3 * m22, "ERR_D4_ANISOTROPIC", f"i={i}, j={j}")


def krein_boost(lam: Fraction, v: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
    return (lam * v[0], v[1] / lam)


def check_krein_invariant(v0: Tuple[Fraction, Fraction], vn: Tuple[Fraction, Fraction]) -> None:
    """kreinForm_boostIter: the form x * y is constant along the boost orbit."""
    require(vn[0] * vn[1] == v0[0] * v0[1], "ERR_KREIN_FORM_DRIFT", f"{vn} vs {v0}")


# =============================================================================
# Axiom tiers and manifests
# =============================================================================

TIER0_ALLOWED_AXIOMS = frozenset({"propext", "Quot.sound"})
TIER1_ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
TIER1_REQUIRED_FORBIDDEN = frozenset({"sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler"})
TIER1_SCHEMA = "continuum_core.lean_tier_manifest.v1"


def classify_axiom_profile(axioms: Sequence[str]) -> str:
    tier = "Tier0_PureConstructive"
    for ax in axioms:
        if ax in TIER0_ALLOWED_AXIOMS:
            continue
        if ax == "Classical.choice":
            tier = "Tier1_Classical"
        else:
            return "Rejected_Unsound"
    return tier


def enforce_axiom_tier(axioms: Sequence[str], claimed_tier: str) -> str:
    actual = classify_axiom_profile(axioms)
    require(actual != "Rejected_Unsound", "ERR_UNSOUND_AXIOM", f"axioms={list(axioms)}")
    if claimed_tier == "Tier0_PureConstructive":
        require(actual == "Tier0_PureConstructive", "ERR_TIER_CONFLATION", f"actual={actual}")
    else:
        require(claimed_tier == "Tier1_Classical", "ERR_UNKNOWN_CLAIMED_TIER", f"{claimed_tier!r}")
    return actual


def audit_tier0_lake_manifest(data: Any) -> None:
    require(isinstance(data, dict), "ERR_TIER0_MANIFEST_NOT_DICT", "manifest must be a JSON object")
    require("packages" in data, "ERR_TIER0_MANIFEST_NO_PACKAGES", "missing packages field")
    pkgs = data["packages"]
    require(isinstance(pkgs, list), "ERR_TIER0_MANIFEST_BAD_PACKAGES", "packages must be a list")
    require(len(pkgs) == 0, "ERR_TIER0_NONEMPTY_PACKAGES", f"{len(pkgs)} packages")


def audit_tier0_lakefile(text: str) -> None:
    require("[[require]]" not in text, "ERR_TIER0_LAKEFILE_REQUIRES", "core lakefile must have no requires")


_REV_RE = re.compile(r'^\s*rev\s*=\s*"([^"]*)"\s*$', re.M)
_SHA40_RE = re.compile(r"[0-9a-f]{40}")


def audit_tier1_lakefile_spec(text: str) -> List[str]:
    """Every git dependency revision is an exact 40-hex commit."""
    revs = _REV_RE.findall(text)
    require(len(revs) > 0, "ERR_TIER1_NO_REV", "no rev entries")
    for rev in revs:
        require(_SHA40_RE.fullmatch(rev) is not None, "ERR_TIER1_UNPINNED_REV", f"rev={rev!r}")
    return revs


def audit_tier1_manifest(data: Any, expected_toolchain: str, spec_revs: Sequence[str]) -> None:
    require(isinstance(data, dict), "ERR_TIER1_NOT_DICT", "manifest must be a JSON object")
    require(data.get("schema") == TIER1_SCHEMA, "ERR_TIER1_SCHEMA", "bad schema")
    require(data.get("tier") == "Tier1_Classical", "ERR_TIER1_TIER", "bad tier")
    require(data.get("toolchain") == expected_toolchain, "ERR_TIER1_TOOLCHAIN", "toolchain mismatch")
    require(set(data.get("allowed_axioms", [])) == TIER1_ALLOWED_AXIOMS, "ERR_TIER1_ALLOWED_AXIOMS", "mismatch")
    require(
        TIER1_REQUIRED_FORBIDDEN.issubset(set(data.get("forbidden_axioms", []))),
        "ERR_TIER1_FORBIDDEN_AXIOMS",
        "forbidden_axioms incomplete",
    )
    require(data.get("tier0_local_deps") == ["../core"], "ERR_TIER1_LOCAL_DEPS", "bad tier0_local_deps")
    policy = data.get("one_way_import_policy", {})
    require(policy.get("tier1_imports_tier0") is True, "ERR_TIER1_POLICY_T1_T0", "must be true")
    require(policy.get("tier0_imports_tier1") is False, "ERR_TIER1_POLICY_T0_T1", "must be false")
    require(policy.get("tier0_packages_must_be_empty") is True, "ERR_TIER1_POLICY_EMPTY_PKGS", "must be true")
    pins = data.get("pinned_revisions", {})
    require(isinstance(pins, dict) and len(pins) > 0, "ERR_TIER1_NO_PINS", "pinned_revisions missing")
    require(sorted(pins.values()) == sorted(spec_revs), "ERR_TIER1_PIN_MISMATCH", "manifest pins != lakefile revs")
    att = data.get("clean_room_attestation", {})
    require(att.get("zero_vendored_third_party_code") is True, "ERR_TIER1_CLEAN_ROOM_VENDORED", "attestation false")
    require(att.get("zero_noncommercial_inputs") is True, "ERR_TIER1_CLEAN_ROOM_NC", "attestation false")
    require(att.get("license") == "Apache-2.0", "ERR_TIER1_LICENSE", "license must be Apache-2.0")
    bridges = data.get("flagship_bridges", [])
    require(isinstance(bridges, list), "ERR_TIER1_BRIDGES_TYPE", "flagship_bridges must be a list")
    require(len(bridges) == 8, "ERR_TIER1_BRIDGES_COUNT", f"{len(bridges)} bridges")


# =============================================================================
# Text hygiene
# =============================================================================

HOME_MARKERS = ("/" + "home" + "/", "/" + "Users" + "/")
SPDX_LINE = "SPDX-License-Identifier: Apache-2.0"


def audit_no_home_paths(rel_name: str, text: str) -> None:
    for marker in HOME_MARKERS:
        require(marker not in text, "ERR_RAW_HOME_PATH", f"{rel_name}: raw home path")


def audit_spdx_header(rel_name: str, text: str) -> None:
    head = "\n".join(text.splitlines()[:5])
    require(SPDX_LINE in head, "ERR_MISSING_SPDX", f"{rel_name}: no SPDX header in first 5 lines")


# =============================================================================
# Lean source scanning
# =============================================================================

_CHAR_LIT_RE = re.compile(r"'(?:\\x[0-9a-fA-F]{2}|\\u[0-9a-fA-F]{4}|\\.|[^\\'\n])'")


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'!?"


def _blank(segment: str) -> str:
    return "".join("\n" if ch == "\n" else " " for ch in segment)


def strip_lean_comments(text: str) -> str:
    """Blank out comments (nested block and line), string and char literals.

    Newlines and columns are preserved, so line-anchored patterns still apply.
    """
    out: List[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        two = text[i:i + 2]
        if depth > 0:
            if two == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif two == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append(_blank(text[i]))
                i += 1
            continue
        if two == "/-":
            depth = 1
            out.append("  ")
            i += 2
            continue
        if two == "--":
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
            continue
        ch = text[i]
        if ch == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            require(j < n, "ERR_LEAN_UNTERMINATED_STRING", f"string at offset {i}")
            out.append(_blank(text[i:j + 1]))
            i = j + 1
            continue
        m = _CHAR_LIT_RE.match(text, i) if ch == "'" and (i == 0 or not _is_ident_char(text[i - 1])) else None
        if m is not None:
            out.append(_blank(m.group(0)))
            i = m.end()
            continue
        out.append(ch)
        i += 1
    require(depth == 0, "ERR_LEAN_UNTERMINATED_COMMENT", f"unclosed block comment depth {depth}")
    return "".join(out)


_FORBIDDEN_LEAN_WORDS = (
    "sorry", "admit", "native_decide", "by_cases", "axiom", "unsafe", "partial", "opaque",
    "noncomputable", "implemented_by", "extern", "csimp", "set_option", "Classical",
    "ofReduceBool", "ofReduceNat", "trustCompiler", "skipKernelTC", "macro", "macro_rules",
    "elab", "elab_rules", "syntax", "notation", "infix", "infixl", "infixr", "prefix",
    "postfix", "initialize", "builtin_initialize", "run_cmd", "run_elab", "run_meta",
)
_FORBIDDEN_LEAN_RE = re.compile(
    r"(?<![\w'])(?:" + "|".join(_FORBIDDEN_LEAN_WORDS) + r")(?![\w'])"
    r"|#(?:eval|exit|reduce|check_failure)\b"
)
_IMPORT_RE = re.compile(r"^import\s+(.+?)\s*$", re.M)


def extract_lean_imports(stripped: str) -> List[str]:
    mods: List[str] = []
    for line in _IMPORT_RE.findall(stripped):
        mods.extend(line.split())
    return mods


def audit_tier0_lean_source(rel_name: str, text: str) -> str:
    """Static scan of one core Lean file; returns the comment-stripped text."""
    audit_no_home_paths(rel_name, text)
    stripped = strip_lean_comments(text)
    for mod in extract_lean_imports(stripped):
        require(
            mod == "ContinuumCore" or mod.startswith("ContinuumCore."),
            "ERR_TIER0_IMPORTS_TIER1_LEAK",
            f"{rel_name}: import {mod}",
        )
    m = _FORBIDDEN_LEAN_RE.search(stripped)
    require(m is None, "ERR_TIER0_LEAN_ESCAPE", f"{rel_name}: forbidden token")
    return stripped


def lean_module_name(rel_path: str) -> str:
    """'ContinuumCore/RatQ.lean' -> 'ContinuumCore.RatQ'."""
    require(rel_path.endswith(".lean"), "ERR_LEAN_BAD_MODULE_PATH", rel_path)
    return rel_path[: -len(".lean")].replace("/", ".")


_MODEL_NAMES_RE = re.compile(r"def coreModuleNames : List String :=\s*")
_MODEL_TABLE_RE = re.compile(r"def coreImportTable : List \(List Nat\) :=\s*")


def parse_core_import_model(bridge_text: str) -> Dict[str, List[str]]:
    """Read `coreModuleNames` and `coreImportTable` from the Lean import-graph model."""
    m_names = _MODEL_NAMES_RE.search(bridge_text)
    m_table = _MODEL_TABLE_RE.search(bridge_text)
    require(m_names is not None, "ERR_IMPORT_MODEL_MISSING", "coreModuleNames not found")
    require(m_table is not None, "ERR_IMPORT_MODEL_MISSING", "coreImportTable not found")
    decoder = json.JSONDecoder()
    try:
        names, _ = decoder.raw_decode(bridge_text, m_names.end())
        table, _ = decoder.raw_decode(bridge_text, m_table.end())
    except json.JSONDecodeError as exc:
        raise VerificationError("ERR_IMPORT_MODEL_MISSING", f"malformed import model: {exc.msg}") from None
    require(
        isinstance(names, list) and isinstance(table, list) and len(names) == len(table),
        "ERR_IMPORT_MODEL_SHAPE",
        f"{type(names).__name__}/{type(table).__name__}",
    )
    return {names[i]: sorted(names[j] for j in table[i]) for i in range(len(names))}


def check_import_graph(actual: Dict[str, List[str]], model: Dict[str, List[str]]) -> None:
    """The real import lines of every core module equal the Lean model exactly."""
    require(sorted(actual) == sorted(model), "ERR_IMPORT_MODEL_MODULES", f"{sorted(actual)} vs {sorted(model)}")
    for mod in sorted(actual):
        require(sorted(actual[mod]) == model[mod], "ERR_IMPORT_MODEL_EDGES", f"{mod}: {sorted(actual[mod])}")


_NS_OPEN_RE = re.compile(r"^(namespace|section)\b[ \t]*(\S*)[ \t]*$")
_NS_END_RE = re.compile(r"^end\b[ \t]*(\S*)[ \t]*$")
_DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?P<mods>(?:(?:private|protected)\s+)*)"
    r"(?P<kind>theorem|def|abbrev)\s+(?P<name>[^\s:({\[⦃]+)"
)
_INDENTED_DECL_RE = re.compile(r"^\s+(?:@\[[^\]]*\]\s*)*(?:(?:private|protected)\s+)*(?:theorem|def|abbrev)\s")


def extract_public_decls(rel_name: str, stripped: str) -> List[str]:
    """Fully qualified names of all public theorem/def/abbrev declarations.

    Declarations must start at column 0, so none can hide from the audit list.
    """
    stack: List[Tuple[str, str]] = []
    names: List[str] = []
    for lineno, line in enumerate(stripped.splitlines(), 1):
        require(_INDENTED_DECL_RE.match(line) is None, "ERR_LEAN_INDENTED_DECL", f"{rel_name}:{lineno}")
        m_open = _NS_OPEN_RE.match(line)
        m_end = _NS_END_RE.match(line)
        m_decl = _DECL_RE.match(line)
        if m_open is not None:
            stack.append((m_open.group(1), m_open.group(2)))
        elif m_end is not None:
            require(len(stack) > 0, "ERR_LEAN_NAMESPACE_UNDERFLOW", f"{rel_name}:{lineno}")
            require(stack[-1][1] == m_end.group(1), "ERR_LEAN_NAMESPACE_MISMATCH", f"{rel_name}:{lineno}")
            stack.pop()
        elif m_decl is not None and "private" not in m_decl.group("mods").split():
            prefix = ".".join(ns for kind, ns in stack if kind == "namespace" and ns)
            names.append(f"{prefix}.{m_decl.group('name')}" if prefix else m_decl.group("name"))
    require(len(stack) == 0, "ERR_LEAN_NAMESPACE_UNCLOSED", f"{rel_name}: {stack}")
    return names


_PRINT_AXIOMS_RE = re.compile(r"#print axioms (\S+)")


def audit_verify_axioms_source(text: str, core_modules: Sequence[str], expected: Sequence[str]) -> List[str]:
    """VerifyAxioms.lean holds only core imports and one `#print axioms` per public decl."""
    audit_no_home_paths("VerifyAxioms.lean", text)
    stripped = strip_lean_comments(text)
    names: List[str] = []
    for line in stripped.splitlines():
        body = line.strip()
        if body == "":
            continue
        if body.startswith("import "):
            for mod in body.split()[1:]:
                require(mod in core_modules, "ERR_VERIFY_AXIOMS_BAD_IMPORT", mod)
            continue
        m = _PRINT_AXIOMS_RE.fullmatch(body)
        require(m is not None, "ERR_VERIFY_AXIOMS_UNEXPECTED_COMMAND", body)
        names.append(m.group(1))
    require(len(names) == len(set(names)), "ERR_VERIFY_AXIOMS_DUPLICATE", "duplicate #print axioms")
    missing = sorted(set(expected) - set(names))
    extra = sorted(set(names) - set(expected))
    require(len(missing) == 0, "ERR_VERIFY_AXIOMS_MISSING_DECL", f"{missing[:5]}")
    require(len(extra) == 0, "ERR_VERIFY_AXIOMS_UNKNOWN_DECL", f"{extra[:5]}")
    return names


def audit_lake_build_result(returncode: int, stdout: str, stderr: str) -> None:
    require(returncode == 0, "ERR_LAKE_BUILD_FAILED", f"rc={returncode}")
    combined = (stdout + "\n" + stderr).lower()
    require("warning" not in combined, "ERR_LAKE_BUILD_WARNINGS", "warnings detected")
    require("build completed successfully" in combined, "ERR_LAKE_BUILD_NO_SUCCESS", "no success line")


_AX_NONE_RE = re.compile(r"'([^']+)' does not depend on any axioms")
_AX_DEPS_RE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")


def audit_verify_axioms_stdout(stdout: str, expected: Sequence[str], claimed_tier: str) -> Tuple[int, Tuple[str, ...]]:
    """Parse live `#print axioms` output; the printed names must equal `expected` exactly."""
    seen: List[str] = []
    axioms_seen: set[str] = set()
    for line in stdout.splitlines():
        if line.strip() == "":
            continue
        m_none = _AX_NONE_RE.fullmatch(line)
        m_deps = _AX_DEPS_RE.fullmatch(line)
        if m_none is not None:
            seen.append(m_none.group(1))
            continue
        require(m_deps is not None, "ERR_AXIOM_LINE_UNPARSEABLE", line)
        axs = [a.strip() for a in m_deps.group(2).split(",")]
        require(all(axs), "ERR_AXIOM_LINE_EMPTY_ENTRY", line)
        enforce_axiom_tier(axs, claimed_tier)
        axioms_seen.update(axs)
        seen.append(m_deps.group(1))
    require(len(seen) == len(set(seen)), "ERR_AXIOM_OUTPUT_DUPLICATE", "duplicate names in output")
    require(sorted(seen) == sorted(expected), "ERR_AXIOM_OUTPUT_NAME_MISMATCH", f"{len(seen)} printed")
    return (len(seen), tuple(sorted(axioms_seen)))
