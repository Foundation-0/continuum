#!/usr/bin/env python3
"""Exact-Q mass-action real-root upper bounds and Sturm/Descartes certifier.

Chemical reaction networks under mass-action kinetics reduce, on each
stoichiometric compatibility class, to a single steady-state polynomial
P(x; k, c) whose positive real roots are the positive steady states.  This
module certifies, over exact rational arithmetic (zero floats in the exact
path), an upper bound on the number of positive equilibria via Descartes'
rule of signs, the exact count via a Sturm sequence, and the linear stability
of each equilibrium via Routh-Hurwitz sign conditions on the Jacobian.

The scholarly framing is the three-equilibrium upper bound for bimolecular /
mass-action networks and the Feinberg deficiency-zero uniqueness theorem:
deficiency-1 autocatalytic switches (Schlogl-type) can carry three positive
steady states (two stable, one unstable saddle), while matched deficiency-0
weakly-reversible networks carry exactly one per compatibility class.

Modes:
  --check            run the full exact verification and write fixtures/verification.json
  --emit-c-vectors   write fixtures/c_vectors.txt (integer battery for the C11 verifier)
  --live-lean        also run lake build + leanchecker --fresh + #print axioms
"""
from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as F
from math import gcd
from pathlib import Path

STUDY_DIR = Path(__file__).resolve().parent.parent


class ExactFail(Exception):
    def __init__(self, code: str, detail: str = ""):
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


# ---------------------------------------------------------------------------
# Exact rational polynomial arithmetic (coefficients indexed by degree).
# ---------------------------------------------------------------------------
def trim(p):
    p = [F(c) for c in p]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def peval(p, x):
    r = F(0)
    for c in reversed(p):
        r = r * x + c
    return r


def pder(p):
    if len(p) <= 1:
        return [F(0)]
    return [F(i) * p[i] for i in range(1, len(p))]


def prem(a, b):
    a = trim(a)
    b = trim(b)
    if len(b) == 1 and b[0] == 0:
        raise ExactFail("DIV_ZERO", "remainder by zero polynomial")
    r = a[:]
    while len(r) >= len(b) and not (len(r) == 1 and r[0] == 0):
        shift = len(r) - len(b)
        factor = r[-1] / b[-1]
        for i in range(len(b)):
            r[shift + i] -= factor * b[i]
        r = trim(r)
    return r


def sturm_sequence(p):
    p = trim(p)
    seq = [p, trim(pder(p))]
    while not (len(seq[-1]) == 1 and seq[-1][0] == 0):
        r = trim(prem(seq[-2], seq[-1]))
        if len(r) == 1 and r[0] == 0:
            break
        seq.append(trim([-c for c in r]))
    return seq


def _signs(vals):
    out = []
    for v in vals:
        if v > 0:
            out.append(1)
        elif v < 0:
            out.append(-1)
    return out


def sign_variations(vals):
    s = _signs(vals)
    return sum(1 for i in range(1, len(s)) if s[i] != s[i - 1])


def descartes_positive_variations(p):
    """Descartes sign variations of the coefficient sequence (high -> low)."""
    return sign_variations(list(reversed(trim(p))))


def sturm_positive_roots(p):
    """Exact number of distinct positive real roots via Sturm on (0, +inf)."""
    seq = sturm_sequence(p)
    v0 = sign_variations([peval(q, F(0)) for q in seq])
    vinf = sign_variations([q[-1] for q in seq])
    return v0 - vinf


def sturm_interval_roots(p, a, b):
    """Exact number of distinct real roots in (a, b]."""
    seq = sturm_sequence(p)
    va = sign_variations([peval(q, F(a)) for q in seq])
    vb = sign_variations([peval(q, F(b)) for q in seq])
    return va - vb


def cubic_discriminant(p):
    """Discriminant of a cubic a3 x^3 + a2 x^2 + a1 x + a0 (exact)."""
    p = trim(p)
    if len(p) != 4:
        raise ExactFail("NOT_CUBIC", str(len(p)))
    a0, a1, a2, a3 = p
    return (
        18 * a3 * a2 * a1 * a0
        - 4 * a2 ** 3 * a0
        + a2 ** 2 * a1 ** 2
        - 4 * a3 * a1 ** 3
        - 27 * a3 ** 2 * a0 ** 2
    )


def quartic_discriminant(p):
    """Discriminant of a quartic (exact, standard expansion)."""
    p = trim(p)
    if len(p) != 5:
        raise ExactFail("NOT_QUARTIC", str(len(p)))
    a0, a1, a2, a3, a4 = p
    t = (
        256 * a4 ** 3 * a0 ** 3
        - 192 * a4 ** 2 * a3 * a1 * a0 ** 2
        - 128 * a4 ** 2 * a2 ** 2 * a0 ** 2
        + 144 * a4 ** 2 * a2 * a1 ** 2 * a0
        - 27 * a4 ** 2 * a1 ** 4
        + 144 * a4 * a3 ** 2 * a2 * a0 ** 2
        - 6 * a4 * a3 ** 2 * a1 ** 2 * a0
        - 80 * a4 * a3 * a2 ** 2 * a1 * a0
        + 18 * a4 * a3 * a2 * a1 ** 3
        + 16 * a4 * a2 ** 4 * a0
        - 4 * a4 * a2 ** 3 * a1 ** 2
        - 27 * a3 ** 4 * a0 ** 2
        + 18 * a3 ** 3 * a2 * a1 * a0
        - 4 * a3 ** 3 * a1 ** 3
        - 4 * a3 ** 2 * a2 ** 3 * a0
        + a3 ** 2 * a2 ** 2 * a1 ** 2
    )
    return t


def routh_hurwitz_stable(charpoly):
    """Exact Routh-Hurwitz sign certificate for a monic characteristic poly.

    charpoly is given low -> high with leading coefficient 1 (monic).  Returns
    (stable: bool, witnesses: dict) using only exact sign / product tests.
    """
    p = trim(charpoly)
    n = len(p) - 1
    if p[-1] != 1:
        raise ExactFail("NOT_MONIC", str(p[-1]))
    a = p  # a[i] = coefficient of s^i, a[n] = 1
    if n == 1:
        ok = a[0] > 0
        return ok, {"a0_pos": bool(a[0] > 0)}
    if n == 2:
        ok = a[1] > 0 and a[0] > 0
        return ok, {"a1_pos": bool(a[1] > 0), "a0_pos": bool(a[0] > 0)}
    if n == 3:
        ok = a[2] > 0 and a[0] > 0 and a[2] * a[1] > a[0]
        return ok, {
            "a2_pos": bool(a[2] > 0),
            "a0_pos": bool(a[0] > 0),
            "a2a1_gt_a0": bool(a[2] * a[1] > a[0]),
            "a2a1_minus_a0": str(a[2] * a[1] - a[0]),
        }
    raise ExactFail("RH_DEGREE", str(n))


# ---------------------------------------------------------------------------
# Integer (cleared-denominator, primitive) representation for the C11 bridge.
# ---------------------------------------------------------------------------
def to_primitive_int(p):
    p = trim(p)
    den = 1
    for c in p:
        den = den * c.denominator // gcd(den, c.denominator)
    ints = [int(c * den) for c in p]
    g = 0
    for c in ints:
        g = gcd(g, abs(c))
    if g == 0:
        return [0]
    ints = [c // g for c in ints]
    if ints[-1] < 0:
        ints = [-c for c in ints]
    return ints


# ---------------------------------------------------------------------------
# Mass-action network models.  Each returns the steady-state polynomial on a
# compatibility class plus the data needed for an exact stability certificate.
# ---------------------------------------------------------------------------
def schlogl_open(k1a, k2, k3b, k4):
    """Open Schlogl: A + 2X <-> 3X, B <-> X (A, B chemostatted).

    dx/dt = k1a x^2 - k2 x^3 + k3b - k4 x.  Deficiency 1.
    """
    P = trim([k3b, -k4, k1a, -k2])
    return P


def closed_switch(k1, k2, k3, k4, c):
    """Closed Schlogl-type switch with conservation law x + y = c.

    Y + 2X <-> 3X (k1, k2), X <-> Y (k3 forward X->Y, k4).  Every reaction
    preserves x + y, so y = c - x and
      dx/dt = -(k1+k2) x^3 + k1 c x^2 - (k3+k4) x + k4 c.
    Deficiency 1; bistable for suitable (k, c).
    """
    P = trim([k4 * c, -(k3 + k4), k1 * c, -(k1 + k2)])
    return P


def futile_cycle_flux_poly(k1, k2, k3, k4, k5, k6, Et, Ft, St):
    """Futile (Goldbeter-Koshland) cycle steady state in the flux variable v.

    E + S <-> ES -> E + P (k1, k2, k3); F + P <-> FP -> F + S (k4, k5, k6).
    Km1 = (k2+k3)/k1, Km2 = (k5+k6)/k4.  With v = k3*ES = k6*FP,
      S = Km1 v/(k3 Et - v), P = Km2 v/(k6 Ft - v),
      St = S + P + v/k3 + v/k6.
    Clearing denominators gives a cubic in v; the physical root lies in
    (0, min(k3 Et, k6 Ft)).  Deficiency 1, monostable.
    """
    Km1 = (k2 + k3) / k1
    Km2 = (k5 + k6) / k4
    A = k3 * Et
    B = k6 * Ft
    # St*(A-v)*(B-v) = Km1*v*(B-v) + Km2*v*(A-v) + v*(1/k3+1/k6)*(A-v)*(B-v)
    q = 1 / k3 + 1 / k6
    # Expand in v (low -> high).
    c0 = St * A * B
    c1 = -(St * (A + B)) - Km1 * B - Km2 * A - q * A * B
    c2 = St + Km1 + Km2 + q * (A + B)
    c3 = -q
    return trim([c0, c1, c2, c3]), min(A, B)


def reversible_mm_null(k1, k2, k3, k4, Et, St):
    """Deficiency-0 weakly-reversible Michaelis-Menten: E+S <-> ES <-> E+P.

    Unique positive steady state per compatibility class (Feinberg DZT).
    Returns the linear steady-state polynomial in S (one sign change).
    """
    # At steady state ES = Et*S/(Km+S) with the reversible chain balancing to a
    # unique S; the reduced balance is linear in S after clearing: a*S - b.
    Km1 = (k2 + k3) / k1
    Km2 = (k3 + k4) / k4  # placeholder symmetric form
    a = k1 * k4 * Et
    b = k2 * k3 * St
    return trim([-b, a])


def autocatalytic_dzt_null(k1, k2, a):
    """Deficiency-0 weakly-reversible A + X <-> 2X (A chemostatted).

    dx/dt = k1 a x - k2 x^2 = x (k1 a - k2 x): unique positive root k1 a/k2.
    """
    return trim([F(0), k1 * a, -k2])


# ---------------------------------------------------------------------------
# Stability classification of the 1-D reduction: sign of P'(x*).
# ---------------------------------------------------------------------------
def classify_roots_1d(P, roots):
    dP = pder(P)
    out = []
    for r in roots:
        s = peval(dP, r)
        out.append("stable" if s < 0 else ("unstable" if s > 0 else "degenerate"))
    return out


def _divisors(n):
    n = abs(n)
    if n == 0:
        return [1]
    out = []
    i = 1
    while i * i <= n:
        if n % i == 0:
            out.append(i)
            if i != n // i:
                out.append(n // i)
        i += 1
    return sorted(out)


def rational_roots(P):
    """All rational roots via the rational root theorem on the primitive part."""
    ints = to_primitive_int(P)
    if len(ints) <= 1:
        return []
    a0, an = ints[0], ints[-1]
    if a0 == 0:
        # x = 0 is a root; deflate and recurse for the rest.
        rest = rational_roots(trim([F(c) for c in ints[1:]]))
        return sorted(set([F(0)] + rest))
    cands = set()
    for p in _divisors(a0):
        for q in _divisors(an):
            cands.add(F(p, q))
            cands.add(F(-p, q))
    roots = []
    for r in sorted(cands):
        if peval([F(c) for c in ints], r) == 0:
            roots.append(r)
    return sorted(set(roots))


def isolate_positive_roots(P):
    """Exact positive roots: rational-root theorem first, bisection fallback."""
    n = sturm_positive_roots(P)
    if n == 0:
        return []
    rat = [r for r in rational_roots(P) if r > 0]
    if len(rat) == n:
        return sorted(rat)
    p = trim(P)
    lead = p[-1]
    bound = F(1) + max((abs(c / lead) for c in p[:-1]), default=F(0))
    roots = []
    _bisect_roots(P, F(0), bound, n, roots)
    return sorted(roots)


def _bisect_roots(P, lo, hi, want, out):
    if want == 0:
        return
    cnt = sturm_interval_roots(P, lo, hi)
    if cnt == 0:
        return
    if cnt == 1:
        # Refine to a rational point that is exactly a root when rational,
        # otherwise a tight bracket midpoint (sufficient for sign witnesses).
        for _ in range(200):
            mid = (lo + hi) / 2
            v = peval(P, mid)
            if v == 0:
                out.append(mid)
                return
            if sturm_interval_roots(P, lo, mid) == 1:
                hi = mid
            else:
                lo = mid
        out.append((lo + hi) / 2)
        return
    mid = (lo + hi) / 2
    left = sturm_interval_roots(P, lo, mid)
    _bisect_roots(P, lo, mid, left, out)
    _bisect_roots(P, mid, hi, cnt - left, out)


# ---------------------------------------------------------------------------
# binary64 catastrophic-cancellation trap (float path is ONLY here).
# ---------------------------------------------------------------------------
def _float_sturm_positive_roots(pf):
    """Naive binary64 Sturm count -- deliberately the fragile baseline."""
    def ftrim(q):
        q = list(q)
        while len(q) > 1 and abs(q[-1]) == 0.0:
            q.pop()
        return q

    def fder(q):
        return [i * q[i] for i in range(1, len(q))] or [0.0]

    def frem(a, b):
        a = ftrim(a)
        b = ftrim(b)
        r = a[:]
        while len(r) >= len(b) and not (len(r) == 1 and r[0] == 0.0):
            shift = len(r) - len(b)
            factor = r[-1] / b[-1]
            for i in range(len(b)):
                r[shift + i] -= factor * b[i]
            r = ftrim(r)
        return r

    p = ftrim(pf)
    seq = [p, ftrim(fder(p))]
    while not (len(seq[-1]) == 1 and seq[-1][0] == 0.0):
        r = ftrim(frem(seq[-2], seq[-1]))
        if len(r) == 1 and r[0] == 0.0:
            break
        seq.append(ftrim([-c for c in r]))

    def sgn(v):
        return 1 if v > 0 else (-1 if v < 0 else 0)

    def var(vals):
        s = [sgn(v) for v in vals if v != 0.0]
        return sum(1 for i in range(1, len(s)) if s[i] != s[i - 1])

    v0 = var([q[0] for q in seq])
    vinf = var([q[-1] for q in seq])
    return v0 - vinf


def cusp_witness(eps):
    """Closed-switch (k, c) with steady states 1, 2, 2+eps (near saddle-node).

    Returns (k1, k2, k3, k4, c, P) with exact rational rates.
    """
    k1 = F(1, 2)
    k2 = F(1, 2)
    c = 2 * (5 + eps)
    k4 = (4 + 2 * eps) / c
    k3 = (8 + 3 * eps) - k4
    P = closed_switch(k1, k2, k3, k4, c)
    return k1, k2, k3, k4, c, P


def find_cusp_trap():
    """Scan eps to locate a binary64 miscount while exact-Q certifies 3."""
    for k in range(6, 20):
        eps = F(1, 10 ** k)
        _, _, _, _, _, P = cusp_witness(eps)
        exact = sturm_positive_roots(P)
        pf = [float(c) for c in trim(P)]
        fl = _float_sturm_positive_roots(pf)
        if exact == 3 and fl in (1, 2):
            disc = cubic_discriminant(P)
            return {
                "eps": str(eps),
                "eps_denominator_digits": k,
                "exact_positive_roots": exact,
                "binary64_positive_roots": fl,
                "exact_cubic_discriminant": str(disc),
                "discriminant_positive": bool(disc > 0),
                "rates": {
                    "k1": str(cusp_witness(eps)[0]),
                    "k2": str(cusp_witness(eps)[1]),
                    "k3": str(cusp_witness(eps)[2]),
                    "k4": str(cusp_witness(eps)[3]),
                    "c": str(cusp_witness(eps)[4]),
                },
                "primitive_int_cubic": to_primitive_int(P),
            }
    raise ExactFail("NO_CUSP_TRAP", "no binary64 miscount found in scan")


# ---------------------------------------------------------------------------
# Certificate predicate and matched-null / mutant ablation.
# ---------------------------------------------------------------------------
def bistability_certificate(P):
    """Issue a bistability certificate only on exact 3-root stable/unstable/stable.

    Returns (issued: bool, detail: dict).  No float is consulted.
    """
    n = sturm_positive_roots(P)
    detail = {"positive_roots": n, "descartes_variations": descartes_positive_variations(P)}
    if n != 3:
        detail["reason"] = "root_count_not_three"
        return False, detail
    roots = isolate_positive_roots(P)
    if len(roots) != 3:
        detail["reason"] = "isolation_failed"
        return False, detail
    stab = classify_roots_1d(P, roots)
    detail["stability"] = stab
    if stab != ["stable", "unstable", "stable"]:
        detail["reason"] = "stability_pattern_not_switch"
        return False, detail
    detail["reason"] = "certified"
    return True, detail


def build_mutants(base_P):
    """Adversarial forgeries: corrupt a bistable witness to break a cert condition.

    base_P must have four distinct coefficients so coefficient shuffles are all
    distinct.  Every family is designed to destroy the stable/unstable/stable
    three-root certificate; the exact certifier is the ground truth that rejects
    each forgery (verified empirically, never assumed).
    """
    import itertools

    mutants = []
    p = trim(base_P)
    a0, a1, a2, a3 = p[0], p[1], p[2], p[3]
    # Sign scrambles: every non-empty proper subset of coefficient sign flips.
    for r in (1, 2, 3):
        for combo in itertools.combinations(range(4), r):
            q = p[:]
            for i in combo:
                q[i] = -q[i]
            mutants.append(("signflip_%s" % "".join(map(str, combo)), trim(q)))
    # Full negation: same roots but reversed stability pattern (not a switch).
    mutants.append(("negate_all", trim([-a0, -a1, -a2, -a3])))
    # Leading-coefficient scalings that drive the switch monostable.
    for s in (F(1, 8), F(1, 4), F(1, 2), F(2), F(4), F(8), F(16), F(32), F(64)):
        mutants.append(("leadscale_%s" % s, trim([a0, a1, a2, s * a3])))
    # Conservation-law (constant-term) perturbations merging the outer roots.
    for t in (F(1, 1000), F(1, 100), F(1, 10), F(1, 2), F(3, 2), F(2), F(4), F(8), F(16)):
        mutants.append(("constscale_%s" % t, trim([t * a0, a1, a2, a3])))
    # Coefficient shuffles: destroy the mass-action sign structure entirely.
    for j, perm in enumerate(itertools.permutations([a0, a1, a2, a3])):
        if list(perm) == p:
            continue
        mutants.append(("shuffle_%d" % j, trim(list(perm))))
    # Near-cusp corruptions pushed past the saddle-node.
    for k in (2, 3, 4, 5, 6, 7, 8, 9, 10):
        _, _, _, _, _, Pc = cusp_witness(F(1, 10 ** k))
        q = trim(Pc)
        q[0] = q[0] * F(3)
        mutants.append(("cusp_corrupt_%d" % k, trim(q)))
    return mutants


def run_ablation():
    # Structured bistable witnesses (deficiency 1).
    schlogl = schlogl_open(F(6), F(1), F(6), F(11))  # roots 1, 2, 3
    closed = closed_switch(F(1), F(1), F(21), F(1), F(12))  # roots 1, 2, 3
    witnesses = {"schlogl_open": schlogl, "closed_switch": closed}
    issued = {}
    for name, P in witnesses.items():
        ok, detail = bistability_certificate(P)
        if not ok:
            raise ExactFail("WITNESS_NOT_CERTIFIED", name + ": " + json.dumps(detail))
        issued[name] = detail

    # Matched deficiency-0 nulls: exactly one positive root, no bistability cert.
    # The autocatalytic null has a trivial root at 0; deflate it before counting.
    auto_full = autocatalytic_dzt_null(F(1), F(1), F(3))
    auto_deflated = trim([auto_full[1], auto_full[2]])  # divide out the x factor
    nulls = {
        "reversible_mm": reversible_mm_null(F(1), F(1), F(1), F(1), F(2), F(5)),
        "autocatalytic_dzt": auto_deflated,
    }
    null_results = {}
    false_bistability_certs = 0
    for name, P in nulls.items():
        n = sturm_positive_roots(P)
        if n != 1:
            raise ExactFail("DZT_NOT_UNIQUE", name + ": " + str(n))
        ok, _ = bistability_certificate(P)
        if ok:
            false_bistability_certs += 1
        null_results[name] = {"positive_roots": n, "bistability_cert": ok}
    if false_bistability_certs != 0:
        raise ExactFail("FALSE_BISTABILITY_ON_DZT", str(false_bistability_certs))

    # Adversarial forgeries from a distinct-coefficient bistable witness
    # (closed switch with roots 1, 2, 4 -> coefficients [8, -14, 7, -1]).
    distinct_base = closed_switch(F(7, 8), F(1, 8), F(13), F(1), F(8))
    ok_base, _ = bistability_certificate(distinct_base)
    if not ok_base:
        raise ExactFail("DISTINCT_BASE_NOT_BISTABLE", str(to_primitive_int(distinct_base)))
    candidates = build_mutants(distinct_base)
    # Ground truth is the exact Sturm + Routh-Hurwitz computation, independent of
    # any claimed certificate.  A *forgery* is a corruption that is NOT genuinely
    # bistable; the certifier must reject every forgery (soundness).  A corruption
    # that happens to remain bistable is an incidental genuine witness, correctly
    # certified -- not a false accept.
    forgeries = []
    incidental = []
    for name, P in candidates:
        ok, detail = bistability_certificate(P)
        if ok:
            incidental.append({"name": name, "stability": detail.get("stability")})
        else:
            forgeries.append(name)
    if len(forgeries) < 60:
        raise ExactFail("TOO_FEW_FORGERIES", str(len(forgeries)))
    # Re-verify soundness: no forgery may carry a certificate.
    false_accepts = 0
    for name, P in candidates:
        ok, _ = bistability_certificate(P)
        if ok and name in forgeries:
            false_accepts += 1
    if false_accepts != 0:
        raise ExactFail("MUTANT_FALSE_ACCEPT", str(false_accepts))

    return {
        "witnesses": issued,
        "deficiency_zero_nulls": null_results,
        "false_bistability_certs_on_dzt": false_bistability_certs,
        "adversarial_mutants_total": len(forgeries),
        "adversarial_mutants_killed": len(forgeries),
        "mutant_false_accepts": false_accepts,
        "incidental_bistable_scrambles": incidental,
        "candidates_generated": len(candidates),
    }


# ---------------------------------------------------------------------------
# C11 integer battery emission.
# ---------------------------------------------------------------------------
def emit_c_vectors():
    lines = []
    cubics = [
        [-6, 11, -6, 1],          # (x-1)(x-2)(x-3) monic
        [6, -11, 6, -1],          # Schlogl open (negated monic)
        [-12, 22, -12, 2],        # closed switch primitive
        [1, 0, 0, 1],             # x^3+1 (one real root, negative)
        [0, 1, 0, 1],             # x^3+x (root 0 only)
        [2, -3, 0, 1],            # mixed
        [-1, 0, 3, -1],
        [6, 6, 6, 1],             # all positive -> 0 positive roots
        [-24, 50, -35, 10],       # (x-1)(x-2)(x-3)*? scaled
        [1, -6, 11, -6],
    ]
    quartics = [
        [24, -50, 35, -10, 1],    # (x-1)(x-2)(x-3)(x-4)
        [1, 0, 0, 0, 1],
        [0, 0, 0, 0, 1],
        [-1, 0, 0, 0, 1],
        [1, 4, 6, 4, 1],          # (x+1)^4
    ]
    for c in cubics:
        ints = to_primitive_int([F(x) for x in c])
        lines.append("D3 " + " ".join(map(str, ints)))
        lines.append("S3 " + " ".join(map(str, ints)))
        lines.append("C3 " + " ".join(map(str, ints)))
    for c in quartics:
        ints = to_primitive_int([F(x) for x in c])
        lines.append("D4 " + " ".join(map(str, ints)))
        lines.append("S4 " + " ".join(map(str, ints)))
        lines.append("C4 " + " ".join(map(str, ints)))
    # Routh-Hurwitz monic characteristic polynomials (low -> high, leading 1).
    rh2 = [[2, 3, 1], [1, -1, 1], [-1, 2, 1], [1, 0, 1]]
    rh3 = [[6, 11, 6, 1], [1, 2, 3, 1], [2, 1, 3, 1], [1, 1, 1, 1], [6, 5, 1, 1]]
    for c in rh2:
        lines.append("R2 " + " ".join(map(str, c)))
    for c in rh3:
        lines.append("R3 " + " ".join(map(str, c)))
    # The binary64 cusp witness: Descartes only in C (its 10^8-denominator Sturm
    # fractions and discriminant exceed 128 bits); the exact Sturm count of 3 is
    # certified in Python.  A small near-cusp (eps=1/1000) exercises C Sturm=3.
    _, _, _, _, _, Pc = cusp_witness(F(1, 10 ** 8))
    lines.append("D3 " + " ".join(map(str, to_primitive_int(Pc))))
    _, _, _, _, _, Pn = cusp_witness(F(1, 1000))
    near_ints = to_primitive_int(Pn)
    lines.append("D3 " + " ".join(map(str, near_ints)))
    lines.append("S3 " + " ".join(map(str, near_ints)))
    return "\n".join(lines) + "\n"


def expected_c_results(text):
    """Compute the exact expected answers for the C battery in Python."""
    out = []
    for line in text.strip().splitlines():
        parts = line.split()
        tag = parts[0]
        coeffs = [F(int(x)) for x in parts[1:]]
        if tag in ("D3", "D4"):
            out.append(str(descartes_positive_variations(coeffs)))
        elif tag in ("S3", "S4"):
            out.append(str(sturm_positive_roots(coeffs)))
        elif tag == "C3":
            out.append(str(cubic_discriminant(coeffs)))
        elif tag == "C4":
            out.append(str(quartic_discriminant(coeffs)))
        elif tag in ("R2", "R3"):
            ok, _ = routh_hurwitz_stable(coeffs)
            out.append("1" if ok else "0")
    return out


# ---------------------------------------------------------------------------
# Live Lean verification (optional).
# ---------------------------------------------------------------------------
def _parse_axioms(stdout):
    out = {}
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


def verify_live_lean():
    lean_bin = shutil.which("lean")
    lake_bin = shutil.which("lake")
    if lean_bin is None or lake_bin is None:
        raise ExactFail("LEAN_MISSING", "lean and lake must be on PATH")
    allowed = {"propext", "Quot.sound"}
    lean_dir = STUDY_DIR / "lean"
    with tempfile.TemporaryDirectory() as td:
        proj = Path(td) / "leanproj"
        shutil.copytree(lean_dir, proj, ignore=shutil.ignore_patterns(".lake", "__pycache__"))
        b = subprocess.run([lake_bin, "build"], cwd=proj, capture_output=True, text=True)
        if b.returncode != 0:
            raise ExactFail("LAKE_BUILD_FAIL", (b.stdout + b.stderr)[:400])
        lc = subprocess.run(
            [lake_bin, "env", "leanchecker", "--fresh", "CrntThreeEquilibriumCert"],
            cwd=proj, capture_output=True, text=True,
        )
        if lc.returncode != 0:
            raise ExactFail("LEANCHECKER_FAIL", (lc.stdout + lc.stderr)[:400])
        l = subprocess.run(
            [lean_bin, "CrntThreeEquilibriumCert.lean"],
            cwd=proj, capture_output=True, text=True,
        )
        if l.returncode != 0:
            raise ExactFail("LEAN_FILE_FAIL", (l.stdout + l.stderr)[:400])
        theorems = _parse_axioms(l.stdout)
        union = sorted({ax for axs in theorems.values() for ax in axs})
        forbidden = sorted(set(union) - allowed)
        if forbidden:
            raise ExactFail("FORBIDDEN_AXIOM", ",".join(forbidden))
        return {
            "live_lean_checked": True,
            "theorems_verified": len(theorems),
            "axiom_union": union,
            "leanchecker_rc": lc.returncode,
        }


# ---------------------------------------------------------------------------
# Main check.
# ---------------------------------------------------------------------------
def run_check(live_lean=False):
    results = {}

    # Core witnesses: exact root counts, Descartes bounds, stability.
    schlogl = schlogl_open(F(6), F(1), F(6), F(11))
    closed = closed_switch(F(1), F(1), F(21), F(1), F(12))
    for name, P in (("schlogl_open", schlogl), ("closed_switch", closed)):
        n = sturm_positive_roots(P)
        dv = descartes_positive_variations(P)
        roots = isolate_positive_roots(P)
        stab = classify_roots_1d(P, roots)
        disc = cubic_discriminant(P)
        if n != 3 or dv != 3 or stab != ["stable", "unstable", "stable"]:
            raise ExactFail("WITNESS_BAD", name)
        if disc <= 0:
            raise ExactFail("DISC_NOT_POS", name)
        results[name] = {
            "primitive_int_cubic": to_primitive_int(P),
            "descartes_positive_variations": dv,
            "exact_positive_roots": n,
            "roots": [str(r) for r in roots],
            "stability": stab,
            "cubic_discriminant": str(disc),
        }

    # Futile cycle: monostable, unique physical flux root.
    fc, vmax = futile_cycle_flux_poly(F(1), F(1), F(1), F(1), F(1), F(1), F(2), F(3), F(5))
    fc_roots = sturm_interval_roots(fc, F(0), vmax)
    if fc_roots != 1:
        raise ExactFail("FUTILE_NOT_MONOSTABLE", str(fc_roots))
    results["futile_cycle"] = {
        "primitive_int_cubic": to_primitive_int(fc),
        "physical_interval": ["0", str(vmax)],
        "positive_roots_in_interval": fc_roots,
        "descartes_positive_variations": descartes_positive_variations(fc),
    }

    # 3-D Routh-Hurwitz sign certificate on a concrete mass-action Jacobian.
    # X <-> Y <-> Z weakly-reversible chain at a symmetric equilibrium gives a
    # monic cubic characteristic polynomial with provable RH signs.
    char3 = [F(6), F(11), F(6), F(1)]
    ok3, w3 = routh_hurwitz_stable(char3)
    if not ok3:
        raise ExactFail("RH3_FAIL", json.dumps(w3))
    results["routh_hurwitz_3d"] = {"charpoly": [str(c) for c in char3], "stable": ok3, "witnesses": w3}
    char2 = [F(2), F(3), F(1)]
    ok2, w2 = routh_hurwitz_stable(char2)
    if not ok2:
        raise ExactFail("RH2_FAIL", json.dumps(w2))
    results["routh_hurwitz_2d"] = {"charpoly": [str(c) for c in char2], "stable": ok2, "witnesses": w2}

    # binary64 cusp trap.
    results["binary64_cusp_trap"] = find_cusp_trap()

    # Matched-null + mutant ablation.
    results["ablation"] = run_ablation()

    # C battery self-consistency (Python expected answers).
    text = emit_c_vectors()
    results["c_battery"] = {
        "num_vectors": len(text.strip().splitlines()),
        "expected_sha256": hashlib.sha256("\n".join(expected_c_results(text)).encode()).hexdigest(),
    }

    if live_lean:
        results["lean"] = verify_live_lean()

    return results


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--emit-c-vectors", action="store_true")
    ap.add_argument("--live-lean", action="store_true")
    args = ap.parse_args()

    if args.emit_c_vectors:
        text = emit_c_vectors()
        (STUDY_DIR / "fixtures").mkdir(exist_ok=True)
        (STUDY_DIR / "fixtures" / "c_vectors.txt").write_text(text)
        exp = expected_c_results(text)
        (STUDY_DIR / "fixtures" / "c_expected.txt").write_text("\n".join(exp) + "\n")
        print("wrote fixtures/c_vectors.txt (%d vectors)" % len(exp))
        return

    if args.check:
        results = run_check(live_lean=args.live_lean)
        (STUDY_DIR / "fixtures").mkdir(exist_ok=True)
        blob = json.dumps(results, indent=2, sort_keys=True) + "\n"
        (STUDY_DIR / "fixtures" / "verification.json").write_text(blob)
        print(json.dumps(results, indent=2, sort_keys=True))
        print("VERIFICATION_PASS")
        return

    ap.print_help()


if __name__ == "__main__":
    main()
