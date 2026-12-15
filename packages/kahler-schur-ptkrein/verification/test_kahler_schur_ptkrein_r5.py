#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0

R5 test suite for verify_kahler_schur_ptkrein.py
(run: python3 -I -B verification/test_kahler_schur_ptkrein_r5.py).

1. Direct tests of every refusal guard in the exact-arithmetic primitives and
   verifiers, with genuinely failing inputs and tight boundary cases.
2. Gate-injection tests: every `require(ok_*(...))` call site inside a suite
   is inverted one at a time and the suite must raise VerificationError.
   The ordered sequence of gated call sites (predicate names in execution
   order) is pinned in GATE_MANIFEST, so a deleted, added, reordered or
   neutralised gate is also detected.
3. Hygiene, Lean-lexer, theorem-inventory and axiom-audit tests on temporary
   fixture bundles.
"""

from collections import Counter
from fractions import Fraction
import os
import shutil
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
PKG_ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)

import verify_kahler_schur_ptkrein as V  # noqa: E402

QI, Z0, Z1, ZI = V.QI, V.Z0, V.Z1, V.ZI

# A float value, used ONLY to prove that float inputs are refused by the exact-arithmetic guards.
FLOAT_PROBE = float(1)


class TestFailure(RuntimeError):
    pass


def expect(cond, msg):
    if not cond:
        raise TestFailure(msg)


def expect_refusal(fn, *args, code=None):
    """fn(*args) must raise VerificationError (optionally with the given code)."""
    try:
        fn(*args)
    except V.VerificationError as exc:
        msg = str(exc)
        expect(code is None or f"[{code}]" in msg or msg.startswith((code + ":", code + " [")),
               f"wrong refusal code: {exc}")
        return
    raise TestFailure(f"{getattr(fn, '__name__', fn)} did not refuse")


# -----------------------------------------------------------------------------
# 1. Primitives
# -----------------------------------------------------------------------------

def test_primitives():
    V.require(True, "X")
    expect_refusal(V.require, False, "X", code="X")
    expect(V.check_int(3) == 3, "check_int int")
    expect_refusal(V.check_int, True)
    expect_refusal(V.check_int, Fraction(1, 2))
    expect_refusal(V.check_int, FLOAT_PROBE)
    expect_refusal(QI, True)
    expect_refusal(QI, 1, False)
    expect_refusal(QI, "1")
    expect_refusal(QI, 1, "1")
    expect_refusal(QI, FLOAT_PROBE)
    expect(QI(Fraction(1, 2), 3).re == Fraction(1, 2), "QI fraction")
    expect_refusal(Z0.inv, code="ZERO_INVERSE")
    expect(QI(1, 1).inv() == QI(Fraction(1, 2), Fraction(-1, 2)), "QI inv")
    expect(QI(3, 4) / QI(3, 4) == Z1, "QI div")

    expect(V.qi_is_hermitian([[Z1, ZI], [-ZI, QI(2)]]), "hermitian ok")
    expect(not V.qi_is_hermitian([[Z1, ZI], [ZI, Z1]]), "non-hermitian refused")
    expect(not V.qi_is_hermitian([[Z1, Z0], [Z0]]), "ragged refused")

    expect(V.qi_mat_eq([[Z0]], [[Z0]]), "eq ok")
    expect(not V.qi_mat_eq([[Z0]], [[Z0], [Z1]]), "row count")
    expect(not V.qi_mat_eq([[Z0]], [[Z0, Z1]]), "col count")
    expect(not V.qi_mat_eq([[Z0]], [[Z1]]), "entry")
    expect(V.qi_vec_eq([Z1, ZI], [Z1, ZI]), "vec eq ok")
    expect(not V.qi_vec_eq([Z1], [Z1, Z0]), "vec length")
    expect(not V.qi_vec_eq([Z1, Z0], [Z1]), "vec length rev")
    expect(not V.qi_vec_eq([Z1, Z0], [Z1, ZI]), "vec entry")
    expect(V.ok_eigvec([[QI(2), Z0], [Z0, QI(3)]], [Z1, Z0], QI(2)), "eigvec ok")
    expect(not V.ok_eigvec([[QI(2), Z0], [Z0, QI(3)]], [Z1, Z0], QI(3)), "eigvec wrong eigenvalue")

    expect(V.qi_mat_eq(V.qi_mat_inv([[QI(2), Z1], [Z1, Z1]]), [[Z1, -Z1], [-Z1, QI(2)]]), "inv")
    expect_refusal(V.qi_mat_inv, [[Z1, Z1], [Z1, Z1]], code="SINGULAR_MATRIX")
    d, adj = V.qi_cleared_adjugate([[QI(2), Z1], [Z1, Z1]])
    expect(d == 1 and V.qi_mat_eq(adj, [[Z1, -Z1], [-Z1, QI(2)]]), "adjugate")
    expect_refusal(V.qi_cleared_adjugate, [[ZI]], code="ADJ_DET")
    expect_refusal(V.qi_cleared_adjugate, [[Z1, Z1], [Z1, Z1]], code="ADJ_DET")

    expect(V.qi_det_exact([[Z0, Z1], [Z1, Z0]]) == -Z1, "det swap")
    expect(V.qi_det_exact([[Z1, Z1], [Z1, Z1]]) == Z0, "det singular")
    mp = V.qi_moore_penrose([[Z1, ZI], [-ZI, Z1]])
    expect(V.qi_mat_eq(mp, [[QI(Fraction(1, 4)), QI(0, Fraction(1, 4))], [QI(0, Fraction(-1, 4)), QI(Fraction(1, 4))]]),
           "moore-penrose")
    expect(V.qi_mat_eq(V.qi_moore_penrose([[Z0, Z0]]), [[Z0], [Z0]]), "moore-penrose zero")


def test_kahler_check():
    expect(V.check_kahler_2x2_uncertainty([[QI(2), QI(1, 1)], [QI(1, -1), QI(2)]]), "kahler ok")
    # Tight case: 4(1*1 - 0) == (2*1)^2.
    expect(V.check_kahler_2x2_uncertainty([[Z1, ZI], [-ZI, Z1]]), "kahler tight")
    expect(not V.check_kahler_2x2_uncertainty(V.qi_mat_eye(3)), "3x3 refused")
    expect(not V.check_kahler_2x2_uncertainty([[Z1, Z0], [QI(5), Z1]]), "non-hermitian refused")
    expect(not V.check_kahler_2x2_uncertainty([[QI(-1), Z0], [Z0, QI(-1)]]), "negative diagonal refused")
    expect(not V.check_kahler_2x2_uncertainty([[Z1, QI(0, 2)], [QI(0, -2), Z1]]), "bound violated")


# -----------------------------------------------------------------------------
# 2. CholeskyDD verifiers and LDL^T certificates
# -----------------------------------------------------------------------------

def test_cholesky_dd_int():
    chk = V.check_cholesky_dd_int
    expect(chk(V.REAL4_Z, V.REAL4_L, [1, 1, 1, 1], 1), "real4 (tight row) accepted")
    expect(chk([[1]], [[1]], [0], 1), "zero D entry accepted")
    expect(chk([[2, 0], [0, 2]], [[1], [1]], [1], 2), "scale 2 accepted")
    # Non-unit D and scale, zero residual: 2 * [[2,1],[1,2]] = L diag(1,3) L^T (the Lean 2x2 witness).
    expect(chk([[2, 1], [1, 2]], [[2, 0], [1, 1]], [1, 3], 2), "non-unit D accepted")
    expect(not chk([[1]], [[0]], [0], 0), "d_scale 0 refused")
    expect(not chk([[1]], [[0]], [0], -1), "d_scale < 0 refused")
    expect_refusal(chk, [[1]], [[0]], [0], True)
    expect(not chk([[1, 0], [0, 1]], [[0]], [0], 1), "L row count refused")
    expect(not chk([[1]], [[0, 0]], [0], 1), "L col count refused")
    expect(not chk([[1]], [[0]], [-1], 1), "negative D refused")
    expect_refusal(chk, [[1]], [[0]], [Fraction(1)], 1)
    expect_refusal(chk, [[Fraction(1)]], [[0]], [0], 1)
    expect_refusal(chk, [[FLOAT_PROBE]], [[0]], [0], 1)
    # Every L entry is type-checked, even where a zero D entry would annihilate it.
    expect_refusal(chk, [[2]], [[Fraction(1)]], [0], 1, code="TYPE_ERROR")
    expect_refusal(chk, [[2]], [[FLOAT_PROBE]], [0], 1, code="TYPE_ERROR")
    expect_refusal(chk, [[2]], [[True]], [0], 1, code="TYPE_ERROR")
    expect_refusal(chk, [[2, 0], [0, 2]], [[1, 0], [0, Fraction(1)]], [1, 0], 1, code="TYPE_ERROR")
    expect(not chk([[2, 1], [0, 2]], [[0], [0]], [0], 1), "asymmetric refused")
    # Z must be square (every row of length n) before any symmetry / dominance check.
    expect(not chk([[2, 0], [0]], [[0], [0]], [0], 1), "ragged Z refused")
    expect(not chk([[2, 0, FLOAT_PROBE], [0, 2]], [[0], [0]], [0], 1), "overlong Z row refused")
    expect(not chk([[2, 0, 0], [0, 2]], [[0], [0]], [0], 1), "overlong int Z row refused")
    expect_refusal(chk, [[2, 0], [0, FLOAT_PROBE]], [[0], [0]], [0], 1, code="TYPE_ERROR")
    z_bad = V.perturbed(V.REAL4_Z, 0, 3, 7)
    expect(not chk(z_bad, V.REAL4_L, [1, 1, 1, 1], 1), "non-PSD refused")
    expect(not V.ok_int_quad_nonneg(z_bad, [1, 0, 0, -1]), "non-PSD witness")


def test_herm_cholesky_dd():
    chk = V.check_herm_cholesky_dd_zi
    expect(chk(V.HERM4_M, V.HERM4_L, [1, 1, 1, 1], 1), "herm4 accepted")
    expect(chk([[Z1, Z1], [Z1, Z1]], [[Z0], [Z0]], [0], 1), "tight l1 row accepted")
    expect(chk([[Z1]], [[Z0]], [0], 1), "zero D accepted")
    expect(not chk([[Z1]], [[Z0]], [0], 0), "d_scale 0 refused")
    expect_refusal(chk, [[Z1]], [[Z0]], [0], True)
    expect_refusal(chk, [[Z1]], [[Z0]], [Fraction(0)], 1)
    expect_refusal(chk, [[Z1]], [[Z0]], [True], 1)
    # Every L entry must be a Gaussian integer QI, even where a zero D entry would annihilate it.
    expect(V.check_gauss_int(QI(2, -3)) == QI(2, -3), "gauss int accepted")
    expect_refusal(chk, [[QI(2)]], [[QI(Fraction(1, 2))]], [0], 1, code="TYPE_ERROR")
    expect_refusal(chk, [[QI(2)]], [[QI(0, Fraction(1, 2))]], [0], 1, code="TYPE_ERROR")
    expect_refusal(chk, [[QI(2)]], [[0]], [0], 1, code="TYPE_ERROR")
    expect_refusal(chk, [[QI(2)]], [[FLOAT_PROBE]], [0], 1, code="TYPE_ERROR")
    expect_refusal(chk, [[QI(2)]], [[Fraction(1)]], [0], 1, code="TYPE_ERROR")
    expect_refusal(chk, [[Z1, Z0], [Z0, Z1]], [[Z1, Z0], [Z0, QI(0, Fraction(1, 3))]], [1, 0], 1,
                   code="TYPE_ERROR")
    expect(not chk([[Z1, Z0], [Z0, QI(1, 1)]], [[], []], [], 1), "non-hermitian refused")
    # Every M entry must be a Gaussian integer QI (checked before the Hermitian test).
    expect_refusal(chk, [[QI(Fraction(1, 2))]], [[Z0]], [0], 1, code="TYPE_ERROR")
    expect_refusal(chk, [[QI(0, Fraction(1, 2))]], [[Z0]], [0], 1, code="TYPE_ERROR")
    expect_refusal(chk, [["bad"]], [[Z0]], [0], 1, code="TYPE_ERROR")
    expect_refusal(chk, [[FLOAT_PROBE]], [[Z0]], [0], 1, code="TYPE_ERROR")
    expect_refusal(chk, [[1]], [[Z0]], [0], 1, code="TYPE_ERROR")
    expect_refusal(chk, [[Z1, Z0], [Z0, "bad"]], [[Z0], [Z0]], [0], 1, code="TYPE_ERROR")
    expect(not chk([[Z1, Z0], [Z0]], [[Z0], [Z0]], [0], 1), "ragged M refused")
    expect(not chk([[Z1, Z0, FLOAT_PROBE], [Z0, Z1]], [[Z0], [Z0]], [0], 1), "overlong M row refused")
    expect(not chk([[Z1, Z0], [Z0, Z1]], [[Z0]], [0], 1), "L row count refused")
    expect(not chk([[Z1]], [[Z0, Z0]], [0], 1), "L col count refused")
    expect(not chk([[Z1]], [[Z0]], [-1], 1), "negative D refused")
    m_bad = V.perturbed(V.HERM4_M, 0, 1, QI(2, 8), conj=True)
    expect(not chk(m_bad, V.HERM4_L, [1, 1, 1, 1], 1), "non-PSD refused")
    expect(not V.ok_herm_quad_nonneg(m_bad, [Z1, ZI, Z0, Z0]), "non-PSD witness")


def test_ldlt():
    expect(V.rational_ldlt_cleared_int([[0]]) is None, "zero pivot refused")
    expect(V.rational_ldlt_cleared_int([[-1]]) is None, "negative pivot refused")
    expect(V.rational_ldlt_cleared_int([[2, 1], [1, 2]]) == (2, [[2, 0], [1, 1]], [1, 3]), "2x2 cert")
    expect(V.ok_ldlt_certificate([[2, 1], [1, 2]]), "2x2 cert verified")
    expect(not V.ok_ldlt_certificate([[1, 2], [2, 1]]), "indefinite refused")
    # Fail closed on every non-int entry type and on a non-square input.
    expect_refusal(V.rational_ldlt_cleared_int, [[2, True], [1, 2]], code="TYPE_ERROR")
    expect_refusal(V.rational_ldlt_cleared_int, [[2, 1], [1, FLOAT_PROBE]], code="TYPE_ERROR")
    expect_refusal(V.rational_ldlt_cleared_int, [[Fraction(2), 1], [1, 2]], code="TYPE_ERROR")
    expect_refusal(V.rational_ldlt_cleared_int, [[1, 2]], code="LDLT_NOT_SQUARE")
    # Exact symmetry is enforced up front (the elimination reads only the lower triangle).
    expect_refusal(V.rational_ldlt_cleared_int, [[2, 100], [1, 2]], code="LDLT_NOT_SYMMETRIC")
    expect_refusal(V.rational_ldlt_cleared_int, [[2, 1], [100, 2]], code="LDLT_NOT_SYMMETRIC")
    expect_refusal(V.rational_ldlt_cleared_int, [[3, 1, 1], [1, 3, 1], [1, 2, 3]], code="LDLT_NOT_SYMMETRIC")
    expect_refusal(V.ok_ldlt_certificate, [[2, 100], [1, 2]], code="LDLT_NOT_SYMMETRIC")
    expect(V.is_ldlt_exact([[2, 1], [1, 2]], (2, [[2, 0], [1, 1]], [1, 3])), "exact cert identity")
    expect(not V.is_ldlt_exact([[2, 1], [1, 2]], (2, [[2, 0], [1, 1]], [1, 2])), "wrong cert refused")
    expect_refusal(V.ok_ldlt_certificate, [[2, 1], [1, FLOAT_PROBE]], code="TYPE_ERROR")


# -----------------------------------------------------------------------------
# 3. Associator verifier on genuinely failing inputs; Part A(2) exact counts
# -----------------------------------------------------------------------------

def test_associator():
    expect(V.ok_associator_closed_form(V.BERRY_M4, 2, 1), "witness closed form")
    bad = V.perturbed(V.BERRY_M4, 2, 3, Z0)
    rep = V.associator_report(bad, 2, 1)
    expect(not rep["range_ok"], "range inclusion fails on perturbed witness")
    expect(not V.ok_associator_closed_form(bad, 2, 1), "range-violating input refused")
    expect(not V.ok_dark_cross_zero(V.BERRY_M4, 2, 1), "DCZ fails on witness")
    expect(not V.ok_associator_vanishes(V.BERRY_M4, 2, 1), "nonzero associator on witness")
    psd = [[QI(2), Z1, Z0, Z0], [Z1, QI(2), Z0, Z0], [Z0, Z0, Z1, Z0], [Z0, Z0, Z0, Z1]]
    expect(V.ok_dark_cross_zero(psd, 2, 1) and V.ok_associator_vanishes(psd, 2, 1), "PSD case vanishes")


def test_part_a2_exact_counts():
    expect(V.A2_EXPECTED_COUNTS[1000] == {"range_included": 852, "dark_cross_zero": 293,
                                          "nonzero_leakage": 557, "isotropic_cancel": 2},
           "pinned 1000-case counts match the receipt")
    expect_refusal(V.verify_part_a2, 5, code="A2_UNPINNED_CASE_COUNT")
    saved = V.A2_EXPECTED_COUNTS[12]
    try:
        V.A2_EXPECTED_COUNTS[12] = dict(saved, isotropic_cancel=1)
        expect_refusal(V.verify_part_a2, 12, code="A2_EXACT_COUNTS")
    finally:
        V.A2_EXPECTED_COUNTS[12] = saved
    out = V.verify_part_a2(12)
    expect(out["range_included"] == 10 and out["tested_3block"] == 12, "12-case run")


# -----------------------------------------------------------------------------
# 4. Gate injection over every suite (exact ordered site manifest)
# -----------------------------------------------------------------------------

SUITES = {
    "verify_part_a1": {"n_lagrange": 1, "n_block": 1},
    "verify_part_a2": {"n_cases": 12},
    "verify_part_b": {"dims": (4,), "herm_dims": (4,), "n_qf": 1},
    "verify_part_c": {"n_schur": 1},
    "verify_r5_must_fail_controls": {},
}

# Ordered sequence of distinct gated call sites per suite (predicate name, in first-execution order).
GATE_MANIFEST = {
    "verify_part_a1": (
        "ok_lagrange_sos", "ok_kahler_saturated", "ok_positive_scalar", "ok_mat_eq", "ok_hermitian",
        "ok_hermitian", "ok_schur_congruence", "ok_kahler_2x2", "ok_kahler_2x2", "ok_det_superadditive",
        "ok_split_kahler_bound", "ok_berry_split", "ok_qi_eq", "ok_qi_eq", "ok_qi_eq",
    ),
    "verify_part_a2": (
        "ok_mat_eq", "ok_mat_zero", "ok_counts_exact", "ok_hermitian", "ok_mat_eq", "ok_qi_eq", "ok_mat_eq",
        "ok_associator_closed_form", "ok_mat_eq", "ok_schur_congruence",
    ),
    "verify_part_b": (
        "ok_ldlt_certificate", "ok_ldlt_certificate", "ok_cholesky_dd", "ok_within_budget", "ok_int_quad_nonneg",
        "ok_herm_cholesky_dd", "ok_herm_quad_nonneg", "ok_cholesky_dd", "ok_herm_cholesky_dd",
    ),
    "verify_part_c": (
        "ok_mat_eq", "ok_hermitian", "ok_intertwines", "ok_intertwines", "ok_pt_unbroken_posdef", "ok_eigvec",
        "ok_eigvec", "ok_krein_pair", "ok_krein_pair", "ok_krein_pair", "ok_eigvec", "ok_eigvec", "ok_krein_pair",
        "ok_krein_pair", "ok_krein_pair", "ok_mat_zero", "ok_mat_zero", "ok_vec_eq", "ok_krein_pair",
        "ok_krein_pair", "ok_vec_eq", "ok_intertwines", "ok_intertwines",
    ),
    "verify_r5_must_fail_controls": (
        "ok_int_quad_nonneg", "ok_cholesky_dd", "ok_ldlt_certificate", "ok_hermitian", "ok_herm_quad_nonneg",
        "ok_herm_cholesky_dd", "ok_hermitian", "ok_associator_closed_form", "ok_dark_cross_zero",
        "ok_associator_vanishes", "ok_pt_unbroken_posdef", "ok_quad_negative", "ok_quad_negative",
        "ok_kahler_2x2", "ok_pt_unbroken_posdef",
    ),
}


def run_suite_with_hook(suite, hook):
    names = [n for n in dir(V) if n.startswith("ok_") and callable(getattr(V, n))]
    originals = {n: getattr(V, n) for n in names}

    def wrap(name, orig):
        def wrapper(*args, **kwargs):
            frame = sys._getframe(1)
            res = orig(*args, **kwargs)
            if frame.f_code.co_name == suite:
                return hook(name, frame.f_lineno, res)
            return res
        return wrapper

    for n in names:
        setattr(V, n, wrap(n, originals[n]))
    try:
        return getattr(V, suite)(**SUITES[suite])
    finally:
        for n in names:
            setattr(V, n, originals[n])


def discover_sites(suite):
    sites = []

    def record(name, line, res):
        if (name, line) not in sites:
            sites.append((name, line))
        return res

    run_suite_with_hook(suite, record)
    return sites


def test_gate_injection():
    for suite in SUITES:
        sites = discover_sites(suite)
        order = tuple(name for name, _ in sites)
        expect(order == GATE_MANIFEST[suite], f"{suite}: gate site order mismatch {order}")
        expect(Counter(order) == Counter(GATE_MANIFEST[suite]), f"{suite}: gate count mismatch")
        lines = [line for _, line in sites]
        expect(lines == sorted(lines) and len(set(lines)) == len(lines), f"{suite}: sites not in source order")
        for site in sites:
            def invert(name, line, res, site=site):
                return (not res) if (name, line) == site else res
            try:
                run_suite_with_hook(suite, invert)
            except V.VerificationError:
                continue
            raise TestFailure(f"{suite}: inverted gate {site} did not refuse")


# -----------------------------------------------------------------------------
# 5. Lean lexer, hygiene, theorem inventory and axiom audit
# -----------------------------------------------------------------------------

def test_strip_lean_comments():
    strip = V.strip_lean_comments
    expect(strip("a /- x\ny -/ b -- c\nd") == "a   b \nd", "block + line comment")
    expect(strip("a /- x /- y -/ z -/ b") == "a   b", "nested block comment")
    expect(strip("a /- 1 /- 2 /- 3 -/ -/ -/ b") == "a   b", "depth-3 nesting")
    expect(strip("/-- doc -/ theorem t") == "  theorem t", "doc comment")
    expect(strip("/-! mod -/x") == " x", "module doc comment")
    expect(strip('f "-- not a comment" g') == 'f "" g', "line-comment marker inside string")
    expect(strip('f "/- not a comment" g') == 'f "" g', "block marker inside string")
    expect(strip('f "a\\"b -- c" g') == 'f "" g', "escaped quote inside string")
    expect(strip('f "a\\\\" -- c\ng') == 'f "" \ng', "escaped backslash before closing quote")
    expect(strip("c '\"' d") == "c ' ' d", "char literal holding a quote")
    expect(strip("c '\\'' d") == "c ' ' d", "escaped char literal")
    expect(strip("h' x' := h'") == "h' x' := h'", "primes in identifiers are kept")
    expect(strip("-- only\n") == "\n", "line comment to newline")
    expect(strip("x -- tail") == "x ", "line comment at end of file")
    expect(strip("a -/ b") == "a -/ b", "stray closer outside a comment is code")
    expect(strip("sor/- -/ry") == "sor ry", "comments never fuse tokens")
    expect_refusal(strip, "x /- /- -/", code="LEAN_UNTERMINATED_COMMENT")
    expect_refusal(strip, "x /- y", code="LEAN_UNTERMINATED_COMMENT")
    expect_refusal(strip, 'x "abc', code="LEAN_UNTERMINATED_STRING")
    expect_refusal(strip, 'x "abc\\"', code="LEAN_UNTERMINATED_STRING")


def bundle_rel_files():
    return list(V.EXPECTED_BUNDLE_FILES)


def make_bundle(tmp):
    for rel in bundle_rel_files():
        dst = os.path.join(tmp, *rel.split("/"))
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copyfile(os.path.join(PKG_ROOT, *rel.split("/")), dst)


def edit(path, old, new):
    with open(path, encoding="utf-8") as f:
        text = f.read()
    expect(old in text, f"fixture anchor missing in {path}")
    with open(path, "w", encoding="utf-8", newline="") as f:
        f.write(text.replace(old, new, 1))


def append(path, extra):
    with open(path, "a", encoding="utf-8", newline="") as f:
        f.write(extra)


def write(path, text, mode="w"):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    if "b" in mode:
        with open(path, mode) as f:
            f.write(text)
    else:
        with open(path, mode, encoding="utf-8", newline="") as f:
            f.write(text)


def hygiene_case(mutate, code):
    with tempfile.TemporaryDirectory() as tmp:
        make_bundle(tmp)
        if mutate is None:
            res = V.verify_bundle_hygiene(tmp)
            expect(res == {"files_scanned": len(V.EXPECTED_BUNDLE_FILES), "lean_files": V.EXPECTED_LEAN_FILES},
                   f"baseline {res}")
            return
        mutate(tmp)
        expect_refusal(V.verify_bundle_hygiene, tmp, code=code)


def hygiene_pass(mutate):
    with tempfile.TemporaryDirectory() as tmp:
        make_bundle(tmp)
        mutate(tmp)
        V.verify_bundle_hygiene(tmp)


SPDX_MD = "<!-- SPDX-License-Identifier: Apache-2.0 -->\n"


def test_hygiene():
    hygiene_case(None, None)
    lean = os.path.join("KahlerSchurPTKrein", "GaussInt.lean")
    J = os.path.join
    hygiene_case(lambda t: edit(J(t, "lake-manifest.json"), '"packages": []', '"packages": [{"name": "x"}]'),
                 "HYGIENE_PURE_INIT_MANIFEST")
    hygiene_case(lambda t: edit(J(t, "lean-toolchain"), "v4.36.0", "v4.35.0"), "HYGIENE_TOOLCHAIN")
    hygiene_case(lambda t: append(J(t, lean), "\r\n"), "HYGIENE_CRLF")
    hygiene_case(lambda t: append(J(t, "README.md"), "\r\n"), "HYGIENE_CRLF")
    for leak in ("/ho" + "me/user/x", "/Us" + "ers/x/y", "/ro" + "ot/z", "$HO" + "ME/x"):
        hygiene_case(lambda t, leak=leak: append(J(t, "ATTRIBUTION.md"), leak + "\n"), "HYGIENE_LEAK")
    hygiene_case(lambda t: append(J(t, "lean-toolchain"), "/ho" + "me/\n"), "HYGIENE_TOOLCHAIN")
    hygiene_case(lambda t: append(J(t, "README.md"), "/ho" + "me/\n"), "HYGIENE_LEAK")
    hygiene_case(lambda t: write(J(t, "ATTRIBUTION.md"), b"\xff\xfe bad", "wb"), "HYGIENE_NOT_UTF8")
    hygiene_case(lambda t: edit(J(t, "lakefile.toml"), "# Released under Apache 2.0 license.\n", ""), "HYGIENE_LICENSE")
    hygiene_case(lambda t: edit(J(t, "ATTRIBUTION.md"), "SPDX-License-Identifier: Apache-2.0", "SPDX"),
                 "HYGIENE_LICENSE")
    hygiene_case(lambda t: edit(J(t, lean), "Released under Apache 2.0 license.\n", "\n\n\n"), "HYGIENE_LICENSE")
    for word in V.FORBIDDEN_LEAN_WORDS:
        hygiene_case(lambda t, word=word: append(J(t, lean), f"\ndef zz := {word}\n"), "HYGIENE_FORBIDDEN_TOKEN")
    for imp in ("import Mathlib", "import Mathlib.Data.Nat", "import Lean", "import Lean.Elab"):
        hygiene_case(lambda t, imp=imp: append(J(t, lean), f"\n{imp}\n"), "HYGIENE_FORBIDDEN_TOKEN")
    hygiene_case(lambda t: append(J(t, lean), "\nimport Std\n"), "HYGIENE_FOREIGN_IMPORT")
    hygiene_case(lambda t: append(J(t, "Challenge.lean"), "\nimport KahlerSchurPTKrein.Defs\n"),
                 "HYGIENE_CHALLENGE_IMPORT")
    hygiene_case(lambda t: append(J(t, lean), "\nx /- unterminated\n"), "LEAN_UNTERMINATED_COMMENT")
    hygiene_case(lambda t: os.remove(J(t, lean)), "HYGIENE_LEAN_COUNT")
    hygiene_case(lambda t: write(J(t, "KahlerSchurPTKrein", "Extra.lean"), "-- Apache-2.0\n"),
                 "HYGIENE_LEAN_COUNT")
    hygiene_case(lambda t: write(J(t, "notes.txt"), "x\n"), "HYGIENE_SUFFIX")
    hygiene_case(lambda t: write(J(t, "bad name.md"), SPDX_MD), "HYGIENE_FILENAME")
    hygiene_case(lambda t: write(J(t, "café.md"), SPDX_MD), "HYGIENE_FILENAME")
    hygiene_case(lambda t: write(J(t, "EXTRA.md"), SPDX_MD), "HYGIENE_BUNDLE_MANIFEST")
    hygiene_case(lambda t: os.remove(J(t, "ATTRIBUTION.md")), "HYGIENE_BUNDLE_MANIFEST")
    # Allowed: forbidden words inside comments / strings / nested comments;
    # identifiers that merely contain a forbidden word; skipped build/cache directories.
    hygiene_pass(lambda t: append(J(t, lean), "\n-- sorry admit axiom\n/- a /- sorry -/ unsafe -/\n"
                                              "def zz : String := \"native_decide sorry\"\n"
                                              "def partialSum := 0\ndef h_sorry := 0\n"))
    hygiene_pass(lambda t: write(J(t, ".lake", "build", "junk.txt"), "x\n"))
    hygiene_pass(lambda t: write(J(t, "__pycache__", "junk.txt"), "x\n"))


def test_public_theorems():
    code = ("namespace A\ntheorem t1 : True := trivial\nsection S\nprivate theorem p : True := trivial\n"
            "protected theorem q : True := trivial\n  theorem indented {n : Nat} : True := trivial\nend S\n"
            "namespace B.C\ntheorem t2(h : True) : True := h\nend B.C\nend A\ntheorem top : True := trivial\n")
    expect(V.public_theorems(code) == ["A.t1", "A.q", "A.indented", "A.B.C.t2", "top"], "scoped names")
    expect(V.public_theorems("section\ntheorem s : True := trivial\nend\n") == ["s"], "anonymous section")
    expect(V.public_theorems("@[expose] public section\ntheorem s : True := trivial\nend\n") == ["s"],
           "module expose public section")
    expect_refusal(V.public_theorems, "namespace A\nend B\n", code="LEAN_SCOPE_MISMATCH")
    expect_refusal(V.public_theorems, "end A\n", code="LEAN_SCOPE_MISMATCH")
    expect_refusal(V.public_theorems, "end\n", code="LEAN_SCOPE_MISMATCH")
    expect_refusal(V.public_theorems, "namespace A\ntheorem t : True := trivial\n", code="LEAN_SCOPE_UNCLOSED")

    names = V.collect_public_theorems(PKG_ROOT, V.EXPECTED_PUBLIC_THEOREMS)
    expect(len(names) == V.EXPECTED_PUBLIC_THEOREMS == 294, f"expected 294 public theorems, got {len(names)}")
    for must in ("KahlerSchurPTKrein.PTKrein.parityEta2_involutive_hermitian",
                 "KahlerSchurPTKrein.PTKrein.ep2_hamiltonian_defective",
                 "KahlerSchurPTKrein.PTKrein.ptkrein_schur_preserves_intertwining",
                 "KahlerSchurPTKrein.SingularAssociator.ratqi_singular_schur_associator_closed_form",
                 "KahlerSchurPTKrein.CholeskyDD.cleared_ldlt_psd_sound",
                 "KahlerSchurPTKrein.CholeskyDD.nonvacuity_scaled_ldlt_2x2",
                 "KahlerSchurPTKrein.KahlerSchur.octahedron_bargmann_product",
                 "KahlerSchurPTKrein.GaussInt.ext",
                 "KahlerSchurPTKrein.Bridge.qi_singular_schur_associator"):
        expect(must in names, f"inventory contains {must}")
    expect_refusal(V.collect_public_theorems, PKG_ROOT, V.EXPECTED_PUBLIC_THEOREMS - 1, code="THEOREM_COUNT")
    with tempfile.TemporaryDirectory() as tmp:
        dup = "namespace N\ntheorem t : True := trivial\nend N\n"
        write(os.path.join(tmp, "KahlerSchurPTKrein.lean"), "")
        write(os.path.join(tmp, "KahlerSchurPTKrein", "A.lean"), dup)
        write(os.path.join(tmp, "KahlerSchurPTKrein", "B.lean"), dup)
        write(os.path.join(tmp, "KahlerSchurPTKrein", "notes.md"), dup)
        expect_refusal(V.collect_public_theorems, tmp, 2, code="THEOREM_DUPLICATE")
        write(os.path.join(tmp, "KahlerSchurPTKrein", "B.lean"), "-- theorem hidden : True := trivial\n")
        expect(V.collect_public_theorems(tmp, 1) == ["N.t"], "comments and non-Lean files ignored")


def test_axiom_audit():
    expect(V.expected_axiom_targets("#print axioms A\n-- #print axioms B\n/- #print axioms C -/\n") == ["A"],
           "commented-out targets ignored")
    names = ["A.a", "A.b", "A.c"]
    good = ("'A.a' depends on axioms: [propext,\n Quot.sound]\n"
            "'A.b' depends on axioms: [propext]\n"
            "'A.c' does not depend on any axioms\n")
    expect(V.parse_axiom_output(good) == {"A.a": {"propext", "Quot.sound"}, "A.b": {"propext"}, "A.c": set()},
           "parse both output forms (wrapped)")
    expect(V.check_axiom_audit(0, good, names, names) == 3, "good audit")
    expect_refusal(V.check_axiom_audit, 1, good, names, names, code="LIVE_LEAN_RC")
    expect_refusal(V.check_axiom_audit, 0, good, names + ["A.a"], names, code="AXIOM_TARGET_DUPLICATE")
    expect_refusal(V.check_axiom_audit, 0, good, names[:2], names, code="AXIOM_TARGET_COVERAGE")
    expect_refusal(V.check_axiom_audit, 0, good, names + ["A.d"], names, code="AXIOM_TARGET_COVERAGE")
    expect_refusal(V.check_axiom_audit, 0, good, names + ["A.d"], names + ["A.d"], code="AXIOM_PARSE_MISMATCH")
    for bad_ax in ("sorryAx", "Classical.choice", "Lean.ofReduceBool"):
        bad = good + f"'A.d' depends on axioms: [propext, {bad_ax}]\n"
        expect_refusal(V.check_axiom_audit, 0, bad, names + ["A.d"], names + ["A.d"], code="FORBIDDEN_AXIOM")
    V.check_build(0, "Build completed successfully (14 jobs).\n")
    expect_refusal(V.check_build, 1, "error: x\n", code="LAKE_BUILD_RC")
    expect_refusal(V.check_build, 0, "warning: unused variable\nBuild completed successfully\n",
                   code="LAKE_BUILD_WARNING")


def main():
    tests = [test_primitives, test_kahler_check, test_cholesky_dd_int, test_herm_cholesky_dd, test_ldlt,
             test_associator, test_part_a2_exact_counts, test_gate_injection, test_strip_lean_comments,
             test_hygiene, test_public_theorems, test_axiom_audit]
    for t in tests:
        t()
    print(f"OK: {len(tests)} test groups passed")


if __name__ == "__main__":
    main()
