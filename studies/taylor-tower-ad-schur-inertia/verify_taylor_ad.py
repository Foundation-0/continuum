"""Fail-closed verifier: --check re-derives the full receipt and prints it as JSON."""

import sys

sys.dont_write_bytecode = True

import argparse
import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)

from oracle_independent import (
    oracle_epoch_fresh,
    oracle_eval_series,
    oracle_gradient_hessian,
    oracle_inertia2,
    oracle_psd2,
    oracle_series_product,
    oracle_series_quotient,
)
from taylor_ad_core import (
    bareiss_det_int,
    bareiss_pivot2,
    dir_second_deriv_dag,
    epoch_combine_mul,
    epoch_fresh,
    epoch_issue,
    epoch_lift_const,
    epoch_require_live,
    eval_dag,
    first_deriv,
    guw_hessian_dag,
    guw_hessian_quad,
    make_ser,
    mat2_symmetric,
    quad_dir_d2,
    schur_complement2,
    schur_inertia2,
    schur_pd2,
    schur_psd2,
    second_deriv,
    ser_div,
    ser_mul,
    ser_pow,
    ser_seed,
    verify_hessian_cert,
    verify_mul_cert,
    verify_schur_psd_cert,
)

ALLOWED_IMPORTS = frozenset({"sys", "fractions"})
BANNED_NAMES = frozenset(
    {
        "float",
        "complex",
        "eval",
        "exec",
        "open",
        "__import__",
        "pow",
        "round",
        "divmod",
        "getattr",
        "setattr",
        "delattr",
        "globals",
        "vars",
        "compile",
        "input",
        "memoryview",
    }
)
FLOORDIV_ALLOWED_FNS = frozenset({"bareiss_det_int"})


class _AstAudit(ast.NodeVisitor):
    # Full-tree audit of trust-path sources. `type`/`int` names stay allowed
    # because exactness is enforced by `type(v) is int/Fraction` identity
    # checks; every conversion/introspection escape around them is banned.
    def __init__(self):
        self.fn_stack = []

    def _binop(self, op):
        if isinstance(op, ast.Div):
            raise ValueError("ast_div_banned")
        if isinstance(op, ast.Pow):
            raise ValueError("ast_pow_banned")
        if isinstance(op, ast.Mod):
            raise ValueError("ast_mod_banned")
        if isinstance(op, ast.FloorDiv):
            cur = self.fn_stack[-1] if self.fn_stack else None
            if cur not in FLOORDIV_ALLOWED_FNS:
                raise ValueError("ast_floordiv_banned")

    def visit_FunctionDef(self, node):
        self.fn_stack.append(node.name)
        self.generic_visit(node)
        self.fn_stack.pop()

    def visit_AsyncFunctionDef(self, node):
        self.fn_stack.append(node.name)
        self.generic_visit(node)
        self.fn_stack.pop()

    def visit_BinOp(self, node):
        self._binop(node.op)
        self.generic_visit(node)

    def visit_AugAssign(self, node):
        self._binop(node.op)
        self.generic_visit(node)

    def visit_Constant(self, node):
        if type(node.value) is float:
            raise ValueError("ast_float_banned")
        if type(node.value) is complex:
            raise ValueError("ast_complex_banned")

    def visit_Name(self, node):
        if node.id in BANNED_NAMES:
            raise ValueError("ast_banned_name")

    def visit_Attribute(self, node):
        if node.attr.startswith("__"):
            raise ValueError("ast_dunder_banned")
        if node.attr == "modules":
            raise ValueError("ast_sys_modules_banned")
        self.generic_visit(node)

    def visit_AnnAssign(self, node):
        raise ValueError("ast_annassign_banned")

    def visit_NamedExpr(self, node):
        raise ValueError("ast_namedexpr_banned")

    def visit_Import(self, node):
        for alias in node.names:
            if alias.name.split(".")[0] not in ALLOWED_IMPORTS:
                raise ValueError("ast_import_banned")

    def visit_ImportFrom(self, node):
        if node.module is None or node.module.split(".")[0] not in ALLOWED_IMPORTS:
            raise ValueError("ast_importfrom_banned")


def ast_audit_source(source):
    _AstAudit().visit(ast.parse(source))
    return True


def ast_audit_file(name):
    with open(os.path.join(HERE, name), "r", encoding="utf-8") as fh:
        return ast_audit_source(fh.read())


def q_enc(q):
    return [q.numerator, q.denominator]


def ser_enc(s):
    return [q_enc(v) for v in s]


def mat_enc(m):
    return [[q_enc(v) for v in row] for row in m]


def sha256_file(name):
    h = hashlib.sha256()
    with open(os.path.join(HERE, name), "rb") as fh:
        h.update(fh.read())
    return h.hexdigest()


def C1(v):
    return ("const", v)
X = ("var", "x")
Y = ("var", "y")
# f = 3x^2 + 5xy - 2y^2 + 4x - y + 7  ; g = x^3 - 2xy^2 + (y^2)/3
DAG_F = (
    "add",
    (
        "add",
        ("mul", C1(Fraction(3, 1)), ("pow", X, 2)),
        ("mul", C1(Fraction(5, 1)), ("mul", X, Y)),
    ),
    (
        "add",
        ("sub", ("mul", C1(Fraction(-2, 1)), ("pow", Y, 2)), Y),
        ("add", ("mul", C1(Fraction(4, 1)), X), C1(Fraction(7, 1))),
    ),
)
DAG_G = (
    "add",
    ("sub", ("pow", X, 3), ("mul", C1(Fraction(2, 1)), ("mul", X, ("pow", Y, 2)))),
    ("div", ("pow", Y, 2), C1(Fraction(3, 1))),
)
DAG_U = ("div", ("add", X, C1(Fraction(1, 1))), ("sub", X, C1(Fraction(2, 1))))
# r = (x^2 + y) / (x - 2): non-constant denominator, c0 != 0 away from x = 2
DAG_R = ("div", ("add", ("pow", X, 2), Y), ("sub", X, C1(Fraction(2, 1))))


LEAN_PROJECT_FILES = (
    "TaylorAD.lean",
    "VerifyAxioms.lean",
    "comparator.json",
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
)


def all_hashes():
    out = {}
    for name in (
        "taylor_ad_core.py",
        "oracle_independent.py",
        "verify_taylor_ad.py",
        "test_taylor_ad.py",
        "README.md",
    ) + LEAN_PROJECT_FILES:
        out[name] = sha256_file(name)
    mod_dir = os.path.join(HERE, "TaylorAD")
    for fn in sorted(os.listdir(mod_dir)):
        if fn.endswith(".lean"):
            rel = os.path.join("TaylorAD", fn)
            out[rel] = sha256_file(rel)
    return out


def extract_theorem_statements():
    # Whitespace-normalized `theorem NAME <binders> : <statement>` text for
    # every theorem under TaylorAD/, keyed by fully-qualified name.
    stmts = {}
    mod_dir = os.path.join(HERE, "TaylorAD")
    for fn in sorted(os.listdir(mod_dir)):
        if not fn.endswith(".lean"):
            continue
        with open(os.path.join(mod_dir, fn), "r", encoding="utf-8") as fh:
            src = fh.read()
        m_ns = re.search(r"^namespace\s+(\S+)", src, re.M)
        if m_ns is None:
            raise ValueError("lean_namespace_missing")
        ns = m_ns.group(1)
        for m in re.finditer(r"^theorem\s+([A-Za-z0-9_']+)(.*?)\s:=", src, re.M | re.S):
            full = ns + "." + m.group(1)
            stmts[full] = "theorem " + " ".join((m.group(1) + m.group(2)).split())
    return stmts


def run_lean_audit():
    # Fail closed: --check requires a real Lean 4.36.0 toolchain.
    lake = shutil.which("lake")
    if lake is None or shutil.which("lean") is None:
        raise ValueError("lean_toolchain_missing")
    lean_src = HERE
    with open(os.path.join(lean_src, "comparator.json"), "r", encoding="utf-8") as fh:
        comp = json.load(fh)
    if comp.get("enable_nanoda") is not False:
        raise ValueError("comparator_nanoda")
    if comp.get("unpermitted_axiom_hard_error") is not True:
        raise ValueError("comparator_hard_error")
    if comp.get("permitted_axioms") != ["propext", "Quot.sound"]:
        raise ValueError("comparator_permitted_axioms")
    names = comp.get("theorem_names", [])
    bridges = comp.get("bridge_names", [])
    if type(names) is not list or type(bridges) is not list or not names or not bridges:
        raise ValueError("comparator_names_missing")
    # Statement pin: every exported theorem statement must match comparator.
    extracted = extract_theorem_statements()
    pinned = comp.get("theorem_statements", {})
    if type(pinned) is not dict or set(pinned.keys()) != set(names):
        raise ValueError("comparator_statement_pin_keys")
    for nm in names:
        if extracted.get(nm) != pinned[nm]:
            raise ValueError("comparator_statement_pin_mismatch")
    expected = list(names) + list(bridges)
    with open(os.path.join(lean_src, "VerifyAxioms.lean"), "r", encoding="utf-8") as fh:
        vsrc = fh.read()
    prints = re.findall(r"^#print axioms (\S+)$", vsrc, re.M)
    if prints != expected:
        raise ValueError("comparator_print_mismatch")
    with tempfile.TemporaryDirectory() as td:
        dst = os.path.join(td, "lean")
        os.makedirs(dst)
        for name in LEAN_PROJECT_FILES:
            shutil.copy2(os.path.join(lean_src, name), os.path.join(dst, name))
        shutil.copytree(
            os.path.join(lean_src, "TaylorAD"), os.path.join(dst, "TaylorAD")
        )
        version = subprocess.run(
            [lake, "env", "lean", "--version"], cwd=dst, capture_output=True, text=True
        )
        # Strict boundary: the comma rejects 4.36.01 / 4.36.0-<suffix> lookalikes.
        if version.returncode != 0 or re.search(
            r"version 4\.36\.0,", version.stdout + version.stderr
        ) is None:
            raise ValueError("lean_version_mismatch")
        build = subprocess.run(
            [lake, "build"], cwd=dst, capture_output=True, text=True
        )
        if build.returncode != 0:
            raise ValueError("lean_build_failed")
        build_out = build.stdout + build.stderr
        if "warning:" in build_out or "error:" in build_out:
            raise ValueError("lean_warnings")
        ver = subprocess.run(
            [lake, "env", "lean", "VerifyAxioms.lean"],
            cwd=dst,
            capture_output=True,
            text=True,
        )
        if ver.returncode != 0:
            raise ValueError("lean_verify_failed")
        out = ver.stdout + ver.stderr
        if "warning:" in out or "error:" in out:
            raise ValueError("lean_verify_warnings")
        if "Classical.choice" in out or "sorryAx" in out:
            raise ValueError("lean_bad_axiom")
        pat = re.compile(
            r"^'([\w.]+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)$"
        )
        seen = []
        for line in out.splitlines():
            m = pat.match(line.strip())
            if m is None:
                raise ValueError("lean_axiom_line_shape")
            seen.append(m.group(1))
            if m.group(2) is not None:
                axioms = [a.strip() for a in m.group(2).split(",") if a.strip()]
                if not set(axioms).issubset({"propext", "Quot.sound"}):
                    raise ValueError("lean_axiom_allowlist")
        if seen != expected:
            raise ValueError("lean_axiom_set_mismatch")
        return {
            "comparator_theorems": len(names),
            "bridge_theorems": len(bridges),
            "axiom_lines_checked": len(seen),
            "theorem_statements_pinned": len(pinned),
            "lean_version": "4.36.0",
            "build_rc": 0,
            "permitted_axioms": ["propext", "Quot.sound"],
        }


def _must_fail(fn, expected):
    try:
        fn()
    except ValueError as exc:
        return str(exc) == expected
    except Exception:
        return False
    return False


def _must_be_false(v):
    return v is False


def r5_probes():
    good = make_ser(2, 1, 3)
    zero_c0 = make_ser(0, 1, 0)
    probes = []
    probes.append(("div_zero_c0", _must_fail(lambda: ser_div(good, zero_c0), "div_zero_c0")))
    probes.append(("pow_negative", _must_fail(lambda: ser_pow(good, -1), "pow_negative")))
    probes.append(("pow_over_bound", _must_fail(lambda: ser_pow(good, 9), "pow_over_bound")))
    probes.append(("float_coeff", _must_fail(lambda: make_ser(0.1, 0, 0), "non_exact_coeff")))
    probes.append(("str_coeff", _must_fail(lambda: make_ser("0.1", 0, 0), "non_exact_coeff")))
    probes.append(("bool_coeff", _must_fail(lambda: make_ser(True, 0, 0), "non_exact_coeff")))
    probes.append(("unknown_op_exp", _must_fail(lambda: eval_dag(("exp", X), {"x": ser_seed(Fraction(1, 2))}), "dag_unknown_op")))
    probes.append(("unknown_op_sin", _must_fail(lambda: eval_dag(("sin", X), {"x": ser_seed(1)}), "dag_unknown_op")))
    probes.append(("unknown_op_abs", _must_fail(lambda: eval_dag(("abs", X), {"x": ser_seed(0)}), "dag_unknown_op")))
    probes.append(("missing_var", _must_fail(lambda: eval_dag(X, {}), "dag_missing_var")))
    probes.append(("epoch_mismatch", _must_fail(lambda: epoch_combine_mul((1, 2), (1, good), (2, good)), "epoch_mismatch")))
    probes.append(("epoch_not_live", _must_fail(lambda: epoch_require_live((1, 2), 3), "epoch_not_live")))
    probes.append(("epoch_combine_not_live", _must_fail(lambda: epoch_combine_mul((2,), (1, good), (1, good)), "epoch_not_live")))
    probes.append(("epoch_negative", _must_fail(lambda: epoch_lift_const(-1, (1, good)), "epoch_negative")))
    probes.append(("epoch_reuse_issued", _must_fail(lambda: epoch_fresh((1, 2, 5), 5), "issued_not_below_next")))
    probes.append(("epoch_fresh_over", _must_fail(lambda: epoch_fresh((1, 5), 3), "issued_not_below_next")))
    probes.append(("oracle_epoch_reuse", _must_fail(lambda: oracle_epoch_fresh((1, 2, 5), 5), "oracle_issued_not_below_next")))
    bad_mul = (Fraction(10, 1), Fraction(19, 1), Fraction(43, 1))
    probes.append(("corrupt_cauchy", _must_be_false(verify_mul_cert(make_ser(2, 1, 3), make_ser(5, 7, 11), bad_mul))))
    bad_hess = ((Fraction(6, 1), Fraction(5, 1)), (Fraction(4, 1), Fraction(-4, 1)))
    probes.append(("hessian_asymm", _must_be_false(verify_hessian_cert(DAG_F, "x", "y", 1, 2, bad_hess))))
    wrong_hess = ((Fraction(6, 1), Fraction(6, 1)), (Fraction(6, 1), Fraction(-4, 1)))
    probes.append(("hessian_wrong_off", _must_be_false(verify_hessian_cert(DAG_F, "x", "y", 1, 2, wrong_hess))))
    indef = ((Fraction(2, 1), Fraction(3, 1)), (Fraction(3, 1), Fraction(4, 1)))
    probes.append(("schur_indef_not_psd", _must_be_false(schur_psd2(indef))))
    probes.append(("schur_claim_false", _must_be_false(verify_schur_psd_cert(indef, True))))
    asym = ((Fraction(2, 1), Fraction(1, 1)), (Fraction(0, 1), Fraction(2, 1)))
    probes.append(("schur_asymm", _must_fail(lambda: bareiss_pivot2(asym), "mat_not_symmetric")))
    sing = ((Fraction(0, 1), Fraction(1, 1)), (Fraction(1, 1), Fraction(1, 1)))
    probes.append(("schur_singular", _must_fail(lambda: schur_complement2(sing), "schur_singular_pivot")))
    probes.append(("bareiss_nonsquare", _must_fail(lambda: bareiss_det_int(((1, 2, 3), (4, 5, 6))), "bmat_not_square")))
    probes.append(("bareiss_over_bound", _must_fail(lambda: bareiss_det_int(((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))), "bmat_over_bound")))
    probes.append(("bareiss_float", _must_fail(lambda: bareiss_det_int(((0.1, 0), (0, 1))), "bmat_coeff_type")))
    probes.append(("ast_float", _must_fail(lambda: ast_audit_source("x = 1.5\n"), "ast_float_banned")))
    probes.append(("ast_div", _must_fail(lambda: ast_audit_source("x = a / b\n"), "ast_div_banned")))
    probes.append(("ast_pow", _must_fail(lambda: ast_audit_source("x = a ** b\n"), "ast_pow_banned")))
    probes.append(("ast_import", _must_fail(lambda: ast_audit_source("import os\n"), "ast_import_banned")))
    probes.append(("ast_float_name", _must_fail(lambda: ast_audit_source("x = float(1)\n"), "ast_banned_name")))
    probes.append(("ast_pow_builtin", _must_fail(lambda: ast_audit_source("x = pow(a, b)\n"), "ast_banned_name")))
    probes.append(("ast_round", _must_fail(lambda: ast_audit_source("x = round(a)\n"), "ast_banned_name")))
    probes.append(("ast_getattr", _must_fail(lambda: ast_audit_source("x = getattr(a, 'b')\n"), "ast_banned_name")))
    probes.append(("ast_eval", _must_fail(lambda: ast_audit_source("x = eval('1')\n"), "ast_banned_name")))
    probes.append(("ast_floordiv", _must_fail(lambda: ast_audit_source("x = a // b\n"), "ast_floordiv_banned")))
    probes.append(("ast_mod", _must_fail(lambda: ast_audit_source("x = a % b\n"), "ast_mod_banned")))
    probes.append(("ast_namedexpr", _must_fail(lambda: ast_audit_source("y = (x := 1)\n"), "ast_namedexpr_banned")))
    probes.append(("ast_annassign", _must_fail(lambda: ast_audit_source("x: int = 1\n"), "ast_annassign_banned")))
    probes.append(("ast_sys_modules", _must_fail(lambda: ast_audit_source("x = sys.modules\n"), "ast_sys_modules_banned")))
    probes.append(("ast_nested_dunder", _must_fail(lambda: ast_audit_source("x = a.b.__class__\n"), "ast_dunder_banned")))
    probes.append(("guw_same_var", _must_fail(lambda: guw_hessian_dag(DAG_F, "x", "x", 1, 2), "guw_same_var")))
    probes.append(("dir_same_var", _must_fail(lambda: dir_second_deriv_dag(DAG_F, "x", "x", 1, 2, 1, 0), "guw_same_var")))
    probes.append(("oracle_div_zero", _must_fail(lambda: oracle_series_quotient(good, zero_c0), "oracle_div_zero_c0")))
    probes.append(("core_rational_zero_c0", _must_fail(lambda: guw_hessian_dag(DAG_R, "x", "y", 2, 1), "div_zero_c0")))
    probes.append(("oracle_rational_zero_c0", _must_fail(lambda: oracle_gradient_hessian(DAG_R, "x", "y", 2, 1), "oracle_div_zero_c0")))
    probes.append(("ser_wrong_len", _must_fail(lambda: ser_mul((Fraction(1, 1), Fraction(2, 1)), good), "ser_len")))
    probes.append(("dag_bad_len", _must_fail(lambda: eval_dag(("add", X), {"x": good}), "dag_bin_len")))
    failed = [name for name, ok in probes if not ok]
    if failed:
        raise ValueError("r5_probe_accepted:" + ",".join(failed))
    return {"r5_count": len(probes), "r5_names": [n for n, _ in probes]}


def psd_corpus():
    F = Fraction
    raw = (
        ("pd", ((F(4, 1), F(2, 1)), (F(2, 1), F(3, 1))), True, True, (2, 0, 0)),
        ("psd_singular_det0", ((F(1, 1), F(1, 1)), (F(1, 1), F(1, 1))), True, False, (1, 0, 1)),
        ("psd_singular_pivot_a0", ((F(0, 1), F(0, 1)), (F(0, 1), F(1, 1))), True, False, (1, 0, 1)),
        ("psd_zero", ((F(0, 1), F(0, 1)), (F(0, 1), F(0, 1))), True, False, (0, 0, 2)),
        ("psd_frac_pd", ((F(1, 2), F(1, 2)), (F(1, 2), F(1, 1))), True, True, (2, 0, 0)),
        ("neg_a", ((F(-1, 1), F(0, 1)), (F(0, 1), F(1, 1))), False, False, (1, 1, 0)),
        ("neg_a_zero_c", ((F(-1, 1), F(0, 1)), (F(0, 1), F(0, 1))), False, False, (0, 1, 1)),
        ("indef", ((F(2, 1), F(3, 1)), (F(3, 1), F(4, 1))), False, False, (1, 1, 0)),
        ("a0_b_nonzero", ((F(0, 1), F(1, 1)), (F(1, 1), F(1, 1))), False, False, (1, 1, 0)),
        ("neg_c", ((F(1, 1), F(0, 1)), (F(0, 1), F(-1, 1))), False, False, (1, 1, 0)),
        ("neg_def", ((F(-2, 1), F(0, 1)), (F(0, 1), F(-3, 1))), False, False, (0, 2, 0)),
        ("asym", ((F(2, 1), F(1, 1)), (F(0, 1), F(2, 1))), False, False, None),
    )
    out = []
    for label, m, exp_psd, exp_pd, exp_inertia in raw:
        core_psd = schur_psd2(m)
        ora_psd = oracle_psd2(m)
        core_pd = schur_pd2(m)
        if core_psd != ora_psd or core_psd != exp_psd or core_pd != exp_pd:
            raise ValueError("oracle_psd_mismatch")
        if exp_inertia is None:
            inertia = None
            if mat2_symmetric(m):
                raise ValueError("psd_corpus_asym_expected")
        else:
            inertia = schur_inertia2(m)
            if inertia != oracle_inertia2(m) or inertia != exp_inertia:
                raise ValueError("oracle_inertia_mismatch")
            inertia = list(inertia)
        out.append(
            {
                "label": label,
                "matrix": mat_enc(m),
                "psd_core": core_psd,
                "psd_oracle": ora_psd,
                "pd_core": core_pd,
                "inertia": inertia,
            }
        )
    return out


def run_unit_tests():
    # Run the full unit + R5 suite in an isolated interpreter; unittest
    # reports on stderr, so stdout must stay empty and the run must end OK.
    res = subprocess.run(
        [sys.executable, "-I", "-B", os.path.join(HERE, "test_taylor_ad.py")],
        cwd=HERE,
        capture_output=True,
        text=True,
    )
    if res.returncode != 0 or res.stdout != "":
        raise ValueError("unit_tests_failed")
    m = re.search(r"^Ran (\d+) tests", res.stderr, re.M)
    if m is None or not res.stderr.rstrip().endswith("OK"):
        raise ValueError("unit_tests_report_shape")
    return {"unit_tests_run": int(m.group(1)), "unit_tests_rc": 0}


def build_verdict():
    ast_audit_file("taylor_ad_core.py")
    ast_audit_file("oracle_independent.py")
    # univariate rational DAG at x=3: (x+1)/(x-2)
    su = eval_dag(DAG_U, {"x": ser_seed(Fraction(3, 1))})
    ou = oracle_series_quotient(
        (Fraction(4, 1), Fraction(1, 1), Fraction(0, 1)),
        (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1)),
    )
    oe = oracle_eval_series(
        DAG_U,
        "x",
        "y",
        (Fraction(3, 1), Fraction(1, 1), Fraction(0, 1)),
        (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)),
    )
    if su != ou or su != oe:
        raise ValueError("oracle_univariate_mismatch")
    a = make_ser(2, 1, 3)
    b = make_ser(5, 7, 11)
    if ser_mul(a, b) != oracle_series_product(a, b):
        raise ValueError("oracle_mul_mismatch")
    if ser_div(a, b) != oracle_series_quotient(a, b):
        raise ValueError("oracle_div_mismatch")
    cases = []
    for label, dag, x0, y0 in (
        ("f", DAG_F, Fraction(1, 1), Fraction(2, 1)),
        ("g", DAG_G, Fraction(2, 1), Fraction(-1, 1)),
        ("f_frac", DAG_F, Fraction(1, 2), Fraction(3, 4)),
        ("r", DAG_R, Fraction(3, 1), Fraction(1, 1)),
        ("r_frac", DAG_R, Fraction(1, 2), Fraction(3, 4)),
    ):
        h = guw_hessian_dag(dag, "x", "y", x0, y0)
        grad_o, h_o = oracle_gradient_hessian(dag, "x", "y", x0, y0)
        if h != h_o:
            raise ValueError("oracle_hessian_mismatch")
        gx = first_deriv(eval_dag(dag, {"x": make_ser(x0, 1, 0), "y": make_ser(y0, 0, 0)}))
        gy = first_deriv(eval_dag(dag, {"x": make_ser(x0, 0, 0), "y": make_ser(y0, 1, 0)}))
        if (gx, gy) != grad_o:
            raise ValueError("oracle_grad_mismatch")
        cases.append(
            {
                "label": label,
                "point": [q_enc(x0), q_enc(y0)],
                "gradient": [q_enc(gx), q_enc(gy)],
                "hessian": mat_enc(h),
                "hessian_psd_core": schur_psd2(h),
                "hessian_psd_oracle": oracle_psd2(h),
            }
        )
        if cases[-1]["hessian_psd_core"] != cases[-1]["hessian_psd_oracle"]:
            raise ValueError("oracle_psd_mismatch")
    quad_h = guw_hessian_quad(Fraction(3, 1), Fraction(5, 1), Fraction(7, 1))
    psd_m = ((Fraction(4, 1), Fraction(2, 1)), (Fraction(2, 1), Fraction(3, 1)))
    if not schur_psd2(psd_m) or not oracle_psd2(psd_m):
        raise ValueError("psd_witness_failed")
    fresh = epoch_fresh((1, 2, 4, 5), 6)
    if fresh != oracle_epoch_fresh((1, 2, 4, 5), 6):
        raise ValueError("oracle_epoch_mismatch")
    issued_fresh, issued_after, next_after = epoch_issue((1, 2, 4, 5), 6)
    verdict = {
        "study": "taylor-tower-ad-schur-inertia",
        "overall_pass": True,
        "univariate_rational_series_at_3": ser_enc(su),
        "univariate_derivs": [q_enc(first_deriv(su)), q_enc(second_deriv(su))],
        "mul_witness": ser_enc(ser_mul(a, b)),
        "cases": cases,
        "psd_corpus": psd_corpus(),
        "quad_hessian_3_5_7": mat_enc(quad_h),
        "quad_dir_d2_1_1": q_enc(quad_dir_d2(3, 5, 7, 1, 1)),
        "schur_psd_witness": {
            "matrix": mat_enc(psd_m),
            "bareiss_pivot": q_enc(bareiss_pivot2(psd_m)),
            "schur_complement": q_enc(schur_complement2(psd_m)),
            "psd": schur_psd2(psd_m) and oracle_psd2(psd_m),
        },
        "bareiss_det3_witness": bareiss_det_int(((2, 1, 0), (1, 3, 1), (0, 1, 2))),
        "bareiss_singular_witness": bareiss_det_int(((0, 0), (0, 1))),
        "epoch_fresh_witness": fresh,
        "epoch_issue_witness": {
            "fresh": issued_fresh,
            "issued_after": list(issued_after),
            "next_after": next_after,
        },
        "r5": r5_probes(),
        "unit_tests": run_unit_tests(),
        "lean": run_lean_audit(),
        "hashes": all_hashes(),
    }
    return verdict


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Taylor-tower AD, Schur inertia, and epoch-region verifier"
    )
    parser.add_argument("--check", action="store_true", help="Emit deterministic JSON receipt")
    args = parser.parse_args(argv)
    if not args.check:
        parser.print_help()
        return 2
    print(json.dumps(build_verdict(), indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
