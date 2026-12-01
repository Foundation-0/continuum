#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Dedicated boundary and negative-control test suite for verify_pi_dichotomy.py.

Exact Fraction and integer arithmetic ONLY (0 floats, 0 bare asserts, 0 `/` operators).
Runs cleanly under 3x `-I` isolated parity (`-I -B`, `-I -O -B`, `-I -B -W error`).
"""

import sys

sys.dont_write_bytecode = True

import ast
import importlib.util
import json
import os
import tempfile
from fractions import Fraction
from types import SimpleNamespace


class TestFailure(RuntimeError):
    """Explicit test failure (never stripped by -O)."""


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise TestFailure(msg)


def load_verifier():
    here = os.path.dirname(os.path.abspath(__file__))
    vpath = os.path.join(here, "verify_pi_dichotomy.py")
    spec = importlib.util.spec_from_file_location("verify_pi_dichotomy", vpath)
    if spec is None or spec.loader is None:
        raise TestFailure("Unable to load verify_pi_dichotomy.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, vpath


def expect_err(mod, code: str, fn) -> None:
    try:
        fn()
    except mod.VerifierError as exc:
        check(exc.code == code, f"Expected error {code}, got {exc.code}: {exc.message}")
        return
    raise TestFailure(f"Expected VerifierError({code}), but call succeeded")


def test_exact_arithmetic_and_hull(mod) -> None:
    # Exact arithmetic zero guards
    expect_err(mod, "ERR_ZERO_DENOMINATOR", lambda: mod.q_make(1, 0))
    expect_err(mod, "ERR_ZERO_DIVISION", lambda: mod.q_div(Fraction(1), Fraction(0)))
    expect_err(mod, "ERR_Q5_ZERO_INV", lambda: mod.Q5(0, 0).inv())
    expect_err(mod, "ERR_Q25_ZERO_INV", lambda: mod.Q25(0, 0, 0, 0).inv())

    # Hull degenerate and failure cases
    collinear = [mod.zvec(0, 0, 0), mod.zvec(1, 0, 0), mod.zvec(2, 0, 0)]
    check(mod.facet_from_tuple(collinear, frozenset([0, 1, 2]), [], (0, 1, 2)) is None,
          "collinear tuple yields zero normal -> None")

    # k=1 segment with != 2 vertices
    expect_err(mod, "ERR_HULL_SEGMENT", lambda: mod.hull_facets(collinear, [0], [], 1, [set() for _ in range(3)]))

    # Empty / degenerate flat -> no initial facet
    flat_pts = [mod.zvec(0, 0, 0), mod.zvec(1, 0, 0), mod.zvec(2, 0, 0), mod.zvec(3, 0, 0)]
    expect_err(mod, "ERR_HULL_NO_FACET",
               lambda: mod.hull_facets(flat_pts, [0, 1, 2, 3], [], 3, [set() for _ in range(4)]))

    # Ridge pairing validator
    mod.verify_ridge_pairing({frozenset([0, 1]): ["f1", "f2"]})
    expect_err(mod, "ERR_HULL_RIDGE_PAIRING",
               lambda: mod.verify_ridge_pairing({frozenset([0, 1]): ["f1"]}))


def test_ast_and_families(mod, vpath: str) -> None:
    # AST self-hygiene positive and all 3 rejections
    mod.audit_self_ast(vpath)
    with tempfile.TemporaryDirectory() as tmp:
        p_assert = os.path.join(tmp, "bad_assert.py")
        with open(p_assert, "w", encoding="utf-8", newline="\n") as fh:
            fh.write("ass" + "ert True\n")
        expect_err(mod, "ERR_AST_BARE_ASSERT", lambda: mod.audit_self_ast(p_assert))

        p_float = os.path.join(tmp, "bad_float.py")
        with open(p_float, "w", encoding="utf-8", newline="\n") as fh:
            fh.write("x = 1." + "5\n")
        expect_err(mod, "ERR_AST_FLOAT_FOUND", lambda: mod.audit_self_ast(p_float))

        p_div = os.path.join(tmp, "bad_div.py")
        with open(p_div, "w", encoding="utf-8", newline="\n") as fh:
            fh.write("x = 1 " + "/ 2\n")
        expect_err(mod, "ERR_AST_DIV_FOUND", lambda: mod.audit_self_ast(p_div))

    # S^1 Chebyshev & regular families guards
    expect_err(mod, "ERR_S1_NGON", lambda: mod.verify_ngon_chebyshev(((5, 1, 3),)))
    expect_err(mod, "ERR_S1_NGON", lambda: mod.verify_ngon_chebyshev(((3, -1, 2),)))
    expect_err(mod, "ERR_CLASSIFICATION_MISMATCH", lambda: mod.verify_regular_families(6, expected={"alpha": []}))


def test_polytopes_and_v720(mod) -> None:
    s2 = mod.build_s2_polytopes()
    tet_pts, tet_norms = s2["tetrahedron"]
    tet_exp = mod.POLYTOPE_EXPECTED["tetrahedron"]

    # Wrong vertex count
    expect_err(mod, "ERR_POLY_VERTEX_COUNT",
               lambda: mod.verify_polytope("tet_vcount", tet_pts, tet_norms,
                                           (5, 4, 1, tet_exp[3], tet_exp[4], tet_exp[5])))

    # Off-sphere vertex
    bad_sphere = tet_pts[:-1] + [mod.zvec(2, 2, 2)]
    expect_err(mod, "ERR_POLY_NORM",
               lambda: mod.verify_polytope("tet_off_sphere", bad_sphere, tet_norms, tet_exp))

    # Wrong facet count
    expect_err(mod, "ERR_POLY_FACET_COUNT",
               lambda: mod.verify_polytope("tet_facets", tet_pts, tet_norms,
                                           (4, 5, 1, tet_exp[3], tet_exp[4], tet_exp[5])))

    # Facet through origin (zsign(h) == 0 -> kills > vs >= too!)
    origin_face = [mod.zvec(3, 4, 0), mod.zvec(-3, 4, 0), mod.zvec(0, -5, 0), mod.zvec(0, 0, 5)]
    expect_err(mod, "ERR_POLY_ORIGIN_NOT_INTERIOR",
               lambda: mod.verify_polytope("origin_tet", origin_face, [],
                                           (4, 4, 2, mod.q(0), mod.q(1), "Class I")))

    # Wrong facet circumradius types
    expect_err(mod, "ERR_POLY_FACET_TYPES",
               lambda: mod.verify_polytope("tet_types", tet_pts, tet_norms,
                                           (4, 4, 2, tet_exp[3], tet_exp[4], tet_exp[5])))

    # Wrong t_pack, t_cov^2, class
    expect_err(mod, "ERR_POLY_PACK",
               lambda: mod.verify_polytope("tet_pack", tet_pts, tet_norms,
                                           (4, 4, 1, mod.q(0), tet_exp[4], tet_exp[5])))
    expect_err(mod, "ERR_POLY_COVER",
               lambda: mod.verify_polytope("tet_cov", tet_pts, tet_norms,
                                           (4, 4, 1, tet_exp[3], mod.q(0), tet_exp[5])))
    expect_err(mod, "ERR_CLASSIFICATION_MISMATCH",
               lambda: mod.verify_polytope("tet_cls", tet_pts, tet_norms,
                                           (4, 4, 1, tet_exp[3], tet_exp[4], "Class I")))

    # Z[phi] norm obstruction invalid divisor
    expect_err(mod, "ERR_ZPHI_NORM_OBSTRUCTION",
               lambda: mod.verify_zphi_norm_obstruction(2, 3, 5, 2, "bad_div"))
    expect_err(mod, "ERR_ZPHI_NORM_OBSTRUCTION",
               lambda: mod.verify_zphi_norm_obstruction(2, 3, 2, 1, "d_eq_1"))

    # V120 / V600 / V720 guards
    s3 = mod.build_s3_polytopes()
    v120, _ = s3["600-cell V120"]
    _, v120_facets = mod.verify_polytope("600-cell V120", v120, [], mod.POLYTOPE_EXPECTED["600-cell V120"])
    cells = [tuple(sorted(f)) for f in v120_facets]
    v600u = [mod.zvsum([v120[i] for i in c]) for c in cells]

    expect_err(mod, "ERR_H4_COXETER",
               lambda: mod.verify_h4_chamber(v120, v600u, cells[0], expected=((1, 2, 2, 2),) * 4))

    v120_bad = list(v120)
    outside_idx = next(i for i in range(len(v120)) if i not in cells[0])
    v120_bad[outside_idx] = mod.zscale((2, 0), v120_bad[outside_idx])
    expect_err(mod, "ERR_H4_REFLECTION",
               lambda: mod.verify_h4_chamber(v120_bad, v600u, cells[0]))

    # verify_polar_point exceeded & wrong active count
    v_unit = [tuple(mod.to25(c) * mod.Q25(mod.q_make(1, 2)) for c in v) for v in v120]
    expect_err(mod, "ERR_V720_POLAR",
               lambda: mod.verify_polar_point(tuple(x * mod.Q25(2) for x in v_unit[0]), v_unit, 1, "too_big"))
    expect_err(mod, "ERR_V720_FACET",
               lambda: mod.verify_polar_point(v_unit[0], v_unit, 2, "wrong_active"))

    # verify_v720 guards
    v600_scaled = [mod.zscale((2, 0), w) for w in v600u]
    expect_err(mod, "ERR_V720_NORM_RC",
               lambda: mod.verify_v720(v120, v600_scaled, cells[0], 0))
    expect_err(mod, "ERR_H4_CHAMBER_DOM",
               lambda: mod.verify_v720(v120, v600u, cells[0], 1))
    expect_err(mod, "ERR_V720_WINNER",
               lambda: mod.verify_v720(v120, v600u, cells[0], 0, expected_winner="ray_V"))
    expect_err(mod, "ERR_V720_W_MISMATCH",
               lambda: mod.verify_v720(v120, v600u, cells[0], 0, expected_w=mod.Q25(0)))
    expect_err(mod, "ERR_V720_MINPOLY",
               lambda: mod.verify_v720(v120, v600u, cells[0], 0, minpoly=(0, 0, 0, 0, 1)))


def test_ade_leech_and_galois(mod) -> None:
    # Singular matrix & invalid marks
    expect_err(mod, "ERR_SINGULAR_MATRIX", lambda: mod.mat_inv_exact([[1, 1], [1, 1]]))
    expect_err(mod, "ERR_HIGHEST_ROOT", lambda: mod.simply_laced_node_values("A_2_bad", mod.cartan_a(2), [2, 1]))

    # Unique minimum tied & root hole mismatch & pi-rational positive fail
    expect_err(mod, "ERR_E8_UNIQUE_MIN", lambda: mod.verify_unique_minimum([1, 1, 2], 0, "tied"))
    expect_err(mod, "ERR_UNEXPECTED_PI_RATIONAL", lambda: mod.verify_pi_rational_rat_claim(Fraction(1), False, "t=1"))
    expect_err(mod, "ERR_ROOT_HOLE",
               lambda: mod.verify_root_hole(mod.e8_roots(), (2, 0, 0, 0, 0, 0, 0, 0), 4, (240, 4, 15, mod.q_make(2))))

    # ADE parameterized root system guards
    def bad_a(n):
        m = mod.cartan_a(n)
        if n == 2:
            m = [[3, -2], [-2, 3]]
        return m

    def bad_d(n):
        m = mod.cartan_d(n)
        if n == 4:
            m[0][0] = 6
            m[0][1] = -2
            m[1][0] = -2
        return m

    expect_err(mod, "ERR_AN_FORMULA", lambda: mod.verify_ade_root_systems(max_n=4, a_cartan_fn=bad_a))
    expect_err(mod, "ERR_DN_FORMULA", lambda: mod.verify_ade_root_systems(max_n=4, d_cartan_fn=bad_d))
    expect_err(mod, "ERR_CLASSIFICATION_MISMATCH",
               lambda: mod.verify_ade_root_systems(max_n=8, expected_class_i=([2, 3], [3, 4, 8])))
    expect_err(mod, "ERR_EXCEPTIONAL_T2",
               lambda: mod.verify_ade_root_systems(max_n=8, expected_exceptional=(mod.q_make(1), mod.q_make(1), mod.q_make(2), mod.q_make(9, 4))))

    # Golay & Leech guards
    expect_err(mod, "ERR_G24_WEIGHTS", lambda: mod.build_golay24(gen=0))
    expect_err(mod, "ERR_LEECH_DESIGN", lambda: mod.verify_design_moments({0: 10}, 32, 2))
    expect_err(mod, "ERR_LEECH_DESIGN_STRENGTH",
               lambda: mod.verify_design_moments(mod.LEECH_SHELL_HISTOGRAM, 32, 8))

    # eval_leech_design_cert length boundary (6 passes, 7 fails) & zero expectation boundary
    check(mod.eval_leech_design_cert([0, -1, -1, 12, 20, 0]) > 0, "len == 6 passes")
    expect_err(mod, "ERR_DESIGN_DEGREE", lambda: mod.eval_leech_design_cert([0] * 7))
    expect_err(mod, "ERR_DESIGN_CERT_NONPOSITIVE", lambda: mod.eval_leech_design_cert([0]))

    # verify_leech_point & decoupling boundary (1 fails, 3/2 passes, 2 fails)
    golay = mod.build_golay24()
    expect_err(mod, "ERR_LEECH_POINT",
               lambda: mod.verify_leech_point(golay, [4] + [0] * 23, 16, (16, 47, mod.q_make(2))))
    expect_err(mod, "ERR_LEECH_DECOUPLING_VIOLATION",
               lambda: mod.verify_leech_decoupling_claim(Fraction(1)))
    check(mod.verify_leech_decoupling_claim(Fraction(3, 2)) == Fraction(3, 2), "3/2 passes")
    expect_err(mod, "ERR_LEECH_HIST", lambda: mod.verify_leech_decoupling(expected_hist={0: 1}))
    expect_err(mod, "ERR_LEECH_CERT_VALUE", lambda: mod.verify_leech_decoupling(expected_cert=Fraction(1)))

    # Galois witness guards
    expect_err(mod, "ERR_GALOIS_MINPOLY",
               lambda: mod.verify_galois_witness(mod.ZSqrt2(-1, 1), 1, -1, -2, 2, 0, "bad_poly"))
    expect_err(mod, "ERR_GALOIS_INTERVAL",
               lambda: mod.verify_galois_witness(mod.ZSqrt2(-1, 1), 2, -1, 1, 2, 0, "bad_interval"))


def test_lean_audit_and_controls(mod) -> None:
    # strip_lean_comments positive + error cases + string EOF boundary
    stripped = mod.strip_lean_comments('theorem a : /- outer /- inner -/\n -/ "--" -- cmt\n True := trivial\n')
    check("theorem a" in stripped and "inner" not in stripped and "cmt" not in stripped, "nested comment strip")
    expect_err(mod, "ERR_LEAN_UNTERMINATED_COMMENT", lambda: mod.strip_lean_comments("/- unclosed"))
    expect_err(mod, "ERR_LEAN_UNTERMINATED_STRING", lambda: mod.strip_lean_comments('"'))
    expect_err(mod, "ERR_LEAN_UNTERMINATED_STRING", lambda: mod.strip_lean_comments('"abc'))

    # extract_public_theorems & parse_and_validate_axiom_output errors
    expect_err(mod, "ERR_LEAN_SCOPE", lambda: mod.extract_public_theorems("end Stray\n"))
    expect_err(mod, "ERR_AXIOM_OUTPUT_UNPARSED", lambda: mod.parse_and_validate_axiom_output("not valid axiom line\n"))

    # expect_failure errors
    expect_err(mod, "ERR_CONTROL_UNEXPECTED_PASS", lambda: mod.expect_failure("NOP", "ERR_X", lambda: None))
    expect_err(mod, "ERR_CONTROL_WRONG_CODE",
               lambda: mod.expect_failure("WRONG", "ERR_A", lambda: mod.check_cond(False, "ERR_B", "b")))

    # audit_lean_project comprehensive temp-dir tests with fast mock run_cmd
    with tempfile.TemporaryDirectory() as tmp:
        def write_valid_tree(cheb_src="namespace PiDichotomy.Chebyshev\ntheorem t1 : True := trivial\nend PiDichotomy.Chebyshev\n",
                             ax_src="#print axioms PiDichotomy.Chebyshev.t1\n",
                             tc="leanprover/lean4:v4.36.0",
                             manifest=None,
                             lakefile='name = "PiDichotomy"\nversion = "0.1.0"\n'):
            os.makedirs(os.path.join(tmp, "PiDichotomy"), exist_ok=True)
            with open(os.path.join(tmp, "lean-toolchain"), "w", encoding="utf-8") as fh:
                fh.write(tc + "\n")
            if manifest is None:
                manifest = {"version": 7, "packagesDir": ".lake/packages", "packages": [], "name": "PiDichotomy"}
            with open(os.path.join(tmp, "lake-manifest.json"), "w", encoding="utf-8") as fh:
                json.dump(manifest, fh)
            with open(os.path.join(tmp, "lakefile.toml"), "w", encoding="utf-8") as fh:
                fh.write(lakefile)
            with open(os.path.join(tmp, "PiDichotomy.lean"), "w", encoding="utf-8") as fh:
                fh.write("import PiDichotomy.ChebyshevObstruction\n")
            for rel in mod.LEAN_MODULES:
                body = cheb_src if rel.endswith("ChebyshevObstruction.lean") else ""
                with open(os.path.join(tmp, rel), "w", encoding="utf-8") as fh:
                    fh.write(body)
            with open(os.path.join(tmp, "VerifyAxioms.lean"), "w", encoding="utf-8") as fh:
                fh.write(ax_src)

        # Missing file before tree is written
        expect_err(mod, "ERR_MISSING_LEAN_FILE", lambda: mod.audit_lean_project(tmp, live_lean=False))

        write_valid_tree(tc="leanprover/lean4:v4.0.0")
        expect_err(mod, "ERR_LEAN_TOOLCHAIN", lambda: mod.audit_lean_project(tmp, live_lean=False))

        write_valid_tree(manifest={"packages": [{"name": "mathlib"}], "name": "PiDichotomy"})
        expect_err(mod, "ERR_LEAN_DEPS", lambda: mod.audit_lean_project(tmp, live_lean=False))

        write_valid_tree(lakefile='name = "PiDichotomy"\nrequire mathlib\n')
        expect_err(mod, "ERR_LEAN_DEPS", lambda: mod.audit_lean_project(tmp, live_lean=False))

        write_valid_tree(cheb_src="theorem t1 : True := sor" + "ry\n")
        expect_err(mod, "ERR_FORBIDDEN_LEAN_TOKEN", lambda: mod.audit_lean_project(tmp, live_lean=False))

        write_valid_tree(cheb_src="theorem t1 : True := trivial\ntheorem t1 : True := trivial\n")
        expect_err(mod, "ERR_LEAN_DUPLICATE_THEOREM", lambda: mod.audit_lean_project(tmp, live_lean=False))

        write_valid_tree(ax_src="#print axioms PiDichotomy.Chebyshev.other\n")
        expect_err(mod, "ERR_AXIOM_AUDIT_SET_MISMATCH", lambda: mod.audit_lean_project(tmp, live_lean=False))

        # Valid static tree -> test live runner failures & success
        write_valid_tree()

        def mk_runner(b_rc=0, b_out="", b_err="", a_rc=0, a_out="'PiDichotomy.Chebyshev.t1' does not depend on any axioms\n", a_err=""):
            def _run(cmd, cwd):
                if cmd == ["lake", "build"]:
                    return b_rc, b_out, b_err
                return a_rc, a_out, a_err
            return _run

        expect_err(mod, "ERR_LAKE_BUILD_FAILED", lambda: mod.audit_lean_project(tmp, True, mk_runner(b_rc=1, b_err="fail")))
        expect_err(mod, "ERR_LEAN_BUILD_WARNING", lambda: mod.audit_lean_project(tmp, True, mk_runner(b_out="warning: unused")))
        expect_err(mod, "ERR_VERIFY_AXIOMS_FAILED", lambda: mod.audit_lean_project(tmp, True, mk_runner(a_rc=1, a_err="fail")))
        expect_err(mod, "ERR_AXIOM_AUDIT_SET_MISMATCH",
                   lambda: mod.audit_lean_project(tmp, True, mk_runner(a_out="'PiDichotomy.Chebyshev.other' does not depend on any axioms\n")))

        ok = mod.audit_lean_project(tmp, True, mk_runner())
        check(ok["theorems_audited"] == 1 and ok["axiom_sets"] == {"[]": 1}, "live mock audit pass")


def test_self_hygiene() -> None:
    here = os.path.abspath(__file__)
    with open(here, "r", encoding="utf-8", newline="") as fh:
        src = fh.read()
    check("\r" not in src, "CR forbidden")
    tree = ast.parse(src, filename=here)
    for node in ast.walk(tree):
        check(not isinstance(node, ast.Assert), f"bare assert at line {getattr(node, 'lineno', 0)}")
        check(not (isinstance(node, ast.Constant) and isinstance(node.value, float)),
              f"float literal at line {getattr(node, 'lineno', 0)}")
        check(not isinstance(node, ast.Div), f"true division at line {getattr(node, 'lineno', 0)}")


def main() -> int:
    test_self_hygiene()
    mod, vpath = load_verifier()
    # Run full production main in static mode (exercises all positive checks + 10 negative controls)
    check(mod.main(argv=["--static-lean"]) == 0, "production static main pass")
    test_exact_arithmetic_and_hull(mod)
    test_ast_and_families(mod, vpath)
    test_polytopes_and_v720(mod)
    test_ade_leech_and_galois(mod)
    test_lean_audit_and_controls(mod)
    return 0


if __name__ == "__main__":
    sys.exit(main())
