"""Dedicated boundary and negative-control test suite for verify_schur_steklov.py.

Exact fractions.Fraction and int arithmetic ONLY (0 float, 0 bare assert; both self-checked via AST).
Imports verify_schur_steklov.py via importlib so isolated mode (`python3 -I -B`) works cleanly.
"""

import sys

sys.dont_write_bytecode = True

import ast
import importlib.util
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
    vpath = os.path.join(here, "verify_schur_steklov.py")
    spec = importlib.util.spec_from_file_location("verify_schur_steklov", vpath)
    if spec is None or spec.loader is None:
        raise TestFailure("Unable to load verify_schur_steklov.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, vpath


def expect_err(mod, code: str, fn) -> None:
    try:
        fn()
    except mod.VerifyError as exc:
        check(exc.code == code, f"Expected error {code}, got {exc.code}: {exc.detail}")
        return
    raise TestFailure(f"Expected VerifyError({code}), but call succeeded")


def test_core_and_poly(mod) -> None:
    # require & require_exact_q
    mod.require(True, "UNUSED", "ok")
    expect_err(mod, "NON_BOOL_CONDITION", lambda: mod.require(1, "X", "not bool"))
    expect_err(mod, "CUSTOM_FAIL", lambda: mod.require(False, "CUSTOM_FAIL", "false"))
    check(mod.require_exact_q(3, "i") == Fraction(3), "int -> Fraction")
    check(mod.require_exact_q(Fraction(2, 5), "q") == Fraction(2, 5), "Fraction passthrough")
    expect_err(mod, "EXACT_Q_TYPE_ERROR", lambda: mod.require_exact_q("1", "str"))

    # poly_divmod / poly_exact_div / poly_inv_mod / cyclotomic_poly
    expect_err(mod, "POLY_DIV_ZERO", lambda: mod.poly_divmod([Fraction(1)], [Fraction(0)]))
    q = mod.poly_exact_div([Fraction(-1), Fraction(0), Fraction(1)], [Fraction(-1), Fraction(1)])
    check(q == [Fraction(1), Fraction(1)], "exact poly div")
    expect_err(
        mod,
        "POLY_EXACT_DIV_ERR",
        lambda: mod.poly_exact_div([Fraction(1), Fraction(0), Fraction(1)], [Fraction(0), Fraction(1)]),
    )
    expect_err(
        mod,
        "POLY_NOT_INVERTIBLE",
        lambda: mod.poly_inv_mod([Fraction(0), Fraction(1)], [Fraction(0), Fraction(0), Fraction(1)]),
    )
    check(mod.cyclotomic_poly(1) == [Fraction(-1), Fraction(1)], "Phi_1 boundary n=1")
    expect_err(mod, "INVALID_CYCLOTOMIC_N", lambda: mod.cyclotomic_poly(0))
    expect_err(mod, "INVALID_CYCLOTOMIC_N", lambda: mod.cyclotomic_poly("2"))


def test_part_a(mod) -> None:
    # Polynomial identities boundary M=1 and negative controls
    mod.verify_poly_identities_for_m(1)
    expect_err(mod, "INVALID_M", lambda: mod.verify_poly_identities_for_m(0))
    expect_err(mod, "INVALID_M", lambda: mod.verify_poly_identities_for_m("2"))
    expect_err(mod, "ODD_POLY_ID_FAIL", lambda: mod.verify_poly_identities_for_m(3, h_coeffs=[Fraction(0)]))
    expect_err(mod, "SCHUR_POLY_ID_FAIL", lambda: mod.verify_poly_identities_for_m(3, k_coeffs=[Fraction(0)]))
    expect_err(mod, "FAULHABER_FAIL", lambda: mod.verify_poly_identities_for_m(3, faul_rhs=999))

    # build_ring_cyclotomic boundary N=2 and rejections
    phi2, gs2 = mod.build_ring_cyclotomic(2)
    s2 = mod.verify_ring_sum_and_spectrum(2, phi2, gs2, Fraction(1))
    check(s2 == [[Fraction(3, 2)]], "N=2 boundary")
    expect_err(mod, "EVEN_N_REQUIRED", lambda: mod.build_ring_cyclotomic(0))
    expect_err(mod, "EVEN_N_REQUIRED", lambda: mod.build_ring_cyclotomic(1))
    expect_err(mod, "EVEN_N_REQUIRED", lambda: mod.build_ring_cyclotomic(3))
    expect_err(mod, "EVEN_N_REQUIRED", lambda: mod.build_ring_cyclotomic("4"))

    # Schur diagonal, Schur eigenvalue, odd rationality, Galois descent, strict set, S12 vector
    phi12, gs12 = mod.build_ring_cyclotomic(12)
    s12 = mod.verify_ring_sum_and_spectrum(12, phi12, gs12, Fraction(36))
    s12_bad_diag = [[Fraction(1)]] + s12[1:]
    expect_err(mod, "SCHUR_DIAG_MISMATCH", lambda: mod.verify_schur_row_properties(12, phi12, s12_bad_diag))
    s12_bad_off = [s12[0], [Fraction(0)]] + s12[2:]
    expect_err(mod, "SCHUR_EIGENVALUE_MISMATCH", lambda: mod.verify_schur_row_properties(12, phi12, s12_bad_off))

    check(mod.verify_odd_ring_rationality(12, gs12, False) is False, "A12 irrational")
    expect_err(mod, "A_RATIONALITY_MISMATCH", lambda: mod.verify_odd_ring_rationality(12, gs12, True))
    expect_err(mod, "A_RATIONALITY_MISMATCH", lambda: mod.verify_odd_ring_rationality(2, gs2, False))

    mod.verify_galois_descent_claim(12, s12, True)
    expect_err(mod, "GALOIS_DESCENT_UNEXPECTED_RATIONAL", lambda: mod.verify_galois_descent_claim(12, s12, False))

    mod.verify_strict_descent_set([8, 12], [8, 12])
    expect_err(mod, "STRICT_DESCENT_SET_MISMATCH", lambda: mod.verify_strict_descent_set([8], [8, 12]))

    mod.verify_s12_exact_vector(s12, mod.EXPECTED_S12)
    expect_err(mod, "SCHUR_S12_LEN_MISMATCH", lambda: mod.verify_s12_exact_vector(s12, mod.EXPECTED_S12[:-1]))
    expect_err(mod, "SCHUR_S12_ENTRY_MISMATCH", lambda: mod.verify_s12_exact_vector(s12_bad_off, mod.EXPECTED_S12))

    # Full Part A positive verification
    res_a = mod.verify_part_a()
    check(res_a["strict_galois_descent_N"] == [8, 12], "Part A strict descent")


def test_part_b(mod) -> None:
    # has_exact_cheb_order boundaries (M=1, q=1 pass; M=0, q=0 fail; non-root; non-minimal)
    check(mod.has_exact_cheb_order(1, 2, 1) is True, "exact cheb order M=1, q=1")
    check(mod.has_exact_cheb_order(0, 2, 1) is False, "M=0 rejected")
    check(mod.has_exact_cheb_order(1, 2, 0) is False, "q=0 rejected")
    check(mod.has_exact_cheb_order(2, 0, 1) is False, "non-root rejected")
    check(mod.has_exact_cheb_order(2, 2, 1) is False, "non-minimal order rejected")
    expect_err(mod, "NIVEN_SCAN_MISMATCH", lambda: mod.verify_niven_scan([(1, 2, 1)], max_q=2, max_abs_p=2, max_m=6))

    # certified_sin_sq_enclosure: domain/terms guards, exact Leibniz partial sums, ordering
    expect_err(mod, "SINSQ_ENCLOSURE_DOMAIN", lambda: mod.certified_sin_sq_enclosure(Fraction(0)))
    expect_err(mod, "SINSQ_ENCLOSURE_DOMAIN", lambda: mod.certified_sin_sq_enclosure(Fraction(3)))
    expect_err(mod, "SINSQ_ENCLOSURE_TERMS", lambda: mod.certified_sin_sq_enclosure(Fraction(1), terms=0))
    t1 = Fraction(1, 2)
    s1 = t1
    s2 = t1 - t1 * t1 / Fraction(3)
    s3 = s2 + Fraction(2, 45) * t1 ** 3
    check(mod.certified_sin_sq_enclosure(t1, terms=1) == (s2, s1), "terms=1 enclosure is [S_2, S_1]")
    check(mod.certified_sin_sq_enclosure(t1, terms=2) == (s2, s3), "terms=2 enclosure is [S_2, S_3]")
    lo12, hi12 = mod.certified_sin_sq_enclosure(Fraction(12, 5))
    check(lo12 < hi12 and s2 > 0, "default enclosure is non-degenerate")
    check(hi12 - lo12 < Fraction(1, 10 ** 6), "default enclosure is tight at t=12/5")
    check(mod._factorial(0) == 1 and mod._factorial(1) == 1 and mod._factorial(5) == 120, "factorial")

    # verify_sinsq_bracket exact boundaries (lo == s and s == hi) + negatives
    t0 = Fraction(1, 2)
    lo_s = t0 * (Fraction(1) - t0 / Fraction(3))
    hi_s = t0 * (Fraction(1) - t0 / Fraction(3) + Fraction(2, 45) * t0 * t0)
    mod.verify_sinsq_bracket(t0, lo_s)
    mod.verify_sinsq_bracket(t0, hi_s)
    expect_err(mod, "SINSQ_BRACKET_FAIL", lambda: mod.verify_sinsq_bracket(t0, lo_s - Fraction(1, 1000)))
    expect_err(mod, "SINSQ_BRACKET_FAIL", lambda: mod.verify_sinsq_bracket(t0, hi_s + Fraction(1, 1000)))

    # verify_steklov_defect_ratio exact boundaries (t=0, t=3, s=0, ratio==lo, ratio==hi) + negatives
    expect_err(mod, "STEKLOV_T_DOMAIN", lambda: mod.verify_steklov_defect_ratio(Fraction(0), Fraction(1), Fraction(1, 3)))
    expect_err(mod, "STEKLOV_T_DOMAIN", lambda: mod.verify_steklov_defect_ratio(Fraction(3), Fraction(1), Fraction(1, 3)))
    expect_err(mod, "STEKLOV_S_POS", lambda: mod.verify_steklov_defect_ratio(Fraction(1), Fraction(0), Fraction(1, 3)))
    # At t=1, lower_coeff=1/3: lo = 4/3, hi = 3/2 -> s=3/4 gives ratio=lo; s=2/3 gives ratio=hi
    mod.verify_steklov_defect_ratio(Fraction(1), Fraction(3, 4), Fraction(1, 3))
    mod.verify_steklov_defect_ratio(Fraction(1), Fraction(2, 3), Fraction(1, 3))
    expect_err(mod, "STEKLOV_SANDWICH_VIOLATION", lambda: mod.verify_steklov_defect_ratio(Fraction(1), Fraction(4, 5), Fraction(1, 3)))
    expect_err(mod, "STEKLOV_SANDWICH_VIOLATION", lambda: mod.verify_steklov_defect_ratio(Fraction(1), Fraction(1, 2), Fraction(1, 3)))

    # verify_pi_riesz_envelope exact endpoints pi_lo and pi_hi + negatives
    mod.verify_pi_riesz_envelope(Fraction(223, 71), 1)
    mod.verify_pi_riesz_envelope(Fraction(22, 7), 1)
    expect_err(mod, "PI_SANDWICH_FAIL", lambda: mod.verify_pi_riesz_envelope(Fraction(222, 71), 1))
    expect_err(mod, "PI_SANDWICH_FAIL", lambda: mod.verify_pi_riesz_envelope(Fraction(23, 7), 1))
    expect_err(mod, "RIESZ_ENVELOPE_FAIL", lambda: mod.verify_pi_riesz_envelope(Fraction(355, 113), 1, Fraction(0)))
    expect_err(mod, "RIESZ_ENVELOPE_FAIL", lambda: mod.verify_pi_riesz_envelope(Fraction(355, 113), 1, Fraction(1)))

    # verify_schur_symbol_defect exact boundaries (diff == 1/(2M) pass; diff == 1/M fail)
    mod.verify_schur_symbol_defect(4, 0, diff_override=Fraction(1, 8))
    expect_err(mod, "SCHUR_SYMBOL_CONV_FAIL", lambda: mod.verify_schur_symbol_defect(4, 0, diff_override=Fraction(1, 4)))
    expect_err(mod, "SCHUR_SYMBOL_CONV_FAIL", lambda: mod.verify_schur_symbol_defect(4, 0, diff_override=Fraction(0)))

    # verify_euler_odd_basel_k exact boundaries (partial == lo_b fail; partial == hi_b fail)
    pi_lo = Fraction(223, 71)
    pi_hi = Fraction(22, 7)
    lo_b1 = (pi_lo * pi_lo / Fraction(8)) * Fraction(1, 2)
    hi_b = pi_hi * pi_hi / Fraction(8)
    expect_err(mod, "EULER_BASEL_SANDWICH_FAIL", lambda: mod.verify_euler_odd_basel_k(1, partial_override=lo_b1))
    expect_err(mod, "EULER_BASEL_SANDWICH_FAIL", lambda: mod.verify_euler_odd_basel_k(1, partial_override=hi_b))

    # Full Part B positive verification
    res_b = mod.verify_part_b()
    check(len(res_b["niven_hits"]) == 5, "Part B 5 Niven hits")


def test_part_c_and_controls(mod) -> None:
    pts = mod.standard_a2_boundary_points(4)
    expect_err(mod, "A2_CEX_INVALID", lambda: mod.verify_a2_counterexample(Fraction(-1), pts))

    # j_inv_sqrt_1_minus guard
    bad_x = mod.j_const([Fraction(1)])
    expect_err(mod, "INVSQRT_CONST_NONZERO", lambda: mod.j_inv_sqrt_1_minus(bad_x))

    # verify_a12_jet_diff low-order dq/dp guards
    dq_ok, dp_ok = mod.verify_a12_7jet_instance(
        mod.BENCH_J_POLY, Fraction(5), Fraction(0), Fraction(7), Fraction(3), mod.BENCH_MODES
    )
    dq_bad = [x[:] for x in dq_ok]
    dq_bad[2] = [Fraction(1)]
    expect_err(
        mod,
        "A12_LOW_ORDER_DQ_NONZERO",
        lambda: mod.verify_a12_jet_diff(dq_bad, dp_ok, mod.BENCH_J_POLY, Fraction(3), Fraction(-7)),
    )
    dp_bad = [x[:] for x in dp_ok]
    dp_bad[3] = [Fraction(1)]
    expect_err(
        mod,
        "A12_LOW_ORDER_DP_NONZERO",
        lambda: mod.verify_a12_jet_diff(dq_ok, dp_bad, mod.BENCH_J_POLY, Fraction(3), Fraction(-7)),
    )

    # verify_a12_quartic_pair guards
    dq_b, dp_b = mod.verify_a12_7jet_instance(
        mod.BENCH_J_POLY, Fraction(5), Fraction(0), Fraction(19), Fraction(3), mod.BENCH_MODES
    )
    q_aff, _ = mod.solve_a12_ode_7jet(
        mod.BENCH_J_POLY, Fraction(5), Fraction(0), Fraction(0), Fraction(3), mod.BENCH_MODES, affine=True
    )
    dq_leak = [x[:] for x in dq_b]
    dq_leak[6] = mod.poly_add(dq_leak[6], [Fraction(1)])
    expect_err(
        mod,
        "A12_QUARTIC_LEAK_DQ",
        lambda: mod.verify_a12_quartic_pair(dq_ok, dp_ok, dq_leak, dp_b, q_aff[2], Fraction(12)),
    )
    dp_leak = [x[:] for x in dp_b]
    dp_leak[5] = mod.poly_add(dp_leak[5], [Fraction(1)])
    expect_err(
        mod,
        "A12_QUARTIC_LEAK_DP",
        lambda: mod.verify_a12_quartic_pair(dq_ok, dp_ok, dq_b, dp_leak, q_aff[2], Fraction(12)),
    )
    expect_err(
        mod,
        "A12_QUARTIC_ALPHA7_SHIFT_ERR",
        lambda: mod.verify_a12_quartic_pair(dq_ok, dp_ok, dq_b, dp_b, q_aff[2], Fraction(13)),
    )

    # verify_a12_variational_identities guards
    g_poly = [Fraction(-1), Fraction(2), Fraction(1)]
    expect_err(
        mod,
        "A12_CHI_ODE_FAIL",
        lambda: mod.verify_a12_variational_identities(mod.BENCH_J_POLY, g_poly, chi_override=[Fraction(1)]),
    )
    expect_err(
        mod,
        "A12_CHI_ODE_FAIL",
        lambda: mod.verify_a12_variational_identities(
            mod.BENCH_J_POLY,
            g_poly,
            chi_override=mod.poly_add(
                [Fraction(1)],
                mod.poly_sub(
                    mod.poly_scale(Fraction(2), mod.poly_integ(mod.poly_mul([Fraction(0), Fraction(1)], mod.BENCH_J_POLY))),
                    mod.poly_mul([Fraction(0), Fraction(0), Fraction(1)], mod.BENCH_J_POLY),
                ),
            ),
        ),
    )
    expect_err(
        mod,
        "A12_LG_DERIV_FAIL",
        lambda: mod.verify_a12_variational_identities(mod.BENCH_J_POLY, g_poly, lg_override=[Fraction(0)]),
    )

    # expect_fail guards
    expect_err(mod, "CONTROL_NOT_REJECTED", lambda: mod.expect_fail("SOME_CODE", lambda: None))
    expect_err(
        mod,
        "CONTROL_WRONG_ERROR_CODE",
        lambda: mod.expect_fail("EXPECTED_CODE", lambda: mod.require(False, "OTHER_CODE", "wrong")),
    )

    # Full Part C and all 10 built-in negative perturbation controls
    res_c = mod.verify_part_c()
    check(res_c["a12_quartic_enters_dp_order"] == 7, "Part C quartic order 7")
    controls = mod.run_negative_controls()
    check(len(controls) == 10, f"Expected 10 negative controls, got {len(controls)}")


def test_audits(mod, vpath: str) -> None:
    # Self-AST exact-Q audit on real verifier + all 4 rejection branches
    mod.audit_self_exact_q(vpath)
    with tempfile.TemporaryDirectory() as tmp:
        p_crlf = os.path.join(tmp, "crlf.py")
        with open(p_crlf, "wb") as fh:
            fh.write(b"x = 1\r\n")
        expect_err(mod, "CRLF_FORBIDDEN", lambda: mod.audit_self_exact_q(p_crlf))

        p_assert = os.path.join(tmp, "bad_assert.py")
        with open(p_assert, "w", encoding="utf-8", newline="\n") as fh:
            fh.write("ass" + "ert True\n")
        expect_err(mod, "BARE_ASSERT_FORBIDDEN", lambda: mod.audit_self_exact_q(p_assert))

        p_float = os.path.join(tmp, "bad_float.py")
        with open(p_float, "w", encoding="utf-8", newline="\n") as fh:
            fh.write("x = 1." + "5\n")
        expect_err(mod, "FLOAT_LITERAL_FORBIDDEN", lambda: mod.audit_self_exact_q(p_float))

        p_banned = os.path.join(tmp, "bad_name.py")
        with open(p_banned, "w", encoding="utf-8", newline="\n") as fh:
            fh.write("x = ev" + "al('1')\n")
        expect_err(mod, "BANNED_NAME_FORBIDDEN", lambda: mod.audit_self_exact_q(p_banned))

    # strip_lean_comments positive (nested + string + line comment) and unclosed error
    cleaned = mod.strip_lean_comments('theorem t : /- outer /- inner -/\n -/ "--" -- cmt\n')
    check("theorem t" in cleaned and "inner" not in cleaned and "cmt" not in cleaned, "comment strip")
    expect_err(mod, "UNCLOSED_LEAN_COMMENT", lambda: mod.strip_lean_comments("/- unclosed"))

    # audit_live_lean with synthetic temp dir + fast mock runner covering EVERY branch & boundary
    with tempfile.TemporaryDirectory() as tmp:
        mod_rel = "Mod.lean"
        ax_rel = "VerifyAxioms.lean"
        mod_path = os.path.join(tmp, mod_rel)
        ax_path = os.path.join(tmp, ax_rel)
        lean_files = [mod_rel, ax_rel]
        mod_specs = [("Demo.Mod", mod_rel)]

        # 1. Missing file
        expect_err(mod, "MISSING_LEAN_FILE", lambda: mod.audit_live_lean(tmp, lean_files=lean_files, module_specs=mod_specs))

        # 2. CRLF in Lean file
        with open(mod_path, "wb") as fh:
            fh.write(b"theorem t1 : True := trivial\r\n")
        with open(ax_path, "wb") as fh:
            fh.write(b"#print axioms Demo.Mod.t1\n")
        expect_err(mod, "LEAN_CRLF_FORBIDDEN", lambda: mod.audit_live_lean(tmp, lean_files=lean_files, module_specs=mod_specs))

        # 3. Banned token (unsafe)
        with open(mod_path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write("unsafe def bad : Nat := 0\ntheorem t1 : True := trivial\n")
        expect_err(mod, "LEAN_BANNED_TOKEN", lambda: mod.audit_live_lean(tmp, lean_files=lean_files, module_specs=mod_specs))

        # 3b. Extended banned tokens (#eval, open Classical, Std/Lake imports)
        for bad_src in (
            "#eval (1 : Nat)\ntheorem t1 : True := trivial\n",
            "open Classical\ntheorem t1 : True := trivial\n",
            "import Std\ntheorem t1 : True := trivial\n",
            "import Lake\ntheorem t1 : True := trivial\n",
        ):
            with open(mod_path, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(bad_src)
            expect_err(mod, "LEAN_BANNED_TOKEN", lambda: mod.audit_live_lean(tmp, lean_files=lean_files, module_specs=mod_specs))

        # 4. Zero exported theorems (boundary len == 0)
        with open(mod_path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write("def helper : Nat := 1\n")
        expect_err(mod, "NO_EXPORTED_THEOREMS", lambda: mod.audit_live_lean(tmp, lean_files=lean_files, module_specs=mod_specs))

        # 5. Valid single-theorem file (boundary len == 1 kills >= 1 -> > 1!)
        with open(mod_path, "w", encoding="utf-8", newline="\n") as fh:
            fh.write("theorem t1 : True := trivial\n")

        def mk_runner(build_rc: int, ax_rc: int, ax_stdout: str):
            def _run(cmd, cwd, capture_output, text, check):
                if cmd == ["lake", "build"]:
                    return SimpleNamespace(returncode=build_rc, stdout="", stderr="build fail")
                return SimpleNamespace(returncode=ax_rc, stdout=ax_stdout, stderr="ax fail")
            return _run

        # Valid: 0 axioms
        out_ok0 = mod.audit_live_lean(
            tmp,
            run_cmd=mk_runner(0, 0, "'Demo.Mod.t1' does not depend on any axioms\n"),
            lean_files=lean_files,
            module_specs=mod_specs,
        )
        check(out_ok0["audited_theorem_count"] == 1, "audited count == 1")

        # Valid: permitted axioms [propext, Quot.sound]
        out_ok2 = mod.audit_live_lean(
            tmp,
            run_cmd=mk_runner(0, 0, "'Demo.Mod.t1' depends on axioms: [propext, Quot.sound]\n"),
            lean_files=lean_files,
            module_specs=mod_specs,
        )
        check(out_ok2["unique_axioms_used"] == ["Quot.sound", "propext"], "permitted axioms")

        # Failed lake build
        expect_err(
            mod,
            "LAKE_BUILD_FAILED",
            lambda: mod.audit_live_lean(tmp, run_cmd=mk_runner(1, 0, ""), lean_files=lean_files, module_specs=mod_specs),
        )
        # Failed VerifyAxioms
        expect_err(
            mod,
            "VERIFY_AXIOMS_FAILED",
            lambda: mod.audit_live_lean(tmp, run_cmd=mk_runner(0, 1, ""), lean_files=lean_files, module_specs=mod_specs),
        )
        # Forbidden axiom (Classical.choice)
        expect_err(
            mod,
            "FORBIDDEN_AXIOM_DETECTED",
            lambda: mod.audit_live_lean(
                tmp,
                run_cmd=mk_runner(0, 0, "'Demo.Mod.t1' depends on axioms: [propext, Classical.choice]\n"),
                lean_files=lean_files,
                module_specs=mod_specs,
            ),
        )
        # Unexpected stdout line
        expect_err(
            mod,
            "UNEXPECTED_AXIOM_OUTPUT",
            lambda: mod.audit_live_lean(
                tmp,
                run_cmd=mk_runner(0, 0, "garbage output line\n"),
                lean_files=lean_files,
                module_specs=mod_specs,
            ),
        )
        # Missing/extra theorem set mismatch
        expect_err(
            mod,
            "THEOREM_SET_MISMATCH",
            lambda: mod.audit_live_lean(
                tmp,
                run_cmd=mk_runner(0, 0, "'Demo.Mod.other' does not depend on any axioms\n"),
                lean_files=lean_files,
                module_specs=mod_specs,
            ),
        )


def test_self_no_bare_assert_no_float() -> None:
    here = os.path.abspath(__file__)
    with open(here, "r", encoding="utf-8", newline="") as fh:
        src = fh.read()
    check("\r" not in src, "test script contains CR")
    tree = ast.parse(src, filename=here)
    for node in ast.walk(tree):
        line = getattr(node, "lineno", 0)
        check(not isinstance(node, ast.Assert), f"Bare assert in test script at line {line}")
        check(
            not (isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex")),
            f"Float/complex literal in test script at line {line}",
        )
        check(
            not (isinstance(node, ast.Name) and node.id in ("float", "complex")),
            f"float/complex builtin in test script at line {line}",
        )
        check(
            not (isinstance(node, (ast.Import, ast.ImportFrom)) and any(a.name in ("math", "cmath") for a in node.names)),
            f"math/cmath import in test script at line {line}",
        )
        check(
            not (isinstance(node, ast.ImportFrom) and node.module in ("math", "cmath")),
            f"math/cmath import in test script at line {line}",
        )


def main() -> int:
    test_self_no_bare_assert_no_float()
    mod, vpath = load_verifier()
    test_core_and_poly(mod)
    test_part_a(mod)
    test_part_b(mod)
    test_part_c_and_controls(mod)
    test_audits(mod, vpath)
    return 0


if __name__ == "__main__":
    sys.exit(main())
