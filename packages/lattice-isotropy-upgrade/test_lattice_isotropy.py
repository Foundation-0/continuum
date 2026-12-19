#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 LatticeIsotropy Formalization Authors
"""Pytest-compatible boundary, hygiene, and negative-control test suite for
`verify_lattice_isotropy.py` (`LatticeIsotropy` + `SchurLatticeUpgrade`).

Pure exact integer and Fraction / QPhi / QPhiS2 arithmetic ONLY (0 floats, 0 `/`, 0 bare asserts).
Every `test_*` function takes zero arguments so both `pytest` and direct `python3 -I -B` runs pass.
"""

from __future__ import annotations

import importlib.util
import os
import shutil
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

sys.dont_write_bytecode = True


class SuiteFailure(RuntimeError):
    """Explicit test failure (never stripped by -O)."""


def check(cond: object, msg: str) -> None:
    if not cond:
        raise SuiteFailure(msg)


_CACHED_MOD = None
_CACHED_VPATH: Path | None = None


def get_verifier():
    global _CACHED_MOD, _CACHED_VPATH
    if _CACHED_MOD is not None and _CACHED_VPATH is not None:
        return _CACHED_MOD, _CACHED_VPATH
    here = Path(__file__).resolve().parent
    vpath = here.joinpath("verify_lattice_isotropy.py")
    spec = importlib.util.spec_from_file_location("verify_lattice_isotropy", str(vpath))
    if spec is None or spec.loader is None:
        raise SuiteFailure("Unable to load verify_lattice_isotropy.py")
    mod = importlib.util.module_from_spec(spec)
    sys.modules["verify_lattice_isotropy"] = mod
    spec.loader.exec_module(mod)
    _CACHED_MOD, _CACHED_VPATH = mod, vpath
    return mod, vpath


def expect_err(mod, code: str, fn) -> None:
    try:
        fn()
    except mod.VerificationError as exc:
        check(exc.code == code, f"Expected error {code}, got {exc.code}: {exc.detail}")
        return
    raise SuiteFailure(f"Expected VerificationError({code}), but call succeeded")


def test_core_arithmetic_and_obstructions() -> None:
    mod, _ = get_verifier()

    # expect_rejection direct negative tests
    expect_err(mod, "CONTROL_NOT_REJECTED", lambda: mod.expect_rejection(lambda: None, "X"))
    expect_err(mod, "CONTROL_WRONG_CODE",
               lambda: mod.expect_rejection(lambda: mod.require(False, "A"), "B"))

    # Exact reciprocal, QPhi, QPhiS2 zero-inverse & algebra round-trips
    check(mod.frac_inv(Fraction(3, 7)) == Fraction(7, 3), "frac_inv exact")
    expect_err(mod, "FRAC_INV_ZERO", lambda: mod.frac_inv(0))
    expect_err(mod, "FRAC_INV_ZERO", lambda: mod.frac_inv(Fraction(0, 1)))
    expect_err(mod, "QPHI_INV_ZERO", lambda: mod.QPhi(0, 0).inv())
    expect_err(mod, "QPHIS2_INV_ZERO", lambda: mod.QPhiS2(0, 0).inv())

    x_phi = mod.QPhi(3, -5)
    y_phi = mod.QPhi(-2, 7)
    check(x_phi * x_phi.inv() == mod.QPhi(1, 0), "QPhi inverse round-trip")
    check((x_phi + y_phi).conj() == x_phi.conj() + y_phi.conj(), "QPhi conj_add")
    check((x_phi * y_phi).conj() == x_phi.conj() * y_phi.conj(), "QPhi conj_mul")
    check((x_phi * y_phi).norm() == x_phi.norm() * y_phi.norm(), "QPhi norm_mul")

    x_s2 = mod.QPhiS2(x_phi, y_phi)
    y_s2 = mod.QPhiS2(mod.QPhi(1, 2), mod.QPhi(-3, 1))
    check(x_s2 * x_s2.inv() == mod.QPhiS2(1, 0), "QPhiS2 inverse round-trip")
    check((x_s2 + y_s2).conj() == x_s2.conj() + y_s2.conj(), "QPhiS2 conj_add")
    check((x_s2 * y_s2).conj() == x_s2.conj() * y_s2.conj(), "QPhiS2 conj_mul")
    check((x_s2 * y_s2).norm() == x_s2.norm() * y_s2.norm(), "QPhiS2 norm_mul")

    # Vector length-mismatch & zvec integrality guards
    expect_err(mod, "VEC_LEN_MISMATCH", lambda: mod.dot_vec((1, 2), (1, 2, 3)))
    expect_err(mod, "VEC_LEN_MISMATCH", lambda: mod.dot_vec((), ()))
    expect_err(mod, "VEC_LEN_MISMATCH", lambda: mod.add_vec((1, 2), (1,)))
    expect_err(mod, "VEC_LEN_MISMATCH", lambda: mod.sub_vec((1,), (1, 2)))
    expect_err(mod, "VEC_EMPTY", lambda: mod.scale_vec(2, ()))
    expect_err(mod, "ZVEC_LEN", lambda: mod.zdot((0,) * 6, (0,) * 8))
    expect_err(mod, "ZVEC_LEN", lambda: mod.zadd((0,) * 8, (0,) * 6))
    expect_err(mod, "ZVEC_LEN", lambda: mod.zvec((mod.QPhi(1), mod.QPhi(0))))
    expect_err(mod, "Z_NOT_INTEGRAL",
               lambda: mod.zvec((mod.QPhi(Fraction(1, 2), 0), mod.QPhi(0), mod.QPhi(0), mod.QPhi(0))))
    expect_err(mod, "Z_NOT_INTEGRAL",
               lambda: mod.zvec((mod.QPhi(0, Fraction(1, 3)), mod.QPhi(0), mod.QPhi(0), mod.QPhi(0))))
    check(mod.zvec((mod.QPhi(2, -1), mod.QPhi(0), mod.QPhi(1, 1), mod.QPhi(-2))) == (2, -1, 0, 0, 1, 1, -2, 0),
          "zvec valid")

    # isqrt_exact boundaries (0 passes, -1 and bool fail)
    check(mod.isqrt_exact(0) == 0 and mod.isqrt_exact(15) == 3 and mod.isqrt_exact(16) == 4, "isqrt_exact")
    expect_err(mod, "ISQRT_NEGATIVE", lambda: mod.isqrt_exact(-1))
    expect_err(mod, "ISQRT_NEGATIVE", lambda: mod.isqrt_exact(True))

    # poly_mod_monic non-monic guard & cheb_c_poly negative degree
    expect_err(mod, "POLY_MOD_NOT_MONIC", lambda: mod.poly_mod_monic([1, 2], [1, 2]))
    expect_err(mod, "POLY_MOD_NOT_MONIC", lambda: mod.poly_mod_monic([1], []))
    expect_err(mod, "CHEB_DEG_INVALID", lambda: mod.cheb_c_poly(-1))

    # verify_non_monic_quad_obstruction boundaries & rejections (a<0, a=0, a=1, reducible, non-primitive)
    expect_err(mod, "QUAD_LEADING_NOT_POSITIVE", lambda: mod.verify_non_monic_quad_obstruction(-4, 2, 11))
    expect_err(mod, "QUAD_LEADING_NOT_POSITIVE", lambda: mod.verify_non_monic_quad_obstruction(0, 1, 1))
    expect_err(mod, "QUAD_NOT_PRIMITIVE", lambda: mod.verify_non_monic_quad_obstruction(4, 2, -2))
    expect_err(mod, "QUAD_REDUCIBLE", lambda: mod.verify_non_monic_quad_obstruction(2, -3, 1))
    expect_err(mod, "QUAD_MONIC_NO_OBSTRUCTION", lambda: mod.verify_non_monic_quad_obstruction(1, -1, -1))

    # verify_cheb_nonintegral_qphi vacuous q_max=0, base=1, and integral y=1
    expect_err(mod, "Q_MAX_INVALID", lambda: mod.verify_cheb_nonintegral_qphi(mod.QPhi(-1, Fraction(3, 2)), 0, 2))
    expect_err(mod, "BASE_INVALID", lambda: mod.verify_cheb_nonintegral_qphi(mod.QPhi(-1, Fraction(3, 2)), 3, 1))
    expect_err(mod, "CHEB_DENOMINATOR", lambda: mod.verify_cheb_nonintegral_qphi(mod.QPhi(1, 0), 3, 2))


def test_part_a_geometry_and_cells() -> None:
    mod, _ = get_verifier()
    v120 = mod.build_v120()
    adj = mod.verify_v120_shell(v120)
    tets = mod.enumerate_tetrahedra(adj)
    dual = mod.verify_v120_cells(v120, tets)
    v600 = mod.verify_v600_orbit_construction(dual, mod.build_v600_orbits())

    # verify_v120_shell guards: under-count 119, over-count 121, duplicate, wrong norm, genuine NN breach
    expect_err(mod, "V120_CARD", lambda: mod.verify_v120_shell(v120[:-1]))
    expect_err(mod, "V120_CARD", lambda: mod.verify_v120_shell(v120 + [mod.zv((0, 0), (0, 0), (0, 0), (0, 0))]))
    expect_err(mod, "V120_DUPLICATE", lambda: mod.verify_v120_shell(v120[:-1] + [v120[0]]))
    expect_err(mod, "V120_NORM", lambda: mod.verify_v120_shell(v120[:-1] + [mod.zv((3, 0), (0, 0), (0, 0), (0, 0))]))
    odd_perm = mod.zv(mod.Z_PHI, (1, 0), mod.Z_ZERO, mod.Z_PHI_INV)
    partner = mod.zv(mod.Z_PHI, (1, 0), mod.Z_PHI_INV, mod.Z_ZERO)
    p_idx = v120.index(partner)
    v120_bad_nn = list(v120)
    v120_bad_nn[0], v120_bad_nn[p_idx] = v120_bad_nn[p_idx], v120_bad_nn[0]
    v120_bad_nn[1] = odd_perm
    expect_err(mod, "V120_NN_BOUND", lambda: mod.verify_v120_shell(v120_bad_nn))

    # verify_v120_cells guards with genuine mutated tuples
    expect_err(mod, "V120_CELL_COUNT", lambda: mod.verify_v120_cells(v120, tets[:-1]))
    expect_err(mod, "V120_CELL_EQUIDISTANT",
               lambda: mod.verify_v120_cells(v120, [(0, 1, 2, 119)], expected_cells=1))
    i_eq = [v120.index(mod.zv((1, 0), (s1, 0), (s2, 0), (s3, 0)))
            for s1, s2, s3 in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))]
    expect_err(mod, "V120_CELL_COS_SQ",
               lambda: mod.verify_v120_cells(v120, [tuple(i_eq)], expected_cells=1))
    expect_err(mod, "V600_DUAL_CARD",
               lambda: mod.verify_v120_cells(v120, [tets[0], tets[0]], expected_cells=2))

    # verify_v600_orbit_construction guards
    orbits = mod.build_v600_orbits()
    expect_err(mod, "V600_ORBIT_SIZES", lambda: mod.verify_v600_orbit_construction(dual, [orbits[0][:-1]] + orbits[1:]))
    dup_orbits = [[orbits[0][0]] + orbits[0][:-1]] + orbits[1:]
    expect_err(mod, "V600_ORBIT_DUPLICATE", lambda: mod.verify_v600_orbit_construction(dual, dup_orbits))
    bad_dual = list(dual)
    bad_dual[0] = mod.zscale((2, 0), bad_dual[0])
    expect_err(mod, "V600_ORBIT_MISMATCH", lambda: mod.verify_v600_orbit_construction(bad_dual, orbits))

    # verify_v600_edge_graph & verify_v600_cells genuine geometric mutations (zero knob overrides)
    v600_bad_edge = list(v600)
    v600_bad_edge[0] = mod.zscale((2, 0), v600[0])
    expect_err(mod, "V600_NN_BOUND", lambda: mod.verify_v600_edge_graph(v600_bad_edge))
    expect_err(mod, "V600_EDGE_DEGREE", lambda: mod.verify_v600_edge_graph(v600[:-1]))
    # Genuine 20-vertex cubic decagonal prism graph: degree 3 everywhere, 0 pentagons != 120
    prism_nodes = list(range(20))
    prism_nbrs = {}
    for k in range(10):
        prism_nbrs[k] = {(k - 1) % 10, (k + 1) % 10, k + 10}
        prism_nbrs[k + 10] = {((k - 1) % 10) + 10, ((k + 1) % 10) + 10, k}
    check(all(len(n) == 3 for n in prism_nbrs.values()), "prism is 3-regular")
    check(mod.count_directed_5_cycles(prism_nodes, prism_nbrs) == 0, "prism has 0 pentagons")

    expect_err(mod, "V600_CELL_SIZE", lambda: mod.verify_v600_cells(v120, tets[:-1], dual[:-1], v600))
    bad_v120_flip = [mod.zscale((-1, 0), v120[0])] + v120[1:]
    expect_err(mod, "V600_CELL_VORONOI", lambda: mod.verify_v600_cells(bad_v120_flip, tets, dual, v600))

    # verify_pi_over_6_duality guards
    expect_err(mod, "DUALITY_COS_A_RANGE", lambda: mod.verify_pi_over_6_duality(mod.QPhi(0), mod.QPhi(Fraction(1, 2))))
    expect_err(mod, "DUALITY_COS_B_RANGE", lambda: mod.verify_pi_over_6_duality(mod.QPhi(Fraction(1, 2)), mod.QPhi(1)))
    expect_err(mod, "DUALITY_SINE_PRODUCT_SIGN",
               lambda: mod.verify_pi_over_6_duality(mod.QPhi(Fraction(1, 2)), mod.QPhi(Fraction(1, 2))))
    expect_err(mod, "DUALITY_PI_OVER_3",
               lambda: mod.verify_pi_over_6_duality(mod.QPhi(Fraction(4, 5)), mod.QPhi(Fraction(4, 5))))

    # verify_part_a_identities guards
    expect_err(mod, "A_CHEB5_PHI", lambda: mod.verify_part_a_identities((-2, 6), phi=mod.QPhi(1, 0)))
    expect_err(mod, "A_CHEB5_PI10", lambda: mod.verify_part_a_identities((-2, 6), annihilator_pi10=[1, 0, 1]))
    expect_err(mod, "A_Y_COV", lambda: mod.verify_part_a_identities((-2, 6), cov_cos_sq=mod.QPhi(Fraction(1, 2))))
    expect_err(mod, "A_Y_PACK600_QUAD", lambda: mod.verify_part_a_identities((0, 0)))


def test_part_b_shells_golay_and_leech() -> None:
    mod, _ = get_verifier()
    v120 = mod.build_v120()
    e8 = mod.build_two_e8_shell()

    # four_design_moments & degenerate-zero H2 guard
    expect_err(mod, "MOMENT_SHAPE", lambda: mod.four_design_moments([], 4, 0))
    expect_err(mod, "MOMENT_SHAPE", lambda: mod.four_design_moments([(1, 0, 0)], 4, 0))
    expect_err(mod, "MOMENT_ODD_NONZERO", lambda: mod.four_design_moments([(1, 1, 0, 0)], 4, 0))
    expect_err(mod, "MOMENT_ALPHA_NONUNIFORM",
               lambda: mod.four_design_moments([(2, 0, 0, 0), (-2, 0, 0, 0), (0, 1, 0, 0), (0, -1, 0, 0)], 4, 0))
    expect_err(mod, "MOMENT_BETA_NONUNIFORM",
               lambda: mod.four_design_moments([(1, 1, 0, 0), (1, -1, 0, 0), (-1, 1, 0, 0), (-1, -1, 0, 0),
                                                (0, 0, 1, 1), (0, 0, 1, -1), (0, 0, -1, 1), (0, 0, -1, -1)], 4, 0))
    expect_err(mod, "MOMENT_DEGENERATE_ZERO", lambda: mod.four_design_moments([(0, 0, 0, 0)], 4, 0))
    expect_err(mod, "ZENER_ANISOTROPIC", lambda: mod.verify_four_design_zener(mod.build_dn_shell(3), 3))
    expect_err(mod, "ZENER_ANISOTROPIC", lambda: mod.verify_four_design_zener(mod.build_dn_shell(8), 8))

    # verify_dn_family guards with genuine mutated shells
    expect_err(mod, "DN_DIM_INVALID", lambda: mod.verify_dn_family(2))
    expect_err(mod, "DN_CARD", lambda: mod.verify_dn_family(4, shell=mod.build_dn_shell(4)[:-1]))
    d4_scaled = [tuple(2 * c for c in v) for v in mod.build_dn_shell(4)]
    expect_err(mod, "DN_MOMENTS", lambda: mod.verify_dn_family(4, shell=d4_scaled))

    # verify_part_b_shells guards using genuine scaled geometry (no knob overrides)
    v120_scaled = [mod.zscale((2, 0), v) for v in v120]
    expect_err(mod, "B_V120_MOMENTS", lambda: mod.verify_part_b_shells(v120_scaled, e8))
    expect_err(mod, "B_E8_SHELL", lambda: mod.verify_part_b_shells(v120, e8[:-1]))
    e8_dup = e8[:-1] + [e8[0]]
    expect_err(mod, "B_E8_SHELL", lambda: mod.verify_part_b_shells(v120, e8_dup))

    # verify_golay_g24 guards (incl. negative row -1, bool, overflow bit, rank, spectrum)
    rows = mod.build_golay_rows()
    codewords, octads = mod.verify_golay_g24(rows)
    expect_err(mod, "GOLAY_ROW_SHAPE", lambda: mod.verify_golay_g24(rows[:-1]))
    expect_err(mod, "GOLAY_ROW_SHAPE", lambda: mod.verify_golay_g24([-1] + rows[1:]))
    expect_err(mod, "GOLAY_ROW_SHAPE", lambda: mod.verify_golay_g24([(1 << 24)] + rows[1:]))
    expect_err(mod, "GOLAY_ROW_SHAPE", lambda: mod.verify_golay_g24([True] + rows[1:]))
    bad_orth = list(rows)
    bad_orth[0] ^= 1 << 13
    expect_err(mod, "GOLAY_NOT_SELF_ORTHOGONAL", lambda: mod.verify_golay_g24(bad_orth))
    bad_rank = list(rows)
    bad_rank[1] = bad_rank[0]
    expect_err(mod, "GOLAY_RANK", lambda: mod.verify_golay_g24(bad_rank))
    # Genuine 12-row self-orthogonal rank-12 code (disjoint weight-2 pairs, NOT Golay) -> GOLAY_SPECTRUM
    pair_rows = [0b11 << (2 * k) for k in range(12)]
    expect_err(mod, "GOLAY_SPECTRUM", lambda: mod.verify_golay_g24(pair_rows))

    # leech_shape_counts weight-4 guard (M7) & verify_leech_196560 WITHOUT bypassing build_leech_min_vectors (M9)
    expect_err(mod, "LEECH_WEIGHT4_PRESENT",
               lambda: mod.leech_shape_counts({0: 1, 4: 1, 8: 759, 12: 2575, 16: 759, 24: 1}))
    # Real build_leech_min_vectors path with weight-4 codeword injected
    cw_w4 = list(codewords)
    cw_w4[1] = 0b1111
    expect_err(mod, "LEECH_WEIGHT4_PRESENT", lambda: mod.verify_leech_196560(cw_w4, octads, rows))
    # Real build_leech_min_vectors path with dropped octad -> LEECH_COUNT (196560 - 128)
    expect_err(mod, "LEECH_COUNT", lambda: mod.verify_leech_196560(codewords, octads[:-1], rows))
    # Real build_leech_min_vectors path with corrupted generator row -> LEECH_SIGN_INVARIANCE
    bad_sign_rows = list(rows)
    bad_sign_rows[0] ^= 1
    expect_err(mod, "LEECH_SIGN_INVARIANCE", lambda: mod.verify_leech_196560(codewords, octads, bad_sign_rows))
    # Direct vector-level checks via vecs_override on real 196,560 Leech vectors
    vecs = mod.build_leech_min_vectors(codewords, octads)
    check(len(vecs) == 196560, "build_leech_min_vectors count 196560")
    vecs_bad_norm = [(5, 4) + (0,) * 22] + vecs[1:]
    expect_err(mod, "LEECH_NORM", lambda: mod.verify_leech_196560(codewords, octads, rows, vecs_override=vecs_bad_norm))
    vecs_dup = [vecs[1]] + vecs[1:]
    expect_err(mod, "LEECH_DUPLICATE", lambda: mod.verify_leech_196560(codewords, octads, rows, vecs_override=vecs_dup))


def test_part_c_chamber_certificates_and_angles() -> None:
    mod, _ = get_verifier()
    v120 = mod.build_v120()
    v600 = [w for o in mod.build_v600_orbits() for w in o]
    roots = mod.h4_simple_roots()
    rays = mod.h4_chamber_rays()

    # reflect_zphi non-integral guard
    expect_err(mod, "H4_REFLECT_NOT_INTEGRAL",
               lambda: mod.reflect_zphi(roots[0], mod.zv((1, 0), (0, 0), (0, 0), (0, 0))))

    # verify_h4_system guards
    expect_err(mod, "H4_ROOT_NORM", lambda: mod.verify_h4_system([v120[0]] + roots[1:], rays, v120, v600))
    expect_err(mod, "H4_CARTAN", lambda: mod.verify_h4_system([roots[1], roots[0], roots[2], roots[3]], rays, v120, v600))
    v120_bad = [mod.zscale((2, 0), v120[0])] + v120[1:]
    expect_err(mod, "H4_REFLECT_V120", lambda: mod.verify_h4_system(roots, rays, v120_bad, v600))
    v600_bad = [mod.zscale((2, 0), v600[0])] + v600[1:]
    expect_err(mod, "H4_REFLECT_V600", lambda: mod.verify_h4_system(roots, rays, v120, v600_bad))
    expect_err(mod, "H4_RAY_ORTHOGONAL",
               lambda: mod.verify_h4_system(roots, [rays[0], mod.zadd(rays[1], rays[0]), rays[2], rays[3]], v120, v600))
    expect_err(mod, "H4_RAY_POSITIVE",
               lambda: mod.verify_h4_system(roots, [mod.zscale((-1, 0), rays[0]), rays[1], rays[2], rays[3]], v120, v600))
    expect_err(mod, "H4_CENTERS_MEMBERSHIP",
               lambda: mod.verify_h4_system(roots, [mod.zscale((2, 0), rays[0]), rays[1], rays[2], rays[3]], v120, v600))

    # verify_chamber_voronoi guards
    expect_err(mod, "C_VORONOI",
               lambda: mod.verify_chamber_voronoi([mod.zscale((-1, 0), rays[0])] + rays[1:], v120, v600))
    expect_err(mod, "C_VORONOI_TIES",
               lambda: mod.verify_chamber_voronoi([rays[0], rays[0], rays[2], rays[3]], v120, v600))

    # verify_v720_certificates guards + L8 explicit guard isolation for CERT_M3_NEGATIVE
    rays_s2 = mod.lift_rays(rays)
    roots_s2 = [tuple(mod.QPhiS2(x) for x in mod.zvec_to_qphi(r)) for r in roots]
    expect_err(mod, "C_EQUAL_NORM_16",
               lambda: mod.verify_v720_certificates([mod.scale_vec(mod.QPhiS2(2), rays_s2[0])] + rays_s2[1:],
                                                    mod.V720_COS_SQ_NUM))
    expect_err(mod, "C_BISECTOR_OFFSETS",
               lambda: mod.verify_v720_certificates([rays_s2[0], mod.scale_vec(mod.QPhiS2(-1), rays_s2[1]),
                                                     rays_s2[2], rays_s2[3]], mod.V720_COS_SQ_NUM))
    expect_err(mod, "CERT_M0_NEGATIVE", lambda: mod.verify_v720_certificates(rays_s2, mod.V720_COS_SQ_NUM + 1))

    # L8 explicit isolation: verify all earlier guards pass before CERT_M3_NEGATIVE fires!
    rays_m3 = [rays_s2[0], rays_s2[1], mod.sub_vec(rays_s2[3], mod.scale_vec(mod.QPhiS2(2), rays_s2[0])), rays_s2[3]]
    d_m3, w_m3 = mod.bisector_rays(rays_m3)
    m0_basis = [rays_m3[0]] + w_m3
    m3_basis = [rays_m3[1], rays_m3[2], rays_m3[3]] + w_m3
    check(mod.dot_vec(rays_m3[0], rays_m3[0]) == 16 and mod.dot_vec(rays_m3[3], rays_m3[3]) == 16,
          "L8 precheck: equal norm 16 holds")
    check(all(dk.pos() for dk in d_m3), "L8 precheck: bisector offsets strictly positive")
    check(all(mod.eval_cert_entry(rays_m3[0], r, s, mod.V720_COS_SQ_NUM).nonneg()
              for r in m0_basis for s in m0_basis), "L8 precheck: M0 entirely nonnegative")
    check(any(not mod.eval_cert_entry(rays_m3[3], r, s, mod.V720_COS_SQ_NUM).nonneg()
              for r in m3_basis for s in m3_basis), "L8 precheck: M3 has negative entry")
    expect_err(mod, "CERT_M3_NEGATIVE", lambda: mod.verify_v720_certificates(rays_m3, mod.V720_COS_SQ_NUM))
    expect_err(mod, "CERT_NOT_TIGHT", lambda: mod.verify_v720_certificates(rays_s2, mod.V720_COS_SQ_NUM - 1))

    # verify_v720_cone_bound guards
    n3, r3 = roots_s2[3], rays_s2[3]
    x_ext = mod.sub_vec(r3, mod.scale_vec(2 * mod.dot_vec(n3, r3) * mod.dot_vec(n3, n3).inv(), n3))
    expect_err(mod, "CONE_POINT_OUTSIDE_CHAMBER",
               lambda: mod.verify_v720_cone_bound(x_ext, roots_s2, rays_s2, mod.V720_COS_SQ_NUM))
    _, w = mod.bisector_rays(rays_s2)
    w1 = w[0]
    expect_err(mod, "CONE_BOUND_VIOLATED",
               lambda: mod.verify_v720_cone_bound(w1, roots_s2, rays_s2, mod.V720_COS_SQ_NUM + 1))

    # psi151 & verify_v720_mod151 guards (zero knob overrides)
    expect_err(mod, "MOD151_NOT_INTEGRAL", lambda: mod.psi151(mod.QPhiS2(Fraction(1, 2))))
    y720_num = mod.V720_COS_SQ_NUM - mod.QPhiS2(302)
    expect_err(mod, "Q_MAX_INVALID", lambda: mod.verify_v720_mod151(y720_num, 0))
    expect_err(mod, "MOD151_NOT_UNIT", lambda: mod.verify_v720_mod151(mod.QPhiS2(151), 2))

    # M6 alternating-series & Machin pi-bound guards
    expect_err(mod, "ARCTAN_DOMAIN", lambda: mod.arctan_bounds(Fraction(0), 5))
    expect_err(mod, "ARCTAN_DOMAIN", lambda: mod.arctan_bounds(Fraction(1), 5))
    expect_err(mod, "SERIES_TERMS_INVALID", lambda: mod.arctan_bounds(Fraction(1, 5), 1))
    expect_err(mod, "COS_DOMAIN", lambda: mod.cos_bounds(Fraction(0), 5))
    expect_err(mod, "COS_DOMAIN", lambda: mod.cos_bounds(Fraction(2), 5))
    expect_err(mod, "SERIES_TERMS_INVALID", lambda: mod.cos_bounds(Fraction(1, 2), 1))
    cos_sq = mod.V720_COS_SQ_NUM * mod.QPhiS2(Fraction(1, 604))
    lo_ok = Fraction(138922784356, 10 ** 10)
    hi_ok = Fraction(138922784357, 10 ** 10)
    expect_err(mod, "ANGLE_RANGE", lambda: mod.verify_angle_enclosure(cos_sq, Fraction(0), hi_ok))
    expect_err(mod, "ANGLE_RANGE", lambda: mod.verify_angle_enclosure(cos_sq, hi_ok, lo_ok))
    expect_err(mod, "ANGLE_RANGE", lambda: mod.verify_angle_enclosure(cos_sq, lo_ok, Fraction(45)))
    # Fraudulent caller pi_bounds that don't enclose Machin's verified [m_lo, m_hi] MUST fail (M6)
    expect_err(mod, "ANGLE_PI_BOUNDS",
               lambda: mod.verify_angle_enclosure(cos_sq, lo_ok, hi_ok,
                                                  pi_bounds=(Fraction(3141595, 1000000), Fraction(3141599, 1000000))))
    expect_err(mod, "ANGLE_ENCLOSURE_UPPER",
               lambda: mod.verify_angle_enclosure(cos_sq, Fraction(13), Fraction(138922784355, 10 ** 10)))
    expect_err(mod, "ANGLE_ENCLOSURE_LOWER",
               lambda: mod.verify_angle_enclosure(cos_sq, Fraction(138922784357, 10 ** 10), Fraction(14)))

    # verify_v720_witness_and_cone genuine mutated data guards
    l120 = [tuple(2 * mod.QPhiS2(x) for x in mod.zvec_to_qphi(v)) for v in v120]
    l600 = [tuple(mod.SQRT2 * mod.QPhiS2(x) for x in mod.zvec_to_qphi(v)) for v in v600]
    expect_err(mod, "C_W1_TIGHT",
               lambda: mod.verify_v720_witness_and_cone(roots_s2, rays_s2, rays_s2[0], l120, l600, mod.V720_COS_SQ_NUM))
    expect_err(mod, "C_V720_CARD_NODUP",
               lambda: mod.verify_v720_witness_and_cone(roots_s2, rays_s2, w1, l120[:-1], l600, mod.V720_COS_SQ_NUM))
    l120_closer = [mod.scale_vec(mod.QPhiS2(10), rays_s2[0])] + l120[1:]
    expect_err(mod, "C_W1_NEAREST",
               lambda: mod.verify_v720_witness_and_cone(roots_s2, rays_s2, w1, l120_closer, l600, mod.V720_COS_SQ_NUM))


def test_audits_lexer_hygiene_and_subprocess() -> None:
    mod, vpath = get_verifier()
    here = vpath.parent

    # Exact-Q AST audit on both verifier and this test suite itself
    check(mod.audit_self_exact_q(vpath, here) > 0, "verifier self-audit positive")
    check(mod.audit_self_exact_q(Path(__file__).resolve(), here) > 0, "test suite self-audit positive")
    expect_err(mod, "SELF_FORBIDDEN_IMPORT", lambda: mod.audit_source_text("import math\n"))
    expect_err(mod, "SELF_FORBIDDEN_IMPORT", lambda: mod.audit_source_text("from math import sq" + "rt\n"))
    expect_err(mod, "SELF_RELATIVE_IMPORT", lambda: mod.audit_source_text("from . import foo\n"))
    expect_err(mod, "SELF_STAR_IMPORT", lambda: mod.audit_source_text("from fractions import *\n"))
    expect_err(mod, "SELF_FLOAT_LITERAL", lambda: mod.audit_source_text("x = 1." + "5\n"))
    expect_err(mod, "SELF_TRUE_DIVISION", lambda: mod.audit_source_text("x = 1 " + "/ 2\n"))
    expect_err(mod, "SELF_BARE_ASSERT", lambda: mod.audit_source_text("ass" + "ert True\n"))
    expect_err(mod, "SELF_FLOAT_NAME", lambda: mod.audit_source_text("x = sq" + "rt(2)\n"))
    expect_err(mod, "SELF_DUP_DEF", lambda: mod.audit_source_text("def f(): pass\ndef f(): pass\n"))
    expect_err(mod, "SELF_SCRATCH_MARKER", lambda: mod.audit_source_text("# " + "Wa" + "it: todo\n"))
    expect_err(mod, "SELF_HOST_PATH_LEAK", lambda: mod.audit_source_text('p = "' + "/ho" + 'me/user"\n'))

    # Strict JSON parser guards
    expect_err(mod, "JSON_DUP_KEY", lambda: mod.parse_json_strict('{"a": 1, "a": 2}'))
    expect_err(mod, "JSON_FLOAT_DISALLOWED", lambda: mod.parse_json_strict('{"a": 1.' + '5}'))
    expect_err(mod, "JSON_NONFINITE_CONST", lambda: mod.parse_json_strict('{"a": NaN}'))

    # Hardened Lean 4 lexer: nested comments, raw strings, char literals incl. '\'', interpolated strings
    cleaned = mod.strip_lean_comments(
        'theorem x : /- a /- b -/\n -/ "str\\"q" r#"raw sorry"# \'\\\'\' -- cmt\n True := trivial\n'
    )
    check("theorem x" in cleaned and "cmt" not in cleaned and "sorry" not in cleaned and "b" not in cleaned,
          "lexer strips nested comments, strings, raw strings, and char literals")
    # Forbidden token inside s!"{sorry}" MUST remain visible in code!
    interp_cleaned = mod.strip_lean_comments('def f := s!"hello {sorry}"\n')
    check("sorry" in interp_cleaned, "lexer preserves code inside interpolated string braces")
    expect_err(mod, "LEAN_UNTERMINATED_COMMENT", lambda: mod.strip_lean_comments("/- unclosed"))
    expect_err(mod, "LEAN_UNTERMINATED_STRING", lambda: mod.strip_lean_comments('def s := "unclosed'))

    # lean_exported_decls: section/end, guillemet, semicolon decl, outside root
    decls = mod.lean_exported_decls(
        "namespace LatticeIsotropy\nsection S\nprivate theorem h : True := trivial\n"
        "protected theorem p : True := trivial\nlemma l : True := trivial\nend S\nend LatticeIsotropy\n",
        "LatticeIsotropy",
    )
    check(decls == [("theorem", "LatticeIsotropy.p"), ("lemma", "LatticeIsotropy.l")], f"decls={decls}")
    expect_err(mod, "LEAN_UNBALANCED_END", lambda: mod.lean_exported_decls("end\n", "LatticeIsotropy"))
    expect_err(mod, "LEAN_GUILLEMET_IDENT",
               lambda: mod.lean_exported_decls("namespace LatticeIsotropy\ntheorem «bad» : True := trivial\nend LatticeIsotropy\n",
                                               "LatticeIsotropy"))
    expect_err(mod, "LEAN_SEMICOLON_DECL",
               lambda: mod.lean_exported_decls("namespace LatticeIsotropy\ndef a := 1; theorem b : True := trivial\nend LatticeIsotropy\n",
                                               "LatticeIsotropy"))

    # parse_axiom_output wrapped lines, duplicates, unexpected diagnostics, forbidden root
    ax = mod.parse_axiom_output(
        "'LatticeIsotropy.a' does not depend on any axioms\n"
        "'SchurLatticeUpgrade.b' depends on axioms:\n  [propext, Quot.sound]\n",
        ("LatticeIsotropy", "SchurLatticeUpgrade"),
    )
    check(ax == {"LatticeIsotropy.a": frozenset(), "SchurLatticeUpgrade.b": frozenset({"propext", "Quot.sound"})},
          "wrapped axiom output parsed")
    expect_err(mod, "LEAN_AXIOM_OUTPUT_ROOT",
               lambda: mod.parse_axiom_output("'Other.x' does not depend on any axioms", ("LatticeIsotropy",)))
    expect_err(mod, "LEAN_AXIOM_UNEXPECTED_LINE",
               lambda: mod.parse_axiom_output("warning: unused variable", ("LatticeIsotropy",)))
    expect_err(mod, "LEAN_AXIOM_DUPLICATE_LINE",
               lambda: mod.parse_axiom_output(
                   "'LatticeIsotropy.a' does not depend on any axioms\n"
                   "'LatticeIsotropy.a' does not depend on any axioms\n",
                   ("LatticeIsotropy",),
               ))

    # M9: test default_run_cmd against a real temporary subprocess
    with tempfile.TemporaryDirectory(prefix="li_cmd_") as tmp:
        rc, out = mod.default_run_cmd([sys.executable, "-I", "-B", "-c", "print('subproc_ok')"], Path(tmp))
        check(rc == 0 and out.strip() == "subproc_ok", f"default_run_cmd live test failed: rc={rc} out={out!r}")

    # Workspace hygiene & M1 static-lean explicit mode test on temporary staging copy
    with tempfile.TemporaryDirectory(prefix="li_hyg_") as tmp:
        troot = Path(tmp)
        troot.joinpath("ok.txt").write_text("clean\n", encoding="utf-8")
        check(mod.audit_workspace_hygiene(troot) == 1, "clean workspace hygiene")
        troot.joinpath(".lake").mkdir()
        expect_err(mod, "HYGIENE_FORBIDDEN_DIR", lambda: mod.audit_workspace_hygiene(troot))
        shutil.rmtree(troot.joinpath(".lake"))
        troot.joinpath("bad.txt").write_bytes(b"line1\r\n")
        expect_err(mod, "HYGIENE_CRLF", lambda: mod.audit_workspace_hygiene(troot))
        troot.joinpath("bad.txt").unlink()
        os.symlink("ok.txt", str(troot.joinpath("sym.txt")))
        expect_err(mod, "HYGIENE_SYMLINK", lambda: mod.audit_workspace_hygiene(troot))
        troot.joinpath("sym.txt").unlink()

    # M1 static-lean mode explicitly marks STATIC_SKIPPED_AXIOM_EXECUTION
    static_res = mod.audit_lean_project(here, live_lean=False)
    check(static_res["axiom_verification_mode"] == "STATIC_SKIPPED_AXIOM_EXECUTION", "M1 static mode label")
    check(static_res["lattice_isotropy_decls"] == 449 and static_res["upgrade_decls"] == 190, "decl counts")


def main() -> int:
    tests = [
        test_core_arithmetic_and_obstructions,
        test_part_a_geometry_and_cells,
        test_part_b_shells_golay_and_leech,
        test_part_c_chamber_certificates_and_angles,
        test_audits_lexer_hygiene_and_subprocess,
    ]
    for fn in tests:
        fn()
    print(f"test_lattice_isotropy: ALL {len(tests)}/5 TEST GROUPS PASSED (0 floats, 0 `/`, 0 bare asserts)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
