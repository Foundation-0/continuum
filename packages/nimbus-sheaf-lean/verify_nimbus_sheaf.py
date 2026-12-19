#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""
NimbusSheaf Verifier: Pure-Init Lean 4.36.0 Formalization Verifier for
Exact Vieta Collapse of Bezier Simplices, Cellular Sheaf Laplacian Normality
& Directed Non-Normal Obstructions, and Finite Rational Stepanov-Weil Toy Forms.

Hardened pure-Q (0-float, 0-ast.Div, 0-math) + live isolated /tmp Lean 4.36.0 verifier:
  - O_NOFOLLOW + segment-by-segment O_DIRECTORY|O_NOFOLLOW ancestor walk + try/finally
    dirfd close + pre/post fstat parity (zero Path.resolve() reliance)
  - O_CREAT|O_EXCL|O_NOFOLLOW atomic LF-only UTF-8 writes with fsync(fd) + fsync(dirfd)
  - Strict JSON parsing (object_pairs_hook, allow_nan=False, finite/underflow/-0.0 guard,
    digit bounds pre-int, strict type equality, canonical JSON SHA-256)
  - Nested-comment + raw/interpolated-string (interp_stack) + char-literal Lean 4 lexer
  - Live isolated /tmp Lean 4.36.0 compiler version probe, lake build (0 warnings),
    1-to-1 VerifyAxioms.lean audit (<= [propext, Quot.sound]), full-env Lean.collectAxioms
    audit (0 unaudited, 0 forbidden), and 18 live kernel-pinned milestone signatures
  - Independent exact Fraction/Int mathematical oracles covering all 3 theorem modules
  - Explicit standalone vs. expedition anchor verification modes (0 internal IDs standalone)
  - Alias-aware & universal dynamic-root Python self-AST audit + nested-block AST_DUP_DEF
  - 4 domain-valid R5 scientific controls + 27 R5 negative/tamper controls (31 total)
  - Fail-closed exit codes (--static-lean exits 1 on --check/--test and 2 on --generate; overall_pass=false exits nonzero)
  - 3x -I deterministic bit-identical parity (-I -B, -I -O -B, -I -B -W error)
"""

from __future__ import annotations

import ast
import errno
import hashlib
import json
import os
import re
import stat
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any


SCHEMA_ID = "nimbus_sheaf_stage1_verdict.v1"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXPECTED_LEAN_VERSION_SUBSTR = "4.36.0"
PERMITTED_AXIOMS = frozenset({"propext", "Quot.sound"})
MAX_INT_DIGITS = 1000
MAX_READ_BYTES = 16 * 1024 * 1024

# SHA-256 of optional parent workspace anchor filenames -> expected content SHA-256.
# Pinning filename hashes avoids embedding external workspace names in standalone source.
EXPECTED_PARENT_ANCHOR_SPEC: dict[str, str] = {
    "0280b36cd4a43a4b481ca171497d232b4d5f3b506f00055b4e665f47ad29b07c": "a2d762ef549fc54f110b2b341964a227887ac97e46d86be853c90affd3b1955d",
    "1f38646f0c2758aeef1791007ca2224fd47904a7d642cccd9add509ad8ba6917": "14522d978aa36ed317c0f5e111d099f19affff0ff9e2ce5f0376c3574446bf44",
    "15894699d057812b94f5cfe673bf5e86f1c26ce1346566eeb0cf80ee1a4fd2a6": "3e572457ca3a90155e35120fd06bb3b7ffe52d78d9877ea9461e840269d490b6",
}

EXPECTED_LEAN_LIB_FILES: tuple[str, ...] = (
    "NimbusSheaf/RatQ.lean",
    "NimbusSheaf/NimbusVietaCollapse.lean",
    "NimbusSheaf/CellularSheafNormality.lean",
    "NimbusSheaf/StepanovWeilToy.lean",
)

EXPECTED_LEAN_ALL_FILES: tuple[str, ...] = (
    "NimbusSheaf.lean",
    "NimbusSheaf/RatQ.lean",
    "NimbusSheaf/NimbusVietaCollapse.lean",
    "NimbusSheaf/CellularSheafNormality.lean",
    "NimbusSheaf/StepanovWeilToy.lean",
    "VerifyAxioms.lean",
)

ALLOWED_NAMED_INSTANCES: frozenset[str] = frozenset(
    {
        "NimbusSheaf.PreRat.instDecidableEqv",
        "NimbusSheaf.PreRat.instDecidableLe",
        "NimbusSheaf.PreRat.instDecidableLt",
        "NimbusSheaf.RatQ.instAdd",
        "NimbusSheaf.RatQ.instNeg",
        "NimbusSheaf.RatQ.instSub",
        "NimbusSheaf.RatQ.instMul",
        "NimbusSheaf.RatQ.instDiv",
        "NimbusSheaf.RatQ.instHPowNat",
        "NimbusSheaf.RatQ.instOfNat",
        "NimbusSheaf.RatQ.instLE",
        "NimbusSheaf.RatQ.instLT",
        "NimbusSheaf.RatQ.instDecidableEq",
        "NimbusSheaf.RatQ.instDecidableLE",
        "NimbusSheaf.RatQ.instDecidableLT",
    }
)

EXPECTED_DECL_COUNTS: dict[str, tuple[int, int]] = {
    "NimbusSheaf/RatQ.lean": (271, 187),
    "NimbusSheaf/NimbusVietaCollapse.lean": (63, 44),
    "NimbusSheaf/CellularSheafNormality.lean": (60, 42),
    "NimbusSheaf/StepanovWeilToy.lean": (41, 27),
}

EXPECTED_TOTAL_PUBLIC_DECLS = 435
EXPECTED_TOTAL_THEOREMS = 300

EXPECTED_CORE_THEOREMS: tuple[str, ...] = (
    # Module 1: NimbusVietaCollapse
    "NimbusSheaf.vecBasis_isSimplex",
    "NimbusSheaf.chooseMasks_length",
    "NimbusSheaf.mem_chooseMasks_iff",
    "NimbusSheaf.chooseMasks_nodup",
    "NimbusSheaf.normalizedFaceBezier_peak_one",
    "NimbusSheaf.faceProd_sum_eq_elemSymm",
    "NimbusSheaf.vieta_collapse_general",
    "NimbusSheaf.elemSymm_one_eq_orderedSum1",
    "NimbusSheaf.elemSymm_two_eq_orderedSum2",
    "NimbusSheaf.elemSymm_three_eq_orderedSum3",
    "NimbusSheaf.vieta_collapse_r1",
    "NimbusSheaf.vieta_collapse_r2",
    "NimbusSheaf.vieta_collapse_r3",
    "NimbusSheaf.elemSymm_top_eq_finProd",
    "NimbusSheaf.vieta_generating_identity",
    "NimbusSheaf.newton_identity_e1",
    "NimbusSheaf.newton_identity_e2",
    "NimbusSheaf.newton_identity_e3",
    "NimbusSheaf.elemSymm_two_on_simplex",
    "NimbusSheaf.elemSymm_three_on_simplex",
    "NimbusSheaf.bezierManifold3_eq_vieta",
    "NimbusSheaf.bezierManifold3_residual_in_span3",
    "NimbusSheaf.elemSymm_basis_eq_zero_of_ge_two",
    "NimbusSheaf.bezierManifold3_vertex_exact",
    "NimbusSheaf.delta2_midpoint_curvature_exact",
    "NimbusSheaf.curved_simplex_not_affine",
    "NimbusSheaf.curved_simplex_delta2_witness",
    # Module 2: CellularSheafNormality
    "NimbusSheaf.sheafLaplacian_symm",
    "NimbusSheaf.sheafLaplacian_quadForm_eq_normSq",
    "NimbusSheaf.sheafLaplacian_psd",
    "NimbusSheaf.sheafLaplacian_kernel_iff",
    "NimbusSheaf.symm_mat_normal_defect_zero",
    "NimbusSheaf.symm_mat_henrici_defect_zero",
    "NimbusSheaf.symm_mat_skew_part_zero",
    "NimbusSheaf.sheafLaplacian_commutator_zero",
    "NimbusSheaf.sheafLaplacian_henrici_zero",
    "NimbusSheaf.cellularSheafLaplacian_psd_and_normal",
    "NimbusSheaf.orthogonal_preserves_dot",
    "NimbusSheaf.orthogonal_preserves_normSq",
    "NimbusSheaf.nonnormal_not_sheafLaplacian",
    "NimbusSheaf.jordanShear_sq_zero",
    "NimbusSheaf.jordanShear_eigenvalue_zero",
    "NimbusSheaf.jordanShear_henrici_defect_exact",
    "NimbusSheaf.jordanShear_henrici_defect_pos",
    "NimbusSheaf.jordanShear_transient_amplification",
    "NimbusSheaf.jordanShear_not_sheafLaplacian",
    "NimbusSheaf.directedChain3_witness",
    "NimbusSheaf.so2Mat_orthogonal",
    "NimbusSheaf.cayleySO2_unit_circle",
    "NimbusSheaf.cayleySO2_orthogonal_and_det_one",
    "NimbusSheaf.cayleySO2_preserves_normSq",
    "NimbusSheaf.circulantShift3_orthogonal_and_order3",
    "NimbusSheaf.holonomyC3_gauge_conjugate",
    "NimbusSheaf.holonomyC3_flat_gauge_invariant",
    "NimbusSheaf.holonomyC4_gauge_conjugate",
    "NimbusSheaf.cycle3_harmonic_fixed_point",
    "NimbusSheaf.cycle4_harmonic_fixed_point",
    "NimbusSheaf.so2_no_nonzero_fixed_point",
    "NimbusSheaf.c3_flat_holonomy_witness",
    "NimbusSheaf.c3_nonflat_holonomy_witness",
    "NimbusSheaf.c4_flat_holonomy_witness",
    "NimbusSheaf.c4_nonflat_mobius_witness",
    # Module 3: StepanovWeilToy
    "NimbusSheaf.bilinForm_symm",
    "NimbusSheaf.quadForm_twoVecCombo",
    "NimbusSheaf.quadPoly_nonneg_iff_det2_nonneg",
    "NimbusSheaf.weil_self_pairing_nonneg_iff_det2",
    "NimbusSheaf.psd_implies_gramDet2_nonneg",
    "NimbusSheaf.det2_neg_explicit_violator",
    "NimbusSheaf.bilinForm_matKron_vecKron",
    "NimbusSheaf.quadForm_matKron_vecKron",
    "NimbusSheaf.matKron_gram_factor",
    "NimbusSheaf.matKron_gram_psd",
    "NimbusSheaf.matKronPow_gram_psd",
    "NimbusSheaf.bilinForm_matKronPow_vecKronPow",
    "NimbusSheaf.quadForm_matKronPow_vecKronPow",
    "NimbusSheaf.gramDet2_matKronPow_exact",
    "NimbusSheaf.gramDet2_matKronPow_nonneg",
    "NimbusSheaf.normalized_det2_gap_strict_increasing",
    "NimbusSheaf.gramDet2_matKronPow_monotone_and_strict",
    "NimbusSheaf.power_tower_amplification_threshold",
    "NimbusSheaf.power_tower_on_line_stable",
    "NimbusSheaf.lorentz_1_n_indefinite",
    "NimbusSheaf.signature_1_2_det2_obstruction_witness",
    "NimbusSheaf.signature_2_2_o2n_minor_obstruction_witness",
    "NimbusSheaf.kronecker_power_tower_witness_q",
)

# 18 Live kernel-pinned milestone signatures checked via `example : <ty> := @<decl>`
MILESTONE_TYPE_PINS: tuple[tuple[str, str], ...] = (
    (
        "NimbusSheaf.chooseMasks_length",
        "∀ (n r : Nat), (NimbusSheaf.chooseMasks n r).length = NimbusSheaf.binom n r",
    ),
    (
        "NimbusSheaf.mem_chooseMasks_iff",
        "∀ (n r : Nat) (α : NimbusSheaf.FaceMask n), "
        "α ∈ NimbusSheaf.chooseMasks n r ↔ NimbusSheaf.faceDegree n α = r",
    ),
    (
        "NimbusSheaf.normalizedFaceBezier_peak_one",
        "∀ (n r : Nat), 0 < r → ∀ (α : NimbusSheaf.FaceMask n), "
        "NimbusSheaf.faceDegree n α = r → ∀ (w : NimbusSheaf.Vec n), "
        "(∀ i : Fin n, α i = true → w i = NimbusSheaf.RatQ.inv (NimbusSheaf.RatQ.ofNat r)) → "
        "NimbusSheaf.normalizedFaceBezier n r α w = 1",
    ),
    (
        "NimbusSheaf.vieta_collapse_general",
        "∀ {d : Nat} (n r : Nat) (w : NimbusSheaf.Vec n) (P : NimbusSheaf.Vec d) (c : Fin d), "
        "NimbusSheaf.bezierSharedFaceSum n r w P c = "
        "((NimbusSheaf.RatQ.ofNat r ^ r) * NimbusSheaf.elemSymm n r w) * P c",
    ),
    (
        "NimbusSheaf.vieta_generating_identity",
        "∀ (n : Nat) (w : NimbusSheaf.Vec n) (t : NimbusSheaf.RatQ), "
        "NimbusSheaf.finProd n (fun i => (1 : NimbusSheaf.RatQ) + t * w i) = "
        "NimbusSheaf.finSum (n + 1) (fun r => NimbusSheaf.elemSymm n r.val w * (t ^ r.val))",
    ),
    (
        "NimbusSheaf.newton_identity_e2",
        "∀ (n : Nat) (w : NimbusSheaf.Vec n), "
        "(2 : NimbusSheaf.RatQ) * NimbusSheaf.elemSymm n 2 w = "
        "NimbusSheaf.powerSum n 1 w * NimbusSheaf.powerSum n 1 w - NimbusSheaf.powerSum n 2 w",
    ),
    (
        "NimbusSheaf.newton_identity_e3",
        "∀ (n : Nat) (w : NimbusSheaf.Vec n), "
        "(6 : NimbusSheaf.RatQ) * NimbusSheaf.elemSymm n 3 w = "
        "NimbusSheaf.powerSum n 1 w * NimbusSheaf.powerSum n 1 w * NimbusSheaf.powerSum n 1 w "
        "- (3 : NimbusSheaf.RatQ) * NimbusSheaf.powerSum n 1 w * NimbusSheaf.powerSum n 2 w "
        "+ (2 : NimbusSheaf.RatQ) * NimbusSheaf.powerSum n 3 w",
    ),
    (
        "NimbusSheaf.bezierManifold3_eq_vieta",
        "∀ {d : Nat} (n : Nat) (verts : Fin n → NimbusSheaf.Vec d) "
        "(r1 r2 r3 : Nat) (g1 g2 g3 : NimbusSheaf.RatQ) (P1 P2 P3 : NimbusSheaf.Vec d) (w : NimbusSheaf.Vec n), "
        "NimbusSheaf.bezierManifold3 n verts r1 r2 r3 g1 g2 g3 P1 P2 P3 w "
        "= NimbusSheaf.vietaManifold3 n verts r1 r2 r3 g1 g2 g3 P1 P2 P3 w",
    ),
    (
        "NimbusSheaf.bezierManifold3_vertex_exact",
        "∀ {d : Nat} (n : Nat) (verts : Fin n → NimbusSheaf.Vec d) "
        "(r1 r2 r3 : Nat), 2 ≤ r1 → 2 ≤ r2 → 2 ≤ r3 → "
        "∀ (g1 g2 g3 : NimbusSheaf.RatQ) (P1 P2 P3 : NimbusSheaf.Vec d) (k : Fin n), "
        "NimbusSheaf.bezierManifold3 n verts r1 r2 r3 g1 g2 g3 P1 P2 P3 (NimbusSheaf.vecBasis n k) = verts k",
    ),
    (
        "NimbusSheaf.curved_simplex_not_affine",
        "∀ {d : Nat} (verts : Fin 3 → NimbusSheaf.Vec d) "
        "(g2 g3 : NimbusSheaf.RatQ) (P2 P3 : NimbusSheaf.Vec d) (c : Fin d), g2 * P2 c ≠ 0 → "
        "¬ ∃ (b : NimbusSheaf.RatQ) (v : Fin 3 → NimbusSheaf.RatQ), "
        "(∀ w : NimbusSheaf.Vec 3, NimbusSheaf.IsSimplex 3 w → "
        "NimbusSheaf.bezierManifold3 3 verts 2 3 3 g2 g3 0 P2 P3 P3 w c "
        "= b + NimbusSheaf.finSum 3 (fun i => w i * v i))",
    ),
    (
        "NimbusSheaf.cellularSheafLaplacian_psd_and_normal",
        "∀ {nV nE d : Nat} (S : NimbusSheaf.CellularSheaf nV nE d), "
        "NimbusSheaf.matTranspose (NimbusSheaf.cellularSheafLaplacian S) = NimbusSheaf.cellularSheafLaplacian S "
        "∧ (∀ x : NimbusSheaf.Vec (nV * d), "
        "NimbusSheaf.vecDot (nV * d) x (NimbusSheaf.matVecMul (NimbusSheaf.cellularSheafLaplacian S) x) "
        "= NimbusSheaf.vecNormSq (nE * d) (NimbusSheaf.matVecMul (NimbusSheaf.sheafCoboundaryMat S) x) "
        "∧ (0 : NimbusSheaf.RatQ) ≤ NimbusSheaf.vecDot (nV * d) x (NimbusSheaf.matVecMul (NimbusSheaf.cellularSheafLaplacian S) x)) "
        "∧ NimbusSheaf.matNormalDefect (NimbusSheaf.cellularSheafLaplacian S) = NimbusSheaf.matZero (nV * d) (nV * d) "
        "∧ NimbusSheaf.henriciDefectSq (NimbusSheaf.cellularSheafLaplacian S) = 0 "
        "∧ NimbusSheaf.skewPartNormSq (NimbusSheaf.cellularSheafLaplacian S) = 0",
    ),
    (
        "NimbusSheaf.nonnormal_not_sheafLaplacian",
        "∀ {n : Nat} (T : NimbusSheaf.Mat n n), (0 : NimbusSheaf.RatQ) < NimbusSheaf.henriciDefectSq T → "
        "¬ ∃ (m : Nat) (B : NimbusSheaf.Mat m n), NimbusSheaf.sheafLaplacian B = T",
    ),
    (
        "NimbusSheaf.cayleySO2_orthogonal_and_det_one",
        "∀ (t : NimbusSheaf.RatQ), "
        "NimbusSheaf.IsOrthogonalMat (NimbusSheaf.cayleySO2 t) ∧ NimbusSheaf.det2Mat (NimbusSheaf.cayleySO2 t) = 1",
    ),
    (
        "NimbusSheaf.holonomyC3_flat_gauge_invariant",
        "∀ {d : Nat} (P01 P12 P20 G0 G1 G2 : NimbusSheaf.Mat d d), "
        "NimbusSheaf.IsOrthogonalMat G0 → NimbusSheaf.IsOrthogonalMat G1 → NimbusSheaf.IsOrthogonalMat G2 → "
        "(NimbusSheaf.holonomyC3 (NimbusSheaf.matMul (NimbusSheaf.matMul G1 P01) (NimbusSheaf.matTranspose G0)) "
        "(NimbusSheaf.matMul (NimbusSheaf.matMul G2 P12) (NimbusSheaf.matTranspose G1)) "
        "(NimbusSheaf.matMul (NimbusSheaf.matMul G0 P20) (NimbusSheaf.matTranspose G2)) "
        "= NimbusSheaf.matId d ↔ NimbusSheaf.holonomyC3 P01 P12 P20 = NimbusSheaf.matId d)",
    ),
    (
        "NimbusSheaf.weil_self_pairing_nonneg_iff_det2",
        "∀ {n : Nat} (G : NimbusSheaf.Mat n n), NimbusSheaf.IsSymmMat G → "
        "∀ (u v : NimbusSheaf.Vec n), "
        "(∀ c : NimbusSheaf.RatQ, (0 : NimbusSheaf.RatQ) ≤ NimbusSheaf.quadForm G (NimbusSheaf.twoVecCombo u v c)) "
        "↔ ((0 : NimbusSheaf.RatQ) ≤ NimbusSheaf.quadForm G u "
        "∧ (0 : NimbusSheaf.RatQ) ≤ NimbusSheaf.quadForm G v "
        "∧ (0 : NimbusSheaf.RatQ) ≤ NimbusSheaf.gramDet2 G u v)",
    ),
    (
        "NimbusSheaf.matKronPow_gram_psd",
        "∀ {m n : Nat} (B : NimbusSheaf.Mat m n) (k : Nat), "
        "NimbusSheaf.IsPSDMat (NimbusSheaf.matKronPow (NimbusSheaf.matMul (NimbusSheaf.matTranspose B) B) k)",
    ),
    (
        "NimbusSheaf.gramDet2_matKronPow_exact",
        "∀ {n : Nat} (G : NimbusSheaf.Mat n n) (u v : NimbusSheaf.Vec n) (k : Nat), "
        "NimbusSheaf.gramDet2 (NimbusSheaf.matKronPow G k) (NimbusSheaf.vecKronPow u k) (NimbusSheaf.vecKronPow v k) "
        "= (NimbusSheaf.quadForm G u * NimbusSheaf.quadForm G v) ^ k "
        "- (NimbusSheaf.bilinForm G u v * NimbusSheaf.bilinForm G u v) ^ k",
    ),
    (
        "NimbusSheaf.power_tower_amplification_threshold",
        "∀ {C eps q : NimbusSheaf.RatQ}, (0 : NimbusSheaf.RatQ) < eps → (1 : NimbusSheaf.RatQ) < q → "
        "∃ k : Nat, C - eps * (q ^ k) < 0",
    ),
)

STANDALONE_FORBIDDEN_NEEDLES: tuple[str, ...] = (
    "/ho" + "me/",
    "Pro" + "jects/" + "expe" + "dition",
    "tra" + "ck-" + "s2" + "64",
    "S2" + "64",
    "EX" + "P-" + "NIM" + "BUS",
    "EX" + "P-" + "P3" + "67",
    "EX" + "P-" + "RH-STE" + "PANOV",
    "POR" + "TALS_" + "364",
    "POR" + "TALS_" + "367",
    "BRI" + "EF_" + "nim" + "bus",
    "@g" + "0-" + "nim" + "bus",
    "@co" + "ord" + "inator",
)


class VerifierError(RuntimeError):
    """Fail-closed verifier exception carrying a deterministic machine code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require(cond: Any, code: str, message: str) -> None:
    if cond is not True:
        raise VerifierError(code, message)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ============================================================================
# Exact Rational Arithmetic Helpers (ZERO floats, ZERO ast.Div)
# ============================================================================

def q_from_int(n: int) -> Fraction:
    require(type(n) is int, "Q_TYPE_ERROR", f"Expected exact int, got {type(n).__name__}")
    return Fraction(n, 1)


def q_frac(num: int, den: int) -> Fraction:
    require(type(num) is int and type(den) is int, "Q_TYPE_ERROR", "Fraction expects exact ints")
    require(den != 0, "Q_DIV_ZERO", "Zero denominator")
    return Fraction(num, den)


def q_div(a: Fraction, b: Fraction) -> Fraction:
    require(isinstance(a, Fraction) and isinstance(b, Fraction), "Q_TYPE_ERROR", "q_div expects Fraction")
    require(b.numerator != 0, "Q_DIV_ZERO", "Division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def q_pow(a: Fraction, exp: int) -> Fraction:
    require(isinstance(a, Fraction) and type(exp) is int and exp >= 0, "Q_POW_ERROR", "Non-negative int exponent required")
    acc = Fraction(1, 1)
    base = a
    e = exp
    while e > 0:
        if (e & 1) == 1:
            acc = acc * base
        base = base * base
        e >>= 1
    return acc


def int_comb(n: int, r: int) -> int:
    require(type(n) is int and type(r) is int and n >= 0 and r >= 0, "COMB_ARGS", "Non-negative ints required")
    if r > n:
        return 0
    k = r if r <= n - r else n - r
    num = 1
    den = 1
    for i in range(1, k + 1):
        num = num * (n - k + i)
        den = den * i
    return num // den


def q_str(x: Fraction) -> str:
    require(isinstance(x, Fraction), "Q_TYPE_ERROR", f"Expected Fraction, got {type(x).__name__}")
    if x.denominator == 1:
        return str(x.numerator)
    return f"{x.numerator}/{x.denominator}"


# ============================================================================
# Hardened Filesystem I/O (O_NOFOLLOW + Ancestor Walk + fstat + Atomic Write)
# ============================================================================

def _open_dir_chain(path: Path) -> int:
    """Open directory via segment-by-segment O_DIRECTORY|O_NOFOLLOW ancestor walk."""
    require(isinstance(path, Path), "PATH_TYPE", "Expected Path")
    raw_str = os.fspath(path)
    require("\x00" not in raw_str, "PATH_NUL", "NUL byte in path")
    abs_str = os.path.abspath(raw_str)
    parts = [p for p in abs_str.split("/") if p]
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
    dfd = os.open("/", flags)
    try:
        for seg in parts:
            require(seg not in (".", ".."), "PATH_DOTSEG", f"Unexpected segment {seg!r}")
            try:
                nxt = os.open(seg, flags, dir_fd=dfd)
            except OSError as exc:
                if exc.errno in (errno.ELOOP, errno.ENOTDIR):
                    raise VerifierError("SYMLINK_ANCESTOR", f"Symlink or non-directory ancestor at {seg!r} in {abs_str}") from exc
                raise VerifierError("DIR_OPEN_FAILED", f"Cannot open ancestor {seg!r} in {abs_str}: {exc}") from exc
            old_dfd = dfd
            dfd = nxt
            os.close(old_dfd)
        return dfd
    except Exception:
        if dfd >= 0:
            try:
                os.close(dfd)
            except OSError:
                pass
        raise


def safe_read_bytes(path: Path, max_bytes: int = MAX_READ_BYTES) -> bytes:
    """Read regular file safely via ancestor dirfd walk + O_NOFOLLOW + pre/post fstat parity."""
    abs_p = Path(os.path.abspath(os.fspath(path)))
    parent = abs_p.parent
    leaf = abs_p.name
    require(bool(leaf) and leaf not in (".", ".."), "BAD_LEAF", f"Invalid filename {leaf!r}")
    dfd = _open_dir_chain(parent)
    fd = -1
    try:
        flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
        try:
            fd = os.open(leaf, flags, dir_fd=dfd)
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                raise VerifierError("SYMLINK_LEAF", f"Symlink leaf rejected: {abs_p}") from exc
            raise VerifierError("FILE_OPEN_FAILED", f"Cannot open {abs_p}: {exc}") from exc
        st_pre = os.fstat(fd)
        require(stat.S_ISREG(st_pre.st_mode), "NON_REGULAR_FILE", f"Non-regular file rejected: {abs_p}")
        require(st_pre.st_size <= max_bytes, "FILE_TOO_LARGE", f"File exceeds cap ({st_pre.st_size} > {max_bytes}): {abs_p}")
        chunks: list[bytes] = []
        total = 0
        while True:
            buf = os.read(fd, 65536)
            if not buf:
                break
            total += len(buf)
            require(total <= max_bytes, "FILE_TOO_LARGE", f"File grew past cap while reading: {abs_p}")
            chunks.append(buf)
        st_post = os.fstat(fd)
        require(stat.S_ISREG(st_post.st_mode), "NON_REGULAR_FILE", f"Post-read non-regular file: {abs_p}")
        require(
            st_pre.st_dev == st_post.st_dev
            and st_pre.st_ino == st_post.st_ino
            and st_pre.st_size == st_post.st_size
            and total == st_pre.st_size,
            "FSTAT_TOCTOU",
            f"Pre/post fstat mismatch on {abs_p}",
        )
        return b"".join(chunks)
    finally:
        if fd >= 0:
            try:
                os.close(fd)
            except OSError:
                pass
        try:
            os.close(dfd)
        except OSError:
            pass


def decode_lf_utf8(raw: bytes, label: str) -> str:
    require(b"\r" not in raw, "CRLF_FOUND", f"CR byte rejected in {label}")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerifierError("UTF8_DECODE_ERROR", f"Invalid UTF-8 in {label}: {exc}") from exc


def safe_write_lf_utf8(path: Path, text: str) -> None:
    """Atomic LF-only UTF-8 write via O_CREAT|O_EXCL|O_NOFOLLOW + fsync(fd) + os.replace + fsync(dirfd)."""
    require("\r" not in text, "CRLF_WRITE", f"Attempted CR write to {path}")
    data = text.encode("utf-8")
    abs_p = Path(os.path.abspath(os.fspath(path)))
    parent = abs_p.parent
    leaf = abs_p.name
    require(bool(leaf) and leaf not in (".", ".."), "BAD_LEAF", f"Invalid filename {leaf!r}")
    dfd = _open_dir_chain(parent)
    tmp_name = f".{leaf}.tmp.{os.getpid()}"
    fd = -1
    created_tmp = False
    try:
        # Ensure target itself is not a symlink if it exists
        try:
            st_dst = os.lstat(leaf, dir_fd=dfd)
            require(stat.S_ISREG(st_dst.st_mode), "SYMLINK_OR_NONREG_DST", f"Destination is not a regular file: {abs_p}")
        except FileNotFoundError:
            pass
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC
        fd = os.open(tmp_name, flags, 0o644, dir_fd=dfd)
        created_tmp = True
        view = memoryview(data)
        written = 0
        while written < len(data):
            n = os.write(fd, view[written:])
            require(n > 0, "SHORT_WRITE", f"Zero-byte write on {abs_p}")
            written += n
        os.fsync(fd)
        fd_to_close = fd
        fd = -1
        os.close(fd_to_close)
        os.replace(tmp_name, leaf, src_dir_fd=dfd, dst_dir_fd=dfd)
        created_tmp = False
        os.fsync(dfd)
    finally:
        if fd >= 0:
            try:
                os.close(fd)
            except OSError:
                pass
        if created_tmp:
            try:
                os.unlink(tmp_name, dir_fd=dfd)
            except OSError:
                pass
        try:
            os.close(dfd)
        except OSError:
            pass


def safe_path_exists_reg(path: Path) -> bool:
    """Check if regular file exists via O_NOFOLLOW ancestor walk; raises on symlink."""
    abs_p = Path(os.path.abspath(os.fspath(path)))
    parent = abs_p.parent
    leaf = abs_p.name
    try:
        dfd = _open_dir_chain(parent)
    except VerifierError as exc:
        if exc.code == "DIR_OPEN_FAILED":
            return False
        raise
    try:
        try:
            st = os.lstat(leaf, dir_fd=dfd)
        except FileNotFoundError:
            return False
        if stat.S_ISLNK(st.st_mode):
            raise VerifierError("SYMLINK_LEAF", f"Symlink rejected at {abs_p}")
        require(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"Non-regular file at {abs_p}")
        return True
    finally:
        os.close(dfd)


# ============================================================================
# Strict JSON Parsing, Canonical Encoding, & Strict-Type Equality
# ============================================================================

def _parse_int_bounded(raw: str) -> int:
    digits = raw[1:] if raw.startswith("-") else raw
    require(len(digits) <= MAX_INT_DIGITS, "JSON_INT_TOO_LONG", f"JSON int exceeds {MAX_INT_DIGITS} digits")
    return int(raw)


def _reject_json_float(raw: str) -> Any:
    raise VerifierError("JSON_FLOAT_FORBIDDEN", f"Float literal forbidden in exact-Q JSON: {raw!r}")


def _reject_json_constant(raw: str) -> Any:
    raise VerifierError("JSON_NONFINITE", f"Non-finite JSON constant forbidden: {raw!r}")


def _no_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        require(k not in out, "JSON_DUP_KEY", f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def strict_json_loads(text: str, label: str = "json") -> Any:
    require("\r" not in text, "CRLF_FOUND", f"CR byte in {label}")
    try:
        return json.loads(
            text,
            object_pairs_hook=_no_duplicate_keys,
            parse_int=_parse_int_bounded,
            parse_float=_reject_json_float,
            parse_constant=_reject_json_constant,
        )
    except VerifierError:
        raise
    except Exception as exc:
        raise VerifierError("JSON_PARSE_ERROR", f"Invalid JSON in {label}: {exc}") from exc


def canonical_json_bytes(obj: Any) -> bytes:
    encoded = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False, ensure_ascii=True)
    return encoded.encode("utf-8")


def pretty_json_text(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, indent=2, allow_nan=False, ensure_ascii=True) + "\n"


def strict_json_eq(a: Any, b: Any) -> bool:
    """Strict-type JSON structural equality (never equates True == 1)."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        if len(a) != len(b) or set(a.keys()) != set(b.keys()):
            return False
        return all(strict_json_eq(a[k], b[k]) for k in a)
    if isinstance(a, list):
        if len(a) != len(b):
            return False
        return all(strict_json_eq(x, y) for x, y in zip(a, b))
    return a == b


# ============================================================================
# Hardened Character-by-Character Lean 4 Lexer (Nested Comments + interp_stack)
# ============================================================================

def lean_strip_comments_and_strings(src: str) -> str:
    """
    Character-by-character Lean 4 lexer replacing comment bodies, normal string
    contents, raw string contents (`r"..."` / `r#"..."#`), interpolated string
    literal text (`s!"..."` / `ident!"..."` while PRESERVING `{...}` code holes
    via `interp_stack`!), and char literals (`'a'` / `'\\''`) with spaces while
    preserving exact newlines and line numbers.
    """
    n = len(src)
    out: list[str] = []
    i = 0
    comment_depth = 0
    # interp_stack entries: (brace_depth_inside_hole,)
    interp_stack: list[int] = []
    in_interp_text = False

    def is_ident_start(ch: str) -> bool:
        return ch.isalpha() or ch == "_"

    def is_ident_cont(ch: str) -> bool:
        return ch.isalnum() or ch in ("_", "'")

    while i < n:
        ch = src[i]

        # Inside nested block comment `/- ... -/`
        if comment_depth > 0:
            if ch == "/" and i + 1 < n and src[i + 1] == "-":
                comment_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and i + 1 < n and src[i + 1] == "/":
                comment_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        # Inside interpolated string text portion (outside `{...}` holes)
        if in_interp_text:
            if ch == "\\":
                if i + 1 < n:
                    out.append("\n" if src[i + 1] == "\n" else "  ")
                    i += 2
                else:
                    raise VerifierError("LEAN_LEX_UNTERM_ESC", "Unterminated escape in interpolated string")
            elif ch == '"':
                in_interp_text = False
                out.append(" ")
                i += 1
            elif ch == "{":
                in_interp_text = False
                interp_stack.append(0)
                out.append("{")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        # Normal Lean code state (possibly inside an interpolated `{...}` hole)
        if ch == "/" and i + 1 < n and src[i + 1] == "-":
            comment_depth = 1
            out.append("  ")
            i += 2
            continue

        if ch == "-" and i + 1 < n and src[i + 1] == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # Raw string literal: r"..." or r#"..."# (0 or more '#')
        if ch == "r" and (i == 0 or not is_ident_cont(src[i - 1])):
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            hashes = j - (i + 1)
            if j < n and src[j] == '"':
                out.append(" " * (j - i + 1))
                i = j + 1
                closed = False
                while i < n:
                    if src[i] == '"':
                        k = i + 1
                        while k < n and (k - (i + 1)) < hashes and src[k] == "#":
                            k += 1
                        if (k - (i + 1)) == hashes:
                            out.append(" " * (hashes + 1))
                            i = k
                            closed = True
                            break
                    if src[i] == "\n":
                        out.append("\n")
                    else:
                        out.append(" ")
                    i += 1
                require(closed, "LEAN_LEX_UNTERM_RAW_STR", "Unterminated raw string literal")
                continue

        # Interpolated string literal: <ident>!"..."
        if is_ident_start(ch) and (i == 0 or not is_ident_cont(src[i - 1])):
            j = i + 1
            while j < n and is_ident_cont(src[j]):
                j += 1
            if j + 1 < n and src[j] == "!" and src[j + 1] == '"':
                out.append(" " * (j + 2 - i))
                i = j + 2
                in_interp_text = True
                continue

        # Normal double-quoted string literal
        if ch == '"':
            out.append(" ")
            i += 1
            closed = False
            while i < n:
                if src[i] == "\\":
                    if i + 1 < n:
                        out.append("\n" if src[i + 1] == "\n" else "  ")
                        i += 2
                    else:
                        raise VerifierError("LEAN_LEX_UNTERM_STR", "Unterminated escape in string literal")
                elif src[i] == '"':
                    out.append(" ")
                    i += 1
                    closed = True
                    break
                elif src[i] == "\n":
                    out.append("\n")
                    i += 1
                else:
                    out.append(" ")
                    i += 1
            require(closed, "LEAN_LEX_UNTERM_STR", "Unterminated string literal")
            continue

        # Character literal `'a'` or `'\''` or `'\n'` (not identifier prime suffix like `h'`)
        if ch == "'" and (i == 0 or not is_ident_cont(src[i - 1])):
            if i + 2 < n and src[i + 1] == "\\" and i + 3 < n and src[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if i + 2 < n and src[i + 1] != "'" and src[i + 1] != "\n" and src[i + 2] == "'":
                out.append("   ")
                i += 3
                continue

        # Brace tracking for interpolation holes
        if interp_stack:
            if ch == "{":
                interp_stack[-1] += 1
                out.append(ch)
                i += 1
                continue
            if ch == "}":
                if interp_stack[-1] == 0:
                    interp_stack.pop()
                    in_interp_text = True
                    out.append("}")
                    i += 1
                    continue
                interp_stack[-1] -= 1
                out.append(ch)
                i += 1
                continue

        out.append(ch)
        i += 1

    require(comment_depth == 0, "LEAN_LEX_UNTERM_COMMENT", "Unterminated nested block comment")
    require(not in_interp_text and not interp_stack, "LEAN_LEX_UNTERM_INTERP", "Unterminated interpolated string")
    return "".join(out)


BANNED_LEAN_TOKENS: tuple[tuple[str, str], ...] = (
    ("LEAN_BANNED_SORRY", r"\bsorry\b"),
    ("LEAN_BANNED_ADMIT", r"\badmit\b"),
    ("LEAN_BANNED_AXIOM", r"\baxiom\b"),
    ("LEAN_BANNED_UNSAFE", r"\bunsafe\b"),
    ("LEAN_BANNED_IMPLEMENTED_BY", r"\bimplemented_by\b"),
    ("LEAN_BANNED_EXTERN", r"\bextern\b"),
    ("LEAN_BANNED_NATIVE_DECIDE", r"\bnative_decide\b"),
    ("LEAN_BANNED_OF_REDUCE_BOOL", r"\bofReduceBool\b"),
    ("LEAN_BANNED_OF_REDUCE_NAT", r"\bofReduceNat\b"),
    ("LEAN_BANNED_TRUST_COMPILER", r"\btrustCompiler\b"),
    ("LEAN_BANNED_CLASSICAL", r"\bClassical\b"),
    ("LEAN_BANNED_OPEN", r"\bopen\b"),
    ("LEAN_BANNED_PARTIAL", r"\bpartial\b"),
    ("LEAN_BANNED_SCOPED", r"\bscoped\b"),
    ("LEAN_BANNED_LOCAL", r"\blocal\b"),
    ("LEAN_BANNED_MUTUAL", r"\bmutual\b"),
    ("LEAN_BANNED_VARIABLE", r"\bvariable\b"),
    ("LEAN_BANNED_INCLUDE", r"\binclude\b"),
    ("LEAN_BANNED_EXPORT", r"\bexport\b"),
    ("LEAN_BANNED_ATTRIBUTE", r"\battribute\b"),
    ("LEAN_BANNED_SET_OPTION", r"\bset_option\b"),
    ("LEAN_BANNED_OPAQUE", r"\bopaque\b"),
    ("LEAN_BANNED_ELAB", r"\belab\b"),
    ("LEAN_BANNED_SYNTAX", r"\bsyntax\b"),
    ("LEAN_BANNED_MACRO", r"\bmacro\b"),
    ("LEAN_BANNED_NOTATION", r"\bnotation\b"),
    ("LEAN_BANNED_RUN_CMD", r"\brun_cmd\b"),
    ("LEAN_BANNED_ADD_DECL", r"\baddDecl\b"),
    ("LEAN_BANNED_DERIVING", r"\bderiving\b"),
    ("LEAN_BANNED_SIMP", r"\bsimp\b"),
    ("LEAN_BANNED_DSIMP", r"\bdsimp\b"),
    ("LEAN_BANNED_FLOAT", r"\bFloat\b"),
    ("LEAN_BANNED_MATHLIB", r"\bMathlib\b"),
    ("LEAN_BANNED_GRIND_BV", r"\bGrind\.BVDecide\b"),
    ("LEAN_BANNED_HASH_CHECK", r"#check\b"),
    ("LEAN_BANNED_HASH_EVAL", r"#eval\b"),
    ("LEAN_BANNED_HASH_REDUCE", r"#reduce\b"),
    ("LEAN_BANNED_ATTR_BRACKET", r"@\["),
    ("LEAN_BANNED_DECIDE_CFG", r"\bdecide\s*\(\s*config\b"),
)

# Lean 4 Unicode identifier classes (letters/'_' start; word chars, primes, '?', '!',
# and Unicode subscript/superscript/modifier chars capturing e.g. lift₂, indOn₂, indOn₃).
_LEAN_ID_START = r"[^\W\d]"
_LEAN_ID_CONT = r"[\w'?!\u00b2\u00b3\u00b9\u1d40-\u1d6a\u2070-\u209f]"
_LEAN_ID = rf"{_LEAN_ID_START}{_LEAN_ID_CONT}*"
_LEAN_QUAL_ID = rf"{_LEAN_ID}(?:\.{_LEAN_ID})*"

DECL_HEAD_RE = re.compile(
    rf"^(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+({_LEAN_ID})(?=\s|[:({{\[]|\.\{{|$)"
)
PRIVATE_DECL_RE = re.compile(
    rf"^private\s+(theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+({_LEAN_ID})(?=\s|[:({{\[]|\.\{{|$)"
)
ANY_DECL_START_RE = re.compile(
    r"^(?:private\s+|protected\s+|noncomputable\s+)?(theorem|lemma|def|abbrev|structure|inductive|class|instance)\b"
)
ANON_INST_RE = re.compile(r"^(?:private\s+|protected\s+)?instance\s*[:(\[{]")
NS_RE = re.compile(rf"^namespace\s+({_LEAN_QUAL_ID})(?=\s|$)")
END_RE = re.compile(rf"^end\s+({_LEAN_QUAL_ID})(?=\s|$)")
IMPORT_RE = re.compile(r"^import\s+([A-Za-z0-9_.]+)\s*$")
PRINT_AX_RE = re.compile(rf"^#print\s+axioms\s+({_LEAN_QUAL_ID})\s*$")


def audit_lean_source_text(rel_name: str, src: str, is_verify_axioms: bool = False) -> dict[str, Any]:
    """Static lexer-driven audit of a single Lean source file."""
    cleaned = lean_strip_comments_and_strings(src)
    for code, pat in BANNED_LEAN_TOKENS:
        m = re.search(pat, cleaned)
        require(m is None, code, f"Banned Lean token matching {pat!r} in {rel_name}")

    lines = cleaned.splitlines()
    saw_non_import = False
    imports: list[str] = []
    ns_stack: list[str] = []
    decls: list[tuple[str, str]] = []
    print_axioms: list[str] = []

    for lineno, line in enumerate(lines, 1):
        stripped = line.strip()
        if not stripped:
            continue
        m_imp = IMPORT_RE.match(stripped)
        if m_imp:
            require(not saw_non_import, "LEAN_MIDFILE_IMPORT", f"Mid-file import at {rel_name}:{lineno}")
            mod = m_imp.group(1)
            require(
                mod == "NimbusSheaf" or mod.startswith("NimbusSheaf."),
                "LEAN_NON_INIT_IMPORT",
                f"Forbidden non-project import {mod!r} in {rel_name}:{lineno}",
            )
            imports.append(mod)
            continue
        saw_non_import = True

        if is_verify_axioms:
            m_pa = PRINT_AX_RE.match(stripped)
            require(m_pa is not None, "VERIFY_AXIOMS_UNEXPECTED_LINE", f"Unexpected statement in VerifyAxioms.lean:{lineno}: {stripped!r}")
            print_axioms.append(m_pa.group(1))
            continue

        # Library / root files must not contain `#print`
        require("#print" not in stripped, "LEAN_UNEXPECTED_PRINT", f"Unexpected #print in {rel_name}:{lineno}")
        require(ANON_INST_RE.match(stripped) is None, "LEAN_UNLISTED_INSTANCE", f"Anonymous instance in {rel_name}:{lineno}")

        m_ns = NS_RE.match(line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            continue
        m_end = END_RE.match(line)
        if m_end:
            require(bool(ns_stack) and ns_stack[-1] == m_end.group(1), "LEAN_NS_MISMATCH", f"Mismatched end {m_end.group(1)!r} in {rel_name}:{lineno}")
            ns_stack.pop()
            continue

        if ANY_DECL_START_RE.match(stripped):
            require(line == line.lstrip(), "LEAN_INDENTED_DECL", f"Indented declaration head in {rel_name}:{lineno}: {stripped!r}")
            if stripped.startswith("private "):
                m_priv = PRIVATE_DECL_RE.match(line)
                require(m_priv is not None, "LEAN_UNPARSED_DECL", f"Unparsed private declaration head in {rel_name}:{lineno}: {stripped!r}")
                require(m_priv.group(1) != "instance", "LEAN_UNLISTED_INSTANCE", f"Private instance forbidden in {rel_name}:{lineno}")
                continue
            m_decl = DECL_HEAD_RE.match(line)
            require(m_decl is not None, "LEAN_UNPARSED_DECL", f"Unparsed public declaration head in {rel_name}:{lineno}: {stripped!r}")
            kind, name = m_decl.group(1), m_decl.group(2)
            fq = ".".join(ns_stack + [name])
            if kind == "instance":
                require(fq in ALLOWED_NAMED_INSTANCES, "LEAN_UNLISTED_INSTANCE", f"Unlisted instance {fq!r} in {rel_name}:{lineno}")
            decls.append((kind, fq))

    require(not ns_stack, "LEAN_UNCLOSED_NS", f"Unclosed namespace {ns_stack} in {rel_name}")
    return {
        "rel_name": rel_name,
        "imports": imports,
        "decls": decls,
        "print_axioms": print_axioms,
    }


def parse_and_audit_lakefile_toml(text: str) -> dict[str, Any]:
    """Strict dict-typed whitelist parser for lakefile.toml (zero external tomllib assumptions)."""
    allowed_top_keys = frozenset({"name", "version", "license", "defaultTargets"})
    allowed_lib_keys = frozenset({"name", "globs"})
    section = "top"
    top_kv: dict[str, Any] = {}
    lib_kv: dict[str, Any] = {}
    lib_count = 0

    for lineno, raw_line in enumerate(text.splitlines(), 1):
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        if line == "[[lean_lib]]":
            lib_count += 1
            require(lib_count == 1, "LAKEFILE_MULTI_LIB", "Expected exactly one [[lean_lib]] section")
            section = "lean_lib"
            continue
        require(not line.startswith("["), "LAKEFILE_BAD_SECTION", f"Forbidden section {line!r} at line {lineno}")
        require("=" in line, "LAKEFILE_SYNTAX", f"Malformed line {lineno} in lakefile.toml")
        key, val_s = [p.strip() for p in line.split("=", 1)]
        require("leanOptions" != key and "require" != key, "LAKEFILE_FORBIDDEN_KEY", f"Forbidden key {key!r}")
        parsed = strict_json_loads(val_s, f"lakefile.toml:{lineno}")
        if section == "top":
            require(key in allowed_top_keys, "LAKEFILE_UNKNOWN_KEY", f"Unknown top key {key!r}")
            require(key not in top_kv, "LAKEFILE_DUP_KEY", f"Duplicate top key {key!r}")
            top_kv[key] = parsed
        else:
            require(key in allowed_lib_keys, "LAKEFILE_UNKNOWN_KEY", f"Unknown lean_lib key {key!r}")
            require(key not in lib_kv, "LAKEFILE_DUP_KEY", f"Duplicate lean_lib key {key!r}")
            lib_kv[key] = parsed

    require(top_kv.get("name") == "NimbusSheaf", "LAKEFILE_NAME", f"Unexpected package name: {top_kv.get('name')!r}")
    require(top_kv.get("license") == "Apache-2.0", "LAKEFILE_LICENSE", f"Unexpected license: {top_kv.get('license')!r}")
    require(top_kv.get("defaultTargets") == ["NimbusSheaf"], "LAKEFILE_TARGETS", "Unexpected defaultTargets")
    require(lib_count == 1 and lib_kv.get("name") == "NimbusSheaf", "LAKEFILE_LIB", "Unexpected lean_lib")
    require(lib_kv.get("globs") == ["NimbusSheaf", "NimbusSheaf.*"], "LAKEFILE_GLOBS", "Unexpected globs")
    return {"top": top_kv, "lean_lib": lib_kv}


def audit_lean_package_static(lean_dir: Path) -> dict[str, Any]:
    """Static audit of toolchain, lakefile.toml, lake-manifest.json, and all Lean sources."""
    tc_raw = safe_read_bytes(lean_dir.joinpath("lean-toolchain"))
    tc = decode_lf_utf8(tc_raw, "lean-toolchain").strip()
    require(tc == EXPECTED_TOOLCHAIN, "TOOLCHAIN_MISMATCH", f"Expected {EXPECTED_TOOLCHAIN!r}, got {tc!r}")

    lf_raw = safe_read_bytes(lean_dir.joinpath("lakefile.toml"))
    lf_txt = decode_lf_utf8(lf_raw, "lakefile.toml")
    parse_and_audit_lakefile_toml(lf_txt)

    lm_raw = safe_read_bytes(lean_dir.joinpath("lake-manifest.json"))
    lm_obj = strict_json_loads(decode_lf_utf8(lm_raw, "lake-manifest.json"), "lake-manifest.json")
    require(isinstance(lm_obj, dict), "MANIFEST_TYPE", "lake-manifest.json must be object")
    pkgs = lm_obj.get("packages")
    require(isinstance(pkgs, list) and len(pkgs) == 0, "MANIFEST_NONEMPTY_PACKAGES", f"Expected packages=[], got {pkgs!r}")
    require(lm_obj.get("name") == "NimbusSheaf", "MANIFEST_NAME", f"Unexpected manifest name: {lm_obj.get('name')!r}")

    # Ensure no stray `.lean` files exist under lean_dir
    discovered_lean: list[str] = []
    for cur_root, dirs, files in os.walk(os.fspath(lean_dir), followlinks=False):
        dirs.sort()
        files.sort()
        for d in dirs:
            require(d != ".lake" and d != "__pycache__", "HYGIENE_STRAY_DIR", f"Forbidden directory {d!r} under lean/")
        for fn in files:
            p = Path(cur_root).joinpath(fn)
            st = os.lstat(os.fspath(p))
            require(not stat.S_ISLNK(st.st_mode), "SYMLINK_FOUND", f"Symlink found under lean/: {p}")
            if fn.endswith(".lean"):
                rel = os.path.relpath(os.fspath(p), os.fspath(lean_dir)).replace("\\", "/")
                discovered_lean.append(rel)
    require(
        sorted(discovered_lean) == sorted(EXPECTED_LEAN_ALL_FILES),
        "LEAN_FILE_SET_MISMATCH",
        f"Expected {sorted(EXPECTED_LEAN_ALL_FILES)}, found {sorted(discovered_lean)}",
    )

    lean_shas: dict[str, str] = {}
    all_public_decls: list[str] = []
    per_module_counts: dict[str, dict[str, int]] = {}
    total_theorems = 0
    verify_axioms_names: list[str] = []

    for rel in EXPECTED_LEAN_ALL_FILES:
        raw = safe_read_bytes(lean_dir.joinpath(rel))
        txt = decode_lf_utf8(raw, f"lean/{rel}")
        lean_shas[rel] = sha256_bytes(raw)
        res = audit_lean_source_text(rel, txt, is_verify_axioms=(rel == "VerifyAxioms.lean"))
        if rel in EXPECTED_LEAN_LIB_FILES:
            decls = res["decls"]
            names = [fq for _, fq in decls]
            require(len(names) == len(set(names)), "DUPLICATE_PUBLIC_DECL", f"Duplicate decl in {rel}")
            thm_cnt = sum(1 for k, _ in decls if k in ("theorem", "lemma"))
            exp_tot, exp_thm = EXPECTED_DECL_COUNTS[rel]
            require(
                len(decls) == exp_tot and thm_cnt == exp_thm,
                "DECL_COUNT_MISMATCH",
                f"{rel}: expected ({exp_tot}, {exp_thm}), got ({len(decls)}, {thm_cnt})",
            )
            per_module_counts[rel] = {"public_decls": len(decls), "theorems": thm_cnt}
            all_public_decls.extend(names)
            total_theorems += thm_cnt
        elif rel == "VerifyAxioms.lean":
            va_names = res["print_axioms"]
            require(len(va_names) == len(set(va_names)), "VERIFY_AXIOMS_DUP", "Duplicate #print axioms line")
            verify_axioms_names = va_names

    require(len(all_public_decls) == len(set(all_public_decls)), "CROSS_FILE_DUP_DECL", "Cross-file duplicate decl")
    require(
        len(all_public_decls) == EXPECTED_TOTAL_PUBLIC_DECLS and total_theorems == EXPECTED_TOTAL_THEOREMS,
        "TOTAL_DECL_MISMATCH",
        f"Expected ({EXPECTED_TOTAL_PUBLIC_DECLS}, {EXPECTED_TOTAL_THEOREMS}), got ({len(all_public_decls)}, {total_theorems})",
    )
    require(
        set(verify_axioms_names) == set(all_public_decls) and len(verify_axioms_names) == len(all_public_decls),
        "VERIFY_AXIOMS_COVERAGE_MISMATCH",
        "VerifyAxioms.lean does not form an exact 1-to-1 bijection with library public declarations",
    )
    pub_set = set(all_public_decls)
    for core_thm in EXPECTED_CORE_THEOREMS:
        require(core_thm in pub_set, "MISSING_CORE_THEOREM", f"Missing required core theorem {core_thm!r}")

    return {
        "toolchain": tc,
        "packages_count": 0,
        "lean_files_sha256": lean_shas,
        "per_module_counts": per_module_counts,
        "total_public_decls": len(all_public_decls),
        "total_theorems": total_theorems,
        "public_decls": all_public_decls,
        "lakefile_sha256": sha256_bytes(lf_raw),
        "lake_manifest_sha256": sha256_bytes(lm_raw),
        "lean_toolchain_sha256": sha256_bytes(tc_raw),
    }


# ============================================================================
# Live Isolated /tmp Lean 4.36.0 Verification
# ============================================================================

def _check_lean_output_clean(combined: str, stage: str) -> None:
    for line in combined.splitlines():
        low = line.lower()
        if "warning:" in low or "error:" in low or "sorry" in low:
            raise VerifierError("LEAN_BUILD_WARNING_OR_ERROR", f"{stage} emitted warning/error: {line}")


def parse_verify_axioms_output(stdout_text: str, expected_decls: list[str]) -> dict[str, Any]:
    lines = [ln.strip() for ln in stdout_text.splitlines() if ln.strip()]
    seen: dict[str, list[str]] = {}
    zero_ax_re = re.compile(rf"^'({_LEAN_QUAL_ID})' does not depend on any axioms$")
    dep_ax_re = re.compile(rf"^'({_LEAN_QUAL_ID})' depends on axioms: \[([^\]]*)\]$")

    for ln in lines:
        m0 = zero_ax_re.match(ln)
        if m0:
            name = m0.group(1)
            require(name not in seen, "AXIOM_OUT_DUP", f"Duplicate axiom output for {name}")
            seen[name] = []
            continue
        md = dep_ax_re.match(ln)
        require(md is not None, "AXIOM_OUT_UNEXPECTED", f"Unexpected VerifyAxioms output line: {ln!r}")
        name = md.group(1)
        require(name not in seen, "AXIOM_OUT_DUP", f"Duplicate axiom output for {name}")
        axs = [a.strip() for a in md.group(2).split(",") if a.strip()]
        for ax in axs:
            require(ax in PERMITTED_AXIOMS, "FORBIDDEN_AXIOM", f"Forbidden axiom {ax!r} on {name!r}")
        seen[name] = sorted(axs)

    exp_set = set(expected_decls)
    require(set(seen.keys()) == exp_set and len(seen) == len(expected_decls),
            "AXIOM_OUT_COVERAGE",
            f"VerifyAxioms output mismatch: expected {len(expected_decls)}, got {len(seen)}")
    zero_count = sum(1 for v in seen.values() if len(v) == 0)
    propext_only = sum(1 for v in seen.values() if v == ["propext"])
    quot_only = sum(1 for v in seen.values() if v == ["Quot.sound"])
    both_count = sum(1 for v in seen.values() if v == ["Quot.sound", "propext"])
    return {
        "declarations_verified": len(seen),
        "zero_axiom_count": zero_count,
        "propext_only_count": propext_only,
        "quot_sound_only_count": quot_only,
        "propext_and_quot_sound_count": both_count,
        "forbidden_axiom_count": 0,
    }


def parse_full_env_audit_output(stdout_text: str, expected_public: list[str]) -> dict[str, Any]:
    total = -1
    bad = -1
    seen_consts: set[str] = set()
    for raw_ln in stdout_text.splitlines():
        ln = raw_ln.strip()
        if not ln:
            continue
        if ln.startswith("FORBIDDEN "):
            raise VerifierError("FULL_ENV_FORBIDDEN_AXIOM", ln)
        if ln.startswith("CONST "):
            seen_consts.add(ln[len("CONST "):].strip())
            continue
        m = re.match(r"^FULL_ENV_AUDIT total=(\d+) bad=(\d+)$", ln)
        if m:
            total = _parse_int_bounded(m.group(1))
            bad = _parse_int_bounded(m.group(2))
            continue
        raise VerifierError("FULL_ENV_UNEXPECTED_LINE", f"Unexpected full-env audit line: {ln!r}")

    require(total > 0 and bad == 0, "FULL_ENV_AUDIT_FAILED", f"Full-env audit failed: total={total}, bad={bad}")
    require(len(seen_consts) == total, "FULL_ENV_COUNT_MISMATCH", f"Expected {total} CONST lines, saw {len(seen_consts)}")
    missing = [d for d in expected_public if d not in seen_consts]
    require(len(missing) == 0, "FULL_ENV_UNAUDITED_PUBLIC", f"Unaudited public decls: {missing[:5]}")
    return {
        "full_env_constants_audited": total,
        "full_env_forbidden_axioms": bad,
        "full_env_unaudited_public": 0,
    }


def run_live_lean_verification(lean_dir: Path, static_info: dict[str, Any]) -> dict[str, Any]:
    """Run isolated /tmp Lean 4.36.0 version probe, lake build, VerifyAxioms, collectAxioms, and milestone pins."""
    env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "HOME": os.environ.get("HOME", ""),
        "LANG": "C.UTF-8",
        "LC_ALL": "C.UTF-8",
    }
    try:
        ver_proc = subprocess.run(
            ["lean", "--version"],
            capture_output=True,
            text=True,
            timeout=30,
            env=env,
            check=False,
        )
    except (OSError, subprocess.SubprocessError) as exc:
        raise VerifierError("LEAN_VERSION_EXEC_FAIL", f"Failed to run lean --version: {exc}") from exc
    require(ver_proc.returncode == 0, "LEAN_VERSION_RC", f"lean --version RC={ver_proc.returncode}")
    ver_line = ver_proc.stdout.strip().splitlines()[0] if ver_proc.stdout.strip() else ""
    require(EXPECTED_LEAN_VERSION_SUBSTR in ver_line, "LEAN_VERSION_MISMATCH", f"Unexpected lean version: {ver_line!r}")

    with tempfile.TemporaryDirectory(prefix="nimbus_sheaf_live_") as tmp_str:
        tmp_dir = Path(tmp_str)
        os.makedirs(tmp_dir.joinpath("NimbusSheaf"), exist_ok=True)
        for rel in ("lean-toolchain", "lakefile.toml", "lake-manifest.json") + EXPECTED_LEAN_ALL_FILES:
            raw = safe_read_bytes(lean_dir.joinpath(rel))
            safe_write_lf_utf8(tmp_dir.joinpath(rel), decode_lf_utf8(raw, rel))

        # 1. `lake build`
        try:
            b_proc = subprocess.run(
                ["lake", "build"],
                cwd=tmp_str,
                capture_output=True,
                text=True,
                timeout=180,
                env=env,
                check=False,
            )
        except (OSError, subprocess.SubprocessError) as exc:
            raise VerifierError("LAKE_BUILD_EXEC_FAIL", f"lake build failed to exec: {exc}") from exc
        require(b_proc.returncode == 0, "LAKE_BUILD_RC", f"lake build RC={b_proc.returncode}: {b_proc.stdout}\n{b_proc.stderr}")
        _check_lean_output_clean(b_proc.stdout + "\n" + b_proc.stderr, "lake build")

        # 2. `lake env lean VerifyAxioms.lean`
        try:
            va_proc = subprocess.run(
                ["lake", "env", "lean", "VerifyAxioms.lean"],
                cwd=tmp_str,
                capture_output=True,
                text=True,
                timeout=120,
                env=env,
                check=False,
            )
        except (OSError, subprocess.SubprocessError) as exc:
            raise VerifierError("VERIFY_AXIOMS_EXEC_FAIL", f"VerifyAxioms exec failed: {exc}") from exc
        require(va_proc.returncode == 0, "VERIFY_AXIOMS_RC", f"VerifyAxioms RC={va_proc.returncode}: {va_proc.stderr}")
        require(va_proc.stderr.strip() == "", "VERIFY_AXIOMS_STDERR", f"Non-empty VerifyAxioms stderr: {va_proc.stderr}")
        va_summary = parse_verify_axioms_output(va_proc.stdout, static_info["public_decls"])

        # 3. Full-environment `CoreM` / `Lean.collectAxioms`
        full_env_code = (
            "import Lean\n"
            "import NimbusSheaf\n\n"
            "open Lean in\n"
            "#eval show CoreM Unit from do\n"
            "  let env ← getEnv\n"
            "  let mods := env.header.moduleNames\n"
            "  let allowed : List Name := [`propext, `Quot.sound]\n"
            "  let mut total := 0\n"
            "  let mut bad := 0\n"
            "  for (n, _) in env.constants.map₁.toList do\n"
            "    match env.getModuleIdxFor? n with\n"
            "    | some idx =>\n"
            "        let mname := mods[idx.toNat]!.toString\n"
            "        if mname == \"NimbusSheaf\" || mname.startsWith \"NimbusSheaf.\" then\n"
            "          total := total + 1\n"
            "          IO.println s!\"CONST {n}\"\n"
            "          let axs ← Lean.collectAxioms n\n"
            "          for ax in axs do\n"
            "            if !allowed.contains ax then\n"
            "              bad := bad + 1\n"
            "              IO.println s!\"FORBIDDEN {mname}::{n} -> {ax}\"\n"
            "    | none => pure ()\n"
            "  IO.println s!\"FULL_ENV_AUDIT total={total} bad={bad}\"\n"
        )
        safe_write_lf_utf8(tmp_dir.joinpath("FullEnvAudit.lean"), full_env_code)
        try:
            fe_proc = subprocess.run(
                ["lake", "env", "lean", "FullEnvAudit.lean"],
                cwd=tmp_str,
                capture_output=True,
                text=True,
                timeout=120,
                env=env,
                check=False,
            )
        except (OSError, subprocess.SubprocessError) as exc:
            raise VerifierError("FULL_ENV_EXEC_FAIL", f"FullEnvAudit exec failed: {exc}") from exc
        require(fe_proc.returncode == 0, "FULL_ENV_RC", f"FullEnvAudit RC={fe_proc.returncode}: {fe_proc.stderr}")
        require(fe_proc.stderr.strip() == "", "FULL_ENV_STDERR", f"FullEnvAudit stderr: {fe_proc.stderr}")
        fe_summary = parse_full_env_audit_output(fe_proc.stdout, static_info["public_decls"])

        # 4. Live kernel-pinned milestone signature checks
        pin_lines = ["import NimbusSheaf", ""]
        for decl_name, decl_ty in MILESTONE_TYPE_PINS:
            pin_lines.append(f"example : {decl_ty} := @{decl_name}")
        pin_lines.append("")
        safe_write_lf_utf8(tmp_dir.joinpath("PinMilestones.lean"), "\n".join(pin_lines))
        try:
            pin_proc = subprocess.run(
                ["lake", "env", "lean", "PinMilestones.lean"],
                cwd=tmp_str,
                capture_output=True,
                text=True,
                timeout=120,
                env=env,
                check=False,
            )
        except (OSError, subprocess.SubprocessError) as exc:
            raise VerifierError("PIN_EXEC_FAIL", f"PinMilestones exec failed: {exc}") from exc
        require(pin_proc.returncode == 0, "PIN_TYPE_MISMATCH", f"PinMilestones RC={pin_proc.returncode}: {pin_proc.stdout}\n{pin_proc.stderr}")
        _check_lean_output_clean(pin_proc.stdout + "\n" + pin_proc.stderr, "PinMilestones")

    return {
        "lean_version_verified": EXPECTED_TOOLCHAIN,
        "lake_build_rc": 0,
        "lake_build_warnings": 0,
        "verify_axioms_rc": 0,
        "verify_axioms": va_summary,
        "full_env_audit": fe_summary,
        "milestone_type_pins_verified": len(MILESTONE_TYPE_PINS),
    }


# ============================================================================
# Independent Exact-Q Mathematical Oracles (ZERO floats, ZERO ast.Div)
# ============================================================================

def _q_elem_symm(w: list[Fraction], r: int) -> Fraction:
    n = len(w)
    if r == 0:
        return Fraction(1, 1)
    if r > n:
        return Fraction(0, 1)
    dp = [Fraction(0, 1)] * (r + 1)
    dp[0] = Fraction(1, 1)
    for wi in w:
        for k in range(r, 0, -1):
            dp[k] = dp[k] + dp[k - 1] * wi
    return dp[r]


def _q_comb_face_sum(w: list[Fraction], r: int, P: Fraction) -> Fraction:
    n = len(w)
    scale = q_pow(q_from_int(r), r)
    total = Fraction(0, 1)
    face_count = 0
    for mask in range(1 << n):
        bits = [i for i in range(n) if ((mask >> i) & 1) == 1]
        if len(bits) == r:
            face_count += 1
            prod = Fraction(1, 1)
            for idx in bits:
                prod = prod * w[idx]
            total = total + (scale * prod) * P
    require(face_count == int_comb(n, r), "ORACLE_FACE_COUNT", "Binomial face count mismatch")
    return total


def oracle_nimbus_vieta_collapse() -> dict[str, Any]:
    # 1. Exact Vieta collapse over N = 3, 4, 5 and r = 1, 2, 3, N-1, N
    test_vectors: list[list[Fraction]] = [
        [q_frac(1, 3), q_frac(1, 3), q_frac(1, 3)],
        [q_frac(1, 2), q_frac(1, 3), q_frac(1, 6)],
        [q_frac(1, 2), q_frac(1, 4), q_frac(1, 8), q_frac(1, 8)],
        [q_frac(2, 5), q_frac(1, 5), q_frac(1, 5), q_frac(1, 10), q_frac(1, 10)],
    ]
    P = q_frac(7, 11)
    checks_passed = 0
    for w in test_vectors:
        require(sum(w, Fraction(0, 1)) == Fraction(1, 1), "ORACLE_SIMPLEX_SUM", "Test vector not on simplex")
        n = len(w)
        for r in (1, 2, 3, n - 1, n):
            lhs = _q_comb_face_sum(w, r, P)
            rhs = (q_pow(q_from_int(r), r) * _q_elem_symm(w, r)) * P
            require(lhs == rhs, "ORACLE_VIETA_MISMATCH", f"Vieta collapse mismatch for N={n}, r={r}")
            checks_passed += 1
        # Vieta generating polynomial at t = 3/5
        t = q_frac(3, 5)
        gen_lhs = Fraction(1, 1)
        for wi in w:
            gen_lhs = gen_lhs * (Fraction(1, 1) + t * wi)
        gen_rhs = Fraction(0, 1)
        for r in range(n + 1):
            gen_rhs = gen_rhs + _q_elem_symm(w, r) * q_pow(t, r)
        require(gen_lhs == gen_rhs, "ORACLE_GEN_POLY", "Vieta generating polynomial mismatch")
        # Newton identities for r = 1, 2, 3
        p1 = sum((q_pow(wi, 1) for wi in w), Fraction(0, 1))
        p2 = sum((q_pow(wi, 2) for wi in w), Fraction(0, 1))
        p3 = sum((q_pow(wi, 3) for wi in w), Fraction(0, 1))
        require(_q_elem_symm(w, 1) == p1, "ORACLE_NEWTON_E1", "Newton e1 mismatch")
        require(Fraction(2, 1) * _q_elem_symm(w, 2) == p1 * p1 - p2, "ORACLE_NEWTON_E2", "Newton e2 mismatch")
        require(
            Fraction(6, 1) * _q_elem_symm(w, 3) == p1 * p1 * p1 - Fraction(3, 1) * p1 * p2 + Fraction(2, 1) * p3,
            "ORACLE_NEWTON_E3",
            "Newton e3 mismatch",
        )

    # 2. Vertex vanishing & Delta^2 midpoint / centroid curved witnesses
    e0 = [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)]
    mid = [q_frac(1, 2), q_frac(1, 2), Fraction(0, 1)]
    cen = [q_frac(1, 3), q_frac(1, 3), q_frac(1, 3)]
    require(_q_elem_symm(e0, 2) == 0 and _q_elem_symm(e0, 3) == 0, "ORACLE_VERTEX_ZERO", "Vertex vanishing failed")
    mid_val = Fraction(4, 1) * _q_elem_symm(mid, 2) + Fraction(27, 1) * _q_elem_symm(mid, 3)
    cen_val = Fraction(4, 1) * _q_elem_symm(cen, 2) + Fraction(27, 1) * _q_elem_symm(cen, 3)
    require(mid_val == Fraction(1, 1), "ORACLE_MID_VAL", f"Expected midpoint val 1, got {mid_val}")
    require(cen_val == q_frac(7, 3), "ORACLE_CEN_VAL", f"Expected centroid val 7/3, got {cen_val}")

    return {
        "exact_pass": True,
        "vieta_collapse_checks": checks_passed,
        "delta2_edge_midpoint_val": q_str(mid_val),
        "delta2_centroid_val": q_str(cen_val),
        "delta2_centroid_e2": q_str(_q_elem_symm(cen, 2)),
        "delta2_centroid_e3": q_str(_q_elem_symm(cen, 3)),
    }


def _mat_transpose(A: list[list[Fraction]]) -> list[list[Fraction]]:
    m = len(A)
    n = len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def _mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m = len(A)
    k = len(A[0])
    n = len(B[0])
    return [
        [sum((A[i][r] * B[r][j] for r in range(k)), Fraction(0, 1)) for j in range(n)]
        for i in range(m)
    ]


def _mat_sub(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def _mat_vec(A: list[list[Fraction]], x: list[Fraction]) -> list[Fraction]:
    return [sum((A[i][j] * x[j] for j in range(len(x))), Fraction(0, 1)) for i in range(len(A))]


def _vec_dot(x: list[Fraction], y: list[Fraction]) -> Fraction:
    return sum((a * b for a, b in zip(x, y)), Fraction(0, 1))


def _mat_frob_sq(A: list[list[Fraction]]) -> Fraction:
    return sum((v * v for row in A for v in row), Fraction(0, 1))


def _henrici_defect_sq(A: list[list[Fraction]]) -> Fraction:
    AT = _mat_transpose(A)
    return _mat_frob_sq(_mat_sub(_mat_mul(AT, A), _mat_mul(A, AT)))


def _mat_id(n: int) -> list[list[Fraction]]:
    return [[Fraction(1, 1) if i == j else Fraction(0, 1) for j in range(n)] for i in range(n)]


def _cayley_so2(t: Fraction) -> list[list[Fraction]]:
    d = Fraction(1, 1) + t * t
    c = q_div(Fraction(1, 1) - t * t, d)
    s = q_div(Fraction(2, 1) * t, d)
    return [[c, -s], [s, c]]


def oracle_cellular_sheaf_normality() -> dict[str, Any]:
    # 1. Orthogonal cellular sheaf on C_3 with rot345 on each edge
    R345 = _cayley_so2(q_frac(1, 2))
    R90 = _cayley_so2(Fraction(1, 1))
    I2 = _mat_id(2)
    require(R345 == [[q_frac(3, 5), q_frac(-4, 5)], [q_frac(4, 5), q_frac(3, 5)]], "ORACLE_R345", "rot345 mismatch")
    require(R90 == [[Fraction(0, 1), Fraction(-1, 1)], [Fraction(1, 1), Fraction(0, 1)]], "ORACLE_R90", "rot90 mismatch")

    # Build 6x6 coboundary B for C_3 with edges (0->1, 1->2, 2->0), resSrc=R345, resDst=I2
    B = [[Fraction(0, 1) for _ in range(6)] for _ in range(6)]
    edges = [(0, 1), (1, 2), (2, 0)]
    for e_idx, (u, v) in enumerate(edges):
        for a in range(2):
            for b in range(2):
                B[2 * e_idx + a][2 * v + b] = B[2 * e_idx + a][2 * v + b] + I2[a][b]
                B[2 * e_idx + a][2 * u + b] = B[2 * e_idx + a][2 * u + b] - R345[a][b]
    Delta = _mat_mul(_mat_transpose(B), B)
    require(_mat_transpose(Delta) == Delta, "ORACLE_DELTA_SYMM", "Sheaf Laplacian not symmetric")
    delta_henrici = _henrici_defect_sq(Delta)
    delta_skew = _mat_frob_sq(_mat_sub(Delta, _mat_transpose(Delta)))
    require(delta_henrici == 0 and delta_skew == 0, "ORACLE_DELTA_NORMAL", "Symmetric sheaf Laplacian non-normal")
    x_probe = [Fraction(1, 1), Fraction(-2, 1), q_frac(3, 2), Fraction(0, 1), Fraction(1, 1), q_frac(-1, 3)]
    bx = _mat_vec(B, x_probe)
    require(_vec_dot(x_probe, _mat_vec(Delta, x_probe)) == _vec_dot(bx, bx), "ORACLE_DELTA_PSD_EQ", "Quad form mismatch")
    require(_vec_dot(bx, bx) > 0, "ORACLE_C3_FRUST_ENERGY", "Expected positive energy on non-flat C_3")

    # 2. Jordan shear J(2) and 3-node directed chain
    J2 = [[Fraction(0, 1), Fraction(2, 1)], [Fraction(0, 1), Fraction(0, 1)]]
    require(_mat_mul(J2, J2) == [[Fraction(0, 1), Fraction(0, 1)], [Fraction(0, 1), Fraction(0, 1)]], "ORACLE_J2_NILP", "J2 not nilpotent")
    j2_henrici = _henrici_defect_sq(J2)
    require(j2_henrici == Fraction(32, 1), "ORACLE_J2_DEFECT", f"Expected 32, got {j2_henrici}")
    T3 = [
        [Fraction(0, 1), Fraction(2, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(2, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
    ]
    T3_sq = _mat_mul(T3, T3)
    T3_cu = _mat_mul(T3_sq, T3)
    require(T3_cu == [[Fraction(0, 1)] * 3 for _ in range(3)], "ORACLE_T3_NILP", "T3^3 != 0")
    t3_henrici = _henrici_defect_sq(T3)
    require(t3_henrici == Fraction(32, 1), "ORACLE_T3_DEFECT", f"Expected 32, got {t3_henrici}")
    e2 = [Fraction(0, 1), Fraction(0, 1), Fraction(1, 1)]
    n0 = _vec_dot(e2, e2)
    n1 = _vec_dot(_mat_vec(T3, e2), _mat_vec(T3, e2))
    n2 = _vec_dot(_mat_vec(T3_sq, e2), _mat_vec(T3_sq, e2))
    n3 = _vec_dot(_mat_vec(T3_cu, e2), _mat_vec(T3_cu, e2))
    require((n0, n1, n2, n3) == (Fraction(1, 1), Fraction(4, 1), Fraction(16, 1), Fraction(0, 1)), "ORACLE_T3_AMP", "Transient norm mismatch")

    # 3. Cayley SO(2), circulant C_3, and C_3 / C_4 holonomy
    for t_val in (Fraction(0, 1), q_frac(1, 2), Fraction(1, 1), Fraction(2, 1), q_frac(-3, 4)):
        Q = _cayley_so2(t_val)
        require(_mat_mul(_mat_transpose(Q), Q) == I2, "ORACLE_SO2_ORTH", f"SO(2) orthogonality failed at t={t_val}")
        require(Q[0][0] * Q[1][1] - Q[0][1] * Q[1][0] == Fraction(1, 1), "ORACLE_SO2_DET", "det != 1")

    R345T = _mat_transpose(R345)
    c3_flat = _mat_mul(_mat_mul(R345T, R345T), _mat_mul(R345, R345))
    c3_nonflat = _mat_mul(R345, _mat_mul(R345, R345))
    c3_nonflat_defect = _mat_frob_sq(_mat_sub(c3_nonflat, I2))
    require(c3_flat == I2, "ORACLE_C3_FLAT", "C_3 flat holonomy != I")
    require(c3_nonflat_defect == q_frac(968, 125), "ORACLE_C3_NONFLAT", f"Expected 968/125, got {c3_nonflat_defect}")

    c4_flat = _mat_mul(R90, _mat_mul(R90, _mat_mul(R90, R90)))
    c4_mobius = _mat_mul(I2, _mat_mul(I2, _mat_mul(R90, R90)))
    c4_mobius_defect = _mat_frob_sq(_mat_sub(c4_mobius, I2))
    require(c4_flat == I2, "ORACLE_C4_FLAT", "C_4 flat holonomy != I")
    require(c4_mobius_defect == Fraction(8, 1), "ORACLE_C4_MOBIUS", f"Expected 8, got {c4_mobius_defect}")

    return {
        "exact_pass": True,
        "symmetric_laplacian_henrici_sq": q_str(delta_henrici),
        "symmetric_laplacian_skew_sq": q_str(delta_skew),
        "jordan_shear2_henrici_sq": q_str(j2_henrici),
        "directed_chain3_henrici_sq": q_str(t3_henrici),
        "directed_chain3_transient_norms_sq": [q_str(n0), q_str(n1), q_str(n2), q_str(n3)],
        "c3_nonflat_holonomy_defect_sq": q_str(c3_nonflat_defect),
        "c4_mobius_holonomy_defect_sq": q_str(c4_mobius_defect),
    }


def _mat_kron(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m1, n1 = len(A), len(A[0])
    m2, n2 = len(B), len(B[0])
    return [
        [A[i1][j1] * B[i2][j2] for j1 in range(n1) for j2 in range(n2)]
        for i1 in range(m1)
        for i2 in range(m2)
    ]


def _vec_kron(u: list[Fraction], v: list[Fraction]) -> list[Fraction]:
    return [a * b for a in u for b in v]


def _det3(A: list[list[Fraction]]) -> Fraction:
    return (
        A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
        - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    )


def oracle_stepanov_weil_toy() -> dict[str, Any]:
    # 1. PSD Kronecker power-tower witness: B = [[1,1],[1,-1]], G = B^T B = diag(2,2)
    B = [[Fraction(1, 1), Fraction(1, 1)], [Fraction(1, 1), Fraction(-1, 1)]]
    G = _mat_mul(_mat_transpose(B), B)
    u = [Fraction(1, 1), Fraction(0, 1)]
    v = [Fraction(1, 1), Fraction(1, 1)]

    dets: list[Fraction] = []
    Gk = G
    uk = u
    vk = v
    for k in (1, 2, 3):
        if k > 1:
            Gk = _mat_kron(Gk, G)
            uk = _vec_kron(uk, u)
            vk = _vec_kron(vk, v)
        a = _vec_dot(uk, _mat_vec(Gk, uk))
        b = _vec_dot(uk, _mat_vec(Gk, vk))
        d = _vec_dot(vk, _mat_vec(Gk, vk))
        det_k = a * d - b * b
        require(det_k == q_pow(Fraction(8, 1), k) - q_pow(Fraction(4, 1), k), "ORACLE_KRON_DET", f"k={k} det mismatch")
        dets.append(det_k)
    require(dets == [Fraction(4, 1), Fraction(48, 1), Fraction(448, 1)], "ORACLE_KRON_SEQ", "Unexpected det seq")

    # 2. Constructive power-tower crossing for off-line defect
    C = Fraction(1, 1)
    eps = q_frac(1, 100)
    q = q_frac(11, 10)
    k_flip = 0
    while C - eps * q_pow(q, k_flip) >= 0:
        k_flip += 1
        require(k_flip <= 200, "ORACLE_NO_FLIP", "Amplification failed to cross 0")
    require(k_flip == 49, "ORACLE_FLIP_K", f"Expected crossing k=49, got {k_flip}")

    # 3. Signature (1, 2) Lorentz witness
    G12 = [
        [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(-1, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(-1, 1)],
    ]
    u12 = [Fraction(2, 1), Fraction(1, 1), Fraction(0, 1)]
    v12 = [Fraction(2, 1), Fraction(0, 1), Fraction(1, 1)]
    a12 = _vec_dot(u12, _mat_vec(G12, u12))
    b12 = _vec_dot(u12, _mat_vec(G12, v12))
    d12 = _vec_dot(v12, _mat_vec(G12, v12))
    det12 = a12 * d12 - b12 * b12
    c12 = q_div(-b12, d12)
    comb12 = [ui + c12 * vi for ui, vi in zip(u12, v12)]
    w12_opt = _vec_dot(comb12, _mat_vec(G12, comb12))
    require(a12 == 3 and d12 == 3 and b12 == 4 and det12 == -7 and w12_opt == q_frac(-7, 3),
            "ORACLE_SIG12", "Signature (1,2) witness mismatch")

    # 4. Signature (2, 2) O(2, 2) witness
    G22 = [
        [Fraction(1, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(-1, 1), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(0, 1), Fraction(0, 1), Fraction(-1, 1)],
    ]
    lead3 = [[G22[i][j] for j in range(3)] for i in range(3)]
    lead3_det = _det3(lead3)
    u22 = [Fraction(2, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)]
    v22 = [Fraction(2, 1), Fraction(1, 1), Fraction(0, 1), Fraction(2, 1)]
    a22 = _vec_dot(u22, _mat_vec(G22, u22))
    b22 = _vec_dot(u22, _mat_vec(G22, v22))
    d22 = _vec_dot(v22, _mat_vec(G22, v22))
    det22 = a22 * d22 - b22 * b22
    comb22 = [ui + Fraction(-4, 1) * vi for ui, vi in zip(u22, v22)]
    w22_viol = _vec_dot(comb22, _mat_vec(G22, comb22))
    require(lead3_det == -1 and a22 == 3 and d22 == 1 and b22 == 4 and det22 == -13 and w22_viol == -13,
            "ORACLE_SIG22", "Signature (2,2) witness mismatch")

    return {
        "exact_pass": True,
        "kron_power_tower_det2": [q_str(x) for x in dets],
        "offline_crossing_k_star": k_flip,
        "sig12_det2": q_str(det12),
        "sig12_optimal_violator_w": q_str(w12_opt),
        "sig22_lead3_minor": q_str(lead3_det),
        "sig22_det2": q_str(det22),
        "sig22_violator_w": q_str(w22_viol),
    }


# ============================================================================
# Hardened Python Self-AST Auditor & Repository Hygiene Audit
# ============================================================================

BANNED_IMPORTS = frozenset(
    {
        "math",
        "cmath",
        "decimal",
        "numpy",
        "scipy",
        "torch",
        "shutil",
        "socket",
        "urllib",
        "http",
        "webbrowser",
        "runpy",
        "importlib",
        "operator",
        "ctypes",
        "multiprocessing",
        "concurrent",
        "code",
        "pty",
        "pickle",
        "marshal",
        "builtins",
    }
)

BANNED_CALL_NAMES = frozenset(
    {
        "float",
        "complex",
        "round",
        "divmod",
        "pow",
        "eval",
        "exec",
        "compile",
        "__import__",
        "globals",
        "locals",
        "vars",
        "attrgetter",
        "getattr",
        "setattr",
        "delattr",
    }
)

BANNED_ATTRS = frozenset(
    {
        "__globals__",
        "__builtins__",
        "__subclasses__",
        "__class__",
        "__base__",
        "__bases__",
        "__mro__",
        "__dict__",
        "__getattribute__",
        "__reduce__",
        "__new__",
        "__truediv__",
        "__rtruediv__",
        "__itruediv__",
        "__pow__",
        "__float__",
        "system",
        "popen",
        "read_text",
        "write_text",
        "read_bytes",
        "write_bytes",
        "copy",
        "copy_into",
        "move",
        "move_into",
        "lchmod",
        "modules",
        "truediv",
    }
)


def _const_str_fold(node: ast.AST) -> str | None:
    if isinstance(node, ast.Constant) and type(node.value) is str:
        return node.value
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        left = _const_str_fold(node.left)
        right = _const_str_fold(node.right)
        if left is not None and right is not None:
            return left + right
    if isinstance(node, ast.Subscript):
        base = _const_str_fold(node.value)
        if base is not None and isinstance(node.slice, ast.Slice):
            lo = node.slice.lower.value if isinstance(node.slice.lower, ast.Constant) and type(node.slice.lower.value) is int else None
            hi = node.slice.upper.value if isinstance(node.slice.upper, ast.Constant) and type(node.slice.upper.value) is int else None
            st = node.slice.step.value if isinstance(node.slice.step, ast.Constant) and type(node.slice.step.value) is int else None
            if (node.slice.lower is None or lo is not None) and (node.slice.upper is None or hi is not None) and (node.slice.step is None or st is not None):
                if st != 0:
                    return base[lo:hi:st]
    return None


def _attr_root_name(node: ast.AST) -> str | None:
    cur = node
    while isinstance(cur, ast.Attribute):
        cur = cur.value
    if isinstance(cur, ast.Name):
        return cur.id
    return None


def _check_block_dup_defs(stmts: list[ast.stmt]) -> None:
    """Recursively reject duplicate function/class definitions in any lexical block."""
    seen_defs: set[str] = set()
    for stmt in stmts:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            require(stmt.name not in seen_defs, "AST_DUP_DEF", f"Duplicate definition {stmt.name!r} in same block")
            seen_defs.add(stmt.name)
            _check_block_dup_defs(stmt.body)
        elif isinstance(stmt, ast.If):
            _check_block_dup_defs(stmt.body)
            _check_block_dup_defs(stmt.orelse)
        elif isinstance(stmt, (ast.For, ast.AsyncFor, ast.While)):
            _check_block_dup_defs(stmt.body)
            _check_block_dup_defs(stmt.orelse)
        elif isinstance(stmt, (ast.With, ast.AsyncWith)):
            _check_block_dup_defs(stmt.body)
        elif isinstance(stmt, ast.Try):
            _check_block_dup_defs(stmt.body)
            for h in stmt.handlers:
                _check_block_dup_defs(h.body)
            _check_block_dup_defs(stmt.orelse)
            _check_block_dup_defs(stmt.finalbody)
        elif hasattr(ast, "Match") and isinstance(stmt, ast.Match):
            for case in stmt.cases:
                _check_block_dup_defs(case.body)


def audit_python_ast_source(source: str, label: str = "verify_nimbus_sheaf.py") -> dict[str, Any]:
    """Full `ast.walk(tree)` zero-float, alias-aware, dynamic-root, nested-block AST audit."""
    try:
        tree = ast.parse(source, filename=label)
    except SyntaxError as exc:
        raise VerifierError("AST_SYNTAX_ERROR", f"Syntax error in {label}: {exc}") from exc

    _check_block_dup_defs(tree.body)
    alias_to_mod: dict[str, str] = {}
    node_count = 0

    for node in ast.walk(tree):
        node_count += 1
        require(not isinstance(node, ast.Assert), "AST_BARE_ASSERT", f"Bare assert forbidden in {label}")
        require(not isinstance(node, ast.Div), "AST_FLOAT_DIV", f"ast.Div (/) forbidden in exact-Q {label}")
        require(not isinstance(node, ast.Pow), "AST_BANNED_POW", f"ast.Pow (**) forbidden in exact-Q {label}; use q_pow")

        if isinstance(node, ast.AugAssign):
            require(not isinstance(node.op, (ast.Div, ast.Pow)), "AST_AUG_DIV_POW", f"Forbidden AugAssign op in {label}")

        if isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            require(tname != "float", "AST_FLOAT_CONST", f"Float literal {node.value!r} forbidden in {label}")
            require(tname != "complex", "AST_COMPLEX_CONST", f"Complex literal {node.value!r} forbidden in {label}")

        if isinstance(node, ast.Import):
            for alias in node.names:
                root_mod = alias.name.split(".")[0]
                require(root_mod not in BANNED_IMPORTS, "AST_BANNED_IMPORT", f"Banned import {alias.name!r}")
                alias_to_mod[alias.asname or root_mod] = root_mod

        if isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            require(mod not in BANNED_IMPORTS, "AST_BANNED_IMPORT", f"Banned from-import {node.module!r}")
            for alias in node.names:
                require(alias.name not in BANNED_CALL_NAMES, "AST_BANNED_IMPORT_NAME", f"Banned imported name {alias.name!r}")
                alias_to_mod[alias.asname or alias.name] = f"{mod}.{alias.name}"

        if isinstance(node, ast.Name):
            require(node.id not in BANNED_CALL_NAMES, "AST_BANNED_BUILTIN", f"Banned builtin reference {node.id!r}")

        if isinstance(node, ast.Attribute):
            attr = node.attr
            require(attr not in BANNED_ATTRS, "AST_BANNED_ATTR", f"Banned attribute access .{attr}")
            require(
                not (attr.startswith("spawn") or attr.startswith("exec")),
                "AST_BANNED_EXEC_ATTR",
                f"Banned process-exec attribute .{attr}",
            )
            root = _attr_root_name(node)
            if root is not None:
                resolved = alias_to_mod.get(root, root)
                if resolved == "sys" and attr == "modules":
                    raise VerifierError("AST_BANNED_SYS_MODULES", "sys.modules access forbidden")
                if resolved == "math" and attr not in ("gcd", "isqrt", "lcm", "comb", "factorial"):
                    raise VerifierError("AST_BANNED_MATH_ATTR", f"Banned math attribute .{attr}")

        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "getattr" and len(node.args) >= 2:
                folded = _const_str_fold(node.args[1])
                if folded is not None:
                    require(folded not in BANNED_ATTRS, "AST_FOLDED_GETATTR", f"Folded banned getattr({folded!r})")
                    require(
                        not (folded.startswith("spawn") or folded.startswith("exec")),
                        "AST_FOLDED_GETATTR",
                        f"Folded banned getattr({folded!r})",
                    )
            if isinstance(node.func, ast.Name) and node.func.id == "open":
                raise VerifierError("AST_PLAIN_OPEN", "Plain open() forbidden; use O_NOFOLLOW safe_read_bytes/safe_write_lf_utf8")
            if isinstance(node.func, ast.Attribute) and node.func.attr == "resolve":
                raise VerifierError("AST_PATH_RESOLVE", "Path.resolve() forbidden; use O_NOFOLLOW ancestor walk")

    return {"ast_nodes_audited": node_count, "ast_clean": True}


def audit_tree_hygiene(pkg_dir: Path) -> dict[str, Any]:
    """Recursive `os.walk(..., followlinks=False)` hygiene audit across the entire package."""
    source_files_scanned = 0
    crlf_count = 0
    elf_count = 0
    symlink_count = 0
    stray_dir_count = 0
    banned_ext_count = 0
    banned_exts = (".pyc", ".pyo", ".npy", ".npz", ".pkl", ".so", ".o", ".a", ".olean", ".ilean")
    generated_names = frozenset({"STAGE1_VERDICT.json", "STAGE1_REPORT.md"})

    for cur_root, dirs, files in os.walk(os.fspath(pkg_dir), followlinks=False):
        dirs.sort()
        files.sort()
        for d in dirs:
            dp = Path(cur_root).joinpath(d)
            st = os.lstat(os.fspath(dp))
            if stat.S_ISLNK(st.st_mode):
                symlink_count += 1
            if d in (".lake", "__pycache__", ".pytest_cache"):
                stray_dir_count += 1
        for fn in files:
            fp = Path(cur_root).joinpath(fn)
            st = os.lstat(os.fspath(fp))
            if stat.S_ISLNK(st.st_mode):
                symlink_count += 1
                continue
            low = fn.lower()
            if any(low.endswith(ext) for ext in banned_exts):
                banned_ext_count += 1
            raw = safe_read_bytes(fp)
            rel = os.path.relpath(os.fspath(fp), os.fspath(pkg_dir)).replace("\\", "/")
            if rel not in generated_names:
                source_files_scanned += 1
            if raw.startswith(b"\x7fELF"):
                elf_count += 1
            if b"\r" in raw:
                crlf_count += 1

    require(symlink_count == 0, "HYGIENE_SYMLINK", f"Found {symlink_count} symlink(s)")
    require(stray_dir_count == 0, "HYGIENE_STRAY_DIR", f"Found {stray_dir_count} stray .lake/__pycache__ dir(s)")
    require(banned_ext_count == 0, "HYGIENE_BANNED_EXT", f"Found {banned_ext_count} binary/cache file(s)")
    require(elf_count == 0, "HYGIENE_ELF", f"Found {elf_count} ELF binary(ies)")
    require(crlf_count == 0, "HYGIENE_CRLF", f"Found {crlf_count} CRLF file(s)")
    return {
        "source_files_scanned": source_files_scanned,
        "crlf_count": crlf_count,
        "elf_count": elf_count,
        "symlink_count": symlink_count,
        "pycache_or_lake_count": stray_dir_count,
        "banned_ext_count": banned_ext_count,
    }


# ============================================================================
# Anchor Verification (`--standalone` vs `--expedition` / `auto`)
# ============================================================================

def verify_anchors(
    pkg_dir: Path,
    anchor_policy: str = "auto",
    anchor_spec: dict[str, str] | None = None,
) -> dict[str, Any]:
    require(anchor_policy in ("auto", "standalone", "require_expedition"), "BAD_ANCHOR_POLICY", f"Invalid policy: {anchor_policy!r}")
    if anchor_policy == "standalone":
        return {
            "mode": "standalone",
            "parent_anchors_verified": False,
            "parent_anchors_sha256": {},
        }

    spec = EXPECTED_PARENT_ANCHOR_SPEC if anchor_spec is None else anchor_spec
    require(bool(spec), "EMPTY_ANCHOR_SPEC", "Anchor specification must be non-empty")

    scratch_dir = pkg_dir.parent.joinpath("scratch")
    matched: dict[str, str] = {}
    dfd = -1
    try:
        try:
            dfd = _open_dir_chain(scratch_dir)
        except VerifierError as exc:
            if exc.code != "DIR_OPEN_FAILED":
                raise
            dfd = -1
        if dfd >= 0:
            for fname in sorted(os.listdir(dfd)):
                name_hash = sha256_bytes(fname.encode("utf-8"))
                if name_hash in spec:
                    try:
                        st = os.lstat(fname, dir_fd=dfd)
                    except FileNotFoundError:
                        continue
                    if stat.S_ISLNK(st.st_mode):
                        raise VerifierError("SYMLINK_LEAF", f"Symlink rejected at {scratch_dir.joinpath(fname)}")
                    require(stat.S_ISREG(st.st_mode), "NON_REGULAR_FILE", f"Non-regular file at {scratch_dir.joinpath(fname)}")
                    matched[name_hash] = fname
    finally:
        if dfd >= 0:
            try:
                os.close(dfd)
            except OSError:
                pass

    all_present = len(matched) == len(spec)
    any_present = len(matched) > 0

    if anchor_policy == "require_expedition":
        require(all_present, "PREREG_ANCHOR_MISSING", f"Required parent anchors missing under {scratch_dir}: found {len(matched)}/{len(spec)}")
    else:
        if not any_present:
            return {
                "mode": "standalone",
                "parent_anchors_verified": False,
                "parent_anchors_sha256": {},
            }
        require(all_present, "PARTIAL_PARENT_ANCHORS", f"Partial parent anchors detected under {scratch_dir}: found {len(matched)}/{len(spec)}")

    verified_shas: dict[str, str] = {}
    for name_hash, fname in sorted(matched.items(), key=lambda kv: kv[1]):
        exp_sha = spec[name_hash]
        raw = safe_read_bytes(scratch_dir.joinpath(fname))
        decode_lf_utf8(raw, fname)
        got = sha256_bytes(raw)
        require(got == exp_sha, "ANCHOR_SHA_MISMATCH", f"Anchor {fname} SHA mismatch: expected {exp_sha}, got {got}")
        verified_shas[fname] = got

    return {
        "mode": "expedition",
        "parent_anchors_verified": True,
        "parent_anchors_sha256": verified_shas,
    }


def scan_standalone_no_internal_ids(
    pkg_dir: Path,
    extra_texts: dict[str, str] | None = None,
    skip_generated: bool = True,
) -> None:
    targets: dict[str, str] = {}
    generated_names = frozenset({"STAGE1_VERDICT.json", "STAGE1_REPORT.md"})
    for cur_root, dirs, files in os.walk(os.fspath(pkg_dir), followlinks=False):
        dirs.sort()
        files.sort()
        for fn in files:
            fp = Path(cur_root).joinpath(fn)
            st = os.lstat(os.fspath(fp))
            if stat.S_ISLNK(st.st_mode):
                continue
            rel = os.path.relpath(os.fspath(fp), os.fspath(pkg_dir)).replace("\\", "/")
            if skip_generated and rel in generated_names:
                continue
            targets[rel] = decode_lf_utf8(safe_read_bytes(fp), rel)
    if extra_texts:
        for k, v in extra_texts.items():
            targets[k] = v
    for label, txt in targets.items():
        for needle in STANDALONE_FORBIDDEN_NEEDLES:
            require(needle not in txt, "STANDALONE_INTERNAL_ID", f"Internal ID {needle!r} leaked in {label}")


# ============================================================================
# Verdict Construction & Deterministic Report Rendering
# ============================================================================

def build_stage1_verdict(
    pkg_dir: Path,
    run_live_lean: bool = True,
    anchor_policy: str = "auto",
) -> dict[str, Any]:
    anchors = verify_anchors(pkg_dir, anchor_policy=anchor_policy)
    anchor_mode = anchors["mode"]

    # Always require LICENSE and README.md
    lic_raw = safe_read_bytes(pkg_dir.joinpath("LICENSE"))
    decode_lf_utf8(lic_raw, "LICENSE")
    readme_raw = safe_read_bytes(pkg_dir.joinpath("README.md"))
    decode_lf_utf8(readme_raw, "README.md")
    verifier_raw = safe_read_bytes(pkg_dir.joinpath("verify_nimbus_sheaf.py"))
    verifier_txt = decode_lf_utf8(verifier_raw, "verify_nimbus_sheaf.py")

    if anchor_mode == "standalone":
        scan_standalone_no_internal_ids(pkg_dir)

    ast_res = audit_python_ast_source(verifier_txt, "verify_nimbus_sheaf.py")
    hygiene = audit_tree_hygiene(pkg_dir)
    hygiene["ast_nodes_audited"] = ast_res["ast_nodes_audited"]

    lean_dir = pkg_dir.joinpath("lean")
    static_lean = audit_lean_package_static(lean_dir)

    o_nimbus = oracle_nimbus_vieta_collapse()
    o_sheaf = oracle_cellular_sheaf_normality()
    o_stepanov = oracle_stepanov_weil_toy()

    if run_live_lean:
        live_lean = run_live_lean_verification(lean_dir, static_lean)
        axiom_mode = "live_lean_isolated_tmp"
        kg1_status = "PASS"
        overall_pass = True
    else:
        live_lean = {
            "lean_version_verified": None,
            "lake_build_rc": None,
            "lake_build_warnings": None,
            "verify_axioms_rc": None,
            "verify_axioms": None,
            "full_env_audit": None,
            "milestone_type_pins_verified": 0,
        }
        axiom_mode = "static_only_unverified"
        kg1_status = "UNVERIFIED_STATIC_ONLY"
        overall_pass = False

    external_gates = [
        (
            "3x -I bit-identical parity (-I -B, -I -O -B, -I -B -W error) on --check --test"
            if anchor_mode == "expedition"
            else "3x -I bit-identical parity (-I -B, -I -O -B, -I -B -W error) on --standalone --check --test"
        ),
        "audit-check --scripts verify_nimbus_sheaf.py --lean-audit --allow-project-import NimbusSheaf --strict-ancestors --safety-scan --include-host-hygiene",
    ]

    verdict: dict[str, Any] = {
        "schema": SCHEMA_ID,
        "package": "NimbusSheaf",
        "track": pkg_dir.name if anchor_mode == "expedition" else None,
        "execution_mode": "CPU_ONLY",
        "anchor_mode": anchor_mode,
        "anchors": anchors,
        "axiom_verification_mode": axiom_mode,
        "pass": overall_pass,
        "overall_pass": overall_pass,
        "law4_scope_disclosure": (
            "StepanovWeilToy formalizes finite-dimensional rational quadratic forms, 2x2 Gram determinants, "
            "Kronecker tensor powers, and finite-signature obstructions over RatQ only (zero claim of analytic RH). "
            "CellularSheafNormality covers finite-graph rational sheaves and matrices. "
            "NimbusVietaCollapse is derived 100% clean-room from standard elementary symmetric polynomial algebra."
        ),
        "lean_summary": {
            "toolchain": static_lean["toolchain"],
            "packages_count": static_lean["packages_count"],
            "per_module_counts": static_lean["per_module_counts"],
            "total_public_decls": static_lean["total_public_decls"],
            "total_theorems": static_lean["total_theorems"],
            "permitted_axioms": sorted(PERMITTED_AXIOMS),
            "live_verification": live_lean,
        },
        "exact_q_oracles": {
            "nimbus_vieta_collapse": o_nimbus,
            "cellular_sheaf_normality": o_sheaf,
            "stepanov_weil_toy": o_stepanov,
        },
        "hygiene": hygiene,
        "kill_gates": {
            "KG_1_live_pure_init_lean_axioms": {
                "requirement": (
                    "Isolated /tmp Lean 4.36.0 version probe + lake build (0 warnings, packages=[]) "
                    "+ 1-to-1 VerifyAxioms.lean <= [propext, Quot.sound] + full-env Lean.collectAxioms "
                    "(0 unaudited, 0 forbidden) + 18 live kernel-pinned milestone signatures"
                ),
                "scope": "in_script",
                "status": kg1_status,
            },
            "KG_2_nimbus_vieta_collapse": {
                "requirement": (
                    "Duplicate-free binomial chooseMasks enumeration, face-centroid peak normalization, "
                    "Exact Vieta Collapse r^r * e_r(w) * P_r for general n,r and explicit r=1,2,3, "
                    "Vieta generating polynomial, Newton O(N) identities, rank-<=3 subspace, vertex vanishing, "
                    "and strict curved-simplex non-affineness witness"
                ),
                "scope": "in_script",
                "status": "PASS",
            },
            "KG_3_cellular_sheaf_normality": {
                "requirement": (
                    "Symmetric sheaf Laplacian Delta = B^T B PSD, zero commutator [Delta^T, Delta] = 0, "
                    "zero Henrici defect and skew curl; directed non-normal Jordan shear & 3-node chain "
                    "obstruction with transient norm amplification; Cayley SO(2), circulant C_3, "
                    "gauge-invariant C_3/C_4 holonomy, and flat vs. non-flat witnesses"
                ),
                "scope": "in_script",
                "status": "PASS",
            },
            "KG_4_stepanov_weil_toy": {
                "requirement": (
                    "Finite rational Weil-type self-pairing W(1_A + c*1_B), exact 2x2 Hodge-index / "
                    "Cauchy-Schwarz determinant equivalence, Kronecker power-tower PSD & determinant "
                    "monotonicity, constructive Bernoulli crossing threshold, and indefinite (1,n)/(2,n) "
                    "minor obstruction witnesses (strict finite algebraic scope)"
                ),
                "scope": "in_script",
                "status": "PASS",
            },
            "KG_5_hygiene_and_controls": {
                "requirement": (
                    "Zero-float exact-Q AST audit, O_NOFOLLOW + fstat + strict JSON hygiene, "
                    "and external 3x -I parity + audit-check --lean-audit --strict-ancestors"
                ),
                "scope": "in_script_plus_external_cli_gates_required",
                "status": "PASS" if overall_pass else "UNVERIFIED_STATIC_ONLY",
            },
        },
        "gate_verification_scope": {
            "in_script_gates": [
                "KG_1_live_pure_init_lean_axioms",
                "KG_2_nimbus_vieta_collapse",
                "KG_3_cellular_sheaf_normality",
                "KG_4_stepanov_weil_toy",
                "KG_5_hygiene_and_controls",
            ],
            "external_cli_gates_required": external_gates,
        },
        "file_sha256": {
            "lean_sources": static_lean["lean_files_sha256"],
            "package_and_verifier": {
                "LICENSE": sha256_bytes(lic_raw),
                "README.md": sha256_bytes(readme_raw),
                "lake-manifest.json": static_lean["lake_manifest_sha256"],
                "lakefile.toml": static_lean["lakefile_sha256"],
                "lean-toolchain": static_lean["lean_toolchain_sha256"],
                "verify_nimbus_sheaf.py": sha256_bytes(verifier_raw),
            },
        },
    }

    payload_hash = sha256_bytes(canonical_json_bytes(verdict))
    verdict["payload_sha256"] = payload_hash
    if anchor_mode == "standalone":
        verdict_json_txt = canonical_json_bytes(verdict).decode("utf-8")
        for needle in STANDALONE_FORBIDDEN_NEEDLES:
            require(needle not in verdict_json_txt, "STANDALONE_VERDICT_INTERNAL_ID", f"Internal ID {needle!r} leaked into standalone verdict")
    return verdict


def render_stage1_report(verdict: dict[str, Any]) -> str:
    """Mode-conditional deterministic Markdown report (never claims live pass in static mode)."""
    anchor_mode = verdict["anchor_mode"]
    axiom_mode = verdict["axiom_verification_mode"]
    ls = verdict["lean_summary"]
    lv = ls["live_verification"]
    oracles = verdict["exact_q_oracles"]
    hyg = verdict["hygiene"]
    fsha = verdict["file_sha256"]

    lines: list[str] = [
        "# NimbusSheaf Pure-`Init` Lean 4.36.0 Verification Report",
        "",
        f"- **Schema:** `{verdict['schema']}`",
        f"- **Package:** `{verdict['package']}` (`CPU_ONLY`, `0` Mathlib, `packages = []`)",
        f"- **Anchor Verification Mode:** `{anchor_mode}` (`parent_anchors_verified={str(verdict['anchors']['parent_anchors_verified']).lower()}`)",
        f"- **Axiom Verification Mode:** `{axiom_mode}`",
        f"- **Overall Pass:** `{str(verdict['overall_pass']).lower()}`",
        f"- **Canonical Payload SHA-256:** `{verdict['payload_sha256']}`",
        "",
        "## Strict Scope Disclosure",
        "",
        verdict["law4_scope_disclosure"],
        "",
        "## Lean 4.36.0 Package Summary",
        "",
        f"- **Toolchain:** `{ls['toolchain']}`",
        f"- **Public Declarations:** `{ls['total_public_decls']}` (`{ls['total_theorems']}` theorems)",
        f"- **Permitted Axioms:** `{', '.join(ls['permitted_axioms'])}` (`0` `Classical.choice`, `0` `sorryAx`, `0` `native_decide`/`ofReduceBool`)",
    ]

    if axiom_mode == "live_lean_isolated_tmp":
        va = lv["verify_axioms"]
        fe = lv["full_env_audit"]
        lines.extend(
            [
                f"- **Isolated `/tmp` `lake build`:** `RC=0` (`{lv['lake_build_warnings']}` warnings)",
                f"- **1-to-1 `VerifyAxioms.lean`:** `RC=0` (`{va['declarations_verified']}/{ls['total_public_decls']}` verified: "
                f"`{va['zero_axiom_count']}` zero-axiom, `{va['propext_only_count']}` `propext`-only, "
                f"`{va['quot_sound_only_count']}` `Quot.sound`-only, `{va['propext_and_quot_sound_count']}` `propext+Quot.sound`, "
                f"`{va['forbidden_axiom_count']}` forbidden)",
                f"- **Full-Environment `Lean.collectAxioms`:** `{fe['full_env_constants_audited']}` constants audited, "
                f"`{fe['full_env_forbidden_axioms']}` forbidden, `{fe['full_env_unaudited_public']}` unaudited public declarations",
                f"- **Live Kernel-Pinned Milestone Types:** `{lv['milestone_type_pins_verified']}/{len(MILESTONE_TYPE_PINS)}` passed",
            ]
        )
    else:
        lines.append("- **Live Lean Build / Axiom Audit:** `UNVERIFIED_STATIC_ONLY` (fail-closed; live `/tmp` verification required for PASS)")

    lines.extend(
        [
            "",
            "| Module | Public Decls | Theorems | SHA-256 |",
            "|---|---:|---:|---|",
        ]
    )
    for mod in EXPECTED_LEAN_LIB_FILES:
        mc = ls["per_module_counts"][mod]
        lines.append(f"| `{mod}` | {mc['public_decls']} | {mc['theorems']} | `{fsha['lean_sources'][mod]}` |")

    lines.extend(
        [
            "",
            "## Independent Exact-`Q` Oracles (`int`/`Fraction`, `0` floats)",
            "",
            f"- **NimbusVietaCollapse:** `exact_pass={str(oracles['nimbus_vieta_collapse']['exact_pass']).lower()}`, "
            f"`vieta_collapse_checks={oracles['nimbus_vieta_collapse']['vieta_collapse_checks']}`, "
            f"`delta2_edge_midpoint_val={oracles['nimbus_vieta_collapse']['delta2_edge_midpoint_val']}`, "
            f"`delta2_centroid_val={oracles['nimbus_vieta_collapse']['delta2_centroid_val']}`",
            f"- **CellularSheafNormality:** `exact_pass={str(oracles['cellular_sheaf_normality']['exact_pass']).lower()}`, "
            f"`symm_henrici_sq={oracles['cellular_sheaf_normality']['symmetric_laplacian_henrici_sq']}`, "
            f"`jordan_shear2_henrici_sq={oracles['cellular_sheaf_normality']['jordan_shear2_henrici_sq']}`, "
            f"`chain3_norms_sq={oracles['cellular_sheaf_normality']['directed_chain3_transient_norms_sq']}`, "
            f"`c3_nonflat_defect_sq={oracles['cellular_sheaf_normality']['c3_nonflat_holonomy_defect_sq']}`, "
            f"`c4_mobius_defect_sq={oracles['cellular_sheaf_normality']['c4_mobius_holonomy_defect_sq']}`",
            f"- **StepanovWeilToy:** `exact_pass={str(oracles['stepanov_weil_toy']['exact_pass']).lower()}`, "
            f"`kron_det2={oracles['stepanov_weil_toy']['kron_power_tower_det2']}`, "
            f"`offline_crossing_k_star={oracles['stepanov_weil_toy']['offline_crossing_k_star']}`, "
            f"`sig12_det2={oracles['stepanov_weil_toy']['sig12_det2']}`, "
            f"`sig22_lead3_minor={oracles['stepanov_weil_toy']['sig22_lead3_minor']}`, "
            f"`sig22_det2={oracles['stepanov_weil_toy']['sig22_det2']}`",
            "",
            "## Kill-Gate Status",
            "",
            "| Gate | Scope | Status |",
            "|---|---|---|",
        ]
    )
    for gname in sorted(verdict["kill_gates"].keys()):
        g = verdict["kill_gates"][gname]
        lines.append(f"| `{gname}` | `{g['scope']}` | `{g['status']}` |")

    lines.extend(
        [
            "",
            "## Hygiene & External CLI Gates",
            "",
            f"- **AST Nodes Audited:** `{hyg['ast_nodes_audited']}` (`0` float literals, `0` `ast.Div`, `0` bare `assert`)",
            f"- **Files Scanned:** `{hyg['source_files_scanned']}` (`crlf={hyg['crlf_count']}`, `elf={hyg['elf_count']}`, `symlinks={hyg['symlink_count']}`, `stray_dirs={hyg['pycache_or_lake_count']}`)",
        ]
    )
    for ext_g in verdict["gate_verification_scope"]["external_cli_gates_required"]:
        lines.append(f"- **External CLI Gate Required:** `{ext_g}`")

    report = "\n".join(lines) + "\n"
    if anchor_mode == "standalone":
        for needle in STANDALONE_FORBIDDEN_NEEDLES:
            require(needle not in report, "STANDALONE_REPORT_INTERNAL_ID", f"Internal ID {needle!r} leaked into standalone report")
    return report


def check_persisted_artifacts(pkg_dir: Path, rederived: dict[str, Any]) -> None:
    """Verify disk STAGE1_VERDICT.json & STAGE1_REPORT.md match rederived strictly and bit-for-bit."""
    v_raw = safe_read_bytes(pkg_dir.joinpath("STAGE1_VERDICT.json"))
    v_obj = strict_json_loads(decode_lf_utf8(v_raw, "STAGE1_VERDICT.json"), "STAGE1_VERDICT.json")
    require(isinstance(v_obj, dict), "VERDICT_NOT_DICT", "STAGE1_VERDICT.json must be JSON object")
    require(v_obj.get("pass") is True and v_obj.get("overall_pass") is True, "VERDICT_NOT_PASS", "STAGE1_VERDICT.json pass/overall_pass must be True")
    require(strict_json_eq(rederived, v_obj), "VERDICT_MISMATCH", "STAGE1_VERDICT.json differs from rederived verdict")

    # Verify payload_sha256 recomputed from disk dict matches disk payload_sha256
    no_hash = {k: v for k, v in v_obj.items() if k != "payload_sha256"}
    recomputed_hash = sha256_bytes(canonical_json_bytes(no_hash))
    require(recomputed_hash == v_obj.get("payload_sha256"), "PAYLOAD_SHA_MISMATCH", "payload_sha256 mismatch")

    r_raw = safe_read_bytes(pkg_dir.joinpath("STAGE1_REPORT.md"))
    r_txt = decode_lf_utf8(r_raw, "STAGE1_REPORT.md")
    expected_report = render_stage1_report(rederived)
    require(r_txt == expected_report, "REPORT_MISMATCH", "STAGE1_REPORT.md differs from deterministic render")


# ============================================================================
# R5 Controls Suite: 4 Scientific Boundary Controls + 27 Negative/Tamper Controls
# ============================================================================

def _expect_error(expected_code: str, fn: Any) -> None:
    try:
        fn()
    except VerifierError as exc:
        require(exc.code == expected_code, "R5_WRONG_CODE", f"Expected {expected_code!r}, got {exc.code!r}: {exc.message}")
        return
    raise VerifierError("R5_DID_NOT_FAIL", f"Expected VerifierError({expected_code!r}) but call succeeded")


def _copy_pkg_to_tmp(src_dir: Path, dst_dir: Path) -> None:
    os.makedirs(dst_dir.joinpath("lean", "NimbusSheaf"), exist_ok=True)
    for rel in ("LICENSE", "README.md", "verify_nimbus_sheaf.py", "STAGE1_VERDICT.json", "STAGE1_REPORT.md"):
        p = src_dir.joinpath(rel)
        if safe_path_exists_reg(p):
            safe_write_lf_utf8(dst_dir.joinpath(rel), decode_lf_utf8(safe_read_bytes(p), rel))
    for rel in ("lean-toolchain", "lakefile.toml", "lake-manifest.json") + EXPECTED_LEAN_ALL_FILES:
        safe_write_lf_utf8(dst_dir.joinpath("lean", rel), decode_lf_utf8(safe_read_bytes(src_dir.joinpath("lean", rel)), rel))


def run_r5_controls(pkg_dir: Path) -> dict[str, Any]:
    """Execute 4 domain-valid R5 scientific controls + 27 adversarial negative/tamper controls (31 total)."""
    sci_passed = 0
    neg_passed = 0

    # --- R5 Scientific Control 1: Breaking shared P_2 breaks Vieta scalar collapse ---
    w = [q_frac(1, 2), q_frac(1, 3), q_frac(1, 6)]
    shared_sum = _q_comb_face_sum(w, 2, Fraction(1, 1))
    # Face-dependent weights P_{01}=1, P_{02}=2, P_{12}=3 instead of shared P=1
    nonshared_sum = (
        Fraction(4, 1) * (w[0] * w[1]) * Fraction(1, 1)
        + Fraction(4, 1) * (w[0] * w[2]) * Fraction(2, 1)
        + Fraction(4, 1) * (w[1] * w[2]) * Fraction(3, 1)
    )
    require(nonshared_sum != shared_sum, "R5_SCI_1", "Non-shared face control must break Vieta collapse")
    sci_passed += 1

    # --- R5 Scientific Control 2: Directed shear perturbation destroys normality ---
    I2 = _mat_id(2)
    J_eps = [[Fraction(0, 1), q_frac(1, 10)], [Fraction(0, 1), Fraction(0, 1)]]
    T_pert = [[I2[i][j] + J_eps[i][j] for j in range(2)] for i in range(2)]
    require(_henrici_defect_sq(I2) == 0 and _henrici_defect_sq(T_pert) > 0, "R5_SCI_2", "Directed shear must break normality")
    sci_passed += 1

    # --- R5 Scientific Control 3: Frustrating flat C_3 destroys non-trivial kernel ---
    R345 = _cayley_so2(q_frac(1, 2))
    R345T = _mat_transpose(R345)
    om_flat = _mat_mul(_mat_mul(R345T, R345T), _mat_mul(R345, R345))
    om_frust = _mat_mul(R345, _mat_mul(R345, R345))
    diff_flat = _mat_sub(I2, om_flat)
    diff_frust = _mat_sub(I2, om_frust)
    det_flat = diff_flat[0][0] * diff_flat[1][1] - diff_flat[0][1] * diff_flat[1][0]
    det_frust = diff_frust[0][0] * diff_frust[1][1] - diff_frust[0][1] * diff_frust[1][0]
    require(det_flat == 0 and det_frust > 0, "R5_SCI_3", "Frustration must make I - Omega invertible")
    sci_passed += 1

    # --- R5 Scientific Control 4: Off-line defect vs on-line stability & indefinite (1,2) ---
    require(all(Fraction(1, 1) - Fraction(0, 1) * q_pow(q_frac(11, 10), k) >= 0 for k in range(60)), "R5_SCI_4A", "On-line must stay >= 0")
    require(Fraction(1, 1) - q_frac(1, 100) * q_pow(q_frac(11, 10), 49) < 0, "R5_SCI_4B", "Off-line must cross < 0 at k=49")
    require(Fraction(1, 1) - q_frac(1, 100) * q_pow(q_frac(11, 10), 48) >= 0, "R5_SCI_4C", "Off-line must stay >= 0 at k=48")
    sci_passed += 1

    # --- T01: Nested comments stripped cleanly; real sorry rejected ---
    cleaned_nested = lean_strip_comments_and_strings("/- outer /- sorry -/ still comment -/\ntheorem ok : True := trivial\n")
    require("sorry" not in cleaned_nested, "T01_NESTED", "Nested comment failed to strip sorry")
    _expect_error("LEAN_BANNED_SORRY", lambda: audit_lean_source_text("t.lean", "theorem bad : True := by sorry\n"))
    neg_passed += 1

    # --- T02: Raw strings, char literal '\'' , string "/-" precedence, and s!"{sorry}" interp_stack ---
    cleaned_raw = lean_strip_comments_and_strings('def s1 := r#"sorry"#\ndef s2 := r"axiom"\ndef c := \'\\\'\'\n')
    require("sorry" not in cleaned_raw and "axiom" not in cleaned_raw, "T02_RAW", "Raw string failed to blank")
    _expect_error("LEAN_BANNED_SORRY", lambda: audit_lean_source_text("t.lean", 'def s := "/-"\ntheorem bad : True := by sorry\n'))
    _expect_error("LEAN_BANNED_SORRY", lambda: audit_lean_source_text("t.lean", 'def s := s!"ok {sorry} ok"\n'))
    neg_passed += 1

    # --- T03: Banned Lean tokens (Classical, open, partial, scoped, local, mutual, variable, include, #check, simp, dsimp, opaque, elab, syntax, unsafe, native_decide, set_option, attribute, export) ---
    banned_probes = [
        ("LEAN_BANNED_CLASSICAL", "def f := Classical.choice\n"),
        ("LEAN_BANNED_OPEN", "open Nat\n"),
        ("LEAN_BANNED_PARTIAL", "partial def f (n : Nat) : Nat := f n\n"),
        ("LEAN_BANNED_SCOPED", "scoped notation\n"),
        ("LEAN_BANNED_LOCAL", "local instance\n"),
        ("LEAN_BANNED_MUTUAL", "mutual\nend\n"),
        ("LEAN_BANNED_VARIABLE", "variable (x : Nat)\n"),
        ("LEAN_BANNED_INCLUDE", "include x\n"),
        ("LEAN_BANNED_HASH_CHECK", "#check Nat\n"),
        ("LEAN_BANNED_SIMP", "theorem t : True := by simp\n"),
        ("LEAN_BANNED_DSIMP", "theorem t : True := by dsimp\n"),
        ("LEAN_BANNED_OPAQUE", "opaque foo : Nat\n"),
        ("LEAN_BANNED_ELAB", "elab \"x\" : term => pure\n"),
        ("LEAN_BANNED_SYNTAX", "syntax \"x\" : term\n"),
        ("LEAN_BANNED_UNSAFE", "unsafe def f : Nat := 0\n"),
        ("LEAN_BANNED_NATIVE_DECIDE", "theorem t : 1 = 1 := by native_decide\n"),
        ("LEAN_BANNED_SET_OPTION", "set_option maxHeartbeats 0\n"),
        ("LEAN_BANNED_ATTRIBUTE", "attribute [simp] Nat.add_zero\n"),
        ("LEAN_BANNED_EXPORT", "export Nat (succ)\n"),
    ]
    for code, snippet in banned_probes:
        _expect_error(code, lambda s=snippet: audit_lean_source_text("t.lean", s))
    neg_passed += 1

    # --- T04: Unlisted & anonymous instance rejected ---
    _expect_error("LEAN_UNLISTED_INSTANCE", lambda: audit_lean_source_text("t.lean", "namespace NimbusSheaf\ninstance instSneaky : Inhabited Nat := ⟨0⟩\nend NimbusSheaf\n"))
    _expect_error("LEAN_UNLISTED_INSTANCE", lambda: audit_lean_source_text("t.lean", "instance : Inhabited Nat := ⟨0⟩\n"))
    neg_passed += 1

    # --- T05: Mid-file import and non-project import rejected ---
    _expect_error("LEAN_MIDFILE_IMPORT", lambda: audit_lean_source_text("t.lean", "def x : Nat := 0\nimport NimbusSheaf.RatQ\n"))
    _expect_error("LEAN_NON_INIT_IMPORT", lambda: audit_lean_source_text("t.lean", "import Lean\n"))
    neg_passed += 1

    # --- T06: Non-empty lake-manifest packages rejected ---
    with tempfile.TemporaryDirectory(prefix="ns_t06_") as td:
        tp = Path(td)
        _copy_pkg_to_tmp(pkg_dir, tp)
        safe_write_lf_utf8(tp.joinpath("lean", "lake-manifest.json"), '{"version":"1.3.0","packages":[{"name":"mathlib"}],"name":"NimbusSheaf"}\n')
        _expect_error("MANIFEST_NONEMPTY_PACKAGES", lambda: audit_lean_package_static(tp.joinpath("lean")))
    neg_passed += 1

    # --- T07: Unknown key in lakefile.toml and bad toolchain rejected ---
    _expect_error("LAKEFILE_FORBIDDEN_KEY", lambda: parse_and_audit_lakefile_toml('name = "NimbusSheaf"\nleanOptions = {}\n'))
    _expect_error("LAKEFILE_UNKNOWN_KEY", lambda: parse_and_audit_lakefile_toml('name = "NimbusSheaf"\nevilKey = 1\n'))
    with tempfile.TemporaryDirectory(prefix="ns_t07_") as td:
        tp = Path(td)
        _copy_pkg_to_tmp(pkg_dir, tp)
        safe_write_lf_utf8(tp.joinpath("lean", "lean-toolchain"), "leanprover/lean4:v4.99.0\n")
        _expect_error("TOOLCHAIN_MISMATCH", lambda: audit_lean_package_static(tp.joinpath("lean")))
    neg_passed += 1

    # --- T08: Missing #print axioms line breaks 1-to-1 VerifyAxioms coverage ---
    with tempfile.TemporaryDirectory(prefix="ns_t08_") as td:
        tp = Path(td)
        _copy_pkg_to_tmp(pkg_dir, tp)
        va_lines = decode_lf_utf8(safe_read_bytes(tp.joinpath("lean", "VerifyAxioms.lean")), "va").splitlines()
        safe_write_lf_utf8(tp.joinpath("lean", "VerifyAxioms.lean"), "\n".join(va_lines[:-1]) + "\n")
        _expect_error("VERIFY_AXIOMS_COVERAGE_MISMATCH", lambda: audit_lean_package_static(tp.joinpath("lean")))
    neg_passed += 1

    # --- T09: Forbidden axiom in VerifyAxioms output rejected ---
    _expect_error(
        "FORBIDDEN_AXIOM",
        lambda: parse_verify_axioms_output("'NimbusSheaf.foo' depends on axioms: [propext, Classical.choice]\n", ["NimbusSheaf.foo"]),
    )
    _expect_error(
        "FORBIDDEN_AXIOM",
        lambda: parse_verify_axioms_output("'NimbusSheaf.foo' depends on axioms: [sorryAx]\n", ["NimbusSheaf.foo"]),
    )
    _expect_error(
        "FORBIDDEN_AXIOM",
        lambda: parse_verify_axioms_output("'NimbusSheaf.foo' depends on axioms: [Lean.ofReduceBool]\n", ["NimbusSheaf.foo"]),
    )
    neg_passed += 1

    # --- T10: Full-env collectAxioms forbidden / unaudited constant rejected ---
    _expect_error(
        "FULL_ENV_FORBIDDEN_AXIOM",
        lambda: parse_full_env_audit_output("CONST NimbusSheaf.a\nFORBIDDEN NimbusSheaf::a -> Classical.choice\nFULL_ENV_AUDIT total=1 bad=1\n", ["NimbusSheaf.a"]),
    )
    _expect_error(
        "FULL_ENV_UNAUDITED_PUBLIC",
        lambda: parse_full_env_audit_output("CONST NimbusSheaf.a\nFULL_ENV_AUDIT total=1 bad=0\n", ["NimbusSheaf.a", "NimbusSheaf.b"]),
    )
    neg_passed += 1

    # --- T11: Strict JSON rejects duplicate keys ---
    _expect_error("JSON_DUP_KEY", lambda: strict_json_loads('{"a": 1, "a": 2}'))
    neg_passed += 1

    # --- T12: Strict JSON rejects NaN, Infinity, -0.0, 1e-999, 1e999, float ---
    _expect_error("JSON_NONFINITE", lambda: strict_json_loads('{"x": NaN}'))
    _expect_error("JSON_NONFINITE", lambda: strict_json_loads('{"x": Infinity}'))
    _expect_error("JSON_FLOAT_FORBIDDEN", lambda: strict_json_loads('{"x": -0.0}'))
    _expect_error("JSON_FLOAT_FORBIDDEN", lambda: strict_json_loads('{"x": 1e-999}'))
    _expect_error("JSON_FLOAT_FORBIDDEN", lambda: strict_json_loads('{"x": 1e999}'))
    neg_passed += 1

    # --- T13: Strict JSON rejects oversized int pre-int() ---
    _expect_error("JSON_INT_TOO_LONG", lambda: strict_json_loads('{"x": ' + ("9" * (MAX_INT_DIGITS + 5)) + "}"))
    neg_passed += 1

    # --- T14: strict_json_eq distinguishes bool from int ---
    require(strict_json_eq(True, 1) is False and strict_json_eq(False, 0) is False, "T14_STRICT_EQ", "strict_json_eq equated bool and int")
    require(strict_json_eq({"a": True}, {"a": True}) is True, "T14_STRICT_EQ_POS", "strict_json_eq failed on equal dicts")
    neg_passed += 1

    # --- T15: Tampered STAGE1_VERDICT.json rejected ---
    with tempfile.TemporaryDirectory(prefix="ns_t15_") as td:
        tp = Path(td)
        _copy_pkg_to_tmp(pkg_dir, tp)
        base_v = build_stage1_verdict(tp, run_live_lean=False, anchor_policy="standalone")
        fake_v = dict(base_v)
        fake_v["pass"] = True
        fake_v["overall_pass"] = True
        safe_write_lf_utf8(tp.joinpath("STAGE1_VERDICT.json"), pretty_json_text(fake_v))
        safe_write_lf_utf8(tp.joinpath("STAGE1_REPORT.md"), render_stage1_report(base_v))
        _expect_error("VERDICT_MISMATCH", lambda: check_persisted_artifacts(tp, base_v))
    neg_passed += 1

    # --- T16: Tampered STAGE1_REPORT.md rejected ---
    with tempfile.TemporaryDirectory(prefix="ns_t16_") as td:
        tp = Path(td)
        _copy_pkg_to_tmp(pkg_dir, tp)
        base_v = build_stage1_verdict(tp, run_live_lean=False, anchor_policy="standalone")
        v_ok = dict(base_v)
        v_ok["pass"] = True
        v_ok["overall_pass"] = True
        v_ok.pop("payload_sha256", None)
        v_ok["payload_sha256"] = sha256_bytes(canonical_json_bytes(v_ok))
        safe_write_lf_utf8(tp.joinpath("STAGE1_VERDICT.json"), pretty_json_text(v_ok))
        safe_write_lf_utf8(tp.joinpath("STAGE1_REPORT.md"), render_stage1_report(v_ok) + "TAMPERED\n")
        _expect_error("REPORT_MISMATCH", lambda: check_persisted_artifacts(tp, v_ok))
    neg_passed += 1

    # --- T17: O_NOFOLLOW rejects leaf symlink AND ancestor directory symlink ---
    with tempfile.TemporaryDirectory(prefix="ns_t17_") as td:
        tp = Path(td)
        safe_write_lf_utf8(tp.joinpath("real.txt"), "ok\n")
        os.symlink(os.fspath(tp.joinpath("real.txt")), os.fspath(tp.joinpath("link.txt")))
        _expect_error("SYMLINK_LEAF", lambda: safe_read_bytes(tp.joinpath("link.txt")))
        os.makedirs(tp.joinpath("real_dir"), exist_ok=True)
        safe_write_lf_utf8(tp.joinpath("real_dir", "inside.txt"), "ok\n")
        os.symlink(os.fspath(tp.joinpath("real_dir")), os.fspath(tp.joinpath("link_dir")))
        _expect_error("SYMLINK_ANCESTOR", lambda: safe_read_bytes(tp.joinpath("link_dir", "inside.txt")))
    neg_passed += 1

    # --- T18: Hygiene rejects CRLF, ELF, .pyc, and .lake ---
    with tempfile.TemporaryDirectory(prefix="ns_t18_") as td:
        tp = Path(td)
        fd = os.open(os.fspath(tp.joinpath("bad.txt")), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
        try:
            os.write(fd, b"hello\r\n")
        finally:
            os.close(fd)
        _expect_error("HYGIENE_CRLF", lambda: audit_tree_hygiene(tp))
        os.unlink(os.fspath(tp.joinpath("bad.txt")))
        fd2 = os.open(os.fspath(tp.joinpath("binfile")), os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o644)
        try:
            os.write(fd2, b"\x7fELFxxxx")
        finally:
            os.close(fd2)
        _expect_error("HYGIENE_ELF", lambda: audit_tree_hygiene(tp))
        os.unlink(os.fspath(tp.joinpath("binfile")))
        os.makedirs(tp.joinpath(".lake"), exist_ok=True)
        _expect_error("HYGIENE_STRAY_DIR", lambda: audit_tree_hygiene(tp))
    neg_passed += 1

    # --- T19: Self-AST audit rejects ast.Div, ast.Pow, float, complex, 1j, round, divmod, pow ---
    _expect_error("AST_FLOAT_DIV", lambda: audit_python_ast_source("x = 1 / 2\n", "probe"))
    _expect_error("AST_BANNED_POW", lambda: audit_python_ast_source("x = 2 ** 3\n", "probe"))
    _expect_error("AST_FLOAT_CONST", lambda: audit_python_ast_source("x = 0.5\n", "probe"))
    _expect_error("AST_COMPLEX_CONST", lambda: audit_python_ast_source("x = 1j\n", "probe"))
    _expect_error("AST_BANNED_BUILTIN", lambda: audit_python_ast_source("x = float(1)\n", "probe"))
    _expect_error("AST_BANNED_BUILTIN", lambda: audit_python_ast_source("x = round(1)\n", "probe"))
    _expect_error("AST_BANNED_BUILTIN", lambda: audit_python_ast_source("x = divmod(5, 2)\n", "probe"))
    _expect_error("AST_BANNED_BUILTIN", lambda: audit_python_ast_source("x = pow(2, 3)\n", "probe"))
    _expect_error("AST_BARE_ASSERT", lambda: audit_python_ast_source("assert True\n", "probe"))
    neg_passed += 1

    # --- T20: Self-AST audit rejects sys.modules, importlib, eval/exec, folded & dynamic getattr/setattr/delattr, operator.truediv, Fraction.__new__ ---
    _expect_error("AST_BANNED_ATTR", lambda: audit_python_ast_source("import sys\nx = sys.modules\n", "probe"))
    _expect_error("AST_BANNED_IMPORT", lambda: audit_python_ast_source("import importlib\n", "probe"))
    _expect_error("AST_BANNED_BUILTIN", lambda: audit_python_ast_source("eval('1')\n", "probe"))
    _expect_error("AST_FOLDED_GETATTR", lambda: audit_python_ast_source('getattr(object, "__sub" + "classes__")\n', "probe"))
    _expect_error("AST_BANNED_BUILTIN", lambda: audit_python_ast_source("x = getattr(object, k)\n", "probe"))
    _expect_error("AST_BANNED_BUILTIN", lambda: audit_python_ast_source("setattr(object, 'x', 1)\n", "probe"))
    _expect_error("AST_BANNED_BUILTIN", lambda: audit_python_ast_source("delattr(object, 'x')\n", "probe"))
    _expect_error("AST_BANNED_BUILTIN", lambda: audit_python_ast_source("f = [getattr][0]\n", "probe"))
    _expect_error("AST_BANNED_IMPORT", lambda: audit_python_ast_source("import operator\n", "probe"))
    _expect_error("AST_BANNED_ATTR", lambda: audit_python_ast_source("from fractions import Fraction\nx = Fraction.__new__\n", "probe"))
    neg_passed += 1

    # --- T21: Self-AST audit rejects math, shutil, socket, Path.read_text, os.system, plain open() ---
    _expect_error("AST_BANNED_IMPORT", lambda: audit_python_ast_source("import math\n", "probe"))
    _expect_error("AST_BANNED_IMPORT", lambda: audit_python_ast_source("import shutil\n", "probe"))
    _expect_error("AST_BANNED_IMPORT", lambda: audit_python_ast_source("import socket\n", "probe"))
    _expect_error("AST_BANNED_ATTR", lambda: audit_python_ast_source("p.read_text()\n", "probe"))
    _expect_error("AST_BANNED_ATTR", lambda: audit_python_ast_source("import os\nos.system('true')\n", "probe"))
    _expect_error("AST_PLAIN_OPEN", lambda: audit_python_ast_source("open('x')\n", "probe"))
    neg_passed += 1

    # --- T22: Self-AST audit rejects nested-block AST_DUP_DEF ---
    _expect_error(
        "AST_DUP_DEF",
        lambda: audit_python_ast_source("if True:\n    def f(): return 1\n    def f(): return 2\n", "probe"),
    )
    neg_passed += 1

    # --- T23: Static-only mode fails closed and never claims live PASS ---
    static_v = build_stage1_verdict(pkg_dir, run_live_lean=False, anchor_policy="standalone")
    require(static_v["overall_pass"] is False and static_v["pass"] is False, "T23_STATIC_PASS", "Static mode must fail closed")
    require(static_v["axiom_verification_mode"] == "static_only_unverified", "T23_STATIC_MODE", "Unexpected static mode string")
    require(static_v["kill_gates"]["KG_1_live_pure_init_lean_axioms"]["status"] == "UNVERIFIED_STATIC_ONLY", "T23_KG1", "KG_1 must not pass in static mode")
    static_rep = render_stage1_report(static_v)
    require("UNVERIFIED_STATIC_ONLY" in static_rep and "lake build`: `RC=0`" not in static_rep, "T23_REPORT", "Static report must not claim live build pass")
    neg_passed += 1

    # --- T24: Standalone vs parent anchor modes, partial parent fail-closed, & SHA mismatch ---
    with tempfile.TemporaryDirectory(prefix="ns_t24_") as td:
        root_td = Path(td)
        sub_pkg = root_td.joinpath("pkg")
        _copy_pkg_to_tmp(pkg_dir, sub_pkg)
        st_auto = verify_anchors(sub_pkg, anchor_policy="auto")
        require(st_auto["mode"] == "standalone" and st_auto["parent_anchors_verified"] is False, "T24_AUTO", "Isolated copy must auto-detect standalone")
        _expect_error("PREREG_ANCHOR_MISSING", lambda: verify_anchors(sub_pkg, anchor_policy="require_expedition"))
        # Synthetic 2-anchor spec tests partial anchors, content mismatch, and exact full match without internal literals
        syn_spec = {
            sha256_bytes(b"anchor_a.md"): sha256_bytes(b"ok1\n"),
            sha256_bytes(b"anchor_b.md"): sha256_bytes(b"ok2\n"),
        }
        os.makedirs(root_td.joinpath("scratch"), exist_ok=True)
        safe_write_lf_utf8(root_td.joinpath("scratch", "anchor_a.md"), "ok1\n")
        _expect_error("PARTIAL_PARENT_ANCHORS", lambda: verify_anchors(sub_pkg, anchor_policy="auto", anchor_spec=syn_spec))
        safe_write_lf_utf8(root_td.joinpath("scratch", "anchor_b.md"), "tampered\n")
        _expect_error("ANCHOR_SHA_MISMATCH", lambda: verify_anchors(sub_pkg, anchor_policy="auto", anchor_spec=syn_spec))
        safe_write_lf_utf8(root_td.joinpath("scratch", "anchor_b.md"), "ok2\n")
        ok_anc = verify_anchors(sub_pkg, anchor_policy="auto", anchor_spec=syn_spec)
        require(ok_anc["mode"] == "expedition" and ok_anc["parent_anchors_verified"] is True, "T24_SYN_OK", "Synthetic full anchors should verify")
    neg_passed += 1

    # --- T25: Standalone internal-ID guard scans entire tree (incl. verifier & extra files) and rejects leaks ---
    with tempfile.TemporaryDirectory(prefix="ns_t25_") as td:
        tp = Path(td)
        _copy_pkg_to_tmp(pkg_dir, tp)
        scan_standalone_no_internal_ids(tp)
        safe_write_lf_utf8(tp.joinpath("extra_notes.txt"), "Leaked " + ("EX" + "P-" + "NIM" + "BUS") + "\n")
        _expect_error("STANDALONE_INTERNAL_ID", lambda: scan_standalone_no_internal_ids(tp))
        os.unlink(os.fspath(tp.joinpath("extra_notes.txt")))
        safe_write_lf_utf8(tp.joinpath("README.md"), "# Test\nLeaked " + ("EX" + "P-" + "NIM" + "BUS") + "\n")
        _expect_error("STANDALONE_INTERNAL_ID", lambda: scan_standalone_no_internal_ids(tp))
    neg_passed += 1

    # --- T26: Non-empty stderr / warning in Lean build output fails closed ---
    _expect_error("LEAN_BUILD_WARNING_OR_ERROR", lambda: _check_lean_output_clean("warning: unused variable x\n", "lake build"))
    neg_passed += 1

    # --- T27: Unicode Lean identifiers (lift₂/indOn₂/indOn₃) captured, verified, & indented/unparsed decls fail closed ---
    uni_src = (
        "namespace NimbusSheaf\n"
        "namespace RatQ\n"
        "def lift₂ : Nat := 0\n"
        "theorem indOn₂ : True := trivial\n"
        "theorem indOn₃ : True := trivial\n"
        "end RatQ\n"
        "end NimbusSheaf\n"
    )
    uni_res = audit_lean_source_text("u.lean", uni_src)
    require(
        uni_res["decls"] == [
            ("def", "NimbusSheaf.RatQ.lift₂"),
            ("theorem", "NimbusSheaf.RatQ.indOn₂"),
            ("theorem", "NimbusSheaf.RatQ.indOn₃"),
        ],
        "T27_UNICODE_DECLS",
        f"Unicode decls missed: {uni_res['decls']!r}",
    )
    uni_va = (
        "import NimbusSheaf\n"
        "#print axioms NimbusSheaf.RatQ.lift₂\n"
        "#print axioms NimbusSheaf.RatQ.indOn₂\n"
        "#print axioms NimbusSheaf.RatQ.indOn₃\n"
    )
    uni_va_res = audit_lean_source_text("VerifyAxioms.lean", uni_va, is_verify_axioms=True)
    expected_uni = ["NimbusSheaf.RatQ.lift₂", "NimbusSheaf.RatQ.indOn₂", "NimbusSheaf.RatQ.indOn₃"]
    require(uni_va_res["print_axioms"] == expected_uni, "T27_UNICODE_VA", f"Unicode VerifyAxioms missed: {uni_va_res['print_axioms']!r}")
    uni_out = (
        "'NimbusSheaf.RatQ.lift₂' does not depend on any axioms\n"
        "'NimbusSheaf.RatQ.indOn₂' does not depend on any axioms\n"
        "'NimbusSheaf.RatQ.indOn₃' depends on axioms: [propext, Quot.sound]\n"
    )
    parsed_uni = parse_verify_axioms_output(uni_out, expected_uni)
    require(parsed_uni["declarations_verified"] == 3 and parsed_uni["forbidden_axiom_count"] == 0, "T27_UNICODE_OUT", "Unicode axiom output parse failed")
    _expect_error(
        "FORBIDDEN_AXIOM",
        lambda: parse_verify_axioms_output("'NimbusSheaf.RatQ.indOn₃' depends on axioms: [Classical.choice]\n", ["NimbusSheaf.RatQ.indOn₃"]),
    )
    _expect_error("AXIOM_OUT_COVERAGE", lambda: parse_verify_axioms_output("'NimbusSheaf.RatQ.indOn₂' does not depend on any axioms\n", expected_uni))
    _expect_error("LEAN_INDENTED_DECL", lambda: audit_lean_source_text("u.lean", "  theorem hidden₂ : True := trivial\n"))
    _expect_error("LEAN_UNPARSED_DECL", lambda: audit_lean_source_text("u.lean", "theorem «guil» : True := trivial\n"))
    live_static = audit_lean_package_static(pkg_dir.joinpath("lean"))
    for uname in expected_uni:
        require(uname in live_static["public_decls"], "T27_LIVE_UNICODE_MISSING", f"Missing {uname} in live package public_decls")
    neg_passed += 1

    require(sci_passed == 4 and neg_passed == 27, "R5_COUNT_MISMATCH", f"Unexpected R5 counts: {sci_passed}/{neg_passed}")
    return {
        "r5_scientific_controls_passed": sci_passed,
        "r5_negative_tamper_controls_passed": neg_passed,
        "r5_total_controls_passed": sci_passed + neg_passed,
        "r5_all_pass": True,
    }


# ============================================================================
# CLI Entrypoint
# ============================================================================

def main(argv: list[str]) -> int:
    known_flags = frozenset(
        {
            "--generate",
            "--check",
            "--test",
            "--standalone",
            "--expedition",
            "--require-expedition-anchors",
            "--static-lean",
        }
    )
    args = argv[1:]
    for a in args:
        if a not in known_flags:
            sys.stderr.write(f"Unknown argument: {a}\n")
            return 2

    if "--standalone" in args and ("--expedition" in args or "--require-expedition-anchors" in args):
        sys.stderr.write("Conflicting flags: --standalone cannot be combined with --expedition/--require-expedition-anchors\n")
        return 2

    if "--standalone" in args:
        anchor_policy = "standalone"
    elif "--expedition" in args or "--require-expedition-anchors" in args:
        anchor_policy = "require_expedition"
    else:
        anchor_policy = "auto"

    do_generate = "--generate" in args
    do_test = "--test" in args
    do_check = ("--check" in args) or (not do_generate and not do_test)
    run_live_lean = "--static-lean" not in args

    pkg_dir = Path(os.path.abspath(os.path.dirname(__file__)))

    try:
        verdict = build_stage1_verdict(pkg_dir, run_live_lean=run_live_lean, anchor_policy=anchor_policy)
        out_summary: dict[str, Any] = {
            "schema": verdict["schema"],
            "anchor_mode": verdict["anchor_mode"],
            "axiom_verification_mode": verdict["axiom_verification_mode"],
            "overall_pass": verdict["overall_pass"],
            "payload_sha256": verdict["payload_sha256"],
            "total_public_decls": verdict["lean_summary"]["total_public_decls"],
            "total_theorems": verdict["lean_summary"]["total_theorems"],
        }

        if do_generate:
            require(run_live_lean, "GENERATE_REQUIRES_LIVE_LEAN", "--generate requires live Lean verification (omit --static-lean)")
            safe_write_lf_utf8(pkg_dir.joinpath("STAGE1_VERDICT.json"), pretty_json_text(verdict))
            safe_write_lf_utf8(pkg_dir.joinpath("STAGE1_REPORT.md"), render_stage1_report(verdict))
            out_summary["generated"] = True

        if do_check:
            if not run_live_lean:
                out_summary["check_status"] = "FAIL_STATIC_ONLY"
                sys.stdout.write(pretty_json_text(out_summary))
                return 1
            check_persisted_artifacts(pkg_dir, verdict)
            out_summary["check_status"] = "PASS"

        if do_test:
            r5_res = run_r5_controls(pkg_dir)
            out_summary["r5_controls"] = r5_res

        sys.stdout.write(pretty_json_text(out_summary))
        return 0 if verdict["overall_pass"] is True else 1
    except VerifierError as exc:
        sys.stderr.write(f"VERIFIER_FAIL {exc.code}: {exc.message}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
