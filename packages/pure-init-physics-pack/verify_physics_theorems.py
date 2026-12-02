#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Pure-Init Lean 4.36.0 Physics Theorem Pack Verifier (`PhysicsPack`).

Verifies all five Pure-Init Lean 4.36.0 mathematical physics modules:
  - `PhysicsPack/RatQ.lean`: constructive ordered rational field `RatQ` + finite sums/products
  - `PhysicsPack/TangentAlgebra.lean`: Lie/commutator/Jacobi, Kato projection tangent algebra,
    reduced resolvent intertwiner, arbitrary-dim `Mat n` (`n=1` collapse vs `n=2,3` witnesses),
    finite-matrix trace cyclic & orthogonal invariance
  - `PhysicsPack/Bogomolny.lean`: arbitrary finite-lattice Bogomolny splitting (`E = ||D_±||^2 ± Q >= |Q|`,
    saturation iff self-dual/anti-self-dual), discrete 1D chain telescoping kink + BPS soliton
    (`phi_k = 3^k phi_0`), and 2D Abelian-Higgs algebraic Bogomolny identity over any `CommDerivRing`
    with genuine bivariate `Poly2D` (`RatQ[[x, y]]`) witness (`dx ∘ dy = dy ∘ dx != 0`, `B != 0`,
    all 4 `covD != 0`, `1 - |phi|^2 != 0`, `curlCurrent != 0`)
  - `PhysicsPack/LogBounds.lean`: formal Pure-`Init` `LogModel` interface + constructive Bernoulli-limit
    witness `canonicalLogModel : LogModel` (non-vacuity), universal secant bridges, exact weighted
    Cauchy-Schwarz over `RatQ`, Padé [1,1] & end-to-end `atanh` enclosures for every `LogModel`,
    unconditional Gibbs, unconditional full Pinsker + strict Gibbs (zero free `hy`), unconditional
    Jeffreys-Pinsker, and exact derived `LogModel` certificates (`log 2`, `log 3`, `log 9` via
    `3 = (3/2)^2 * (4/3)` & `atanh`, Bernoulli KL/Pinsker)
  - `PhysicsPack/CycleRate.lean`: continuous-time quadratic & full 2-step `LogModel` TUR, proved
    stationary uniqueness on arbitrary `n >= 2` uniform rings (ZERO baked `pi`), bidirectional
    Schnakenberg/Kolmogorov cycle criterion, telescoping potential invariance, and unconditional
    discrete-time factor-2 TUR obstruction (`0 < sigmaDT`, `Var_DT * Sigma_DT <= 96/125 < 32/25`
    for every `LogModel`, ZERO free `log9` parameter) + corrected algebraic identity

Security & verification discipline:
  - Segment-by-segment `O_DIRECTORY|O_NOFOLLOW` ancestor walk + `O_RDONLY|O_NOFOLLOW|O_NONBLOCK|O_CLOEXEC`
    + pre-/post-read `fstat(S_ISREG)` on every read, validated `pack_root` pre-`resolve()`, single-read decode.
  - `O_CREAT|O_EXCL|O_NOFOLLOW` atomic `.tmp` writes + `os.replace` + directory `os.fsync(dfd)`.
  - Strict JSON parsing (`object_pairs_hook`, `allow_nan=False`, finite/no-underflow float check,
    digit-bounded int check, strict-type `_strict_json_eq`, canonical JSON + `payload_sha256`).
  - Nested-comment / string / raw-string / interpolated-string (`interp_stack`) / char-literal-aware
    Lean lexer (zero naive regex stripping).
  - Live isolated private `0700` `/tmp` Lean 4.36.0 `lake build` + `lake env lean VerifyAxioms.lean`
    + full-environment `Lean.collectAxioms` (`0` forbidden across 100% of `PhysicsPack*` constants)
    + live kernel milestone type-signature pinning with guaranteed `finally` cleanup.
  - 22 domain-valid R5 negative/tamper controls hitting real validators with named failure codes.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import re
import secrets
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
from typing import Any

PACKAGE_NAME = "PhysicsPack"
PACK_ID = "pure-init-physics-pack"
SCHEMA_ID = "pure_init_physics_pack_verdict.v1"
EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
EXPECTED_LIB_NAME = "PhysicsPack"

PERMITTED_AXIOMS = frozenset({"propext", "Quot.sound"})
FORBIDDEN_AXIOMS = frozenset(
    {
        "Classical.choice",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.ofReduceNat",
        "Lean.trustCompiler",
    }
)

MAX_READ_BYTES = 16 * 1024 * 1024
MAX_INT_DIGITS = 4096
LEAN_SUBPROCESS_TIMEOUT_S = 180

LEAN_MODULES = (
    "PhysicsPack/RatQ.lean",
    "PhysicsPack/TangentAlgebra.lean",
    "PhysicsPack/Bogomolny.lean",
    "PhysicsPack/LogBounds.lean",
    "PhysicsPack/CycleRate.lean",
)

LEAN_LIBRARY_FILES = ("PhysicsPack.lean",) + LEAN_MODULES

LEAN_PACKAGE_FILES = (
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "PhysicsPack.lean",
    "VerifyAxioms.lean",
) + LEAN_MODULES

# Closed allowlist of constructive PreRat/RatQ arithmetic, order, and decidability instances.
# Any `instance` outside PhysicsPack/RatQ.lean, or any anonymous/unlisted `instance` in RatQ.lean,
# is rejected fail-closed by scan_lean_source.
RATQ_ALLOWED_INSTANCES = frozenset(
    {
        "instDecidableEqv",
        "instDecidableLe",
        "instDecidableLt",
        "instAdd",
        "instNeg",
        "instSub",
        "instMul",
        "instDiv",
        "instHPowNat",
        "instOfNat",
        "instLE",
        "instLT",
        "instDecidableEq",
        "instDecidableLE",
        "instDecidableLT",
        "instTransLeLe",
        "instTransLeLt",
        "instTransLtLe",
        "instTransLtLt",
    }
)

REQUIRED_MILESTONE_DECLS: dict[str, tuple[str, ...]] = {
    "TangentAlgebra": (
        "PhysicsPack.TangentAlgebra.comm_self",
        "PhysicsPack.TangentAlgebra.comm_antisymm",
        "PhysicsPack.TangentAlgebra.comm_leibniz",
        "PhysicsPack.TangentAlgebra.jacobi_identity",
        "PhysicsPack.TangentAlgebra.star_comm",
        "PhysicsPack.TangentAlgebra.tangent_diag_zero",
        "PhysicsPack.TangentAlgebra.tangent_comp_diag_zero",
        "PhysicsPack.TangentAlgebra.tangent_offdiag_decomp",
        "PhysicsPack.TangentAlgebra.kato_generator_comm",
        "PhysicsPack.TangentAlgebra.kato_generator_offdiag",
        "PhysicsPack.TangentAlgebra.kato_generator_unique",
        "PhysicsPack.TangentAlgebra.kato_generator_skew_adjoint",
        "PhysicsPack.TangentAlgebra.reduced_resolvent_unique",
        "PhysicsPack.TangentAlgebra.kato_adiabatic_sylvester",
        "PhysicsPack.TangentAlgebra.kato_adiabatic_generator_eq",
        "PhysicsPack.TangentAlgebra.mat_jacobi_identity",
        "PhysicsPack.TangentAlgebra.mat_kato_generator_comm",
        "PhysicsPack.TangentAlgebra.matTrace_mul_comm",
        "PhysicsPack.TangentAlgebra.matTrace_comm_zero",
        "PhysicsPack.TangentAlgebra.matTrace_orth_invariance",
        "PhysicsPack.TangentAlgebra.proj_n1_trivial",
        "PhysicsPack.TangentAlgebra.witness_n2_kato_nondegenerate",
        "PhysicsPack.TangentAlgebra.witness_n3_lie_noncommuting",
    ),
    "Bogomolny": (
        "PhysicsPack.Bogomolny.bogomolny_splitting_pointwise",
        "PhysicsPack.Bogomolny.bogomolny_splitting_lattice",
        "PhysicsPack.Bogomolny.bogomolny_energy_ge_charge",
        "PhysicsPack.Bogomolny.bogomolny_energy_ge_neg_charge",
        "PhysicsPack.Bogomolny.bogomolny_energy_ge_abs_charge",
        "PhysicsPack.Bogomolny.bogomolny_saturation_iff_self_dual",
        "PhysicsPack.Bogomolny.bogomolny_saturation_iff_anti_self_dual",
        "PhysicsPack.Bogomolny.bogomolny_saturation_iff_abs",
        "PhysicsPack.Bogomolny.chain_topological_charge_telescopes",
        "PhysicsPack.Bogomolny.chain_bogomolny_bound",
        "PhysicsPack.Bogomolny.chain_bps_self_dual_iff",
        "PhysicsPack.Bogomolny.bpsSoliton_saturates",
        "PhysicsPack.Bogomolny.witness_chain3_bps_soliton",
        "PhysicsPack.Bogomolny.covariant_curl_identity",
        "PhysicsPack.Bogomolny.abelian_higgs_bogomolny_identity",
        "PhysicsPack.Bogomolny.poly2DerivRing",
        "PhysicsPack.Bogomolny.witness_abelian_higgs_nontrivial",
    ),
    "LogBounds": (
        "PhysicsPack.LogBounds.weighted_cauchy_schwarz",
        "PhysicsPack.LogBounds.logLower1_le_logUpper1",
        "PhysicsPack.LogBounds.logLower1_eq_logUpper1_iff",
        "PhysicsPack.LogBounds.pade11_antisymm",
        "PhysicsPack.LogBounds.logLower1_le_pade11",
        "PhysicsPack.LogBounds.pade11_le_logUpper1",
        "PhysicsPack.LogBounds.pade11_satisfies_bracket",
        "PhysicsPack.LogBounds.flux_log_ge_quad",
        "PhysicsPack.LogBounds.atanhArg_bounds",
        "PhysicsPack.LogBounds.atanhSeriesLower_zero",
        "PhysicsPack.LogBounds.atanhSeriesLower_mono",
        "PhysicsPack.LogBounds.atanhSeries_lower_le_upper",
        "PhysicsPack.LogBounds.atanhSeriesUpper_antitone",
        "PhysicsPack.LogBounds.pinsker_cubic_positivity",
        "PhysicsPack.LogBounds.gibbs_ineq_from_tangent",
        "PhysicsPack.LogBounds.pinsker_algebraic_bound",
        "PhysicsPack.LogBounds.canonicalLogModel",
        "PhysicsPack.LogBounds.logModel_lower_of_secant",
        "PhysicsPack.LogBounds.logModel_upper_of_secant",
        "PhysicsPack.LogBounds.logModel_atanh_enclosure",
        "PhysicsPack.LogBounds.logModel_pade11_le",
        "PhysicsPack.LogBounds.logModel_le_pade11",
        "PhysicsPack.LogBounds.logModel_flux_log_ge_quad",
        "PhysicsPack.LogBounds.logModel_pinsker_pointwise",
        "PhysicsPack.LogBounds.logModel_pinsker_kl_pointwise",
        "PhysicsPack.LogBounds.gibbs_ineq_logModel",
        "PhysicsPack.LogBounds.pinsker_kl_bound_and_strict_gibbs",
        "PhysicsPack.LogBounds.jeffreys_pinsker_bound",
        "PhysicsPack.LogBounds.logModel_log3_and_log9_factorization",
        "PhysicsPack.LogBounds.cert_log2_rational_bracket",
        "PhysicsPack.LogBounds.cert_log3_and_log9_rational_bracket",
        "PhysicsPack.LogBounds.cert_bernoulli_pinsker_witness",
    ),
    "CycleRate": (
        "PhysicsPack.CycleRate.continuous_time_quadratic_tur",
        "PhysicsPack.CycleRate.continuous_time_log_tur",
        "PhysicsPack.CycleRate.ring_uniform_isStationary",
        "PhysicsPack.CycleRate.ring_stationary_unique",
        "PhysicsPack.CycleRate.ring_tur_exact_saturation",
        "PhysicsPack.CycleRate.telescoping_potential_sum",
        "PhysicsPack.CycleRate.closed_cycle_potential_invariance",
        "PhysicsPack.CycleRate.kolmogorov_cycle_criterion",
        "PhysicsPack.CycleRate.kolmogorov_cycle_criterion_iff",
        "PhysicsPack.CycleRate.ring_schnakenberg_balance_iff",
        "PhysicsPack.CycleRate.discrete_step_corrected_tur",
        "PhysicsPack.CycleRate.discrete_time_factor2_tur_obstruction",
        "PhysicsPack.CycleRate.witness_n3_ring_tur_calibration",
    ),
}

# Non-theorem constructive witness definitions in REQUIRED_MILESTONE_DECLS (all others must be thmInfo).
MILESTONE_DEF_DECLS = frozenset(
    {
        "PhysicsPack.Bogomolny.poly2DerivRing",
        "PhysicsPack.LogBounds.canonicalLogModel",
    }
)

# Pinned Lean 4.36.0 kernel type specifications verified live via `example : <type> := @<decl>`.
# Any weakening of statements, hidden hypotheses, or signature drift causes kernel rejection.
MILESTONE_TYPE_SPECS: tuple[tuple[str, str], ...] = (
    (
        "PhysicsPack.TangentAlgebra.jacobi_identity",
        "∀ {α : Type} (R : PhysicsPack.AssocRing α) (a b c : α), "
        "R.add (R.add (PhysicsPack.TangentAlgebra.comm R a (PhysicsPack.TangentAlgebra.comm R b c)) "
        "(PhysicsPack.TangentAlgebra.comm R b (PhysicsPack.TangentAlgebra.comm R c a))) "
        "(PhysicsPack.TangentAlgebra.comm R c (PhysicsPack.TangentAlgebra.comm R a b)) = R.zero",
    ),
    (
        "PhysicsPack.TangentAlgebra.kato_generator_comm",
        "∀ {α : Type} (R : PhysicsPack.AssocRing α) {P D : α}, "
        "PhysicsPack.TangentAlgebra.IsProj R P → PhysicsPack.TangentAlgebra.IsTangent R P D → "
        "PhysicsPack.TangentAlgebra.comm R (PhysicsPack.TangentAlgebra.comm R D P) P = D",
    ),
    (
        "PhysicsPack.TangentAlgebra.kato_adiabatic_sylvester",
        "∀ {α : Type} (R : PhysicsPack.AssocRing α) {H E P Res D : α}, "
        "PhysicsPack.TangentAlgebra.IsReducedResolvent R H E P Res → "
        "PhysicsPack.TangentAlgebra.IsTangent R P D → "
        "PhysicsPack.TangentAlgebra.comm R H "
        "(PhysicsPack.TangentAlgebra.rsub R (R.mul (R.mul Res D) P) (R.mul (R.mul P D) Res)) = D",
    ),
    (
        "PhysicsPack.TangentAlgebra.matTrace_orth_invariance",
        "∀ {n : Nat} {Q A : PhysicsPack.TangentAlgebra.Mat n}, "
        "PhysicsPack.TangentAlgebra.matMul Q (PhysicsPack.TangentAlgebra.matTranspose Q) = "
        "PhysicsPack.TangentAlgebra.matOne n → "
        "PhysicsPack.TangentAlgebra.matTrace (PhysicsPack.TangentAlgebra.matMul "
        "(PhysicsPack.TangentAlgebra.matTranspose Q) (PhysicsPack.TangentAlgebra.matMul A Q)) = "
        "PhysicsPack.TangentAlgebra.matTrace A",
    ),
    (
        "PhysicsPack.TangentAlgebra.proj_n1_trivial",
        "∀ (P : PhysicsPack.TangentAlgebra.Mat 1), PhysicsPack.TangentAlgebra.matMul P P = P → "
        "(P = PhysicsPack.TangentAlgebra.matZero 1 ∨ P = PhysicsPack.TangentAlgebra.matOne 1) ∧ "
        "∀ (D : PhysicsPack.TangentAlgebra.Mat 1), "
        "PhysicsPack.TangentAlgebra.IsTangent (PhysicsPack.TangentAlgebra.matStarAssocRing 1).toAssocRing P D → "
        "D = PhysicsPack.TangentAlgebra.matZero 1",
    ),
    (
        "PhysicsPack.Bogomolny.bpsSoliton_saturates",
        "∀ (n : Nat) (φ0 : PhysicsPack.RatQ), "
        "PhysicsPack.Bogomolny.chainEnergy (PhysicsPack.Bogomolny.bpsSoliton n φ0) = "
        "PhysicsPack.Bogomolny.bpsSoliton n φ0 (Fin.last n) * PhysicsPack.Bogomolny.bpsSoliton n φ0 (Fin.last n) - "
        "PhysicsPack.Bogomolny.bpsSoliton n φ0 ⟨0, Nat.zero_lt_succ n⟩ * "
        "PhysicsPack.Bogomolny.bpsSoliton n φ0 ⟨0, Nat.zero_lt_succ n⟩",
    ),
    (
        "PhysicsPack.Bogomolny.abelian_higgs_bogomolny_identity",
        "∀ {R : Type} (C : PhysicsPack.Bogomolny.CommDerivRing R) "
        "(s : PhysicsPack.Bogomolny.BSign) (F : PhysicsPack.Bogomolny.HiggsConfig R), "
        "PhysicsPack.Bogomolny.higgsDensity4 C F = "
        "C.add (PhysicsPack.Bogomolny.bogomolnySquares4 C s F) "
        "(C.add (PhysicsPack.Bogomolny.cfour C (PhysicsPack.Bogomolny.csign C s (PhysicsPack.Bogomolny.magField C F))) "
        "(PhysicsPack.Bogomolny.cfour C (PhysicsPack.Bogomolny.csign C s (PhysicsPack.Bogomolny.curlCurrent C F))))",
    ),
    (
        "PhysicsPack.Bogomolny.poly2DerivRing",
        "PhysicsPack.Bogomolny.CommDerivRing PhysicsPack.Bogomolny.Poly2D",
    ),
    (
        "PhysicsPack.Bogomolny.witness_abelian_higgs_nontrivial",
        "let F : PhysicsPack.Bogomolny.HiggsConfig PhysicsPack.Bogomolny.Poly2D := "
        "⟨PhysicsPack.Bogomolny.poly2XY, PhysicsPack.Bogomolny.poly2X, PhysicsPack.Bogomolny.poly2Y, "
        "PhysicsPack.Bogomolny.poly2Add PhysicsPack.Bogomolny.poly2X PhysicsPack.Bogomolny.poly2X⟩; "
        "PhysicsPack.Bogomolny.poly2DerivRing.dx (PhysicsPack.Bogomolny.poly2DerivRing.dy F.phi1) = "
        "PhysicsPack.Bogomolny.poly2DerivRing.dy (PhysicsPack.Bogomolny.poly2DerivRing.dx F.phi1) ∧ "
        "PhysicsPack.Bogomolny.poly2DerivRing.dx (PhysicsPack.Bogomolny.poly2DerivRing.dy F.phi1) ≠ "
        "PhysicsPack.Bogomolny.poly2DerivRing.zero ∧ "
        "PhysicsPack.Bogomolny.magField PhysicsPack.Bogomolny.poly2DerivRing F ≠ "
        "PhysicsPack.Bogomolny.poly2DerivRing.zero ∧ "
        "PhysicsPack.Bogomolny.covD1Re PhysicsPack.Bogomolny.poly2DerivRing F ≠ "
        "PhysicsPack.Bogomolny.poly2DerivRing.zero ∧ "
        "PhysicsPack.Bogomolny.covD1Im PhysicsPack.Bogomolny.poly2DerivRing F ≠ "
        "PhysicsPack.Bogomolny.poly2DerivRing.zero ∧ "
        "PhysicsPack.Bogomolny.covD2Re PhysicsPack.Bogomolny.poly2DerivRing F ≠ "
        "PhysicsPack.Bogomolny.poly2DerivRing.zero ∧ "
        "PhysicsPack.Bogomolny.covD2Im PhysicsPack.Bogomolny.poly2DerivRing F ≠ "
        "PhysicsPack.Bogomolny.poly2DerivRing.zero ∧ "
        "PhysicsPack.Bogomolny.csub PhysicsPack.Bogomolny.poly2DerivRing PhysicsPack.Bogomolny.poly2DerivRing.one "
        "(PhysicsPack.Bogomolny.phiNormSq PhysicsPack.Bogomolny.poly2DerivRing F) ≠ "
        "PhysicsPack.Bogomolny.poly2DerivRing.zero ∧ "
        "PhysicsPack.Bogomolny.curlCurrent PhysicsPack.Bogomolny.poly2DerivRing F ≠ "
        "PhysicsPack.Bogomolny.poly2DerivRing.zero ∧ "
        "PhysicsPack.Bogomolny.higgsDensity4 PhysicsPack.Bogomolny.poly2DerivRing F = "
        "PhysicsPack.Bogomolny.poly2DerivRing.add "
        "(PhysicsPack.Bogomolny.bogomolnySquares4 PhysicsPack.Bogomolny.poly2DerivRing .pos F) "
        "(PhysicsPack.Bogomolny.poly2DerivRing.add "
        "(PhysicsPack.Bogomolny.cfour PhysicsPack.Bogomolny.poly2DerivRing "
        "(PhysicsPack.Bogomolny.csign PhysicsPack.Bogomolny.poly2DerivRing .pos "
        "(PhysicsPack.Bogomolny.magField PhysicsPack.Bogomolny.poly2DerivRing F))) "
        "(PhysicsPack.Bogomolny.cfour PhysicsPack.Bogomolny.poly2DerivRing "
        "(PhysicsPack.Bogomolny.csign PhysicsPack.Bogomolny.poly2DerivRing .pos "
        "(PhysicsPack.Bogomolny.curlCurrent PhysicsPack.Bogomolny.poly2DerivRing F)))) ∧ "
        "PhysicsPack.Bogomolny.higgsDensity4 PhysicsPack.Bogomolny.poly2DerivRing F = "
        "PhysicsPack.Bogomolny.poly2DerivRing.add "
        "(PhysicsPack.Bogomolny.bogomolnySquares4 PhysicsPack.Bogomolny.poly2DerivRing .neg F) "
        "(PhysicsPack.Bogomolny.poly2DerivRing.add "
        "(PhysicsPack.Bogomolny.cfour PhysicsPack.Bogomolny.poly2DerivRing "
        "(PhysicsPack.Bogomolny.csign PhysicsPack.Bogomolny.poly2DerivRing .neg "
        "(PhysicsPack.Bogomolny.magField PhysicsPack.Bogomolny.poly2DerivRing F))) "
        "(PhysicsPack.Bogomolny.cfour PhysicsPack.Bogomolny.poly2DerivRing "
        "(PhysicsPack.Bogomolny.csign PhysicsPack.Bogomolny.poly2DerivRing .neg "
        "(PhysicsPack.Bogomolny.curlCurrent PhysicsPack.Bogomolny.poly2DerivRing F))))",
    ),
    (
        "PhysicsPack.LogBounds.canonicalLogModel",
        "PhysicsPack.LogBounds.LogModel",
    ),
    (
        "PhysicsPack.LogBounds.logModel_atanh_enclosure",
        "∀ (L : PhysicsPack.LogBounds.LogModel) {x : PhysicsPack.RatQ}, 1 ≤ x → ∀ (k : Nat), "
        "L.le (L.ofRat (PhysicsPack.LogBounds.atanhSeriesLower (PhysicsPack.LogBounds.atanhArg x) k)) (L.log x) ∧ "
        "L.le (L.log x) (L.ofRat (PhysicsPack.LogBounds.atanhSeriesUpper (PhysicsPack.LogBounds.atanhArg x) k))",
    ),
    (
        "PhysicsPack.LogBounds.logModel_pinsker_kl_pointwise",
        "∀ (L : PhysicsPack.LogBounds.LogModel) {p q : PhysicsPack.RatQ}, 0 < p → 0 < q → "
        "L.le (L.ofRat (PhysicsPack.LogBounds.pinskerKernel p q)) "
        "(L.sub (L.smul p (L.log (p / q))) (L.ofRat (p - q)))",
    ),
    (
        "PhysicsPack.LogBounds.gibbs_ineq_logModel",
        "∀ (L : PhysicsPack.LogBounds.LogModel) {n : Nat} {p q : Fin n → PhysicsPack.RatQ}, "
        "PhysicsPack.LogBounds.IsPosProb p → PhysicsPack.LogBounds.IsPosProb q → "
        "L.le L.zero (PhysicsPack.LogBounds.klDiv L p q)",
    ),
    (
        "PhysicsPack.LogBounds.pinsker_kl_bound_and_strict_gibbs",
        "∀ (L : PhysicsPack.LogBounds.LogModel) {n : Nat} {p q : Fin n → PhysicsPack.RatQ}, "
        "PhysicsPack.LogBounds.IsPosProb p → PhysicsPack.LogBounds.IsPosProb q → "
        "L.le (L.ofRat (PhysicsPack.LogBounds.l1Dist p q * PhysicsPack.LogBounds.l1Dist p q / 2)) "
        "(PhysicsPack.LogBounds.klDiv L p q) ∧ "
        "(PhysicsPack.LogBounds.klDiv L p q = L.zero → ∀ i : Fin n, p i = q i)",
    ),
    (
        "PhysicsPack.LogBounds.jeffreys_pinsker_bound",
        "∀ (L : PhysicsPack.LogBounds.LogModel) {n : Nat} {p q : Fin n → PhysicsPack.RatQ}, "
        "PhysicsPack.LogBounds.IsPosProb p → PhysicsPack.LogBounds.IsPosProb q → "
        "PhysicsPack.LogBounds.l1Dist p q * PhysicsPack.LogBounds.l1Dist p q ≤ "
        "PhysicsPack.RatQ.finSum (fun i => PhysicsPack.LogBounds.jeffreysKernel (p i) (q i)) ∧ "
        "L.le (L.ofRat (PhysicsPack.RatQ.finSum (fun i => PhysicsPack.LogBounds.jeffreysKernel (p i) (q i)))) "
        "(PhysicsPack.LogBounds.jeffreysDiv L p q)",
    ),
    (
        "PhysicsPack.LogBounds.logModel_log3_and_log9_factorization",
        "∀ (L : PhysicsPack.LogBounds.LogModel), "
        "L.le (L.ofRat (PhysicsPack.RatQ.mkFrac 11 12 (by decide))) (L.log 3) ∧ "
        "L.le (L.log 3) (L.ofRat (PhysicsPack.RatQ.mkFrac 4 3 (by decide))) ∧ "
        "L.le (L.ofRat (PhysicsPack.RatQ.mkFrac 11 6 (by decide))) (L.log 9) ∧ "
        "L.le (L.log 9) (L.ofRat (PhysicsPack.RatQ.mkFrac 8 3 (by decide)))",
    ),
    (
        "PhysicsPack.LogBounds.cert_log2_rational_bracket",
        "∀ (L : PhysicsPack.LogBounds.LogModel), "
        "PhysicsPack.LogBounds.atanhSeriesLower (PhysicsPack.LogBounds.atanhArg 2) 2 = "
        "PhysicsPack.RatQ.mkFrac 842 1215 (by decide) ∧ "
        "PhysicsPack.LogBounds.atanhSeriesUpper (PhysicsPack.LogBounds.atanhArg 2) 2 = "
        "PhysicsPack.RatQ.mkFrac 23581 34020 (by decide) ∧ "
        "PhysicsPack.LogBounds.atanhSeriesUpper (PhysicsPack.LogBounds.atanhArg 2) 2 - "
        "PhysicsPack.LogBounds.atanhSeriesLower (PhysicsPack.LogBounds.atanhArg 2) 2 = "
        "PhysicsPack.RatQ.mkFrac 1 6804 (by decide) ∧ "
        "L.le (L.ofRat (PhysicsPack.RatQ.mkFrac 842 1215 (by decide))) (L.log 2) ∧ "
        "L.le (L.log 2) (L.ofRat (PhysicsPack.RatQ.mkFrac 23581 34020 (by decide))) ∧ "
        "L.le (L.ofRat (PhysicsPack.RatQ.mkFrac 99 160 (by decide))) (L.log 2) ∧ "
        "L.le (L.log 2) (L.ofRat (PhysicsPack.RatQ.mkFrac 39 50 (by decide)))",
    ),
    (
        "PhysicsPack.LogBounds.cert_bernoulli_pinsker_witness",
        "∀ (L : PhysicsPack.LogBounds.LogModel), "
        "PhysicsPack.LogBounds.IsPosProb PhysicsPack.LogBounds.bernP ∧ "
        "PhysicsPack.LogBounds.IsPosProb PhysicsPack.LogBounds.bernQ ∧ "
        "PhysicsPack.LogBounds.l1Dist PhysicsPack.LogBounds.bernP PhysicsPack.LogBounds.bernQ * "
        "PhysicsPack.LogBounds.l1Dist PhysicsPack.LogBounds.bernP PhysicsPack.LogBounds.bernQ / 2 = "
        "PhysicsPack.RatQ.mkFrac 1 8 (by decide) ∧ "
        "PhysicsPack.RatQ.finSum (fun i => PhysicsPack.LogBounds.pinskerKernel "
        "(PhysicsPack.LogBounds.bernP i) (PhysicsPack.LogBounds.bernQ i)) = "
        "PhysicsPack.RatQ.mkFrac 9 70 (by decide) ∧ "
        "PhysicsPack.RatQ.mkFrac 1 8 (by decide) < PhysicsPack.RatQ.mkFrac 9 70 (by decide) ∧ "
        "L.le (L.ofRat (PhysicsPack.RatQ.mkFrac 9 70 (by decide))) "
        "(PhysicsPack.LogBounds.klDiv L PhysicsPack.LogBounds.bernP PhysicsPack.LogBounds.bernQ) ∧ "
        "L.lt (L.ofRat (PhysicsPack.RatQ.mkFrac 1 8 (by decide))) "
        "(PhysicsPack.LogBounds.klDiv L PhysicsPack.LogBounds.bernP PhysicsPack.LogBounds.bernQ)",
    ),
    (
        "PhysicsPack.CycleRate.continuous_time_log_tur",
        "∀ (L : PhysicsPack.LogBounds.LogModel) {m : Nat} {d u v : Fin m → PhysicsPack.RatQ}, "
        "(∀ e : Fin m, 0 < u e) → (∀ e : Fin m, 0 < v e) → "
        "2 * (PhysicsPack.CycleRate.meanCurrent d u v * PhysicsPack.CycleRate.meanCurrent d u v) ≤ "
        "PhysicsPack.CycleRate.shortTimeVar d u v * PhysicsPack.CycleRate.sigmaQuad u v ∧ "
        "L.le (L.ofRat (PhysicsPack.CycleRate.shortTimeVar d u v * PhysicsPack.CycleRate.sigmaQuad u v)) "
        "(L.smul (PhysicsPack.CycleRate.shortTimeVar d u v) (PhysicsPack.CycleRate.sigmaLog L u v)) ∧ "
        "L.le (L.ofRat (2 * (PhysicsPack.CycleRate.meanCurrent d u v * PhysicsPack.CycleRate.meanCurrent d u v))) "
        "(L.smul (PhysicsPack.CycleRate.shortTimeVar d u v) (PhysicsPack.CycleRate.sigmaLog L u v))",
    ),
    (
        "PhysicsPack.CycleRate.ring_stationary_unique",
        "∀ {n : Nat} (hn : 2 ≤ n) {kPlus kMinus : PhysicsPack.RatQ}, 0 < kPlus → 0 < kMinus → "
        "∀ {π : Fin n → PhysicsPack.RatQ}, "
        "PhysicsPack.CycleRate.IsRingStationary (by omega : 0 < n) kPlus kMinus π → "
        "π = PhysicsPack.CycleRate.uniformDist n",
    ),
    (
        "PhysicsPack.CycleRate.kolmogorov_cycle_criterion_iff",
        "∀ {n : Nat}, 0 < n → ∀ {w : Fin n → Fin n → PhysicsPack.RatQ}, "
        "(∀ i j : Fin n, 0 < w i j) → "
        "((∃ π : Fin n → PhysicsPack.RatQ, PhysicsPack.CycleRate.SatisfiesDetailedBalance w π) ↔ "
        "(∀ (γ : Nat → Fin n) (m : Nat), γ m = γ 0 → "
        "PhysicsPack.CycleRate.cycleProdFwd w γ m = PhysicsPack.CycleRate.cycleProdBwd w γ m))",
    ),
    (
        "PhysicsPack.CycleRate.discrete_time_factor2_tur_obstruction",
        "∀ (L : PhysicsPack.LogBounds.LogModel), "
        "let pPlus := PhysicsPack.RatQ.mkFrac 9 10 (by decide); "
        "let pMinus := PhysicsPack.RatQ.mkFrac 1 10 (by decide); "
        "let mu := pPlus - pMinus; "
        "let varDT := 4 * pPlus * pMinus; "
        "pPlus + pMinus = 1 ∧ "
        "mu = PhysicsPack.RatQ.mkFrac 4 5 (by decide) ∧ "
        "varDT = PhysicsPack.RatQ.mkFrac 9 25 (by decide) ∧ "
        "L.lt L.zero (PhysicsPack.CycleRate.sigmaDT L pPlus pMinus) ∧ "
        "L.le (L.smul varDT (PhysicsPack.CycleRate.sigmaDT L pPlus pMinus)) "
        "(L.ofRat (PhysicsPack.RatQ.mkFrac 96 125 (by decide))) ∧ "
        "L.lt (L.smul varDT (PhysicsPack.CycleRate.sigmaDT L pPlus pMinus)) "
        "(L.ofRat (2 * (mu * mu)))",
    ),
)

FORBIDDEN_LEAN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"(?<!\.)\baxiom\b")),
    ("unsafe", re.compile(r"(?<!\.)\bunsafe\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
    ("Classical", re.compile(r"\bClassical\b")),
    ("Decidable_em", re.compile(r"\bDecidable\.em\b")),
    ("noncomputable", re.compile(r"\bnoncomputable\b")),
    ("ofReduceBool", re.compile(r"\b(?:Lean\.)?ofReduceBool\b")),
    ("ofReduceNat", re.compile(r"\b(?:Lean\.)?ofReduceNat\b")),
    ("trustCompiler", re.compile(r"\b(?:Lean\.)?trustCompiler\b")),
    ("bv_decide", re.compile(r"\bbv_(?:decide|check)\b|\bBVDecide\b")),
    ("decide_config", re.compile(r"\bdecide\s*\(\s*config\b|\bdecide\s*\+\s*native\b")),
    ("set_option", re.compile(r"(?m)^\s*set_option\b|\bleanOptions\b")),
    ("variable", re.compile(r"(?m)^\s*(?:private\s+|protected\s+|local\s+|scoped\s+)?variable\b")),
    ("include", re.compile(r"(?m)^\s*(?:local\s+|scoped\s+)?include\b")),
    ("export", re.compile(r"(?m)^\s*(?:local\s+|scoped\s+)?export\b")),
    ("open", re.compile(r"(?m)^\s*(?:local\s+|scoped\s+)?open\b|\bopen\b[^\n]*\bin\b")),
    ("mutual", re.compile(r"(?m)^\s*mutual\b")),
    ("class", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?class\b")),
    ("opaque", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?opaque\b")),
    ("partial", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?partial\b")),
    ("macro", re.compile(r"(?m)^\s*(?:local\s+|scoped\s+)?macro(?:_rules)?\b")),
    ("elab", re.compile(r"(?m)^\s*(?:local\s+|scoped\s+)?elab(?:_rules)?\b")),
    ("syntax", re.compile(r"(?m)^\s*(?:local\s+|scoped\s+)?syntax\b")),
    ("attribute", re.compile(r"(?m)^\s*attribute\b|@\[")),
    ("run_cmd", re.compile(r"(?m)^\s*(?:run_cmd|run_elab|#eval|#reduce)\b|\baddDecl\b")),
    ("grind", re.compile(r"\b(?:grind|Grind)\b")),
    ("dbg_escape", re.compile(r"\b(?:panic!|unreachable!|dbg_trace)\b")),
)

# Non-self-matching leak needles for repository hygiene
LEAK_NEEDLES = (
    ("/ho" + "me/", "unix_home_path"),
    ("/Us" + "ers/", "macos_home_path"),
)

FORBIDDEN_EXTS = frozenset({".pyc", ".pyo", ".npy", ".npz", ".pkl", ".pt", ".pth", ".so", ".o", ".olean"})


class VerificationError(RuntimeError):
    """Fail-closed verification exception carrying a structured error code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


# ---------------------------------------------------------------------------
# Safe O_NOFOLLOW Filesystem Primitives (Segment-by-Segment Ancestor Walk)
# ---------------------------------------------------------------------------


def _require_nofollow_flags() -> tuple[int, int, int, int]:
    """Fail-closed requirement for POSIX O_NOFOLLOW/O_DIRECTORY/O_NONBLOCK/O_CLOEXEC."""
    for name in ("O_NOFOLLOW", "O_DIRECTORY", "O_NONBLOCK", "O_CLOEXEC"):
        if not hasattr(os, name):
            raise VerificationError("MISSING_POSIX_FLAG", f"Platform lacks os.{name}")
    return (os.O_NOFOLLOW, os.O_DIRECTORY, os.O_NONBLOCK, os.O_CLOEXEC)


def _open_dir_chain_nofollow(dir_path: Path) -> int:
    """Open an absolute directory by walking every segment from `/` with O_DIRECTORY|O_NOFOLLOW."""
    o_nofollow, o_directory, _, o_cloexec = _require_nofollow_flags()
    if not dir_path.is_absolute():
        raise VerificationError("NON_ABSOLUTE_PATH", f"Expected absolute path: {dir_path}")
    for part in dir_path.parts:
        if part == "..":
            raise VerificationError("TRAVERSAL_REJECTED", f"Parent segment '..' rejected: {dir_path}")

    dfd = os.open("/", os.O_RDONLY | o_directory | o_cloexec)
    try:
        for seg in dir_path.parts[1:]:
            if not seg or seg == ".":
                continue
            try:
                nxt = os.open(seg, os.O_RDONLY | o_directory | o_nofollow | o_cloexec, dir_fd=dfd)
            except OSError as exc:
                raise VerificationError(
                    "SYMLINK_REJECTED",
                    f"Refused directory segment {seg!r} in {dir_path}: {exc}",
                ) from exc
            os.close(dfd)
            dfd = nxt
            st = os.fstat(dfd)
            if not stat.S_ISDIR(st.st_mode):
                raise VerificationError("NOT_A_DIRECTORY", f"Segment {seg!r} is not a directory")
        return dfd
    except Exception:
        os.close(dfd)
        raise


def _read_bytes_nofollow(path: Path, max_bytes: int = MAX_READ_BYTES) -> bytes:
    """Read a regular file safely via ancestor O_DIRECTORY|O_NOFOLLOW walk + fstat(S_ISREG)."""
    o_nofollow, _, o_nonblock, o_cloexec = _require_nofollow_flags()
    if not path.is_absolute():
        raise VerificationError("NON_ABSOLUTE_PATH", f"Expected absolute path: {path}")
    leaf = path.name
    if not leaf or leaf in (".", ".."):
        raise VerificationError("INVALID_LEAF", f"Invalid file name: {path}")

    dfd = _open_dir_chain_nofollow(path.parent)
    fd = -1
    try:
        try:
            fd = os.open(leaf, os.O_RDONLY | o_nofollow | o_nonblock | o_cloexec, dir_fd=dfd)
        except OSError as exc:
            raise VerificationError(
                "SYMLINK_REJECTED", f"Refused opening {path} with O_NOFOLLOW: {exc}"
            ) from exc
        st_pre = os.fstat(fd)
        if not stat.S_ISREG(st_pre.st_mode):
            raise VerificationError("NON_REGULAR_FILE", f"Not a regular file: {path}")
        if st_pre.st_size > max_bytes:
            raise VerificationError(
                "FILE_TOO_LARGE", f"File {path} exceeds {max_bytes} bytes ({st_pre.st_size})"
            )
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                raise VerificationError("FILE_TOO_LARGE", f"Read overflow on {path}")
            chunks.append(chunk)
        st_post = os.fstat(fd)
        if not stat.S_ISREG(st_post.st_mode) or st_post.st_ino != st_pre.st_ino or total != st_post.st_size:
            raise VerificationError("TOCTOU_MISMATCH", f"File changed during read: {path}")
        return b"".join(chunks)
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dfd)


def _decode_utf8_lf(raw: bytes, label: str) -> str:
    """Decode UTF-8 LF-only bytes in memory (rejecting CR/CRLF and invalid UTF-8)."""
    if b"\r" in raw:
        raise VerificationError("CRLF_REJECTED", f"CR byte found in {label}")
    try:
        return raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise VerificationError("UTF8_ERROR", f"Invalid UTF-8 in {label}: {exc}") from exc


def _read_text_lf_nofollow(path: Path, max_bytes: int = MAX_READ_BYTES) -> str:
    """Read UTF-8 LF-only text file safely (rejecting CR/CRLF and invalid UTF-8)."""
    raw = _read_bytes_nofollow(path, max_bytes=max_bytes)
    return _decode_utf8_lf(raw, str(path))


def _validated_pack_root(script_file: str) -> Path:
    """Validate script path & every ancestor directory with O_NOFOLLOW without Path.resolve()."""
    raw_script = Path(os.path.abspath(script_file))
    if not raw_script.is_absolute():
        raise VerificationError("NON_ABSOLUTE_PATH", f"Script path not absolute: {raw_script}")
    leaf = raw_script.name
    if not leaf or leaf in (".", ".."):
        raise VerificationError("INVALID_LEAF", f"Invalid script name: {raw_script}")
    o_nofollow, _, o_nonblock, o_cloexec = _require_nofollow_flags()
    dfd = _open_dir_chain_nofollow(raw_script.parent)
    fd = -1
    try:
        try:
            fd = os.open(leaf, os.O_RDONLY | o_nofollow | o_nonblock | o_cloexec, dir_fd=dfd)
        except OSError as exc:
            raise VerificationError(
                "SYMLINK_REJECTED", f"Refused script path {raw_script} with O_NOFOLLOW: {exc}"
            ) from exc
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise VerificationError("NON_REGULAR_FILE", f"Script is not regular: {raw_script}")
    finally:
        if fd >= 0:
            os.close(fd)
        os.close(dfd)
    return raw_script.parent


def _atomic_write_text_nofollow(path: Path, content: str) -> None:
    """Atomically write UTF-8 LF-only text using O_CREAT|O_EXCL|O_NOFOLLOW + os.replace."""
    o_nofollow, _, _, o_cloexec = _require_nofollow_flags()
    if "\r" in content:
        raise VerificationError("CRLF_REJECTED", f"Refusing to write CR byte to {path}")
    payload = content.encode("utf-8")
    leaf = path.name
    if not leaf or leaf in (".", ".."):
        raise VerificationError("INVALID_LEAF", f"Invalid target leaf: {path}")

    dfd = _open_dir_chain_nofollow(path.parent)
    tmp_name = f".{leaf}.tmp.{os.getpid()}.{secrets.token_hex(6)}"
    fd = -1
    created = False
    try:
        fd = os.open(
            tmp_name,
            os.O_WRONLY | os.O_CREAT | os.O_EXCL | o_nofollow | o_cloexec,
            0o644,
            dir_fd=dfd,
        )
        created = True
        view = memoryview(payload)
        written = 0
        while written < len(payload):
            n = os.write(fd, view[written:])
            if n <= 0:
                raise VerificationError("WRITE_SHORT", f"Short write on {path}")
            written += n
        os.fsync(fd)
        os.close(fd)
        fd = -1
        os.replace(tmp_name, leaf, src_dir_fd=dfd, dst_dir_fd=dfd)
        created = False
        os.fsync(dfd)
    finally:
        if fd >= 0:
            os.close(fd)
        if created:
            try:
                os.unlink(tmp_name, dir_fd=dfd)
            except OSError:
                pass
        os.close(dfd)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


# ---------------------------------------------------------------------------
# Strict JSON Parsing, Canonical Serialization & Exact-Type Equality
# ---------------------------------------------------------------------------


def _reject_duplicate_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, val in pairs:
        if not isinstance(key, str):
            raise VerificationError("STRICT_JSON_ERROR", f"Non-string JSON key: {key!r}")
        if key in out:
            raise VerificationError("STRICT_JSON_ERROR", f"Duplicate JSON key: {key!r}")
        out[key] = val
    return out


def _reject_non_finite_const(token: str) -> Any:
    raise VerificationError("STRICT_JSON_ERROR", f"Non-finite JSON constant rejected: {token!r}")


def _parse_int_strict(token: str) -> int:
    body = token[1:] if token.startswith("-") else token
    if not body or not body.isascii() or not body.isdigit():
        raise VerificationError("STRICT_JSON_ERROR", f"Malformed JSON integer: {token!r}")
    if len(body) > MAX_INT_DIGITS:
        raise VerificationError("STRICT_JSON_ERROR", f"Oversized JSON integer ({len(body)} digits)")
    return int(token)


def _parse_float_strict(token: str) -> float:
    if len(token) > 128:
        raise VerificationError("STRICT_JSON_ERROR", f"Oversized JSON float token: {token!r}")
    val = float(token)
    if not math.isfinite(val):
        raise VerificationError("STRICT_JSON_ERROR", f"Non-finite float overflow: {token!r}")
    if val == 0.0:
        if math.copysign(1.0, val) < 0.0:
            raise VerificationError("STRICT_JSON_ERROR", f"Negative zero float rejected: {token!r}")
        mantissa = token.lower().split("e", 1)[0]
        if any(ch in "123456789" for ch in mantissa):
            raise VerificationError("STRICT_JSON_ERROR", f"Float underflow to 0.0 rejected: {token!r}")
    return val


def parse_json_strict(text: str) -> Any:
    """Strictly parse JSON text rejecting duplicate keys, NaN/Inf, -0.0, underflow, huge ints."""
    try:
        return json.loads(
            text,
            object_pairs_hook=_reject_duplicate_keys,
            parse_constant=_reject_non_finite_const,
            parse_int=_parse_int_strict,
            parse_float=_parse_float_strict,
        )
    except VerificationError:
        raise
    except (ValueError, TypeError) as exc:
        raise VerificationError("STRICT_JSON_ERROR", f"Malformed JSON: {exc}") from exc


def load_json_strict(path: Path) -> Any:
    return parse_json_strict(_read_text_lf_nofollow(path))


def _validate_json_values(obj: Any) -> None:
    if obj is None or type(obj) is bool or type(obj) is str:
        return
    if type(obj) is int:
        return
    if type(obj) is float:
        if not math.isfinite(obj):
            raise VerificationError("STRICT_JSON_ERROR", f"Non-finite float in JSON payload: {obj!r}")
        if obj == 0.0 and math.copysign(1.0, obj) < 0.0:
            raise VerificationError("STRICT_JSON_ERROR", "Negative zero float in JSON payload")
        return
    if type(obj) is list:
        for item in obj:
            _validate_json_values(item)
        return
    if type(obj) is dict:
        for k, v in obj.items():
            if type(k) is not str:
                raise VerificationError("STRICT_JSON_ERROR", f"Non-string dict key: {k!r}")
            _validate_json_values(v)
        return
    raise VerificationError("STRICT_JSON_ERROR", f"Unsupported JSON type: {type(obj).__name__}")


def canonical_json_bytes(obj: Any) -> bytes:
    _validate_json_values(obj)
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False, ensure_ascii=True)
    return text.encode("utf-8")


def format_json_pretty(obj: Any) -> str:
    _validate_json_values(obj)
    return json.dumps(obj, indent=2, sort_keys=True, allow_nan=False, ensure_ascii=True) + "\n"


def strict_json_eq(a: Any, b: Any) -> bool:
    """Strict recursive equality preserving Python types (`True != 1`, `-0.0 != 0.0`)."""
    if type(a) is not type(b):
        return False
    if a is None or type(a) is bool or type(a) is int or type(a) is str:
        return a == b
    if type(a) is float:
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    if type(a) is list:
        return len(a) == len(b) and all(strict_json_eq(x, y) for x, y in zip(a, b, strict=True))
    if type(a) is dict:
        if set(a.keys()) != set(b.keys()):
            return False
        return all(strict_json_eq(a[k], b[k]) for k in a)
    return False


# ---------------------------------------------------------------------------
# Nested-Comment & Literal-Aware Lean 4 Lexer + Static/Live Auditors
# ---------------------------------------------------------------------------


def clean_lean_source(source: str) -> str:
    """Strip nested block comments (`/- ... -/`), line comments (`--`), string literals,
    raw strings (`r#"..."#` / `r"..."`), and char literals (`'...'` incl. `'\\''`),
    while preserving interpolated code inside `s!"{...}"` / `<ident>!"{...}"` via an
    explicit `interp_stack` (preserving all newlines)."""
    out: list[str] = []
    i = 0
    n = len(source)
    comment_depth = 0
    # Each entry on interp_stack tracks brace nesting depth inside an active `<ident>!"{...}"` hole.
    interp_stack: list[int] = []

    def _consume_interp_literal(pos: int) -> tuple[int, bool]:
        """Blank literal text of an interpolated string starting at `pos` until `{` or closing `\"`.
        Returns (new_pos, entered_hole)."""
        j = pos
        while j < n:
            c = source[j]
            if c == "\\" and j + 1 < n:
                nxt = source[j + 1]
                out.append(" \n" if nxt == "\n" else "  ")
                j += 2
            elif c == '"':
                out.append(" ")
                return (j + 1, False)
            elif c == "{":
                out.append(" ")
                return (j + 1, True)
            elif c == "\n":
                out.append("\n")
                j += 1
            else:
                out.append(" ")
                j += 1
        raise VerificationError("LEAN_LEX_ERROR", "Unterminated interpolated string literal")

    while i < n:
        ch = source[i]
        if comment_depth > 0:
            if ch == "/" and i + 1 < n and source[i + 1] == "-":
                comment_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and i + 1 < n and source[i + 1] == "/":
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

        # Block comment start
        if ch == "/" and i + 1 < n and source[i + 1] == "-":
            comment_depth = 1
            out.append("  ")
            i += 2
            continue

        # Line comment start
        if ch == "-" and i + 1 < n and source[i + 1] == "-":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # Raw string r#"..."# or r"..."
        if ch == "r" and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] in "_'")):
            j = i + 1
            while j < n and source[j] == "#":
                j += 1
            if j < n and source[j] == '"':
                hashes = j - (i + 1)
                close_seq = '"' + ("#" * hashes)
                end_idx = source.find(close_seq, j + 1)
                if end_idx == -1:
                    raise VerificationError("LEAN_LEX_ERROR", "Unterminated raw string literal")
                seg = source[i : end_idx + len(close_seq)]
                out.append("".join("\n" if c == "\n" else " " for c in seg))
                i = end_idx + len(close_seq)
                continue

        # Interpolated string literal `<ident>!"..."` (e.g. `s!"{...}"`, `m!"{...}"`)
        is_interp_start = (
            ch == '"'
            and i >= 2
            and source[i - 1] == "!"
            and (source[i - 2].isalnum() or source[i - 2] in "_'»")
        )
        if is_interp_start:
            out.append(" ")
            i, entered_hole = _consume_interp_literal(i + 1)
            if entered_hole:
                interp_stack.append(0)
            continue

        # Standard string literal
        if ch == '"':
            out.append(" ")
            i += 1
            closed = False
            while i < n:
                c = source[i]
                if c == "\\" and i + 1 < n:
                    nxt = source[i + 1]
                    out.append(" \n" if nxt == "\n" else "  ")
                    i += 2
                elif c == '"':
                    out.append(" ")
                    i += 1
                    closed = True
                    break
                elif c == "\n":
                    out.append("\n")
                    i += 1
                else:
                    out.append(" ")
                    i += 1
            if not closed:
                raise VerificationError("LEAN_LEX_ERROR", "Unterminated string literal")
            continue

        # Brace tracking inside `<ident>!"{...}"` interpolation holes
        if interp_stack:
            if ch == "{":
                interp_stack[-1] += 1
                out.append(ch)
                i += 1
                continue
            if ch == "}":
                if interp_stack[-1] > 0:
                    interp_stack[-1] -= 1
                    out.append(ch)
                    i += 1
                    continue
                interp_stack.pop()
                out.append(" ")
                i, entered_hole = _consume_interp_literal(i + 1)
                if entered_hole:
                    interp_stack.append(0)
                continue

        # Character literal (avoiding prime suffix on identifiers like `x'`)
        prev_is_ident = i > 0 and (source[i - 1].isalnum() or source[i - 1] in "_'")
        if ch == "'" and not prev_is_ident and i + 2 < n:
            if source[i + 1] == "\\" and i + 3 < n and source[i + 3] == "'":
                out.append("    ")
                i += 4
                continue
            if source[i + 1] != "'" and source[i + 1] != "\n" and source[i + 2] == "'":
                out.append("   ")
                i += 3
                continue

        out.append(ch)
        i += 1

    if comment_depth != 0:
        raise VerificationError("LEAN_LEX_ERROR", f"Unterminated block comment (depth={comment_depth})")
    if interp_stack:
        raise VerificationError("LEAN_LEX_ERROR", "Unterminated interpolated string hole")
    return "".join(out)


def _has_lean_diagnostic(output_text: str) -> bool:
    """Detect warnings/errors in both `lake build` (`warning:`) and standalone `lean` (`file:l:c: warning:`)."""
    return bool(
        re.search(r"(?:^|\n)(?:warning|error):", output_text)
        or re.search(r"(?:^|\n)[^\n:]+:\d+:\d+:\s*(?:warning|error):", output_text)
    )


def scan_lean_source(rel_path: str, source_text: str) -> dict[str, Any]:
    """Fail-closed static audit of a single `.lean` source file using cleaned lexer output."""
    cleaned = clean_lean_source(source_text)
    forbidden_hits: list[dict[str, str]] = []
    for pat_name, pat in FORBIDDEN_LEAN_PATTERNS:
        if pat.search(cleaned):
            forbidden_hits.append({"file": rel_path, "pattern": pat_name})

    # Verify imports strictly occur at top-of-file with exact single module token in Init / PhysicsPack
    imports: list[str] = []
    seen_non_import_code = False
    module_decl_re = re.compile(r"^\s*module\b")
    import_line_re = re.compile(r"^\s*(?:(public|private|meta)\s+)*import\b(.*)$")
    valid_mod_re = re.compile(r"^[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*$")
    any_import_tok_re = re.compile(r"\bimport\b")
    instance_line_re = re.compile(
        r"^\s*(?:(?:private|protected|local|scoped|noncomputable|nonrec)\s+)*instance\b(.*)$"
    )
    instance_name_re = re.compile(r"^\s*(?:«[^»]+»|([A-Za-z_][A-Za-z0-9_.']*))\s*(?:\(|\{|\[|:)")

    for lineno, line in enumerate(cleaned.splitlines(), start=1):
        stripped = line.strip()
        if not stripped:
            continue
        if module_decl_re.match(line):
            raise VerificationError(
                "FORBIDDEN_IMPORT", f"{rel_path}:{lineno}: `module` directive disallowed"
            )
        m_imp = import_line_re.match(line)
        if m_imp:
            if m_imp.group(1) is not None:
                raise VerificationError(
                    "FORBIDDEN_IMPORT",
                    f"{rel_path}:{lineno}: modified import `{m_imp.group(1)} import` disallowed",
                )
            if seen_non_import_code:
                raise VerificationError(
                    "FORBIDDEN_IMPORT", f"{rel_path}:{lineno}: mid-file import disallowed"
                )
            tokens = m_imp.group(2).strip().split()
            if len(tokens) != 1:
                raise VerificationError(
                    "FORBIDDEN_IMPORT",
                    f"{rel_path}:{lineno}: expected single module token on import line, got {tokens!r}",
                )
            mod_spec = tokens[0]
            if not valid_mod_re.match(mod_spec):
                raise VerificationError(
                    "FORBIDDEN_IMPORT",
                    f"{rel_path}:{lineno}: invalid import module token {mod_spec!r}",
                )
            if not (
                mod_spec == EXPECTED_LIB_NAME
                or mod_spec.startswith(EXPECTED_LIB_NAME + ".")
                or mod_spec == "Init"
                or mod_spec.startswith("Init.")
            ):
                raise VerificationError(
                    "FORBIDDEN_IMPORT",
                    f"{rel_path}:{lineno}: non-Init/non-{EXPECTED_LIB_NAME} import {mod_spec!r}",
                )
            imports.append(mod_spec)
        else:
            seen_non_import_code = True
            if any_import_tok_re.search(line):
                raise VerificationError(
                    "FORBIDDEN_IMPORT", f"{rel_path}:{lineno}: inline/mid-file `import` disallowed"
                )
            m_inst = instance_line_re.match(line)
            if m_inst:
                if rel_path != "PhysicsPack/RatQ.lean":
                    forbidden_hits.append({"file": rel_path, "pattern": "instance"})
                else:
                    rest = m_inst.group(1)
                    m_iname = instance_name_re.match(rest)
                    iname = m_iname.group(1) if (m_iname and m_iname.group(1)) else None
                    if iname is None or iname not in RATQ_ALLOWED_INSTANCES:
                        forbidden_hits.append({"file": rel_path, "pattern": "instance"})

    if forbidden_hits:
        raise VerificationError(
            "FORBIDDEN_LEAN_SYNTAX",
            f"{rel_path}: forbidden patterns matched: {[h['pattern'] for h in forbidden_hits]}",
        )
    return {"file": rel_path, "imports": imports, "forbidden_hits": forbidden_hits}


def extract_public_lean_decls(source_text: str) -> list[str]:
    """Extract every public theorem/def/abbrev/lemma/structure/inductive/class/instance name
    respecting nested (including indented) `namespace` vs `section` scopes and Unicode / `«...»` names."""
    cleaned = clean_lean_source(source_text)
    ns_re = re.compile(r"^\s*namespace\s+(«[^»]+»|[^\s]+)\s*$")
    sec_re = re.compile(r"^\s*section(?:\s+(«[^»]+»|[^\s]+))?\s*$")
    end_re = re.compile(r"^\s*end(?:\s+(«[^»]+»|[^\s]+))?\s*$")
    semi_decl_re = re.compile(
        r"(?:;|\bin)\s+(?:(?:private|protected|noncomputable|partial|unsafe|local|scoped|nonrec)\s+)*"
        r"(?:theorem|def|abbrev|lemma|structure|inductive|class|instance)\b"
    )
    private_decl_re = re.compile(
        r"^\s*(?:(?:local|scoped)\s+)*private\s+"
        r"(?:(?:noncomputable|partial|unsafe|nonrec)\s+)*"
        r"(?:theorem|def|abbrev|lemma|structure|inductive|class|instance)\b"
    )
    decl_re = re.compile(
        r"^\s*(?:(?:protected|noncomputable|partial|unsafe|local|scoped|nonrec)\s+)*"
        r"(theorem|def|abbrev|lemma|structure|inductive|class|instance)\b(.*)$"
    )
    name_re = re.compile(r"^\s*(«[^»]+»|[^\s:(\[{:=]+)")

    scope_stack: list[tuple[str, str | None]] = []
    decls: list[str] = []
    for line in cleaned.splitlines():
        if semi_decl_re.search(line):
            raise VerificationError("FORBIDDEN_LEAN_SYNTAX", f"Semicolon-chained declaration: {line!r}")
        m_ns = ns_re.match(line)
        if m_ns:
            scope_stack.append(("ns", m_ns.group(1)))
            continue
        m_sec = sec_re.match(line)
        if m_sec:
            scope_stack.append(("sec", m_sec.group(1)))
            continue
        m_end = end_re.match(line)
        if m_end and scope_stack:
            end_name = m_end.group(1)
            if end_name is None or scope_stack[-1][1] == end_name:
                scope_stack.pop()
            continue
        if private_decl_re.match(line):
            continue
        m_decl = decl_re.match(line)
        if m_decl:
            kind = m_decl.group(1)
            rest = m_decl.group(2)
            m_nm = name_re.match(rest)
            if not m_nm:
                raise VerificationError(
                    "FORBIDDEN_LEAN_SYNTAX", f"Anonymous `{kind}` declaration disallowed: {line.strip()!r}"
                )
            dname = m_nm.group(1)
            ns_parts = [nm for (skind, nm) in scope_stack if skind == "ns" and nm]
            full = ".".join(ns_parts + [dname]) if ns_parts else dname
            decls.append(full)
    return decls


def parse_verify_axioms_decls(verify_text: str) -> list[str]:
    """Extract every `#print axioms <decl>` entry from comment-stripped VerifyAxioms.lean,
    rejecting any unexpected non-blank command line."""
    cleaned = clean_lean_source(verify_text)
    pat = re.compile(r"^#print\s+axioms\s+(«[^»]+»|[^\s]+)\s*$")
    out: list[str] = []
    saw_import = False
    for line in cleaned.splitlines():
        s = line.strip()
        if not s:
            continue
        if s == f"import {EXPECTED_LIB_NAME}":
            saw_import = True
            continue
        m = pat.match(s)
        if m:
            out.append(m.group(1))
            continue
        raise VerificationError("VERIFY_AXIOMS_SYNTAX", f"Unexpected line in VerifyAxioms.lean: {s!r}")
    if not saw_import:
        raise VerificationError("VERIFY_AXIOMS_SYNTAX", f"Missing `import {EXPECTED_LIB_NAME}` in VerifyAxioms.lean")
    return out


def validate_decl_coverage(public_decls: list[str], verify_decls: list[str]) -> dict[str, Any]:
    """Fail-closed exact 1-to-1 coverage validator between public library decls and VerifyAxioms.lean."""
    pub_dups = sorted({d for d in public_decls if public_decls.count(d) > 1})
    ver_dups = sorted({d for d in verify_decls if verify_decls.count(d) > 1})
    missing = sorted(set(public_decls) - set(verify_decls))
    extra = sorted(set(verify_decls) - set(public_decls))
    if pub_dups or ver_dups or missing or extra:
        raise VerificationError(
            "DECL_COVERAGE_MISMATCH",
            f"pub_dups={pub_dups} ver_dups={ver_dups} missing={missing[:5]} extra={extra[:5]}",
        )
    return {
        "exact_1to1_match": True,
        "public_decl_count": len(public_decls),
        "verify_decl_count": len(verify_decls),
    }


def validate_lakefile_toml(toml_text: str) -> dict[str, Any]:
    """Fail-closed dict-typed whitelist validator for pure-Init lakefile.toml."""
    try:
        data = tomllib.loads(toml_text)
    except Exception as exc:
        raise VerificationError("LAKEFILE_SCHEMA_ERROR", f"Invalid TOML: {exc}") from exc
    if type(data) is not dict:
        raise VerificationError("LAKEFILE_SCHEMA_ERROR", "lakefile.toml root must be a table")
    allowed_top = {"name", "version", "defaultTargets", "lean_lib"}
    if set(data.keys()) != allowed_top:
        raise VerificationError(
            "LAKEFILE_SCHEMA_ERROR",
            f"Unexpected lakefile.toml keys: {sorted(data.keys())} != {sorted(allowed_top)}",
        )
    if "require" in data:
        raise VerificationError("LAKEFILE_SCHEMA_ERROR", "Dependencies (`require`) forbidden")
    if data.get("name") != EXPECTED_LIB_NAME:
        raise VerificationError("LAKEFILE_SCHEMA_ERROR", f"Unexpected package name: {data.get('name')!r}")
    if data.get("defaultTargets") != [EXPECTED_LIB_NAME]:
        raise VerificationError("LAKEFILE_SCHEMA_ERROR", "defaultTargets must be [PhysicsPack]")
    libs = data.get("lean_lib")
    if type(libs) is not list or len(libs) != 1 or type(libs[0]) is not dict:
        raise VerificationError("LAKEFILE_SCHEMA_ERROR", "Exactly one [[lean_lib]] table required")
    lib0 = libs[0]
    if not set(lib0.keys()).issubset({"name", "globs"}) or lib0.get("name") != EXPECTED_LIB_NAME:
        raise VerificationError("LAKEFILE_SCHEMA_ERROR", f"Invalid [[lean_lib]] table: {lib0!r}")
    return data


def validate_lake_manifest(manifest_obj: Any) -> dict[str, Any]:
    """Fail-closed validator ensuring lake-manifest.json has packages == []."""
    if type(manifest_obj) is not dict:
        raise VerificationError("NONEMPTY_PACKAGES", "lake-manifest.json root must be a JSON object")
    pkgs = manifest_obj.get("packages")
    if type(pkgs) is not list or len(pkgs) != 0:
        raise VerificationError("NONEMPTY_PACKAGES", f"Expected packages=[], got {pkgs!r}")
    if manifest_obj.get("name") != EXPECTED_LIB_NAME:
        raise VerificationError("LAKEFILE_SCHEMA_ERROR", f"Unexpected manifest name: {manifest_obj.get('name')!r}")
    return manifest_obj


def parse_axiom_audit_output(stdout_text: str, expected_decls: list[str]) -> dict[str, Any]:
    """Fail-closed parser for live `lake env lean VerifyAxioms.lean` output."""
    re_none = re.compile(r"^'([^']+)' does not depend on any axioms$")
    re_some = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$")
    seen_decls: list[str] = []
    seen_set: set[str] = set()
    zero_axiom_count = 0
    axiom_counts: dict[str, int] = {}

    for raw_line in stdout_text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_none = re_none.match(line)
        if m_none:
            decl = m_none.group(1)
            if decl in seen_set:
                raise VerificationError("DUPLICATE_AXIOM_LINE", f"Duplicate decl in axiom output: {decl}")
            seen_set.add(decl)
            seen_decls.append(decl)
            zero_axiom_count += 1
            continue
        m_some = re_some.match(line)
        if m_some:
            decl = m_some.group(1)
            if decl in seen_set:
                raise VerificationError("DUPLICATE_AXIOM_LINE", f"Duplicate decl in axiom output: {decl}")
            seen_set.add(decl)
            seen_decls.append(decl)
            axioms = [a.strip() for a in m_some.group(2).split(",") if a.strip()]
            if not axioms:
                raise VerificationError("UNPARSED_AXIOM_LINE", f"Empty axiom list on line: {line!r}")
            for ax in axioms:
                if ax in FORBIDDEN_AXIOMS:
                    raise VerificationError("FORBIDDEN_AXIOM", f"Decl {decl!r} uses forbidden axiom {ax!r}")
                if ax not in PERMITTED_AXIOMS:
                    raise VerificationError("UNEXPECTED_AXIOM", f"Decl {decl!r} uses unpermitted axiom {ax!r}")
                axiom_counts[ax] = axiom_counts.get(ax, 0) + 1
            continue
        raise VerificationError("UNPARSED_AXIOM_LINE", f"Unparsed line in axiom output: {line!r}")

    expected_set = set(expected_decls)
    missing = sorted(expected_set - seen_set)
    extra = sorted(seen_set - expected_set)
    if missing or extra:
        raise VerificationError(
            "AXIOM_COVERAGE_MISMATCH", f"missing={missing[:5]} extra={extra[:5]}"
        )
    return {
        "passed": True,
        "audited_decl_count": len(seen_decls),
        "zero_axiom_decl_count": zero_axiom_count,
        "axioms_observed": sorted(axiom_counts.keys()),
        "axiom_decl_counts": dict(sorted(axiom_counts.items())),
        "forbidden_axiom_count": 0,
    }


def _find_executable(name: str) -> Path:
    candidates = [
        Path.home() / ".elan" / "bin" / name,
        Path.home() / ".local" / "bin" / name,
    ]
    which_hit = shutil.which(name)
    if which_hit:
        candidates.insert(0, Path(which_hit))
    for cand in candidates:
        if cand.is_file() and os.access(cand, os.X_OK):
            return cand
    raise VerificationError("MISSING_TOOLCHAIN", f"Unable to locate executable `{name}`")


def _build_env_audit_script(milestone_decls: list[str]) -> str:
    """Build ephemeral /tmp MetaM script auditing 100% of PhysicsPack* constants via Lean.collectAxioms
    and verifying every milestone declaration exists with the expected ConstantInfo kind."""
    checks_lines: list[str] = []
    for decl in milestone_decls:
        expected_kind = "defn" if decl in MILESTONE_DEF_DECLS else "thm"
        checks_lines.append(f'    (`{decl}, "{expected_kind}"),')
    checks_block = "\n".join(checks_lines)
    return (
        "import Lean\n"
        "import PhysicsPack\n\n"
        "open Lean in\n"
        "#eval show MetaM Unit from do\n"
        "  let env ← getEnv\n"
        "  let mut total := 0\n"
        "  let mut nonInternal := 0\n"
        "  let mut zeroAx := 0\n"
        "  let mut propextCnt := 0\n"
        "  let mut quotCnt := 0\n"
        "  let mut forbiddenCnt := 0\n"
        "  let isPackMod : Name → Bool := fun m => m == `PhysicsPack || m.getRoot == `PhysicsPack\n"
        "  for (name, _) in env.constants.map₁.toList do\n"
        "    let inPackMod : Bool :=\n"
        "      match env.getModuleIdxFor? name with\n"
        "      | some idx =>\n"
        "        match env.header.moduleNames[idx.toNat]? with\n"
        "        | some m => isPackMod m\n"
        "        | none => false\n"
        "      | none => false\n"
        "    if name.getRoot == `PhysicsPack || inPackMod then\n"
        "      total := total + 1\n"
        "      if !name.isInternal then\n"
        "        nonInternal := nonInternal + 1\n"
        "      let axioms ← collectAxioms name\n"
        "      if axioms.isEmpty then\n"
        "        zeroAx := zeroAx + 1\n"
        "      for ax in axioms do\n"
        "        if ax == `propext then\n"
        "          propextCnt := propextCnt + 1\n"
        "        else if ax == `Quot.sound then\n"
        "          quotCnt := quotCnt + 1\n"
        "        else\n"
        "          forbiddenCnt := forbiddenCnt + 1\n"
        '          IO.println s!"FORBIDDEN {name} {ax}"\n'
        "  let milestones : List (Name × String) := [\n"
        f"{checks_block}\n"
        "  ]\n"
        "  let mut kindMismatch := 0\n"
        "  for (mname, mkind) in milestones do\n"
        "    match env.find? mname with\n"
        "    | none =>\n"
        "      kindMismatch := kindMismatch + 1\n"
        '      IO.println s!"MISSING_MILESTONE {mname}"\n'
        "    | some ci =>\n"
        '      let ok := if mkind == "defn" then (match ci with | .defnInfo _ => true | _ => false)\n'
        "                else (match ci with | .thmInfo _ => true | _ => false)\n"
        "      if !ok then\n"
        "        kindMismatch := kindMismatch + 1\n"
        '        IO.println s!"KIND_MISMATCH {mname} expected={mkind}"\n'
        '  IO.println s!"ENV_AUDIT_SUMMARY total={total} non_internal={nonInternal} '
        'zero_ax={zeroAx} propext={propextCnt} quot={quotCnt} forbidden={forbiddenCnt} '
        'kind_mismatch={kindMismatch}"\n'
    )


def _parse_env_audit_output(stdout_text: str) -> dict[str, Any]:
    """Fail-closed parser for ephemeral full-environment Lean.collectAxioms audit output."""
    summary_re = re.compile(
        r"^ENV_AUDIT_SUMMARY total=(\d+) non_internal=(\d+) zero_ax=(\d+) "
        r"propext=(\d+) quot=(\d+) forbidden=(\d+) kind_mismatch=(\d+)$"
    )
    summary_match: re.Match[str] | None = None
    for raw_line in stdout_text.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.startswith("FORBIDDEN "):
            raise VerificationError("FORBIDDEN_AXIOM", f"Full-env collectAxioms violation: {line}")
        if line.startswith("MISSING_MILESTONE ") or line.startswith("KIND_MISMATCH "):
            raise VerificationError("MILESTONE_KIND_MISMATCH", f"Full-env milestone check failed: {line}")
        m = summary_re.match(line)
        if m:
            if summary_match is not None:
                raise VerificationError("ENV_AUDIT_PARSE_ERROR", "Duplicate ENV_AUDIT_SUMMARY line")
            summary_match = m
            continue
        raise VerificationError("ENV_AUDIT_PARSE_ERROR", f"Unexpected EnvAudit output line: {line!r}")

    if summary_match is None:
        raise VerificationError("ENV_AUDIT_PARSE_ERROR", "Missing ENV_AUDIT_SUMMARY line")
    total = int(summary_match.group(1))
    non_internal = int(summary_match.group(2))
    zero_ax = int(summary_match.group(3))
    propext_cnt = int(summary_match.group(4))
    quot_cnt = int(summary_match.group(5))
    forbidden_cnt = int(summary_match.group(6))
    kind_mismatch = int(summary_match.group(7))
    if total <= 0 or non_internal <= 0 or forbidden_cnt != 0 or kind_mismatch != 0:
        raise VerificationError(
            "FORBIDDEN_AXIOM",
            f"Full-env audit failed: total={total} forbidden={forbidden_cnt} kind_mismatch={kind_mismatch}",
        )
    return {
        "passed": True,
        "env_total_consts": total,
        "env_non_internal_consts": non_internal,
        "env_zero_axiom_consts": zero_ax,
        "env_propext_consts": propext_cnt,
        "env_quot_consts": quot_cnt,
        "env_forbidden_consts": 0,
        "env_milestone_kind_mismatches": 0,
    }


def _build_milestone_type_check_script() -> str:
    """Build ephemeral /tmp Lean script kernel-checking exact pinned milestone type signatures."""
    lines = ["import PhysicsPack", ""]
    for idx, (decl, expected_ty) in enumerate(MILESTONE_TYPE_SPECS, start=1):
        lines.append(f"-- Pin #{idx}: {decl}")
        lines.append(f"example : {expected_ty} := @{decl}")
        lines.append("")
    return "\n".join(lines)


def verify_lean_package_live(pack_root: Path) -> dict[str, Any]:
    """Verify Pure-Init package hygiene, isolated /tmp Lean 4.36.0 build, 1-to-1 VerifyAxioms.lean,
    full-environment Lean.collectAxioms, and live kernel milestone type-signature pinning."""
    lean_dir = pack_root / "Lean"
    if not lean_dir.is_dir() or lean_dir.is_symlink():
        raise VerificationError("MISSING_LEAN_DIR", "Missing regular Lean/ directory")

    # Closed-inventory check inside Lean/
    observed_rel: list[str] = []
    for cur_root, dirnames, filenames in os.walk(lean_dir, followlinks=False):
        dirnames.sort()
        filenames.sort()
        cur_p = Path(cur_root)
        for d in dirnames:
            dp = cur_p / d
            if dp.is_symlink():
                raise VerificationError("SYMLINK_REJECTED", f"Symlink directory in Lean/: {dp}")
            if d == ".lake" or d == "__pycache__":
                raise VerificationError("BUILD_ARTIFACT_LEAK", f"Forbidden directory in Lean/: {dp}")
        for f in filenames:
            fp = cur_p / f
            if fp.is_symlink():
                raise VerificationError("SYMLINK_REJECTED", f"Symlink file in Lean/: {fp}")
            observed_rel.append(fp.relative_to(lean_dir).as_posix())

    expected_set = set(LEAN_PACKAGE_FILES)
    if set(observed_rel) != expected_set:
        raise VerificationError(
            "UNEXPECTED_LEAN_FILES",
            f"unexpected={sorted(set(observed_rel) - expected_set)} missing={sorted(expected_set - set(observed_rel))}",
        )

    # Single-read pass (zero double-read TOCTOU): read bytes once, decode in memory, hash, scan, extract
    file_hashes: dict[str, dict[str, Any]] = {}
    file_payloads: dict[str, bytes] = {}
    file_texts: dict[str, str] = {}
    module_decl_counts: dict[str, int] = {}
    all_public_decls: list[str] = []

    for rel in LEAN_PACKAGE_FILES:
        fpath = lean_dir / rel
        raw = _read_bytes_nofollow(fpath)
        text = _decode_utf8_lf(raw, rel)
        file_payloads[rel] = raw
        file_texts[rel] = text
        file_hashes[rel] = {
            "sha256": _sha256_bytes(raw),
            "bytes": len(raw),
            "lines": len(text.splitlines()),
        }
        if rel.endswith(".lean"):
            scan_lean_source(rel, text)
        if rel in LEAN_LIBRARY_FILES:
            decls = extract_public_lean_decls(text)
            module_decl_counts[rel] = len(decls)
            all_public_decls.extend(decls)

    # Validate toolchain, lakefile.toml, lake-manifest.json from single-read buffers
    toolchain = file_texts["lean-toolchain"].strip()
    if toolchain != EXPECTED_TOOLCHAIN:
        raise VerificationError(
            "TOOLCHAIN_MISMATCH", f"Unexpected lean-toolchain: {toolchain!r} != {EXPECTED_TOOLCHAIN!r}"
        )
    validate_lakefile_toml(file_texts["lakefile.toml"])
    validate_lake_manifest(parse_json_strict(file_texts["lake-manifest.json"]))

    verify_decls = parse_verify_axioms_decls(file_texts["VerifyAxioms.lean"])
    cov = validate_decl_coverage(all_public_decls, verify_decls)

    audited_set = set(verify_decls)
    milestone_coverage: dict[str, dict[str, Any]] = {}
    all_milestones: list[str] = []
    for mod_key, req_decls in REQUIRED_MILESTONE_DECLS.items():
        all_milestones.extend(req_decls)
        missing_req = [d for d in req_decls if d not in audited_set]
        if missing_req:
            raise VerificationError(
                "MISSING_MILESTONE_DECL", f"{mod_key} missing required declarations: {missing_req}"
            )
        milestone_coverage[mod_key] = {
            "required_count": len(req_decls),
            "present_count": len(req_decls) - len(missing_req),
            "all_present": True,
        }

    # Isolated private 0700 /tmp Lean 4.36.0 build + live VerifyAxioms + full-env collectAxioms + type pinning
    lake_bin = _find_executable("lake")
    stage_dir = Path(tempfile.mkdtemp(prefix="physics_pack_lean_"))
    os.chmod(stage_dir, 0o700)
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["PATH"] = f"{os.fspath(lake_bin.parent)}:{env.get('PATH', '')}"

    try:
        for rel, raw in file_payloads.items():
            dst = stage_dir / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(raw)

        try:
            proc_build = subprocess.run(
                [os.fspath(lake_bin), "build"],
                cwd=os.fspath(stage_dir),
                env=env,
                capture_output=True,
                text=True,
                timeout=LEAN_SUBPROCESS_TIMEOUT_S,
                check=False,
            )
        except (subprocess.TimeoutExpired, subprocess.SubprocessError) as exc:
            raise VerificationError("LEAN_BUILD_ERROR", f"lake build failed: {exc}") from exc

        combined_build = proc_build.stdout + "\n" + proc_build.stderr
        build_has_warn_err = _has_lean_diagnostic(combined_build)
        if proc_build.returncode != 0 or build_has_warn_err:
            raise VerificationError(
                "LEAN_BUILD_ERROR",
                f"lake build rc={proc_build.returncode}, warn_or_err={build_has_warn_err}: "
                f"{combined_build[-600:]}",
            )

        try:
            proc_ax = subprocess.run(
                [os.fspath(lake_bin), "env", "lean", "VerifyAxioms.lean"],
                cwd=os.fspath(stage_dir),
                env=env,
                capture_output=True,
                text=True,
                timeout=LEAN_SUBPROCESS_TIMEOUT_S,
                check=False,
            )
        except (subprocess.TimeoutExpired, subprocess.SubprocessError) as exc:
            raise VerificationError("LEAN_AXIOM_ERROR", f"VerifyAxioms failed: {exc}") from exc

        if proc_ax.returncode != 0 or proc_ax.stderr.strip() != "":
            raise VerificationError(
                "LEAN_AXIOM_ERROR",
                f"VerifyAxioms rc={proc_ax.returncode}, stderr={proc_ax.stderr.strip()[:400]}",
            )
        axiom_report = parse_axiom_audit_output(proc_ax.stdout, verify_decls)

        # Full-environment Lean.collectAxioms + milestone ConstantInfo kind check (ephemeral in /tmp only)
        env_audit_path = stage_dir / "_EphemeralEnvAudit.lean"
        env_audit_path.write_text(_build_env_audit_script(all_milestones), encoding="utf-8")
        try:
            proc_env = subprocess.run(
                [os.fspath(lake_bin), "env", "lean", os.fspath(env_audit_path)],
                cwd=os.fspath(stage_dir),
                env=env,
                capture_output=True,
                text=True,
                timeout=LEAN_SUBPROCESS_TIMEOUT_S,
                check=False,
            )
        except (subprocess.TimeoutExpired, subprocess.SubprocessError) as exc:
            raise VerificationError("LEAN_ENV_AUDIT_ERROR", f"EnvAudit failed: {exc}") from exc

        if proc_env.returncode != 0 or proc_env.stderr.strip() != "" or _has_lean_diagnostic(proc_env.stdout):
            raise VerificationError(
                "LEAN_ENV_AUDIT_ERROR",
                f"EnvAudit rc={proc_env.returncode}, err={(proc_env.stderr + proc_env.stdout)[:400]}",
            )
        full_env_audit = _parse_env_audit_output(proc_env.stdout)

        # Live Lean 4.36.0 kernel verification of pinned milestone theorem type signatures
        type_check_path = stage_dir / "_EphemeralMilestoneTypes.lean"
        type_check_path.write_text(_build_milestone_type_check_script(), encoding="utf-8")
        try:
            proc_ty = subprocess.run(
                [os.fspath(lake_bin), "env", "lean", os.fspath(type_check_path)],
                cwd=os.fspath(stage_dir),
                env=env,
                capture_output=True,
                text=True,
                timeout=LEAN_SUBPROCESS_TIMEOUT_S,
                check=False,
            )
        except (subprocess.TimeoutExpired, subprocess.SubprocessError) as exc:
            raise VerificationError("MILESTONE_TYPE_MISMATCH", f"Milestone type check failed: {exc}") from exc

        combined_ty = proc_ty.stdout + "\n" + proc_ty.stderr
        if proc_ty.returncode != 0 or _has_lean_diagnostic(combined_ty):
            raise VerificationError(
                "MILESTONE_TYPE_MISMATCH",
                f"Milestone type pinning failed rc={proc_ty.returncode}: {combined_ty[:500]}",
            )
    finally:
        shutil.rmtree(stage_dir, ignore_errors=False)

    return {
        "axiom_verification_mode": "live_lean_4_36_0",
        "gate_verification_scope": "in_script_live_lean",
        "toolchain": toolchain,
        "packages_count": 0,
        "lake_build_rc": 0,
        "lake_build_zero_warnings": True,
        "verify_axioms_rc": 0,
        "verify_axioms_stderr_empty": True,
        "module_decl_counts": module_decl_counts,
        "decl_coverage": cov,
        "milestone_coverage": milestone_coverage,
        "milestone_type_pinning": {
            "passed": True,
            "pinned_signature_count": len(MILESTONE_TYPE_SPECS),
            "pinned_decls": [d for d, _ in MILESTONE_TYPE_SPECS],
        },
        "axiom_audit": axiom_report,
        "full_env_axiom_audit": full_env_audit,
        "lean_file_hashes": file_hashes,
    }


# ---------------------------------------------------------------------------
# Independent Exact-Fraction Physics Oracle Cross-Checks (Zero Floats!)
# ---------------------------------------------------------------------------


def _mat_mul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(a)
    return [[sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def _mat_add(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(a)
    return [[a[i][j] + b[i][j] for j in range(n)] for i in range(n)]


def _mat_sub(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(a)
    return [[a[i][j] - b[i][j] for j in range(n)] for i in range(n)]


def _mat_comm(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return _mat_sub(_mat_mul(a, b), _mat_mul(b, a))


def _mat_trace(a: list[list[Fraction]]) -> Fraction:
    return sum((a[i][i] for i in range(len(a))), Fraction(0))


def check_ring_master_eq(k_plus: Fraction, k_minus: Fraction, pi: list[Fraction]) -> None:
    """Real validator checking stationarity on an n-state uniform ring."""
    n = len(pi)
    if n < 2:
        raise VerificationError("RING_DEGENERATE_N", f"Ring size must be >= 2, got {n}")
    if any(p <= 0 for p in pi) or sum(pi, Fraction(0)) != Fraction(1):
        raise VerificationError("RING_INVALID_PROB", "Distribution must be positive and sum to 1")
    for i in range(n):
        res = k_plus * pi[(i - 1) % n] + k_minus * pi[(i + 1) % n] - (k_plus + k_minus) * pi[i]
        if res != 0:
            raise VerificationError("RING_NON_STATIONARY", f"Master eq nonzero at vertex {i}: {res}")


def check_bogomolny_saturation(a: list[Fraction], b: list[Fraction]) -> dict[str, Any]:
    """Real validator for finite-lattice Bogomolny splitting & saturation."""
    if len(a) != len(b):
        raise VerificationError("BOGOMOLNY_LEN_MISMATCH", "Field arrays must have equal length")
    energy = sum((x * x + y * y for x, y in zip(a, b, strict=True)), Fraction(0))
    charge = sum((Fraction(2) * x * y for x, y in zip(a, b, strict=True)), Fraction(0))
    res_pos = sum(((x - y) * (x - y) for x, y in zip(a, b, strict=True)), Fraction(0))
    res_neg = sum(((x + y) * (x + y) for x, y in zip(a, b, strict=True)), Fraction(0))
    if energy != res_pos + charge or energy != res_neg - charge or energy < abs(charge):
        raise VerificationError("BOGOMOLNY_IDENTITY_FAILED", "Algebraic splitting failed")
    saturated = energy == abs(charge)
    if not saturated:
        raise VerificationError(
            "BOGOMOLNY_NOT_SATURATED", f"Energy {energy} strictly exceeds |Q|={abs(charge)}"
        )
    return {"energy": str(energy), "charge": str(charge), "saturated": True}


def check_continuous_factor2_tur(var_val: Fraction, sigma_val: Fraction, mean_j: Fraction) -> None:
    """Real validator testing the factor-2 TUR inequality `Var * Sigma >= 2 * <J>^2`."""
    if var_val * sigma_val < Fraction(2) * mean_j * mean_j:
        raise VerificationError(
            "DISCRETE_TUR_FACTOR2_VIOLATED",
            f"Var*Sigma={var_val * sigma_val} < 2*J^2={Fraction(2) * mean_j * mean_j}",
        )


def _atanh_lower(u: Fraction, k: int) -> Fraction:
    return Fraction(2) * sum((u ** (2 * j + 1) / Fraction(2 * j + 1) for j in range(k + 1)), Fraction(0))


def _atanh_upper(u: Fraction, k: int) -> Fraction:
    rem = Fraction(2) * (u ** (2 * k + 3)) / (Fraction(2 * k + 3) * (Fraction(1) - u * u))
    return _atanh_lower(u, k) + rem


def run_exact_oracle_crosschecks() -> dict[str, Any]:
    """Run independent exact-Fraction cross-checks of all four physics theorem modules."""
    # 1. TangentAlgebra (n=2 Kato system + n=3 Lie Jacobi + trace cyclic invariance)
    p2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)]]
    d2 = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    z2 = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
    if _mat_mul(p2, p2) != p2:
        raise VerificationError("ORACLE_TANGENT_FAIL", "proj2 not idempotent")
    if _mat_add(_mat_mul(p2, d2), _mat_mul(d2, p2)) != d2:
        raise VerificationError("ORACLE_TANGENT_FAIL", "tangent2 not tangent")
    if _mat_comm(_mat_comm(d2, p2), p2) != d2:
        raise VerificationError("ORACLE_TANGENT_FAIL", "[[D, P], P] != D")

    gaps = (Fraction(1, 3), Fraction(5, 2), Fraction(-7, 4))
    for g in gaps:
        h2 = [[Fraction(0), Fraction(0)], [Fraction(0), g]]
        r2 = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(1) / g]]
        rdp = _mat_mul(_mat_mul(r2, d2), p2)
        pdr = _mat_mul(_mat_mul(p2, d2), r2)
        if _mat_comm(h2, _mat_sub(rdp, pdr)) != d2:
            raise VerificationError("ORACLE_TANGENT_FAIL", "[H, R D P - P D R] != D")
        if _mat_comm(h2, _mat_add(rdp, pdr)) != _mat_comm(d2, p2):
            raise VerificationError("ORACLE_TANGENT_FAIL", "[H, R D P + P D R] != [D, P]")

    def e3(r: int, c: int) -> list[list[Fraction]]:
        return [[Fraction(1) if (i == r and j == c) else Fraction(0) for j in range(3)] for i in range(3)]

    a3, b3, c3 = e3(0, 1), e3(1, 2), e3(2, 0)
    z3 = [[Fraction(0) for _ in range(3)] for _ in range(3)]
    jac3 = _mat_add(
        _mat_add(_mat_comm(a3, _mat_comm(b3, c3)), _mat_comm(b3, _mat_comm(c3, a3))),
        _mat_comm(c3, _mat_comm(a3, b3)),
    )
    if jac3 != z3 or _mat_comm(a3, b3) == z3:
        raise VerificationError("ORACLE_TANGENT_FAIL", "n=3 Jacobi/non-commuting witness failed")
    if _mat_trace(_mat_mul(a3, b3)) != _mat_trace(_mat_mul(b3, a3)) or _mat_trace(_mat_comm(a3, b3)) != 0:
        raise VerificationError("ORACLE_TANGENT_FAIL", "n=3 trace cyclic invariance failed")

    # 2. Bogomolny (lattice splitting, chain BPS soliton n=1..5, 2D Abelian-Higgs identity)
    chain_bps_energies: dict[str, str] = {}
    for n in (1, 2, 3, 4, 5):
        phi = [Fraction(3) ** k for k in range(n + 1)]
        diffs = [phi[i + 1] - phi[i] for i in range(n)]
        mids = [(phi[i] + phi[i + 1]) / Fraction(2) for i in range(n)]
        sat = check_bogomolny_saturation(diffs, mids)
        expected_q = phi[-1] ** 2 - phi[0] ** 2
        if sat["charge"] != str(expected_q) or sat["energy"] != str(expected_q):
            raise VerificationError("ORACLE_BOGOMOLNY_FAIL", f"Chain BPS n={n} mismatch")
        chain_bps_energies[f"n={n}"] = sat["energy"]

    # 2D Abelian-Higgs exact rational sample with concrete commuting derivatives
    # (a) Linear configuration at (x, y) = (1/2, -1/3)
    x0, y0 = Fraction(1, 2), Fraction(-1, 3)
    phi1, dx_phi1, dy_phi1, dxy_phi1 = 2 * x0 + 3 * y0, Fraction(2), Fraction(3), Fraction(0)
    phi2, dx_phi2, dy_phi2, dxy_phi2 = x0 - y0 + 1, Fraction(1), Fraction(-1), Fraction(0)
    a1, dx_a1, dy_a1 = x0 + 2 * y0, Fraction(1), Fraction(2)
    a2, dx_a2, dy_a2 = 3 * x0 - y0, Fraction(3), Fraction(-1)
    d1_re, d1_im = dx_phi1 + a1 * phi2, dx_phi2 - a1 * phi1
    d2_re, d2_im = dy_phi1 + a2 * phi2, dy_phi2 - a2 * phi1
    b_mag = dx_a2 - dy_a1
    norm_sq = phi1 * phi1 + phi2 * phi2
    dx_ns = 2 * (phi1 * dx_phi1 + phi2 * dx_phi2)
    dy_ns = 2 * (phi1 * dy_phi1 + phi2 * dy_phi2)
    # curlCurrent = dx(phi1 dy phi2 - phi2 dy phi1 - a2 |phi|^2) - dy(phi1 dx phi2 - phi2 dx phi1 - a1 |phi|^2)
    dx_j1 = (dx_phi1 * dy_phi2 + phi1 * dxy_phi2) - (dx_phi2 * dy_phi1 + phi2 * dxy_phi1) - (dx_a2 * norm_sq + a2 * dx_ns)
    dy_j2 = (dy_phi1 * dx_phi2 + phi1 * dxy_phi2) - (dy_phi2 * dx_phi1 + phi2 * dxy_phi1) - (dy_a1 * norm_sq + a1 * dy_ns)
    curl_j = dx_j1 - dy_j2
    dens4 = 4 * (d1_re**2 + d1_im**2 + d2_re**2 + d2_im**2) + 4 * b_mag**2 + (1 - norm_sq) ** 2
    for s_val in (Fraction(1), Fraction(-1)):
        bog4 = (
            4 * ((d1_re - s_val * d2_im) ** 2 + (d1_im + s_val * d2_re) ** 2)
            + (2 * b_mag - s_val * (1 - norm_sq)) ** 2
        )
        if dens4 != bog4 + 4 * s_val * b_mag + 4 * s_val * curl_j:
            raise VerificationError("ORACLE_BOGOMOLNY_FAIL", f"2D Abelian-Higgs identity failed for s={s_val}")

    # (b) Exact bivariate Poly2D witness from Bogomolny.lean:
    # phi1 = x*y (dx(dy phi1) = dy(dx phi1) = 1 != 0), phi2 = x, a1 = y, a2 = 2x
    p_phi1, p_dx1, p_dy1, p_dxy1 = x0 * y0, y0, x0, Fraction(1)
    p_phi2, p_dx2, p_dy2, p_dxy2 = x0, Fraction(1), Fraction(0), Fraction(0)
    p_a1, p_dxa1, p_dya1 = y0, Fraction(0), Fraction(1)
    p_a2, p_dxa2, p_dya2 = 2 * x0, Fraction(2), Fraction(0)
    p_d1_re, p_d1_im = p_dx1 + p_a1 * p_phi2, p_dx2 - p_a1 * p_phi1
    p_d2_re, p_d2_im = p_dy1 + p_a2 * p_phi2, p_dy2 - p_a2 * p_phi1
    p_b = p_dxa2 - p_dya1
    p_ns = p_phi1 * p_phi1 + p_phi2 * p_phi2
    p_dx_ns = 2 * (p_phi1 * p_dx1 + p_phi2 * p_dx2)
    p_dy_ns = 2 * (p_phi1 * p_dy1 + p_phi2 * p_dy2)
    p_dx_j1 = (p_dx1 * p_dy2 + p_phi1 * p_dxy2) - (p_dx2 * p_dy1 + p_phi2 * p_dxy1) - (p_dxa2 * p_ns + p_a2 * p_dx_ns)
    p_dy_j2 = (p_dy1 * p_dx2 + p_phi1 * p_dxy2) - (p_dy2 * p_dx1 + p_phi2 * p_dxy1) - (p_dya1 * p_ns + p_a1 * p_dy_ns)
    p_curl = p_dx_j1 - p_dy_j2
    if p_dxy1 != 1 or p_b != 1 or p_d1_re == 0 or p_d1_im == 0 or p_d2_re == 0 or p_d2_im == 0 or p_curl == 0:
        raise VerificationError("ORACLE_BOGOMOLNY_FAIL", "Bivariate Poly2D witness degeneracy detected")
    p_dens4 = 4 * (p_d1_re**2 + p_d1_im**2 + p_d2_re**2 + p_d2_im**2) + 4 * p_b**2 + (1 - p_ns) ** 2
    for s_val in (Fraction(1), Fraction(-1)):
        p_bog4 = (
            4 * ((p_d1_re - s_val * p_d2_im) ** 2 + (p_d1_im + s_val * p_d2_re) ** 2)
            + (2 * p_b - s_val * (1 - p_ns)) ** 2
        )
        if p_dens4 != p_bog4 + 4 * s_val * p_b + 4 * s_val * p_curl:
            raise VerificationError("ORACLE_BOGOMOLNY_FAIL", f"Poly2D Abelian-Higgs identity failed for s={s_val}")

    # 3. LogBounds (log 2, log 3, log 9 certificates & multiplicative factorizations, Pinsker & Bernoulli)
    u2 = Fraction(2 - 1, 2 + 1)
    log2_lo, log2_hi = _atanh_lower(u2, 2), _atanh_upper(u2, 2)
    if log2_lo != Fraction(842, 1215) or log2_hi != Fraction(23581, 34020) or log2_hi - log2_lo != Fraction(1, 6804):
        raise VerificationError("ORACLE_LOG_FAIL", f"log2 bracket mismatch: [{log2_lo}, {log2_hi}]")
    if Fraction(5, 4) ** 2 * Fraction(32, 25) != Fraction(2):
        raise VerificationError("ORACLE_LOG_FAIL", "2 = (5/4)^2 * (32/25) factorization mismatch")
    if Fraction(2) * Fraction(1, 5) + Fraction(7, 32) != Fraction(99, 160):
        raise VerificationError("ORACLE_LOG_FAIL", "log2 factorization lower bound mismatch")
    if Fraction(2) * Fraction(1, 4) + Fraction(7, 25) != Fraction(39, 50):
        raise VerificationError("ORACLE_LOG_FAIL", "log2 factorization upper bound mismatch")
    if Fraction(3, 2) ** 2 * Fraction(4, 3) != Fraction(3):
        raise VerificationError("ORACLE_LOG_FAIL", "3 = (3/2)^2 * (4/3) factorization mismatch")
    log3_fac_lo = Fraction(2) * Fraction(1, 3) + Fraction(1, 4)
    log3_fac_hi = Fraction(2) * Fraction(1, 2) + Fraction(1, 3)
    if log3_fac_lo != Fraction(11, 12) or log3_fac_hi != Fraction(4, 3):
        raise VerificationError("ORACLE_LOG_FAIL", f"log3 factorization mismatch: [{log3_fac_lo}, {log3_fac_hi}]")
    if Fraction(2) * log3_fac_lo != Fraction(11, 6) or Fraction(2) * log3_fac_hi != Fraction(8, 3):
        raise VerificationError("ORACLE_LOG_FAIL", "log9 factorization bracket mismatch")
    u3 = Fraction(3 - 1, 3 + 1)
    log3_lo, log3_hi = _atanh_lower(u3, 2), _atanh_upper(u3, 2)
    if log3_lo != Fraction(263, 240) or log3_hi != Fraction(923, 840):
        raise VerificationError("ORACLE_LOG_FAIL", f"log3 bracket mismatch: [{log3_lo}, {log3_hi}]")
    for x in (Fraction(1, 5), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(7, 3)):
        if (x + 2) ** 3 - 27 * x != (x - 1) ** 2 * (x + 8):
            raise VerificationError("ORACLE_LOG_FAIL", f"Pinsker cubic failed at x={x}")
    p_bern = (Fraction(3, 4), Fraction(1, 4))
    q_bern = (Fraction(1, 2), Fraction(1, 2))
    l1_bern = sum(abs(pi - qi) for pi, qi in zip(p_bern, q_bern, strict=True))
    pk_bern = sum(
        Fraction(3) * (pi - qi) ** 2 / (2 * pi + 4 * qi)
        for pi, qi in zip(p_bern, q_bern, strict=True)
    )
    if l1_bern * l1_bern / 2 != Fraction(1, 8) or pk_bern != Fraction(9, 70) or not (Fraction(1, 8) < pk_bern):
        raise VerificationError("ORACLE_LOG_FAIL", "Bernoulli Pinsker witness mismatch")

    # 4. CycleRate (n=2..5 ring stationarity + saturation + discrete-time obstruction)
    ring_checks: dict[str, dict[str, str]] = {}
    for n in (2, 3, 4, 5):
        kp, km = Fraction(3), Fraction(1)
        pi_u = [Fraction(1, n)] * n
        check_ring_master_eq(kp, km, pi_u)
        j_mean = (kp - km) / n
        v_short = (kp + km) / (n * n)
        s_quad = Fraction(2) * (kp - km) ** 2 / (kp + km)
        if v_short * s_quad != Fraction(2) * j_mean * j_mean:
            raise VerificationError("ORACLE_TUR_FAIL", f"Ring n={n} saturation failed")
        check_continuous_factor2_tur(v_short, s_quad, j_mean)
        ring_checks[f"n={n}"] = {
            "mean_current": str(j_mean),
            "short_time_var": str(v_short),
            "sigma_quad": str(s_quad),
        }

    # Kolmogorov 3-cycle bidirectional detailed-balance constructive check
    w_db = [
        [Fraction(1), Fraction(2), Fraction(6)],
        [Fraction(1), Fraction(1), Fraction(3)],
        [Fraction(1), Fraction(1), Fraction(1)],
    ]
    pi_db = [w_db[0][i] / w_db[i][0] for i in range(3)]
    for i in range(3):
        for j in range(3):
            if pi_db[i] * w_db[i][j] != pi_db[j] * w_db[j][i]:
                raise VerificationError("ORACLE_TUR_FAIL", f"Kolmogorov DB converse mismatch at ({i},{j})")

    # Discrete-time obstruction check: p+ = 9/10, p- = 1/10, log9 in [11/6, 8/3] via 3=(3/2)^2*(4/3)
    p_plus, p_minus = Fraction(9, 10), Fraction(1, 10)
    mu_dt = p_plus - p_minus
    var_dt = Fraction(4) * p_plus * p_minus
    log9_upper = Fraction(2) * log3_fac_hi
    if var_dt + mu_dt * mu_dt != 1 or var_dt * (mu_dt * log9_upper) != Fraction(96, 125):
        raise VerificationError("ORACLE_TUR_FAIL", "Discrete-time obstruction arithmetic mismatch")
    if not (Fraction(96, 125) < Fraction(2) * mu_dt * mu_dt):
        raise VerificationError("ORACLE_TUR_FAIL", "Discrete-time obstruction strict bound failed")

    return {
        "passed": True,
        "tangent_algebra_gaps_checked": [str(g) for g in gaps],
        "bogomolny_chain_bps_energies": chain_bps_energies,
        "bogomolny_2d_abelian_higgs_verified": True,
        "bogomolny_poly2d_mixed_deriv_nonzero": True,
        "log2_bracket": [str(log2_lo), str(log2_hi)],
        "log2_width": str(log2_hi - log2_lo),
        "log3_bracket": [str(log3_lo), str(log3_hi)],
        "log9_factorization_bracket": [str(Fraction(2) * log3_fac_lo), str(log9_upper)],
        "bernoulli_pinsker_lhs": str(Fraction(1, 8)),
        "bernoulli_pinsker_kernel": str(pk_bern),
        "kolmogorov_converse_verified": True,
        "cycle_rate_rings": ring_checks,
        "discrete_time_tur_lhs_upper": str(Fraction(96, 125)),
        "discrete_time_tur_rhs_2mu2": str(Fraction(32, 25)),
    }


# ---------------------------------------------------------------------------
# Hygiene Scan (Recursive os.walk followlinks=False, 0 Leaks/Binaries/CRLF)
# ---------------------------------------------------------------------------


DERIVED_OUTPUT_FILES = frozenset({"STAGE1_VERDICT.json", "STAGE1_REPORT.md"})


def run_hygiene_check(pack_root: Path) -> dict[str, Any]:
    """Recursive fail-closed hygiene scan across the entire pack directory."""
    source_scanned = 0
    for cur_root, dirnames, filenames in os.walk(pack_root, followlinks=False):
        dirnames.sort()
        filenames.sort()
        cur_p = Path(cur_root)
        for d in dirnames:
            dp = cur_p / d
            if dp.is_symlink():
                raise VerificationError("SYMLINK_REJECTED", f"Symlink dir: {dp}")
            if d in (".lake", "__pycache__", ".pytest_cache"):
                raise VerificationError("HYGIENE_FORBIDDEN_DIR", f"Forbidden dir: {dp}")
        for f in filenames:
            fp = cur_p / f
            if fp.is_symlink():
                raise VerificationError("SYMLINK_REJECTED", f"Symlink file: {fp}")
            if fp.suffix.lower() in FORBIDDEN_EXTS:
                raise VerificationError("HYGIENE_FORBIDDEN_EXT", f"Forbidden artifact: {fp}")
            raw = _read_bytes_nofollow(fp)
            rel_posix = fp.relative_to(pack_root).as_posix()
            if rel_posix not in DERIVED_OUTPUT_FILES:
                source_scanned += 1
            if raw.startswith(b"\x7fELF"):
                raise VerificationError("HYGIENE_ELF_BINARY", f"ELF binary found: {fp}")
            if b"\r" in raw:
                raise VerificationError("CRLF_REJECTED", f"CR byte found: {fp}")
            try:
                text = raw.decode("utf-8")
            except UnicodeDecodeError as exc:
                raise VerificationError("UTF8_ERROR", f"Non-UTF8 file: {fp}") from exc
            for needle, label in LEAK_NEEDLES:
                if needle in text:
                    raise VerificationError("HYGIENE_PATH_LEAK", f"{label} leak in {fp}")
    return {"passed": True, "source_files_scanned": source_scanned}


# ---------------------------------------------------------------------------
# 22 Domain-Valid R5 Negative / Tamper Controls (Real Validators, Named Codes)
# ---------------------------------------------------------------------------


def _expect_error(code: str, fn: Any) -> dict[str, Any]:
    try:
        fn()
    except VerificationError as exc:
        if exc.code != code:
            raise VerificationError(
                "R5_WRONG_CODE", f"Expected error code {code!r}, got {exc.code!r}: {exc.message}"
            ) from exc
        return {"passed": True, "expected_code": code, "observed_code": exc.code}
    raise VerificationError("R5_CONTROL_NOT_REJECTED", f"Tamper control failed to raise {code!r}")


def run_r5_controls(lean_summary: dict[str, Any]) -> dict[str, Any]:
    """Execute 22 domain-valid R5 negative/tamper controls hitting real validators."""
    results: dict[str, dict[str, Any]] = {}
    sample_decls = [
        "PhysicsPack.RatQ.add_comm",
        "PhysicsPack.TangentAlgebra.jacobi_identity",
    ]

    # R5-01: Classical.choice rejected
    results["R5_01_FORBIDDEN_CLASSICAL_CHOICE"] = _expect_error(
        "FORBIDDEN_AXIOM",
        lambda: parse_axiom_audit_output(
            "'PhysicsPack.RatQ.add_comm' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'PhysicsPack.TangentAlgebra.jacobi_identity' does not depend on any axioms\n",
            sample_decls,
        ),
    )

    # R5-02: sorryAx / Lean.ofReduceBool rejected
    results["R5_02_FORBIDDEN_SORRY_AND_REDUCE_BOOL"] = _expect_error(
        "FORBIDDEN_AXIOM",
        lambda: parse_axiom_audit_output(
            "'PhysicsPack.RatQ.add_comm' depends on axioms: [sorryAx, Lean.ofReduceBool]\n"
            "'PhysicsPack.TangentAlgebra.jacobi_identity' does not depend on any axioms\n",
            sample_decls,
        ),
    )

    # R5-03: Missing decl in VerifyAxioms.lean rejected
    results["R5_03_MISSING_DECL_IN_VERIFY_AXIOMS"] = _expect_error(
        "DECL_COVERAGE_MISMATCH",
        lambda: validate_decl_coverage(sample_decls, sample_decls[:1]),
    )

    # R5-04: Duplicate decl in VerifyAxioms.lean rejected
    results["R5_04_DUPLICATE_DECL_IN_VERIFY_AXIOMS"] = _expect_error(
        "DECL_COVERAGE_MISMATCH",
        lambda: validate_decl_coverage(sample_decls, sample_decls + sample_decls[:1]),
    )

    # R5-05: Non-empty packages in lake-manifest.json rejected
    results["R5_05_NONEMPTY_LAKE_MANIFEST_PACKAGES"] = _expect_error(
        "NONEMPTY_PACKAGES",
        lambda: validate_lake_manifest({"name": "PhysicsPack", "packages": [{"name": "mathlib"}]}),
    )

    # R5-06: Forbidden [[require]] in lakefile.toml rejected
    results["R5_06_FORBIDDEN_LAKEFILE_REQUIRE"] = _expect_error(
        "LAKEFILE_SCHEMA_ERROR",
        lambda: validate_lakefile_toml(
            'name = "PhysicsPack"\nversion = "0.1.0"\ndefaultTargets = ["PhysicsPack"]\n'
            '[[lean_lib]]\nname = "PhysicsPack"\n[[require]]\nname = "mathlib"\n'
        ),
    )

    # R5-07: Nested-comment-evasion `sorry` + non-Init import rejected (and benign nested comment accepted)
    benign_nested = "/- outer /- sorry inside nested comment -/ still comment -/\ntheorem ok : True := trivial\n"
    scan_lean_source("benign_nested.lean", benign_nested)
    results["R5_07_FORBIDDEN_LEAN_SYNTAX_AND_IMPORT"] = _expect_error(
        "FORBIDDEN_LEAN_SYNTAX",
        lambda: scan_lean_source(
            "tamper.lean",
            "/- outer /- inner -/ -/\ntheorem bad : False := sorry\n",
        ),
    )
    results["R5_07B_FORBIDDEN_NON_INIT_IMPORT"] = _expect_error(
        "FORBIDDEN_IMPORT",
        lambda: scan_lean_source("tamper_imp.lean", "import Mathlib.Data.Rat.Basic\n"),
    )

    # R5-08: Strict JSON dup key, NaN, -0.0, underflow, and bool != int
    results["R5_08_STRICT_JSON_DUP_KEY"] = _expect_error(
        "STRICT_JSON_ERROR",
        lambda: parse_json_strict('{"a": 1, "a": 2}'),
    )
    results["R5_08B_STRICT_JSON_UNDERFLOW_AND_NEG_ZERO"] = _expect_error(
        "STRICT_JSON_ERROR",
        lambda: parse_json_strict('{"x": 1e-999}'),
    )
    if strict_json_eq(True, 1) or strict_json_eq(False, 0) or strict_json_eq(-0.0, 0.0):
        raise VerificationError("R5_STRICT_EQ_BROKEN", "strict_json_eq equated distinct JSON types/signs")

    # R5-09: Symlink traversal rejected by O_NOFOLLOW
    sym_dir = Path(tempfile.mkdtemp(prefix="physics_pack_r5_sym_"))
    os.chmod(sym_dir, 0o700)
    try:
        real_f = sym_dir / "real.txt"
        real_f.write_text("hello\n", encoding="utf-8")
        link_f = sym_dir / "link.txt"
        os.symlink(real_f, link_f)
        results["R5_09_SYMLINK_NOFOLLOW_REJECTION"] = _expect_error(
            "SYMLINK_REJECTED",
            lambda: _read_bytes_nofollow(link_f),
        )
    finally:
        shutil.rmtree(sym_dir, ignore_errors=False)

    # R5-10: Verdict / report tamper detection
    dummy_v = {"a": 1, "b": True}
    tampered_v = {"a": 2, "b": True}
    results["R5_10_VERDICT_TAMPER_DETECTION"] = _expect_error(
        "VERDICT_DRIFT",
        lambda: _assert_verdict_parity(dummy_v, tampered_v),
    )

    # R5-11: Live Lean 4.36.0 kernel rejects false theorem
    lean_bin = _find_executable("lean")
    bad_dir = Path(tempfile.mkdtemp(prefix="physics_pack_r5_lean_"))
    os.chmod(bad_dir, 0o700)
    try:
        bad_file = bad_dir / "BadProof.lean"
        bad_file.write_text("theorem bad_one_eq_two : (1 : Nat) = 2 := rfl\n", encoding="utf-8")
        proc_bad = subprocess.run(
            [os.fspath(lean_bin), os.fspath(bad_file)],
            cwd=os.fspath(bad_dir),
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        if proc_bad.returncode == 0:
            raise VerificationError("R5_LIVE_LEAN_FAILED", "Lean kernel unexpectedly accepted 1 = 2")
        results["R5_11_LIVE_LEAN_REJECTS_FALSE_PROOF"] = {
            "passed": True,
            "expected_code": "LIVE_LEAN_NONZERO_RC",
            "observed_code": f"RC_{proc_bad.returncode}",
        }
    finally:
        shutil.rmtree(bad_dir, ignore_errors=False)

    # R5-12: Discrete-time p+ = 9/10, p- = 1/10 violates continuous-time factor-2 TUR
    results["R5_12_DISCRETE_TIME_TUR_OBSTRUCTION"] = _expect_error(
        "DISCRETE_TUR_FACTOR2_VIOLATED",
        lambda: check_continuous_factor2_tur(
            Fraction(9, 25), Fraction(4, 5) * Fraction(8, 3), Fraction(4, 5)
        ),
    )

    # R5-13: Non-stationary distribution rejected by n=3 ring master equation
    results["R5_13_NON_STATIONARY_RING_REJECTED"] = _expect_error(
        "RING_NON_STATIONARY",
        lambda: check_ring_master_eq(Fraction(3), Fraction(1), [Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)]),
    )

    # R5-14: Non-BPS chain [1, 2, 4, 8] strictly exceeds Bogomolny bound
    non_bps_phi = [Fraction(1), Fraction(2), Fraction(4), Fraction(8)]
    non_bps_diffs = [non_bps_phi[i + 1] - non_bps_phi[i] for i in range(3)]
    non_bps_mids = [(non_bps_phi[i] + non_bps_phi[i + 1]) / 2 for i in range(3)]
    results["R5_14_NON_BPS_BOGOMOLNY_EXCESS"] = _expect_error(
        "BOGOMOLNY_NOT_SATURATED",
        lambda: check_bogomolny_saturation(non_bps_diffs, non_bps_mids),
    )

    # R5-15: Indented `Classical.em` bypass extracted by decl parser AND rejected by static scanner
    r1_evil_src = (
        "namespace X\n"
        "  theorem evil : (1 : Nat) = 1 ∨ ¬ ((1 : Nat) = 1) := Classical.em (1 = 1)\n"
        "end X\n"
    )
    if extract_public_lean_decls(r1_evil_src) != ["X.evil"]:
        raise VerificationError(
            "R5_DECL_EXTRACTOR_BROKEN",
            f"Indented decl missed: {extract_public_lean_decls(r1_evil_src)!r}",
        )
    results["R5_15_INDENTED_CLASSICAL_EM_BYPASS"] = _expect_error(
        "FORBIDDEN_LEAN_SYNTAX",
        lambda: scan_lean_source("PhysicsPack.lean", r1_evil_src),
    )

    # R5-16: Interpolated string `s!"{(sorry : Nat)}"` code is preserved & rejected (benign accepted)
    scan_lean_source("benign_interp.lean", 'def okMsg : String := s!"val = {1 + 1}"\n')
    _expect_error(
        "FORBIDDEN_LEAN_SYNTAX",
        lambda: scan_lean_source("tamper_nested_interp.lean", 'def bad2 : String := s!"{s!"{(sorry : Nat)}"}"\n'),
    )
    results["R5_16_INTERPOLATED_STRING_SORRY_BYPASS"] = _expect_error(
        "FORBIDDEN_LEAN_SYNTAX",
        lambda: scan_lean_source("tamper_interp.lean", 'def bad : String := s!"{(sorry : Nat)}"\n'),
    )

    # R5-17: `variable`/`include`, unauthorized/anonymous `instance`, and stray `PhysicsPack.lean` decl
    _expect_error(
        "FORBIDDEN_LEAN_SYNTAX",
        lambda: scan_lean_source("tamper_var.lean", "variable (h : False)\ntheorem t : True := trivial\n"),
    )
    _expect_error(
        "FORBIDDEN_LEAN_SYNTAX",
        lambda: scan_lean_source("tamper_inc.lean", "include h\n"),
    )
    _expect_error(
        "FORBIDDEN_LEAN_SYNTAX",
        lambda: scan_lean_source("PhysicsPack/LogBounds.lean", "instance instBad : Add Nat := ⟨Nat.add⟩\n"),
    )
    _expect_error(
        "FORBIDDEN_LEAN_SYNTAX",
        lambda: scan_lean_source("PhysicsPack/RatQ.lean", "instance instUnlisted : Add Nat := ⟨Nat.add⟩\n"),
    )
    _expect_error(
        "FORBIDDEN_LEAN_SYNTAX",
        lambda: scan_lean_source("tamper_open.lean", "open Nat in theorem sneaky : True := trivial\n"),
    )
    _expect_error(
        "FORBIDDEN_LEAN_SYNTAX",
        lambda: extract_public_lean_decls("open Nat in theorem sneaky : True := trivial\n"),
    )
    _expect_error(
        "FORBIDDEN_LEAN_SYNTAX",
        lambda: scan_lean_source("tamper_mutual.lean", "mutual\n  def a : Nat := 1\nend\n"),
    )
    _expect_error(
        "VERIFY_AXIOMS_SYNTAX",
        lambda: parse_verify_axioms_decls("import PhysicsPack\n#check Nat\n"),
    )
    stray_root_decls = extract_public_lean_decls("import PhysicsPack.RatQ\ntheorem sneaky : True := trivial\n")
    if stray_root_decls != ["sneaky"]:
        raise VerificationError("R5_ROOT_SCAN_BROKEN", f"Missed PhysicsPack.lean decl: {stray_root_decls!r}")
    results["R5_17_VARIABLE_INSTANCE_AND_ROOT_DECL"] = _expect_error(
        "DECL_COVERAGE_MISMATCH",
        lambda: validate_decl_coverage(sample_decls + stray_root_decls, sample_decls),
    )

    # R5-18: Live Lean 4.36.0 kernel rejects tampered/weakened milestone type signature
    ty_dir = Path(tempfile.mkdtemp(prefix="physics_pack_r5_typin_"))
    os.chmod(ty_dir, 0o700)
    try:
        ty_file = ty_dir / "BadTypePin.lean"
        ty_file.write_text(
            "theorem weak_milestone : True := trivial\n"
            "example : ∀ n : Nat, n = n := @weak_milestone\n",
            encoding="utf-8",
        )
        proc_ty_bad = subprocess.run(
            [os.fspath(lean_bin), os.fspath(ty_file)],
            cwd=os.fspath(ty_dir),
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        if proc_ty_bad.returncode == 0:
            raise VerificationError("R5_TYPE_PIN_FAILED", "Lean kernel unexpectedly accepted mismatched signature")
        results["R5_18_MILESTONE_TYPE_TAMPER_REJECTED"] = {
            "passed": True,
            "expected_code": "LIVE_LEAN_TYPE_NONZERO_RC",
            "observed_code": f"RC_{proc_ty_bad.returncode}",
        }
    finally:
        shutil.rmtree(ty_dir, ignore_errors=False)

    # R5-19: `module`, modified `public import`, multi-token `import`, mid-file & inline `import`
    for imp_src in (
        "module\nimport Init\n",
        "public import Init\n",
        "import Init Lean\n",
        "def a : Nat := 1\nimport Init\n",
        "def a : Nat := 1; import Init\n",
    ):
        _expect_error("FORBIDDEN_IMPORT", lambda s=imp_src: scan_lean_source("tamper_imp2.lean", s))
    results["R5_19_MODIFIED_MIDFILE_MULTI_IMPORT"] = _expect_error(
        "FORBIDDEN_IMPORT",
        lambda: scan_lean_source("tamper_imp_final.lean", "import Init Mathlib\n"),
    )

    # R5-20: Standalone `lean` warning format, symlinked script root, and full-env forbidden axiom
    if not _has_lean_diagnostic("Foo.lean:12:4: warning: declaration uses 'sorry'\n"):
        raise VerificationError("R5_DIAG_BROKEN", "Standalone lean warning format not detected")
    if _has_lean_diagnostic("'PhysicsPack.RatQ.add_comm' depends on axioms: [propext, Quot.sound]\n"):
        raise VerificationError("R5_DIAG_BROKEN", "False positive warning on clean axiom line")
    sym_root_dir = Path(tempfile.mkdtemp(prefix="physics_pack_r5_root_"))
    os.chmod(sym_root_dir, 0o700)
    try:
        real_scr = sym_root_dir / "real_v.py"
        real_scr.write_text("# ok\n", encoding="utf-8")
        link_scr = sym_root_dir / "link_v.py"
        os.symlink(real_scr, link_scr)
        _expect_error("SYMLINK_REJECTED", lambda: _validated_pack_root(os.fspath(link_scr)))
    finally:
        shutil.rmtree(sym_root_dir, ignore_errors=False)
    results["R5_20_STANDALONE_WARNING_AND_ENV_FORBIDDEN"] = _expect_error(
        "FORBIDDEN_AXIOM",
        lambda: _parse_env_audit_output(
            "FORBIDDEN PhysicsPack.Sneaky Classical.choice\n"
            "ENV_AUDIT_SUMMARY total=1 non_internal=1 zero_ax=0 propext=0 quot=0 forbidden=1 kind_mismatch=0\n"
        ),
    )

    # Confirm audited decl count from live Lean is strictly positive (non-vacuous sanity)
    if type(lean_summary["decl_coverage"]["public_decl_count"]) is not int or (
        lean_summary["decl_coverage"]["public_decl_count"] <= 0
    ):
        raise VerificationError("EMPTY_DECL_SET", "Zero public declarations audited")

    return {
        "passed": True,
        "total_controls": len(results),
        "passed_controls": sum(1 for r in results.values() if r.get("passed") is True),
        "controls": results,
    }


def _assert_verdict_parity(rederived: dict[str, Any], on_disk: dict[str, Any]) -> None:
    if not strict_json_eq(rederived, on_disk):
        raise VerificationError("VERDICT_DRIFT", "Rederived verdict differs from on-disk STAGE1_VERDICT.json")
    if canonical_json_bytes(rederived) != canonical_json_bytes(on_disk):
        raise VerificationError("VERDICT_DRIFT", "Canonical JSON byte mismatch")


# ---------------------------------------------------------------------------
# Verdict Construction & Deterministic Report Rendering
# ---------------------------------------------------------------------------


def build_verdict(pack_root: Path, include_r5: bool = True) -> dict[str, Any]:
    """Compute the complete deterministic verdict from disk + live Lean 4.36.0 verification."""
    lean_res = verify_lean_package_live(pack_root)
    oracle_res = run_exact_oracle_crosschecks()
    r5_res = run_r5_controls(lean_res) if include_r5 else {"passed": False, "skipped": True}
    hygiene_res = run_hygiene_check(pack_root)

    verifier_sha = _sha256_bytes(_read_bytes_nofollow(pack_root / "verify_physics_theorems.py"))

    gates = {
        "G1_PURE_INIT_LIVE_BUILD": (
            lean_res["lake_build_rc"] == 0
            and lean_res["lake_build_zero_warnings"] is True
            and lean_res["packages_count"] == 0
            and lean_res["toolchain"] == EXPECTED_TOOLCHAIN
        ),
        "G2_AXIOM_LEDGER_CONSTRUCTIVE": (
            lean_res["verify_axioms_rc"] == 0
            and lean_res["verify_axioms_stderr_empty"] is True
            and lean_res["decl_coverage"]["exact_1to1_match"] is True
            and lean_res["axiom_audit"]["passed"] is True
            and lean_res["axiom_audit"]["forbidden_axiom_count"] == 0
            and set(lean_res["axiom_audit"]["axioms_observed"]).issubset(PERMITTED_AXIOMS)
            and lean_res["full_env_axiom_audit"]["passed"] is True
            and lean_res["full_env_axiom_audit"]["env_forbidden_consts"] == 0
        ),
        "G3_MILESTONES_AND_TYPE_PINNING": (
            all(v["all_present"] is True for v in lean_res["milestone_coverage"].values())
            and lean_res["milestone_type_pinning"]["passed"] is True
            and lean_res["milestone_type_pinning"]["pinned_signature_count"] == len(MILESTONE_TYPE_SPECS)
            and lean_res["full_env_axiom_audit"]["env_milestone_kind_mismatches"] == 0
        ),
        "G4_EXACT_FRACTION_ORACLE_PARITY": oracle_res["passed"] is True,
        "G5_R5_CONTROLS_AND_HYGIENE": (
            r5_res.get("passed") is True
            and hygiene_res["passed"] is True
        ),
    }

    overall_pass = all(v is True for v in gates.values())
    verdict_core: dict[str, Any] = {
        "schema": SCHEMA_ID,
        "package": PACKAGE_NAME,
        "pack": PACK_ID,
        "overall_pass": overall_pass,
        "status": "PASS" if overall_pass else "FAIL",
        "axiom_verification_mode": lean_res["axiom_verification_mode"],
        "gate_verification_scope": lean_res["gate_verification_scope"],
        "gates": gates,
        "verifier_script_sha256": verifier_sha,
        "lean_verification": lean_res,
        "exact_oracle_crosschecks": oracle_res,
        "r5_controls": r5_res,
        "hygiene": hygiene_res,
    }
    payload_sha = _sha256_bytes(canonical_json_bytes(verdict_core))
    verdict = dict(verdict_core)
    verdict["payload_sha256"] = payload_sha
    return verdict


def render_stage1_report(verdict: dict[str, Any]) -> str:
    """Deterministically render STAGE1_REPORT.md purely from the verified verdict dict."""
    lv = verdict["lean_verification"]
    ax = lv["axiom_audit"]
    env_ax = lv["full_env_axiom_audit"]
    ty_pin = lv["milestone_type_pinning"]
    oc = verdict["exact_oracle_crosschecks"]
    r5 = verdict["r5_controls"]
    lines: list[str] = [
        f"# `{PACKAGE_NAME}` Pure-`Init` Lean 4.36.0 Physics Theorem Pack — Stage-1 Verification Report",
        "",
        f"- **Package:** `{PACKAGE_NAME}` (`{PACK_ID}`)",
        f"- **Status:** `{verdict['status']}` (`overall_pass = {verdict['overall_pass']}`)",
        f"- **Toolchain:** `{lv['toolchain']}` (`packages = []`, `0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`, `0` `native_decide`)",
        f"- **Verification Mode:** `{verdict['axiom_verification_mode']}` (`{verdict['gate_verification_scope']}`)",
        f"- **Payload SHA-256:** `{verdict['payload_sha256']}`",
        f"- **Verifier Script SHA-256:** `{verdict['verifier_script_sha256']}`",
        "",
        "## 1. Kill-Gate Summary",
        "",
        "| Gate | Result |",
        "|---|---|",
    ]
    for gname, gval in verdict["gates"].items():
        lines.append(f"| `{gname}` | `{'PASS' if gval else 'FAIL'}` |")

    lines.extend(
        [
            "",
            "## 2. Live Lean 4.36.0 Declaration & Axiom Ledger",
            "",
            f"- **Total Public Declarations Audited (1-to-1 `VerifyAxioms.lean`):** `{ax['audited_decl_count']}`",
            f"- **Zero-Axiom Public Declarations:** `{ax['zero_axiom_decl_count']}`",
            f"- **Full-Environment `Lean.collectAxioms` Constants (`PhysicsPack*`):** `{env_ax['env_total_consts']}` total (`{env_ax['env_non_internal_consts']}` non-internal, `{env_ax['env_zero_axiom_consts']}` zero-axiom, `{env_ax['env_forbidden_consts']}` forbidden, `{env_ax['env_milestone_kind_mismatches']}` milestone kind mismatches)",
            f"- **Live Kernel-Pinned Milestone Signatures:** `{ty_pin['pinned_signature_count']}` (`passed = {ty_pin['passed']}`)",
            f"- **Axioms Observed Across Entire Pack:** `{ax['axioms_observed']}` (public decl counts: `{ax['axiom_decl_counts']}`)",
            f"- **Forbidden Axioms (`Classical.choice`, `sorryAx`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`):** `{ax['forbidden_axiom_count']}`",
            "",
            "| Module | Public Decls | SHA-256 |",
            "|---|---:|---|",
        ]
    )
    for mod in LEAN_LIBRARY_FILES:
        lines.append(
            f"| `{mod}` | `{lv['module_decl_counts'][mod]}` | `{lv['lean_file_hashes'][mod]['sha256']}` |"
        )

    lines.extend(
        [
            "",
            "## 3. Formalized Mathematical Physics Modules",
            "",
            "1. **`TangentAlgebra.lean` (Kato Projection Algebra, Reduced Resolvent & Matrix Trace Invariance):** Exact noncommutative Lie commutator, Jacobi identity, Kato projection tangent algebra (`P D P = 0`, `[[D, P], P] = D`, uniqueness of off-diagonal lift), reduced-resolvent uniqueness & Sylvester adiabatic equation `[H, R D P - P D R] = D`, arbitrary-dimension `Mat n` over `RatQ` with finite-matrix trace cyclic & orthogonal invariance, explicit proof of `n = 1` projection collapse (`proj_n1_trivial`), and concrete non-degenerate `n = 2` Kato & `n = 3` Lie witnesses.",
            "2. **`Bogomolny.lean` (Finite-Lattice Splitting, 1D BPS Solitons & 2D Abelian-Higgs Identity):** Exact arbitrary-lattice Bogomolny splitting (`E = ||D_±||^2 ± Q >= |Q|`, saturation iff self-dual / anti-self-dual), arbitrary-length discrete 1D chain telescoping boundary charge (`Q = phi_n^2 - phi_0^2`) with exact BPS soliton family `phi_k = 3^k phi_0` (`n = 3 -> E = Q = 728`), and division-free 2D Abelian-Higgs Bogomolny identity over any `CommDerivRing` (zero decay hypotheses), witnessed by the genuine bivariate ring `Poly2D` (`RatQ[[x, y]]`) where `dx (dy phi1) = dy (dx phi1) != 0`, `magField != 0`, all four `covD* != 0`, `1 - |phi|^2 != 0`, `curlCurrent != 0`, and both `.pos`/`.neg` identities hold.",
            f"3. **`LogBounds.lean` (Constructive `LogModel`, Rational Enclosures & Gibbs/Pinsker Inequalities):** Formal Pure-`Init` `LogModel` interface (`log_one`, `log_mul`, `log_le_sub_one`, `archimedean_le`) with constructive Bernoulli-limit witness `canonicalLogModel : LogModel` (provable non-vacuity, `0` `Classical.choice`), universal secant bridges, exact weighted Cauchy-Schwarz over `RatQ`, end-to-end `LogModel` Padé `[1,1]` & `atanh` rational enclosures (`log 2 in [{oc['log2_bracket'][0]}, {oc['log2_bracket'][1]}]`, width `{oc['log2_width']}`; `log 3 in [{oc['log3_bracket'][0]}, {oc['log3_bracket'][1]}]`; `3 = (3/2)^2 * (4/3)` => `log 9 in [{oc['log9_factorization_bracket'][0]}, {oc['log9_factorization_bracket'][1]}]`), unconditional `LogModel` Gibbs & full Pinsker (`(1/2)||p-q||_1^2 <= sum 3(p_i-q_i)^2/(2p_i+4q_i) <= klDiv L p q`, zero free `hy` hypothesis), unconditional Jeffreys-Pinsker, and Bernoulli witness (`{oc['bernoulli_pinsker_lhs']} < {oc['bernoulli_pinsker_kernel']} <= klDiv L p q`).",
            f"4. **`CycleRate.lean` (Continuous/Discrete TUR & Bidirectional Kolmogorov Cycle Criterion):** Exact continuous-time quadratic & full two-step `LogModel` TUR (`2 <J>^2 <= V_d Sigma_quad <= V_d • Sigma_log` for every `L : LogModel`, zero free `y`), proved stationary distribution uniqueness `pi_i = 1/n` on arbitrary `n >= 2` uniform rings with ZERO baked `pi`, exact TUR saturation on every `n >= 2` ring, forward `kolmogorov_cycle_criterion` for arbitrary positive weights + bidirectional `kolmogorov_cycle_criterion_iff` for strictly positive rate matrices (`w i j > 0`) & telescoping potential invariance, PLUS exact discrete-time corrected identity `(Var_DT + mu^2) Sigma_quad = 2 mu^2` and unconditional strict factor-2 discrete-time obstruction over every `L : LogModel` (zero free `log9` parameter: `p+ = 9/10, p- = 1/10 => 0 < Sigma_DT` and `Var_DT • Sigma_DT <= {oc['discrete_time_tur_lhs_upper']} < {oc['discrete_time_tur_rhs_2mu2']} = 2 mu^2`).",
            "",
            "## 4. R5 Negative/Tamper Controls & Hygiene",
            "",
            f"- **R5 Controls Passed:** `{r5['passed_controls']} / {r5['total_controls']}`",
            f"- **Hygiene Source Files Scanned (+ sealed outputs):** `{verdict['hygiene']['source_files_scanned']}` (`0` `.lake/`, `0` `__pycache__/`, `0` ELF, `0` symlinks, `0` CRLF, `0` host-path leaks)",
            "",
            "| Control | Expected Code | Observed Code | Status |",
            "|---|---|---|---|",
        ]
    )
    for cname, cres in r5["controls"].items():
        lines.append(
            f"| `{cname}` | `{cres['expected_code']}` | `{cres['observed_code']}` | "
            f"`{'PASS' if cres['passed'] else 'FAIL'}` |"
        )
    lines.append("")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify Pure-Init Lean 4.36.0 Physics Theorem Pack (PhysicsPack)."
    )
    parser.add_argument("--write", action="store_true", help="Emit STAGE1_VERDICT.json and STAGE1_REPORT.md")
    parser.add_argument("--check", action="store_true", help="Rederive and strictly verify sealed outputs")
    parser.add_argument("--test", action="store_true", help="Execute full 22-control R5 tamper/negative suite")
    args = parser.parse_args(argv)

    if not (args.write or args.check or args.test):
        args.check = True
        args.test = True

    pack_root = _validated_pack_root(__file__)
    verdict_path = pack_root / "STAGE1_VERDICT.json"
    report_path = pack_root / "STAGE1_REPORT.md"

    verdict = build_verdict(pack_root, include_r5=True)
    report_md = render_stage1_report(verdict)

    if args.write:
        _atomic_write_text_nofollow(verdict_path, format_json_pretty(verdict))
        _atomic_write_text_nofollow(report_path, report_md)
        # Re-run hygiene including newly written files
        run_hygiene_check(pack_root)

    if args.check:
        on_disk_verdict = load_json_strict(verdict_path)
        if type(on_disk_verdict) is not dict or "payload_sha256" not in on_disk_verdict:
            raise VerificationError("VERDICT_DRIFT", "Missing payload_sha256 in on-disk verdict")
        disk_core = {k: v for k, v in on_disk_verdict.items() if k != "payload_sha256"}
        recomputed_disk_sha = _sha256_bytes(canonical_json_bytes(disk_core))
        if recomputed_disk_sha != on_disk_verdict["payload_sha256"]:
            raise VerificationError("VERDICT_DRIFT", "On-disk payload_sha256 self-check failed")
        _assert_verdict_parity(verdict, on_disk_verdict)

        on_disk_report = _read_text_lf_nofollow(report_path)
        if on_disk_report != report_md:
            raise VerificationError("REPORT_DRIFT", "On-disk STAGE1_REPORT.md differs from deterministic render")

    summary = {
        "schema": SCHEMA_ID,
        "status": verdict["status"],
        "overall_pass": verdict["overall_pass"],
        "payload_sha256": verdict["payload_sha256"],
        "public_decls": verdict["lean_verification"]["decl_coverage"]["public_decl_count"],
        "zero_axiom_decls": verdict["lean_verification"]["axiom_audit"]["zero_axiom_decl_count"],
        "env_total_consts": verdict["lean_verification"]["full_env_axiom_audit"]["env_total_consts"],
        "env_forbidden_consts": verdict["lean_verification"]["full_env_axiom_audit"]["env_forbidden_consts"],
        "pinned_milestone_types": verdict["lean_verification"]["milestone_type_pinning"]["pinned_signature_count"],
        "axioms_observed": verdict["lean_verification"]["axiom_audit"]["axioms_observed"],
        "r5_passed": verdict["r5_controls"]["passed_controls"],
        "r5_total": verdict["r5_controls"]["total_controls"],
        "hygiene_source_files_scanned": verdict["hygiene"]["source_files_scanned"],
        "checked": bool(args.check),
        "tested": bool(args.test),
        "wrote": bool(args.write),
    }
    sys.stdout.write(format_json_pretty(summary))
    return 0 if verdict["overall_pass"] else 1


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except VerificationError as exc:
        sys.stderr.write(f"VERIFICATION_ERROR {exc}\n")
        raise SystemExit(2) from exc
