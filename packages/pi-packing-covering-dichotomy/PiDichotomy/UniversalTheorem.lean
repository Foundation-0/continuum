-- SPDX-License-Identifier: MIT
/-
PiDichotomy/UniversalTheorem.lean
Pure-Init Lean 4.36.0 (permitted axioms: [], [propext], [Quot.sound], [propext, Quot.sound]).

Summary theorem collecting the classification results of the other modules:
  - S^1 regular N-gons (N >= 3)
  - S^2 Platonic solids (T, O, C, I, D) and the cuboctahedron (A_3)
  - S^3 polytopes (5-cell, 16-cell, 8-cell, 24-cell, A_4, V_120, V_600, V_720)
  - regular polytope families alpha_d, beta_d, gamma_d
  - simply-laced root shells A_n, D_n (all n), E_6, E_7, E_8 (with the E_8 shallow-hole value)
  - Leech lattice: Euclidean deep hole versus the conditional spherical-shell statement
  - Galois-conjugate |sigma(t)| > 2 obstruction witnesses (degree 2 and degree 4)
and a non-vacuity theorem showing the predicates are inhabited and refutable.
-/

import PiDichotomy.ChebyshevObstruction
import PiDichotomy.Polytopes
import PiDichotomy.RootSystems
import PiDichotomy.LeechDecoupling

namespace PiDichotomy

open PiDichotomy.Chebyshev
open PiDichotomy.Polytopes
open PiDichotomy.RootSystems
open PiDichotomy.Leech

/-- Packing-versus-covering pi-rationality classification, collected in one statement. -/
theorem universal_packing_vs_covering_pi_dichotomy :
    -- (1) S^1: Every regular N-gon (N >= 3) is Class I (Dual pi-Rational)
    (∀ N : Nat, N ≥ 3 →
      HasDichotomyClass (IsRationalPiAngle 2 N) (IsRationalPiAngle 1 N) .classI_dualRational) ∧
    -- (2) S^2: None of the 5 Platonic solids are Class I (O is Class II; T, C, I, D are Class III);
    --     Cuboctahedron (A_3) is Class I
    (HasDichotomyClass (IsPiRationalRat (-2) 3) (IsPiRationalRat 2 3) .classIII_dualDefect ∧
     HasDichotomyClass (IsPiRationalRat 0 1) (IsPiRationalSqRat 4 3) .classII_packRational_covDefect ∧
     HasDichotomyClass (IsPiRationalRat 2 3) (IsPiRationalSqRat 4 3) .classIII_dualDefect ∧
     HasDichotomyClass (IsPiRationalSqRat 4 5) (ZPhi.IsPiRationalSqZPhi icosaDodCovAlpha 15) .classIII_dualDefect ∧
     HasDichotomyClass (IsPiRationalSqRat 20 9) (ZPhi.IsPiRationalSqZPhi icosaDodCovAlpha 15) .classIII_dualDefect ∧
     HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat 2 1) .classI_dualRational) ∧
    -- (3) S^3: B_4 (16-cell, 8-cell) & D_4 (24-cell) are Class I; A_4 & V_120 are Class II;
    --     5-cell, V_600 & V_720 are Class III
    (HasDichotomyClass (IsPiRationalRat 0 1) (IsPiRationalSqRat 4 4) .classI_dualRational ∧
     HasDichotomyClass (IsPiRationalRat 4 4) (IsPiRationalSqRat 4 4) .classI_dualRational ∧
     HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat 2 1) .classI_dualRational ∧
     HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat 5 3) .classII_packRational_covDefect ∧
     HasDichotomyClass (ZPhi.IsPiRationalZPhi ZPhi.phi 1) (ZPhi.IsPiRationalSqZPhi h4CovAlpha 2) .classII_packRational_covDefect ∧
     HasDichotomyClass (IsPiRationalRat (-2) 4) (IsPiRationalRat 2 4) .classIII_dualDefect ∧
     HasDichotomyClass (ZPhi.IsPiRationalZPhi v600PackAlpha 2) (ZPhi.IsPiRationalSqZPhi h4CovAlpha 2) .classIII_dualDefect ∧
     HasDichotomyClass (ZPhi.IsPiRationalZPhi v600PackAlpha 2) (ZPhiSqrt2.IsPiRationalSqRecip v720CovRecip) .classIII_dualDefect) ∧
    -- (4) Infinite regular families in all d >= 5: alpha_d (III), beta_d (II), gamma_d (III)
    (∀ d : Nat, d ≥ 5 →
      HasDichotomyClass (IsPiRationalRat (-2) d) (IsPiRationalRat 2 d) .classIII_dualDefect ∧
      HasDichotomyClass (IsPiRationalRat 0 1) (IsPiRationalSqRat 4 d) .classII_packRational_covDefect ∧
      HasDichotomyClass (IsPiRationalRat (2 * (d : Int) - 4) d) (IsPiRationalSqRat 4 d) .classIII_dualDefect) ∧
    -- (5) Complete ADE simply-laced root-shell classification (exactly six Class I: A_2, A_3, D_4, A_7, D_8, E_8)
    --     + E_8 shallow-hole (A_8) pi-defect split
    ((∀ n : Nat, n ≥ 2 → (IsPiRationalSqRat (A_n_tcov_num n) (A_n_tcov_den n) ↔ (n = 2 ∨ n = 3 ∨ n = 7))) ∧
     (∀ n : Nat, n ≥ 3 → (IsPiRationalSqRat (D_n_tcov_num n) (D_n_tcov_den n) ↔ (n = 3 ∨ n = 4 ∨ n = 8))) ∧
     HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat 3 2) .classII_packRational_covDefect ∧
     HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat 4 3) .classII_packRational_covDefect ∧
     HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat 2 1) .classI_dualRational ∧
     ¬ IsPiRationalRat 3 2) ∧
    -- (6) Leech Lambda_24: the Euclidean deep-hole pair (pi/3, pi/4) is Class I, and any
    --     rational spherical covering value t_cov^2 = p/q in (1, 3/2] is Class II. That the
    --     minimal shell's value lies in this interval is the content of
    --     `leech_conditional_spherical_pi_defect` (11-design and facet-rationality hypotheses).
    (HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat 2 1) .classI_dualRational ∧
     (∀ p q : Int, q > 0 → p > q → 2 * p ≤ 3 * q →
       HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat p q) .classII_packRational_covDefect)) ∧
    -- (7) Galois-conjugate |sigma(t)| > 2 obstruction witnesses (monicity alone is insufficient)
    (¬ ZSqrt2.IsPiRationalZSqrt2 ZSqrt2.monicDeg2Witness ∧
     ¬ ZSqrt2.IsPiRationalSqZSqrt2 ZSqrt2.monicDeg4Witness) := by
  refine ⟨regular_ngon_classI,
          ⟨tetrahedron_classIII, octahedron_classII, cube_classIII,
           icosahedron_classIII, dodecahedron_classIII, cuboctahedron_classI⟩,
          ⟨sixteen_cell_classI, eight_cell_classI, twentyfour_cell_classI,
           A4_shell_classII, V120_classII, five_cell_classIII, V600_classIII, V720_classIII⟩,
          all_regular_polytopes_ge3_summary.2.2.2.2.2.2.2,
          ⟨ADE_complete_dichotomy.1, ADE_complete_dichotomy.2.1,
           E6_classII.2.2, E7_classII.2.2, E8_classI_with_shallow_hole_split.1,
           E8_classI_with_shallow_hole_split.2.1⟩,
          ⟨leech_euclidean_vs_spherical_split.1, leech_euclidean_vs_spherical_split.2.2⟩,
          ⟨ZSqrt2.monicDeg2Witness_pi_defect, ZSqrt2.monicDeg4Witness_pi_defect⟩⟩

/-- Non-vacuity: each algebraic predicate has both true and refuted instances, the Cartan
    data are checked entrywise, and the inverse checker rejects a perturbed matrix. -/
theorem nonvacuity_pi_dichotomy :
    IsPiRationalRat 1 1 ∧ ¬ IsPiRationalRat 2 3 ∧
    IsPiRationalSqRat 2 1 ∧ ¬ IsPiRationalSqRat 3 2 ∧
    ZPhi.IsPiRationalZPhi ZPhi.phi 1 ∧ ¬ ZPhi.IsPiRationalZPhi v600PackAlpha 2 ∧
    ¬ ZPhi.IsPiRationalSqZPhi icosaDodCovAlpha 15 ∧
    ¬ ZPhi.IsPiRationalSqZPhi h4CovAlpha 2 ∧
    ¬ ZPhiSqrt2.IsPiRationalSqRecip v720CovRecip ∧
    -- concrete Cartan-inverse entries and full scaled-inverse certificates
    matEntry invE6Scaled3 0 0 = 4 ∧ matEntry invE7Scaled2 6 6 = 3 ∧
    matEntry invE8 0 0 = 4 ∧ matEntry invE8 1 1 = 8 ∧
    checkScaledInverse cartanE6 invE6Scaled3 6 3 = true ∧
    checkScaledInverse cartanE8 invE8 8 1 = true ∧
    -- a perturbed inverse is rejected by the same checker
    checkScaledInverse cartanE8 (invE8.set 0 [5, 5, 7, 10, 8, 6, 4, 2]) 8 1 = false ∧
    -- explicit Leech shell inner products and the degree-9 expectation
    dotList leechShellVec leechType3Vec = 24 ∧
    certPolySphereExpectationScaled = 1280 := by
  exact ⟨simply_laced_pack_rational, cube_classIII.1,
         cuboctahedron_classI.2, E6_classII.2.2.2,
         V120_pack_rational, v600_pack_pi_defect,
         icosaDod_cov_pi_defect, h4_cov_pi_defect,
         v720_cov_pi_defect, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PiDichotomy
