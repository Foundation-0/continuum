-- SPDX-License-Identifier: MIT
/-
PiDichotomy/Polytopes.lean
Pure-Init Lean 4.36.0 (permitted axioms: [], [propext], [Quot.sound], [propext, Quot.sound]).

Packing-vs-covering pi-rationality classification of explicit polytope parameters:
  - S^1: regular N-gons (N >= 3). The angles 2*pi/N and pi/N are rational multiples of pi
    by construction; this is recorded as an exact rational-angle specification
    (`IsRationalPiAngle`), with N = 3, 4, 6 additionally checked through the
    Chebyshev predicate `IsPiRationalRat` / `IsPiRationalSqRat`.
  - Regular polytope families on S^{d-1} (d >= 2), parametrised by `t = 2 cos(theta)`:
      * simplex alpha_d:       Class I iff d = 2;        Class III for all d >= 3.
      * cross-polytope beta_d: Class I iff d in {2, 4};  Class II  for d = 3 or d >= 5.
      * hypercube gamma_d:     Class I iff d in {2, 4};  Class III for d = 3 or d >= 5.
  - S^2: the 5 Platonic solids (T, O, C, I, D) and the cuboctahedron (A_3 root shell).
  - S^3: 5-cell, 16-cell, 8-cell, 24-cell, A_4 root shell, 600-cell (V_120),
         120-cell (V_600) and V_720 = V_120 U V_600.
  - Summary for d >= 3: among the regular polytopes treated here, exactly the
    16-cell, the 8-cell and the 24-cell are Class I.

The packing/covering parameters (`p/q`, `Z[phi]` and `Z[phi, sqrt 2]` elements) are
inputs computed from explicit vertex coordinates by `verify_pi_dichotomy.py`; this
file proves the algebraic pi-rationality statements about those parameters.
-/

import PiDichotomy.ChebyshevObstruction

namespace PiDichotomy.Polytopes

open PiDichotomy.Chebyshev

/-- The four-way packing-vs-covering pi-rationality dichotomy classes. -/
inductive DichotomyClass where
  | classI_dualRational
  | classII_packRational_covDefect
  | classIII_dualDefect
  | classIV_packDefect_covRational
  deriving DecidableEq, Repr

/-- Canonical witness that a pair of predicates `(PackRat, CovRat)` falls into `cls`. -/
def HasDichotomyClass (PackRat CovRat : Prop) : DichotomyClass → Prop
  | .classI_dualRational           => PackRat ∧ CovRat
  | .classII_packRational_covDefect => PackRat ∧ ¬ CovRat
  | .classIII_dualDefect           => ¬ PackRat ∧ ¬ CovRat
  | .classIV_packDefect_covRational => ¬ PackRat ∧ CovRat

/-! ### Part 1: S^1 Regular N-gons (N >= 3): Class I -/

/-- Exact rational-angle specification: `IsRationalPiAngle a b` records an angle
    `theta = a * pi / b` with `b >= 3` and `0 < a <= b`, so `theta / pi = a / b` is
    rational *by definition*. No Chebyshev argument is involved; this predicate is
    only used for the S^1 polygons, whose angles are given as rational multiples of pi. -/
def IsRationalPiAngle (a b : Nat) : Prop := b ≥ 3 ∧ 0 < a ∧ a ≤ b

/-- A regular N-gon on S^1 (N >= 3) has packing angle `2*pi/N` and covering angle `pi/N`.
    Both are rational multiples of pi by the exact specification above, hence Class I. -/
theorem regular_ngon_classI (N : Nat) (hN : N ≥ 3) :
    HasDichotomyClass (IsRationalPiAngle 2 N) (IsRationalPiAngle 1 N) .classI_dualRational := by
  exact ⟨⟨hN, by omega, by omega⟩, ⟨hN, by omega, by omega⟩⟩

/-- Chebyshev cross-check for N = 3, 4, 6 through the algebraic predicates:
    `t_pack = 2 cos(2 pi / N)` is `-1, 0, 1` and `t_cov^2 = 4 cos^2(pi / N)` is `1, 2, 3`. -/
theorem regular_ngon_small_cases_chebyshev :
    (IsPiRationalRat (-1) 1 ∧ IsPiRationalSqRat 1 1) ∧
    (IsPiRationalRat 0 1 ∧ IsPiRationalSqRat 2 1) ∧
    (IsPiRationalRat 1 1 ∧ IsPiRationalSqRat 3 1) := by
  exact ⟨⟨⟨by omega, 3, by omega, Or.inl rfl⟩, ⟨by omega, 3, by omega, rfl⟩⟩,
         ⟨⟨by omega, 2, by omega, Or.inr rfl⟩, ⟨by omega, 4, by omega, rfl⟩⟩,
         ⟨⟨by omega, 3, by omega, Or.inr rfl⟩, ⟨by omega, 6, by omega, rfl⟩⟩⟩

/-! ### Part 2: All-d Regular Polytope Families (alpha_d, beta_d, gamma_d, d >= 2) -/

/-- Regular d-simplex `alpha_d` on `S^{d-1}` (`d >= 2`):
    `x_pack = -1/d => t_pack = -2/d`, `x_cov = 1/d => t_cov = 2/d`.
    Class I iff `d = 2`; Class III (Dual pi-Defect) for every `d >= 3`. -/
theorem simplex_pack_iff (d : Nat) (hd : d ≥ 2) :
    IsPiRationalRat (-2) (d : Int) ↔ d = 2 := by
  constructor
  · intro h
    by_cases h2 : d = 2
    · exact h2
    · exfalso
      apply not_piRationalRat_of_not_dvd (by omega : (d : Int) > 0) _ h
      rintro ⟨k, hk⟩
      by_cases hk0 : k = 0
      · rw [hk0] at hk; omega
      · by_cases hkp : k ≥ 1
        · have : (d : Int) * k ≥ (d : Int) * 1 := Int.mul_le_mul_of_nonneg_left hkp (by omega)
          omega
        · have hkm : k ≤ -1 := by omega
          have : (d : Int) * k ≤ (d : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hkm (by omega)
          omega
  · intro h2; rw [h2]
    exact ⟨by omega, 3, by omega, Or.inl rfl⟩

theorem simplex_cov_iff (d : Nat) (hd : d ≥ 2) :
    IsPiRationalRat 2 (d : Int) ↔ d = 2 := by
  constructor
  · intro h
    by_cases h2 : d = 2
    · exact h2
    · exfalso
      apply not_piRationalRat_of_not_dvd (by omega : (d : Int) > 0) _ h
      rintro ⟨k, hk⟩
      by_cases hkp : k ≥ 1
      · have : (d : Int) * k ≥ (d : Int) * 1 := Int.mul_le_mul_of_nonneg_left hkp (by omega)
        omega
      · have hkn : k ≤ 0 := by omega
        have : (d : Int) * k ≤ (d : Int) * 0 := Int.mul_le_mul_of_nonneg_left hkn (by omega)
        omega
  · intro h2; rw [h2]
    exact ⟨by omega, 3, by omega, Or.inr rfl⟩

theorem simplex_dichotomy (d : Nat) (hd : d ≥ 2) :
    (d = 2 → HasDichotomyClass (IsPiRationalRat (-2) d) (IsPiRationalRat 2 d) .classI_dualRational) ∧
    (d ≥ 3 → HasDichotomyClass (IsPiRationalRat (-2) d) (IsPiRationalRat 2 d) .classIII_dualDefect) := by
  constructor
  · intro h2; exact ⟨(simplex_pack_iff d hd).mpr h2, (simplex_cov_iff d hd).mpr h2⟩
  · intro h3
    exact ⟨fun hp => by have := (simplex_pack_iff d hd).mp hp; omega,
           fun hc => by have := (simplex_cov_iff d hd).mp hc; omega⟩

/-- Cross-polytope `beta_d` (`2d` vertices `±e_i` on `S^{d-1}`, `d >= 2`):
    `x_pack = 0 => t_pack = 0` (always pi-rational: `theta_pack = pi/2`),
    `x_cov = 1/sqrt(d) => t_cov^2 = 4/d`.
    Class I iff `d ∈ {2, 4}`; Class II for `d = 3` and all `d >= 5`. -/
theorem cross_polytope_pack_rational : IsPiRationalRat 0 1 :=
  ⟨by omega, 2, by omega, Or.inr rfl⟩

theorem four_dvd_iff_d (d : Nat) (hd : d ≥ 2) :
    ((d : Int) ∣ 4) ↔ (d = 2 ∨ d = 4) := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hk0 : k ≤ 0
    · have : (d : Int) * k ≤ (d : Int) * 0 := Int.mul_le_mul_of_nonneg_left hk0 (by omega)
      omega
    · by_cases hk1 : k = 1
      · rw [hk1] at hk; right; omega
      · by_cases hk2 : k = 2
        · rw [hk2] at hk; left; omega
        · have hk3 : k ≥ 3 := by omega
          have : (d : Int) * k ≥ 2 * 3 := Int.mul_le_mul (by omega) hk3 (by omega) (by omega)
          omega
  · rintro (rfl | rfl)
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

theorem cross_polytope_cov_iff (d : Nat) (hd : d ≥ 2) :
    IsPiRationalSqRat 4 (d : Int) ↔ (d = 2 ∨ d = 4) := by
  constructor
  · intro h
    by_cases hdiv : (d : Int) ∣ 4
    · exact (four_dvd_iff_d d hd).mp hdiv
    · exact False.elim (not_piRationalSq_of_not_dvd (by omega) hdiv h)
  · rintro (rfl | rfl)
    · -- d = 2: t_cov^2 = 4/2 = 2 (theta_cov = pi/4): C_4(0) = 2
      exact ⟨by omega, 4, by omega, rfl⟩
    · -- d = 4: t_cov^2 = 4/4 = 1 (theta_cov = pi/3): C_3(-1) = 2
      exact ⟨by omega, 3, by omega, rfl⟩

theorem cross_polytope_dichotomy (d : Nat) (hd : d ≥ 2) :
    ((d = 2 ∨ d = 4) →
      HasDichotomyClass (IsPiRationalRat 0 1) (IsPiRationalSqRat 4 d) .classI_dualRational) ∧
    ((d = 3 ∨ d ≥ 5) →
      HasDichotomyClass (IsPiRationalRat 0 1) (IsPiRationalSqRat 4 d) .classII_packRational_covDefect) := by
  constructor
  · intro h24; exact ⟨cross_polytope_pack_rational, (cross_polytope_cov_iff d hd).mpr h24⟩
  · intro hother
    refine ⟨cross_polytope_pack_rational, fun hc => ?_⟩
    have := (cross_polytope_cov_iff d hd).mp hc
    omega

/-- Hypercube `gamma_d` (`2^d` vertices `(±1)^d / sqrt(d)` on `S^{d-1}`, `d >= 2`):
    `x_pack = (d - 2)/d => t_pack = (2d - 4)/d`, `x_cov = 1/sqrt(d) => t_cov^2 = 4/d`.
    Class I iff `d ∈ {2, 4}`; Class III (dual pi-defect) for `d = 3` and all `d >= 5`. -/
theorem hypercube_pack_iff (d : Nat) (hd : d ≥ 2) :
    IsPiRationalRat (2 * (d : Int) - 4) (d : Int) ↔ (d = 2 ∨ d = 4) := by
  constructor
  · intro h
    by_cases hdiv : (d : Int) ∣ (2 * (d : Int) - 4)
    · have hd4 : (d : Int) ∣ 4 := by
        have h2d : (d : Int) ∣ 2 * (d : Int) := ⟨2, Int.mul_comm _ _⟩
        have hsub := Int.dvd_sub h2d hdiv
        have heq : 2 * (d : Int) - (2 * (d : Int) - 4) = 4 := by omega
        rwa [heq] at hsub
      exact (four_dvd_iff_d d hd).mp hd4
    · exact False.elim (not_piRationalRat_of_not_dvd (by omega) hdiv h)
  · rintro (rfl | rfl)
    · -- d = 2: t_pack = 0/2 = 0 (pi/2)
      exact ⟨by omega, 2, by omega, Or.inr rfl⟩
    · -- d = 4: t_pack = 4/4 = 1 (pi/3)
      exact ⟨by omega, 3, by omega, Or.inr rfl⟩

theorem hypercube_dichotomy (d : Nat) (hd : d ≥ 2) :
    ((d = 2 ∨ d = 4) →
      HasDichotomyClass (IsPiRationalRat (2 * (d : Int) - 4) d) (IsPiRationalSqRat 4 d) .classI_dualRational) ∧
    ((d = 3 ∨ d ≥ 5) →
      HasDichotomyClass (IsPiRationalRat (2 * (d : Int) - 4) d) (IsPiRationalSqRat 4 d) .classIII_dualDefect) := by
  constructor
  · intro h24
    exact ⟨(hypercube_pack_iff d hd).mpr h24, (cross_polytope_cov_iff d hd).mpr h24⟩
  · intro hother
    refine ⟨fun hp => by have := (hypercube_pack_iff d hd).mp hp; omega,
            fun hc => by have := (cross_polytope_cov_iff d hd).mp hc; omega⟩

/-! ### Part 3: All 5 Platonic Solids on S^2 + Cuboctahedron (A_3) -/

/-- Tetrahedron `T = alpha_3`: `t_pack = -2/3`, `t_cov = 2/3` — Class III (Dual pi-Defect). -/
theorem tetrahedron_classIII :
    HasDichotomyClass (IsPiRationalRat (-2) 3) (IsPiRationalRat 2 3) .classIII_dualDefect :=
  (simplex_dichotomy 3 (by omega)).2 (by omega)

/-- Octahedron `O = beta_3`: `t_pack = 0` (`pi/2`), `t_cov^2 = 4/3` — Class II. -/
theorem octahedron_classII :
    HasDichotomyClass (IsPiRationalRat 0 1) (IsPiRationalSqRat 4 3) .classII_packRational_covDefect :=
  (cross_polytope_dichotomy 3 (by omega)).2 (Or.inl rfl)

/-- Cube `C = gamma_3`: `t_pack = 2/3`, `t_cov^2 = 4/3` — Class III (Dual pi-Defect). -/
theorem cube_classIII :
    HasDichotomyClass (IsPiRationalRat 2 3) (IsPiRationalSqRat 4 3) .classIII_dualDefect :=
  (hypercube_dichotomy 3 (by omega)).2 (Or.inl rfl)

/-- Icosahedron & Dodecahedron shared covering parameter in `Z[phi]`:
    `x_cov^2 = (5 + 2*sqrt(5))/15`, so `t_cov^2 = (20 + 8*sqrt(5))/15 = (12 + 16*phi)/15`.
    Minimal polynomial: `45 * u^2 - 120 * u + 16 = 0` (`45 t^4 - 120 t^2 + 16 = 0`). -/
def icosaDodCovAlpha : ZPhi := ⟨12, 16⟩

theorem icosaDodCovAlpha_minpoly :
    ZPhi.ofInt 45 * (icosaDodCovAlpha * icosaDodCovAlpha) -
    ZPhi.ofInt (120 * 15) * icosaDodCovAlpha + ZPhi.ofInt (16 * 15 * 15) = ZPhi.zero := rfl

theorem icosaDodCovAlpha_norm : icosaDodCovAlpha.norm = 80 := rfl

theorem icosaDod_cov_pi_defect : ¬ ZPhi.IsPiRationalSqZPhi icosaDodCovAlpha 15 :=
  ZPhi.not_piRationalSqZPhi_of_norm_coprime (d := 3) (by omega) ⟨5, rfl⟩ (by decide)

/-- Icosahedron `I`: `t_pack^2 = 4/5` (`5 t^2 - 4 = 0`), `t_cov^2 = (12 + 16*phi)/15` — Class III. -/
theorem icosahedron_classIII :
    HasDichotomyClass (IsPiRationalSqRat 4 5) (ZPhi.IsPiRationalSqZPhi icosaDodCovAlpha 15)
      .classIII_dualDefect := by
  exact ⟨not_piRationalSq_of_not_dvd (by omega) (by decide), icosaDod_cov_pi_defect⟩

/-- Dodecahedron `D`: `t_pack^2 = 20/9` (`9 t^2 - 20 = 0`), `t_cov^2 = (12 + 16*phi)/15` — Class III. -/
theorem dodecahedron_classIII :
    HasDichotomyClass (IsPiRationalSqRat 20 9) (ZPhi.IsPiRationalSqZPhi icosaDodCovAlpha 15)
      .classIII_dualDefect := by
  exact ⟨not_piRationalSq_of_not_dvd (by omega) (by decide), icosaDod_cov_pi_defect⟩

/-- Cuboctahedron (`A_3 = D_3` root shell, 12 vertices on `S^2`):
    `t_pack = 1` (`theta_pack = pi/3`), `t_cov^2 = 2` (`theta_cov = pi/4`) — Class I. -/
theorem cuboctahedron_classI :
    HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat 2 1) .classI_dualRational := by
  exact ⟨⟨by omega, 3, by omega, Or.inr rfl⟩, ⟨by omega, 4, by omega, rfl⟩⟩

/-- None of the 5 Platonic solids on S^2 are Class I. -/
theorem no_platonic_solid_is_classI :
    ¬ (IsPiRationalRat (-2) 3 ∧ IsPiRationalRat 2 3) ∧
    ¬ (IsPiRationalRat 0 1 ∧ IsPiRationalSqRat 4 3) ∧
    ¬ (IsPiRationalRat 2 3 ∧ IsPiRationalSqRat 4 3) ∧
    ¬ (IsPiRationalSqRat 4 5 ∧ ZPhi.IsPiRationalSqZPhi icosaDodCovAlpha 15) ∧
    ¬ (IsPiRationalSqRat 20 9 ∧ ZPhi.IsPiRationalSqZPhi icosaDodCovAlpha 15) := by
  refine ⟨fun h => tetrahedron_classIII.1 h.1,
          fun h => octahedron_classII.2 h.2,
          fun h => cube_classIII.1 h.1,
          fun h => icosahedron_classIII.1 h.1,
          fun h => dodecahedron_classIII.1 h.1⟩

/-! ### Part 4: S^3 Polytopes (`5-cell`, `16-cell`, `8-cell`, `24-cell`, `A_4`, `V_120`, `V_600`, `V_720`) -/

/-- 5-cell (`alpha_4`): `t_pack = -1/2`, `t_cov = 1/2` — Class III. -/
theorem five_cell_classIII :
    HasDichotomyClass (IsPiRationalRat (-2) 4) (IsPiRationalRat 2 4) .classIII_dualDefect :=
  (simplex_dichotomy 4 (by omega)).2 (by omega)

/-- `B_4` 16-cell (`beta_4`): `t_pack = 0` (`pi/2`), `t_cov^2 = 1` (`pi/3`) — Class I. -/
theorem sixteen_cell_classI :
    HasDichotomyClass (IsPiRationalRat 0 1) (IsPiRationalSqRat 4 4) .classI_dualRational :=
  (cross_polytope_dichotomy 4 (by omega)).1 (Or.inr rfl)

/-- `B_4` 8-cell / Tesseract (`gamma_4`): `t_pack = 1` (`pi/3`), `t_cov^2 = 1` (`pi/3`) — Class I. -/
theorem eight_cell_classI :
    HasDichotomyClass (IsPiRationalRat 4 4) (IsPiRationalSqRat 4 4) .classI_dualRational :=
  (hypercube_dichotomy 4 (by omega)).1 (Or.inr rfl)

/-- `D_4` 24-cell: `t_pack = 1` (`pi/3`), `t_cov^2 = 2` (`pi/4`) — Class I. -/
theorem twentyfour_cell_classI :
    HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat 2 1) .classI_dualRational :=
  cuboctahedron_classI

/-- `A_4` root shell on `S^3` (20 roots): `t_pack = 1` (`pi/3`), `t_cov^2 = 5/3` — Class II. -/
theorem A4_shell_classII :
    HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat 5 3) .classII_packRational_covDefect := by
  exact ⟨⟨by omega, 3, by omega, Or.inr rfl⟩, not_piRationalSq_of_not_dvd (by omega) (by decide)⟩

/-- 600-cell `V_120` packing: `x_pack = phi/2 => t_pack = phi` (`theta_pack = pi/5`, `C_5(phi) = -2`). -/
theorem V120_pack_rational : ZPhi.IsPiRationalZPhi ZPhi.phi 1 :=
  ⟨by omega, 5, by omega, Or.inr rfl⟩

/-- 600-cell / 120-cell shared covering parameter in `Z[phi]`:
    `x_cov = (3 + sqrt(5))/(4*sqrt(2))`, `t_cov^2 = (7 + 3*sqrt(5))/4 = (2 + 3*phi)/2`.
    Minimal polynomial: `4 u^2 - 14 u + 1 = 0` (`4 t^4 - 14 t^2 + 1 = 0`). -/
def h4CovAlpha : ZPhi := ⟨2, 3⟩

theorem h4CovAlpha_minpoly :
    ZPhi.ofInt 4 * (h4CovAlpha * h4CovAlpha) -
    ZPhi.ofInt (14 * 2) * h4CovAlpha + ZPhi.ofInt (1 * 2 * 2) = ZPhi.zero := rfl

theorem h4CovAlpha_norm : h4CovAlpha.norm = 1 := rfl

theorem h4_cov_pi_defect : ¬ ZPhi.IsPiRationalSqZPhi h4CovAlpha 2 :=
  ZPhi.not_piRationalSqZPhi_of_norm_coprime (d := 2) (by omega) ⟨1, rfl⟩ (by decide)

/-- 600-cell `V_120` (120 vertices on `S^3`): Class II (`theta_pack = pi/5`, covering pi-defect). -/
theorem V120_classII :
    HasDichotomyClass (ZPhi.IsPiRationalZPhi ZPhi.phi 1) (ZPhi.IsPiRationalSqZPhi h4CovAlpha 2)
      .classII_packRational_covDefect :=
  ⟨V120_pack_rational, h4_cov_pi_defect⟩

/-- 120-cell `V_600` & `V_720` packing parameter in `Z[phi]`:
    `x_pack = (1 + 3*sqrt(5))/8`, `t_pack = (1 + 3*sqrt(5))/4 = (-1 + 3*phi)/2`.
    Minimal polynomial: `4 t^2 - 2 t - 11 = 0`. -/
def v600PackAlpha : ZPhi := ⟨-1, 3⟩

theorem v600PackAlpha_minpoly :
    ZPhi.ofInt 4 * (v600PackAlpha * v600PackAlpha) -
    ZPhi.ofInt (2 * 2) * v600PackAlpha - ZPhi.ofInt (11 * 2 * 2) = ZPhi.zero := rfl

theorem v600PackAlpha_norm : v600PackAlpha.norm = -11 := rfl

theorem v600_pack_pi_defect : ¬ ZPhi.IsPiRationalZPhi v600PackAlpha 2 :=
  ZPhi.not_piRationalZPhi_of_norm_coprime (d := 2) (by omega) ⟨1, rfl⟩ (by decide)

/-- 120-cell `V_600` (600 vertices on `S^3`): Class III (Dual pi-Defect). -/
theorem V600_classIII :
    HasDichotomyClass (ZPhi.IsPiRationalZPhi v600PackAlpha 2) (ZPhi.IsPiRationalSqZPhi h4CovAlpha 2)
      .classIII_dualDefect :=
  ⟨v600_pack_pi_defect, h4_cov_pi_defect⟩

/-- `V_720 = V_120 U V_600` covering reciprocal algebraic integer in `Z[phi, sqrt(2)]`:
    At the global covering vertex (`V-E` bisector, 1 vertex of `V_120` + 5 of `V_600`),
    `w = 1 / t_cov^2 = ||y||^2 / 4 = (7 - phi) + (-2 - phi)*sqrt(2) ∈ Z[phi, sqrt(2)]`,
    with minimal polynomial `w^4 - 26 w^3 + 221 w^2 - 626 w + 151 = 0` and prime norm `N(w) = 151`.
    Equivalently `u = t_cov^2` satisfies `151 u^4 - 626 u^3 + 221 u^2 - 26 u + 1 = 0`. -/
def v720CovRecip : ZPhiSqrt2 := ⟨⟨7, -1⟩, ⟨-2, -1⟩⟩

theorem v720CovRecip_minpoly :
    v720CovRecip ^ 4 - ZPhiSqrt2.ofInt 26 * v720CovRecip ^ 3 +
    ZPhiSqrt2.ofInt 221 * v720CovRecip ^ 2 - ZPhiSqrt2.ofInt 626 * v720CovRecip +
    ZPhiSqrt2.ofInt 151 = ZPhiSqrt2.zero := rfl

theorem v720CovRecip_norm : v720CovRecip.norm = 151 := rfl

theorem v720_cov_pi_defect : ¬ ZPhiSqrt2.IsPiRationalSqRecip v720CovRecip :=
  ZPhiSqrt2.not_piRationalSqRecip_of_nonunit (by decide) (by decide)

/-- `V_720 = V_120 U V_600` (720 vertices on `S^3`): Class III (Dual pi-Defect). -/
theorem V720_classIII :
    HasDichotomyClass (ZPhi.IsPiRationalZPhi v600PackAlpha 2)
      (ZPhiSqrt2.IsPiRationalSqRecip v720CovRecip) .classIII_dualDefect :=
  ⟨v600_pack_pi_defect, v720_cov_pi_defect⟩

/-! ### Part 5: Complete Regular Polytope Classification in all Dimensions d >= 3 -/

/-- Regular polytope summary for `d >= 3` (the 5 Platonic solids on S^2, the six regular
    4-polytopes on S^3, and the families `alpha_d, beta_d, gamma_d` for `d >= 5`):
    - Class I: 16-cell `beta_4`, 8-cell `gamma_4`, 24-cell.
    - Class II: `beta_d` for `d = 3` (octahedron) and `d >= 5`, and the 600-cell `V_120`.
    - Class III: `alpha_d` for `d >= 3` (including the 5-cell), `gamma_d` for `d = 3` and
      `d >= 5`, icosahedron, dodecahedron, and the 120-cell `V_600`. -/
theorem all_regular_polytopes_ge3_summary :
    -- Class I on S^3: 16-cell, 8-cell, 24-cell
    HasDichotomyClass (IsPiRationalRat 0 1) (IsPiRationalSqRat 4 4) .classI_dualRational ∧
    HasDichotomyClass (IsPiRationalRat 4 4) (IsPiRationalSqRat 4 4) .classI_dualRational ∧
    HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat 2 1) .classI_dualRational ∧
    -- No Platonic solid on S^2 is Class I
    (¬ (IsPiRationalRat (-2) 3 ∧ IsPiRationalRat 2 3) ∧
     ¬ (IsPiRationalRat 0 1 ∧ IsPiRationalSqRat 4 3) ∧
     ¬ (IsPiRationalRat 2 3 ∧ IsPiRationalSqRat 4 3) ∧
     ¬ (IsPiRationalSqRat 4 5 ∧ ZPhi.IsPiRationalSqZPhi icosaDodCovAlpha 15) ∧
     ¬ (IsPiRationalSqRat 20 9 ∧ ZPhi.IsPiRationalSqZPhi icosaDodCovAlpha 15)) ∧
    -- The remaining regular 4-polytopes: 5-cell (III), 600-cell V_120 (II), 120-cell V_600 (III)
    HasDichotomyClass (IsPiRationalRat (-2) 4) (IsPiRationalRat 2 4) .classIII_dualDefect ∧
    HasDichotomyClass (ZPhi.IsPiRationalZPhi ZPhi.phi 1) (ZPhi.IsPiRationalSqZPhi h4CovAlpha 2)
      .classII_packRational_covDefect ∧
    HasDichotomyClass (ZPhi.IsPiRationalZPhi v600PackAlpha 2) (ZPhi.IsPiRationalSqZPhi h4CovAlpha 2)
      .classIII_dualDefect ∧
    -- The three infinite families in every dimension d >= 5
    (∀ d : Nat, d ≥ 5 →
      HasDichotomyClass (IsPiRationalRat (-2) d) (IsPiRationalRat 2 d) .classIII_dualDefect ∧
      HasDichotomyClass (IsPiRationalRat 0 1) (IsPiRationalSqRat 4 d) .classII_packRational_covDefect ∧
      HasDichotomyClass (IsPiRationalRat (2 * (d : Int) - 4) d) (IsPiRationalSqRat 4 d) .classIII_dualDefect) := by
  refine ⟨sixteen_cell_classI, eight_cell_classI, twentyfour_cell_classI,
          no_platonic_solid_is_classI, five_cell_classIII, V120_classII, V600_classIII,
          fun d hd => ?_⟩
  exact ⟨(simplex_dichotomy d (by omega)).2 (by omega),
         (cross_polytope_dichotomy d (by omega)).2 (Or.inr hd),
         (hypercube_dichotomy d (by omega)).2 (Or.inr hd)⟩

end PiDichotomy.Polytopes
