-- SPDX-License-Identifier: MIT
/-
CoxeterPiDichotomy/NonADECoxeter.lean
Pure-Init Lean 4.36.0 (permitted axioms: [], [propext], [Quot.sound], [propext, Quot.sound]).

Unconditional constructive-real (`TrigCReal.CReal`) root-shell packing-vs-covering pi-rationality
classification for ALL non-ADE irreducible finite Coxeter groups, combined with ADE (`PiDichotomyUpgrade`)
into the complete master theorem `all_irreducible_finite_coxeter_pi_dichotomy`:

  - `I_2(m)` (`m >= 3`) & `G_2 = I_2(6)`: Class I unconditionally (exact Voronoi midpoint `pi/(2m)`).
  - `B_n = C_n` (`n >= 2`, `2n^2` normalized roots on `S^{n-1}`):
      Class I iff `n in {2, 4, 8}`, Class II for every other `n >= 3`
      (exact global Weyl-chamber Voronoi lower bound + constructive attainment for ALL `n >= 2`).
  - `F_4` (`48` normalized roots on `S^3`):
      Class II unconditionally (`theta_pack = pi/4`, `cos(theta_cov) = (2 + sqrt 2)/4`,
      `4 cos^2 = (3 + 2 sqrt 2)/2`, `2 cos(2 theta_cov) = (-1 + 2 sqrt 2)/2`, norm `-7`,
      exact global Weyl-chamber Voronoi lower bound + constructive attainment + all 48 roots checked),
      contrasting directly with `D_4` (24-cell, Class I).
  - `H_3` (`30` normalized roots on `S^2`, icosidodecahedron):
      Class II unconditionally, with explicit geometric correction relative to draft notes:
        * True global deep hole (12 regular pentagons, 5 touching roots):
            `4 cos^2(theta_pent) = (8 + 4 phi)/5` (`theta_pent ≈ 31.717 deg`), unconditionally pi-irrational.
        * Shallow hole (20 equilateral triangles, 3 touching roots):
            `4 cos^2(theta_tri) = (4 + 4 phi)/3` (`theta_tri ≈ 20.905 deg`), ALSO unconditionally pi-irrational.
        * Edge midpoint saddle (60 edges, 2 touching roots):
            `theta_edge = pi/10 = 18.000 deg` (`4 cos^2 = 2 + phi`), pi-rational.
        * Strict angle hierarchy proved on `CReal`: `pi/10 < theta_tri < theta_pent = theta_cov(H_3)`.
  - `H_4` (`120` normalized roots on `S^3`, 600-cell `V_120`):
      Class II unconditionally (`theta_pack = pi/5` full / `pi/10` half-angle, `4 cos^2(theta_cov) = (2 + 3 phi)/2`).
  - Master theorem `all_irreducible_finite_coxeter_pi_dichotomy`:
      Complete unconditional classification of EVERY irreducible finite Coxeter root shell
      (`A_n, B_n, C_n, D_n, E_6, E_7, E_8, F_4, G_2, H_3, H_4, I_2(m)`).
-/

import TrigCReal
import PiDichotomy
import CoxeterPiDichotomy.NonADECoxeterGeo
import CoxeterPiDichotomy.NonADECoxeterVoronoi
import CoxeterPiDichotomy.PiDichotomyUpgrade

namespace CoxeterPiDichotomy.NonADECoxeter

open TrigCReal
open PiDichotomy.Chebyshev
open PiDichotomy.Polytopes
open PiDichotomy.RootSystems
open CoxeterPiDichotomy.NonADECoxeterGeo
open CoxeterPiDichotomy.NonADECoxeterVoronoi
open CoxeterPiDichotomy.PiDichotomyUpgrade

/-! ### Part 0: Homogenized `ZSqrt2` Ring-Bridge onto `CReal` -/

private theorem powRing_zSqrt2PD_ofInt (q : Int) :
    ∀ n : Nat, powRing zSqrt2PDRingEmbed (ZSqrt2.ofInt q) n = ZSqrt2.ofInt (q ^ n)
  | 0 => by simp only [powRing, zSqrt2PDRingEmbed, Int.pow_zero]; rfl
  | n + 1 => by
    rw [powRing, powRing_zSqrt2PD_ofInt q n]
    change ZSqrt2.mul (ZSqrt2.ofInt (q ^ n)) (ZSqrt2.ofInt q) = ZSqrt2.ofInt (q ^ (n + 1))
    unfold ZSqrt2.mul ZSqrt2.ofInt
    simp only [Int.zero_mul, Int.mul_zero, Int.add_zero, Int.pow_succ]

private theorem chebHomRing_zSqrt2PD_eq (α : ZSqrt2) (q : Int) :
    ∀ n : Nat, chebHomRing zSqrt2PDRingEmbed n α (ZSqrt2.ofInt q) = chebZSqrt2Hom n α q
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    unfold chebHomRing chebZSqrt2Hom
    rw [chebHomRing_zSqrt2PD_eq α q (n + 1), chebHomRing_zSqrt2PD_eq α q n]
    have hqq : ZSqrt2.mul (ZSqrt2.ofInt q) (ZSqrt2.ofInt q) = ZSqrt2.ofInt (q * q) := by
      unfold ZSqrt2.mul ZSqrt2.ofInt; simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
    change ZSqrt2.sub (ZSqrt2.mul α (chebZSqrt2Hom (n + 1) α q))
      (ZSqrt2.mul (ZSqrt2.mul (ZSqrt2.ofInt q) (ZSqrt2.ofInt q)) (chebZSqrt2Hom n α q)) = _
    rw [hqq]; rfl

theorem isRealPiRational_implies_isPiRationalZSqrt2Hom {θ : CReal} {α : ZSqrt2} {q : Int}
    (hq : q > 0)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ) = embedZSqrt2PD α)
    (h : IsRealPiRational θ) : IsPiRationalZSqrt2Hom α q := by
  have hcos' : zSqrt2PDRingEmbed.toCReal (ZSqrt2.ofInt q) * (2 * cosCReal θ) =
      zSqrt2PDRingEmbed.toCReal α := by
    change embedZSqrt2PD (ZSqrt2.ofInt q) * (2 * cosCReal θ) = embedZSqrt2PD α
    rwa [embedZSqrt2PD_ofInt]
  obtain ⟨n, hn, hcheb⟩ := isRealPiRational_implies_chebHomRing zSqrt2PDRingEmbed hcos' h
  rw [chebHomRing_zSqrt2PD_eq, powRing_zSqrt2PD_ofInt] at hcheb
  have hrhs : zSqrt2PDRingEmbed.mul (zSqrt2PDRingEmbed.ofInt 2) (ZSqrt2.ofInt (q ^ n)) =
      ZSqrt2.ofInt (2 * q ^ n) := by
    change ZSqrt2.mul (ZSqrt2.ofInt 2) (ZSqrt2.ofInt (q ^ n)) = ZSqrt2.ofInt (2 * q ^ n)
    unfold ZSqrt2.mul ZSqrt2.ofInt; simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
  rw [hrhs] at hcheb
  exact ⟨hq, n, hn, Or.inl hcheb⟩

theorem isRealPiRational_implies_isPiRationalSqZSqrt2Hom {θ : CReal} {α : ZSqrt2} {q : Int}
    (hq : q > 0)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (4 * cosCReal θ * cosCReal θ) = embedZSqrt2PD α)
    (h : IsRealPiRational θ) : IsPiRationalSqZSqrt2Hom α q := by
  have hcos' : zSqrt2PDRingEmbed.toCReal (ZSqrt2.ofInt q) * (4 * cosCReal θ * cosCReal θ) =
      zSqrt2PDRingEmbed.toCReal α := by
    change embedZSqrt2PD (ZSqrt2.ofInt q) * (4 * cosCReal θ * cosCReal θ) = embedZSqrt2PD α
    rwa [embedZSqrt2PD_ofInt]
  obtain ⟨n, hn, hcheb⟩ := isRealPiRational_sq_implies_chebHomRing zSqrt2PDRingEmbed hcos' h
  rw [chebHomRing_zSqrt2PD_eq, powRing_zSqrt2PD_ofInt] at hcheb
  have h2q : zSqrt2PDRingEmbed.mul (zSqrt2PDRingEmbed.ofInt 2) (ZSqrt2.ofInt q) =
      ZSqrt2.ofInt (2 * q) := by
    change ZSqrt2.mul (ZSqrt2.ofInt 2) (ZSqrt2.ofInt q) = ZSqrt2.ofInt (2 * q)
    unfold ZSqrt2.mul ZSqrt2.ofInt; simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
  have hrhs : zSqrt2PDRingEmbed.mul (zSqrt2PDRingEmbed.ofInt 2) (ZSqrt2.ofInt (q ^ n)) =
      ZSqrt2.ofInt (2 * q ^ n) := by
    change ZSqrt2.mul (ZSqrt2.ofInt 2) (ZSqrt2.ofInt (q ^ n)) = ZSqrt2.ofInt (2 * q ^ n)
    unfold ZSqrt2.mul ZSqrt2.ofInt; simp only [Int.zero_mul, Int.mul_zero, Int.add_zero]
  rw [h2q, hrhs] at hcheb
  exact ⟨hq, n, hn, hcheb⟩

theorem not_realPiRational_of_sq_zsqrt2Hom_norm_coprime {θ : CReal} {α : ZSqrt2} {q d : Int}
    (hq : q > 0) (hd : d > 1) (hdq : d ∣ q)
    (hcop : Nat.gcd d.natAbs (zsqrt2Norm α).natAbs = 1)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (4 * cosCReal θ * cosCReal θ) = embedZSqrt2PD α) :
    ¬ IsRealPiRational θ := fun h =>
  not_piRationalSqZSqrt2Hom_of_norm_coprime hd hdq hcop
    (isRealPiRational_implies_isPiRationalSqZSqrt2Hom hq hcos h)

/-! ### Part 1: Dihedral Root Shells `I_2(m)` (`m >= 3`) and `G_2 = I_2(6)` — Class I -/

/-- Exact Voronoi optimality on the fundamental chamber `[0, pi/(2m)]` of `I_2(m)` (`m >= 3`):
    every point at angle `θ ∈ [0, pi/(2m)]` from its nearest root satisfies `cos(pi/(2m)) ≤ cos θ`,
    with equality attained at the sector midpoint `pi/(2m)`. -/
theorem I2_m_voronoi_optimal_creal (m : Nat) (hm : m ≥ 3) (θ : CReal)
    (h0 : (0 : CReal) ≤ θ) (hmid : θ ≤ piDiv (2 * m)) :
    cosCReal (piDiv (2 * m)) ≤ cosCReal θ :=
  cosCReal_antitone_on_0_pi h0 hmid (piDiv_le_pi (by omega))

/-- `I_2(m)` (`m >= 3`, `2m` roots on `S^1` spaced by `pi/m`):
    packing angle `pi/m`, covering radius `pi/(2m)` — unconditionally Class I on `CReal`. -/
theorem I2_m_creal_classI (m : Nat) (hm : m ≥ 3) :
    RealDichotomyClass (piDiv m) (piDiv (2 * m)) .classI_dualRational ∧
    (∀ θ : CReal, (0 : CReal) ≤ θ → θ ≤ piDiv (2 * m) →
      cosCReal (piDiv (2 * m)) ≤ cosCReal θ) :=
  ⟨⟨piDiv_nonneg (by omega), piDiv_le_pi (by omega),
    piDiv_nonneg (by omega), piDiv_le_pi (by omega),
    ⟨piDiv_isRealPiRational (by omega), piDiv_isRealPiRational (by omega)⟩⟩,
   fun θ h0 hmid => I2_m_voronoi_optimal_creal m hm θ h0 hmid⟩

/-- `G_2 = I_2(6)` (`12` normalized roots on `S^1`):
    packing angle `pi/6` (`2 cos(pi/6) = sqrt 3`), covering angle `pi/12`
    (`4 cos^2(pi/12) = 2 + sqrt 3`) — unconditionally Class I on `CReal`. -/
theorem G2_creal_classI :
    RealDichotomyClass (piDiv 6) (piDiv 12) .classI_dualRational ∧
    2 * cosCReal (piDiv 6) = sqrt3CReal ∧
    4 * cosCReal (piDiv 12) * cosCReal (piDiv 12) = 2 + sqrt3CReal :=
  ⟨(I2_m_creal_classI 6 (by decide)).1,
   two_mul_cosCReal_piDiv_six,
   four_cos_sq_piDiv_twelve⟩

/-! ### Part 2: Hyperoctahedral Root Shells `B_n = C_n` (`n >= 2`, `2n^2` roots on `S^{n-1}`) -/

/-- Exact `B_n = C_n` (`n >= 2`) constructive covering angle on `CReal`:
    - `n = 2` (`B_2 = I_2(4)`): bisector deep hole `pi/8` (`4 cos^2 = 2 + sqrt 2`).
    - `n >= 3`: diagonal deep hole `arccos(sqrt(2/n))` (`4 cos^2 = 8/n`). -/
def thetaCovBn (n : Nat) (hn : n ≥ 2) : CReal :=
  if h2 : n = 2 then piDiv 8
  else arccosSqRat 8 n (by omega) (by decide) (by omega)

/-- `B_2 = C_2 = I_2(4)` (`8` normalized roots on `S^1`):
    Class I unconditionally on `CReal`, tied directly to the global Weyl-chamber Voronoi bound
    and constructive attainment in `B_2_unit_sphere_covering_creal`. -/
theorem B_2_creal_classI :
    RealDichotomyClass (piDiv 4) (piDiv 8) .classI_dualRational ∧
    2 * cosCReal (piDiv 4) = sqrt2CReal ∧
    4 * cosCReal (piDiv 8) * cosCReal (piDiv 8) = 2 + sqrt2CReal ∧
    (∀ x1 x2 M : CReal, (0 : CReal) ≤ x2 → x2 ≤ x1 → x1 * x1 + x2 * x2 = 1 →
      x1 ≤ M → x1 + x2 ≤ sqrt2CReal * M →
      4 * cosCReal (piDiv 8) * cosCReal (piDiv 8) ≤ (4 : CReal) * (M * M)) := by
  refine ⟨⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide),
           piDiv_nonneg (by decide), piDiv_le_pi (by decide),
           ⟨piDiv_isRealPiRational (by decide), piDiv_isRealPiRational (by decide)⟩⟩,
          two_mul_cosCReal_piDiv_four,
          four_cos_sq_piDiv_eight,
          fun x1 x2 M hx2 h12 hunit hM1 hM2 => ?_⟩
  rw [four_cos_sq_piDiv_eight]
  exact B_2_unit_sphere_covering_creal.1 x1 x2 M hx2 h12 hunit hM1 hM2

/-- Exact `B_n = C_n` (`n >= 2`) covering pi-rationality characterization on `CReal`:
    `IsRealPiRational (thetaCovBn n hn) ↔ (n = 2 ∨ n = 4 ∨ n = 8)`. -/
theorem B_n_cov_creal_pi_rational_iff (n : Nat) (hn : n ≥ 2) :
    IsRealPiRational (thetaCovBn n hn) ↔ (n = 2 ∨ n = 4 ∨ n = 8) := by
  by_cases h2 : n = 2
  · subst h2
    have hcov : thetaCovBn 2 hn = piDiv 8 := by unfold thetaCovBn; simp only [↓reduceDIte]
    rw [hcov]
    exact ⟨fun _ => Or.inl rfl, fun _ => piDiv_isRealPiRational (by decide)⟩
  · have hn3 : n ≥ 3 := by omega
    unfold thetaCovBn
    simp only [h2, ↓reduceDIte]
    have hs := arccosSqRat_mul_spec 8 n (by omega) (by decide) (by omega)
    constructor
    · intro h
      have h48 := (B_n_cov_pi_rational_iff n hn3).mp
        (isRealPiRational_implies_isPiRationalSqRat (by omega) hs.2.2.2 h)
      rcases h48 with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (h2' | rfl | rfl)
      · exact False.elim h2'
      · have hcos1 : CReal.ofRat (RatQ.ofInt 1) *
            (4 * cosCReal (arccosSqRat 8 4 (by omega) (by decide) (by omega)) *
              cosCReal (arccosSqRat 8 4 (by omega) (by decide) (by omega))) =
            CReal.ofRat (RatQ.ofInt 2) := by
          apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 4)
          have hL : CReal.ofRat 4 * (CReal.ofRat (RatQ.ofInt 1) *
              (4 * cosCReal (arccosSqRat 8 4 (by omega) (by decide) (by omega)) *
                cosCReal (arccosSqRat 8 4 (by omega) (by decide) (by omega)))) =
              CReal.ofRat (RatQ.ofInt (4 : Nat)) *
              (4 * cosCReal (arccosSqRat 8 4 (by omega) (by decide) (by omega)) *
                cosCReal (arccosSqRat 8 4 (by omega) (by decide) (by omega))) := by
            rw [← CReal.mul_assoc]; rfl
          rw [hL, hs.2.2.2]
          change CReal.ofRat 8 = CReal.ofRat 4 * CReal.ofRat 2
          rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
        exact (niven_sq_rat_creal_iff hs.1 hs.2.1 (by omega) (by decide) hcos1).mpr
          ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩
      · have hcos1 : CReal.ofRat (RatQ.ofInt 1) *
            (4 * cosCReal (arccosSqRat 8 8 (by omega) (by decide) (by omega)) *
              cosCReal (arccosSqRat 8 8 (by omega) (by decide) (by omega))) =
            CReal.ofRat (RatQ.ofInt 1) := by
          apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 8)
          have hL : CReal.ofRat 8 * (CReal.ofRat (RatQ.ofInt 1) *
              (4 * cosCReal (arccosSqRat 8 8 (by omega) (by decide) (by omega)) *
                cosCReal (arccosSqRat 8 8 (by omega) (by decide) (by omega)))) =
              CReal.ofRat (RatQ.ofInt (8 : Nat)) *
              (4 * cosCReal (arccosSqRat 8 8 (by omega) (by decide) (by omega)) *
                cosCReal (arccosSqRat 8 8 (by omega) (by decide) (by omega))) := by
            rw [← CReal.mul_assoc]; rfl
          rw [hL, hs.2.2.2]
          change CReal.ofRat 8 = CReal.ofRat 8 * CReal.ofRat 1
          rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
        exact (niven_sq_rat_creal_iff hs.1 hs.2.1 (by omega) (by decide) hcos1).mpr
          ⟨rfl, Or.inr (Or.inl rfl)⟩

/-- Complete all-`n` `B_n = C_n` (`n >= 2`) root-shell dichotomy on `CReal`, tied directly to the
    exact Weyl-chamber Voronoi lower bound and constructive diagonal attainment for every `n >= 3`. -/
theorem B_n_creal_dichotomy (n : Nat) (hn : n ≥ 2) :
    ((n = 2 ∨ n = 4 ∨ n = 8) →
      RealDichotomyClass (piDiv 4) (thetaCovBn n hn) .classI_dualRational) ∧
    ((n ≠ 2 ∧ n ≠ 4 ∧ n ≠ 8) →
      RealDichotomyClass (piDiv 4) (thetaCovBn n hn) .classII_packRational_covDefect) := by
  have hcov_bounds : (0 : CReal) ≤ thetaCovBn n hn ∧ thetaCovBn n hn ≤ piCReal := by
    by_cases h2 : n = 2
    · subst h2; unfold thetaCovBn; simp only [↓reduceDIte]
      exact ⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide)⟩
    · unfold thetaCovBn; simp only [h2, ↓reduceDIte]
      have hs := arccosSqRat_mul_spec 8 n (by omega) (by decide) (by omega)
      exact ⟨hs.1, hs.2.2.1⟩
  refine ⟨fun h => ⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide),
                    hcov_bounds.1, hcov_bounds.2,
                    ⟨piDiv_isRealPiRational (by decide), (B_n_cov_creal_pi_rational_iff n hn).mpr h⟩⟩,
          fun h => ⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide),
                    hcov_bounds.1, hcov_bounds.2,
                    ⟨piDiv_isRealPiRational (by decide), fun hc => by
                      have := (B_n_cov_creal_pi_rational_iff n hn).mp hc; omega⟩⟩⟩

/-- Global Voronoi optimality + exact diagonal attainment link for `B_n = C_n` (`n >= 3`). -/
theorem B_n_voronoi_optimality_and_attainment (n : Nat) (hn : n ≥ 3) :
    (∀ (x1 x2 M : CReal) (rest : List CReal),
      rest.length + 2 = n →
      (0 : CReal) ≤ x2 → x2 ≤ x1 →
      (∀ r ∈ rest, (0 : CReal) ≤ r ∧ r ≤ x2) →
      sumSqList (x1 :: x2 :: rest) = 1 →
      x1 ≤ M → x1 + x2 ≤ sqrt2CReal * M →
      CReal.ofRat (RatQ.ofInt (n : Int)) * (4 * cosCReal (thetaCovBn n (by omega)) *
        cosCReal (thetaCovBn n (by omega))) ≤
        CReal.ofRat (RatQ.ofInt (n : Int)) * ((4 : CReal) * (M * M))) ∧
    (∃ x M : CReal, (0 : CReal) ≤ x ∧ (0 : CReal) ≤ M ∧
      CReal.ofRat (RatQ.ofInt (n : Int)) * (x * x) = 1 ∧
      x ≤ M ∧ x + x = sqrt2CReal * M ∧
      CReal.ofRat (RatQ.ofInt (n : Int)) * ((4 : CReal) * (M * M)) = 8) := by
  have hne2 : n ≠ 2 := by omega
  have hs := arccosSqRat_mul_spec 8 n (by omega) (by decide) (by omega)
  refine ⟨fun x1 x2 M rest hlen hx2 h12 hrest hunit hM1 hM2 => ?_,
          B_n_diagonal_attained_creal n hn⟩
  unfold thetaCovBn
  simp only [hne2, ↓reduceDIte]
  rw [hs.2.2.2]
  exact B_n_voronoi_chamber_optimal_creal n hn x1 x2 M rest hlen hx2 h12 hrest hunit hM1 hM2

/-- `C_n` (`n >= 2`) has the identical normalized root shell on `S^{n-1}` as `B_n`. -/
theorem C_n_creal_dichotomy (n : Nat) (hn : n ≥ 2) :
    ((n = 2 ∨ n = 4 ∨ n = 8) →
      RealDichotomyClass (piDiv 4) (thetaCovBn n hn) .classI_dualRational) ∧
    ((n ≠ 2 ∧ n ≠ 4 ∧ n ≠ 8) →
      RealDichotomyClass (piDiv 4) (thetaCovBn n hn) .classII_packRational_covDefect) :=
  B_n_creal_dichotomy n hn

/-! ### Part 3: `F_4` (`48` Normalized Roots on `S^3`) — Unconditionally Class II -/

/-- Constructive `CReal` global covering angle of `F_4`:
    `cos(thetaCovF4) = (2 + sqrt 2)/4`, `4 cos^2(thetaCovF4) = (3 + 2 sqrt 2)/2`,
    `2 cos(2 thetaCovF4) = (-1 + 2 sqrt 2)/2` (minimal polynomial `4 y^2 + 4 y - 7 = 0`, norm `-7`). -/
def thetaCovF4 : CReal :=
  arccosHalfCReal (CReal.ofRat ((1 : RatQ) / 4) * ((2 : CReal) + sqrt2CReal))

private theorem f4_cos_bounds :
    (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 4) * ((2 : CReal) + sqrt2CReal) ∧
    CReal.ofRat ((1 : RatQ) / 4) * ((2 : CReal) + sqrt2CReal) ≤ 1 := by
  have h2s_nn : (0 : CReal) ≤ (2 : CReal) + sqrt2CReal :=
    creal_add_nonneg (creal_ofRat_nonneg (by decide)) sqrt2CReal_nonneg
  have h2s_le : (2 : CReal) + sqrt2CReal ≤ CReal.ofRat ((7 : RatQ) / 2) := by
    have h := creal_add_le_add (CReal.le_refl (2 : CReal))
      CoxeterPiDichotomy.PiDichotomyUpgrade.sqrt2CReal_le_three_halves
    have heq : (2 : CReal) + CReal.ofRat ((3 : RatQ) / 2) = CReal.ofRat ((7 : RatQ) / 2) := by
      change CReal.ofRat 2 + CReal.ofRat ((3 : RatQ) / 2) = CReal.ofRat ((7 : RatQ) / 2)
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rwa [heq] at h
  have h0q : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 4) := creal_ofRat_nonneg (by decide)
  refine ⟨creal_mul_nonneg h0q h2s_nn, ?_⟩
  have h := creal_mul_le_mul_of_nonneg h0q (CReal.le_refl _) h2s_nn h2s_le
  have h78 : CReal.ofRat ((1 : RatQ) / 4) * CReal.ofRat ((7 : RatQ) / 2) ≤ 1 := by
    rw [← CReal.ofRat_mul]; exact CReal.ofRat_le_ofRat.mpr (by decide)
  exact CReal.le_trans h h78

/-- Unconditional `CReal` covering pi-defect of `F_4`. -/
theorem F4_cov_creal_pi_defect :
    (0 : CReal) ≤ thetaCovF4 ∧ thetaCovF4 ≤ piHalf ∧
    cosCReal thetaCovF4 = CReal.ofRat ((1 : RatQ) / 4) * ((2 : CReal) + sqrt2CReal) ∧
    CReal.ofRat (RatQ.ofInt 2) * (4 * cosCReal thetaCovF4 * cosCReal thetaCovF4) =
      embedZSqrt2PD f4CovAlpha ∧
    ¬ IsRealPiRational thetaCovF4 := by
  have hb := f4_cos_bounds
  have hcos_lin : cosCReal thetaCovF4 = CReal.ofRat ((1 : RatQ) / 4) * ((2 : CReal) + sqrt2CReal) :=
    cosCReal_arccosHalfCReal hb.1 hb.2
  have hcos_sq : CReal.ofRat (RatQ.ofInt 2) * (4 * cosCReal thetaCovF4 * cosCReal thetaCovF4) =
      embedZSqrt2PD f4CovAlpha := by
    rw [hcos_lin, CReal.mul_assoc 4]
    have hatt := F4_deep_hole_attained_creal.2.2.2.2.2.2
    change (4 : CReal) * ((CReal.ofRat ((1 : RatQ) / 4) * ((2 : CReal) + sqrt2CReal)) *
      (CReal.ofRat ((1 : RatQ) / 4) * ((2 : CReal) + sqrt2CReal))) =
      CReal.ofRat ((1 : RatQ) / 2) * ((3 : CReal) + 2 * sqrt2CReal) at hatt
    rw [hatt, ← CReal.mul_assoc]
    change CReal.ofRat 2 * CReal.ofRat ((1 : RatQ) / 2) * ((3 : CReal) + 2 * sqrt2CReal) =
      CReal.ofRat (RatQ.ofInt 3) + CReal.ofRat (RatQ.ofInt 2) * sqrt2CReal
    rw [← CReal.ofRat_mul]
    have h1 : CReal.ofRat ((2 : RatQ) * ((1 : RatQ) / 2)) = 1 := congrArg CReal.ofRat (by decide)
    rw [h1, CReal.one_mul]; rfl
  refine ⟨arccosHalfCReal_nonneg _, arccosHalfCReal_le_piHalf hb.1 hb.2, hcos_lin, hcos_sq,
    fun hrat => f4_cov_pi_defect (isRealPiRational_implies_isPiRationalSqZSqrt2Hom (by decide) hcos_sq hrat)⟩

/-- Complete unconditional `CReal` classification of `F_4` (`48` normalized roots on `S^3`):
    - Exact 48-root shell & pairwise packing certification (`f4_root_count`, `f4_packing_certified`).
    - Exact global Weyl-chamber Voronoi lower bound (`F4_unit_sphere_covering_lb_creal`) &
      constructive attainment (`F4_deep_hole_attained_creal`).
    - Unconditional Class II (`theta_pack = pi/4`, `theta_cov = arccos((2 + sqrt 2)/4)`). -/
theorem F4_creal_classII :
    f4RootsScaled2.length = 48 ∧
    RealDichotomyClass (piDiv 4) thetaCovF4 .classII_packRational_covDefect ∧
    (∀ x1 x2 x3 x4 M : CReal, (0 : CReal) ≤ x4 → x4 ≤ x3 → x3 ≤ x2 →
      x2 + x3 + x4 ≤ x1 → x1 * x1 + x2 * x2 + x3 * x3 + x4 * x4 = 1 →
      x1 ≤ M → x1 + x2 ≤ sqrt2CReal * M →
      CReal.ofRat (RatQ.ofInt 2) * (4 * cosCReal thetaCovF4 * cosCReal thetaCovF4) ≤
        (8 : CReal) * (M * M)) := by
  have hc := F4_cov_creal_pi_defect
  refine ⟨f4_root_count,
          ⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide),
           hc.1, CReal.le_trans hc.2.1 piHalf_le_piCReal,
           ⟨piDiv_isRealPiRational (by decide), hc.2.2.2.2⟩⟩,
          fun x1 x2 x3 x4 M hx4 h34 h23 hch hunit hM1 hM2 => ?_⟩
  rw [hc.2.2.2.1]
  exact (F4_unit_sphere_covering_lb_creal hx4 h34 h23 hch hunit hM1 hM2).2

/-- Explicit contrast on `S^3`: `D_4` (24-cell, 24 roots) is Class I, whereas `F_4` (48 roots,
    union of dual 24-cells) drops to Class II due to the `4y^2 + 4y - 7 = 0` covering defect. -/
theorem F4_vs_D4_24cell_creal_contrast :
    RealDichotomyClass (piDiv 3) (piDiv 4) .classI_dualRational ∧
    RealDichotomyClass (piDiv 4) thetaCovF4 .classII_packRational_covDefect :=
  ⟨twentyfour_cell_creal_classI, F4_creal_classII.2.1⟩

/-! ### Part 4: `H_3` (`30` Normalized Roots on `S^2` = Icosidodecahedron) — Unconditionally Class II -/

/-- Constructive `CReal` TRUE global deep-hole covering angle of `H_3` (12 regular pentagons,
    5 touching roots): `4 cos^2(thetaCovH3Pent) = (8 + 4 phi)/5` (`≈ 31.717 deg`). -/
def thetaCovH3Pent : CReal :=
  arccosHalfCReal (sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 20) * embedZPhiPD h3PentCovAlpha))

/-- Constructive `CReal` shallow-hole angle of `H_3` (20 equilateral triangles, 3 touching roots):
    `4 cos^2(thetaH3Tri) = (4 + 4 phi)/3` (`≈ 20.905 deg`). -/
def thetaH3Tri : CReal :=
  arccosHalfCReal (sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 12) * embedZPhiPD h3TriCovAlpha))

private theorem h3Pent_rad_bounds :
    (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 20) * embedZPhiPD h3PentCovAlpha ∧
    CReal.ofRat ((1 : RatQ) / 20) * embedZPhiPD h3PentCovAlpha ≤ 1 := by
  have ha_nn : (0 : CReal) ≤ embedZPhiPD h3PentCovAlpha :=
    creal_add_nonneg (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 8))
      (creal_mul_nonneg (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 4))
        CoxeterPiDichotomy.PiDichotomyUpgrade.phiCReal_nonneg)
  have ha_le : embedZPhiPD h3PentCovAlpha ≤ CReal.ofRat ((29 : RatQ) / 2) := by
    change CReal.ofRat 8 + CReal.ofRat 4 * phiCReal ≤ CReal.ofRat ((29 : RatQ) / 2)
    have h4 := creal_mul_le_mul_of_nonneg (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 4))
      (CReal.le_refl _) CoxeterPiDichotomy.PiDichotomyUpgrade.phiCReal_nonneg phiCReal_le_thirteen_eighths
    have hadd := creal_add_le_add (CReal.le_refl (CReal.ofRat 8)) h4
    have heq : CReal.ofRat 8 + CReal.ofRat 4 * CReal.ofRat ((13 : RatQ) / 8) =
        CReal.ofRat ((29 : RatQ) / 2) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rwa [heq] at hadd
  have h0c : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 20) := creal_ofRat_nonneg (by decide)
  refine ⟨creal_mul_nonneg h0c ha_nn, ?_⟩
  have h := creal_mul_le_mul_of_nonneg h0c (CReal.le_refl _) ha_nn ha_le
  have hle : CReal.ofRat ((1 : RatQ) / 20) * CReal.ofRat ((29 : RatQ) / 2) ≤ 1 := by
    rw [← CReal.ofRat_mul]; exact CReal.ofRat_le_ofRat.mpr (by decide)
  exact CReal.le_trans h hle

private theorem h3Tri_rad_bounds :
    (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 12) * embedZPhiPD h3TriCovAlpha ∧
    CReal.ofRat ((1 : RatQ) / 12) * embedZPhiPD h3TriCovAlpha ≤ 1 := by
  have ha_nn : (0 : CReal) ≤ embedZPhiPD h3TriCovAlpha :=
    creal_add_nonneg (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 4))
      (creal_mul_nonneg (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 4))
        CoxeterPiDichotomy.PiDichotomyUpgrade.phiCReal_nonneg)
  have ha_le : embedZPhiPD h3TriCovAlpha ≤ CReal.ofRat ((21 : RatQ) / 2) := by
    change CReal.ofRat 4 + CReal.ofRat 4 * phiCReal ≤ CReal.ofRat ((21 : RatQ) / 2)
    have h4 := creal_mul_le_mul_of_nonneg (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 4))
      (CReal.le_refl _) CoxeterPiDichotomy.PiDichotomyUpgrade.phiCReal_nonneg phiCReal_le_thirteen_eighths
    have hadd := creal_add_le_add (CReal.le_refl (CReal.ofRat 4)) h4
    have heq : CReal.ofRat 4 + CReal.ofRat 4 * CReal.ofRat ((13 : RatQ) / 8) =
        CReal.ofRat ((21 : RatQ) / 2) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rwa [heq] at hadd
  have h0c : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 12) := creal_ofRat_nonneg (by decide)
  refine ⟨creal_mul_nonneg h0c ha_nn, ?_⟩
  have h := creal_mul_le_mul_of_nonneg h0c (CReal.le_refl _) ha_nn ha_le
  have hle : CReal.ofRat ((1 : RatQ) / 12) * CReal.ofRat ((21 : RatQ) / 2) ≤ 1 := by
    rw [← CReal.ofRat_mul]; exact CReal.ofRat_le_ofRat.mpr (by decide)
  exact CReal.le_trans h hle

/-- Unconditional `CReal` covering pi-defect of the TRUE `H_3` pentagonal deep hole. -/
theorem H3_pent_cov_creal_pi_defect :
    (0 : CReal) ≤ thetaCovH3Pent ∧ thetaCovH3Pent ≤ piHalf ∧
    CReal.ofRat (RatQ.ofInt 5) * (4 * cosCReal thetaCovH3Pent * cosCReal thetaCovH3Pent) =
      embedZPhiPD h3PentCovAlpha ∧
    ¬ IsRealPiRational thetaCovH3Pent := by
  have hb := h3Pent_rad_bounds
  have hs0 : (0 : CReal) ≤ sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 20) * embedZPhiPD h3PentCovAlpha) :=
    sqrtOfCReal_nonneg _
  have hs1 : sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 20) * embedZPhiPD h3PentCovAlpha) ≤ 1 := by
    have hm := sqrtOfCReal_mono hb.1 hb.2
    change sqrtOfCReal _ ≤ sqrtOfCReal 1 at hm
    rwa [sqrtOfCReal_one] at hm
  have hcos : CReal.ofRat (RatQ.ofInt 5) * (4 * cosCReal thetaCovH3Pent * cosCReal thetaCovH3Pent) =
      embedZPhiPD h3PentCovAlpha := by
    unfold thetaCovH3Pent
    rw [cosCReal_arccosHalfCReal hs0 hs1, CReal.mul_assoc 4, sqrtOfCReal_sq hb.1,
        ← CReal.mul_assoc, ← CReal.mul_assoc]
    change CReal.ofRat 5 * CReal.ofRat 4 * CReal.ofRat ((1 : RatQ) / 20) * embedZPhiPD h3PentCovAlpha = _
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]
    have h1 : CReal.ofRat ((5 : RatQ) * 4 * ((1 : RatQ) / 20)) = 1 :=
      congrArg CReal.ofRat (by decide)
    rw [h1, CReal.one_mul]
  refine ⟨arccosHalfCReal_nonneg _, arccosHalfCReal_le_piHalf hs0 hs1, hcos, fun hrat =>
    h3_pent_cov_pi_defect (isRealPiRational_implies_isPiRationalSqZPhi (by decide) hcos hrat)⟩

/-- Unconditional `CReal` pi-defect of the `H_3` triangular shallow hole (`4 cos^2 = (4 + 4 phi)/3`). -/
theorem H3_tri_shallow_creal_pi_defect :
    (0 : CReal) ≤ thetaH3Tri ∧ thetaH3Tri ≤ piHalf ∧
    CReal.ofRat (RatQ.ofInt 3) * (4 * cosCReal thetaH3Tri * cosCReal thetaH3Tri) =
      embedZPhiPD h3TriCovAlpha ∧
    ¬ IsRealPiRational thetaH3Tri := by
  have hb := h3Tri_rad_bounds
  have hs0 : (0 : CReal) ≤ sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 12) * embedZPhiPD h3TriCovAlpha) :=
    sqrtOfCReal_nonneg _
  have hs1 : sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 12) * embedZPhiPD h3TriCovAlpha) ≤ 1 := by
    have hm := sqrtOfCReal_mono hb.1 hb.2
    change sqrtOfCReal _ ≤ sqrtOfCReal 1 at hm
    rwa [sqrtOfCReal_one] at hm
  have hcos : CReal.ofRat (RatQ.ofInt 3) * (4 * cosCReal thetaH3Tri * cosCReal thetaH3Tri) =
      embedZPhiPD h3TriCovAlpha := by
    unfold thetaH3Tri
    rw [cosCReal_arccosHalfCReal hs0 hs1, CReal.mul_assoc 4, sqrtOfCReal_sq hb.1,
        ← CReal.mul_assoc, ← CReal.mul_assoc]
    change CReal.ofRat 3 * CReal.ofRat 4 * CReal.ofRat ((1 : RatQ) / 12) * embedZPhiPD h3TriCovAlpha = _
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]
    have h1 : CReal.ofRat ((3 : RatQ) * 4 * ((1 : RatQ) / 12)) = 1 :=
      congrArg CReal.ofRat (by decide)
    rw [h1, CReal.one_mul]
  refine ⟨arccosHalfCReal_nonneg _, arccosHalfCReal_le_piHalf hs0 hs1, hcos, fun hrat =>
    h3_tri_cov_pi_defect (isRealPiRational_implies_isPiRationalSqZPhi (by decide) hcos hrat)⟩

/-- Deep-vs-Shallow Hole Correction Theorem on `CReal` for `H_3` (icosidodecahedron):
    Strict angle hierarchy `pi/10 = theta_edge < theta_tri < theta_pent = theta_cov(H_3)`:
    the 12 regular pentagonal faces (`theta_pent ≈ 31.717 deg`) are strictly deeper than the
    20 equilateral triangular faces (`theta_tri ≈ 20.905 deg`), which are strictly deeper than
    the 60 edge midpoints (`pi/10 = 18.000 deg`). -/
theorem H3_hole_angle_hierarchy_creal :
    piDiv 10 ≤ thetaH3Tri ∧ piDiv 10 ≠ thetaH3Tri ∧
    thetaH3Tri ≤ thetaCovH3Pent ∧ thetaH3Tri ≠ thetaCovH3Pent := by
  have hp := H3_pent_cov_creal_pi_defect
  have ht := H3_tri_shallow_creal_pi_defect
  have h10_0 : (0 : CReal) ≤ piDiv 10 := piDiv_nonneg (by decide)
  have h10_pi : piDiv 10 ≤ piCReal := piDiv_le_pi (by decide)
  have ht_pi : thetaH3Tri ≤ piCReal := CReal.le_trans ht.2.1 piHalf_le_piCReal
  have hp_pi : thetaCovH3Pent ≤ piCReal := CReal.le_trans hp.2.1 piHalf_le_piCReal
  have hc10_nn : (0 : CReal) ≤ cosCReal (piDiv 10) := cosCReal_piDiv_nonneg (by decide)
  have hct_nn : (0 : CReal) ≤ cosCReal thetaH3Tri := cosCReal_nonneg_on_0_piHalf ht.1 ht.2.1
  have hcp_nn : (0 : CReal) ≤ cosCReal thetaCovH3Pent := cosCReal_nonneg_on_0_piHalf hp.1 hp.2.1
  -- Step 1: 4 cos^2(thetaH3Tri) <= 4 cos^2(piDiv 10), i.e. 4 + 4 phi <= 3 * (2 + phi) = 6 + 3 phi
  have h12_eq : CReal.ofRat 12 = CReal.ofRat 3 * (4 : CReal) := by
    change CReal.ofRat 12 = CReal.ofRat 3 * CReal.ofRat 4
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  have hsq1 : cosCReal thetaH3Tri * cosCReal thetaH3Tri ≤ cosCReal (piDiv 10) * cosCReal (piDiv 10) := by
    apply creal_le_of_mul_le_mul_left (c := 12) (by decide)
    have hL : CReal.ofRat 12 * (cosCReal thetaH3Tri * cosCReal thetaH3Tri) =
        CReal.ofRat (RatQ.ofInt 3) * (4 * cosCReal thetaH3Tri * cosCReal thetaH3Tri) := by
      have h3 : CReal.ofRat 3 = CReal.ofRat (RatQ.ofInt 3) := rfl
      rw [h12_eq, h3, CReal.mul_assoc (CReal.ofRat (RatQ.ofInt 3)), ← CReal.mul_assoc 4]
    have hR : CReal.ofRat 12 * (cosCReal (piDiv 10) * cosCReal (piDiv 10)) =
        CReal.ofRat 3 * (4 * cosCReal (piDiv 10) * cosCReal (piDiv 10)) := by
      rw [h12_eq, CReal.mul_assoc (CReal.ofRat 3), ← CReal.mul_assoc 4]
    rw [hL, hR, ht.2.2.1, four_cos_sq_piDiv_ten]
    change CReal.ofRat 4 + CReal.ofRat 4 * phiCReal ≤ CReal.ofRat 3 * ((2 : CReal) + phiCReal)
    apply creal_le_of_sub_nonneg
    have hdiff : CReal.ofRat 3 * ((2 : CReal) + phiCReal) -
        (CReal.ofRat 4 + CReal.ofRat 4 * phiCReal) = (2 : CReal) - phiCReal := by
      let env : Nat → CReal | 0 => phiCReal | _ => 0
      have h := cpoly_eq_of_toNF env
        (CPoly.sub (CPoly.mul (.const 3) (CPoly.add (.const 2) (.var 0)))
          (CPoly.add (.const 4) (CPoly.mul (.const 4) (.var 0))))
        (CPoly.sub (.const 2) (.var 0)) rfl
      simp only [CPoly.eval, crealOfInt, env] at h; exact h
    rw [hdiff]
    exact creal_sub_nonneg_of_le (CReal.le_trans phiCReal_le_thirteen_eighths
      (CReal.ofRat_le_ofRat.mpr (by decide)))
  have hle1 : piDiv 10 ≤ thetaH3Tri :=
    le_of_cosCReal_ge_on_0_pi h10_0 h10_pi ht.1 ht_pi
      (creal_le_of_sq_le_of_nonneg hct_nn hc10_nn hsq1)
  have hne1 : piDiv 10 ≠ thetaH3Tri := by
    intro heq
    have hrat := piDiv_isRealPiRational (k := 10) (by decide)
    rw [heq] at hrat
    exact ht.2.2.2 hrat
  -- Step 2: 4 cos^2(thetaCovH3Pent) <= 4 cos^2(thetaH3Tri), i.e. 3*(8+4 phi) <= 5*(4+4 phi)
  have h60_a : CReal.ofRat 60 = CReal.ofRat 3 * (CReal.ofRat 5 * (4 : CReal)) := by
    change CReal.ofRat 60 = CReal.ofRat 3 * (CReal.ofRat 5 * CReal.ofRat 4)
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  have h60_b : CReal.ofRat 60 = CReal.ofRat 5 * (CReal.ofRat 3 * (4 : CReal)) := by
    change CReal.ofRat 60 = CReal.ofRat 5 * (CReal.ofRat 3 * CReal.ofRat 4)
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  have hsq2 : cosCReal thetaCovH3Pent * cosCReal thetaCovH3Pent ≤
      cosCReal thetaH3Tri * cosCReal thetaH3Tri := by
    apply creal_le_of_mul_le_mul_left (c := 60) (by decide)
    have hL : CReal.ofRat 60 * (cosCReal thetaCovH3Pent * cosCReal thetaCovH3Pent) =
        CReal.ofRat 3 * (CReal.ofRat (RatQ.ofInt 5) * (4 * cosCReal thetaCovH3Pent * cosCReal thetaCovH3Pent)) := by
      rw [h60_a, CReal.mul_assoc 4, CReal.mul_assoc (CReal.ofRat 3), CReal.mul_assoc (CReal.ofRat 5)]; rfl
    have hR : CReal.ofRat 60 * (cosCReal thetaH3Tri * cosCReal thetaH3Tri) =
        CReal.ofRat 5 * (CReal.ofRat (RatQ.ofInt 3) * (4 * cosCReal thetaH3Tri * cosCReal thetaH3Tri)) := by
      rw [h60_b, CReal.mul_assoc 4, CReal.mul_assoc (CReal.ofRat 5), CReal.mul_assoc (CReal.ofRat 3)]; rfl
    rw [hL, hR, hp.2.2.1, ht.2.2.1]
    change CReal.ofRat 3 * (CReal.ofRat 8 + CReal.ofRat 4 * phiCReal) ≤
      CReal.ofRat 5 * (CReal.ofRat 4 + CReal.ofRat 4 * phiCReal)
    apply creal_le_of_sub_nonneg
    have hdiff : CReal.ofRat 5 * (CReal.ofRat 4 + CReal.ofRat 4 * phiCReal) -
        CReal.ofRat 3 * (CReal.ofRat 8 + CReal.ofRat 4 * phiCReal) =
        (4 : CReal) * ((2 : CReal) * phiCReal - 1) := by
      let env : Nat → CReal | 0 => phiCReal | _ => 0
      have h := cpoly_eq_of_toNF env
        (CPoly.sub (CPoly.mul (.const 5) (CPoly.add (.const 4) (CPoly.mul (.const 4) (.var 0))))
          (CPoly.mul (.const 3) (CPoly.add (.const 8) (CPoly.mul (.const 4) (.var 0)))))
        (CPoly.mul (.const 4) (CPoly.sub (CPoly.mul (.const 2) (.var 0)) (.const 1))) rfl
      simp only [CPoly.eval, crealOfInt, env] at h; exact h
    rw [hdiff]
    have h2p1 : (0 : CReal) ≤ (2 : CReal) * phiCReal - 1 := by
      apply creal_sub_nonneg_of_le
      have h := creal_mul_le_mul_of_nonneg (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 2))
        (CReal.le_refl _) (creal_ofRat_nonneg (by decide : (0 : RatQ) ≤ 1))
        CoxeterPiDichotomy.PiDichotomyUpgrade.phiCReal_ge_one
      have h12 : (1 : CReal) ≤ (2 : CReal) * 1 := by
        rw [CReal.mul_one]; exact CReal.ofRat_le_ofRat.mpr (by decide)
      exact CReal.le_trans h12 h
    exact creal_mul_nonneg (creal_ofRat_nonneg (by decide)) h2p1
  have hle2 : thetaH3Tri ≤ thetaCovH3Pent :=
    le_of_cosCReal_ge_on_0_pi ht.1 ht_pi hp.1 hp_pi
      (creal_le_of_sq_le_of_nonneg hcp_nn hct_nn hsq2)
  have hne2 : thetaH3Tri ≠ thetaCovH3Pent := by
    intro heq
    have hc_eq : cosCReal thetaH3Tri = cosCReal thetaCovH3Pent := congrArg cosCReal heq
    have h15 : CReal.ofRat 5 * CReal.ofRat (RatQ.ofInt 3) = CReal.ofRat 3 * CReal.ofRat (RatQ.ofInt 5) := by
      change CReal.ofRat 5 * CReal.ofRat 3 = CReal.ofRat 3 * CReal.ofRat 5
      rw [CReal.mul_comm]
    have h60 : CReal.ofRat 5 * (CReal.ofRat (RatQ.ofInt 3) * (4 * cosCReal thetaH3Tri * cosCReal thetaH3Tri)) =
        CReal.ofRat 3 * (CReal.ofRat (RatQ.ofInt 5) * (4 * cosCReal thetaCovH3Pent * cosCReal thetaCovH3Pent)) := by
      rw [hc_eq, ← CReal.mul_assoc (CReal.ofRat 5), h15, CReal.mul_assoc (CReal.ofRat 3)]
    rw [ht.2.2.1, hp.2.2.1] at h60
    have h4eq : embedZPhi (20, 20) = embedZPhi (24, 12) := by
      have hL : embedZPhi (20, 20) = CReal.ofRat 5 * embedZPhiPD h3TriCovAlpha := by
        change embedZPhi (zPhiMul (5, 0) (4, 4)) = _
        rw [embedZPhi_mul, embedZPhi_ofInt 5]; rfl
      have hR : embedZPhi (24, 12) = CReal.ofRat 3 * embedZPhiPD h3PentCovAlpha := by
        change embedZPhi (zPhiMul (3, 0) (8, 4)) = _
        rw [embedZPhi_mul, embedZPhi_ofInt 3]; rfl
      rw [hL, hR]; exact h60
    have hinj := embedZPhi_injective h4eq
    injection hinj with h1 _
    omega
  exact ⟨hle1, hne1, hle2, hne2⟩

/-- Complete unconditional `CReal` classification of `H_3` (`30` normalized roots on `S^2`):
    - Exact 30-root shell, packing, and Schwarz-ray nearest-root certification (`NonADECoxeterGeo`).
    - Global Schwarz-cone Voronoi optimality (`H3_unit_sphere_covering_creal`).
    - Strict angle hierarchy `pi/10 < theta_tri < theta_pent = theta_cov(H_3)`.
    - Unconditional Class II (`theta_pack = pi/5` full / `pi/10` half-angle; `theta_cov = thetaCovH3Pent`). -/
theorem H3_creal_classII :
    h3RootsScaled2.length = 30 ∧
    RealDichotomyClass (piDiv 5) thetaCovH3Pent .classII_packRational_covDefect ∧
    RealDichotomyClass (piDiv 10) thetaCovH3Pent .classII_packRational_covDefect ∧
    ¬ IsRealPiRational thetaH3Tri ∧
    (piDiv 10 ≤ thetaH3Tri ∧ piDiv 10 ≠ thetaH3Tri ∧
     thetaH3Tri ≤ thetaCovH3Pent ∧ thetaH3Tri ≠ thetaCovH3Pent) ∧
    (∀ c0 c1 c2 : CReal, (0 : CReal) ≤ c0 → (0 : CReal) ≤ c1 → (0 : CReal) ≤ c2 →
      let x1 : CReal := c0 + (phiCReal * phiCReal) * c1 + phiCReal * c2
      x1 * x1 + c1 * c1 + c2 * c2 = 1 →
      CReal.ofRat (RatQ.ofInt 5) * (4 * cosCReal thetaCovH3Pent * cosCReal thetaCovH3Pent) ≤
        (5 : CReal) * ((4 : CReal) * (x1 * x1))) := by
  have hp := H3_pent_cov_creal_pi_defect
  have ht := H3_tri_shallow_creal_pi_defect
  refine ⟨h3_root_count,
          ⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide),
           hp.1, CReal.le_trans hp.2.1 piHalf_le_piCReal,
           ⟨piDiv_isRealPiRational (by decide), hp.2.2.2⟩⟩,
          ⟨piDiv_nonneg (by decide), piDiv_le_pi (by decide),
           hp.1, CReal.le_trans hp.2.1 piHalf_le_piCReal,
           ⟨piDiv_isRealPiRational (by decide), hp.2.2.2⟩⟩,
          ht.2.2.2,
          H3_hole_angle_hierarchy_creal,
          fun c0 c1 c2 hc0 hc1 hc2 hunit => ?_⟩
  rw [hp.2.2.1]
  exact H3_unit_sphere_covering_creal.1 c0 c1 c2 hc0 hc1 hc2 hunit

/-! ### Part 5: `H_4` (`120` Normalized Roots on `S^3` = 600-cell `V_120`) — Unconditionally Class II -/

/-- Complete unconditional `CReal` classification of `H_4` (`120` roots on `S^3`):
    Class II under both nearest-neighbor angle (`pi/5`) and half-angle (`pi/10`) conventions. -/
theorem H4_creal_classII :
    RealDichotomyClass (piDiv 5) thetaCovH4 .classII_packRational_covDefect ∧
    RealDichotomyClass (piDiv 10) thetaCovH4 .classII_packRational_covDefect ∧
    2 * cosCReal (piDiv 5) = embedZPhiPD ZPhi.phi ∧
    4 * cosCReal (piDiv 10) * cosCReal (piDiv 10) = 2 + phiCReal ∧
    CReal.ofRat (RatQ.ofInt 2) * (4 * cosCReal thetaCovH4 * cosCReal thetaCovH4) =
      embedZPhiPD h4CovAlpha :=
  ⟨V120_creal_classII.1, V120_creal_classII.2,
   V120_pack_creal_rational.2.1, V120_pack_creal_rational.2.2.2,
   h4_cov_creal_pi_defect.2.2.1⟩

/-! ### Part 6: Master Theorem — Complete Irreducible Finite Coxeter Root-Shell Pi-Dichotomy -/

/-- **COMPLETE IRREDUCIBLE FINITE COXETER ROOT-SHELL PI-DICHOTOMY ON `CReal`:**
    Unconditionally across EVERY irreducible finite Coxeter group
    (`A_n, B_n, C_n, D_n, E_6, E_7, E_8, F_4, G_2, H_3, H_4, I_2(m)`):
    1. Packing is universally pi-rational (ZERO Class III or Class IV root shells).
    2. Spherical covering is pi-rational (Class I) if and only if the Coxeter group belongs to:
       - the 2D dihedral family `I_2(m)` (`m >= 3`, including `A_2 = I_2(3)`, `B_2 = C_2 = I_2(4)`, `G_2 = I_2(6)`), OR
       - the exact finite higher-rank list `{A_3 = D_3, B_4 = C_4, D_4, A_7, B_8 = C_8, D_8, E_8}`.
    3. Every remaining irreducible finite Coxeter root shell (`A_n` for `n ∉ {2,3,7}`,
       `B_n = C_n` for `n ∉ {2,4,8}`, `D_n` for `n ∉ {3,4,8}`, `E_6`, `E_7`, `F_4`, `H_3`, `H_4`)
       is unconditionally Class II (Packing-Rational / Covering-Defect) on `CReal`. -/
theorem all_irreducible_finite_coxeter_pi_dichotomy :
    -- (1) I_2(m) (m >= 3) & G_2 = I_2(6): universally Class I
    (∀ m : Nat, m ≥ 3 → RealDichotomyClass (piDiv m) (piDiv (2 * m)) .classI_dualRational) ∧
    RealDichotomyClass (piDiv 6) (piDiv 12) .classI_dualRational ∧
    -- (2) A_n (n >= 2): Class I iff n in {2, 3, 7}; Class II otherwise
    (∀ (n : Nat) (hn : n ≥ 2),
      ((n = 2 ∨ n = 3 ∨ n = 7) → RealDichotomyClass (piDiv 3) (thetaCovA n hn) .classI_dualRational) ∧
      ((n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 7) → RealDichotomyClass (piDiv 3) (thetaCovA n hn) .classII_packRational_covDefect)) ∧
    -- (3) B_n = C_n (n >= 2): Class I iff n in {2, 4, 8}; Class II otherwise
    (∀ (n : Nat) (hn : n ≥ 2),
      ((n = 2 ∨ n = 4 ∨ n = 8) → RealDichotomyClass (piDiv 4) (thetaCovBn n hn) .classI_dualRational) ∧
      ((n ≠ 2 ∧ n ≠ 4 ∧ n ≠ 8) → RealDichotomyClass (piDiv 4) (thetaCovBn n hn) .classII_packRational_covDefect)) ∧
    -- (4) D_n (n >= 3): Class I iff n in {3, 4, 8}; Class II otherwise
    (∀ (n : Nat) (hn : n ≥ 3),
      ((n = 3 ∨ n = 4 ∨ n = 8) → RealDichotomyClass (piDiv 3) (thetaCovD n hn) .classI_dualRational) ∧
      ((n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 8) → RealDichotomyClass (piDiv 3) (thetaCovD n hn) .classII_packRational_covDefect)) ∧
    -- (5) Exceptional ADE: E_6 (II), E_7 (II), E_8 (I)
    RealDichotomyClass (piDiv 3) thetaCovE6 .classII_packRational_covDefect ∧
    RealDichotomyClass (piDiv 3) thetaCovE7 .classII_packRational_covDefect ∧
    RealDichotomyClass (piDiv 3) (piDiv 4) .classI_dualRational ∧
    -- (6) Exceptional non-ADE: F_4 (II), H_3 (II), H_4 (II)
    RealDichotomyClass (piDiv 4) thetaCovF4 .classII_packRational_covDefect ∧
    RealDichotomyClass (piDiv 5) thetaCovH3Pent .classII_packRational_covDefect ∧
    RealDichotomyClass (piDiv 5) thetaCovH4 .classII_packRational_covDefect :=
  ⟨fun m hm => (I2_m_creal_classI m hm).1,
   G2_creal_classI.1,
   fun n hn => A_n_creal_dichotomy n hn,
   fun n hn => B_n_creal_dichotomy n hn,
   fun n hn => D_n_creal_dichotomy n hn,
   E6_creal_classII.2.2,
   E7_creal_classII.2.2,
   E8_creal_classI_with_shallow_hole_split.1,
   F4_creal_classII.2.1,
   H3_creal_classII.2.1,
   H4_creal_classII.1⟩

end CoxeterPiDichotomy.NonADECoxeter
