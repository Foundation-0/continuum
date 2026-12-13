-- SPDX-License-Identifier: MIT
/-
CoxeterPiDichotomy/NonADECoxeterGeo.lean
Pure-Init Lean 4.36.0 (permitted axioms: [], [propext], [Quot.sound], [propext, Quot.sound]).

Exact algebraic, combinatorial, and root-enumeration foundations for all non-ADE
irreducible finite Coxeter root shells:
  1. Homogenised Chebyshev norm obstruction in `Z[sqrt 2]` (used for `F_4`).
  2. Computable exact sign decision procedures (`zsqrt2NonnegB`, `zphiNonnegB`) and
     exact double-angle reduction in `Z[phi]` (used for `H_3` pentagonal deep holes).
  3. `B_n = C_n` (`n >= 2`): root count `2 n^2`, short-long bisector vs diagonal exact
     comparison for all `n >= 2`, and complete algebraic covering dichotomy (`n in {2, 4, 8}`).
  4. `F_4` (`48` normalized roots on `S^3` = `D_4 U D_4^*`): full 48-root exact enumeration
     in `Z[sqrt 2]^4` (scaled by `2`), exact packing separation `cos = sqrt(2)/2`,
     exact deep-hole attainment at `y = (1, sqrt 2 - 1, sqrt 2 - 1, 3 - 2 sqrt 2)`
     with 4 touching roots, minimal polynomials `4 y^2 + 4 y - 7 = 0` & `4 u^2 - 12 u + 1 = 0`,
     and norm-obstruction pi-defect `¬ IsPiRationalSqZSqrt2Hom (3 + 2 sqrt 2) 2`.
  5. `H_3` (`30` normalized roots on `S^2` = icosidodecahedron): full 30-root exact
     enumeration in `Z[phi]^3` (scaled by `2`), exact packing separation `cos = phi/2`,
     exact Schwarz-cone nearest-root certification across all 30 roots for all 3 extreme rays
     (`r_0 = (1,0,0)`, triangular center `T = (phi^2, 1, 0)`, pentagonal center `P = (phi, 0, 1)`),
     exact hole hierarchy `4 cos^2(theta_pent) = (8+4 phi)/5 < 4 cos^2(theta_tri) = (4+4 phi)/3
     < 4 cos^2(pi/10) = 2 + phi`, and algebraic pi-defect for BOTH pentagonal deep holes
     (5 touching roots) and triangular shallow holes (3 touching roots).
-/

import PiDichotomy.ChebyshevObstruction
import PiDichotomy.Polytopes
import PiDichotomy.RootSystems

namespace CoxeterPiDichotomy.NonADECoxeterGeo

open PiDichotomy.Chebyshev
open PiDichotomy.Polytopes
open PiDichotomy.RootSystems

/-! ### Part 1: Homogenised `Z[sqrt 2]` Norm Obstruction & Sign Checker -/

/-- Ring norm `N_{Q(sqrt 2)/Q}(a + b sqrt 2) = a^2 - 2 b^2`. -/
def zsqrt2Norm (x : ZSqrt2) : Int :=
  x.a * x.a - 2 * x.b * x.b

/-- Natural power in `ZSqrt2`. -/
def zsqrt2Pow (x : ZSqrt2) : Nat → ZSqrt2
  | 0 => ZSqrt2.one
  | n + 1 => zsqrt2Pow x n * x

theorem zsqrt2_mul_assoc (x y z : ZSqrt2) : (x * y) * z = x * (y * z) := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  cases z with | mk za zb =>
  apply ZSqrt2.ext
  · simp only [ZSqrt2.mul_a, ZSqrt2.mul_b, Int.add_mul, Int.mul_add]
    have h1 : xa * ya * za = xa * (ya * za) := Int.mul_assoc _ _ _
    have h2 : 2 * xb * yb * za = 2 * xb * (yb * za) := Int.mul_assoc _ _ _
    have h3 : 2 * (xa * yb) * zb = xa * (2 * yb * zb) := by ac_rfl
    have h4 : 2 * (xb * ya) * zb = 2 * xb * (ya * zb) := by ac_rfl
    omega
  · simp only [ZSqrt2.mul_a, ZSqrt2.mul_b, Int.add_mul, Int.mul_add]
    have h1 : xa * ya * zb = xa * (ya * zb) := Int.mul_assoc _ _ _
    have h2 : 2 * xb * yb * zb = xb * (2 * yb * zb) := by ac_rfl
    have h3 : xa * yb * za = xa * (yb * za) := Int.mul_assoc _ _ _
    have h4 : xb * ya * za = xb * (ya * za) := Int.mul_assoc _ _ _
    omega

theorem zsqrt2_mul_sub (x y z : ZSqrt2) : x * (y - z) = x * y - x * z := by
  cases x; cases y; cases z
  apply ZSqrt2.ext <;> simp only [ZSqrt2.mul_a, ZSqrt2.mul_b, ZSqrt2.sub_a, ZSqrt2.sub_b,
    Int.mul_sub] <;> omega

theorem zsqrt2_one_mul (x : ZSqrt2) : ZSqrt2.one * x = x := by
  cases x; apply ZSqrt2.ext <;> simp [ZSqrt2.one]

theorem zsqrt2_ofInt_mul (m n : Int) :
    ZSqrt2.ofInt (m * n) = ZSqrt2.ofInt m * ZSqrt2.ofInt n := by
  apply ZSqrt2.ext <;> simp

theorem zsqrt2Norm_ofInt (m : Int) : zsqrt2Norm (ZSqrt2.ofInt m) = m * m := by
  simp [zsqrt2Norm]

theorem zsqrt2Norm_mul (x y : ZSqrt2) :
    zsqrt2Norm (x * y) = zsqrt2Norm x * zsqrt2Norm y := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  simp only [zsqrt2Norm, ZSqrt2.mul_a, ZSqrt2.mul_b]
  have h1 : (a * c + 2 * b * d) * (a * c + 2 * b * d) -
            2 * (a * d + b * c) * (a * d + b * c) =
            a * a * c * c - 2 * a * a * d * d - 2 * b * b * c * c + 4 * b * b * d * d := by
    simp only [Int.add_mul, Int.mul_add]
    have t1 : a * c * (a * c) = a * a * c * c := by ac_rfl
    have t2 : a * c * (2 * b * d) = 2 * (a * b * c * d) := by ac_rfl
    have t3 : 2 * b * d * (a * c) = 2 * (a * b * c * d) := by ac_rfl
    have t4 : 2 * b * d * (2 * b * d) = 4 * b * b * d * d := by ac_rfl
    have t5 : 2 * (a * d) * (a * d) = 2 * a * a * d * d := by ac_rfl
    have t6 : 2 * (a * d) * (b * c) = 2 * (a * b * c * d) := by ac_rfl
    have t7 : 2 * (b * c) * (a * d) = 2 * (a * b * c * d) := by ac_rfl
    have t8 : 2 * (b * c) * (b * c) = 2 * b * b * c * c := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6, t7, t8]; omega
  have h2 : (a * a - 2 * b * b) * (c * c - 2 * d * d) =
            a * a * c * c - 2 * a * a * d * d - 2 * b * b * c * c + 4 * b * b * d * d := by
    simp only [Int.sub_mul, Int.mul_sub]
    have t1 : a * a * (c * c) = a * a * c * c := by ac_rfl
    have t2 : a * a * (2 * d * d) = 2 * a * a * d * d := by ac_rfl
    have t3 : 2 * b * b * (c * c) = 2 * b * b * c * c := by ac_rfl
    have t4 : 2 * b * b * (2 * d * d) = 4 * b * b * d * d := by ac_rfl
    rw [t1, t2, t3, t4]; omega
  rw [h1, h2]

theorem zsqrt2Norm_pow (x : ZSqrt2) (n : Nat) :
    zsqrt2Norm (zsqrt2Pow x n) = zsqrt2Norm x ^ n := by
  induction n with
  | zero => simp [zsqrt2Pow, zsqrt2Norm, ZSqrt2.one]
  | succ k ih =>
    rw [Int.pow_succ]
    change zsqrt2Norm (zsqrt2Pow x k * x) = zsqrt2Norm x ^ k * zsqrt2Norm x
    rw [zsqrt2Norm_mul, ih]

/-- Homogenized Chebyshev polynomial over `Z[sqrt 2]`: represents `q^n C_n(alpha / q)`. -/
def chebZSqrt2Hom : Nat → ZSqrt2 → Int → ZSqrt2
  | 0, _, _ => ZSqrt2.ofInt 2
  | 1, α, _ => α
  | n + 2, α, q => α * chebZSqrt2Hom (n + 1) α q - ZSqrt2.ofInt (q * q) * chebZSqrt2Hom n α q

/-- Algebraic pi-rationality predicate for `2 cos(theta) = alpha / q` in `Q(sqrt 2)`. -/
def IsPiRationalZSqrt2Hom (α : ZSqrt2) (q : Int) : Prop :=
  q > 0 ∧ ∃ n : Nat, n ≥ 1 ∧
    (chebZSqrt2Hom n α q = ZSqrt2.ofInt (2 * q ^ n) ∨
     chebZSqrt2Hom n α q = ZSqrt2.ofInt (-(2 * q ^ n)))

/-- Algebraic pi-rationality predicate for `4 cos^2(theta) = alpha / q` in `Q(sqrt 2)`. -/
def IsPiRationalSqZSqrt2Hom (α : ZSqrt2) (q : Int) : Prop :=
  q > 0 ∧ ∃ n : Nat, n ≥ 1 ∧
    chebZSqrt2Hom n (α - ZSqrt2.ofInt (2 * q)) q = ZSqrt2.ofInt (2 * q ^ n)

private theorem chebZSqrt2Hom_sub_pow_dvd_aux (m : Nat) (α : ZSqrt2) (q : Int) :
    ∃ r : ZSqrt2, chebZSqrt2Hom (m + 1) α q - zsqrt2Pow α (m + 1) = ZSqrt2.ofInt q * r := by
  induction m with
  | zero =>
    refine ⟨ZSqrt2.zero, ?_⟩
    change α - ZSqrt2.one * α = ZSqrt2.ofInt q * ZSqrt2.zero
    rw [zsqrt2_one_mul]; apply ZSqrt2.ext <;> simp
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨ZSqrt2.ofInt (-2 * q), ?_⟩
      change α * α - ZSqrt2.ofInt (q * q) * ZSqrt2.ofInt 2 - (ZSqrt2.one * α * α) =
             ZSqrt2.ofInt q * ZSqrt2.ofInt (-2 * q)
      rw [zsqrt2_one_mul]
      apply ZSqrt2.ext
      · simp only [ZSqrt2.sub_a, ZSqrt2.mul_a, ZSqrt2.ofInt_a, ZSqrt2.ofInt_b]
        have : q * (-2 * q) = -(q * q * 2) := by
          have t1 : q * ((-2 : Int) * q) = (-2 : Int) * (q * q) := by ac_rfl
          have t2 : q * q * 2 = 2 * (q * q) := by ac_rfl
          omega
        omega
      · simp
    | succ j =>
      rcases ih with ⟨r, hr⟩
      refine ⟨α * r - ZSqrt2.ofInt q * chebZSqrt2Hom (j + 1) α q, ?_⟩
      have hrec : chebZSqrt2Hom (j + 3) α q =
          α * chebZSqrt2Hom (j + 2) α q - ZSqrt2.ofInt (q * q) * chebZSqrt2Hom (j + 1) α q := rfl
      have hp : zsqrt2Pow α (j + 3) = α * zsqrt2Pow α (j + 2) := by
        change zsqrt2Pow α (j + 2) * α = α * zsqrt2Pow α (j + 2)
        exact ZSqrt2.mul_comm _ _
      rw [hrec, hp, zsqrt2_mul_sub]
      have h1 : α * chebZSqrt2Hom (j + 2) α q - α * zsqrt2Pow α (j + 2) = ZSqrt2.ofInt q * (α * r) := by
        rw [← zsqrt2_mul_sub, hr, ← zsqrt2_mul_assoc, ZSqrt2.mul_comm α (ZSqrt2.ofInt q), zsqrt2_mul_assoc]
      have h2 : ZSqrt2.ofInt (q * q) * chebZSqrt2Hom (j + 1) α q =
                ZSqrt2.ofInt q * (ZSqrt2.ofInt q * chebZSqrt2Hom (j + 1) α q) := by
        rw [zsqrt2_ofInt_mul, zsqrt2_mul_assoc]
      rw [h2, ← h1]
      apply ZSqrt2.ext <;> simp <;> omega

theorem chebZSqrt2Hom_sub_pow_dvd (n : Nat) (hn : n ≥ 1) (α : ZSqrt2) (q : Int) :
    ∃ r : ZSqrt2, chebZSqrt2Hom n α q - zsqrt2Pow α n = ZSqrt2.ofInt q * r := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ m => exact chebZSqrt2Hom_sub_pow_dvd_aux m α q

/-- General Norm Obstruction in `Z[sqrt 2]` (handles non-monic `2 cos(theta) = alpha / q`). -/
theorem not_piRationalZSqrt2Hom_of_norm_coprime {α : ZSqrt2} {q d : Int}
    (hd : d > 1) (hdq : d ∣ q) (hcop : Nat.gcd d.natAbs (zsqrt2Norm α).natAbs = 1) :
    ¬ IsPiRationalZSqrt2Hom α q := by
  intro ⟨_, n, hn, hcheb⟩
  have ⟨r, hr⟩ := chebZSqrt2Hom_sub_pow_dvd n hn α q
  have hqn : ∃ m : Int, q ^ n = q * m := by
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
    | succ k => exact ⟨q ^ k, by rw [Int.pow_succ]; ac_rfl⟩
  rcases hqn with ⟨m, hm⟩
  have hcheb_mul : ∃ s : ZSqrt2, chebZSqrt2Hom n α q = ZSqrt2.ofInt q * s := by
    rcases hcheb with hpos | hneg
    · refine ⟨ZSqrt2.ofInt (2 * m), ?_⟩
      rw [hpos, hm, ← zsqrt2_ofInt_mul]; congr 1; ac_rfl
    · refine ⟨ZSqrt2.ofInt (-(2 * m)), ?_⟩
      rw [hneg, hm, ← zsqrt2_ofInt_mul]; congr 1
      have : q * -(2 * m) = -(2 * (q * m)) := by rw [Int.mul_neg]; congr 1; ac_rfl
      exact this.symm
  rcases hcheb_mul with ⟨s, hs⟩
  have hdiv : zsqrt2Pow α n = ZSqrt2.ofInt q * (s - r) := by
    rw [zsqrt2_mul_sub, ← hs, ← hr]
    apply ZSqrt2.ext <;> simp <;> omega
  have hnorm : zsqrt2Norm α ^ n = q * q * zsqrt2Norm (s - r) := by
    rw [← zsqrt2Norm_pow, hdiv, zsqrt2Norm_mul, zsqrt2Norm_ofInt]
  have hdvd_norm : d ∣ zsqrt2Norm α ^ n := by
    rcases hdq with ⟨k, hk⟩
    refine ⟨k * q * zsqrt2Norm (s - r), ?_⟩
    rw [hnorm, hk]; ac_rfl
  exact int_not_dvd_pow_of_coprime hd hcop hdvd_norm

/-- General Norm Obstruction for squared cosines `4 cos^2(theta) = alpha / q` in `Z[sqrt 2]`. -/
theorem not_piRationalSqZSqrt2Hom_of_norm_coprime {α : ZSqrt2} {q d : Int}
    (hd : d > 1) (hdq : d ∣ q) (hcop : Nat.gcd d.natAbs (zsqrt2Norm α).natAbs = 1) :
    ¬ IsPiRationalSqZSqrt2Hom α q := by
  intro ⟨hq, n, hn, hcheb⟩
  have hβ_norm : d ∣ (zsqrt2Norm (α - ZSqrt2.ofInt (2 * q)) - zsqrt2Norm α) := by
    rcases hdq with ⟨k, hk⟩
    cases α with | mk a b =>
    simp only [zsqrt2Norm, ZSqrt2.sub_a, ZSqrt2.sub_b, ZSqrt2.ofInt_a, ZSqrt2.ofInt_b, Int.sub_zero]
    refine ⟨k * (4 * q - 4 * a), ?_⟩
    have hexp : (a - 2 * q) * (a - 2 * q) - 2 * b * b - (a * a - 2 * b * b) =
        q * (4 * q - 4 * a) := by
      simp only [Int.sub_mul, Int.mul_sub]
      have h1 : 2 * q * a = a * (2 * q) := by ac_rfl
      have h2 : q * (4 * q) = 2 * q * (2 * q) := by
        have : 2 * q * (2 * q) = (2 * 2) * (q * q) := by ac_rfl
        have : q * (4 * q) = 4 * (q * q) := by ac_rfl
        omega
      have h3 : q * (4 * a) = 2 * (a * (2 * q)) := by
        have : 2 * (a * (2 * q)) = (2 * 2) * (a * q) := by ac_rfl
        have : q * (4 * a) = 4 * (a * q) := by ac_rfl
        omega
      omega
    rw [hexp, hk]; ac_rfl
  have hcop_β : Nat.gcd d.natAbs (zsqrt2Norm (α - ZSqrt2.ofInt (2 * q))).natAbs = 1 := by
    have hd_all : ∀ g : Nat, g ∣ d.natAbs → g ∣ (zsqrt2Norm (α - ZSqrt2.ofInt (2 * q))).natAbs →
        g ∣ (zsqrt2Norm α).natAbs := by
      intro g hgd hgβ
      have h1 : (g : Int) ∣ d := Int.ofNat_dvd_left.mpr hgd
      have h2 : (g : Int) ∣ zsqrt2Norm (α - ZSqrt2.ofInt (2 * q)) := Int.ofNat_dvd_left.mpr hgβ
      have h3 : (g : Int) ∣ (zsqrt2Norm (α - ZSqrt2.ofInt (2 * q)) - zsqrt2Norm α) :=
        Int.dvd_trans h1 hβ_norm
      have h4 := Int.dvd_sub h2 h3
      have heq : zsqrt2Norm (α - ZSqrt2.ofInt (2 * q)) -
          (zsqrt2Norm (α - ZSqrt2.ofInt (2 * q)) - zsqrt2Norm α) = zsqrt2Norm α := by omega
      rw [heq] at h4
      exact Int.ofNat_dvd_left.mp h4
    have g1 : Nat.gcd d.natAbs (zsqrt2Norm (α - ZSqrt2.ofInt (2 * q))).natAbs ∣ d.natAbs :=
      Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd d.natAbs (zsqrt2Norm (α - ZSqrt2.ofInt (2 * q))).natAbs ∣
        (zsqrt2Norm (α - ZSqrt2.ofInt (2 * q))).natAbs := Nat.gcd_dvd_right _ _
    have g4 := Nat.dvd_gcd g1 (hd_all _ g1 g2)
    rw [hcop] at g4
    exact Nat.eq_one_of_dvd_one g4
  exact not_piRationalZSqrt2Hom_of_norm_coprime hd hdq hcop_β ⟨hq, n, hn, Or.inl hcheb⟩

/-- Computable exact nonnegativity check for `a + b sqrt 2 >= 0`. -/
def zsqrt2NonnegB (x : ZSqrt2) : Bool :=
  (x == ZSqrt2.zero) ||
  (decide (x.a ≥ 0) && decide (x.b ≥ 0) && (decide (x.a > 0) || decide (x.b > 0))) ||
  (decide (x.a > 0) && decide (x.b < 0) && decide (x.a * x.a > 2 * x.b * x.b)) ||
  (decide (x.a < 0) && decide (x.b > 0) && decide (2 * x.b * x.b > x.a * x.a))

theorem zsqrt2NonnegB_sound {x : ZSqrt2} (h : zsqrt2NonnegB x = true) :
    x = ZSqrt2.zero ∨ ZSqrt2.Pos x := by
  simp only [zsqrt2NonnegB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  rcases h with ((h0 | ⟨⟨ha, hb⟩, hpos⟩) | ⟨⟨ha, hb⟩, hsq⟩) | ⟨⟨ha, hb⟩, hsq⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨ha, hb, hpos⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hsq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, hsq⟩))

/-! ### Part 2: `Z[phi]` Exact Sign Checker & Double-Angle Reduction for `H_3` -/

/-- Exact real positivity `a + b * phi > 0` (equivalently `(2a + b) + b sqrt 5 > 0`). -/
def zphiPos (x : ZPhi) : Prop :=
  let s := 2 * x.a + x.b
  (s ≥ 0 ∧ x.b ≥ 0 ∧ (s > 0 ∨ x.b > 0)) ∨
  (s > 0 ∧ x.b < 0 ∧ s * s > 5 * x.b * x.b) ∨
  (s < 0 ∧ x.b > 0 ∧ 5 * x.b * x.b > s * s)

/-- Computable exact nonnegativity check for `a + b phi >= 0`. -/
def zphiNonnegB (x : ZPhi) : Bool :=
  let s := 2 * x.a + x.b
  (x == ZPhi.zero) ||
  (decide (s ≥ 0) && decide (x.b ≥ 0) && (decide (s > 0) || decide (x.b > 0))) ||
  (decide (s > 0) && decide (x.b < 0) && decide (s * s > 5 * x.b * x.b)) ||
  (decide (s < 0) && decide (x.b > 0) && decide (5 * x.b * x.b > s * s))

theorem zphiNonnegB_sound {x : ZPhi} (h : zphiNonnegB x = true) :
    x = ZPhi.zero ∨ zphiPos x := by
  simp only [zphiNonnegB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  rcases h with ((h0 | ⟨⟨hs, hb⟩, hpos⟩) | ⟨⟨hs, hb⟩, hsq⟩) | ⟨⟨hs, hb⟩, hsq⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨hs, hb, hpos⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hs, hb, hsq⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hs, hb, hsq⟩))

/-- `chebZPhi` on embedded integers agrees with `chebHom`. -/
theorem chebZPhi_ofInt (n : Nat) (p q : Int) :
    ZPhi.chebZPhi n (ZPhi.ofInt p) q = ZPhi.ofInt (chebHom n p q) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    have ih1 := chebZPhi_ofInt (k + 1) p q
    have ih0 := chebZPhi_ofInt k p q
    simp only [ZPhi.chebZPhi, chebHom, ih1, ih0]
    apply ZPhi.ext <;> simp

/-- Exact Chebyshev product-to-sum identity in `Z[phi]`:
    `chebZPhi (a + k) α q * chebZPhi k α q = chebZPhi (a + 2k) α q + (q*q)^k * chebZPhi a α q`. -/
theorem chebZPhi_mul_add (k : Nat) (α : ZPhi) (q : Int) :
    ∀ a : Nat, ZPhi.chebZPhi (a + k) α q * ZPhi.chebZPhi k α q =
      ZPhi.chebZPhi (a + 2 * k) α q + ZPhi.ofInt ((q * q) ^ k) * ZPhi.chebZPhi a α q := by
  match k with
  | 0 =>
    intro a
    simp only [Nat.add_zero, Nat.mul_zero, Int.pow_zero, ZPhi.chebZPhi]
    apply ZPhi.ext <;> simp <;> omega
  | 1 =>
    intro a
    have e1 : a + 2 * 1 = a + 2 := by omega
    rw [e1, Int.pow_one]
    change ZPhi.chebZPhi (a + 1) α q * α =
      (α * ZPhi.chebZPhi (a + 1) α q - ZPhi.ofInt (q * q) * ZPhi.chebZPhi a α q) +
      ZPhi.ofInt (q * q) * ZPhi.chebZPhi a α q
    rw [ZPhi.mul_comm α (ZPhi.chebZPhi (a + 1) α q)]
    apply ZPhi.ext <;> simp <;> omega
  | m + 2 =>
    intro a
    have ihm1 := chebZPhi_mul_add (m + 1) α q
    have ihm0 := chebZPhi_mul_add m α q
    have b1 := ihm1 (a + 2)
    have b2 := ihm1 a
    have b3 := ihm0 (a + 2)
    have hrec_k : ZPhi.chebZPhi (m + 2) α q =
        α * ZPhi.chebZPhi (m + 1) α q - ZPhi.ofInt (q * q) * ZPhi.chebZPhi m α q := rfl
    have hrec_a : α * ZPhi.chebZPhi (a + m + 2) α q =
        ZPhi.chebZPhi (a + m + 3) α q + ZPhi.ofInt (q * q) * ZPhi.chebZPhi (a + m + 1) α q := by
      have hr : ZPhi.chebZPhi (a + m + 1 + 2) α q =
          α * ZPhi.chebZPhi (a + m + 1 + 1) α q - ZPhi.ofInt (q * q) * ZPhi.chebZPhi (a + m + 1) α q := rfl
      have e1 : a + m + 1 + 2 = a + m + 3 := by omega
      have e2 : a + m + 1 + 1 = a + m + 2 := by omega
      rw [e1, e2] at hr
      rw [hr]; apply ZPhi.ext <;> simp <;> omega
    have hpow1 : ZPhi.ofInt ((q * q) ^ (m + 1)) = ZPhi.ofInt (q * q) * ZPhi.ofInt ((q * q) ^ m) := by
      rw [Int.pow_succ, Int.mul_comm, ZPhi.ofInt_mul]
    have hpow2 : ZPhi.ofInt ((q * q) ^ (m + 2)) = ZPhi.ofInt (q * q) * ZPhi.ofInt ((q * q) ^ (m + 1)) := by
      rw [Int.pow_succ, Int.mul_comm, ZPhi.ofInt_mul]
    have e1 : a + (m + 2) = a + m + 2 := by omega
    have e2 : a + 2 + (m + 1) = a + m + 3 := by omega
    have e3 : a + 2 + 2 * (m + 1) = a + 2 * (m + 2) := by omega
    have e4 : a + (m + 1) = a + m + 1 := by omega
    have e5 : a + 2 + m = a + m + 2 := by omega
    have e6 : a + 2 + 2 * m = a + 2 * (m + 1) := by omega
    rw [e2, e3] at b1
    rw [e4] at b2
    rw [e5, e6] at b3
    rw [e1, hrec_k, ZPhi.mul_sub]
    have tA : ZPhi.chebZPhi (a + m + 2) α q * (α * ZPhi.chebZPhi (m + 1) α q) =
              (α * ZPhi.chebZPhi (a + m + 2) α q) * ZPhi.chebZPhi (m + 1) α q := by
      rw [← ZPhi.mul_assoc, ZPhi.mul_comm (ZPhi.chebZPhi (a + m + 2) α q) α]
    rw [tA, hrec_a, ZPhi.add_mul, b1]
    have tB : ZPhi.ofInt (q * q) * ZPhi.chebZPhi (a + m + 1) α q * ZPhi.chebZPhi (m + 1) α q =
              ZPhi.ofInt (q * q) * (ZPhi.chebZPhi (a + m + 1) α q * ZPhi.chebZPhi (m + 1) α q) :=
      ZPhi.mul_assoc _ _ _
    have tC : ZPhi.chebZPhi (a + m + 2) α q * (ZPhi.ofInt (q * q) * ZPhi.chebZPhi m α q) =
              ZPhi.ofInt (q * q) * (ZPhi.chebZPhi (a + m + 2) α q * ZPhi.chebZPhi m α q) := by
      rw [← ZPhi.mul_assoc, ZPhi.mul_comm (ZPhi.chebZPhi (a + m + 2) α q) (ZPhi.ofInt (q * q)),
          ZPhi.mul_assoc]
    rw [tB, b2, tC, b3, hpow2, ZPhi.mul_add, ZPhi.mul_add]
    have tD : ZPhi.ofInt (q * q) * (ZPhi.ofInt ((q * q) ^ m) * ZPhi.chebZPhi (a + 2) α q) =
              ZPhi.ofInt ((q * q) ^ (m + 1)) * ZPhi.chebZPhi (a + 2) α q := by
      rw [← ZPhi.mul_assoc, ← hpow1]
    have tE : ZPhi.ofInt (q * q) * (ZPhi.ofInt ((q * q) ^ (m + 1)) * ZPhi.chebZPhi a α q) =
              ZPhi.ofInt (q * q) * ZPhi.ofInt ((q * q) ^ (m + 1)) * ZPhi.chebZPhi a α q :=
      (ZPhi.mul_assoc _ _ _).symm
    rw [tD, tE]
    apply ZPhi.ext <;> simp <;> omega

theorem chebZPhi_double (n : Nat) (α : ZPhi) (q : Int) :
    ZPhi.chebZPhi (2 * n) α q =
      ZPhi.chebZPhi n α q * ZPhi.chebZPhi n α q - ZPhi.ofInt (2 * (q * q) ^ n) := by
  have h := chebZPhi_mul_add n α q 0
  simp only [Nat.zero_add, ZPhi.chebZPhi] at h
  have hc : ZPhi.ofInt ((q * q) ^ n) * ZPhi.ofInt 2 = ZPhi.ofInt (2 * (q * q) ^ n) := by
    rw [← ZPhi.ofInt_mul, Int.mul_comm]
  rw [hc] at h
  rw [h]; apply ZPhi.ext <;> simp <;> omega

theorem chebZPhi_even_eq (n : Nat) (α : ZPhi) (q : Int) :
    ZPhi.chebZPhi (2 * n) α q = ZPhi.chebZPhi n (α * α - ZPhi.ofInt (2 * (q * q))) (q * q) := by
  match n with
  | 0 => rfl
  | 1 =>
    simp only [ZPhi.chebZPhi]
    have hc : ZPhi.ofInt (q * q) * ZPhi.ofInt 2 = ZPhi.ofInt (2 * (q * q)) := by
      rw [← ZPhi.ofInt_mul, Int.mul_comm]
    rw [hc]
  | k + 2 =>
    have ih1 := chebZPhi_even_eq (k + 1) α q
    have ih0 := chebZPhi_even_eq k α q
    have hadd := chebZPhi_mul_add 2 α q (2 * k)
    have h2 : ZPhi.chebZPhi 2 α q = α * α - ZPhi.ofInt (2 * (q * q)) := by
      change α * α - ZPhi.ofInt (q * q) * ZPhi.ofInt 2 = _
      rw [← ZPhi.ofInt_mul, Int.mul_comm]
    have e1 : 2 * k + 2 = 2 * (k + 1) := by omega
    have e2 : 2 * k + 2 * 2 = 2 * (k + 2) := by omega
    have e3 : (q * q) ^ 2 = (q * q) * (q * q) := by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [e1, e2, h2, e3] at hadd
    simp only [ZPhi.chebZPhi, ← ih1, ← ih0]
    rw [ZPhi.mul_comm (α * α - ZPhi.ofInt (2 * (q * q))) (ZPhi.chebZPhi (2 * (k + 1)) α q), hadd]
    apply ZPhi.ext <;> simp <;> omega

private theorem int_pow_sq_mul_geo (q : Int) (n : Nat) : (q ^ n) * (q ^ n) = (q * q) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have : q ^ k * q * (q ^ k * q) = (q ^ k * q ^ k) * (q * q) := by ac_rfl
    rw [this, ih]

/-- Double-angle reduction in `Z[phi]`: if `(alpha - 2 q)^2 = ofInt r`, then
    `IsPiRationalSqZPhi alpha q → IsPiRationalSqRat r (q * q)`. -/
theorem isPiRationalSqZPhi_implies_sq_rat {α : ZPhi} {q r : Int}
    (hsq : (α - ZPhi.ofInt (2 * q)) * (α - ZPhi.ofInt (2 * q)) = ZPhi.ofInt r)
    (h : ZPhi.IsPiRationalSqZPhi α q) :
    IsPiRationalSqRat r (q * q) := by
  rcases h with ⟨hq, n, hn, hcheb⟩
  let β := α - ZPhi.ofInt (2 * q)
  have hev := chebZPhi_even_eq n β q
  have hdbl := chebZPhi_double n β q
  have hrhs : ZPhi.chebZPhi (2 * n) β q = ZPhi.ofInt (2 * (q * q) ^ n) := by
    rw [hdbl, hcheb, ← ZPhi.ofInt_mul]
    have h4 : 2 * q ^ n * (2 * q ^ n) = 4 * (q * q) ^ n := by
      have : 2 * q ^ n * (2 * q ^ n) = (2 * 2) * (q ^ n * q ^ n) := by ac_rfl
      rw [this, int_pow_sq_mul_geo]; omega
    rw [h4]
    apply ZPhi.ext <;> simp <;> omega
  have hlhs : ZPhi.chebZPhi (2 * n) β q = ZPhi.ofInt (chebHom n (r - 2 * (q * q)) (q * q)) := by
    rw [hev, hsq]
    have hsub : ZPhi.ofInt r - ZPhi.ofInt (2 * (q * q)) = ZPhi.ofInt (r - 2 * (q * q)) := by
      apply ZPhi.ext <;> simp
    rw [hsub, chebZPhi_ofInt]
  have heq : ZPhi.ofInt (chebHom n (r - 2 * (q * q)) (q * q)) = ZPhi.ofInt (2 * (q * q) ^ n) :=
    hlhs.symm.trans hrhs
  have hint : chebHom n (r - 2 * (q * q)) (q * q) = 2 * (q * q) ^ n :=
    congrArg ZPhi.a heq
  exact ⟨Int.mul_pos hq hq, n, hn, hint⟩

/-! ### Part 3: `B_n = C_n` (`n >= 2`) Exact Algebraic Classification -/

/-- Exact normalized root count of `B_n` (= `C_n`): `2n` axis + `2n(n-1)` diagonal = `2n^2`. -/
theorem B_n_root_count (n : Nat) (hn : n ≥ 1) :
    2 * n + 2 * n * (n - 1) = 2 * n * n := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have h1 : 2 * (k + 1) * (k + 1) = 2 * (k + 1) * k + 2 * (k + 1) := Nat.mul_succ _ _
    omega

/-- `B_n = C_n` (`n >= 2`) nearest-neighbor packing separation: `cos(alpha_nn) = sqrt(2)/2`,
    i.e. `4 cos^2(alpha_nn) = 2` (`alpha_nn = pi/4`). -/
theorem B_n_pack_rational : IsPiRationalSqRat 2 1 :=
  ⟨by omega, 4, by omega, rfl⟩

/-- Exact comparison between the `B_n` diagonal `(1,...,1)/sqrt(n)` (`||y_diag||^2 = n/2` at `M=1`)
    and the short-long bisector `(1, sqrt 2 - 1, ..., sqrt 2 - 1)`
    (`||y_bis||^2 = (3n - 2) - 2(n - 1) sqrt 2` at `M=1`):
    - At `n = 2`, the bisector strictly beats the diagonal (`4 - 2 sqrt 2 > 1`, i.e., `2(4 - 2 sqrt 2) > 2`).
    - For ALL `n >= 3`, the diagonal strictly beats the bisector
      (`n > 2((3n - 2) - 2(n - 1) sqrt 2)`, equivalently `7 n^2 - 24 n + 16 > 0`). -/
theorem B_n_bisector_vs_diagonal_n2 :
    ZSqrt2.Pos (ZSqrt2.mk 4 (-2) - ZSqrt2.ofInt 1) :=
  Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)

theorem B_n_bisector_vs_diagonal_ge3 (n : Nat) (hn : n ≥ 3) :
    ZSqrt2.Pos (ZSqrt2.ofInt (n : Int) -
      ZSqrt2.ofInt 2 * ZSqrt2.mk (3 * (n : Int) - 2) (-(2 * ((n : Int) - 1)))) := by
  refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
  · simp only [ZSqrt2.sub_a, ZSqrt2.ofInt_a, ZSqrt2.mul_a, ZSqrt2.ofInt_b]
    omega
  · simp only [ZSqrt2.sub_b, ZSqrt2.ofInt_b, ZSqrt2.mul_b, ZSqrt2.ofInt_a]
    omega
  · simp only [ZSqrt2.sub_a, ZSqrt2.sub_b, ZSqrt2.ofInt_a, ZSqrt2.ofInt_b,
      ZSqrt2.mul_a, ZSqrt2.mul_b]
    have ha : (n : Int) - (2 * (3 * (n : Int) - 2) + 2 * 0 * -(2 * ((n : Int) - 1))) =
        -(5 * (n : Int) - 4) := by omega
    have hb : 0 - (2 * -(2 * ((n : Int) - 1)) + 0 * (3 * (n : Int) - 2)) =
        4 * ((n : Int) - 1) := by omega
    rw [ha, hb]
    -- Show 2 * (4*(n-1)) * (4*(n-1)) > (-(5n-4)) * (-(5n-4)), i.e. 7 n^2 - 24 n + 16 > 0
    let k : Int := (n : Int) - 3
    have hk : k ≥ 0 := by omega
    have hnk : (n : Int) = k + 3 := by omega
    rw [hnk]
    have hexp : 2 * (4 * (k + 3 - 1)) * (4 * (k + 3 - 1)) -
        (-(5 * (k + 3) - 4)) * (-(5 * (k + 3) - 4)) =
        7 * (k * k) + 18 * k + 7 := by
      have e1 : k + 3 - 1 = k + 2 := by omega
      have e2 : -(5 * (k + 3) - 4) = -(5 * k + 11) := by omega
      rw [e1, e2, Int.neg_mul_neg]
      simp only [Int.mul_add, Int.add_mul]
      have t1 : 2 * (4 * k) * (4 * k) = 32 * (k * k) := by ac_rfl
      have t2 : 2 * (4 * k) * (4 * 2) = 64 * k := by ac_rfl
      have t3 : 2 * (4 * 2) * (4 * k) = 64 * k := by ac_rfl
      have t4 : 2 * (4 * 2) * (4 * 2) = 128 := by decide
      have t5 : 5 * k * (5 * k) = 25 * (k * k) := by ac_rfl
      have t6 : 5 * k * 11 = 55 * k := by ac_rfl
      have t7 : 11 * (5 * k) = 55 * k := by ac_rfl
      omega
    have hkk : k * k ≥ 0 := Int.mul_nonneg hk hk
    omega

/-- `B_2 = C_2` covering parameter: `4 cos^2(pi/8) = 2 + sqrt 2` (`C_8(sqrt 2) = 2`). -/
theorem B_2_cov_pi_rational : ZSqrt2.IsPiRationalSqZSqrt2 (ZSqrt2.mk 2 1) :=
  ⟨8, by omega, rfl⟩

/-- For all `n >= 3`, `4 cos^2(theta_cov(B_n)) = 8 / n` is pi-rational iff `n = 4 ∨ n = 8`. -/
theorem B_n_cov_pi_rational_iff (n : Nat) (hn : n ≥ 3) :
    IsPiRationalSqRat 8 (n : Int) ↔ (n = 4 ∨ n = 8) := by
  constructor
  · intro h
    by_cases h3 : n = 3
    · subst h3
      exact False.elim (not_piRationalSq_of_not_dvd (by omega) (by decide) h)
    · have hn4 : n ≥ 4 := by omega
      by_cases hdiv : (n : Int) ∣ 8
      · exact (eight_dvd_iff_n n hn4).mp hdiv
      · exact False.elim (not_piRationalSq_of_not_dvd (by omega) hdiv h)
  · rintro (rfl | rfl)
    · exact ⟨by omega, 4, by omega, rfl⟩  -- B_4: 8/4 = 2 (pi/4)
    · exact ⟨by omega, 3, by omega, rfl⟩  -- B_8: 8/8 = 1 (pi/3)

/-- Complete algebraic `B_n = C_n` (`n >= 2`) dichotomy: Class I iff `n ∈ {2, 4, 8}`, Class II otherwise. -/
theorem B_n_algebraic_dichotomy (n : Nat) (hn : n ≥ 2) :
    (n = 2 → HasDichotomyClass (IsPiRationalSqRat 2 1)
      (ZSqrt2.IsPiRationalSqZSqrt2 (ZSqrt2.mk 2 1)) .classI_dualRational) ∧
    ((n = 4 ∨ n = 8) → HasDichotomyClass (IsPiRationalSqRat 2 1)
      (IsPiRationalSqRat 8 (n : Int)) .classI_dualRational) ∧
    ((n ≥ 3 ∧ n ≠ 4 ∧ n ≠ 8) → HasDichotomyClass (IsPiRationalSqRat 2 1)
      (IsPiRationalSqRat 8 (n : Int)) .classII_packRational_covDefect) := by
  refine ⟨fun _ => ⟨B_n_pack_rational, B_2_cov_pi_rational⟩,
          fun h48 => ⟨B_n_pack_rational, (B_n_cov_pi_rational_iff n (by omega)).mpr h48⟩,
          fun hother => ⟨B_n_pack_rational, fun hc => ?_⟩⟩
  have h := (B_n_cov_pi_rational_iff n hother.1).mp hc
  omega

/-! ### Part 4: `F_4` (48 Normalized Roots on `S^3` = `D_4 U D_4^*`) Exact Root & Deep-Hole Certificates -/

/-- Dot product of lists in `ZSqrt2`. -/
def dotZSqrt2 : List ZSqrt2 → List ZSqrt2 → ZSqrt2
  | x :: xs, y :: ys => x * y + dotZSqrt2 xs ys
  | _, _ => ZSqrt2.zero

/-- All 48 normalized unit roots of `F_4`, scaled by `2` so every coordinate lies in `Z[sqrt 2]`
    and every root has exact squared norm `⟨4, 0⟩`. -/
def f4RootsScaled2 : List (List ZSqrt2) :=
  let z0 : ZSqrt2 := ⟨0, 0⟩
  let p2 : ZSqrt2 := ⟨2, 0⟩
  let m2 : ZSqrt2 := ⟨-2, 0⟩
  let ps : ZSqrt2 := ⟨0, 1⟩
  let ms : ZSqrt2 := ⟨0, -1⟩
  let p1 : ZSqrt2 := ⟨1, 0⟩
  let m1 : ZSqrt2 := ⟨-1, 0⟩
  -- 8 short axis roots: 2 * (±e_i)
  let axis := [
    [p2, z0, z0, z0], [m2, z0, z0, z0],
    [z0, p2, z0, z0], [z0, m2, z0, z0],
    [z0, z0, p2, z0], [z0, z0, m2, z0],
    [z0, z0, z0, p2], [z0, z0, z0, m2]
  ]
  -- 24 long diagonal roots: 2 * (±e_i ± e_j)/sqrt 2 = ±sqrt 2 e_i ± sqrt 2 e_j
  let s2 := [ps, ms]
  let diag01 := s2.flatMap fun a => s2.map fun b => [a, b, z0, z0]
  let diag02 := s2.flatMap fun a => s2.map fun b => [a, z0, b, z0]
  let diag03 := s2.flatMap fun a => s2.map fun b => [a, z0, z0, b]
  let diag12 := s2.flatMap fun a => s2.map fun b => [z0, a, b, z0]
  let diag13 := s2.flatMap fun a => s2.map fun b => [z0, a, z0, b]
  let diag23 := s2.flatMap fun a => s2.map fun b => [z0, z0, a, b]
  -- 16 short half-integer roots: 2 * (±1, ±1, ±1, ±1)/2 = (±1, ±1, ±1, ±1)
  let s1 := [p1, m1]
  let half := s1.flatMap fun a => s1.flatMap fun b => s1.flatMap fun c => s1.map fun d => [a, b, c, d]
  axis ++ diag01 ++ diag02 ++ diag03 ++ diag12 ++ diag13 ++ diag23 ++ half

/-- Deep-hole bisector `y = (1, sqrt 2 - 1, sqrt 2 - 1, 3 - 2 sqrt 2)` in `Z[sqrt 2]^4`. -/
def f4DeepHoleY : List ZSqrt2 :=
  [⟨1, 0⟩, ⟨-1, 1⟩, ⟨-1, 1⟩, ⟨3, -2⟩]

theorem f4_root_count : f4RootsScaled2.length = 48 := rfl

theorem f4_all_unit_norm :
    (f4RootsScaled2.all fun r => decide (r.length = 4 && dotZSqrt2 r r = ZSqrt2.ofInt 4)) = true := rfl

/-- Exact pairwise distinctness and packing separation `cos(alpha_nn) <= sqrt(2)/2`
    over all `48 * 47 = 2256` ordered pairs of distinct roots in `F_4`, with equality attained. -/
theorem f4_packing_certified :
    ((List.range 48).all fun i =>
      (List.range 48).all fun j =>
        if i = j then true
        else
          let u := f4RootsScaled2[i]?.getD []
          let v := f4RootsScaled2[j]?.getD []
          decide (u ≠ v) && zsqrt2NonnegB (ZSqrt2.mk 0 2 - dotZSqrt2 u v)) = true ∧
    dotZSqrt2 (f4RootsScaled2[0]?.getD []) (f4RootsScaled2[8]?.getD []) = ZSqrt2.mk 0 2 :=
  ⟨rfl, rfl⟩

/-- Exact deep-hole norm squared `||y||^2 = 8(3 - 2 sqrt 2) = 24 - 16 sqrt 2`,
    upper bound `<y, 2 r> <= 2` across all 48 roots, and exact 4-root touching count. -/
theorem f4_deep_hole_certified :
    dotZSqrt2 f4DeepHoleY f4DeepHoleY = ZSqrt2.mk 24 (-16) ∧
    (f4RootsScaled2.all fun r => zsqrt2NonnegB (ZSqrt2.ofInt 2 - dotZSqrt2 f4DeepHoleY r)) = true ∧
    (f4RootsScaled2.filter fun r => decide (dotZSqrt2 f4DeepHoleY r = ZSqrt2.ofInt 2)).length = 4 :=
  ⟨rfl, rfl, rfl⟩

/-- `F_4` covering parameters in `Z[sqrt 2]`:
    `4 cos^2(theta_cov) = (3 + 2 sqrt 2) / 2` (`f4CovAlpha / 2`),
    `2 cos(2 theta_cov) = (-1 + 2 sqrt 2) / 2` (`f4CovDoubleAlpha / 2`). -/
def f4CovAlpha : ZSqrt2 := ⟨3, 2⟩
def f4CovDoubleAlpha : ZSqrt2 := ⟨-1, 2⟩

theorem f4CovDoubleAlpha_eq : f4CovAlpha - ZSqrt2.ofInt 4 = f4CovDoubleAlpha := rfl

theorem f4CovAlpha_norm : zsqrt2Norm f4CovAlpha = 1 := rfl

theorem f4CovDoubleAlpha_norm : zsqrt2Norm f4CovDoubleAlpha = -7 := rfl

/-- Minimal polynomial of `y = 2 cos(2 theta_cov(F_4)) = (-1 + 2 sqrt 2)/2`:
    `4 y^2 + 4 y - 7 = 0` (cleared: `f4CovDoubleAlpha^2 + 2 f4CovDoubleAlpha - 7 = 0`). -/
theorem f4CovDoubleAlpha_minpoly :
    f4CovDoubleAlpha * f4CovDoubleAlpha + ZSqrt2.ofInt 2 * f4CovDoubleAlpha - ZSqrt2.ofInt 7 =
      ZSqrt2.zero := rfl

/-- Minimal polynomial of `u = 4 cos^2(theta_cov(F_4)) = (3 + 2 sqrt 2)/2`:
    `4 u^2 - 12 u + 1 = 0` (cleared: `f4CovAlpha^2 - 6 f4CovAlpha + 1 = 0`). -/
theorem f4CovAlpha_minpoly :
    f4CovAlpha * f4CovAlpha - ZSqrt2.ofInt 6 * f4CovAlpha + ZSqrt2.one = ZSqrt2.zero := rfl

/-- Algebraic pi-defect of `F_4` covering angle: `4 cos^2(theta_cov) = (3 + 2 sqrt 2) / 2`
    is non-monic over `Z[sqrt 2]` with norm `1` (and double-angle norm `-7`) coprime to `2`. -/
theorem f4_cov_pi_defect : ¬ IsPiRationalSqZSqrt2Hom f4CovAlpha 2 :=
  not_piRationalSqZSqrt2Hom_of_norm_coprime (d := 2) (by omega) ⟨1, rfl⟩ (by decide)

theorem f4_algebraic_classII :
    HasDichotomyClass (IsPiRationalSqRat 2 1) (IsPiRationalSqZSqrt2Hom f4CovAlpha 2)
      .classII_packRational_covDefect :=
  ⟨B_n_pack_rational, f4_cov_pi_defect⟩

/-! ### Part 5: `H_3` (30 Normalized Roots on `S^2` = Icosidodecahedron) Exact Certificates -/

/-- Dot product of lists in `ZPhi`. -/
def dotZPhi : List ZPhi → List ZPhi → ZPhi
  | x :: xs, y :: ys => x * y + dotZPhi xs ys
  | _, _ => ZPhi.zero

/-- All 30 normalized unit roots of `H_3` (icosidodecahedron vertices), scaled by `2` so every
    coordinate lies in `Z[phi]` and every root has exact squared norm `⟨4, 0⟩`. -/
def h3RootsScaled2 : List (List ZPhi) :=
  let z0 : ZPhi := ⟨0, 0⟩
  let p2 : ZPhi := ⟨2, 0⟩
  let m2 : ZPhi := ⟨-2, 0⟩
  let ph : ZPhi := ⟨0, 1⟩       -- phi
  let mph : ZPhi := ⟨0, -1⟩     -- -phi
  let p1 : ZPhi := ⟨1, 0⟩       -- 1
  let m1 : ZPhi := ⟨-1, 0⟩      -- -1
  let pi : ZPhi := ⟨-1, 1⟩      -- phi - 1 = 1/phi
  let mpi : ZPhi := ⟨1, -1⟩     -- -(phi - 1)
  let axis := [
    [p2, z0, z0], [m2, z0, z0],
    [z0, p2, z0], [z0, m2, z0],
    [z0, z0, p2], [z0, z0, m2]
  ]
  let cA := [ph, mph]
  let cB := [p1, m1]
  let cC := [pi, mpi]
  let perm0 := cA.flatMap fun a => cB.flatMap fun b => cC.map fun c => [a, b, c]
  let perm1 := cA.flatMap fun a => cB.flatMap fun b => cC.map fun c => [c, a, b]
  let perm2 := cA.flatMap fun a => cB.flatMap fun b => cC.map fun c => [b, c, a]
  axis ++ perm0 ++ perm1 ++ perm2

/-- Extreme rays of the fundamental Schwarz Weyl chamber of `H_3` adjacent to `r_0 = (1, 0, 0)`:
    - `h3RayRoot = (1, 0, 0)` (root vertex)
    - `h3RayTri  = (phi^2, 1, 0)` (triangular face shallow-hole center; equivalent to `(1,1,1)`)
    - `h3RayPent = (phi, 0, 1)` (pentagonal face TRUE deep-hole center; icosahedron vertex) -/
def h3RayRoot : List ZPhi := [⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]
def h3RayTri : List ZPhi := [⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩]
def h3RayPent : List ZPhi := [⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩]
def h3Root0Scaled2 : List ZPhi := [⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩]

theorem h3_root_count : h3RootsScaled2.length = 30 := rfl

theorem h3_all_unit_norm :
    (h3RootsScaled2.all fun r => decide (r.length = 3 && dotZPhi r r = ZPhi.ofInt 4)) = true := rfl

/-- Exact pairwise distinctness and packing separation `cos(alpha_nn) <= phi / 2`
    over all `30 * 29 = 870` ordered pairs of distinct roots in `H_3`, with equality attained. -/
theorem h3_packing_certified :
    ((List.range 30).all fun i =>
      (List.range 30).all fun j =>
        if i = j then true
        else
          let u := h3RootsScaled2[i]?.getD []
          let v := h3RootsScaled2[j]?.getD []
          decide (u ≠ v) && zphiNonnegB (ZPhi.mk 0 2 - dotZPhi u v)) = true ∧
    dotZPhi (h3RootsScaled2[0]?.getD []) (h3RootsScaled2[6]?.getD []) = ZPhi.mk 0 2 :=
  ⟨rfl, rfl⟩

/-- Exact Schwarz-cone nearest-root certification: for ALL 30 roots `r` of `H_3`,
    all three extreme rays (`h3RayRoot`, `h3RayTri`, `h3RayPent`) attain their global maximum
    inner product at `r_0 = (1, 0, 0)`. Consequently, every nonnegative linear combination
    `x = c_0 v_0 + c_1 v_1 + c_2 v_2` has `r_0` as its nearest root among all 30 roots! -/
theorem h3_schwarz_rays_nearest_root_certified :
    (h3RootsScaled2.all fun r =>
      zphiNonnegB (dotZPhi h3RayRoot h3Root0Scaled2 - dotZPhi h3RayRoot r) &&
      zphiNonnegB (dotZPhi h3RayTri h3Root0Scaled2 - dotZPhi h3RayTri r) &&
      zphiNonnegB (dotZPhi h3RayPent h3Root0Scaled2 - dotZPhi h3RayPent r)) = true := rfl

/-- Exact pentagonal deep-hole and triangular shallow-hole norms, inner products, and
    touching-root multiplicities (5 roots touch the pentagon center; 3 roots touch the triangle center). -/
theorem h3_holes_exact_certified :
    (dotZPhi h3RayPent h3RayPent = ZPhi.mk 2 1 ∧
     dotZPhi h3RayPent h3Root0Scaled2 = ZPhi.mk 0 2 ∧
     (h3RootsScaled2.filter fun r => decide (dotZPhi h3RayPent r = ZPhi.mk 0 2)).length = 5) ∧
    (dotZPhi h3RayTri h3RayTri = ZPhi.mk 3 3 ∧
     dotZPhi h3RayTri h3Root0Scaled2 = ZPhi.mk 2 2 ∧
     (h3RootsScaled2.filter fun r => decide (dotZPhi h3RayTri r = ZPhi.mk 2 2)).length = 3) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-- Exact covering parameters of `H_3`:
    - Pentagonal deep hole (TRUE global covering radius): `4 cos^2(theta_pent) = (8 + 4 phi) / 5`
      (`cos(theta_pent) = phi / sqrt(2 + phi)`, `4 cos^2(2 theta_pent) = 4/5`).
    - Triangular shallow hole (local Voronoi maximum): `4 cos^2(theta_tri) = (4 + 4 phi) / 3`
      (`cos(theta_tri) = phi / sqrt 3`, norm `-16` coprime to `3`).
    - Edge midpoint saddle point: `4 cos^2(pi / 10) = 2 + phi` (rational `pi / 10`). -/
def h3PentCovAlpha : ZPhi := ⟨8, 4⟩
def h3TriCovAlpha : ZPhi := ⟨4, 4⟩
def h3EdgeMidAlpha : ZPhi := ⟨2, 1⟩

/-- Exact strict hierarchy of the three `H_3` critical points (cleared denominators `15`):
    `3 * (8 + 4 phi) < 5 * (4 + 4 phi) < 15 * (2 + phi)`,
    i.e., `4 cos^2(theta_pent) < 4 cos^2(theta_tri) < 4 cos^2(pi/10)`,
    so `theta_edge = pi/10 < theta_tri < theta_pent = theta_cov(H_3)`. -/
theorem h3_hole_hierarchy_exact :
    zphiPos (ZPhi.ofInt 5 * h3TriCovAlpha - ZPhi.ofInt 3 * h3PentCovAlpha) ∧
    zphiPos (ZPhi.ofInt 15 * h3EdgeMidAlpha - ZPhi.ofInt 5 * h3TriCovAlpha) :=
  ⟨Or.inl ⟨by decide, by decide, Or.inr (by decide)⟩,
   Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)⟩

/-- Minimal polynomial of `u = 4 cos^2(theta_pent) = (8 + 4 phi) / 5`:
    `5 u^2 - 20 u + 16 = 0` (cleared: `h3PentCovAlpha^2 - 20 h3PentCovAlpha + 80 = 0`). -/
theorem h3PentCovAlpha_minpoly :
    h3PentCovAlpha * h3PentCovAlpha - ZPhi.ofInt 20 * h3PentCovAlpha + ZPhi.ofInt 80 =
      ZPhi.zero := rfl

/-- Exact algebraic pi-defect of the TRUE `H_3` pentagonal deep hole (`4 cos^2 = (8 + 4 phi) / 5`):
    reduces via exact double-angle squaring to `4 cos^2(2 theta_pent) = 20 / 25 = 4 / 5 ∉ Z`. -/
theorem h3_pent_cov_pi_defect : ¬ ZPhi.IsPiRationalSqZPhi h3PentCovAlpha 5 := by
  intro h
  have hsq : IsPiRationalSqRat 20 25 :=
    isPiRationalSqZPhi_implies_sq_rat (r := 20) rfl h
  exact not_piRationalSq_of_not_dvd (by omega) (by decide) hsq

theorem h3TriCovAlpha_norm : h3TriCovAlpha.norm = 16 := rfl

/-- Minimal polynomial of `u = 4 cos^2(theta_tri) = (4 + 4 phi) / 3`:
    `9 u^2 - 36 u + 16 = 0` (cleared: `h3TriCovAlpha^2 - 12 h3TriCovAlpha + 16 = 0`). -/
theorem h3TriCovAlpha_minpoly :
    h3TriCovAlpha * h3TriCovAlpha - ZPhi.ofInt 12 * h3TriCovAlpha + ZPhi.ofInt 16 =
      ZPhi.zero := rfl

/-- Exact algebraic pi-defect of the `H_3` triangular shallow hole (`4 cos^2 = (4 + 4 phi) / 3`):
    norm `N(4 + 4 phi) = 16` is coprime to `3`. -/
theorem h3_tri_cov_pi_defect : ¬ ZPhi.IsPiRationalSqZPhi h3TriCovAlpha 3 :=
  ZPhi.not_piRationalSqZPhi_of_norm_coprime (d := 3) (by omega) ⟨1, rfl⟩ (by decide)

/-- `H_3` packing (`alpha_nn = pi/5`, `2 cos(alpha_nn) = phi`) is pi-rational, while BOTH
    its true pentagonal deep hole and its triangular shallow hole are pi-defects: Class II. -/
theorem h3_algebraic_classII :
    HasDichotomyClass (ZPhi.IsPiRationalZPhi ZPhi.phi 1)
      (ZPhi.IsPiRationalSqZPhi h3PentCovAlpha 5) .classII_packRational_covDefect ∧
    ¬ ZPhi.IsPiRationalSqZPhi h3TriCovAlpha 3 :=
  ⟨⟨V120_pack_rational, h3_pent_cov_pi_defect⟩, h3_tri_cov_pi_defect⟩

end CoxeterPiDichotomy.NonADECoxeterGeo
