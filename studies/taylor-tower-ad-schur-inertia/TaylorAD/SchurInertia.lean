/-
TaylorAD Group 4: exact Schur-complement PSD/obstruction bridge for
Taylor-recovered Hessians (pure Init, Int). Cleared denominators throughout:
the Schur complement c - b*b/a is certified via the Bareiss pivot a*c - b*b.
-/

import TaylorAD.GuwHessian

namespace TaylorAD.SchurInertia

def quadForm2 (a b c x1 x2 : Int) : Int :=
  a * x1 * x1 + b * x1 * x2 + b * x1 * x2 + c * x2 * x2

def bareissPivot2 (a b c : Int) : Int := a * c - b * b

def det3 (a b c d e f : Int) : Int :=
  a * (c * f - e * e) - b * (b * f - d * e) + d * (b * e - c * d)

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.lt_trichotomy x 0 with
  | inl hlt => exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hlt hlt)
  | inr hge =>
    cases hge with
    | inl heq => rw [heq]; exact Int.le_refl 0
    | inr hgt => exact Int.le_of_lt (Int.mul_pos hgt hgt)

theorem nonneg_of_pos_mul_nonneg (k q : Int) (hk : 0 < k) (hkq : 0 ≤ k * q) :
    0 ≤ q := by
  cases Int.lt_trichotomy q 0 with
  | inl hlt =>
    have hneg : k * q < 0 := Int.mul_neg_of_pos_of_neg hk hlt
    exact absurd hkq (Int.not_le_of_gt hneg)
  | inr hge =>
    cases hge with
    | inl heq => rw [heq]; exact Int.le_refl 0
    | inr hgt => exact Int.le_of_lt hgt

theorem schur2_sos_identity (a b c x1 x2 : Int) :
    a * quadForm2 a b c x1 x2 =
      (a * x1 + b * x2) * (a * x1 + b * x2) + bareissPivot2 a b c * (x2 * x2) := by
  simp only [quadForm2, bareissPivot2, Int.sub_eq_add_neg, Int.mul_add,
    Int.mul_neg, Int.mul_comm, Int.mul_left_comm]
  omega

theorem schur2_psd (a b c x1 x2 : Int)
    (ha : 0 < a) (hp : 0 ≤ bareissPivot2 a b c) :
    0 ≤ quadForm2 a b c x1 x2 := by
  have h1 : 0 ≤ (a * x1 + b * x2) * (a * x1 + b * x2) :=
    sq_nonneg (a * x1 + b * x2)
  have h2 : 0 ≤ bareissPivot2 a b c * (x2 * x2) :=
    Int.mul_nonneg hp (sq_nonneg x2)
  have hsum : 0 ≤ a * quadForm2 a b c x1 x2 := by
    rw [schur2_sos_identity]
    exact Int.add_nonneg h1 h2
  exact nonneg_of_pos_mul_nonneg a (quadForm2 a b c x1 x2) ha hsum

theorem schur2_obstruction (a b c : Int)
    (ha : 0 < a) (hneg : bareissPivot2 a b c < 0) :
    quadForm2 a b c (-b) a < 0 := by
  have hid : a * quadForm2 a b c (-b) a = a * (a * bareissPivot2 a b c) := by
    simp only [quadForm2, bareissPivot2, Int.sub_eq_add_neg, Int.mul_add,
      Int.mul_neg, Int.mul_comm, Int.mul_left_comm]
    omega
  have hrhs : a * (a * bareissPivot2 a b c) < 0 :=
    Int.mul_neg_of_pos_of_neg ha (Int.mul_neg_of_pos_of_neg ha hneg)
  have hlhs : a * quadForm2 a b c (-b) a < 0 := hid ▸ hrhs
  cases Int.lt_trichotomy (quadForm2 a b c (-b) a) 0 with
  | inl hlt => exact hlt
  | inr hge =>
    have hnonneg : 0 ≤ quadForm2 a b c (-b) a := by
      cases hge with
      | inl heq => rw [heq]; exact Int.le_refl 0
      | inr hgt => exact Int.le_of_lt hgt
    exact absurd (Int.mul_nonneg (Int.le_of_lt ha) hnonneg)
      (Int.not_le_of_gt hlhs)

theorem det3_leading_minor_eval (a b c : Int) :
    det3 a b c 0 0 1 = bareissPivot2 a b c := by
  simp [det3, bareissPivot2]

theorem dirD2_eq_two_quad (a b c x y : Int) :
    GuwHessian.dirD2 a b c x y = 2 * quadForm2 a b c x y := by
  have h2 : 2 * b * x * y = b * x * y + b * x * y := by
    have h21 : 2 * b * x * y = 2 * (b * x * y) := by
      simp only [Int.mul_assoc]
    rw [h21]
    omega
  simp only [GuwHessian.dirD2, GuwHessian.quadDirC2, quadForm2, Int.mul_add]
  rw [h2]
  omega

theorem hessian_schur_psd_bridge (a b c x y : Int)
    (ha : 0 < a) (hschur : 0 ≤ a * c - b * b) :
    0 ≤ GuwHessian.dirD2 a b c x y := by
  have hpivot : 0 ≤ bareissPivot2 a b c := hschur
  have hform : 0 ≤ quadForm2 a b c x y := schur2_psd a b c x y ha hpivot
  rw [dirD2_eq_two_quad]
  omega

theorem hessian_schur_obstruction_bridge (a b c : Int)
    (ha : 0 < a) (hneg : a * c - b * b < 0) :
    GuwHessian.dirD2 a b c (-b) a < 0 := by
  have hpivot : bareissPivot2 a b c < 0 := hneg
  have hform : quadForm2 a b c (-b) a < 0 :=
    schur2_obstruction a b c ha hpivot
  rw [dirD2_eq_two_quad]
  omega

theorem nonvacuity_schur_inertia :
    (0 < (4 : Int) ∧ 0 ≤ bareissPivot2 4 2 3 ∧ 0 ≤ quadForm2 4 2 3 (-1) 2) ∧
    (0 < (2 : Int) ∧ bareissPivot2 2 3 4 < 0 ∧ quadForm2 2 3 4 (-3) 2 < 0) ∧
    (0 < (3 : Int) ∧ 0 ≤ 3 * 7 - 1 * 1 ∧ 0 ≤ GuwHessian.dirD2 3 1 7 2 (-1)) ∧
    det3 2 1 5 0 0 1 = bareissPivot2 2 1 5 := by
  decide

end TaylorAD.SchurInertia
