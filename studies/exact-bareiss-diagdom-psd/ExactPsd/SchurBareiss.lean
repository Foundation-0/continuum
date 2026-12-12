/-
Theorem 1: Exact fraction-free 2x2 & 3x3 Schur-complement /
Bareiss LDL^T positivity and negative-pivot obstructions (pure Init, Int).
-/

namespace ExactPsd.SchurBareiss

/-- 2x2 symmetric integer quadratic form: a*x1^2 + 2*b*x1*x2 + c*x2^2. -/
def quadForm2 (a b c x1 x2 : Int) : Int :=
  a * x1 * x1 + b * x1 * x2 + b * x1 * x2 + c * x2 * x2

/-- 3x3 symmetric integer quadratic form for [[a,b,d],[b,c,e],[d,e,f]]. -/
def quadForm3 (a b c d e f x1 x2 x3 : Int) : Int :=
  a * x1 * x1 + c * x2 * x2 + f * x3 * x3 +
    (b * x1 * x2 + b * x1 * x2) +
    (d * x1 * x3 + d * x1 * x3) +
    (e * x2 * x3 + e * x2 * x3)

/-- 2x2 Schur complement / Bareiss second pivot: a*c - b^2. -/
def pivot2 (a b c : Int) : Int := a * c - b * b

/-- 3x3 determinant / Bareiss third pivot: det([[a,b,d],[b,c,e],[d,e,f]]). -/
def det3 (a b c d e f : Int) : Int :=
  a * (c * f - e * e) - b * (b * f - d * e) + d * (b * e - c * d)

/-- Square of any integer is non-negative (constructive case split). -/
theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.lt_trichotomy x 0 with
  | inl hlt => exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hlt hlt)
  | inr hge =>
    cases hge with
    | inl heq => rw [heq]; exact Int.le_refl 0
    | inr hgt => exact Int.le_of_lt (Int.mul_pos hgt hgt)

/-- Cancellation of positive left factor in Int inequalities. -/
theorem nonneg_of_pos_mul_nonneg (k q : Int) (hk : 0 < k) (hkq : 0 ≤ k * q) : 0 ≤ q := by
  cases Int.lt_trichotomy q 0 with
  | inl hlt =>
    have hneg : k * q < 0 := Int.mul_neg_of_pos_of_neg hk hlt
    exact absurd hkq (Int.not_le_of_gt hneg)
  | inr hge =>
    cases hge with
    | inl heq => rw [heq]; exact Int.le_refl 0
    | inr hgt => exact Int.le_of_lt hgt

/-- Exact cleared-denominator 2x2 Schur-complement / LDL^T SOS identity. -/
theorem schur2_sos_identity (a b c x1 x2 : Int) :
    a * quadForm2 a b c x1 x2 =
      (a * x1 + b * x2) * (a * x1 + b * x2) + pivot2 a b c * (x2 * x2) := by
  simp only [quadForm2, pivot2, Int.sub_eq_add_neg, Int.mul_add,
    Int.mul_neg, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Theorem 1a: Exact 2x2 Bareiss/Schur PSD soundness over Int. -/
theorem theorem1_schur2_psd (a b c x1 x2 : Int)
    (ha : 0 < a) (hp2 : 0 ≤ pivot2 a b c) : 0 ≤ quadForm2 a b c x1 x2 := by
  have h1 : 0 ≤ (a * x1 + b * x2) * (a * x1 + b * x2) := sq_nonneg (a * x1 + b * x2)
  have h2 : 0 ≤ pivot2 a b c * (x2 * x2) := Int.mul_nonneg hp2 (sq_nonneg x2)
  have hsum : 0 ≤ a * quadForm2 a b c x1 x2 := by
    rw [schur2_sos_identity]
    exact Int.add_nonneg h1 h2
  exact nonneg_of_pos_mul_nonneg a (quadForm2 a b c x1 x2) ha hsum

/-- Theorem 1a obstruction: negative second pivot (a > 0, a*c - b^2 < 0) yields x with Q2 < 0. -/
theorem theorem1_schur2_obstruction (a b c : Int)
    (ha : 0 < a) (hneg : pivot2 a b c < 0) :
    quadForm2 a b c (-b) a < 0 := by
  have hid : a * quadForm2 a b c (-b) a = a * (a * pivot2 a b c) := by
    simp only [quadForm2, pivot2, Int.sub_eq_add_neg, Int.mul_add,
      Int.mul_neg, Int.mul_comm, Int.mul_left_comm]
    omega
  have hrhs : a * (a * pivot2 a b c) < 0 :=
    Int.mul_neg_of_pos_of_neg ha (Int.mul_neg_of_pos_of_neg ha hneg)
  have hlhs : a * quadForm2 a b c (-b) a < 0 := hid ▸ hrhs
  cases Int.lt_trichotomy (quadForm2 a b c (-b) a) 0 with
  | inl hlt => exact hlt
  | inr hge =>
    have hnonneg : 0 ≤ quadForm2 a b c (-b) a := by
      cases hge with
      | inl heq => rw [heq]; exact Int.le_refl 0
      | inr hgt => exact Int.le_of_lt hgt
    exact absurd (Int.mul_nonneg (Int.le_of_lt ha) hnonneg) (Int.not_le_of_gt hlhs)

/-- Exact cleared-denominator 3x3 Bareiss/Schur LDL^T SOS identity. -/
theorem schur3_sos_identity (a b c d e f x1 x2 x3 : Int) :
    a * pivot2 a b c * quadForm3 a b c d e f x1 x2 x3 =
      pivot2 a b c * (a * x1 + b * x2 + d * x3) * (a * x1 + b * x2 + d * x3) +
      (pivot2 a b c * x2 + (a * e - b * d) * x3) *
        (pivot2 a b c * x2 + (a * e - b * d) * x3) +
      a * det3 a b c d e f * (x3 * x3) := by
  simp only [quadForm3, pivot2, det3, Int.sub_eq_add_neg, Int.mul_add,
    Int.mul_neg, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Theorem 1b: Exact 3x3 Bareiss/Schur LDL^T PSD soundness over Int. -/
theorem theorem1_schur3_psd (a b c d e f x1 x2 x3 : Int)
    (ha : 0 < a) (hp2 : 0 < pivot2 a b c) (hdet : 0 ≤ det3 a b c d e f) :
    0 ≤ quadForm3 a b c d e f x1 x2 x3 := by
  have h1 : 0 ≤ pivot2 a b c * (a * x1 + b * x2 + d * x3) *
      (a * x1 + b * x2 + d * x3) := by
    have hsq : 0 ≤ (a * x1 + b * x2 + d * x3) * (a * x1 + b * x2 + d * x3) :=
      sq_nonneg (a * x1 + b * x2 + d * x3)
    rw [Int.mul_assoc]
    exact Int.mul_nonneg (Int.le_of_lt hp2) hsq
  have h2 : 0 ≤ (pivot2 a b c * x2 + (a * e - b * d) * x3) *
      (pivot2 a b c * x2 + (a * e - b * d) * x3) :=
    sq_nonneg (pivot2 a b c * x2 + (a * e - b * d) * x3)
  have h3 : 0 ≤ a * det3 a b c d e f * (x3 * x3) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt ha) hdet) (sq_nonneg x3)
  have hsum : 0 ≤ a * pivot2 a b c * quadForm3 a b c d e f x1 x2 x3 := by
    rw [schur3_sos_identity]
    exact Int.add_nonneg (Int.add_nonneg h1 h2) h3
  exact nonneg_of_pos_mul_nonneg (a * pivot2 a b c)
    (quadForm3 a b c d e f x1 x2 x3) (Int.mul_pos ha hp2) hsum

/-- Theorem 1b obstruction: negative 3rd pivot (a > 0, pivot2 > 0, det3 < 0) gives Q3 < 0. -/
theorem theorem1_schur3_obstruction (a b c d e f : Int)
    (hp2 : 0 < pivot2 a b c) (hneg : det3 a b c d e f < 0) :
    quadForm3 a b c d e f (b * e - c * d) (b * d - a * e) (pivot2 a b c) < 0 := by
  have hid : quadForm3 a b c d e f (b * e - c * d) (b * d - a * e) (pivot2 a b c) =
      pivot2 a b c * det3 a b c d e f := by
    simp only [quadForm3, pivot2, det3, Int.sub_eq_add_neg, Int.mul_add,
      Int.mul_neg, Int.mul_comm, Int.mul_left_comm]
    omega
  rw [hid]
  exact Int.mul_neg_of_pos_of_neg hp2 hneg

/-- Non-vacuity witness for Theorem 1 (2x2 PSD & obstruction, 3x3 PSD & obstruction). -/
theorem nonvacuity_theorem1_schur :
    (0 < (4 : Int) ∧ 0 ≤ pivot2 4 2 3 ∧ 0 ≤ quadForm2 4 2 3 (-1) 2) ∧
    (0 < (2 : Int) ∧ pivot2 2 3 4 < 0 ∧ quadForm2 2 3 4 (-3) 2 < 0) ∧
    (0 < (2 : Int) ∧ 0 < pivot2 2 1 2 ∧ 0 ≤ det3 2 1 2 0 1 2 ∧
      0 ≤ quadForm3 2 1 2 0 1 2 1 (-1) 1) ∧
    (0 < pivot2 2 1 2 ∧ det3 2 1 2 0 2 1 < 0 ∧
      quadForm3 2 1 2 0 2 1 2 (-4) 3 < 0) := by
  decide

end ExactPsd.SchurBareiss
