/-
  Binary64CliffAtlas.SylvesterSchur
  Pure-Init Lean 4.36.0 exact algebraic theorems (zero Classical.choice, zero Quot.sound, zero Mathlib):
  1. Exact 3x3 Schur-complement identity and complete SPD-iff-Schur theorem over Z^3.
  2. Exact 4x4 KKT saddle-point nullspace indefiniteness witness theorem.
  3. Exact 2x2 hyperbolic Bunch-Kaufman pivot signature (1, 0, 1) theorem.
  4. Exact linear-solve sign theorem for M x = e_3 under negative Schur complement.
  5. Exact DC graph-Laplacian M-matrix positive semi-definiteness & strict SPD theorem
     (proving why pure DC admittance matrices with positive susceptances cannot sign-flip).
-/

namespace Binary64CliffAtlas

/-! ### Constructive Pure-Init integer helpers (zero Classical.choice, zero Quot.sound) -/

private theorem int_eq_of_add_eq (x y z : Int) (h : x + z = y + z) : x = y := by
  have h1 := congrArg (· + (-z)) h
  simpa only [Int.add_assoc, Int.add_right_neg, Int.add_zero] using h1

private theorem int_two_mul (u : Int) : 2 * u = u + u := by
  rw [show (2 : Int) = 1 + 1 from rfl, Int.add_mul, Int.one_mul]

private theorem int_cancel_add_neg (u v : Int) : u + -v + v = u := by
  rw [Int.add_assoc, Int.add_left_neg, Int.add_zero]

private theorem int_cancel_neg_add (u v : Int) : u + v + -v = u := by
  rw [Int.add_assoc, Int.add_right_neg, Int.add_zero]

private theorem int_sub_eq_zero_imp {a b : Int} (h : a - b = 0) : a = b := by
  have h1 := congrArg (· + b) h
  rw [Int.sub_eq_add_neg, Int.add_assoc, Int.add_left_neg, Int.add_zero, Int.zero_add] at h1
  exact h1

private theorem int_ne_zero_of_pos {a : Int} (h : 0 < a) : a ≠ 0 := by
  intro h0
  rw [h0] at h
  exact Int.lt_irrefl 0 h

theorem int_lt_or_ge (a b : Int) : a < b ∨ b ≤ a := by
  cases Decidable.em (b ≤ a) with
  | inl hge => exact Or.inr hge
  | inr hnot => exact Or.inl (Int.lt_of_not_ge hnot)

private theorem int_lt_of_le_of_ne {a b : Int} (hle : a ≤ b) (hne : a ≠ b) : a < b := by
  cases int_lt_or_ge a b with
  | inl hlt => exact hlt
  | inr hge => exact False.elim (hne (Int.le_antisymm hle hge))

/-- Basic non-negativity of squares in `Int` (Pure-Init, zero Classical.choice). -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by
      have h1 := Int.add_le_add_right h (-x)
      rw [Int.zero_add, Int.add_right_neg] at h1
      exact h1
    rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg hneg hneg

/-- Strict positivity of non-zero squares in `Int`. -/
theorem int_sq_pos_of_ne_zero (x : Int) (hx : x ≠ 0) : 0 < x * x := by
  cases int_lt_or_ge 0 x with
  | inl h => exact Int.mul_pos h h
  | inr h =>
    have hlt : x < 0 := int_lt_of_le_of_ne h hx
    have hneg : 0 < -x := Int.neg_pos_of_neg hlt
    rw [← Int.neg_mul_neg]
    exact Int.mul_pos hneg hneg

/-- Denominator-cleared 3x3 quadratic form `D * (v^T M v)` for
    `M = [[a, 0, b], [0, a, b], [b, b, c/D]]`. -/
def schur3QuadForm (a b c D x y z : Int) : Int :=
  D * (a * x * x + a * y * y + 2 * b * x * z + 2 * b * y * z) + c * z * z

/-- Exact algebraic sum-of-squares + Schur-complement identity:
    `a * (D * v^T M v) = D * (a*x + b*z)^2 + D * (a*y + b*z)^2 + (a*c - 2*b^2*D) * z^2`. -/
theorem schur3_sos_identity (a b c D x y z : Int) :
    a * schur3QuadForm a b c D x y z =
      D * ((a * x + b * z) * (a * x + b * z))
      + D * ((a * y + b * z) * (a * y + b * z))
      + (a * c - 2 * b * b * D) * (z * z) := by
  unfold schur3QuadForm
  apply int_eq_of_add_eq _ _ (b * b * D * (z * z) + b * b * D * (z * z))
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, int_two_mul, Int.neg_add]
  have hcancel :
      ∀ u v : Int, u + (-(v) + -(v)) + (v + v) = u := fun u v => by
    calc u + (-v + -v) + (v + v)
        = (u + -v) + (-v + v) + v := by ac_rfl
      _ = (u + -v) + 0 + v := by rw [Int.add_left_neg]
      _ = u + (-v + v) := by rw [Int.add_zero, Int.add_assoc]
      _ = u := by rw [Int.add_left_neg, Int.add_zero]
  calc a * (D * (a * x * x)) + a * (D * (a * y * y))
         + (a * (D * (b * x * z)) + a * (D * (b * x * z)))
         + (a * (D * (b * y * z)) + a * (D * (b * y * z)))
         + a * (c * z * z)
         + (b * b * D * (z * z) + b * b * D * (z * z))
      = D * (a * x * (a * x)) + D * (b * z * (a * x))
         + (D * (a * x * (b * z)) + D * (b * z * (b * z)))
         + (D * (a * y * (a * y)) + D * (b * z * (a * y))
            + (D * (a * y * (b * z)) + D * (b * z * (b * z))))
         + a * c * (z * z) := by ac_rfl
    _ = (D * (a * x * (a * x)) + D * (b * z * (a * x))
          + (D * (a * x * (b * z)) + D * (b * z * (b * z)))
          + (D * (a * y * (a * y)) + D * (b * z * (a * y))
             + (D * (a * y * (b * z)) + D * (b * z * (b * z))))
          + a * c * (z * z))
          + (-(b * b * D * (z * z)) + -(b * b * D * (z * z)))
          + (b * b * D * (z * z) + b * b * D * (z * z)) := by
        rw [hcancel]
    _ = D * (a * x * (a * x)) + D * (b * z * (a * x))
          + (D * (a * x * (b * z)) + D * (b * z * (b * z)))
          + (D * (a * y * (a * y)) + D * (b * z * (a * y))
             + (D * (a * y * (b * z)) + D * (b * z * (b * z))))
          + (a * c * (z * z) + (-(b * b * D * (z * z)) + -(b * b * D * (z * z))))
          + (b * b * D * (z * z) + b * b * D * (z * z)) := by ac_rfl

/-- If `a > 0`, `D > 0`, and Schur numerator `a*c - 2*b^2*D > 0`, then `M` is strictly SPD:
    every non-zero integer vector `(x, y, z)` has strictly positive quadratic form. -/
theorem schur3_strict_spd_of_pos
    (a b c D x y z : Int)
    (ha : 0 < a) (hD : 0 < D) (hS : 0 < a * c - 2 * b * b * D)
    (hnz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < schur3QuadForm a b c D x y z := by
  have hid := schur3_sos_identity a b c D x y z
  have h1 : 0 ≤ D * ((a * x + b * z) * (a * x + b * z)) :=
    Int.mul_nonneg (Int.le_of_lt hD) (int_sq_nonneg _)
  have h2 : 0 ≤ D * ((a * y + b * z) * (a * y + b * z)) :=
    Int.mul_nonneg (Int.le_of_lt hD) (int_sq_nonneg _)
  have h3 : 0 ≤ (a * c - 2 * b * b * D) * (z * z) :=
    Int.mul_nonneg (Int.le_of_lt hS) (int_sq_nonneg _)
  have hprod_pos : 0 < a * schur3QuadForm a b c D x y z := by
    rw [hid]
    cases Decidable.em (z = 0) with
    | inr hz =>
      have hz2 : 0 < z * z := int_sq_pos_of_ne_zero z hz
      have h3p : 0 < (a * c - 2 * b * b * D) * (z * z) := Int.mul_pos hS hz2
      exact Int.add_pos_of_nonneg_of_pos (Int.add_nonneg h1 h2) h3p
    | inl hz0 =>
      subst hz0
      rcases hnz with hx | hy | hz'
      · have hax : a * x ≠ 0 := by
          intro h0
          rcases Int.mul_eq_zero.mp h0 with ha0 | hx0
          · exact int_ne_zero_of_pos ha ha0
          · exact hx hx0
        have hax2 : 0 < (a * x + b * 0) * (a * x + b * 0) := by
          rw [Int.mul_zero, Int.add_zero]
          exact int_sq_pos_of_ne_zero (a * x) hax
        have h1p : 0 < D * ((a * x + b * 0) * (a * x + b * 0)) := Int.mul_pos hD hax2
        exact Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_pos_of_nonneg h1p h2) h3
      · have hay : a * y ≠ 0 := by
          intro h0
          rcases Int.mul_eq_zero.mp h0 with ha0 | hy0
          · exact int_ne_zero_of_pos ha ha0
          · exact hy hy0
        have hay2 : 0 < (a * y + b * 0) * (a * y + b * 0) := by
          rw [Int.mul_zero, Int.add_zero]
          exact int_sq_pos_of_ne_zero (a * y) hay
        have h2p : 0 < D * ((a * y + b * 0) * (a * y + b * 0)) := Int.mul_pos hD hay2
        exact Int.add_pos_of_pos_of_nonneg (Int.add_pos_of_nonneg_of_pos h1 h2p) h3
      · exact False.elim (hz' rfl)
  cases int_lt_or_ge 0 (schur3QuadForm a b c D x y z) with
  | inl hq => exact hq
  | inr hqle =>
    have hmul : a * schur3QuadForm a b c D x y z ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ha) hqle
    exact False.elim (Int.lt_irrefl 0 (Int.lt_of_lt_of_le hprod_pos hmul))

/-- Exact evaluation at the explicit negative-curvature witness `v = (-b, -b, a)`:
    `schur3QuadForm a b c D (-b) (-b) a = a * (a * c - 2 * b^2 * D)`. -/
theorem schur3_eval_witness (a b c D : Int) :
    schur3QuadForm a b c D (-b) (-b) a = a * (a * c - 2 * b * b * D) := by
  unfold schur3QuadForm
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
             Int.neg_neg, int_two_mul, Int.neg_add]
  have hstep : ∀ u v : Int, u + (-v + -v) = u + -v + -v := fun u v => by ac_rfl
  calc D * (a * b * b) + D * (a * b * b)
         + (-(D * (b * b * a)) + -(D * (b * b * a)))
         + (-(D * (b * b * a)) + -(D * (b * b * a)))
         + c * a * a
      = (D * (a * b * b) + -(D * (a * b * b)))
         + (D * (a * b * b) + -(D * (a * b * b)))
         + (a * (a * c) + (-(a * (b * b * D)) + -(a * (b * b * D)))) := by ac_rfl
    _ = 0 + 0 + (a * (a * c) + (-(a * (b * b * D)) + -(a * (b * b * D)))) := by
        rw [Int.add_right_neg]
    _ = a * (a * c) + (-(a * (b * b * D)) + -(a * (b * b * D))) := by
        rw [Int.zero_add, Int.zero_add]

/-- If `a > 0` and Schur numerator `a*c - 2*b^2*D < 0`, then `v = (-b, -b, a)` achieves
    a strictly negative quadratic form, proving `M` is strictly indefinite (not PSD). -/
theorem schur3_neg_witness_of_neg
    (a b c D : Int) (ha : 0 < a) (hS : a * c - 2 * b * b * D < 0) :
    schur3QuadForm a b c D (-b) (-b) a < 0 := by
  rw [schur3_eval_witness]
  exact Int.mul_neg_of_pos_of_neg ha hS

/-- Complete necessary-and-sufficient SPD characterization for `M`:
    given `a > 0, D > 0`, `M` is strictly SPD over `Z^3` iff `a*c - 2*b^2*D > 0`. -/
theorem schur3_spd_iff
    (a b c D : Int) (ha : 0 < a) (hD : 0 < D) :
    (∀ x y z : Int, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → 0 < schur3QuadForm a b c D x y z) ↔
      0 < a * c - 2 * b * b * D := by
  constructor
  · intro hall
    have hv := hall (-b) (-b) a (Or.inr (Or.inr (int_ne_zero_of_pos ha)))
    rw [schur3_eval_witness] at hv
    cases int_lt_or_ge 0 (a * c - 2 * b * b * D) with
    | inl hS => exact hS
    | inr hle =>
      have hm : a * (a * c - 2 * b * b * D) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ha) hle
      exact False.elim (Int.lt_irrefl 0 (Int.lt_of_lt_of_le hv hm))
  · intro hS x y z hnz
    exact schur3_strict_spd_of_pos a b c D x y z ha hD hS hnz

/-- 4x4 KKT quadratic form `D * (w^T K w)` augmenting `M` with constraint `x - y = 0`
    and Lagrange multiplier `lam`. -/
def kkt4QuadForm (a b c D x y z lam : Int) : Int :=
  schur3QuadForm a b c D x y z + 2 * D * lam * (x - y)

/-- KKT saddle-point nullspace indefiniteness theorem:
    `w = (-b, -b, a, 0)` lies in `ker(B)` (`x - y = 0`) and has `w^T K w < 0`
    whenever `a > 0` and `a*c - 2*b^2*D < 0`. -/
theorem kkt4_nullspace_indef_of_schur_neg
    (a b c D : Int) (ha : 0 < a) (hS : a * c - 2 * b * b * D < 0) :
    ((-b) - (-b) = 0) ∧ kkt4QuadForm a b c D (-b) (-b) a 0 < 0 := by
  constructor
  · exact Int.sub_self (-b)
  · unfold kkt4QuadForm
    rw [Int.mul_zero, Int.zero_mul, Int.add_zero]
    exact schur3_neg_witness_of_neg a b c D ha hS

/-- 2x2 symmetric quadratic form `p*u^2 + 2*q*u*v + r*v^2`. -/
def sym2QuadForm (p q r u v : Int) : Int :=
  p * u * u + 2 * q * u * v + r * v * v

/-- Hyperbolic 2x2 Bunch-Kaufman block theorem:
    any symmetric 2x2 matrix with `p*r - q^2 < 0` possesses both a strictly positive
    direction and a strictly negative direction (Sylvester signature `(1, 0, 1)`). -/
theorem hyperbolic_2x2_indefinite (p q r : Int) (hdet : p * r - q * q < 0) :
    (∃ u v : Int, 0 < sym2QuadForm p q r u v) ∧
    (∃ u v : Int, sym2QuadForm p q r u v < 0) := by
  cases Decidable.em (p = 0) with
  | inl hp =>
    subst hp
    rw [Int.zero_mul, Int.sub_eq_add_neg, Int.zero_add] at hdet
    have hq2 : 0 < q * q := by
      have := Int.neg_lt_neg hdet
      rw [Int.neg_neg] at this
      exact this
    have hge : 1 ≤ q * q := Int.add_one_le_iff.mpr hq2
    have hr2 : 0 ≤ r * r := int_sq_nonneg r
    have hrabs : 0 < r * r + 1 := Int.add_pos_of_nonneg_of_pos hr2 (by decide : (0 : Int) < 1)
    have h1 : r * r + 1 ≤ q * q * (r * r + 1) := by
      have hm := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hrabs)
      rw [Int.one_mul] at hm
      exact hm
    -- Bounds `0 ≤ r*r + 1 + r` and `0 ≤ r*r + 1 - r` via `(r+1)^2 >= 0` and `(r-1)^2 >= 0`
    have hr_plus : 0 ≤ r * r + r + 1 := by
      have hsq : 0 ≤ (r + 1) * (r + 1) := int_sq_nonneg (r + 1)
      have h2sum : 0 ≤ (r * r + 1) + ((r + 1) * (r + 1)) :=
        Int.add_nonneg (Int.le_of_lt hrabs) hsq
      have hexp : (r * r + 1) + ((r + 1) * (r + 1)) = 2 * (r * r + r + 1) := by
        simp only [Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_one, int_two_mul]
        rw [show (2 : Int) = 1 + 1 from rfl]
        ac_rfl
      rw [hexp] at h2sum
      cases Int.le_total 0 (r * r + r + 1) with
      | inl hok => exact hok
      | inr hle =>
        have hlt : r * r + r + 1 ≤ 0 := hle
        have h2le : 2 * (r * r + r + 1) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) ≤ 2) hlt
        have heq0 : 2 * (r * r + r + 1) = 0 := Int.le_antisymm h2le h2sum
        rcases Int.mul_eq_zero.mp heq0 with h20 | hval0
        · exact False.elim ((by decide : (2 : Int) ≠ 0) h20)
        · rw [hval0]; exact Int.le_refl 0
    have hr_minus : 0 ≤ r * r - r + 1 := by
      have hsq : 0 ≤ (r - 1) * (r - 1) := int_sq_nonneg (r - 1)
      have h2sum : 0 ≤ (r * r + 1) + ((r - 1) * (r - 1)) :=
        Int.add_nonneg (Int.le_of_lt hrabs) hsq
      have hexp : (r * r + 1) + ((r - 1) * (r - 1)) = 2 * (r * r - r + 1) := by
        simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
                   Int.neg_add, Int.neg_neg, Int.one_mul, Int.mul_one, int_two_mul]
        rw [show (2 : Int) = 1 + 1 from rfl]
        ac_rfl
      rw [hexp] at h2sum
      cases Int.le_total 0 (r * r - r + 1) with
      | inl hok => exact hok
      | inr hle =>
        have h2le : 2 * (r * r - r + 1) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (by decide : (0 : Int) ≤ 2) hle
        have heq0 : 2 * (r * r - r + 1) = 0 := Int.le_antisymm h2le h2sum
        rcases Int.mul_eq_zero.mp heq0 with h20 | hval0
        · exact False.elim ((by decide : (2 : Int) ≠ 0) h20)
        · rw [hval0]; exact Int.le_refl 0
    constructor
    · refine ⟨q * (r * r + 1), 1, ?_⟩
      unfold sym2QuadForm
      have hexp : 0 * (q * (r * r + 1)) * (q * (r * r + 1))
                  + 2 * q * (q * (r * r + 1)) * 1 + r * 1 * 1
                  = q * q * (r * r + 1) + (q * q * (r * r + 1) + r) := by
        simp only [Int.zero_mul, Int.zero_add, Int.mul_one, int_two_mul, Int.add_mul]
        ac_rfl
      rw [hexp]
      have hp1 : 0 < q * q * (r * r + 1) := Int.lt_of_lt_of_le hrabs h1
      have hp2 : 0 ≤ q * q * (r * r + 1) + r := by
        have hstep := Int.add_le_add_right h1 r
        have hrp' : 0 ≤ (r * r + 1) + r := by
          have : (r * r + 1) + r = r * r + r + 1 := by ac_rfl
          rw [this]; exact hr_plus
        exact Int.le_trans hrp' hstep
      exact Int.add_pos_of_pos_of_nonneg hp1 hp2
    · refine ⟨-(q * (r * r + 1)), 1, ?_⟩
      unfold sym2QuadForm
      have hexp : 0 * -(q * (r * r + 1)) * -(q * (r * r + 1))
                  + 2 * q * -(q * (r * r + 1)) * 1 + r * 1 * 1
                  = -(q * q * (r * r + 1) + (q * q * (r * r + 1) - r)) := by
        simp only [Int.zero_mul, Int.zero_add, Int.mul_one, Int.sub_eq_add_neg,
                   Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg, int_two_mul, Int.add_mul]
        ac_rfl
      rw [hexp]
      have hp1 : 0 < q * q * (r * r + 1) := Int.lt_of_lt_of_le hrabs h1
      have hp2 : 0 ≤ q * q * (r * r + 1) - r := by
        rw [Int.sub_eq_add_neg]
        have hstep := Int.add_le_add_right h1 (-r)
        have hrm' : 0 ≤ (r * r + 1) + (-r) := by
          have : (r * r + 1) + (-r) = r * r - r + 1 := by
            rw [Int.sub_eq_add_neg]; ac_rfl
          rw [this]; exact hr_minus
        exact Int.le_trans hrm' hstep
      have hpos_sum : 0 < q * q * (r * r + 1) + (q * q * (r * r + 1) - r) :=
        Int.add_pos_of_pos_of_nonneg hp1 hp2
      have hneg := Int.neg_lt_neg hpos_sum
      simpa only [Int.neg_zero] using hneg
  | inr hpne =>
    have h_e1 : sym2QuadForm p q r 1 0 = p := by
      unfold sym2QuadForm
      simp only [Int.mul_one, Int.mul_zero, Int.add_zero]
    have h_opp : sym2QuadForm p q r (-q) p = p * (p * r - q * q) := by
      unfold sym2QuadForm
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg,
                 Int.neg_add, Int.neg_neg, int_two_mul]
      calc p * q * q + (-(q * q * p) + -(q * q * p)) + r * p * p
          = (p * q * q + -(p * q * q)) + (p * (p * r) + -(p * (q * q))) := by ac_rfl
        _ = 0 + (p * (p * r) + -(p * (q * q))) := by rw [Int.add_right_neg]
        _ = p * (p * r) + -(p * (q * q)) := by rw [Int.zero_add]
    cases int_lt_or_ge 0 p with
    | inl hpos =>
      constructor
      · exact ⟨1, 0, by rw [h_e1]; exact hpos⟩
      · exact ⟨-q, p, by rw [h_opp]; exact Int.mul_neg_of_pos_of_neg hpos hdet⟩
    | inr hle =>
      have hneg : p < 0 := int_lt_of_le_of_ne hle hpne
      constructor
      · exact ⟨-q, p, by rw [h_opp]; exact Int.mul_pos_of_neg_of_neg hneg hdet⟩
      · exact ⟨1, 0, by rw [h_e1]; exact hneg⟩

/-- Exact linear-solve sign theorem for `M x = (0, 0, 1)^T`:
    if `M = [[a, 0, b], [0, a, b], [b, b, c/D]]` with `a > 0, D > 0, Delta = a*c - 2*b^2*D < 0`,
    then `x = (-b*D / Delta, -b*D / Delta, a*D / Delta)` satisfies every row of `M x = e_3`
    (verified with cleared denominators `Delta` and `D`), and `a*D` vs `Delta` have strictly
    opposite signs so `x_3 = (a*D)/Delta < 0`. -/
theorem solve3_exact_rows_and_sign_neg
    (a b c D : Int) (ha : 0 < a) (hD : 0 < D) (hDelta : a * c - 2 * b * b * D < 0) :
    let Delta := a * c - 2 * b * b * D
    let x1_num := -b * D
    let x2_num := -b * D
    let x3_num := a * D
    (a * x1_num + b * x3_num = 0) ∧
    (a * x2_num + b * x3_num = 0) ∧
    (D * (b * x1_num + b * x2_num) + c * x3_num = D * Delta) ∧
    (0 < x3_num ∧ Delta < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Int.neg_mul, Int.mul_neg]
    calc -(a * (b * D)) + b * (a * D)
        = -(a * b * D) + a * b * D := by ac_rfl
      _ = 0 := Int.add_left_neg _
  · simp only [Int.neg_mul, Int.mul_neg]
    calc -(a * (b * D)) + b * (a * D)
        = -(a * b * D) + a * b * D := by ac_rfl
      _ = 0 := Int.add_left_neg _
  · simp only [Int.sub_eq_add_neg, Int.mul_add, Int.neg_mul, Int.mul_neg, int_two_mul, Int.add_mul,
               Int.neg_add]
    ac_rfl
  · exact ⟨Int.mul_pos ha hD, hDelta⟩

/-- Undirected DC transmission line `(u, v, w)` with integer susceptance `w`. -/
structure DcEdge where
  u : Nat
  v : Nat
  w : Int

/-- Pure DC power-flow quadratic energy `theta^T B' theta = sum_{(u,v,w)} w * (theta u - theta v)^2`. -/
def dcEnergy : List DcEdge → (Nat → Int) → Int
  | [], _ => 0
  | e :: es, theta => e.w * ((theta e.u - theta e.v) * (theta e.u - theta e.v)) + dcEnergy es theta

/-- Pure-DC M-matrix theorem (universally quantified over arbitrary grid topologies):
    if every DC line has strictly positive susceptance `w > 0`, the reduced DC admittance
    quadratic form is ALWAYS non-negative (`theta^T B' theta >= 0`) and can never sign-flip
    to negative curvature. -/
theorem dc_laplacian_psd
    (edges : List DcEdge)
    (hpos : ∀ e ∈ edges, 0 < e.w)
    (theta : Nat → Int) :
    0 ≤ dcEnergy edges theta := by
  induction edges with
  | nil =>
    exact Int.le_refl 0
  | cons e es ih =>
    simp only [dcEnergy]
    have he : 0 < e.w := hpos e (List.mem_cons_self ..)
    have hes : ∀ e' ∈ es, 0 < e'.w := fun e' hm => hpos e' (List.mem_cons_of_mem e hm)
    have hterm : 0 ≤ e.w * ((theta e.u - theta e.v) * (theta e.u - theta e.v)) :=
      Int.mul_nonneg (Int.le_of_lt he) (int_sq_nonneg _)
    have hrest : 0 ≤ dcEnergy es theta := ih hes
    exact Int.add_nonneg hterm hrest

/-- If at least one positive-susceptance edge in `edges` has non-zero phase difference
    `theta u != theta v`, then the DC quadratic energy is strictly positive (`> 0`). -/
theorem dc_laplacian_strict_pos_of_active_edge
    (edges : List DcEdge)
    (hpos : ∀ e ∈ edges, 0 < e.w)
    (theta : Nat → Int)
    (e0 : DcEdge) (hmem : e0 ∈ edges) (hdiff : theta e0.u ≠ theta e0.v) :
    0 < dcEnergy edges theta := by
  induction edges with
  | nil =>
    cases hmem
  | cons e es ih =>
    simp only [dcEnergy]
    have he : 0 < e.w := hpos e (List.mem_cons_self ..)
    have hes : ∀ e' ∈ es, 0 < e'.w := fun e' hm => hpos e' (List.mem_cons_of_mem e hm)
    cases hmem with
    | head =>
      have hne : theta e0.u - theta e0.v ≠ 0 := fun h0 => hdiff (int_sub_eq_zero_imp h0)
      have hsq : 0 < (theta e0.u - theta e0.v) * (theta e0.u - theta e0.v) :=
        int_sq_pos_of_ne_zero _ hne
      have hterm : 0 < e0.w * ((theta e0.u - theta e0.v) * (theta e0.u - theta e0.v)) :=
        Int.mul_pos he hsq
      have hrest : 0 ≤ dcEnergy es theta := dc_laplacian_psd es hes theta
      exact Int.add_pos_of_pos_of_nonneg hterm hrest
    | tail _ htail =>
      have hterm : 0 ≤ e.w * ((theta e.u - theta e.v) * (theta e.u - theta e.v)) :=
        Int.mul_nonneg (Int.le_of_lt he) (int_sq_nonneg _)
      have hrest : 0 < dcEnergy es theta := ih hes htail
      exact Int.add_pos_of_nonneg_of_pos hterm hrest

end Binary64CliffAtlas
