import EntropicMadelung.Basic

/-!
# Ordered fields

`K` is any linearly ordered field. `Rat` is an instance in `Init`; the real numbers are one in Mathlib.
-/

namespace EntropicMadelung

open Lean.Grind Std

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem mul_self_nonneg (a : K) : 0 ≤ a * a := by
  have h : 0 ≤ a ^ 2 := OrderedRing.sq_nonneg
  grind

theorem mul_self_pos {a : K} (h : a ≠ 0) : 0 < a * a := by
  have h : 0 < a ^ 2 := OrderedRing.sq_pos h
  grind

theorem div_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have h1 : b * (a / b) = a := by grind
  rcases (OrderedRing.mul_pos_iff (a := b) (b := a / b)).mp (by grind) with h | h
  · exact h.2
  · grind

theorem sum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, 0 ≤ f i) : 0 ≤ sum f := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    show 0 ≤ f first + sum _
    have h1 := h first
    have h2 := ih fun i => h i.succ
    grind

/-- A sum of nonnegative terms is at least each of its terms. -/
theorem le_sum {n : Nat} {f : Fin n → K} (h : ∀ i, 0 ≤ f i) (k : Fin n) : f k ≤ sum f := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    show f k ≤ f first + sum _
    match k with
    | ⟨0, _⟩ =>
      have h2 := sum_nonneg fun i : Fin n => h i.succ
      show f first ≤ _
      grind
    | ⟨k + 1, hk⟩ =>
      have h1 := h first
      have h2 := ih (fun i => h i.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      have h3 : f (Fin.succ ⟨k, Nat.lt_of_succ_lt_succ hk⟩) = f ⟨k + 1, hk⟩ := rfl
      grind

/-- A nonnegative function `c x + k x²` has no linear term. -/
theorem no_linear_term {c k : K} (h : ∀ x : K, 0 ≤ c * x + k * (x * x)) : c = 0 := by
  -- `x = -c / D` with `D = k² + 1 > k`
  have hk := mul_self_nonneg (k - 1)
  have hD : 0 < k * k + 1 := by have := mul_self_nonneg k; grind
  have hDk : 0 < k * k + 1 - k := by have := mul_self_nonneg k; grind
  apply Classical.byContradiction
  intro hc
  have hcc := mul_self_pos hc
  have h1 := OrderedRing.mul_nonneg (h (-c / (k * k + 1))) (mul_self_nonneg (k * k + 1))
  have h2 : (c * (-c / (k * k + 1)) + k * (-c / (k * k + 1) * (-c / (k * k + 1)))) *
      ((k * k + 1) * (k * k + 1)) = -(c * c * (k * k + 1 - k)) := by
    have e : (-c / (k * k + 1)) * (k * k + 1) = -c := by grind
    generalize -c / (k * k + 1) = x at e ⊢
    generalize k * k + 1 = D at e ⊢
    have e2 : (x * D) * (x * D) = c * c := by rw [e]; grind
    grind
  have h3 := OrderedRing.mul_pos hcc hDk
  grind

/-- `Within B y` says `-B ≤ y ≤ B`. -/
def Within (B y : K) : Prop := -B ≤ y ∧ y ≤ B

theorem Within.mono {B C y : K} (h : Within B y) (hBC : B ≤ C) : Within C y := by
  unfold Within at *; grind

theorem Within.add {A B x y : K} (hx : Within A x) (hy : Within B y) : Within (A + B) (x + y) := by
  unfold Within at *; grind

theorem Within.neg {A x : K} (hx : Within A x) : Within A (-x) := by
  unfold Within at *; grind

theorem Within.mul {A B x y : K} (hx : Within A x) (hy : Within B y) : Within (A * B) (x * y) := by
  unfold Within at *
  have h1 := OrderedRing.mul_nonneg (a := A - x) (b := B + y) (by grind) (by grind)
  have h2 := OrderedRing.mul_nonneg (a := A + x) (b := B - y) (by grind) (by grind)
  have h3 := OrderedRing.mul_nonneg (a := A - x) (b := B - y) (by grind) (by grind)
  have h4 := OrderedRing.mul_nonneg (a := A + x) (b := B + y) (by grind) (by grind)
  grind

theorem exists_within (y : K) : ∃ B : K, 0 ≤ B ∧ Within B y := by
  unfold Within
  rcases le_total (a := (0 : K)) (b := y) with h | h
  · exact ⟨y, by grind⟩
  · exact ⟨-y, by grind⟩

end EntropicMadelung
