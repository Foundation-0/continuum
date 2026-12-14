/-
  Pure-Init Lean 4.36.0 formalization of the algebraic, spectral, congruence,
  and deflation theorems underlying the exact rational 2D Yang-Mills mass gap
  and 1D double-well instanton tunneling certificates.

  Zero external dependencies (pure `Init`), zero `sorry`, zero `axiom`,
  zero `omega`, zero `native_decide`; every theorem relies at most on `propext`.
-/

namespace MassGapTunnelingCerts

/-! ### Helper Algebra over Exact Integers (Pure Init) -/

private theorem int_add_le_add {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Int.le_trans (Int.add_le_add_right h1 c) (Int.add_le_add_left h2 b)

private theorem int_add_lt_add_of_lt_of_le {a b c d : Int} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  Int.lt_of_lt_of_le (Int.add_lt_add_right h1 c) (Int.add_le_add_left h2 b)

private theorem int_sub_nonneg {a b : Int} (h : b ≤ a) : 0 ≤ a - b := by
  rw [Int.sub_eq_add_neg]
  have h1 : b + (-b) ≤ a + (-b) := Int.add_le_add_right h (-b)
  rw [Int.add_right_neg] at h1
  exact h1

private theorem int_sub_pos {a b : Int} (h : b < a) : 0 < a - b := by
  rw [Int.sub_eq_add_neg]
  have h1 : b + (-b) < a + (-b) := Int.add_lt_add_right h (-b)
  rw [Int.add_right_neg] at h1
  exact h1

private theorem int_le_of_sub_nonneg {a b : Int} (h : 0 ≤ a - b) : b ≤ a := by
  rw [Int.sub_eq_add_neg] at h
  have h1 : 0 + b ≤ (a + (-b)) + b := Int.add_le_add_right h b
  rw [Int.zero_add, Int.add_assoc, Int.add_left_neg, Int.add_zero] at h1
  exact h1

private theorem int_sub_nonpos {a b : Int} (h : a ≤ b) : a - b ≤ 0 := by
  rw [Int.sub_eq_add_neg]
  have h1 : a + (-b) ≤ b + (-b) := Int.add_le_add_right h (-b)
  rw [Int.add_right_neg] at h1
  exact h1

private theorem int_neg_le_neg {a b : Int} (h : a ≤ b) : -b ≤ -a := by
  have h1 := Int.add_le_add_right h (-a)
  rw [Int.add_right_neg] at h1
  have h2 := Int.add_le_add_left h1 (-b)
  rw [Int.add_zero, ← Int.add_assoc, Int.add_left_neg, Int.zero_add] at h2
  exact h2

private theorem int_neg_nonneg_of_nonpos {a : Int} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := int_neg_le_neg h
  rw [Int.neg_zero] at h1
  exact h1

private theorem int_neg_pos_of_neg {a : Int} (h : a < 0) : 0 < -a := by
  have h1 := Int.add_lt_add_right h (-a)
  rw [Int.add_right_neg, Int.zero_add] at h1
  exact h1

private theorem int_mul_nonneg_of_nonpos_of_nonpos {a b : Int} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b := by
  have hna : 0 ≤ -a := int_neg_nonneg_of_nonpos ha
  have hnb : 0 ≤ -b := int_neg_nonneg_of_nonpos hb
  have h := Int.mul_nonneg hna hnb
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h
  exact h

private theorem int_mul_nonpos_of_pos_of_nonpos {a b : Int} (ha : 0 < a) (hb : b ≤ 0) : a * b ≤ 0 := by
  have h := Int.mul_nonneg (Int.le_of_lt ha) (int_neg_nonneg_of_nonpos hb)
  rw [Int.mul_neg] at h
  have h2 := int_neg_le_neg h
  rw [Int.neg_neg, Int.neg_zero] at h2
  exact h2

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h => exact int_mul_nonneg_of_nonpos_of_nonpos h h

private theorem int_sq_pos_of_ne_zero {x : Int} (hx : x ≠ 0) : 0 < x * x := by
  cases Int.lt_trichotomy x 0 with
  | inl hlt =>
    have hna : 0 < -x := int_neg_pos_of_neg hlt
    have h := Int.mul_pos hna hna
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h
    exact h
  | inr hrest =>
    cases hrest with
    | inl heq => exact absurd heq hx
    | inr hgt => exact Int.mul_pos hgt hgt

private theorem int_pos_of_mul_pos_left {a b : Int} (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by
  cases Int.lt_trichotomy 0 b with
  | inl h => exact h
  | inr hrest =>
    have hle : b ≤ 0 := by
      cases hrest with
      | inl heq => rw [← heq]; exact Int.le_refl 0
      | inr hlt => exact Int.le_of_lt hlt
    have hnp : a * b ≤ 0 := int_mul_nonpos_of_pos_of_nonpos ha hle
    exact absurd (Int.lt_of_lt_of_le hab hnp) (Int.lt_irrefl 0)

private theorem my_if_pos {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · next hnc => exact absurd h hnc

private theorem my_if_neg {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · next hc => exact absurd hc h
  · rfl

private theorem int_mul_sq (a b : Int) : (a * a) * (b * b) = (a * b) * (a * b) := by
  calc (a * a) * (b * b)
    _ = a * (a * (b * b)) := Int.mul_assoc a a (b * b)
    _ = a * ((a * b) * b) := congrArg (a * ·) (Int.mul_assoc a b b).symm
    _ = a * ((b * a) * b) := congrArg (fun t => a * (t * b)) (Int.mul_comm a b)
    _ = a * (b * (a * b)) := congrArg (a * ·) (Int.mul_assoc b a b)
    _ = (a * b) * (a * b) := (Int.mul_assoc a b (a * b)).symm

private theorem int_2_quad_comm (a b c : Int) : 2 * (a * b * c) = 2 * b * a * c := by
  rw [Int.mul_comm a b, ← Int.mul_assoc 2 (b * a) c, ← Int.mul_assoc 2 b a]

private theorem int_add_cancel_ab (A B : Int) : A + -B + B + -A = 0 := by
  rw [Int.add_assoc (A + -B) B (-A), Int.add_assoc A (-B) (B + -A),
      ← Int.add_assoc (-B) B (-A), Int.add_left_neg, Int.zero_add, Int.add_right_neg]

private theorem int_bareiss_cancel (P Q R S : Int) :
    P + (Q + Q) + S = (P + Q) + (Q + R) + (S - R) := by
  symm
  rw [Int.sub_eq_add_neg, Int.add_assoc (P + Q) (Q + R) (S + -R),
      Int.add_assoc Q R (S + -R), Int.add_comm S (-R),
      ← Int.add_assoc R (-R) S, Int.add_right_neg, Int.zero_add,
      ← Int.add_assoc (P + Q) Q S, Int.add_assoc P Q Q]

private theorem int_sub3_reorder (A B C D E F : Int) :
    (A - D) + (B - E) + (C - F) = (A + B + C) - (D + E + F) := by
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_assoc]
  rw [Int.add_comm (-D) (B + (-E + (C + -F))),
      Int.add_assoc B (-E + (C + -F)) (-D),
      Int.add_comm (-E) (C + -F),
      Int.add_assoc C (-F) (-E),
      Int.add_assoc C (-F + -E) (-D),
      Int.add_comm (-F) (-E),
      Int.add_comm (-E + -F) (-D)]

private theorem int_sub_add_cancel (a b c : Int) : (a - b) + (b + c) = a + c := by
  rw [Int.sub_eq_add_neg, Int.add_assoc a (-b) (b + c),
      ← Int.add_assoc (-b) b c, Int.add_left_neg, Int.zero_add]

private theorem int_sq_add_reorder (A B C : Int) :
    (A + B) + (B + C) = (A + C) + (B + B) := by
  rw [Int.add_assoc A B (B + C), Int.add_comm B C, ← Int.add_assoc B C B,
      Int.add_comm B C, Int.add_assoc C B B, ← Int.add_assoc A C (B + B)]

private theorem int_sq_sub_reorder (X Y Z : Int) :
    X + (Y + (Y + Z)) = (X + Z) + (Y + Y) := by
  rw [Int.add_comm Y Z, ← Int.add_assoc Y Z Y, Int.add_comm Y Z,
      Int.add_assoc Z Y Y, ← Int.add_assoc X Z (Y + Y)]

/-- Finite sum of an integer list. -/
def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

/-- Finite indexed sum over `Fin n` (descending recursion, pure `Init`). -/
def sumFin : (n : Nat) → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

private theorem sumFin_nonneg (n : Nat) (f : Nat → Int) (h : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    have h1 : 0 ≤ sumFin m f := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 : 0 ≤ f m := h m (Nat.lt_succ_self m)
    have hs := int_add_le_add h1 h2
    rw [Int.add_zero] at hs
    exact hs

private theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun k => f k + g k) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih]
    rw [Int.add_assoc, ← Int.add_assoc (sumFin m g) (f m) (g m),
        Int.add_comm (sumFin m g) (f m), Int.add_assoc, ← Int.add_assoc]

private theorem sumFin_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun k => c * f k) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih, Int.mul_add]

private theorem sumFin_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun k => f k * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih, Int.add_mul]

private theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumFin, ih]

private theorem sumFin_congr (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k = g k) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

private theorem sumFin_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_zero n
  | succ k ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

private theorem sumFin_le_sumFin (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k ≤ g k) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumFin]
    exact int_add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

/-- Quadratic form `v^T M v` for an `n × n` integer matrix `M` and vector `v`. -/
def quadForm (n : Nat) (M : Nat → Nat → Int) (v : Nat → Int) : Int :=
  sumFin n (fun i => sumFin n (fun j => v i * M i j * v j))

/-- Bilinear form `u^T M v`. -/
def bilinForm (n : Nat) (M : Nat → Nat → Int) (u v : Nat → Int) : Int :=
  sumFin n (fun i => sumFin n (fun j => u i * M i j * v j))

/-- Matrix-vector product `(M v)_i`. -/
def matVec (n : Nat) (M : Nat → Nat → Int) (v : Nat → Int) (i : Nat) : Int :=
  sumFin n (fun j => M i j * v j)

/-- Exact integer absolute value. -/
def iabs (x : Int) : Int := if x < 0 then -x else x

private theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs
  split
  · rename_i h
    exact Int.le_of_lt (int_neg_pos_of_neg h)
  · rename_i h
    cases Int.le_total 0 x with
    | inl h0 => exact h0
    | inr h0 =>
      cases Int.lt_trichotomy x 0 with
      | inl hlt => exact absurd hlt h
      | inr hr =>
        cases hr with
        | inl heq => rw [heq]; exact Int.le_refl 0
        | inr hgt => exact Int.le_of_lt hgt

private theorem iabs_ge_self (x : Int) : x ≤ iabs x := by
  unfold iabs
  split
  · rename_i h
    exact Int.le_trans (Int.le_of_lt h) (Int.le_of_lt (int_neg_pos_of_neg h))
  · exact Int.le_refl x

private theorem iabs_ge_neg (x : Int) : -x ≤ iabs x := by
  unfold iabs
  split
  · exact Int.le_refl (-x)
  · rename_i h
    cases Int.lt_trichotomy x 0 with
    | inl hlt => exact absurd hlt h
    | inr hr =>
      cases hr with
      | inl heq => rw [heq, Int.neg_zero]; exact Int.le_refl 0
      | inr hgt =>
        have hn : -x ≤ 0 := by
          have h1 := int_neg_le_neg (Int.le_of_lt hgt)
          rw [Int.neg_zero] at h1
          exact h1
        exact Int.le_trans hn (Int.le_of_lt hgt)

/-! ### Section 1: Exact Algebraic Temple-Kato Lower Bounds (Ground & Interior) -/

/-- Theorem 1: Spectral gap exclusion implies `(λ - α)(λ - β) ≥ 0`. -/
theorem spectral_gap_product_nonneg (lam alpha beta : Int)
    (hab : alpha ≤ beta) (hgap : lam ≤ alpha ∨ beta ≤ lam) :
    0 ≤ (lam - alpha) * (lam - beta) := by
  cases hgap with
  | inl hle =>
    have h1 : lam - alpha ≤ 0 := int_sub_nonpos hle
    have h2 : lam - beta ≤ 0 := int_sub_nonpos (Int.le_trans hle hab)
    exact int_mul_nonneg_of_nonpos_of_nonpos h1 h2
  | inr hge =>
    have h1 : 0 ≤ lam - alpha := int_sub_nonneg (Int.le_trans hab hge)
    have h2 : 0 ≤ lam - beta := int_sub_nonneg hge
    exact Int.mul_nonneg h1 h2

/-- Theorem 2: Pointwise Temple-Kato polynomial identity (cleared denominators, zero division). -/
theorem temple_kato_pointwise_identity (x eta alpha beta : Int) :
    (x - alpha) * (x - beta) =
    (x - eta) * (x - eta) + (x - eta) * ((eta - alpha) + (eta - beta)) +
    (eta - alpha) * (eta - beta) := by
  have h1 : x - alpha = (x - eta) + (eta - alpha) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.add_assoc, ← Int.add_assoc (-eta) eta (-alpha),
        Int.add_left_neg, Int.zero_add]
  have h2 : x - beta = (x - eta) + (eta - beta) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.add_assoc, ← Int.add_assoc (-eta) eta (-beta),
        Int.add_left_neg, Int.zero_add]
  rw [h1, h2, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
  rw [Int.mul_comm (eta - alpha) (x - eta)]
  rw [Int.add_assoc, ← Int.add_assoc ((x - eta) * (eta - beta)) ((x - eta) * (eta - alpha)) _,
      Int.add_comm ((x - eta) * (eta - beta)) ((x - eta) * (eta - alpha)),
      ← Int.add_assoc, ← Int.add_assoc]

/-- Theorem 3: Weighted spectral sum expansion for any rational Rayleigh quotient `η = η_n / η_d`. -/
theorem temple_kato_spectral_sum_identity (n : Nat) (w lam : Nat → Int)
    (eta_n eta_d alpha beta : Int)
    (hmean : sumFin n (fun k => w k * (eta_d * lam k - eta_n)) = 0) :
    sumFin n (fun k => w k * ((eta_d * lam k - eta_d * alpha) * (eta_d * lam k - eta_d * beta))) =
    sumFin n (fun k => w k * ((eta_d * lam k - eta_n) * (eta_d * lam k - eta_n))) +
    sumFin n w * ((eta_n - eta_d * alpha) * (eta_n - eta_d * beta)) := by
  have hrew : ∀ k, k < n →
      w k * ((eta_d * lam k - eta_d * alpha) * (eta_d * lam k - eta_d * beta)) =
      w k * ((eta_d * lam k - eta_n) * (eta_d * lam k - eta_n)) +
      (w k * (eta_d * lam k - eta_n)) * ((eta_n - eta_d * alpha) + (eta_n - eta_d * beta)) +
      w k * ((eta_n - eta_d * alpha) * (eta_n - eta_d * beta)) := by
    intro k _
    rw [temple_kato_pointwise_identity (eta_d * lam k) eta_n (eta_d * alpha) (eta_d * beta)]
    rw [Int.mul_add, Int.mul_add, Int.mul_assoc (w k)]
  rw [sumFin_congr n _ _ hrew, sumFin_add, sumFin_add]
  rw [sumFin_mul_right n ((eta_n - eta_d * alpha) + (eta_n - eta_d * beta))
        (fun k => w k * (eta_d * lam k - eta_n))]
  rw [hmean, Int.zero_mul, Int.add_zero]
  rw [sumFin_mul_right n ((eta_n - eta_d * alpha) * (eta_n - eta_d * beta)) w]

/-- Theorem 4: Ground-state Temple-Kato lower bound (exact cleared-denominator form). -/
theorem temple_kato_ground_lower_bound (n : Nat) (w lam : Nat → Int)
    (eta_n eta_d E0 beta : Int)
    (hd : 0 < eta_d)
    (hw : ∀ k, k < n → 0 ≤ w k)
    (hmean : sumFin n (fun k => w k * (eta_d * lam k - eta_n)) = 0)
    (hord : E0 ≤ beta)
    (hspec : ∀ k, k < n → lam k ≤ E0 ∨ beta ≤ lam k) :
    sumFin n w * ((eta_n - eta_d * E0) * (eta_d * beta - eta_n)) ≤
    sumFin n (fun k => w k * ((eta_d * lam k - eta_n) * (eta_d * lam k - eta_n))) := by
  have hsum_nonneg : 0 ≤ sumFin n (fun k =>
      w k * ((eta_d * lam k - eta_d * E0) * (eta_d * lam k - eta_d * beta))) := by
    apply sumFin_nonneg
    intro k hk
    apply Int.mul_nonneg (hw k hk)
    apply spectral_gap_product_nonneg (eta_d * lam k) (eta_d * E0) (eta_d * beta)
    · exact Int.mul_le_mul_of_nonneg_left hord (Int.le_of_lt hd)
    · cases hspec k hk with
      | inl hle => exact Or.inl (Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hd))
      | inr hge => exact Or.inr (Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hd))
  rw [temple_kato_spectral_sum_identity n w lam eta_n eta_d E0 beta hmean] at hsum_nonneg
  have hflip : (eta_n - eta_d * E0) * (eta_n - eta_d * beta) =
               -((eta_n - eta_d * E0) * (eta_d * beta - eta_n)) := by
    have hs : eta_n - eta_d * beta = -(eta_d * beta - eta_n) := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm]
    rw [hs, Int.mul_neg]
  rw [hflip, Int.mul_neg] at hsum_nonneg
  have hsub : 0 ≤ sumFin n (fun k => w k * ((eta_d * lam k - eta_n) * (eta_d * lam k - eta_n))) -
                  sumFin n w * ((eta_n - eta_d * E0) * (eta_d * beta - eta_n)) := by
    rw [Int.sub_eq_add_neg]
    exact hsum_nonneg
  exact int_le_of_sub_nonneg hsub

/-- Theorem 5: General k-th interior eigenvalue Kato lower bound (NO orthogonality to lower states,
    NO assumption that `E_k ≤ beta`!). Covers both `E_k ≤ beta` and `E_k > beta` unconditionally. -/
theorem kato_interior_lower_bound_dichotomy (n : Nat) (w lam : Nat → Int)
    (eta_n eta_d Ek beta : Int)
    (hd : 0 < eta_d)
    (hw : ∀ k, k < n → 0 ≤ w k)
    (hmean : sumFin n (fun k => w k * (eta_d * lam k - eta_n)) = 0)
    (heta_lt : eta_n < eta_d * beta)
    (hspec : ∀ k, k < n → lam k ≤ Ek ∨ beta ≤ lam k) :
    sumFin n w * ((eta_n - eta_d * Ek) * (eta_d * beta - eta_n)) ≤
    sumFin n (fun k => w k * ((eta_d * lam k - eta_n) * (eta_d * lam k - eta_n))) := by
  cases Int.le_total Ek beta with
  | inl hle =>
    exact temple_kato_ground_lower_bound n w lam eta_n eta_d Ek beta hd hw hmean hle hspec
  | inr hge =>
    have h1 : eta_d * beta ≤ eta_d * Ek := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hd)
    have h2 : eta_n ≤ eta_d * Ek := Int.le_trans (Int.le_of_lt heta_lt) h1
    have hneg1 : eta_n - eta_d * Ek ≤ 0 := int_sub_nonpos h2
    have hpos2 : 0 < eta_d * beta - eta_n := int_sub_pos heta_lt
    have hprod_le : (eta_n - eta_d * Ek) * (eta_d * beta - eta_n) ≤ 0 := by
      rw [Int.mul_comm]
      exact int_mul_nonpos_of_pos_of_nonpos hpos2 hneg1
    have hsumw_nonneg : 0 ≤ sumFin n w := sumFin_nonneg n w hw
    have hlhs_le : sumFin n w * ((eta_n - eta_d * Ek) * (eta_d * beta - eta_n)) ≤ 0 := by
      have htmp := Int.mul_nonneg hsumw_nonneg (int_neg_nonneg_of_nonpos hprod_le)
      rw [Int.mul_neg] at htmp
      have htmp2 := int_neg_le_neg htmp
      rw [Int.neg_neg, Int.neg_zero] at htmp2
      exact htmp2
    have hrhs_nonneg : 0 ≤ sumFin n (fun k => w k * ((eta_d * lam k - eta_n) * (eta_d * lam k - eta_n))) := by
      apply sumFin_nonneg
      intro k hk
      exact Int.mul_nonneg (hw k hk) (int_sq_nonneg _)
    exact Int.le_trans hlhs_le hrhs_nonneg

/-! ### Section 2: Parity-Sector Orthogonality, Min-Max Mass Gap & D_4 Ordering -/

/-- Theorem 6: Exact parity-sector orthogonality on paired symmetric domains. -/
theorem parity_sector_orthogonality (n : Nat) (psi_e psi_o : Nat → Int)
    (heven : ∀ k, k < n → psi_e (2 * k + 1) = psi_e (2 * k))
    (hodd : ∀ k, k < n → psi_o (2 * k + 1) = -psi_o (2 * k)) :
    sumFin n (fun k => psi_e (2 * k) * psi_o (2 * k) + psi_e (2 * k + 1) * psi_o (2 * k + 1)) = 0 := by
  have hzero : ∀ k, k < n →
      psi_e (2 * k) * psi_o (2 * k) + psi_e (2 * k + 1) * psi_o (2 * k + 1) = 0 := by
    intro k hk
    rw [heven k hk, hodd k hk, Int.mul_neg, Int.add_right_neg]
  rw [sumFin_congr n _ (fun _ => 0) hzero, sumFin_zero]

/-- Theorem 7: Exact even/odd Hamiltonian decoupling for symmetric double-well potentials `V(-x) = V(x)`. -/
theorem double_well_even_odd_decoupling (n : Nat) (psi_e psi_o : Nat → Int)
    (H : Nat → Nat → Int)
    (heven : ∀ k, k < n → psi_e (2 * k + 1) = psi_e (2 * k))
    (hodd : ∀ k, k < n → psi_o (2 * k + 1) = -psi_o (2 * k))
    (hH_sym : ∀ i j, i < n → j < n →
      H (2 * i + 1) (2 * j + 1) = H (2 * i) (2 * j) ∧
      H (2 * i + 1) (2 * j) = H (2 * i) (2 * j + 1)) :
    sumFin n (fun i => sumFin n (fun j =>
      psi_e (2 * i) * H (2 * i) (2 * j) * psi_o (2 * j) +
      psi_e (2 * i) * H (2 * i) (2 * j + 1) * psi_o (2 * j + 1) +
      psi_e (2 * i + 1) * H (2 * i + 1) (2 * j) * psi_o (2 * j) +
      psi_e (2 * i + 1) * H (2 * i + 1) (2 * j + 1) * psi_o (2 * j + 1))) = 0 := by
  have hinner : ∀ i, i < n →
      sumFin n (fun j =>
        psi_e (2 * i) * H (2 * i) (2 * j) * psi_o (2 * j) +
        psi_e (2 * i) * H (2 * i) (2 * j + 1) * psi_o (2 * j + 1) +
        psi_e (2 * i + 1) * H (2 * i + 1) (2 * j) * psi_o (2 * j) +
        psi_e (2 * i + 1) * H (2 * i + 1) (2 * j + 1) * psi_o (2 * j + 1)) = 0 := by
    intro i hi
    have hterm : ∀ j, j < n →
        psi_e (2 * i) * H (2 * i) (2 * j) * psi_o (2 * j) +
        psi_e (2 * i) * H (2 * i) (2 * j + 1) * psi_o (2 * j + 1) +
        psi_e (2 * i + 1) * H (2 * i + 1) (2 * j) * psi_o (2 * j) +
        psi_e (2 * i + 1) * H (2 * i + 1) (2 * j + 1) * psi_o (2 * j + 1) = 0 := by
      intro j hj
      have hs := hH_sym i j hi hj
      rw [heven i hi, hodd j hj, hs.1, hs.2, Int.mul_neg, Int.mul_neg]
      exact int_add_cancel_ab _ _
    rw [sumFin_congr n _ (fun _ => 0) hterm, sumFin_zero]
  rw [sumFin_congr n _ (fun _ => 0) hinner, sumFin_zero]

/-- Theorem 8: Min-max certified mass-gap bracket inequality. -/
theorem min_max_mass_gap_bracket (E0 E1 l0 u0 l1 u1 : Int)
    (h0l : l0 ≤ E0) (h0u : E0 ≤ u0) (h1l : l1 ≤ E1) (h1u : E1 ≤ u1) :
    l1 - u0 ≤ E1 - E0 ∧ E1 - E0 ≤ u1 - l0 := by
  constructor
  · rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    exact int_add_le_add h1l (int_neg_le_neg h0u)
  · rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    exact int_add_le_add h1u (int_neg_le_neg h0l)

/-- Theorem 9: Strict positivity of certified mass gap / tunneling splitting. -/
theorem certified_gap_strictly_positive (E0 E1 l0 u0 l1 u1 : Int)
    (h0l : l0 ≤ E0) (h0u : E0 ≤ u0) (h1l : l1 ≤ E1) (h1u : E1 ≤ u1)
    (hsep : u0 < l1) :
    0 < l1 - u0 ∧ l1 - u0 ≤ E1 - E0 ∧ E1 - E0 ≤ u1 - l0 := by
  have hb := min_max_mass_gap_bracket E0 E1 l0 u0 l1 u1 h0l h0u h1l h1u
  exact ⟨int_sub_pos hsep, hb.1, hb.2⟩

/-- Theorem 10: Unconditional D_4 sector-minimum ordering theorem for 2D Yang-Mills.
    Certifies that E_0(A_1) is the unique ground state and E_0(E) is strictly below
    E_1(A_1), E_0(B_1), E_0(B_2), and E_0(A_2), with strictly positive mass gap. -/
theorem d4_unconditional_sector_ordering
    (E0_A1 E1_A1 E0_E E0_B1 E0_B2 E0_A2 : Int)
    (lA1 uA1 lE uE lA1_1 lB1 lB2 : Int)
    (hA1l : lA1 ≤ E0_A1) (hA1u : E0_A1 ≤ uA1)
    (hEl : lE ≤ E0_E) (hEu : E0_E ≤ uE)
    (hsep_E : uA1 < lE)
    (hA1_1 : uE < lA1_1 ∧ lA1_1 ≤ E1_A1)
    (hB1 : uE < lB1 ∧ lB1 ≤ E0_B1 ∧ lB1 ≤ E0_A2)
    (hB2 : uE < lB2 ∧ lB2 ≤ E0_B2 ∧ lB2 ≤ E0_A2) :
    E0_A1 < E0_E ∧ E0_E < E1_A1 ∧ E0_E < E0_B1 ∧ E0_E < E0_B2 ∧ E0_E < E0_A2 ∧
    0 < lE - uA1 ∧ lE - uA1 ≤ E0_E - E0_A1 ∧ E0_E - E0_A1 ≤ uE - lA1 := by
  have h1 : E0_A1 < E0_E := Int.lt_of_le_of_lt hA1u (Int.lt_of_lt_of_le hsep_E hEl)
  have h2 : E0_E < E1_A1 := Int.lt_of_le_of_lt hEu (Int.lt_of_lt_of_le hA1_1.1 hA1_1.2)
  have h3 : E0_E < E0_B1 := Int.lt_of_le_of_lt hEu (Int.lt_of_lt_of_le hB1.1 hB1.2.1)
  have h4 : E0_E < E0_B2 := Int.lt_of_le_of_lt hEu (Int.lt_of_lt_of_le hB2.1 hB2.2.1)
  have h5 : E0_E < E0_A2 := Int.lt_of_le_of_lt hEu (Int.lt_of_lt_of_le hB1.1 hB1.2.2)
  have hg := certified_gap_strictly_positive E0_A1 E0_E lA1 uA1 lE uE hA1l hA1u hEl hEu hsep_E
  exact ⟨h1, h2, h3, h4, h5, hg.1, hg.2.1, hg.2.2⟩

/-- Theorem 11: Dual B_1/B_2 Weyl coverage of the A_2 pseudoscalar sector. -/
theorem d4_a2_dual_coverage (E0_A2 lB1 lB2 : Int)
    (h1 : lB1 ≤ E0_A2) (h2 : lB2 ≤ E0_A2) :
    (if lB1 ≤ lB2 then lB2 else lB1) ≤ E0_A2 := by
  split
  · exact h2
  · exact h1

/-! ### Section 3: Graded Diagonal Congruence Sylvester Inertia & Bareiss Exactness -/

/-- Theorem 12: Exact quadratic form identity under Graded Diagonal Congruence `D M D`. -/
theorem graded_diag_congruence_quadform (n : Nat) (M : Nat → Nat → Int) (d v : Nat → Int) :
    quadForm n (fun i j => d i * M i j * d j) v = quadForm n M (fun i => d i * v i) := by
  unfold quadForm
  apply sumFin_congr
  intro i _
  apply sumFin_congr
  intro j _
  dsimp only
  rw [← Int.mul_assoc (v i) (d i * M i j) (d j),
      ← Int.mul_assoc (v i) (d i) (M i j),
      Int.mul_comm (v i) (d i),
      Int.mul_assoc ((d i * v i) * M i j) (d j) (v j)]

/-- Theorem 13: Positive diagonal congruence preserves strict positive definiteness (`M ≻ 0 → DMD ≻ 0`). -/
theorem graded_diag_congruence_preserves_pd (n : Nat) (M : Nat → Nat → Int) (d : Nat → Int)
    (hd : ∀ i, i < n → d i ≠ 0)
    (hM : ∀ w : Nat → Int, (∃ k, k < n ∧ w k ≠ 0) → 0 < quadForm n M w) :
    ∀ v : Nat → Int, (∃ k, k < n ∧ v k ≠ 0) →
      0 < quadForm n (fun i j => d i * M i j * d j) v := by
  intro v ⟨k, hk, hvk⟩
  rw [graded_diag_congruence_quadform]
  apply hM (fun i => d i * v i)
  refine ⟨k, hk, ?_⟩
  intro hzero
  have hsq : d k * d k * (v k * v k) = (d k * v k) * (d k * v k) := int_mul_sq (d k) (v k)
  rw [hzero, Int.zero_mul] at hsq
  have hpos : 0 < d k * d k * (v k * v k) :=
    Int.mul_pos (int_sq_pos_of_ne_zero (hd k hk)) (int_sq_pos_of_ne_zero hvk)
  rw [hsq] at hpos
  exact Int.lt_irrefl 0 hpos

/-- Product of `d 0, ..., d (n-1)` excluding index `idx`. -/
private def prodExcept (n idx : Nat) (d : Nat → Int) : Int :=
  match n with
  | 0 => 1
  | m + 1 => if m = idx then prodExcept m idx d else prodExcept m idx d * d m

private def prodAll (n : Nat) (d : Nat → Int) : Int :=
  match n with
  | 0 => 1
  | m + 1 => prodAll m d * d m

private theorem prodAll_ne_zero (n : Nat) (d : Nat → Int) (hd : ∀ i, i < n → d i ≠ 0) :
    prodAll n d ≠ 0 := by
  induction n with
  | zero => intro h; cases h
  | succ m ih =>
    simp only [prodAll]
    have hm := ih (fun i hi => hd i (Nat.lt_succ_of_lt hi))
    have hd_m := hd m (Nat.lt_succ_self m)
    intro hzero
    have hpos := Int.mul_pos (int_sq_pos_of_ne_zero hm) (int_sq_pos_of_ne_zero hd_m)
    have hsq : prodAll m d * prodAll m d * (d m * d m) =
               (prodAll m d * d m) * (prodAll m d * d m) := int_mul_sq (prodAll m d) (d m)
    rw [hzero, Int.zero_mul] at hsq
    rw [hsq] at hpos
    exact Int.lt_irrefl 0 hpos

private theorem prodExcept_mul (n idx : Nat) (d : Nat → Int) (hidx : idx < n) :
    d idx * prodExcept n idx d = prodAll n d := by
  induction n with
  | zero => exact absurd hidx (Nat.not_lt_zero idx)
  | succ m ih =>
    simp only [prodExcept, prodAll]
    split
    · rename_i heq
      subst heq
      have hsame : ∀ k, k ≤ m → prodExcept k m d = prodAll k d := by
        intro k hk
        induction k with
        | zero => rfl
        | succ r ihr =>
          simp only [prodExcept, prodAll]
          have hne : r ≠ m := Nat.ne_of_lt hk
          rw [my_if_neg hne, ihr (Nat.le_of_lt hk)]
      rw [hsame m (Nat.le_refl m), Int.mul_comm]
    · rename_i hne
      have hlt : idx < m := by
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with
        | inl h => exact h
        | inr heq => exact absurd heq.symm hne
      rw [← Int.mul_assoc, ih hlt]

private theorem quadForm_scale (n : Nat) (M : Nat → Nat → Int) (c : Int) (w : Nat → Int) :
    quadForm n M (fun i => c * w i) = (c * c) * quadForm n M w := by
  unfold quadForm
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro i _
  rw [← sumFin_mul_left]
  apply sumFin_congr
  intro j _
  rw [Int.mul_assoc c (w i) (M i j), Int.mul_assoc c (w i * M i j) (c * w j),
      ← Int.mul_assoc (w i * M i j) c (w j), Int.mul_comm (w i * M i j) c,
      Int.mul_assoc c (w i * M i j) (w j), ← Int.mul_assoc c c _]

/-- Theorem 14: Sylvester inertia converse over exact integers (`DMD ≻ 0 → M ≻ 0`, zero division!). -/
theorem graded_diag_congruence_reflects_pd (n : Nat) (M : Nat → Nat → Int) (d : Nat → Int)
    (hd : ∀ i, i < n → d i ≠ 0)
    (hDMD : ∀ v : Nat → Int, (∃ k, k < n ∧ v k ≠ 0) →
      0 < quadForm n (fun i j => d i * M i j * d j) v) :
    ∀ w : Nat → Int, (∃ k, k < n ∧ w k ≠ 0) → 0 < quadForm n M w := by
  intro w ⟨k, hk, hwk⟩
  let c := prodAll n d
  have hc : c ≠ 0 := prodAll_ne_zero n d hd
  let v : Nat → Int := fun i => prodExcept n i d * w i
  have hv_nz : ∃ m, m < n ∧ v m ≠ 0 := by
    refine ⟨k, hk, ?_⟩
    intro hvk
    have hmul : d k * v k = 0 := by rw [hvk, Int.mul_zero]
    have hrew : d k * v k = c * w k := by
      dsimp only [v, c]
      rw [← Int.mul_assoc, prodExcept_mul n k d hk]
    rw [hrew] at hmul
    have hpos := Int.mul_pos (int_sq_pos_of_ne_zero hc) (int_sq_pos_of_ne_zero hwk)
    have hsq : c * c * (w k * w k) = (c * w k) * (c * w k) := int_mul_sq c (w k)
    rw [hmul, Int.zero_mul] at hsq
    rw [hsq] at hpos
    exact Int.lt_irrefl 0 hpos
  have hpos_v : 0 < quadForm n (fun i j => d i * M i j * d j) v := hDMD v hv_nz
  rw [graded_diag_congruence_quadform] at hpos_v
  have hdv : ∀ i, i < n → d i * v i = c * w i := by
    intro i hi
    dsimp only [v, c]
    rw [← Int.mul_assoc, prodExcept_mul n i d hi]
  have hqeq : quadForm n M (fun i => d i * v i) = quadForm n M (fun i => c * w i) := by
    unfold quadForm
    apply sumFin_congr; intro i hi
    apply sumFin_congr; intro j hj
    dsimp only
    rw [hdv i hi, hdv j hj]
  rw [hqeq, quadForm_scale] at hpos_v
  exact int_pos_of_mul_pos_left (int_sq_pos_of_ne_zero hc) hpos_v

/-- Theorem 15: Exact 2×2 determinant congruence identity `det(D M D) = (d0 d1)^2 det(M)`. -/
theorem graded_diag_congruence_det2 (a b c d0 d1 : Int) :
    (d0 * a * d0) * (d1 * c * d1) - (d0 * b * d1) * (d1 * b * d0) =
    (d0 * d1) * (d0 * d1) * (a * c - b * b) := by
  have h1 : (d0 * a * d0) * (d1 * c * d1) = (d0 * d1) * (d0 * d1) * (a * c) := by
    rw [Int.mul_comm d0 a, Int.mul_assoc a d0 d0, Int.mul_comm d1 c, Int.mul_assoc c d1 d1]
    rw [Int.mul_assoc a (d0 * d0) (c * (d1 * d1)),
        ← Int.mul_assoc (d0 * d0) c (d1 * d1), Int.mul_comm (d0 * d0) c,
        Int.mul_assoc c (d0 * d0) (d1 * d1), ← Int.mul_assoc a c _,
        Int.mul_comm (a * c) ((d0 * d0) * (d1 * d1))]
    congr 1
    exact int_mul_sq d0 d1
  have h2 : (d0 * b * d1) * (d1 * b * d0) = (d0 * d1) * (d0 * d1) * (b * b) := by
    have p1 : d0 * b * d1 = (d0 * d1) * b := by
      rw [Int.mul_comm d0 b, Int.mul_assoc b d0 d1, Int.mul_comm b (d0 * d1)]
    have p2 : d1 * b * d0 = (d0 * d1) * b := by
      rw [Int.mul_comm d1 b, Int.mul_assoc b d1 d0, Int.mul_comm d1 d0, Int.mul_comm b (d0 * d1)]
    rw [p1, p2, Int.mul_assoc (d0 * d1) b ((d0 * d1) * b),
        ← Int.mul_assoc b (d0 * d1) b, Int.mul_comm b (d0 * d1),
        Int.mul_assoc (d0 * d1) b b, ← Int.mul_assoc (d0 * d1) (d0 * d1) (b * b)]
  rw [h1, h2, ← Int.mul_sub]

/-- Theorem 16: Exact 3×3 determinant congruence identity `det(D M D) = (d0 d1 d2)^2 det(M)`. -/
theorem graded_diag_congruence_det3
    (m00 m01 m02 m10 m11 m12 m20 m21 m22 d0 d1 d2 : Int) :
    (d0 * m00 * d0) * ((d1 * m11 * d1) * (d2 * m22 * d2) - (d1 * m12 * d2) * (d2 * m21 * d1)) -
    (d0 * m01 * d1) * ((d1 * m10 * d0) * (d2 * m22 * d2) - (d1 * m12 * d2) * (d2 * m20 * d0)) +
    (d0 * m02 * d2) * ((d1 * m10 * d0) * (d2 * m21 * d1) - (d1 * m11 * d1) * (d2 * m20 * d0)) =
    (d0 * d1 * d2) * (d0 * d1 * d2) *
      (m00 * (m11 * m22 - m12 * m21) -
       m01 * (m10 * m22 - m12 * m20) +
       m02 * (m10 * m21 - m11 * m20)) := by
  have reorder : ∀ a b c x y z : Int,
      (x * a * x) * (y * b * y) * (z * c * z) = (x * y * z) * (x * y * z) * (a * b * c) := by
    intro a b c x y z
    have h1 : x * a * x = (x * x) * a := by rw [Int.mul_comm x a, Int.mul_assoc, Int.mul_comm a]
    have h2 : y * b * y = (y * y) * b := by rw [Int.mul_comm y b, Int.mul_assoc, Int.mul_comm b]
    have h3 : z * c * z = (z * z) * c := by rw [Int.mul_comm z c, Int.mul_assoc, Int.mul_comm c]
    rw [h1, h2, h3]
    have hxy : ((x * x) * a) * ((y * y) * b) = ((x * x) * (y * y)) * (a * b) := by
      rw [Int.mul_assoc (x * x) a _, ← Int.mul_assoc a (y * y) b, Int.mul_comm a (y * y),
          Int.mul_assoc (y * y) a b, ← Int.mul_assoc]
    rw [hxy]
    have hxyz : (((x * x) * (y * y)) * (a * b)) * ((z * z) * c) =
                (((x * x) * (y * y)) * (z * z)) * ((a * b) * c) := by
      rw [Int.mul_assoc ((x * x) * (y * y)) (a * b) _,
          ← Int.mul_assoc (a * b) (z * z) c, Int.mul_comm (a * b) (z * z),
          Int.mul_assoc (z * z) (a * b) c, ← Int.mul_assoc]
    rw [hxyz]
    congr 1
    rw [int_mul_sq x y, int_mul_sq (x * y) z]
  have perm6 : ∀ a b c : Int, ∀ s1 t1 s2 t2 s3 t3 : Int,
      (s1 * a * t1) * (s2 * b * t2) * (s3 * c * t3) =
      (s1 * t1 * s2 * t2 * s3 * t3) * (a * b * c) := by
    intro a b c s1 t1 s2 t2 s3 t3
    have e1 : s1 * a * t1 = (s1 * t1) * a := by
      rw [Int.mul_comm s1 a, Int.mul_assoc a s1 t1, Int.mul_comm a (s1 * t1)]
    have e2 : s2 * b * t2 = (s2 * t2) * b := by
      rw [Int.mul_comm s2 b, Int.mul_assoc b s2 t2, Int.mul_comm b (s2 * t2)]
    have e3 : s3 * c * t3 = (s3 * t3) * c := by
      rw [Int.mul_comm s3 c, Int.mul_assoc c s3 t3, Int.mul_comm c (s3 * t3)]
    rw [e1, e2, e3]
    have p12 : ((s1 * t1) * a) * ((s2 * t2) * b) = ((s1 * t1) * (s2 * t2)) * (a * b) := by
      rw [Int.mul_assoc (s1 * t1) a _, ← Int.mul_assoc a (s2 * t2) b, Int.mul_comm a (s2 * t2),
          Int.mul_assoc (s2 * t2) a b, ← Int.mul_assoc]
    rw [p12]
    rw [Int.mul_assoc ((s1 * t1) * (s2 * t2)) (a * b) _,
        ← Int.mul_assoc (a * b) (s3 * t3) c, Int.mul_comm (a * b) (s3 * t3),
        Int.mul_assoc (s3 * t3) (a * b) c, ← Int.mul_assoc]
    congr 1
    simp only [Int.mul_assoc]
  have hd_sq : (d0 * d1 * d2) * (d0 * d1 * d2) = d0 * d0 * d1 * d1 * d2 * d2 := by
    rw [← int_mul_sq (d0 * d1) d2, ← int_mul_sq d0 d1,
        ← Int.mul_assoc (d0 * d0) d1 d1, ← Int.mul_assoc (d0 * d0 * d1 * d1) d2 d2]
  have c_eq : ∀ p : Int,
      (d0 * d0 * d1 * d1 * d2 * d2) * p = (d0 * d1 * d2) * (d0 * d1 * d2) * p := by
    intro p; rw [hd_sq]
  have t1 : (d0 * m00 * d0) * ((d1 * m11 * d1) * (d2 * m22 * d2)) =
            (d0 * d1 * d2) * (d0 * d1 * d2) * (m00 * (m11 * m22)) := by
    rw [← Int.mul_assoc, reorder, Int.mul_assoc m00]
  have t2 : (d0 * m00 * d0) * ((d1 * m12 * d2) * (d2 * m21 * d1)) =
            (d0 * d1 * d2) * (d0 * d1 * d2) * (m00 * (m12 * m21)) := by
    rw [← Int.mul_assoc, perm6, Int.mul_assoc m00]
    congr 1
    rw [hd_sq]
    rw [Int.mul_assoc (d0 * d0 * d1 * d2) d2 d1, Int.mul_comm d2 d1,
        ← Int.mul_assoc (d0 * d0 * d1 * d2) d1 d2,
        Int.mul_assoc (d0 * d0 * d1) d2 d1, Int.mul_comm d2 d1,
        ← Int.mul_assoc (d0 * d0 * d1) d1 d2]
  have t3 : (d0 * m01 * d1) * ((d1 * m10 * d0) * (d2 * m22 * d2)) =
            (d0 * d1 * d2) * (d0 * d1 * d2) * (m01 * (m10 * m22)) := by
    rw [← Int.mul_assoc, perm6, Int.mul_assoc m01]
    congr 1
    rw [hd_sq]
    have hswap : d0 * d1 * d1 * d0 = d0 * d0 * d1 * d1 := by
      rw [Int.mul_assoc (d0 * d1) d1 d0, Int.mul_comm d1 d0,
          ← Int.mul_assoc (d0 * d1) d0 d1, Int.mul_assoc d0 d1 d0,
          Int.mul_comm d1 d0, ← Int.mul_assoc d0 d0 d1]
    rw [hswap]
  have t4 : (d0 * m01 * d1) * ((d1 * m12 * d2) * (d2 * m20 * d0)) =
            (d0 * d1 * d2) * (d0 * d1 * d2) * (m01 * (m12 * m20)) := by
    rw [← Int.mul_assoc, perm6, Int.mul_assoc m01]
    congr 1
    rw [hd_sq]
    have hsw : d0 * d1 * d1 * d2 * d2 * d0 = d0 * d0 * d1 * d1 * d2 * d2 := by
      rw [Int.mul_comm (d0 * d1 * d1 * d2 * d2) d0]
      simp only [Int.mul_assoc]
    exact hsw
  have t5 : (d0 * m02 * d2) * ((d1 * m10 * d0) * (d2 * m21 * d1)) =
            (d0 * d1 * d2) * (d0 * d1 * d2) * (m02 * (m10 * m21)) := by
    rw [← Int.mul_assoc, perm6, Int.mul_assoc m02]
    congr 1
    rw [hd_sq]
    have hsw : d0 * d2 * d1 * d0 * d2 * d1 = d0 * d0 * d1 * d1 * d2 * d2 := by
      have p : d0 * d2 * d1 * d0 * d2 * d1 = (d0 * d1 * d2) * (d0 * d1 * d2) := by
        have q1 : d0 * d2 * d1 = d0 * d1 * d2 := by
          rw [Int.mul_assoc d0 d2 d1, Int.mul_comm d2 d1, ← Int.mul_assoc]
        rw [q1]
        have q2 : d0 * d1 * d2 * d0 * d2 * d1 = (d0 * d1 * d2) * (d0 * d2 * d1) := by
          simp only [Int.mul_assoc]
        rw [q2, q1]
      rw [p, hd_sq]
    exact hsw
  have t6 : (d0 * m02 * d2) * ((d1 * m11 * d1) * (d2 * m20 * d0)) =
            (d0 * d1 * d2) * (d0 * d1 * d2) * (m02 * (m11 * m20)) := by
    rw [← Int.mul_assoc, perm6, Int.mul_assoc m02]
    congr 1
    rw [hd_sq]
    have hsw : d0 * d2 * d1 * d1 * d2 * d0 = d0 * d0 * d1 * d1 * d2 * d2 := by
      rw [Int.mul_comm (d0 * d2 * d1 * d1 * d2) d0]
      have p : d0 * (d0 * d2 * d1 * d1 * d2) = (d0 * d0) * (d2 * (d1 * d1) * d2) := by
        simp only [Int.mul_assoc]
      rw [p, Int.mul_comm d2 (d1 * d1), Int.mul_assoc (d1 * d1) d2 d2]
      simp only [Int.mul_assoc]
    exact hsw
  rw [Int.mul_sub (d0 * m00 * d0), Int.mul_sub (d0 * m01 * d1), Int.mul_sub (d0 * m02 * d2),
      t1, t2, t3, t4, t5, t6]
  rw [Int.mul_sub m00, Int.mul_sub m01, Int.mul_sub m02,
      Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]

/-- Theorem 17: Facial-reduction Cholesky congruence preserves PSD (`Y = Q Yt Q^T ⪰ 0`). -/
theorem cholesky_congruence_psd (n d : Nat) (Q : Nat → Nat → Int) (Yt : Nat → Nat → Int)
    (hYt : ∀ u : Nat → Int, 0 ≤ quadForm d Yt u)
    (v : Nat → Int) :
    0 ≤ quadForm n (fun i j => sumFin d (fun a => sumFin d (fun b => Q i a * Yt a b * Q j b))) v := by
  let u : Nat → Int := fun a => sumFin n (fun i => Q i a * v i)
  have hrew : quadForm n (fun i j => sumFin d (fun a => sumFin d (fun b => Q i a * Yt a b * Q j b))) v =
              quadForm d Yt u := by
    unfold quadForm
    have s1 : sumFin n (fun i => sumFin n (fun j =>
                v i * sumFin d (fun a => sumFin d (fun b => Q i a * Yt a b * Q j b)) * v j)) =
              sumFin n (fun i => sumFin n (fun j =>
                sumFin d (fun a => sumFin d (fun b => (Q i a * v i) * Yt a b * (Q j b * v j))))) := by
      apply sumFin_congr; intro i _
      apply sumFin_congr; intro j _
      rw [← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_congr; intro a _
      rw [← sumFin_mul_left, ← sumFin_mul_right]
      apply sumFin_congr; intro b _
      rw [← Int.mul_assoc (v i) (Q i a * Yt a b) (Q j b),
          ← Int.mul_assoc (v i) (Q i a) (Yt a b),
          Int.mul_comm (v i) (Q i a),
          Int.mul_assoc ((Q i a * v i) * Yt a b) (Q j b) (v j)]
    rw [s1]
    have s2 : sumFin n (fun i => sumFin n (fun j =>
                sumFin d (fun a => sumFin d (fun b => (Q i a * v i) * Yt a b * (Q j b * v j))))) =
              sumFin n (fun i => sumFin d (fun a => sumFin n (fun j =>
                sumFin d (fun b => (Q i a * v i) * Yt a b * (Q j b * v j))))) := by
      apply sumFin_congr; intro i _
      exact sumFin_swap n d _
    rw [s2, sumFin_swap n d _]
    apply sumFin_congr; intro a _
    have s3 : sumFin n (fun i => sumFin n (fun j =>
                sumFin d (fun b => (Q i a * v i) * Yt a b * (Q j b * v j)))) =
              sumFin n (fun i => sumFin d (fun b => sumFin n (fun j =>
                (Q i a * v i) * Yt a b * (Q j b * v j)))) := by
      apply sumFin_congr; intro i _
      exact sumFin_swap n d _
    rw [s3, sumFin_swap n d _]
    apply sumFin_congr; intro b _
    have s4 : sumFin n (fun i => sumFin n (fun j => (Q i a * v i) * Yt a b * (Q j b * v j))) =
              sumFin n (fun i => ((Q i a * v i) * Yt a b) * u b) := by
      apply sumFin_congr; intro i _
      rw [sumFin_mul_left]
    rw [s4, sumFin_mul_right, sumFin_mul_right]
  rw [hrew]
  exact hYt u

/-- Theorem 18: Exact 2×2 Bareiss/Sylvester criterion (`a > 0 ∧ a c - b^2 > 0 → PD`). -/
theorem bareiss_2x2_sylvester_pd (a b c x y : Int)
    (ha : 0 < a) (hdet : 0 < a * c - b * b) (hnz : x ≠ 0 ∨ y ≠ 0) :
    0 < a * x * x + 2 * b * x * y + c * y * y := by
  have hid : a * (a * x * x + 2 * b * x * y + c * y * y) =
             (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.sub_mul]
    have t_xx : a * (a * x * x) = (a * x) * (a * x) := by
      rw [← Int.mul_assoc a (a * x) x, Int.mul_comm a (a * x), Int.mul_assoc (a * x) a x]
    have t_xy : a * (2 * b * x * y) = (a * x) * (b * y) + (a * x) * (b * y) := by
      have h2 : (2 : Int) = 1 + 1 := rfl
      rw [h2, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul, Int.mul_add]
      have hterm : a * (b * x * y) = (a * x) * (b * y) := by
        rw [← Int.mul_assoc a (b * x) y, ← Int.mul_assoc a b x,
            Int.mul_comm a b, Int.mul_assoc b a x, Int.mul_comm b (a * x),
            Int.mul_assoc (a * x) b y]
      rw [hterm]
    have t_yy : a * (c * y * y) = (a * c) * (y * y) := by
      rw [Int.mul_assoc c y y, ← Int.mul_assoc a c (y * y)]
    have t_by : (b * y) * (b * y) = (b * b) * (y * y) := (int_mul_sq b y).symm
    rw [t_xx, t_xy, t_yy, t_by, Int.mul_comm (b * y) (a * x)]
    exact int_bareiss_cancel _ _ _ _
  have hrhs_pos : 0 < (a * x + b * y) * (a * x + b * y) + (a * c - b * b) * (y * y) := by
    cases Int.lt_trichotomy y 0 with
    | inl hy =>
      have hy_ne : y ≠ 0 := fun h => by rw [h] at hy; exact Int.lt_irrefl 0 hy
      have h2 := Int.mul_pos hdet (int_sq_pos_of_ne_zero hy_ne)
      have hs := int_add_lt_add_of_lt_of_le h2 (int_sq_nonneg (a * x + b * y))
      rw [Int.zero_add, Int.add_comm] at hs
      exact hs
    | inr hrest =>
      cases hrest with
      | inl hy0 =>
        have hx : x ≠ 0 := by
          cases hnz with
          | inl h => exact h
          | inr h => exact absurd hy0 h
        rw [hy0, Int.mul_zero, Int.add_zero, Int.mul_zero, Int.mul_zero, Int.add_zero]
        have hax : a * x ≠ 0 := by
          intro hzero
          have ha_ne : a ≠ 0 := fun h => by rw [h] at ha; exact Int.lt_irrefl 0 ha
          have hpos := Int.mul_pos (int_sq_pos_of_ne_zero ha_ne)
                                   (int_sq_pos_of_ne_zero hx)
          have hsq : a * a * (x * x) = (a * x) * (a * x) := int_mul_sq a x
          rw [hzero, Int.zero_mul] at hsq
          rw [hsq] at hpos
          exact Int.lt_irrefl 0 hpos
        exact int_sq_pos_of_ne_zero hax
      | inr hygt =>
        have hy_ne : y ≠ 0 := fun h => by rw [h] at hygt; exact Int.lt_irrefl 0 hygt
        have h2 := Int.mul_pos hdet (int_sq_pos_of_ne_zero hy_ne)
        have hs := int_add_lt_add_of_lt_of_le h2 (int_sq_nonneg (a * x + b * y))
        rw [Int.zero_add, Int.add_comm] at hs
        exact hs
  rw [← hid] at hrhs_pos
  exact int_pos_of_mul_pos_left ha hrhs_pos

/-- Theorem 19: Exact 2×2 Courant-Fischer upper bound certification (`μ S_2 - T_2 ≻ 0`). -/
theorem courant_fischer_2x2_upper_bound
    (s00 s01 s11 t00 t01 t11 mu c0 c1 : Int)
    (h1 : 0 < mu * s00 - t00)
    (hdet : 0 < (mu * s00 - t00) * (mu * s11 - t11) - (mu * s01 - t01) * (mu * s01 - t01))
    (hnz : c0 ≠ 0 ∨ c1 ≠ 0) :
    t00 * c0 * c0 + 2 * t01 * c0 * c1 + t11 * c1 * c1 <
    mu * (s00 * c0 * c0 + 2 * s01 * c0 * c1 + s11 * c1 * c1) := by
  have hpos := bareiss_2x2_sylvester_pd
    (mu * s00 - t00) (mu * s01 - t01) (mu * s11 - t11) c0 c1 h1 hdet hnz
  have hrew : (mu * s00 - t00) * c0 * c0 + 2 * (mu * s01 - t01) * c0 * c1 + (mu * s11 - t11) * c1 * c1 =
              mu * (s00 * c0 * c0 + 2 * s01 * c0 * c1 + s11 * c1 * c1) -
              (t00 * c0 * c0 + 2 * t01 * c0 * c1 + t11 * c1 * c1) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_assoc]
    have h2 : 2 * (mu * (s01 * (c0 * c1))) = mu * (2 * (s01 * (c0 * c1))) := by
      rw [← Int.mul_assoc 2 mu _, Int.mul_comm 2 mu, Int.mul_assoc]
    rw [h2]
    exact int_sub3_reorder _ _ _ _ _ _
  rw [hrew, Int.sub_eq_add_neg] at hpos
  have hadd := Int.add_lt_add_right hpos (t00 * c0 * c0 + 2 * t01 * c0 * c1 + t11 * c1 * c1)
  rw [Int.zero_add,
      Int.add_assoc (mu * (s00 * c0 * c0 + 2 * s01 * c0 * c1 + s11 * c1 * c1))
                    (-(t00 * c0 * c0 + 2 * t01 * c0 * c1 + t11 * c1 * c1))
                    (t00 * c0 * c0 + 2 * t01 * c0 * c1 + t11 * c1 * c1),
      Int.add_left_neg, Int.add_zero] at hadd
  exact hadd

/-! ### Section 4: Newton-Schulz, Gershgorin, Weyl Deflation & Dual Soundness -/

/-- Theorem 20: Exact Newton-Schulz inverse lower-bound quadratic identity (`G^{-1} - (2K - K G K) ⪰ 0`).
    Stated division-free for any symmetric `G ⪰ 0`, symmetric `K`, and vectors `u, v` with `G u = v`. -/
theorem newton_schulz_inverse_lower_bound (n : Nat) (G K : Nat → Nat → Int) (u v : Nat → Int)
    (hG_sym : ∀ i j, G i j = G j i)
    (hK_sym : ∀ i j, K i j = K j i)
    (hGu : ∀ i, i < n → matVec n G u i = v i)
    (hG_psd : ∀ w : Nat → Int, 0 ≤ quadForm n G w) :
    2 * bilinForm n K v v - quadForm n G (matVec n K v) ≤ quadForm n G u := by
  let Kv : Nat → Int := matVec n K v
  let diff : Nat → Int := fun i => u i - Kv i
  have hnonneg : 0 ≤ quadForm n G diff := hG_psd diff
  have hbilin_sym : bilinForm n G u Kv = bilinForm n G Kv u := by
    unfold bilinForm
    rw [sumFin_swap]
    apply sumFin_congr; intro i _
    apply sumFin_congr; intro j _
    rw [hG_sym j i, Int.mul_comm (u j) (G i j), Int.mul_assoc (G i j) (u j) (Kv i),
        Int.mul_comm (u j) (Kv i), ← Int.mul_assoc (G i j) (Kv i) (u j), Int.mul_comm (G i j) (Kv i)]
  have hbilin_vKv : bilinForm n G u Kv = bilinForm n K v v := by
    unfold bilinForm
    have hlhs : sumFin n (fun i => sumFin n (fun j => u i * G i j * Kv j)) =
                sumFin n (fun j => v j * Kv j) := by
      rw [sumFin_swap]
      apply sumFin_congr; intro j hj
      have hsum : sumFin n (fun i => u i * G i j * Kv j) =
                  sumFin n (fun i => G j i * u i) * Kv j := by
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro i _
        rw [hG_sym i j, Int.mul_comm (u i) (G j i)]
      rw [hsum]
      exact congrArg (· * Kv j) (hGu j hj)
    have hrhs : sumFin n (fun i => sumFin n (fun j => v i * K i j * v j)) =
                sumFin n (fun j => v j * Kv j) := by
      apply sumFin_congr; intro i _
      dsimp only [Kv, matVec]
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro j _
      rw [Int.mul_assoc]
    rw [hlhs, hrhs]
  have hexpand : quadForm n G diff =
      quadForm n G u - 2 * bilinForm n G u Kv + quadForm n G Kv := by
    unfold quadForm bilinForm
    have hpt : ∀ i j, diff i * G i j * diff j =
        (u i * G i j * u j) + (-(u i * G i j * Kv j) + -(Kv i * G i j * u j)) +
        (Kv i * G i j * Kv j) := by
      intro i j
      dsimp only [diff]
      rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc]
    have hs : sumFin n (fun i => sumFin n (fun j => diff i * G i j * diff j)) =
              sumFin n (fun i => sumFin n (fun j => u i * G i j * u j)) +
              (sumFin n (fun i => sumFin n (fun j => -(u i * G i j * Kv j))) +
               sumFin n (fun i => sumFin n (fun j => -(Kv i * G i j * u j)))) +
              sumFin n (fun i => sumFin n (fun j => Kv i * G i j * Kv j)) := by
      have h1 : ∀ i, i < n →
          sumFin n (fun j => diff i * G i j * diff j) =
          sumFin n (fun j => u i * G i j * u j) +
          (sumFin n (fun j => -(u i * G i j * Kv j)) +
           sumFin n (fun j => -(Kv i * G i j * u j))) +
          sumFin n (fun j => Kv i * G i j * Kv j) := by
        intro i _
        rw [sumFin_congr n _ _ (fun j _ => hpt i j), sumFin_add, sumFin_add, sumFin_add]
      rw [sumFin_congr n _ _ h1, sumFin_add, sumFin_add, sumFin_add]
    have hneg1 : sumFin n (fun i => sumFin n (fun j => -(u i * G i j * Kv j))) =
                 -(sumFin n (fun i => sumFin n (fun j => u i * G i j * Kv j))) := by
      have hneg_in : ∀ i, sumFin n (fun j => -(u i * G i j * Kv j)) =
                          (-1) * sumFin n (fun j => u i * G i j * Kv j) := by
        intro i
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro j _
        rw [Int.neg_mul, Int.one_mul]
      rw [sumFin_congr n _ _ (fun i _ => hneg_in i), sumFin_mul_left, Int.neg_mul, Int.one_mul]
    have hneg2 : sumFin n (fun i => sumFin n (fun j => -(Kv i * G i j * u j))) =
                 -(sumFin n (fun i => sumFin n (fun j => Kv i * G i j * u j))) := by
      have hneg_in : ∀ i, sumFin n (fun j => -(Kv i * G i j * u j)) =
                          (-1) * sumFin n (fun j => Kv i * G i j * u j) := by
        intro i
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro j _
        rw [Int.neg_mul, Int.one_mul]
      rw [sumFin_congr n _ _ (fun i _ => hneg_in i), sumFin_mul_left, Int.neg_mul, Int.one_mul]
    rw [hs, hneg1, hneg2]
    change quadForm n G u + (-bilinForm n G u Kv + -bilinForm n G Kv u) + quadForm n G Kv =
           quadForm n G u - 2 * bilinForm n G u Kv + quadForm n G Kv
    rw [← hbilin_sym]
    have h2 : -(2 * bilinForm n G u Kv) = -bilinForm n G u Kv + -bilinForm n G u Kv := by
      have t : (2 : Int) = 1 + 1 := rfl
      rw [t, Int.add_mul, Int.one_mul, Int.neg_add]
    rw [Int.sub_eq_add_neg, h2]
  have _ := hK_sym
  rw [hexpand, hbilin_vKv] at hnonneg
  have hsub : 0 ≤ quadForm n G u - (2 * bilinForm n K v v - quadForm n G Kv) := by
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg,
        ← Int.add_assoc]
    rw [Int.sub_eq_add_neg] at hnonneg
    exact hnonneg
  exact int_le_of_sub_nonneg hsub

/-- Theorem 21: Gershgorin diagonal dominance certifies `E ⪰ 0` (`G_up - G_exact ⪰ 0`). -/
theorem gershgorin_diagonal_dominance_psd (n : Nat) (E : Nat → Nat → Int)
    (hE_sym : ∀ i j, E i j = E j i)
    (hdom : ∀ i, i < n → sumFin n (fun j => if j = i then 0 else iabs (E i j)) ≤ E i i)
    (v : Nat → Int) :
    0 ≤ quadForm n E v := by
  have h2_ge : 0 ≤ 2 * quadForm n E v := by
    have hid : 2 * quadForm n E v =
        sumFin n (fun i =>
          2 * (E i i - sumFin n (fun j => if j = i then 0 else iabs (E i j))) * (v i * v i)) +
        sumFin n (fun i => sumFin n (fun j =>
          if j = i then 0
          else iabs (E i j) * (v i * v i + v j * v j) + 2 * E i j * v i * v j)) := by
      have hA : sumFin n (fun i =>
                  2 * (E i i - sumFin n (fun j => if j = i then 0 else iabs (E i j))) * (v i * v i)) =
                sumFin n (fun i => 2 * E i i * v i * v i) -
                sumFin n (fun i => sumFin n (fun j =>
                  if j = i then 0 else 2 * iabs (E i j) * (v i * v i))) := by
        rw [Int.sub_eq_add_neg]
        have hneg : -(sumFin n (fun i => sumFin n (fun j =>
                      if j = i then 0 else 2 * iabs (E i j) * (v i * v i)))) =
                    sumFin n (fun i => -(sumFin n (fun j =>
                      if j = i then 0 else 2 * iabs (E i j) * (v i * v i)))) := by
          have h1 : ∀ i, -(sumFin n (fun j => if j = i then 0 else 2 * iabs (E i j) * (v i * v i))) =
                         (-1) * sumFin n (fun j => if j = i then 0 else 2 * iabs (E i j) * (v i * v i)) := by
            intro i; rw [Int.neg_mul, Int.one_mul]
          rw [sumFin_congr n _ _ (fun i _ => h1 i), sumFin_mul_left, Int.neg_mul, Int.one_mul]
        rw [hneg, ← sumFin_add]
        apply sumFin_congr; intro i _
        rw [Int.mul_sub, Int.sub_mul, Int.sub_eq_add_neg,
            ← Int.mul_assoc (2 * E i i) (v i) (v i)]
        congr 1
        congr 1
        rw [← sumFin_mul_left, ← sumFin_mul_right]
        apply sumFin_congr; intro j _
        cases Nat.decEq j i with
        | isTrue h => rw [my_if_pos h, my_if_pos h, Int.mul_zero, Int.zero_mul]
        | isFalse h => rw [my_if_neg h, my_if_neg h]
      have hB : sumFin n (fun i => sumFin n (fun j =>
                  if j = i then 0 else iabs (E i j) * (v i * v i + v j * v j))) =
                sumFin n (fun i => sumFin n (fun j =>
                  if j = i then 0 else 2 * iabs (E i j) * (v i * v i))) := by
        have hsplit : sumFin n (fun i => sumFin n (fun j =>
                        if j = i then 0 else iabs (E i j) * (v i * v i + v j * v j))) =
                      sumFin n (fun i => sumFin n (fun j =>
                        (if j = i then 0 else iabs (E i j) * (v i * v i)) +
                        (if j = i then 0 else iabs (E i j) * (v j * v j)))) := by
          apply sumFin_congr; intro i _
          apply sumFin_congr; intro j _
          cases Nat.decEq j i with
          | isTrue h => rw [my_if_pos h, my_if_pos h, my_if_pos h, Int.add_zero]
          | isFalse h => rw [my_if_neg h, my_if_neg h, my_if_neg h, Int.mul_add]
        rw [hsplit]
        have hsum2 : sumFin n (fun i => sumFin n (fun j =>
                       (if j = i then 0 else iabs (E i j) * (v i * v i)) +
                       (if j = i then 0 else iabs (E i j) * (v j * v j)))) =
                     sumFin n (fun i => sumFin n (fun j =>
                       if j = i then 0 else iabs (E i j) * (v i * v i))) +
                     sumFin n (fun i => sumFin n (fun j =>
                       if j = i then 0 else iabs (E i j) * (v j * v j))) := by
          have h1 : ∀ i, i < n →
              sumFin n (fun j => (if j = i then 0 else iabs (E i j) * (v i * v i)) +
                                 (if j = i then 0 else iabs (E i j) * (v j * v j))) =
              sumFin n (fun j => if j = i then 0 else iabs (E i j) * (v i * v i)) +
              sumFin n (fun j => if j = i then 0 else iabs (E i j) * (v j * v j)) :=
            fun i _ => sumFin_add n _ _
          rw [sumFin_congr n _ _ h1, sumFin_add]
        rw [hsum2]
        have hswap : sumFin n (fun i => sumFin n (fun j =>
                       if j = i then 0 else iabs (E i j) * (v j * v j))) =
                     sumFin n (fun i => sumFin n (fun j =>
                       if j = i then 0 else iabs (E i j) * (v i * v i))) := by
          rw [sumFin_swap]
          apply sumFin_congr; intro i _
          apply sumFin_congr; intro j _
          cases Nat.decEq j i with
          | isTrue h => rw [my_if_pos h, my_if_pos h.symm]
          | isFalse h =>
            have h2 : i ≠ j := fun he => h he.symm
            rw [my_if_neg h, my_if_neg h2, hE_sym j i]
        rw [hswap, ← sumFin_add]
        apply sumFin_congr; intro i _
        rw [← sumFin_add]
        apply sumFin_congr; intro j _
        cases Nat.decEq j i with
        | isTrue h => rw [my_if_pos h, my_if_pos h, Int.add_zero]
        | isFalse h =>
          rw [my_if_neg h, my_if_neg h]
          have t : (2 : Int) = 1 + 1 := rfl
          rw [t, Int.add_mul, Int.one_mul, Int.add_mul]
      have hC : sumFin n (fun i => sumFin n (fun j =>
                  if j = i then 0
                  else iabs (E i j) * (v i * v i + v j * v j) + 2 * E i j * v i * v j)) =
                sumFin n (fun i => sumFin n (fun j =>
                  if j = i then 0 else iabs (E i j) * (v i * v i + v j * v j))) +
                sumFin n (fun i => sumFin n (fun j =>
                  if j = i then 0 else 2 * E i j * v i * v j)) := by
        have h1 : ∀ i, i < n →
            sumFin n (fun j => if j = i then 0 else iabs (E i j) * (v i * v i + v j * v j) + 2 * E i j * v i * v j) =
            sumFin n (fun j => if j = i then 0 else iabs (E i j) * (v i * v i + v j * v j)) +
            sumFin n (fun j => if j = i then 0 else 2 * E i j * v i * v j) := by
          intro i _
          rw [← sumFin_add]
          apply sumFin_congr; intro j _
          cases Nat.decEq j i with
          | isTrue h => rw [my_if_pos h, my_if_pos h, my_if_pos h, Int.add_zero]
          | isFalse h => rw [my_if_neg h, my_if_neg h, my_if_neg h]
        rw [sumFin_congr n _ _ h1, sumFin_add]
      rw [hA, hC, hB, int_sub_add_cancel]
      unfold quadForm
      rw [← sumFin_mul_left, ← sumFin_add]
      apply sumFin_congr; intro i hi
      rw [← sumFin_mul_left]
      have hdiag_split : ∀ m, i < m →
          sumFin m (fun j => 2 * (v i * E i j * v j)) =
          2 * E i i * v i * v i + sumFin m (fun j => if j = i then 0 else 2 * E i j * v i * v j) := by
        intro m
        induction m with
        | zero => intro h; exact absurd h (Nat.not_lt_zero i)
        | succ k ih =>
          intro hik
          simp only [sumFin]
          cases Nat.decEq k i with
          | isTrue heq =>
            subst heq
            rw [my_if_pos rfl, Int.add_zero]
            have hleft : sumFin k (fun j => 2 * (v k * E k j * v j)) =
                         sumFin k (fun j => if j = k then 0 else 2 * E k j * v k * v j) := by
              apply sumFin_congr; intro j hj
              rw [my_if_neg (Nat.ne_of_lt hj)]
              exact int_2_quad_comm (v k) (E k j) (v j)
            rw [hleft, Int.add_comm]
            congr 1
            exact int_2_quad_comm (v k) (E k k) (v k)
          | isFalse heq =>
            have hlt : i < k := by
              cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with
              | inl h => exact h
              | inr h => exact absurd h.symm heq
            rw [ih hlt, my_if_neg heq, Int.add_assoc]
            congr 2
            exact int_2_quad_comm (v i) (E i k) (v k)
      exact hdiag_split n hi
    rw [hid]
    have hpart1 : 0 ≤ sumFin n (fun i =>
        2 * (E i i - sumFin n (fun j => if j = i then 0 else iabs (E i j))) * (v i * v i)) := by
      apply sumFin_nonneg; intro i hi
      apply Int.mul_nonneg _ (int_sq_nonneg (v i))
      exact Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (int_sub_nonneg (hdom i hi))
    have hpart2 : 0 ≤ sumFin n (fun i => sumFin n (fun j =>
        if j = i then 0
        else iabs (E i j) * (v i * v i + v j * v j) + 2 * E i j * v i * v j)) := by
      apply sumFin_nonneg; intro i _
      apply sumFin_nonneg; intro j _
      split
      · exact Int.le_refl 0
      · have hcase : 0 ≤ iabs (E i j) * (v i * v i + v j * v j) + 2 * E i j * v i * v j := by
          cases Int.le_total 0 (E i j) with
          | inl hge =>
            have habs : iabs (E i j) = E i j := by
              unfold iabs
              rw [my_if_neg (fun h => Int.lt_irrefl 0 (Int.lt_of_le_of_lt hge h))]
            rw [habs]
            have hsq : E i j * ((v i + v j) * (v i + v j)) =
                       E i j * (v i * v i + v j * v j) + 2 * E i j * v i * v j := by
              have hsum : (v i + v j) * (v i + v j) =
                          (v i * v i + v j * v j) + (v i * v j + v i * v j) := by
                rw [Int.add_mul, Int.mul_add (v i), Int.mul_add (v j), Int.mul_comm (v j) (v i)]
                exact int_sq_add_reorder (v i * v i) (v i * v j) (v j * v j)
              rw [hsum, Int.mul_add (E i j) (v i * v i + v j * v j),
                  Int.mul_add (E i j) (v i * v j)]
              have t : (2 : Int) = 1 + 1 := rfl
              rw [t, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul,
                  Int.mul_assoc (E i j) (v i) (v j)]
            rw [← hsq]
            exact Int.mul_nonneg hge (int_sq_nonneg _)
          | inr hle =>
            cases Int.lt_trichotomy (E i j) 0 with
            | inl hlt =>
              have habs : iabs (E i j) = -E i j := by unfold iabs; rw [my_if_pos hlt]
              rw [habs]
              have hsq : (-E i j) * ((v i - v j) * (v i - v j)) =
                         (-E i j) * (v i * v i + v j * v j) + 2 * E i j * v i * v j := by
                have hdiff : (v i - v j) * (v i - v j) = (v i * v i + v j * v j) + (-(v i * v j) + -(v i * v j)) := by
                  rw [Int.sub_mul, Int.mul_sub (v i), Int.mul_sub (v j), Int.mul_comm (v j) (v i)]
                  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_assoc]
                  rw [← Int.add_assoc (v i * v i) (v j * v j)]
                  exact int_sq_sub_reorder (v i * v i) (-(v i * v j)) (v j * v j)
                have hneg_prod : (-E i j) * (-(v i * v j)) = E i j * (v i * v j) := by
                  rw [Int.mul_neg, Int.neg_mul, Int.neg_neg]
                rw [hdiff, Int.mul_add (-E i j) (v i * v i + v j * v j),
                    Int.mul_add (-E i j) (-(v i * v j)), hneg_prod]
                have t : (2 : Int) = 1 + 1 := rfl
                rw [t, Int.add_mul, Int.one_mul, Int.add_mul, Int.add_mul, Int.mul_assoc (E i j) (v i) (v j)]
              rw [← hsq]
              exact Int.mul_nonneg (int_neg_nonneg_of_nonpos hle) (int_sq_nonneg _)
            | inr hr =>
              cases hr with
              | inl heq =>
                rw [heq]
                have h0 : iabs 0 = 0 := by decide
                rw [h0, Int.zero_mul, Int.mul_zero, Int.zero_mul, Int.zero_mul, Int.add_zero]
                exact Int.le_refl 0
              | inr hgt => exact absurd (Int.lt_of_lt_of_le hgt hle) (Int.lt_irrefl 0)
        exact hcase
    have hs := int_add_le_add hpart1 hpart2
    rw [Int.add_zero] at hs
    exact hs
  cases Int.le_total 0 (quadForm n E v) with
  | inl h => exact h
  | inr hle =>
    cases Int.lt_trichotomy (quadForm n E v) 0 with
    | inl hlt =>
      have hneg := Int.mul_lt_mul_of_pos_left hlt (by decide : (0 : Int) < 2)
      rw [Int.mul_zero] at hneg
      exact absurd (Int.lt_of_le_of_lt h2_ge hneg) (Int.lt_irrefl 0)
    | inr hr =>
      cases hr with
      | inl heq => rw [heq]; exact Int.le_refl 0
      | inr hgt => exact Int.le_of_lt hgt

/-- Theorem 22: Weyl rank-1 deflation preserves strict positivity on the orthogonal complement `{v : u^T v = 0}`. -/
theorem weyl_rank1_deflation_bound (n : Nat) (H : Nat → Nat → Int) (c : Int) (u v : Nat → Int)
    (horth : sumFin n (fun i => u i * v i) = 0)
    (hdef : 0 < quadForm n (fun i j => H i j + c * u i * u j) v) :
    0 < quadForm n H v := by
  have hrew : quadForm n (fun i j => H i j + c * u i * u j) v =
              quadForm n H v + c * (sumFin n (fun i => u i * v i) * sumFin n (fun i => u i * v i)) := by
    unfold quadForm
    have h1 : ∀ i, i < n →
        sumFin n (fun j => v i * (H i j + c * u i * u j) * v j) =
        sumFin n (fun j => v i * H i j * v j) +
        sumFin n (fun j => (c * (u i * v i)) * (u j * v j)) := by
      intro i _
      rw [← sumFin_add]
      apply sumFin_congr; intro j _
      rw [Int.mul_add, Int.add_mul]
      congr 1
      rw [← Int.mul_assoc (v i) (c * u i) (u j), ← Int.mul_assoc (v i) c (u i),
          Int.mul_comm (v i) c, Int.mul_assoc c (v i) (u i), Int.mul_comm (v i) (u i),
          Int.mul_assoc (c * (u i * v i)) (u j) (v j)]
    rw [sumFin_congr n _ _ h1, sumFin_add]
    congr 1
    have h2 : ∀ i, i < n →
        sumFin n (fun j => (c * (u i * v i)) * (u j * v j)) =
        c * ((u i * v i) * sumFin n (fun j => u j * v j)) := by
      intro i _
      rw [sumFin_mul_left, Int.mul_assoc]
    rw [sumFin_congr n _ _ h2, sumFin_mul_left, sumFin_mul_right]
  rw [hrew, horth, Int.zero_mul, Int.mul_zero, Int.add_zero] at hdef
  exact hdef

/-- Theorem 23: Weyl rank-2 deflation preserves strict positivity on `{v : u1^T v = 0 ∧ u2^T v = 0}`. -/
theorem weyl_rank2_deflation_bound (n : Nat) (H : Nat → Nat → Int)
    (c1 c2 : Int) (u1 u2 v : Nat → Int)
    (horth1 : sumFin n (fun i => u1 i * v i) = 0)
    (horth2 : sumFin n (fun i => u2 i * v i) = 0)
    (hdef : 0 < quadForm n (fun i j => (H i j + c1 * u1 i * u1 j) + c2 * u2 i * u2 j) v) :
    0 < quadForm n H v := by
  have h1 := weyl_rank1_deflation_bound n (fun i j => H i j + c1 * u1 i * u1 j) c2 u2 v horth2 hdef
  exact weyl_rank1_deflation_bound n H c1 u1 v horth1 h1

/-- Theorem 24: Weyl-algebra dual certificate soundness (`H - E_lb = PSD + [H,S] + A C + D`). -/
theorem weyl_algebra_dual_soundness
    (omega_H E_lb omega_M omega_K omega_HS omega_AC omega_D omega_Ddag : Int)
    (hM : 0 ≤ omega_M) (hK : 0 ≤ omega_K)
    (hHS : omega_HS = 0) (hAC : omega_AC = 0)
    (hD_sym : omega_D = omega_Ddag)
    (hD_zero : omega_D + omega_Ddag = 0)
    (hid : omega_H - E_lb = omega_M + omega_K + omega_HS + omega_AC + omega_D) :
    E_lb ≤ omega_H := by
  have hD0 : omega_D = 0 := by
    rw [← hD_sym] at hD_zero
    cases Int.lt_trichotomy omega_D 0 with
    | inl hlt =>
      have hneg := int_add_lt_add_of_lt_of_le hlt (Int.le_of_lt hlt)
      rw [Int.add_zero, hD_zero] at hneg
      exact absurd hneg (Int.lt_irrefl 0)
    | inr hr =>
      cases hr with
      | inl heq => exact heq
      | inr hgt =>
        have hpos := int_add_lt_add_of_lt_of_le hgt (Int.le_of_lt hgt)
        rw [Int.add_zero, hD_zero] at hpos
        exact absurd hpos (Int.lt_irrefl 0)
  rw [hHS, hAC, hD0, Int.add_zero, Int.add_zero, Int.add_zero] at hid
  have hnn : 0 ≤ omega_H - E_lb := by
    rw [hid]
    have hs := int_add_le_add hM hK
    rw [Int.add_zero] at hs
    exact hs
  exact int_le_of_sub_nonneg hnn

/-- Theorem 25: Exact symmetrized KMS contraction identity for symmetric PSD witnesses `Y_{ij} = Y_{ji}`. -/
theorem symmetrized_kms_contraction_identity (n : Nat) (Y K : Nat → Nat → Int)
    (hY_sym : ∀ i j, Y i j = Y j i) :
    sumFin n (fun i => sumFin n (fun j => Y i j * (K i j + K j i))) =
    2 * sumFin n (fun i => sumFin n (fun j => Y i j * K i j)) := by
  have hsplit : sumFin n (fun i => sumFin n (fun j => Y i j * (K i j + K j i))) =
                sumFin n (fun i => sumFin n (fun j => Y i j * K i j)) +
                sumFin n (fun i => sumFin n (fun j => Y i j * K j i)) := by
    have h1 : ∀ i, i < n →
        sumFin n (fun j => Y i j * (K i j + K j i)) =
        sumFin n (fun j => Y i j * K i j) + sumFin n (fun j => Y i j * K j i) := by
      intro i _
      rw [← sumFin_add]
      apply sumFin_congr; intro j _
      rw [Int.mul_add]
    rw [sumFin_congr n _ _ h1, sumFin_add]
  have hswap : sumFin n (fun i => sumFin n (fun j => Y i j * K j i)) =
               sumFin n (fun i => sumFin n (fun j => Y i j * K i j)) := by
    rw [sumFin_swap]
    apply sumFin_congr; intro i _
    apply sumFin_congr; intro j _
    rw [hY_sym j i]
  rw [hsplit, hswap]
  have t : (2 : Int) = 1 + 1 := rfl
  rw [t, Int.add_mul, Int.one_mul]

end MassGapTunnelingCerts
