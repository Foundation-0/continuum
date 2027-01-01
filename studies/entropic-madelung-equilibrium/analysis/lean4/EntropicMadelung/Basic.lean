/-!
# Finite sums and ring lemmas

Imports nothing beyond `Init`. The algebra classes are those of `Lean.Grind`, which ship with the
toolchain. The proofs in this file avoid `grind`, so that the identities built on them need no axiom.
-/

namespace EntropicMadelung

open Lean.Grind

section Semiring

variable {R : Type} [Semiring R]

theorem zero_add (a : R) : 0 + a = a := by
  rw [Semiring.add_comm, Semiring.add_zero]

theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← Semiring.add_assoc, Semiring.add_comm a b, Semiring.add_assoc]

theorem add_add_add_comm (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Semiring.add_assoc, add_left_comm b c d, ← Semiring.add_assoc]

/-- The first index. The numeral `0 : Fin (n + 1)` would bring in `propext`. -/
abbrev first {n : Nat} : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩

/-- Sum over `Fin n`. -/
def sum : {n : Nat} → (Fin n → R) → R
  | 0, _ => 0
  | _ + 1, f => f first + sum fun i => f i.succ

/-- `f 0 + ... + f (n - 1)`. -/
def sumTo (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- The indicator of a decidable proposition. -/
def ind (p : Prop) [Decidable p] : R := if p then 1 else 0

theorem ind_true {p : Prop} [Decidable p] (h : p) : (ind p : R) = 1 := ite_eq_left h

theorem ind_false {p : Prop} [Decidable p] (h : ¬ p) : (ind p : R) = 0 := ite_eq_right h

theorem sum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) : sum f = sum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show f first + sum _ = g first + sum _
    rw [h first, ih fun i => h i.succ]

theorem sum_zero (n : Nat) : sum (fun _ : Fin n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (0 : R) + sum (fun _ : Fin n => (0 : R)) = 0
    rw [ih, Semiring.add_zero]

theorem sum_add {n : Nat} (f g : Fin n → R) : sum (fun i => f i + g i) = sum f + sum g := by
  induction n with
  | zero => exact (Semiring.add_zero 0).symm
  | succ n ih =>
    show (f first + g first) + sum (fun i : Fin n => f i.succ + g i.succ) = (f first + sum _) + (g first + sum _)
    rw [ih fun i => f i.succ, add_add_add_comm]

theorem mul_sum {n : Nat} (a : R) (f : Fin n → R) : a * sum f = sum fun i => a * f i := by
  induction n with
  | zero => exact Semiring.mul_zero a
  | succ n ih =>
    show a * (f first + sum _) = a * f first + sum _
    rw [Semiring.left_distrib, ih]

theorem sum_mul {n : Nat} (f : Fin n → R) (a : R) : sum f * a = sum fun i => f i * a := by
  induction n with
  | zero => exact Semiring.zero_mul a
  | succ n ih =>
    show (f first + sum _) * a = f first * a + sum _
    rw [Semiring.right_distrib, ih]

theorem sum_swap {m n : Nat} (f : Fin m → Fin n → R) :
    (sum fun i => sum fun j => f i j) = sum fun j => sum fun i => f i j := by
  induction m with
  | zero => exact (sum_zero n).symm
  | succ m ih =>
    show (sum fun j => f first j) + (sum fun i : Fin m => sum fun j => f i.succ j) =
      sum fun j => f first j + sum fun i : Fin m => f i.succ j
    rw [ih fun i => f i.succ, sum_add]

/-- Summing against the indicator of one point picks out the value there. -/
theorem sum_ind_mul {n : Nat} (k : Fin n) (f : Fin n → R) :
    (sum fun i => ind (i.1 = k.1) * f i) = f k := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    show ind ((0 : Nat) = k.1) * f first + sum (fun i : Fin n => ind (i.1 + 1 = k.1) * f i.succ) = f k
    match k with
    | ⟨0, h⟩ =>
      have h0 : ∀ i : Fin n, (ind (i.1 + 1 = 0) : R) * f i.succ = 0 := fun i => by
        rw [ind_false fun e => Nat.noConfusion e, Semiring.zero_mul]
      show ind ((0 : Nat) = 0) * f first + sum (fun i : Fin n => ind (i.1 + 1 = 0) * f i.succ) = _
      rw [sum_congr h0, sum_zero, Semiring.add_zero, ind_true rfl, Semiring.one_mul]
    | ⟨k + 1, h⟩ =>
      have hk : k < n := Nat.lt_of_succ_lt_succ h
      have h1 : ∀ i : Fin n, (ind (i.1 + 1 = k + 1) : R) * f i.succ = ind (i.1 = k) * f i.succ :=
        fun i => by
          by_cases e : i.1 = k
          · rw [ind_true e, ind_true (congrArg Nat.succ e)]
          · rw [ind_false e, ind_false fun e' => e (Nat.succ.inj e')]
      show ind ((0 : Nat) = k + 1) * f first + sum (fun i : Fin n => ind (i.1 + 1 = k + 1) * f i.succ) = _
      rw [sum_congr h1, ih ⟨k, hk⟩ fun i => f i.succ, ind_false fun e => Nat.noConfusion e,
        Semiring.zero_mul, zero_add]
      rfl

/-- `t + 1 - s = (t - s) + 1`. The library version uses `propext`. -/
theorem succ_sub_of_le {s t : Nat} (h : s ≤ t) : t + 1 - s = (t - s) + 1 := by
  induction s generalizing t with
  | zero => rfl
  | succ s ih =>
    match t with
    | 0 => exact absurd h (Nat.not_succ_le_zero s)
    | t + 1 => rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, ih (Nat.le_of_succ_le_succ h)]

theorem sumTo_congr {f g : Nat → R} (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumTo f n = sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show sumTo f n + f n = sumTo g n + g n
    rw [ih fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem mul_sumTo (a : R) (f : Nat → R) (n : Nat) : a * sumTo f n = sumTo (fun i => a * f i) n := by
  induction n with
  | zero => exact Semiring.mul_zero a
  | succ n ih =>
    show a * (sumTo f n + f n) = sumTo _ n + a * f n
    rw [Semiring.left_distrib, ih]

theorem sumTo_mul (f : Nat → R) (a : R) (n : Nat) : sumTo f n * a = sumTo (fun i => f i * a) n := by
  induction n with
  | zero => exact Semiring.zero_mul a
  | succ n ih =>
    show (sumTo f n + f n) * a = sumTo _ n + f n * a
    rw [Semiring.right_distrib, ih]

/-- The sum over `Fin n` is the sum of the first `n` values. -/
theorem sum_eq_sumTo (n : Nat) (f : Nat → R) : (sum fun i : Fin n => f i.1) = sumTo f n := by
  have shift : ∀ (n : Nat) (f : Nat → R), f 0 + sumTo (fun i => f (i + 1)) n = sumTo f (n + 1) := by
    intro n f
    induction n with
    | zero => exact Semiring.add_comm _ _
    | succ n ih =>
      show f 0 + (sumTo (fun i => f (i + 1)) n + f (n + 1)) = sumTo f (n + 1) + f (n + 1)
      rw [← Semiring.add_assoc, ih]
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    show f 0 + (sum fun i : Fin n => f (i.1 + 1)) = _
    rw [ih fun i => f (i + 1), shift]

theorem pow_succ_left (a : R) (n : Nat) : a ^ (n + 1) = a * a ^ n := by
  induction n with
  | zero => rw [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul, Semiring.mul_one]
  | succ n ih => rw [Semiring.pow_succ, ih, Semiring.mul_assoc, ← Semiring.pow_succ, ih]

end Semiring

section Ring

variable {R : Type} [Ring R]

theorem add_neg_self (a : R) : a + -a = 0 := by
  rw [Semiring.add_comm, Ring.neg_add_cancel]

theorem sub_self (a : R) : a - a = 0 := by rw [Ring.sub_eq_add_neg, add_neg_self]

theorem sub_add_cancel (a b : R) : a - b + b = a := by
  rw [Ring.sub_eq_add_neg, Semiring.add_assoc, Ring.neg_add_cancel, Semiring.add_zero]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  rw [← zero_add b, ← Ring.neg_add_cancel a, Semiring.add_assoc, h, ← Semiring.add_assoc,
    Ring.neg_add_cancel, zero_add]

theorem add_right_cancel {a b c : R} (h : b + a = c + a) : b = c := by
  rw [Semiring.add_comm b, Semiring.add_comm c] at h
  exact add_left_cancel h

/-- `x = a - b` as soon as `x + b = a`. -/
theorem eq_sub_of_add {x a b : R} (h : x + b = a) : x = a - b :=
  add_right_cancel (h.trans (sub_add_cancel a b).symm)

theorem eq_neg_of_add {a b : R} (h : a + b = 0) : a = -b :=
  add_right_cancel (h.trans (Ring.neg_add_cancel b).symm)

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  refine (eq_neg_of_add ?_).symm
  rw [add_add_add_comm, Ring.neg_add_cancel, Ring.neg_add_cancel, Semiring.add_zero]

theorem neg_zero : -(0 : R) = 0 := (eq_neg_of_add (Semiring.add_zero 0)).symm

theorem neg_neg (a : R) : - -a = a := (eq_neg_of_add (add_neg_self a)).symm

theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  refine eq_neg_of_add ?_
  rw [← Semiring.right_distrib, Ring.neg_add_cancel, Semiring.zero_mul]

theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  refine eq_neg_of_add ?_
  rw [← Semiring.left_distrib, Ring.neg_add_cancel, Semiring.mul_zero]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [Ring.sub_eq_add_neg, Semiring.left_distrib, mul_neg, ← Ring.sub_eq_add_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [Ring.sub_eq_add_neg, Semiring.right_distrib, neg_mul, ← Ring.sub_eq_add_neg]

/-- `a - c = (a - b) + (b - c)`. -/
theorem sub_split (a b c : R) : a - c = (a - b) + (b - c) := by
  refine (eq_sub_of_add ?_).symm
  rw [Semiring.add_assoc, sub_add_cancel, sub_add_cancel]

theorem sum_neg {n : Nat} (f : Fin n → R) : sum (fun i => -f i) = -sum f := by
  refine eq_neg_of_add ?_
  rw [← sum_add, sum_congr fun i => Ring.neg_add_cancel (f i), sum_zero]

theorem sum_sub {n : Nat} (f g : Fin n → R) : sum (fun i => f i - g i) = sum f - sum g := by
  rw [sum_congr fun i => Ring.sub_eq_add_neg (f i) (g i), sum_add, sum_neg, ← Ring.sub_eq_add_neg]

end Ring

section CommRing

variable {R : Type} [CommRing R]

theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← Semiring.mul_assoc, CommSemiring.mul_comm a b, Semiring.mul_assoc]

theorem mul_mul_mul_comm (a b c d : R) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Semiring.mul_assoc, mul_left_comm b c d, ← Semiring.mul_assoc]

end CommRing

/-- Sorts a product of commuting factors on both sides. Unlike a bare `simp`, it adds no axiom. -/
macro "ac_mul" : tactic => `(tactic|
  ((conv => lhs; simp only [Semiring.mul_assoc, CommSemiring.mul_comm, mul_left_comm]);
   first | done | (conv => rhs; simp only [Semiring.mul_assoc, CommSemiring.mul_comm, mul_left_comm])))

section Field

variable {K : Type} [Field K]

theorem mul_div_cancel_left {m : K} (h : m ≠ 0) (a : K) : m * a / m = a := by
  rw [Field.div_eq_mul_inv, CommSemiring.mul_comm m a, Semiring.mul_assoc, Field.mul_inv_cancel h,
    Semiring.mul_one]

theorem mul_left_cancel {m a b : K} (h : m ≠ 0) (e : m * a = m * b) : a = b := by
  rw [← mul_div_cancel_left h a, e, mul_div_cancel_left h]

end Field

end EntropicMadelung
