/-
SPDX-License-Identifier: Apache-2.0
ISPPureInit/RatQ.lean

Compact Pure-Init Lean 4.36.0 constructive ordered rational field (`RatQ`),
finite sums (`finSum`), exact finite-dimensional vector and matrix algebra
(`Vec`, `Mat`), inner product, transpose adjointness, matrix powers, and
polynomial evaluation `p(T)`.

Zero Mathlib, zero external packages, zero Float, zero Classical.choice,
zero sorryAx, zero native_decide. Axioms <= {propext, Quot.sound}.
-/

namespace ISPPureInit

structure PreRat where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace PreRat

def eqv (a b : PreRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem den_int_pos (a : PreRat) : (0 : Int) < (a.den : Int) := by
  have h := a.den_pos
  omega

theorem den_int_ne_zero (a : PreRat) : (a.den : Int) ≠ 0 := by
  have h := a.den_pos
  omega

theorem int_mul_right_cancel {x y z : Int} (hz : z ≠ 0) (h : x * z = y * z) : x = y := by
  have hsub : (x - y) * z = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp hsub with hxy | hz0
  · omega
  · exact absurd hz0 hz

theorem int_le_of_mul_pos_right {x y z : Int} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  have hsub : 0 ≤ (y - x) * z := by
    rw [Int.sub_mul]
    omega
  have hnonneg : 0 ≤ y - x := by
    by_cases hlt : y - x < 0
    · have hneg := Int.mul_neg_of_neg_of_pos hlt hz
      omega
    · omega
  omega

theorem int_lt_of_mul_pos_right {x y z : Int} (hz : 0 < z) (h : x * z < y * z) : x < y := by
  have hsub : 0 < (y - x) * z := by
    rw [Int.sub_mul]
    omega
  have hpos : 0 < y - x := by
    by_cases hle : y - x ≤ 0
    · have hnp := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0 : Int) ≤ z)
      omega
    · omega
  omega

theorem int_mul_le_mul_right {x y z : Int} (h : x ≤ y) (hz : 0 < z) : x * z ≤ y * z := by
  have hdiff : 0 ≤ y - x := by omega
  have hprod : 0 ≤ (y - x) * z := Int.mul_nonneg hdiff (by omega)
  rw [Int.sub_mul] at hprod
  omega

theorem int_mul_lt_mul_right {x y z : Int} (h : x < y) (hz : 0 < z) : x * z < y * z := by
  have hdiff : 0 < y - x := by omega
  have hprod : 0 < (y - x) * z := Int.mul_pos hdiff hz
  rw [Int.sub_mul] at hprod
  omega

theorem eqv_refl (a : PreRat) : eqv a a := rfl

theorem eqv_symm {a b : PreRat} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : PreRat} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at hab hbc ⊢
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact int_mul_right_cancel b.den_int_ne_zero h1

def ofInt (n : Int) : PreRat := ⟨n, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : PreRat := ofInt (n : Int)
def zero : PreRat := ofNat 0
def one : PreRat := ofNat 1

def add (a b : PreRat) : PreRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : PreRat) : PreRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : PreRat) : PreRat := add a (neg b)

def mul (a b : PreRat) : PreRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def inv (a : PreRat) : PreRat :=
  if h : a.num = 0 then zero
  else if a.num > 0 then ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩

def le (a b : PreRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : PreRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance instDecidableEqv (a b : PreRat) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance instDecidableLe (a b : PreRat) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance instDecidableLt (a b : PreRat) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def beq (a b : PreRat) : Bool := decide (eqv a b)
def ble (a b : PreRat) : Bool := decide (le a b)
def blt (a b : PreRat) : Bool := decide (lt a b)

theorem add_resp {a₁ a₂ b₁ b₂ : PreRat} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (add a₁ b₁) (add a₂ b₂) := by
  unfold eqv at ha hb ⊢
  unfold add
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (b₁.den : Int), ← Int.mul_assoc]
      _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
      _ = a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
          rw [Int.mul_comm (b₁.den : Int) (b₂.den : Int), Int.mul_assoc,
            Int.mul_left_comm (a₁.den : Int) (b₂.den : Int), ← Int.mul_assoc]
  have h2 : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by
          rw [Int.mul_comm (a₂.den : Int) (b₂.den : Int), Int.mul_assoc,
            Int.mul_left_comm (a₁.den : Int) (b₂.den : Int), ← Int.mul_assoc]
      _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
      _ = b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
          rw [Int.mul_comm (a₁.den : Int) (a₂.den : Int), Int.mul_assoc,
            Int.mul_left_comm (b₁.den : Int) (a₂.den : Int), ← Int.mul_assoc,
            Int.mul_comm (b₁.den : Int) (a₁.den : Int)]
  rw [h1, h2]

theorem neg_resp {a₁ a₂ : PreRat} (ha : eqv a₁ a₂) : eqv (neg a₁) (neg a₂) := by
  unfold eqv at ha ⊢
  unfold neg
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem mul_resp {a₁ a₂ b₁ b₂ : PreRat} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (mul a₁ b₁) (mul a₂ b₂) := by
  unfold eqv at ha hb ⊢
  unfold mul
  rw [Int.natCast_mul, Int.natCast_mul]
  calc a₁.num * b₁.num * ((a₂.den : Int) * (b₂.den : Int))
      = (a₁.num * (a₂.den : Int)) * (b₁.num * (b₂.den : Int)) := by
        rw [Int.mul_assoc, Int.mul_left_comm b₁.num, ← Int.mul_assoc]
    _ = (a₂.num * (a₁.den : Int)) * (b₂.num * (b₁.den : Int)) := by rw [ha, hb]
    _ = a₂.num * b₂.num * ((a₁.den : Int) * (b₁.den : Int)) := by
        rw [Int.mul_assoc, Int.mul_left_comm (a₁.den : Int) b₂.num, ← Int.mul_assoc]

theorem inv_resp {a₁ a₂ : PreRat} (ha : eqv a₁ a₂) : eqv (inv a₁) (inv a₂) := by
  unfold eqv at ha
  unfold inv
  by_cases h1 : a₁.num = 0
  · have h2z : a₂.num * (a₁.den : Int) = 0 := by
      rw [← ha, h1, Int.zero_mul]
    have h2 : a₂.num = 0 := by
      rcases Int.mul_eq_zero.mp h2z with hz | hd
      · exact hz
      · exact absurd hd a₁.den_int_ne_zero
    rw [dite_eq_left h1, dite_eq_left h2]
    exact eqv_refl zero
  · have h2 : a₂.num ≠ 0 := by
      intro hz
      have h1z : a₁.num * (a₂.den : Int) = 0 := by
        rw [ha, hz, Int.zero_mul]
      rcases Int.mul_eq_zero.mp h1z with h1' | hd
      · exact h1 h1'
      · exact absurd hd a₂.den_int_ne_zero
    rw [dite_eq_right h1, dite_eq_right h2]
    by_cases hp1 : a₁.num > 0
    · have hp2 : a₂.num > 0 := by
        have hpos : 0 < a₂.num * (a₁.den : Int) := by
          rw [← ha]
          exact Int.mul_pos hp1 a₂.den_int_pos
        have h0 : (0 : Int) * (a₁.den : Int) < a₂.num * (a₁.den : Int) := by
          rw [Int.zero_mul]
          exact hpos
        exact int_lt_of_mul_pos_right a₁.den_int_pos h0
      rw [ite_eq_left hp1, ite_eq_left hp2]
      unfold eqv
      have ha1 : (a₁.num.natAbs : Int) = a₁.num := by omega
      have ha2 : (a₂.num.natAbs : Int) = a₂.num := by omega
      rw [ha1, ha2, Int.mul_comm (a₁.den : Int) a₂.num, Int.mul_comm (a₂.den : Int) a₁.num]
      exact ha.symm
    · have hn1 : a₁.num < 0 := by omega
      have hn2 : ¬ a₂.num > 0 := by
        intro hp2
        have hpos : 0 < a₁.num * (a₂.den : Int) := by
          rw [ha]
          exact Int.mul_pos hp2 a₁.den_int_pos
        have hneg : a₁.num * (a₂.den : Int) < 0 :=
          Int.mul_neg_of_neg_of_pos hn1 a₂.den_int_pos
        omega
      rw [ite_eq_right hp1, ite_eq_right hn2]
      unfold eqv
      have ha1 : (a₁.num.natAbs : Int) = -a₁.num := by omega
      have ha2 : (a₂.num.natAbs : Int) = -a₂.num := by omega
      rw [ha1, ha2, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [Int.mul_comm (a₁.den : Int) a₂.num, Int.mul_comm (a₂.den : Int) a₁.num]
      exact ha.symm

theorem le_resp_imp {a₁ a₂ b₁ b₂ : PreRat} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) (h : le a₁ b₁) :
    le a₂ b₂ := by
  unfold eqv at ha hb
  unfold le at h ⊢
  have hpos : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) :=
    Int.mul_pos a₁.den_int_pos b₁.den_int_pos
  have hpos2 : (0 : Int) < (a₂.den : Int) * (b₂.den : Int) :=
    Int.mul_pos a₂.den_int_pos b₂.den_int_pos
  have hm := int_mul_le_mul_right h hpos2
  have hl : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (b₁.den : Int), ← Int.mul_assoc]
      _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
      _ = a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
          rw [Int.mul_comm (b₁.den : Int) (b₂.den : Int), Int.mul_assoc,
            Int.mul_left_comm (a₁.den : Int) (b₂.den : Int), ← Int.mul_assoc]
  have hr : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by
          rw [Int.mul_comm (a₂.den : Int) (b₂.den : Int), Int.mul_assoc,
            Int.mul_left_comm (a₁.den : Int) (b₂.den : Int), ← Int.mul_assoc]
      _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
      _ = b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
          rw [Int.mul_comm (a₁.den : Int) (a₂.den : Int), Int.mul_assoc,
            Int.mul_left_comm (b₁.den : Int) (a₂.den : Int), ← Int.mul_assoc,
            Int.mul_comm (b₁.den : Int) (a₁.den : Int)]
  rw [hl, hr] at hm
  exact int_le_of_mul_pos_right hpos hm

theorem lt_resp_imp {a₁ a₂ b₁ b₂ : PreRat} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) (h : lt a₁ b₁) :
    lt a₂ b₂ := by
  unfold eqv at ha hb
  unfold lt at h ⊢
  have hpos : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) :=
    Int.mul_pos a₁.den_int_pos b₁.den_int_pos
  have hpos2 : (0 : Int) < (a₂.den : Int) * (b₂.den : Int) :=
    Int.mul_pos a₂.den_int_pos b₂.den_int_pos
  have hm := int_mul_lt_mul_right h hpos2
  have hl : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (b₁.den : Int), ← Int.mul_assoc]
      _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
      _ = a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
          rw [Int.mul_comm (b₁.den : Int) (b₂.den : Int), Int.mul_assoc,
            Int.mul_left_comm (a₁.den : Int) (b₂.den : Int), ← Int.mul_assoc]
  have hr : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by
          rw [Int.mul_comm (a₂.den : Int) (b₂.den : Int), Int.mul_assoc,
            Int.mul_left_comm (a₁.den : Int) (b₂.den : Int), ← Int.mul_assoc]
      _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
      _ = b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
          rw [Int.mul_comm (a₁.den : Int) (a₂.den : Int), Int.mul_assoc,
            Int.mul_left_comm (b₁.den : Int) (a₂.den : Int), ← Int.mul_assoc,
            Int.mul_comm (b₁.den : Int) (a₁.den : Int)]
  rw [hl, hr] at hm
  exact int_lt_of_mul_pos_right hpos hm

theorem beq_resp {a₁ a₂ b₁ b₂ : PreRat} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    beq a₁ b₁ = beq a₂ b₂ := by
  unfold beq
  by_cases h1 : eqv a₁ b₁
  · have h2 : eqv a₂ b₂ := eqv_trans (eqv_symm ha) (eqv_trans h1 hb)
    rw [decide_eq_true h1, decide_eq_true h2]
  · have h2 : ¬ eqv a₂ b₂ := fun hc => h1 (eqv_trans ha (eqv_trans hc (eqv_symm hb)))
    rw [decide_eq_false h1, decide_eq_false h2]

theorem ble_resp {a₁ a₂ b₁ b₂ : PreRat} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    ble a₁ b₁ = ble a₂ b₂ := by
  unfold ble
  by_cases h1 : le a₁ b₁
  · have h2 : le a₂ b₂ := le_resp_imp ha hb h1
    rw [decide_eq_true h1, decide_eq_true h2]
  · have h2 : ¬ le a₂ b₂ := fun hc => h1 (le_resp_imp (eqv_symm ha) (eqv_symm hb) hc)
    rw [decide_eq_false h1, decide_eq_false h2]

theorem blt_resp {a₁ a₂ b₁ b₂ : PreRat} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    blt a₁ b₁ = blt a₂ b₂ := by
  unfold blt
  by_cases h1 : lt a₁ b₁
  · have h2 : lt a₂ b₂ := lt_resp_imp ha hb h1
    rw [decide_eq_true h1, decide_eq_true h2]
  · have h2 : ¬ lt a₂ b₂ := fun hc => h1 (lt_resp_imp (eqv_symm ha) (eqv_symm hb) hc)
    rw [decide_eq_false h1, decide_eq_false h2]

end PreRat

def RatQ : Type := Quot PreRat.eqv

namespace RatQ

def mk (a : PreRat) : RatQ := Quot.mk PreRat.eqv a
def ofInt (n : Int) : RatQ := mk (PreRat.ofInt n)
def ofNat (n : Nat) : RatQ := mk (PreRat.ofNat n)
def mkFrac (num : Int) (den : Nat) (h : 0 < den) : RatQ := mk ⟨num, den, h⟩
def zero : RatQ := ofNat 0
def one : RatQ := ofNat 1
def two : RatQ := ofNat 2
def half : RatQ := mkFrac 1 2 (by decide)

theorem sound {a b : PreRat} (h : PreRat.eqv a b) : mk a = mk b :=
  Quot.sound h

theorem indOn {P : RatQ → Prop} (q : RatQ) (h : ∀ a : PreRat, P (mk a)) : P q :=
  Quot.ind h q

theorem indOn2 {P : RatQ → RatQ → Prop} (x y : RatQ)
    (h : ∀ a b : PreRat, P (mk a) (mk b)) : P x y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b => exact h a b

theorem indOn3 {P : RatQ → RatQ → RatQ → Prop} (x y z : RatQ)
    (h : ∀ a b c : PreRat, P (mk a) (mk b) (mk c)) : P x y z := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c => exact h a b c

def lift2 {α : Sort u} (f : PreRat → PreRat → α)
    (h : ∀ a₁ a₂ b₁ b₂, PreRat.eqv a₁ a₂ → PreRat.eqv b₁ b₂ → f a₁ b₁ = f a₂ b₂) :
    RatQ → RatQ → α :=
  Quot.lift
    (fun a => Quot.lift (f a) (fun b₁ b₂ hb => h a a b₁ b₂ (PreRat.eqv_refl a) hb))
    (fun a₁ a₂ ha => funext (fun q =>
      @Quot.ind PreRat PreRat.eqv
        (fun q => Quot.lift (f a₁) (fun b₁ b₂ hb => h a₁ a₁ b₁ b₂ (PreRat.eqv_refl a₁) hb) q =
          Quot.lift (f a₂) (fun b₁ b₂ hb => h a₂ a₂ b₁ b₂ (PreRat.eqv_refl a₂) hb) q)
        (fun b => h a₁ a₂ b b ha (PreRat.eqv_refl b)) q))

def beq : RatQ → RatQ → Bool :=
  lift2 PreRat.beq (fun _ _ _ _ ha hb => PreRat.beq_resp ha hb)

def ble : RatQ → RatQ → Bool :=
  lift2 PreRat.ble (fun _ _ _ _ ha hb => PreRat.ble_resp ha hb)

def blt : RatQ → RatQ → Bool :=
  lift2 PreRat.blt (fun _ _ _ _ ha hb => PreRat.blt_resp ha hb)

theorem mk_eq_mk_iff {a b : PreRat} : mk a = mk b ↔ PreRat.eqv a b := by
  constructor
  · intro h
    have hb : PreRat.beq a b = true := by
      have hq : beq (mk a) (mk b) = true := by
        rw [h]
        exact decide_eq_true (PreRat.eqv_refl b)
      exact hq
    exact of_decide_eq_true hb
  · exact sound

theorem beq_eq_true_iff (x y : RatQ) : beq x y = true ↔ x = y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      constructor
      · intro h
        exact sound (of_decide_eq_true h)
      · intro h
        exact decide_eq_true (mk_eq_mk_iff.mp h)

def add : RatQ → RatQ → RatQ :=
  lift2 (fun a b => mk (PreRat.add a b)) (fun _ _ _ _ ha hb => sound (PreRat.add_resp ha hb))

def neg : RatQ → RatQ :=
  Quot.lift (fun a => mk (PreRat.neg a)) (fun _ _ ha => sound (PreRat.neg_resp ha))

def sub (x y : RatQ) : RatQ := add x (neg y)

def mul : RatQ → RatQ → RatQ :=
  lift2 (fun a b => mk (PreRat.mul a b)) (fun _ _ _ _ ha hb => sound (PreRat.mul_resp ha hb))

def inv : RatQ → RatQ :=
  Quot.lift (fun a => mk (PreRat.inv a)) (fun _ _ ha => sound (PreRat.inv_resp ha))

def div (x y : RatQ) : RatQ := mul x (inv y)

def pow (x : RatQ) : Nat → RatQ
  | 0 => one
  | n + 1 => mul x (pow x n)

def le (x y : RatQ) : Prop := ble x y = true
def lt (x y : RatQ) : Prop := blt x y = true

instance instAdd : Add RatQ where add := RatQ.add
instance instNeg : Neg RatQ where neg := RatQ.neg
instance instSub : Sub RatQ where sub := RatQ.sub
instance instMul : Mul RatQ where mul := RatQ.mul
instance instDiv : Div RatQ where div := RatQ.div
instance instHPowNat : HPow RatQ Nat RatQ where hPow := RatQ.pow
instance instOfNat (n : Nat) : OfNat RatQ n where ofNat := RatQ.ofNat n
instance instLE : LE RatQ where le := RatQ.le
instance instLT : LT RatQ where lt := RatQ.lt

instance instDecidableEq : DecidableEq RatQ := fun x y =>
  if h : beq x y = true then isTrue ((beq_eq_true_iff x y).mp h)
  else isFalse (fun hxy => h ((beq_eq_true_iff x y).mpr hxy))

instance instDecidableLE (x y : RatQ) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (ble x y = true))

instance instDecidableLT (x y : RatQ) : Decidable (x < y) :=
  inferInstanceAs (Decidable (blt x y = true))

theorem le_mk_iff (a b : PreRat) : mk a ≤ mk b ↔ PreRat.le a b := by
  change PreRat.ble a b = true ↔ PreRat.le a b
  unfold PreRat.ble
  exact Iff.of_eq (@decide_eq_true_eq (PreRat.le a b) _)

theorem lt_mk_iff (a b : PreRat) : mk a < mk b ↔ PreRat.lt a b := by
  change PreRat.blt a b = true ↔ PreRat.lt a b
  unfold PreRat.blt
  exact Iff.of_eq (@decide_eq_true_eq (PreRat.lt a b) _)

theorem add_comm (x y : RatQ) : x + y = y + x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      refine sound ?_
      unfold PreRat.eqv PreRat.add
      rw [Int.natCast_mul, Int.natCast_mul, Int.add_comm, Int.mul_comm (a.den : Int) (b.den : Int)]

theorem add_assoc (x y z : RatQ) : (x + y) + z = x + (y + z) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        refine sound ?_
        change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
            c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
          (a.num * ((b.den * c.den : Nat) : Int) +
            (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
            (((a.den * b.den) * c.den : Nat) : Int)
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
          Int.natCast_mul]
        rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
        have h1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
          rw [Int.mul_assoc a.num, Int.mul_assoc (a.den : Int)]
        have h2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
          rw [Int.mul_right_comm b.num (a.den : Int) (c.den : Int), Int.mul_assoc (a.den : Int)]
        have h3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
          rw [← Int.mul_assoc c.num, Int.mul_right_comm c.num (a.den : Int) (b.den : Int),
            Int.mul_assoc (a.den : Int)]
        rw [Int.add_assoc, h1, h2, h3]

theorem add_left_comm (x y z : RatQ) : x + (y + z) = y + (x + z) := by
  rw [← add_assoc, add_comm x y, add_assoc]

theorem add_right_comm (x y z : RatQ) : (x + y) + z = (x + z) + y := by
  rw [add_assoc, add_comm y z, ← add_assoc]

theorem zero_add (x : RatQ) : 0 + x = x := by
  induction x using Quot.ind with
  | _ a =>
    refine sound ?_
    change ((0 : Int) * (a.den : Int) + a.num * ((1 : Nat) : Int)) * (a.den : Int) =
      a.num * ((1 * a.den : Nat) : Int)
    rw [Int.zero_mul, Int.zero_add, Int.natCast_mul]
    change a.num * 1 * (a.den : Int) = a.num * (1 * (a.den : Int))
    rw [Int.mul_one, Int.one_mul]

theorem add_zero (x : RatQ) : x + 0 = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : RatQ) : x + (-x) = 0 := by
  induction x using Quot.ind with
  | _ a =>
    refine sound ?_
    change (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * ((1 : Nat) : Int) =
      (0 : Int) * ((a.den * a.den : Nat) : Int)
    rw [Int.neg_mul, Int.zero_mul]
    omega

theorem neg_add_cancel (x : RatQ) : (-x) + x = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (x y : RatQ) : x - y = x + (-y) := rfl

theorem sub_self (x : RatQ) : x - x = 0 := add_neg_cancel x

theorem neg_zero : -(0 : RatQ) = 0 := by
  refine sound ?_
  unfold PreRat.eqv PreRat.neg PreRat.ofNat PreRat.ofInt
  decide

theorem sub_zero (x : RatQ) : x - 0 = x := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (x : RatQ) : 0 - x = -x := by
  rw [sub_eq_add_neg, zero_add]

theorem neg_neg (x : RatQ) : -(-x) = x := by
  induction x using Quot.ind with
  | _ a =>
    refine sound ?_
    unfold PreRat.eqv PreRat.neg
    rw [Int.neg_neg]

theorem neg_add (x y : RatQ) : -(x + y) = (-x) + (-y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      refine sound ?_
      unfold PreRat.eqv PreRat.add PreRat.neg
      rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem sub_add_cancel (x y : RatQ) : (x - y) + y = x := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (x y : RatQ) : (x + y) - y = x := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem eq_of_sub_eq_zero {x y : RatQ} (h : x - y = 0) : x = y := by
  calc x = (x - y) + y := (sub_add_cancel x y).symm
    _ = 0 + y := by rw [h]
    _ = y := zero_add y

theorem sub_eq_zero_iff (x y : RatQ) : x - y = 0 ↔ x = y := by
  constructor
  · exact eq_of_sub_eq_zero
  · intro h
    rw [h, sub_self]

theorem mul_comm (x y : RatQ) : x * y = y * x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      refine sound ?_
      unfold PreRat.eqv PreRat.mul
      rw [Int.natCast_mul, Int.natCast_mul, Int.mul_comm a.num b.num, Int.mul_comm (a.den : Int) (b.den : Int)]

theorem mul_assoc (x y z : RatQ) : (x * y) * z = x * (y * z) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        refine sound ?_
        unfold PreRat.eqv PreRat.mul
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
          Int.mul_assoc a.num, Int.mul_assoc (a.den : Int)]

theorem mul_left_comm (x y z : RatQ) : x * (y * z) = y * (x * z) := by
  rw [← mul_assoc, mul_comm x y, mul_assoc]

theorem mul_right_comm (x y z : RatQ) : (x * y) * z = (x * z) * y := by
  rw [mul_assoc, mul_comm y z, ← mul_assoc]

theorem one_mul (x : RatQ) : 1 * x = x := by
  induction x using Quot.ind with
  | _ a =>
    refine sound ?_
    unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt
    rw [Int.natCast_mul]
    change 1 * a.num * (a.den : Int) = a.num * (1 * (a.den : Int))
    rw [Int.one_mul, Int.one_mul]

theorem mul_one (x : RatQ) : x * 1 = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : RatQ) : 0 * x = 0 := by
  induction x using Quot.ind with
  | _ a =>
    refine sound ?_
    change ((0 : Int) * a.num) * ((1 : Nat) : Int) = (0 : Int) * ((1 * a.den : Nat) : Int)
    rw [Int.zero_mul, Int.zero_mul, Int.zero_mul]

theorem mul_zero (x : RatQ) : x * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (x y z : RatQ) : x * (y + z) = x * y + x * z := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        refine sound ?_
        change (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
            (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
          ((a.num * b.num) * ((a.den * c.den : Nat) : Int) +
            (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
            ((a.den * (b.den * c.den) : Nat) : Int)
        rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
          Int.natCast_mul]
        rw [Int.mul_add, Int.add_mul, Int.add_mul]
        have h1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
          calc a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
              = (a.num * b.num * (c.den : Int)) * (((a.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int))) := by
                rw [← Int.mul_assoc a.num b.num (c.den : Int), Int.mul_comm ((a.den : Int) * (b.den : Int))]
            _ = (a.num * b.num * ((a.den : Int) * (c.den : Int))) * ((c.den : Int) * ((a.den : Int) * (b.den : Int))) := by
                rw [Int.mul_assoc (a.num * b.num) (c.den : Int),
                  Int.mul_left_comm (c.den : Int) ((a.den : Int) * (c.den : Int)), ← Int.mul_assoc]
            _ = a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
                rw [Int.mul_comm (c.den : Int) ((a.den : Int) * (b.den : Int)),
                  Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
        have h2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
          calc a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
              = (a.num * c.num * (b.den : Int)) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int))) := by
                rw [← Int.mul_assoc a.num c.num (b.den : Int)]
            _ = (a.num * c.num * ((a.den : Int) * (b.den : Int))) * ((b.den : Int) * ((a.den : Int) * (c.den : Int))) := by
                rw [Int.mul_assoc (a.num * c.num) (b.den : Int),
                  Int.mul_left_comm (b.den : Int) ((a.den : Int) * (b.den : Int)), ← Int.mul_assoc]
            _ = a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
                rw [Int.mul_left_comm (b.den : Int) (a.den : Int) (c.den : Int)]
        rw [h1, h2]

theorem right_distrib (x y z : RatQ) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : RatQ) : (-x) * y = -(x * y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      refine sound ?_
      unfold PreRat.eqv PreRat.mul PreRat.neg
      rw [Int.neg_mul]

theorem mul_neg (x y : RatQ) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (x y : RatQ) : (-x) * (-y) = x * y := by
  rw [neg_mul, mul_neg, neg_neg]

theorem neg_one_mul (x : RatQ) : (-1) * x = -x := by
  rw [neg_mul, one_mul]

theorem mul_sub (x y z : RatQ) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (x y z : RatQ) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem one_ne_zero : (1 : RatQ) ≠ 0 := by
  intro h
  have h1 : PreRat.eqv (PreRat.ofNat 1) (PreRat.ofNat 0) := mk_eq_mk_iff.mp h
  exact absurd h1 (by decide)

theorem two_ne_zero : (2 : RatQ) ≠ 0 := by
  intro h
  have h1 : PreRat.eqv (PreRat.ofNat 2) (PreRat.ofNat 0) := mk_eq_mk_iff.mp h
  exact absurd h1 (by decide)

theorem neg_one_ne_zero : (-1 : RatQ) ≠ 0 := by
  intro h
  have h1 : PreRat.eqv (PreRat.neg (PreRat.ofNat 1)) (PreRat.ofNat 0) := mk_eq_mk_iff.mp h
  exact absurd h1 (by decide)

theorem mul_inv_cancel {x : RatQ} (hx : x ≠ 0) : x * inv x = 1 := by
  induction x using Quot.ind with
  | _ a =>
    have ha0 : a.num ≠ 0 := by
      intro hz
      apply hx
      refine sound ?_
      change a.num * ((1 : Nat) : Int) = (0 : Int) * (a.den : Int)
      rw [hz, Int.zero_mul, Int.zero_mul]
    refine sound ?_
    unfold PreRat.eqv PreRat.mul PreRat.inv PreRat.ofNat PreRat.ofInt
    rw [dite_eq_right ha0]
    by_cases hp : a.num > 0
    · rw [ite_eq_left hp, Int.natCast_mul]
      have ha : (a.num.natAbs : Int) = a.num := by omega
      rw [ha]
      change a.num * (a.den : Int) * 1 = 1 * ((a.den : Int) * a.num)
      rw [Int.mul_one, Int.one_mul, Int.mul_comm]
    · rw [ite_eq_right hp, Int.natCast_mul]
      have ha : (a.num.natAbs : Int) = -a.num := by omega
      rw [ha]
      change a.num * (-(a.den : Int)) * 1 = 1 * ((a.den : Int) * (-a.num))
      rw [Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem inv_mul_cancel {x : RatQ} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

theorem div_eq_mul_inv (x y : RatQ) : x / y = x * inv y := rfl

theorem div_mul_cancel {x y : RatQ} (hy : y ≠ 0) : (x / y) * y = x := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hy, mul_one]

theorem mul_div_cancel {x y : RatQ} (hy : y ≠ 0) : y * (x / y) = x := by
  rw [mul_comm, div_mul_cancel hy]

theorem mul_eq_zero_iff (x y : RatQ) : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      calc y = 1 * y := (one_mul y).symm
        _ = (inv x * x) * y := by rw [inv_mul_cancel hx]
        _ = inv x * (x * y) := by rw [mul_assoc]
        _ = inv x * 0 := by rw [h]
        _ = 0 := mul_zero _
  · intro h
    rcases h with rfl | rfl
    · exact zero_mul y
    · exact mul_zero x

theorem mul_left_cancel {a x y : RatQ} (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  have hsub : a * (x - y) = 0 := by
    rw [mul_sub, h, sub_self]
  rcases (mul_eq_zero_iff a (x - y)).mp hsub with ha0 | hxy
  · exact absurd ha0 ha
  · exact eq_of_sub_eq_zero hxy

theorem mul_right_cancel {a x y : RatQ} (ha : a ≠ 0) (h : x * a = y * a) : x = y := by
  rw [mul_comm x a, mul_comm y a] at h
  exact mul_left_cancel ha h

theorem half_add_half : half + half = 1 := by
  refine sound ?_
  unfold PreRat.eqv PreRat.add PreRat.ofNat PreRat.ofInt
  decide

theorem two_mul_half : 2 * half = 1 := by
  refine sound ?_
  unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt
  decide

theorem half_mul_two : half * 2 = 1 := by
  rw [mul_comm, two_mul_half]

theorem le_refl (x : RatQ) : x ≤ x := by
  induction x using Quot.ind with
  | _ a =>
    apply (le_mk_iff a a).mpr
    unfold PreRat.le
    exact Int.le_refl _

theorem le_trans {x y z : RatQ} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        have h1' := (le_mk_iff a b).mp hxy
        have h2' := (le_mk_iff b c).mp hyz
        apply (le_mk_iff a c).mpr
        unfold PreRat.le at h1' h2' ⊢
        have hm1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) := by
          have hd : 0 ≤ b.num * (a.den : Int) - a.num * (b.den : Int) := by omega
          have hc : (0 : Int) ≤ (c.den : Int) := by have := c.den_int_pos; omega
          have hp := Int.mul_nonneg hd hc
          rw [Int.sub_mul] at hp
          omega
        have hm2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) := by
          have hd : 0 ≤ c.num * (b.den : Int) - b.num * (c.den : Int) := by omega
          have ha : (0 : Int) ≤ (a.den : Int) := by have := a.den_int_pos; omega
          have hp := Int.mul_nonneg hd ha
          rw [Int.sub_mul] at hp
          omega
        have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
          Int.mul_right_comm _ _ _
        have hchain : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_right_comm a.num (c.den : Int) (b.den : Int),
            Int.mul_right_comm c.num (a.den : Int) (b.den : Int)]
          rw [hmid] at hm1
          exact Int.le_trans hm1 hm2
        have hdiff : 0 ≤ (c.num * (a.den : Int) - a.num * (c.den : Int)) * (b.den : Int) := by
          rw [Int.sub_mul]
          omega
        by_cases hneg : c.num * (a.den : Int) - a.num * (c.den : Int) < 0
        · have hlt := Int.mul_neg_of_neg_of_pos hneg b.den_int_pos
          omega
        · omega

theorem le_antisymm {x y : RatQ} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      have h1' := (le_mk_iff a b).mp hxy
      have h2' := (le_mk_iff b a).mp hyx
      refine sound ?_
      unfold PreRat.eqv
      unfold PreRat.le at h1' h2'
      exact Int.le_antisymm h1' h2'

theorem le_total (x y : RatQ) : x ≤ y ∨ y ≤ x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      by_cases h : a.num * (b.den : Int) ≤ b.num * (a.den : Int)
      · exact Or.inl ((le_mk_iff a b).mpr h)
      · exact Or.inr ((le_mk_iff b a).mpr (by unfold PreRat.le; omega))

theorem lt_iff_le_and_ne (x y : RatQ) : x < y ↔ x ≤ y ∧ x ≠ y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change mk a < mk b ↔ mk a ≤ mk b ∧ mk a ≠ mk b
      rw [lt_mk_iff, le_mk_iff]
      unfold PreRat.lt PreRat.le
      constructor
      · intro h
        refine ⟨by omega, ?_⟩
        intro heq
        have hv : PreRat.eqv a b := mk_eq_mk_iff.mp heq
        unfold PreRat.eqv at hv
        omega
      · intro ⟨hle, hne⟩
        by_cases heq : PreRat.eqv a b
        · exact absurd (mk_eq_mk_iff.mpr heq) hne
        · unfold PreRat.eqv at heq
          omega

theorem ne_of_lt {x y : RatQ} (h : x < y) : x ≠ y :=
  ((lt_iff_le_and_ne x y).mp h).2

theorem zero_lt_one : (0 : RatQ) < 1 := by
  apply (lt_mk_iff _ _).mpr
  unfold PreRat.lt PreRat.ofNat PreRat.ofInt
  decide

theorem add_le_add_left {x y : RatQ} (h : x ≤ y) (z : RatQ) : z + x ≤ z + y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        have h1' := (le_mk_iff a b).mp h
        apply (le_mk_iff _ _).mpr
        unfold PreRat.le at h1' ⊢
        unfold PreRat.add
        rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
        have hc : c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int)) =
            c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := by
          calc c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int))
              = c.num * ((a.den : Int) * ((c.den : Int) * (b.den : Int))) := Int.mul_assoc _ _ _
            _ = c.num * ((b.den : Int) * ((c.den : Int) * (a.den : Int))) := by
                rw [Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc (a.den : Int),
                  Int.mul_comm (a.den : Int) (b.den : Int), Int.mul_assoc (b.den : Int),
                  Int.mul_comm (a.den : Int) (c.den : Int)]
            _ = c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := (Int.mul_assoc _ _ _).symm
        have hd : (0 : Int) < (c.den : Int) * (c.den : Int) :=
          Int.mul_pos c.den_int_pos c.den_int_pos
        have hab : a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) ≤
            b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) := by
          have hdiff : 0 ≤ b.num * (a.den : Int) - a.num * (b.den : Int) := by omega
          have hd0 : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := by omega
          have hp := Int.mul_nonneg hdiff hd0
          rw [Int.sub_mul] at hp
          omega
        have ha' : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) =
            a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) := by
          rw [Int.mul_assoc a.num, Int.mul_comm (c.den : Int) (b.den : Int),
            ← Int.mul_assoc (c.den : Int) (b.den : Int), Int.mul_comm (c.den : Int) (b.den : Int),
            Int.mul_assoc (b.den : Int), ← Int.mul_assoc a.num]
        have hb' : b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) =
            b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) := by
          rw [Int.mul_assoc b.num, Int.mul_comm (c.den : Int) (a.den : Int),
            ← Int.mul_assoc (c.den : Int) (a.den : Int), Int.mul_comm (c.den : Int) (a.den : Int),
            Int.mul_assoc (a.den : Int), ← Int.mul_assoc b.num]
        rw [hc, ha', hb']
        omega

theorem add_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  have h1 : 0 + 0 ≤ 0 + y := add_le_add_left hy 0
  have h2 : y + 0 ≤ y + x := add_le_add_left hx y
  rw [zero_add, zero_add] at h1
  rw [add_zero, add_comm] at h2
  exact le_trans h1 h2

theorem add_pos_of_nonneg_of_pos {x y : RatQ} (hx : 0 ≤ x) (hy : 0 < y) : 0 < x + y := by
  have hy_le : 0 ≤ y := ((lt_iff_le_and_ne 0 y).mp hy).1
  have hle : 0 ≤ x + y := add_nonneg hx hy_le
  apply (lt_iff_le_and_ne 0 (x + y)).mpr
  refine ⟨hle, ?_⟩
  intro h0
  have hle_y : y ≤ 0 := by
    have h1 := add_le_add_left hx y
    rw [add_zero, add_comm, ← h0] at h1
    exact h1
  have hy0 : y = 0 := le_antisymm hle_y hy_le
  exact (ne_of_lt hy) hy0.symm

theorem mul_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      have h1' : (0 : Int) * (a.den : Int) ≤ a.num * ((1 : Nat) : Int) := (le_mk_iff _ a).mp hx
      have h2' : (0 : Int) * (b.den : Int) ≤ b.num * ((1 : Nat) : Int) := (le_mk_iff _ b).mp hy
      apply (le_mk_iff _ _).mpr
      change (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.num) * ((1 : Nat) : Int)
      rw [Int.zero_mul] at h1' h2' ⊢
      change 0 ≤ a.num * 1 at h1'
      change 0 ≤ b.num * 1 at h2'
      change 0 ≤ (a.num * b.num) * 1
      rw [Int.mul_one] at h1' h2' ⊢
      exact Int.mul_nonneg h1' h2'

theorem neg_nonneg_of_nonpos {x : RatQ} (hx : x ≤ 0) : 0 ≤ -x := by
  have h := add_le_add_left hx (-x)
  rw [neg_add_cancel, add_zero] at h
  exact h

theorem sq_nonneg (x : RatQ) : 0 ≤ x * x := by
  rcases le_total 0 x with h | h
  · exact mul_nonneg h h
  · have hn : 0 ≤ -x := neg_nonneg_of_nonpos h
    have hsq := mul_nonneg hn hn
    rw [neg_mul_neg] at hsq
    exact hsq

theorem sq_eq_zero_iff (x : RatQ) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases (mul_eq_zero_iff x x).mp h with h1 | h2
    · exact h1
    · exact h2
  · intro h
    rw [h, mul_zero]

theorem add_eq_zero_of_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 0) :
    x = 0 ∧ y = 0 := by
  have hx0 : x ≤ 0 := by
    have h1 := add_le_add_left hy x
    rw [add_zero, h] at h1
    exact h1
  have hx_eq : x = 0 := le_antisymm hx0 hx
  have hy_eq : y = 0 := by
    rw [hx_eq, zero_add] at h
    exact h
  exact ⟨hx_eq, hy_eq⟩

theorem sq_add_sq_eq_zero_iff (x y : RatQ) : x * x + y * y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have ⟨hx, hy⟩ := add_eq_zero_of_nonneg (sq_nonneg x) (sq_nonneg y) h
    exact ⟨(sq_eq_zero_iff x).mp hx, (sq_eq_zero_iff y).mp hy⟩
  · intro ⟨hx, hy⟩
    rw [hx, hy, mul_zero, add_zero]

theorem sq_add_one_pos (x : RatQ) : 0 < x * x + 1 :=
  add_pos_of_nonneg_of_pos (sq_nonneg x) zero_lt_one

theorem sq_add_one_ne_zero (x : RatQ) : x * x + 1 ≠ 0 :=
  (ne_of_lt (sq_add_one_pos x)).symm

theorem pow_zero (x : RatQ) : x ^ (0 : Nat) = 1 := rfl
theorem pow_succ (x : RatQ) (n : Nat) : x ^ (n + 1) = x * (x ^ n) := rfl

end RatQ

-- ============================================================================
-- Finite Sums
-- ============================================================================

def finSum : (n : Nat) → (Fin n → RatQ) → RatQ
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_zero (f : Fin 0 → RatQ) : finSum 0 f = 0 := rfl

theorem finSum_succ (n : Nat) (f : Fin (n + 1) → RatQ) :
    finSum (n + 1) f = finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩ := rfl

theorem finSum_ext {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold finSum
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

theorem finSum_const_zero (n : Nat) : finSum n (fun _ => (0 : RatQ)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold finSum
    rw [ih, RatQ.add_zero]

theorem finSum_add (n : Nat) (f g : Fin n → RatQ) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero =>
    unfold finSum
    exact (RatQ.add_zero 0).symm
  | succ k ih =>
    unfold finSum
    rw [ih]
    calc (finSum k (fun i => f i.castSucc) + finSum k (fun i => g i.castSucc)) +
          (f ⟨k, Nat.lt_succ_self k⟩ + g ⟨k, Nat.lt_succ_self k⟩)
        = (finSum k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) +
          (finSum k (fun i => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩) := by
            rw [RatQ.add_assoc, RatQ.add_left_comm (finSum k (fun i => g i.castSucc)),
              ← RatQ.add_assoc]

theorem finSum_neg (n : Nat) (f : Fin n → RatQ) :
    finSum n (fun i => -(f i)) = -(finSum n f) := by
  induction n with
  | zero =>
    unfold finSum
    exact RatQ.neg_zero.symm
  | succ k ih =>
    unfold finSum
    rw [ih, RatQ.neg_add]

theorem finSum_sub (n : Nat) (f g : Fin n → RatQ) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  have h1 : finSum n (fun i => f i - g i) = finSum n (fun i => f i + -(g i)) := rfl
  rw [h1, finSum_add, finSum_neg]
  rfl

theorem finSum_smul_left (n : Nat) (c : RatQ) (f : Fin n → RatQ) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero =>
    unfold finSum
    exact (RatQ.mul_zero c).symm
  | succ k ih =>
    unfold finSum
    rw [ih, RatQ.left_distrib]

theorem finSum_smul_right (n : Nat) (f : Fin n → RatQ) (c : RatQ) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero =>
    unfold finSum
    exact (RatQ.zero_mul c).symm
  | succ k ih =>
    unfold finSum
    rw [ih, RatQ.right_distrib]

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → RatQ) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    change (0 : RatQ) = finSum n (fun _ => (0 : RatQ))
    exact (finSum_const_zero n).symm
  | succ k ih =>
    change finSum k (fun i => finSum n (fun j => f i.castSucc j)) +
        finSum n (fun j => f ⟨k, Nat.lt_succ_self k⟩ j) =
      finSum n (fun j => finSum k (fun i => f i.castSucc j) + f ⟨k, Nat.lt_succ_self k⟩ j)
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_single (n : Nat) (k : Fin n) (c : RatQ) :
    finSum n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    rw [finSum_succ]
    by_cases hk : k.val = m
    · have hkeq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hk
      have hprev : finSum m (fun i => if i.castSucc = k then c else 0) = 0 := by
        rw [finSum_ext (g := fun _ => (0 : RatQ))]
        · exact finSum_const_zero m
        · intro i
          have hne : i.castSucc ≠ k := by
            intro heq
            have hv : i.val = k.val := congrArg Fin.val heq
            have hi := i.isLt
            omega
          exact ite_eq_right hne
      have hlast : (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = k then c else 0) = c :=
        ite_eq_left hkeq.symm
      rw [hprev, hlast, RatQ.zero_add]
    · have hlt : k.val < m := by
        have hklt := k.isLt
        omega
      let k' : Fin m := ⟨k.val, hlt⟩
      have hlast_ne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := by
        intro heq
        have hv : m = k.val := congrArg Fin.val heq
        omega
      have hprev : finSum m (fun i => if i.castSucc = k then c else 0) =
          finSum m (fun i => if i = k' then c else 0) := by
        refine finSum_ext (fun i => ?_)
        by_cases hi : i = k'
        · have heq : i.castSucc = k := by
            have hv : i.val = k'.val := congrArg Fin.val hi
            exact Fin.ext hv
          rw [ite_eq_left heq, ite_eq_left hi]
        · have hne : i.castSucc ≠ k := by
            intro heq
            apply hi
            have hv : i.castSucc.val = k.val := congrArg Fin.val heq
            exact Fin.ext hv
          rw [ite_eq_right hne, ite_eq_right hi]
      have hlast : (if (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = k then c else 0) = 0 :=
        ite_eq_right hlast_ne
      rw [hprev, ih k', hlast, RatQ.add_zero]

theorem finSum_nonneg (n : Nat) (f : Fin n → RatQ) (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact RatQ.le_refl 0
  | succ k ih =>
    unfold finSum
    exact RatQ.add_nonneg (ih (fun i => f i.castSucc) (fun i => h i.castSucc)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem finSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → RatQ}
    (hnn : ∀ i, 0 ≤ f i) (hsum : finSum n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    unfold finSum at hsum
    have hprev_nn : 0 ≤ finSum k (fun i => f i.castSucc) :=
      finSum_nonneg k (fun i => f i.castSucc) (fun i => hnn i.castSucc)
    have hlast_nn : 0 ≤ f ⟨k, Nat.lt_succ_self k⟩ := hnn ⟨k, Nat.lt_succ_self k⟩
    have ⟨hprev0, hlast0⟩ := RatQ.add_eq_zero_of_nonneg hprev_nn hlast_nn hsum
    have ih' := ih (fun i => hnn i.castSucc) hprev0
    intro i
    by_cases hi : i.val = k
    · have hieq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi
      rw [hieq]
      exact hlast0
    · have hlt : i.val < k := by
        have := i.isLt
        omega
      have hieq : i = (⟨i.val, hlt⟩ : Fin k).castSucc := Fin.ext rfl
      rw [hieq]
      exact ih' ⟨i.val, hlt⟩

theorem finSum_extend_zero (m n : Nat) (hmn : m ≤ n) (f : Nat → RatQ)
    (hvan : ∀ i, m ≤ i → f i = 0) :
    finSum m (fun i => f i.val) = finSum n (fun i => f i.val) := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    rfl
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk
      rfl
    · have hle : m ≤ k := by omega
      rw [finSum_succ]
      have hk0 : f k = 0 := hvan k hle
      have hcast : finSum k (fun i : Fin k => f i.castSucc.val) = finSum k (fun i : Fin k => f i.val) :=
        rfl
      rw [hcast, ← ih hle, hk0, RatQ.add_zero]

theorem finSum_two (f : Fin 2 → RatQ) : finSum 2 f = f 0 + f 1 := by
  unfold finSum
  unfold finSum
  unfold finSum
  rw [RatQ.zero_add]
  rfl

theorem finSum_three (f : Fin 3 → RatQ) : finSum 3 f = f 0 + f 1 + f 2 := by
  unfold finSum
  unfold finSum
  unfold finSum
  unfold finSum
  rw [RatQ.zero_add]
  rfl

-- ============================================================================
-- Vectors and Matrices over RatQ
-- ============================================================================

abbrev Vec (n : Nat) : Type := Fin n → RatQ
abbrev Mat (m n : Nat) : Type := Fin m → Fin n → RatQ

def vecZero {n : Nat} : Vec n := fun _ => 0
def vecAdd {n : Nat} (u v : Vec n) : Vec n := fun i => u i + v i
def vecNeg {n : Nat} (v : Vec n) : Vec n := fun i => -(v i)
def vecSub {n : Nat} (u v : Vec n) : Vec n := fun i => u i - v i
def vecScale {n : Nat} (c : RatQ) (v : Vec n) : Vec n := fun i => c * v i
def stdBasis {n : Nat} (k : Fin n) : Vec n := fun i => if i = k then 1 else 0

def vec2 (a b : RatQ) : Vec 2
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b

def vec3 (a b c : RatQ) : Vec 3
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c

def mat2 (a b c d : RatQ) : Mat 2 2
  | ⟨0, _⟩, ⟨0, _⟩ => a
  | ⟨0, _⟩, ⟨1, _⟩ => b
  | ⟨1, _⟩, ⟨0, _⟩ => c
  | ⟨1, _⟩, ⟨1, _⟩ => d

def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : RatQ) : Mat 3 3
  | ⟨0, _⟩, ⟨0, _⟩ => a00
  | ⟨0, _⟩, ⟨1, _⟩ => a01
  | ⟨0, _⟩, ⟨2, _⟩ => a02
  | ⟨1, _⟩, ⟨0, _⟩ => a10
  | ⟨1, _⟩, ⟨1, _⟩ => a11
  | ⟨1, _⟩, ⟨2, _⟩ => a12
  | ⟨2, _⟩, ⟨0, _⟩ => a20
  | ⟨2, _⟩, ⟨1, _⟩ => a21
  | ⟨2, _⟩, ⟨2, _⟩ => a22

def dot {n : Nat} (u v : Vec n) : RatQ := finSum n (fun i => u i * v i)
def normSq {n : Nat} (v : Vec n) : RatQ := dot v v

def matZero {m n : Nat} : Mat m n := fun _ _ => 0
def matId {n : Nat} : Mat n n := fun i j => if i = j then 1 else 0
def matAdd {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => A i j + B i j
def matNeg {m n : Nat} (A : Mat m n) : Mat m n := fun i j => -(A i j)
def matSub {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => A i j - B i j
def matScale {m n : Nat} (c : RatQ) (A : Mat m n) : Mat m n := fun i j => c * A i j
def matTrans {m n : Nat} (A : Mat m n) : Mat n m := fun i j => A j i
def matVec {m n : Nat} (A : Mat m n) (v : Vec n) : Vec m :=
  fun i => finSum n (fun j => A i j * v j)
def matMul {m k n : Nat} (A : Mat m k) (B : Mat k n) : Mat m n :=
  fun i j => finSum k (fun r => A i r * B r j)
def matComm {n : Nat} (A B : Mat n n) : Mat n n := matSub (matMul A B) (matMul B A)

def matPow {n : Nat} (T : Mat n n) : Nat → Mat n n
  | 0 => matId
  | k + 1 => matMul T (matPow T k)

def polyEvalMat {n : Nat} : List RatQ → Mat n n → Mat n n
  | [], _ => matZero
  | c :: cs, T => matAdd (matScale c matId) (matMul T (polyEvalMat cs T))

-- Vector laws

theorem vecAdd_comm {n : Nat} (u v : Vec n) : vecAdd u v = vecAdd v u :=
  funext (fun i => RatQ.add_comm (u i) (v i))

theorem vecAdd_assoc {n : Nat} (u v w : Vec n) : vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) :=
  funext (fun i => RatQ.add_assoc (u i) (v i) (w i))

theorem vecZero_add {n : Nat} (v : Vec n) : vecAdd vecZero v = v :=
  funext (fun i => RatQ.zero_add (v i))

theorem vecAdd_zero {n : Nat} (v : Vec n) : vecAdd v vecZero = v :=
  funext (fun i => RatQ.add_zero (v i))

theorem vecAdd_neg {n : Nat} (v : Vec n) : vecAdd v (vecNeg v) = vecZero :=
  funext (fun i => RatQ.add_neg_cancel (v i))

theorem vecScale_zero {n : Nat} (v : Vec n) : vecScale 0 v = vecZero :=
  funext (fun i => RatQ.zero_mul (v i))

theorem vecScale_vecZero {n : Nat} (c : RatQ) : vecScale c (vecZero (n := n)) = vecZero :=
  funext (fun _ => RatQ.mul_zero c)

theorem vecScale_one {n : Nat} (v : Vec n) : vecScale 1 v = v :=
  funext (fun i => RatQ.one_mul (v i))

theorem vecScale_neg_one {n : Nat} (v : Vec n) : vecScale (-1) v = vecNeg v :=
  funext (fun i => RatQ.neg_one_mul (v i))

theorem vecScale_add {n : Nat} (c d : RatQ) (v : Vec n) :
    vecScale (c + d) v = vecAdd (vecScale c v) (vecScale d v) :=
  funext (fun i => RatQ.right_distrib c d (v i))

theorem vecScale_vecAdd {n : Nat} (c : RatQ) (u v : Vec n) :
    vecScale c (vecAdd u v) = vecAdd (vecScale c u) (vecScale c v) :=
  funext (fun i => RatQ.left_distrib c (u i) (v i))

theorem vecScale_mul {n : Nat} (c d : RatQ) (v : Vec n) :
    vecScale (c * d) v = vecScale c (vecScale d v) :=
  funext (fun i => RatQ.mul_assoc c d (v i))

theorem vec2_ext {u v : Vec 2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  funext i
  rcases i with ⟨val, hlt⟩
  match val with
  | 0 => exact h0
  | 1 => exact h1
  | _ + 2 => omega

theorem vec3_ext {u v : Vec 3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext i
  rcases i with ⟨val, hlt⟩
  match val with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

theorem stdBasis_ne_zero {n : Nat} (k : Fin n) : stdBasis k ≠ vecZero := by
  intro h
  have hk := congrFun h k
  unfold stdBasis vecZero at hk
  rw [ite_eq_left rfl] at hk
  exact RatQ.one_ne_zero hk

-- Inner product and normSq laws

theorem dot_comm {n : Nat} (u v : Vec n) : dot u v = dot v u :=
  finSum_ext (fun i => RatQ.mul_comm (u i) (v i))

theorem dot_zero_left {n : Nat} (v : Vec n) : dot vecZero v = 0 := by
  unfold dot vecZero
  rw [finSum_ext (fun i => RatQ.zero_mul (v i))]
  exact finSum_const_zero n

theorem dot_zero_right {n : Nat} (u : Vec n) : dot u vecZero = 0 := by
  rw [dot_comm, dot_zero_left]

theorem dot_add_left {n : Nat} (u₁ u₂ v : Vec n) : dot (vecAdd u₁ u₂) v = dot u₁ v + dot u₂ v := by
  unfold dot vecAdd
  rw [finSum_ext (fun i => RatQ.right_distrib (u₁ i) (u₂ i) (v i))]
  exact finSum_add n _ _

theorem dot_add_right {n : Nat} (u v₁ v₂ : Vec n) : dot u (vecAdd v₁ v₂) = dot u v₁ + dot u v₂ := by
  rw [dot_comm, dot_add_left, dot_comm v₁ u, dot_comm v₂ u]

theorem dot_smul_left {n : Nat} (c : RatQ) (u v : Vec n) : dot (vecScale c u) v = c * dot u v := by
  unfold dot vecScale
  rw [finSum_ext (fun i => RatQ.mul_assoc c (u i) (v i))]
  exact finSum_smul_left n c _

theorem dot_smul_right {n : Nat} (c : RatQ) (u v : Vec n) : dot u (vecScale c v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem dot_stdBasis_left {n : Nat} (k : Fin n) (v : Vec n) : dot (stdBasis k) v = v k := by
  unfold dot stdBasis
  rw [finSum_ext (g := fun i => if i = k then v k else 0)]
  · exact finSum_single n k (v k)
  · intro i
    by_cases h : i = k
    · rw [ite_eq_left h, ite_eq_left h, h, RatQ.one_mul]
    · rw [ite_eq_right h, ite_eq_right h, RatQ.zero_mul]

theorem normSq_nonneg {n : Nat} (v : Vec n) : 0 ≤ normSq v :=
  finSum_nonneg n (fun i => v i * v i) (fun i => RatQ.sq_nonneg (v i))

theorem normSq_eq_zero_iff {n : Nat} (v : Vec n) : normSq v = 0 ↔ v = vecZero := by
  constructor
  · intro h
    have hi := finSum_eq_zero_of_nonneg (fun i => RatQ.sq_nonneg (v i)) h
    funext i
    exact (RatQ.sq_eq_zero_iff (v i)).mp (hi i)
  · intro h
    rw [h]
    exact dot_zero_left vecZero

-- Matrix algebra laws

theorem matVec_zero {m n : Nat} (A : Mat m n) : matVec A vecZero = vecZero := by
  funext i
  unfold matVec vecZero
  rw [finSum_ext (fun j => RatQ.mul_zero (A i j))]
  exact finSum_const_zero n

theorem matVec_matZero {m n : Nat} (v : Vec n) : matVec (matZero (m := m) (n := n)) v = vecZero := by
  funext i
  unfold matVec matZero vecZero
  rw [finSum_ext (fun j => RatQ.zero_mul (v j))]
  exact finSum_const_zero n

theorem matVec_add {m n : Nat} (A : Mat m n) (u v : Vec n) :
    matVec A (vecAdd u v) = vecAdd (matVec A u) (matVec A v) := by
  funext i
  unfold matVec vecAdd
  rw [finSum_ext (fun j => RatQ.left_distrib (A i j) (u j) (v j))]
  exact finSum_add n _ _

theorem matVec_smul {m n : Nat} (A : Mat m n) (c : RatQ) (v : Vec n) :
    matVec A (vecScale c v) = vecScale c (matVec A v) := by
  funext i
  unfold matVec vecScale
  rw [finSum_ext (fun j => RatQ.mul_left_comm (A i j) c (v j))]
  exact finSum_smul_left n c _

theorem matVec_sub {m n : Nat} (A : Mat m n) (u v : Vec n) :
    matVec A (vecSub u v) = vecSub (matVec A u) (matVec A v) := by
  funext i
  unfold matVec vecSub
  rw [finSum_ext (fun j => RatQ.mul_sub (A i j) (u j) (v j))]
  exact finSum_sub n _ _

theorem matVec_id {n : Nat} (v : Vec n) : matVec matId v = v := by
  funext i
  unfold matVec matId
  rw [finSum_ext (g := fun j => if j = i then v i else 0)]
  · exact finSum_single n i (v i)
  · intro j
    by_cases h : j = i
    · rw [ite_eq_left h.symm, ite_eq_left h, h, RatQ.one_mul]
    · have hne : i ≠ j := fun heq => h heq.symm
      rw [ite_eq_right hne, ite_eq_right h, RatQ.zero_mul]

theorem matVec_stdBasis {m n : Nat} (A : Mat m n) (k : Fin n) :
    matVec A (stdBasis k) = fun i => A i k := by
  funext i
  unfold matVec stdBasis
  rw [finSum_ext (g := fun j => if j = k then A i k else 0)]
  · exact finSum_single n k (A i k)
  · intro j
    by_cases h : j = k
    · rw [ite_eq_left h, ite_eq_left h, h, RatQ.mul_one]
    · rw [ite_eq_right h, ite_eq_right h, RatQ.mul_zero]

theorem matVec_matAdd {m n : Nat} (A B : Mat m n) (v : Vec n) :
    matVec (matAdd A B) v = vecAdd (matVec A v) (matVec B v) := by
  funext i
  unfold matVec matAdd vecAdd
  rw [finSum_ext (fun j => RatQ.right_distrib (A i j) (B i j) (v j))]
  exact finSum_add n _ _

theorem matVec_matSub {m n : Nat} (A B : Mat m n) (v : Vec n) :
    matVec (matSub A B) v = vecSub (matVec A v) (matVec B v) := by
  funext i
  unfold matVec matSub vecSub
  rw [finSum_ext (fun j => RatQ.sub_mul (A i j) (B i j) (v j))]
  exact finSum_sub n _ _

theorem matVec_matScale {m n : Nat} (c : RatQ) (A : Mat m n) (v : Vec n) :
    matVec (matScale c A) v = vecScale c (matVec A v) := by
  funext i
  unfold matVec matScale vecScale
  rw [finSum_ext (fun j => RatQ.mul_assoc c (A i j) (v j))]
  exact finSum_smul_left n c _

theorem matVec_matMul {m k n : Nat} (A : Mat m k) (B : Mat k n) (v : Vec n) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  unfold matVec matMul
  rw [finSum_ext (fun j => (finSum_smul_right k (fun r => A i r * B r j) (v j)).symm)]
  rw [finSum_swap n k]
  refine finSum_ext (fun r => ?_)
  rw [finSum_ext (fun j => RatQ.mul_assoc (A i r) (B r j) (v j))]
  exact finSum_smul_left n (A i r) (fun j => B r j * v j)

theorem dot_matVec_left {m n : Nat} (A : Mat m n) (u : Vec n) (v : Vec m) :
    dot (matVec A u) v = dot u (matVec (matTrans A) v) := by
  unfold dot matVec matTrans
  rw [finSum_ext (fun i => (finSum_smul_right n (fun j => A i j * u j) (v i)).symm)]
  rw [finSum_swap m n]
  refine finSum_ext (fun j => ?_)
  rw [finSum_ext (fun i => by
    calc A i j * u j * v i = u j * (A i j * v i) := by
          rw [RatQ.mul_assoc, RatQ.mul_left_comm (A i j) (u j)]
  )]
  exact finSum_smul_left m (u j) (fun i => A i j * v i)

theorem matMul_assoc {m k p n : Nat} (A : Mat m k) (B : Mat k p) (C : Mat p n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  rw [finSum_ext (fun s => (finSum_smul_right k (fun r => A i r * B r s) (C s j)).symm)]
  rw [finSum_swap p k]
  refine finSum_ext (fun r => ?_)
  rw [finSum_ext (fun s => RatQ.mul_assoc (A i r) (B r s) (C s j))]
  exact finSum_smul_left p (A i r) (fun s => B r s * C s j)

theorem matMul_id_left {m n : Nat} (A : Mat m n) : matMul matId A = A := by
  funext i j
  unfold matMul matId
  rw [finSum_ext (g := fun r => if r = i then A i j else 0)]
  · exact finSum_single m i (A i j)
  · intro r
    by_cases h : r = i
    · rw [ite_eq_left h.symm, ite_eq_left h, h, RatQ.one_mul]
    · have hne : i ≠ r := fun heq => h heq.symm
      rw [ite_eq_right hne, ite_eq_right h, RatQ.zero_mul]

theorem matMul_id_right {m n : Nat} (A : Mat m n) : matMul A matId = A := by
  funext i j
  unfold matMul matId
  rw [finSum_ext (g := fun r => if r = j then A i j else 0)]
  · exact finSum_single n j (A i j)
  · intro r
    by_cases h : r = j
    · rw [ite_eq_left h, ite_eq_left h, h, RatQ.mul_one]
    · rw [ite_eq_right h, ite_eq_right h, RatQ.mul_zero]

theorem matMul_zero_left {m k n : Nat} (B : Mat k n) :
    matMul (matZero (m := m) (n := k)) B = matZero := by
  funext i j
  unfold matMul matZero
  rw [finSum_ext (fun r => RatQ.zero_mul (B r j))]
  exact finSum_const_zero k

theorem matMul_zero_right {m k n : Nat} (A : Mat m k) :
    matMul A (matZero (m := k) (n := n)) = matZero := by
  funext i j
  unfold matMul matZero
  rw [finSum_ext (fun r => RatQ.mul_zero (A i r))]
  exact finSum_const_zero k

theorem matMul_add_left {m k n : Nat} (A₁ A₂ : Mat m k) (B : Mat k n) :
    matMul (matAdd A₁ A₂) B = matAdd (matMul A₁ B) (matMul A₂ B) := by
  funext i j
  unfold matMul matAdd
  rw [finSum_ext (fun r => RatQ.right_distrib (A₁ i r) (A₂ i r) (B r j))]
  exact finSum_add k _ _

theorem matMul_add_right {m k n : Nat} (A : Mat m k) (B₁ B₂ : Mat k n) :
    matMul A (matAdd B₁ B₂) = matAdd (matMul A B₁) (matMul A B₂) := by
  funext i j
  unfold matMul matAdd
  rw [finSum_ext (fun r => RatQ.left_distrib (A i r) (B₁ r j) (B₂ r j))]
  exact finSum_add k _ _

theorem matMul_sub_left {m k n : Nat} (A₁ A₂ : Mat m k) (B : Mat k n) :
    matMul (matSub A₁ A₂) B = matSub (matMul A₁ B) (matMul A₂ B) := by
  funext i j
  unfold matMul matSub
  rw [finSum_ext (fun r => RatQ.sub_mul (A₁ i r) (A₂ i r) (B r j))]
  exact finSum_sub k _ _

theorem matMul_sub_right {m k n : Nat} (A : Mat m k) (B₁ B₂ : Mat k n) :
    matMul A (matSub B₁ B₂) = matSub (matMul A B₁) (matMul A B₂) := by
  funext i j
  unfold matMul matSub
  rw [finSum_ext (fun r => RatQ.mul_sub (A i r) (B₁ r j) (B₂ r j))]
  exact finSum_sub k _ _

theorem matMul_scale_left {m k n : Nat} (c : RatQ) (A : Mat m k) (B : Mat k n) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  funext i j
  unfold matMul matScale
  rw [finSum_ext (fun r => RatQ.mul_assoc c (A i r) (B r j))]
  exact finSum_smul_left k c _

theorem matMul_scale_right {m k n : Nat} (c : RatQ) (A : Mat m k) (B : Mat k n) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  funext i j
  unfold matMul matScale
  rw [finSum_ext (fun r => RatQ.mul_left_comm (A i r) c (B r j))]
  exact finSum_smul_left k c _

theorem matTrans_invol {m n : Nat} (A : Mat m n) : matTrans (matTrans A) = A := rfl

theorem matTrans_id {n : Nat} : matTrans (matId (n := n)) = matId := by
  funext i j
  unfold matTrans matId
  by_cases h : i = j
  · rw [ite_eq_left h.symm, ite_eq_left h]
  · have hne : j ≠ i := fun heq => h heq.symm
    rw [ite_eq_right hne, ite_eq_right h]

theorem matTrans_mul {m k n : Nat} (A : Mat m k) (B : Mat k n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j
  unfold matTrans matMul
  exact finSum_ext (fun r => RatQ.mul_comm (A j r) (B r i))

theorem matAdd_comm {m n : Nat} (A B : Mat m n) : matAdd A B = matAdd B A :=
  funext (fun i => funext (fun j => RatQ.add_comm (A i j) (B i j)))

theorem matAdd_assoc {m n : Nat} (A B C : Mat m n) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) :=
  funext (fun i => funext (fun j => RatQ.add_assoc (A i j) (B i j) (C i j)))

theorem matAdd_zero {m n : Nat} (A : Mat m n) : matAdd A matZero = A :=
  funext (fun i => funext (fun j => RatQ.add_zero (A i j)))

theorem matZero_add {m n : Nat} (A : Mat m n) : matAdd matZero A = A :=
  funext (fun i => funext (fun j => RatQ.zero_add (A i j)))

theorem matScale_one {m n : Nat} (A : Mat m n) : matScale 1 A = A :=
  funext (fun i => funext (fun j => RatQ.one_mul (A i j)))

theorem matScale_add {m n : Nat} (c d : RatQ) (A : Mat m n) :
    matScale (c + d) A = matAdd (matScale c A) (matScale d A) :=
  funext (fun i => funext (fun j => RatQ.right_distrib c d (A i j)))

theorem matScale_matAdd {m n : Nat} (c : RatQ) (A B : Mat m n) :
    matScale c (matAdd A B) = matAdd (matScale c A) (matScale c B) :=
  funext (fun i => funext (fun j => RatQ.left_distrib c (A i j) (B i j)))

theorem matScale_matSub {m n : Nat} (c : RatQ) (A B : Mat m n) :
    matScale c (matSub A B) = matSub (matScale c A) (matScale c B) :=
  funext (fun i => funext (fun j => RatQ.mul_sub c (A i j) (B i j)))

theorem matScale_mul {m n : Nat} (c d : RatQ) (A : Mat m n) :
    matScale (c * d) A = matScale c (matScale d A) :=
  funext (fun i => funext (fun j => RatQ.mul_assoc c d (A i j)))

theorem matPow_zero {n : Nat} (T : Mat n n) : matPow T 0 = matId := rfl
theorem matPow_succ {n : Nat} (T : Mat n n) (k : Nat) :
    matPow T (k + 1) = matMul T (matPow T k) := rfl

theorem matPow_comm {n : Nat} {S T : Mat n n} (hST : matMul S T = matMul T S) (k : Nat) :
    matMul S (matPow T k) = matMul (matPow T k) S := by
  induction k with
  | zero =>
    unfold matPow
    rw [matMul_id_right, matMul_id_left]
  | succ m ih =>
    unfold matPow
    rw [← matMul_assoc, hST, matMul_assoc, ih, ← matMul_assoc]

theorem matPow_add {n : Nat} (T : Mat n n) (a b : Nat) :
    matPow T (a + b) = matMul (matPow T a) (matPow T b) := by
  induction a with
  | zero =>
    rw [Nat.zero_add, matPow_zero, matMul_id_left]
  | succ k ih =>
    rw [Nat.succ_add, matPow_succ, ih, matPow_succ, matMul_assoc]

theorem polyEvalMat_comm {n : Nat} {S T : Mat n n} (hST : matMul S T = matMul T S)
    (p : List RatQ) : matMul S (polyEvalMat p T) = matMul (polyEvalMat p T) S := by
  induction p with
  | nil =>
    unfold polyEvalMat
    rw [matMul_zero_right, matMul_zero_left]
  | cons c cs ih =>
    unfold polyEvalMat
    rw [matMul_add_right, matMul_add_left]
    rw [matMul_scale_right, matMul_id_right, matMul_scale_left, matMul_id_left]
    rw [← matMul_assoc, hST, matMul_assoc, ih, ← matMul_assoc]

theorem polyEvalMat_comm_self {n : Nat} (T : Mat n n) (p : List RatQ) :
    matMul T (polyEvalMat p T) = matMul (polyEvalMat p T) T :=
  polyEvalMat_comm rfl p

end ISPPureInit
