/-
SPDX-License-Identifier: Apache-2.0
NimbusSheaf/RatQ.lean

Self-contained Pure-Init Lean 4.36.0 constructive ordered rational field (`RatQ`),
finite sums and products (`finSum`, `finProd`, `listSum`), and exact finite-dimensional
rational vector, matrix, commutator, Frobenius-norm, and Kronecker-product algebra.

Zero Mathlib, zero external packages, zero Float, zero Classical.choice,
zero sorryAx, zero native_decide. Axioms <= {propext, Quot.sound}.
-/

namespace NimbusSheaf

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

private theorem int_mul_right_cancel {x y z : Int} (hz : z ≠ 0) (h : x * z = y * z) : x = y := by
  have hsub : (x - y) * z = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp hsub with hxy | hz0
  · omega
  · exact absurd hz0 hz

private theorem int_le_of_mul_pos_right {x y z : Int} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  have hsub : 0 ≤ (y - x) * z := by
    rw [Int.sub_mul]
    omega
  have hnonneg : 0 ≤ y - x := by
    by_cases hlt : y - x < 0
    · have hneg := Int.mul_neg_of_neg_of_pos hlt hz
      omega
    · omega
  omega

private theorem int_lt_of_mul_pos_right {x y z : Int} (hz : 0 < z) (h : x * z < y * z) : x < y := by
  have hsub : 0 < (y - x) * z := by
    rw [Int.sub_mul]
    omega
  have hpos : 0 < y - x := by
    by_cases hle : y - x ≤ 0
    · have hnp := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0 : Int) ≤ z)
      omega
    · omega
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
def zero : PreRat := ofInt 0
def one : PreRat := ofInt 1

def add (a b : PreRat) : PreRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : PreRat) : PreRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : PreRat) : PreRat := add a (neg b)

def mul (a b : PreRat) : PreRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def abs (a : PreRat) : PreRat :=
  ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

def inv (a : PreRat) : PreRat :=
  if h : a.num = 0 then zero
  else if a.num > 0 then ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩

def le (a b : PreRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : PreRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def beq (a b : PreRat) : Bool :=
  decide (a.num * (b.den : Int) = b.num * (a.den : Int))

def ble (a b : PreRat) : Bool :=
  decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

def blt (a b : PreRat) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

instance instDecidableEqv (a b : PreRat) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance instDecidableLe (a b : PreRat) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance instDecidableLt (a b : PreRat) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

theorem add_resp {a1 a2 b1 b2 : PreRat} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (add a1 b1) (add a2 b2) := by
  unfold eqv at ha hb ⊢
  unfold add
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have t1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
      = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (b1.den : Int), ← Int.mul_assoc]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (b1.den : Int) (b2.den : Int),
                Int.mul_left_comm (a1.den : Int) (b2.den : Int), ← Int.mul_assoc]
  have t2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
      = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int),
                Int.mul_left_comm (a1.den : Int) (b2.den : Int), ← Int.mul_assoc]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (a2.den : Int),
                Int.mul_left_comm (b1.den : Int) (a2.den : Int), ← Int.mul_assoc,
                Int.mul_comm (b1.den : Int) (a1.den : Int)]
  rw [t1, t2]

theorem neg_resp {a1 a2 : PreRat} (ha : eqv a1 a2) : eqv (neg a1) (neg a2) := by
  unfold eqv at ha ⊢
  unfold neg
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem mul_resp {a1 a2 b1 b2 : PreRat} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (mul a1 b1) (mul a2 b2) := by
  unfold eqv at ha hb ⊢
  unfold mul
  rw [Int.natCast_mul, Int.natCast_mul]
  calc a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm b1.num (a2.den : Int), ← Int.mul_assoc]
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (a1.den : Int) b2.num, ← Int.mul_assoc]

private theorem int_natAbs_eq_of_pos {x : Int} (h : 0 < x) : (x.natAbs : Int) = x := by
  omega

private theorem int_natAbs_eq_of_neg {x : Int} (h : x < 0) : (x.natAbs : Int) = -x := by
  omega

theorem abs_resp {a1 a2 : PreRat} (ha : eqv a1 a2) : eqv (abs a1) (abs a2) := by
  unfold eqv at ha ⊢
  unfold abs
  have hd1 : (0 : Int) < (a1.den : Int) := a1.den_int_pos
  have hd2 : (0 : Int) < (a2.den : Int) := a2.den_int_pos
  by_cases h1 : a1.num = 0
  · have h2z : a2.num * (a1.den : Int) = 0 := by rw [← ha, h1, Int.zero_mul]
    have h2 : a2.num = 0 := by
      rcases Int.mul_eq_zero.mp h2z with h20 | hd0
      · exact h20
      · exact absurd hd0 a1.den_int_ne_zero
    rw [h1, h2]
    change (0 : Int) * (a2.den : Int) = (0 : Int) * (a1.den : Int)
    rw [Int.zero_mul, Int.zero_mul]
  · by_cases hp1 : 0 < a1.num
    · have hprod : 0 < a2.num * (a1.den : Int) := by
        rw [← ha]
        exact Int.mul_pos hp1 hd2
      have hp2 : 0 < a2.num := by
        by_cases hle : a2.num ≤ 0
        · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0 : Int) ≤ (a1.den : Int))
          omega
        · omega
      rw [int_natAbs_eq_of_pos hp1, int_natAbs_eq_of_pos hp2, ha]
    · have hn1 : a1.num < 0 := by omega
      have hprod : a2.num * (a1.den : Int) < 0 := by
        rw [← ha]
        exact Int.mul_neg_of_neg_of_pos hn1 hd2
      have hn2 : a2.num < 0 := by
        by_cases hge : 0 ≤ a2.num
        · have := Int.mul_nonneg hge (by omega : (0 : Int) ≤ (a1.den : Int))
          omega
        · omega
      rw [int_natAbs_eq_of_neg hn1, int_natAbs_eq_of_neg hn2, Int.neg_mul, Int.neg_mul, ha]

theorem inv_resp {a1 a2 : PreRat} (ha : eqv a1 a2) : eqv (inv a1) (inv a2) := by
  unfold eqv at ha
  have hd1 : (0 : Int) < (a1.den : Int) := a1.den_int_pos
  have hd2 : (0 : Int) < (a2.den : Int) := a2.den_int_pos
  by_cases h1 : a1.num = 0
  · have h2z : a2.num * (a1.den : Int) = 0 := by rw [← ha, h1, Int.zero_mul]
    have h2 : a2.num = 0 := by
      rcases Int.mul_eq_zero.mp h2z with h20 | hd0
      · exact h20
      · exact absurd hd0 a1.den_int_ne_zero
    unfold inv
    rw [dite_eq_left h1, dite_eq_left h2]
    rfl
  · have h2 : a2.num ≠ 0 := by
      intro h20
      have : a1.num * (a2.den : Int) = 0 := by rw [ha, h20, Int.zero_mul]
      rcases Int.mul_eq_zero.mp this with h10 | hd0
      · exact h1 h10
      · exact a2.den_int_ne_zero hd0
    by_cases hp1 : a1.num > 0
    · have hprod : 0 < a2.num * (a1.den : Int) := by
        rw [← ha]
        exact Int.mul_pos hp1 hd2
      have hp2 : a2.num > 0 := by
        by_cases hle : a2.num ≤ 0
        · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0 : Int) ≤ (a1.den : Int))
          omega
        · omega
      unfold inv
      rw [dite_eq_right h1, ite_eq_left hp1, dite_eq_right h2, ite_eq_left hp2]
      unfold eqv
      rw [int_natAbs_eq_of_pos hp2, int_natAbs_eq_of_pos hp1]
      rw [Int.mul_comm (a1.den : Int) a2.num, Int.mul_comm (a2.den : Int) a1.num]
      exact ha.symm
    · have hn1 : a1.num < 0 := by omega
      have hprod : a2.num * (a1.den : Int) < 0 := by
        rw [← ha]
        exact Int.mul_neg_of_neg_of_pos hn1 hd2
      have hn2 : a2.num < 0 := by
        by_cases hge : 0 ≤ a2.num
        · have := Int.mul_nonneg hge (by omega : (0 : Int) ≤ (a1.den : Int))
          omega
        · omega
      have hnp2 : ¬ (a2.num > 0) := by omega
      unfold inv
      rw [dite_eq_right h1, ite_eq_right hp1, dite_eq_right h2, ite_eq_right hnp2]
      unfold eqv
      rw [int_natAbs_eq_of_neg hn2, int_natAbs_eq_of_neg hn1]
      rw [Int.neg_mul_neg, Int.neg_mul_neg]
      rw [Int.mul_comm (a1.den : Int) a2.num, Int.mul_comm (a2.den : Int) a1.num]
      exact ha.symm

theorem le_resp_imp {a1 a2 b1 b2 : PreRat} (ha : eqv a1 a2) (hb : eqv b1 b2)
    (hle : le a1 b1) : le a2 b2 := by
  unfold eqv at ha hb
  unfold le at hle ⊢
  have hpos : (0 : Int) < (a1.den : Int) * (b1.den : Int) :=
    Int.mul_pos a1.den_int_pos b1.den_int_pos
  have hmul : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
      ≤ b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt (Int.mul_pos a2.den_int_pos b2.den_int_pos))
  have hl : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
      = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (b1.den : Int), ← Int.mul_assoc]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (b1.den : Int) (b2.den : Int),
                Int.mul_left_comm (a1.den : Int) (b2.den : Int), ← Int.mul_assoc]
  have hr : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
      = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int),
                Int.mul_left_comm (a1.den : Int) (b2.den : Int), ← Int.mul_assoc]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (a2.den : Int),
                Int.mul_left_comm (b1.den : Int) (a2.den : Int), ← Int.mul_assoc,
                Int.mul_comm (b1.den : Int) (a1.den : Int)]
  rw [hl, hr] at hmul
  exact int_le_of_mul_pos_right hpos hmul

theorem lt_resp_imp {a1 a2 b1 b2 : PreRat} (ha : eqv a1 a2) (hb : eqv b1 b2)
    (hlt : lt a1 b1) : lt a2 b2 := by
  unfold eqv at ha hb
  unfold lt at hlt ⊢
  have hpos : (0 : Int) < (a1.den : Int) * (b1.den : Int) :=
    Int.mul_pos a1.den_int_pos b1.den_int_pos
  have hmul : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
      < b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) :=
    Int.mul_lt_mul_of_pos_right hlt (Int.mul_pos a2.den_int_pos b2.den_int_pos)
  have hl : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
      = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (b1.den : Int), ← Int.mul_assoc]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (b1.den : Int) (b2.den : Int),
                Int.mul_left_comm (a1.den : Int) (b2.den : Int), ← Int.mul_assoc]
  have hr : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
      = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int),
                Int.mul_left_comm (a1.den : Int) (b2.den : Int), ← Int.mul_assoc]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (a2.den : Int),
                Int.mul_left_comm (b1.den : Int) (a2.den : Int), ← Int.mul_assoc,
                Int.mul_comm (b1.den : Int) (a1.den : Int)]
  rw [hl, hr] at hmul
  exact int_lt_of_mul_pos_right hpos hmul

theorem beq_resp {a1 a2 b1 b2 : PreRat} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    beq a1 b1 = beq a2 b2 := by
  unfold beq
  have hiff : eqv a1 b1 ↔ eqv a2 b2 :=
    ⟨fun h => eqv_trans (eqv_symm ha) (eqv_trans h hb),
     fun h => eqv_trans ha (eqv_trans h (eqv_symm hb))⟩
  by_cases h1 : eqv a1 b1
  · have h2 : eqv a2 b2 := hiff.mp h1
    unfold eqv at h1 h2
    rw [decide_eq_true h1, decide_eq_true h2]
  · have h2 : ¬ eqv a2 b2 := fun hc => h1 (hiff.mpr hc)
    unfold eqv at h1 h2
    rw [decide_eq_false h1, decide_eq_false h2]

theorem ble_resp {a1 a2 b1 b2 : PreRat} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    ble a1 b1 = ble a2 b2 := by
  unfold ble
  have hiff : le a1 b1 ↔ le a2 b2 :=
    ⟨le_resp_imp ha hb, le_resp_imp (eqv_symm ha) (eqv_symm hb)⟩
  by_cases h1 : le a1 b1
  · have h2 : le a2 b2 := hiff.mp h1
    unfold le at h1 h2
    rw [decide_eq_true h1, decide_eq_true h2]
  · have h2 : ¬ le a2 b2 := fun hc => h1 (hiff.mpr hc)
    unfold le at h1 h2
    rw [decide_eq_false h1, decide_eq_false h2]

theorem blt_resp {a1 a2 b1 b2 : PreRat} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    blt a1 b1 = blt a2 b2 := by
  unfold blt
  have hiff : lt a1 b1 ↔ lt a2 b2 :=
    ⟨lt_resp_imp ha hb, lt_resp_imp (eqv_symm ha) (eqv_symm hb)⟩
  by_cases h1 : lt a1 b1
  · have h2 : lt a2 b2 := hiff.mp h1
    unfold lt at h1 h2
    rw [decide_eq_true h1, decide_eq_true h2]
  · have h2 : ¬ lt a2 b2 := fun hc => h1 (hiff.mpr hc)
    unfold lt at h1 h2
    rw [decide_eq_false h1, decide_eq_false h2]

end PreRat

def RatQ : Type := Quot PreRat.eqv

namespace RatQ

def mk (a : PreRat) : RatQ := Quot.mk PreRat.eqv a
def ofInt (n : Int) : RatQ := mk (PreRat.ofInt n)
def ofNat (n : Nat) : RatQ := mk (PreRat.ofNat n)
def mkFrac (n : Int) (d : Nat) (hd : 0 < d) : RatQ := mk ⟨n, d, hd⟩
def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1
def two : RatQ := ofInt 2
def half : RatQ := mkFrac 1 2 (by omega)

theorem sound {a b : PreRat} (h : PreRat.eqv a b) : mk a = mk b :=
  Quot.sound h

def lift {α : Sort u} (f : PreRat → α) (h : ∀ a b, PreRat.eqv a b → f a = f b) : RatQ → α :=
  Quot.lift f h

def lift₂ {α : Sort u} (f : PreRat → PreRat → α)
    (h : ∀ a1 a2 b1 b2, PreRat.eqv a1 a2 → PreRat.eqv b1 b2 → f a1 b1 = f a2 b2)
    (x y : RatQ) : α :=
  Quot.lift
    (fun a => Quot.lift (fun b => f a b) (fun b1 b2 hb => h a a b1 b2 (PreRat.eqv_refl a) hb) y)
    (fun a1 a2 ha =>
      @Quot.ind PreRat PreRat.eqv
        (fun y' =>
          Quot.lift (fun b => f a1 b) (fun b1 b2 hb => h a1 a1 b1 b2 (PreRat.eqv_refl a1) hb) y' =
          Quot.lift (fun b => f a2 b) (fun b1 b2 hb => h a2 a2 b1 b2 (PreRat.eqv_refl a2) hb) y')
        (fun b => h a1 a2 b b ha (PreRat.eqv_refl b)) y)
    x

theorem exists_rep (x : RatQ) : ∃ a : PreRat, mk a = x :=
  Quot.exists_rep x

theorem indOn {motive : RatQ → Prop} (x : RatQ) (h : ∀ a : PreRat, motive (mk a)) : motive x :=
  @Quot.ind PreRat PreRat.eqv motive h x

theorem indOn₂ {motive : RatQ → RatQ → Prop} (x y : RatQ)
    (h : ∀ a b : PreRat, motive (mk a) (mk b)) : motive x y :=
  @Quot.ind PreRat PreRat.eqv (fun x' => motive x' y)
    (fun a => @Quot.ind PreRat PreRat.eqv (fun y' => motive (mk a) y') (fun b => h a b) y) x

theorem indOn₃ {motive : RatQ → RatQ → RatQ → Prop} (x y z : RatQ)
    (h : ∀ a b c : PreRat, motive (mk a) (mk b) (mk c)) : motive x y z :=
  @Quot.ind PreRat PreRat.eqv (fun x' => motive x' y z)
    (fun a => @Quot.ind PreRat PreRat.eqv (fun y' => motive (mk a) y' z)
      (fun b => @Quot.ind PreRat PreRat.eqv (fun z' => motive (mk a) (mk b) z')
        (fun c => h a b c) z) y) x

def beq (x y : RatQ) : Bool :=
  lift₂ PreRat.beq (fun _ _ _ _ ha hb => PreRat.beq_resp ha hb) x y

def ble (x y : RatQ) : Bool :=
  lift₂ PreRat.ble (fun _ _ _ _ ha hb => PreRat.ble_resp ha hb) x y

def blt (x y : RatQ) : Bool :=
  lift₂ PreRat.blt (fun _ _ _ _ ha hb => PreRat.blt_resp ha hb) x y

theorem mk_eq_mk_iff (a b : PreRat) : mk a = mk b ↔ PreRat.eqv a b := by
  constructor
  · intro heq
    have hbeq : beq (mk a) (mk b) = true := by
      rw [heq]
      change PreRat.beq b b = true
      unfold PreRat.beq
      exact decide_eq_true (PreRat.eqv_refl b)
    change PreRat.beq a b = true at hbeq
    unfold PreRat.beq at hbeq
    exact of_decide_eq_true hbeq
  · exact sound

theorem beq_eq_true_iff (x y : RatQ) : beq x y = true ↔ x = y := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  change PreRat.beq a b = true ↔ mk a = mk b
  rw [mk_eq_mk_iff]
  unfold PreRat.beq PreRat.eqv
  exact decide_eq_true_iff

def add (x y : RatQ) : RatQ :=
  lift₂ (fun a b => mk (PreRat.add a b)) (fun _ _ _ _ ha hb => sound (PreRat.add_resp ha hb)) x y

def neg (x : RatQ) : RatQ :=
  lift (fun a => mk (PreRat.neg a)) (fun _ _ ha => sound (PreRat.neg_resp ha)) x

def sub (x y : RatQ) : RatQ := add x (neg y)

def mul (x y : RatQ) : RatQ :=
  lift₂ (fun a b => mk (PreRat.mul a b)) (fun _ _ _ _ ha hb => sound (PreRat.mul_resp ha hb)) x y

def abs (x : RatQ) : RatQ :=
  lift (fun a => mk (PreRat.abs a)) (fun _ _ ha => sound (PreRat.abs_resp ha)) x

def inv (x : RatQ) : RatQ :=
  lift (fun a => mk (PreRat.inv a)) (fun _ _ ha => sound (PreRat.inv_resp ha)) x

def div (x y : RatQ) : RatQ := mul x (inv y)

def pow (x : RatQ) : Nat → RatQ
  | 0 => one
  | n + 1 => mul (pow x n) x

def le (x y : RatQ) : Prop :=
  lift₂ PreRat.le
    (fun _ _ _ _ ha hb => propext ⟨PreRat.le_resp_imp ha hb,
                                    PreRat.le_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_symm hb)⟩)
    x y

def lt (x y : RatQ) : Prop :=
  lift₂ PreRat.lt
    (fun _ _ _ _ ha hb => propext ⟨PreRat.lt_resp_imp ha hb,
                                    PreRat.lt_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_symm hb)⟩)
    x y

theorem ble_eq_true_iff (x y : RatQ) : ble x y = true ↔ le x y := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  change PreRat.ble a b = true ↔ PreRat.le a b
  unfold PreRat.ble PreRat.le
  exact decide_eq_true_iff

theorem blt_eq_true_iff (x y : RatQ) : blt x y = true ↔ lt x y := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  change PreRat.blt a b = true ↔ PreRat.lt a b
  unfold PreRat.blt PreRat.lt
  exact decide_eq_true_iff

instance instAdd : Add RatQ := ⟨add⟩
instance instNeg : Neg RatQ := ⟨neg⟩
instance instSub : Sub RatQ := ⟨sub⟩
instance instMul : Mul RatQ := ⟨mul⟩
instance instDiv : Div RatQ := ⟨div⟩
instance instHPowNat : HPow RatQ Nat RatQ := ⟨pow⟩
instance instOfNat (n : Nat) : OfNat RatQ n := ⟨ofNat n⟩
instance instLE : LE RatQ := ⟨le⟩
instance instLT : LT RatQ := ⟨lt⟩

instance instDecidableEq : DecidableEq RatQ := fun x y =>
  if h : beq x y = true then isTrue ((beq_eq_true_iff x y).mp h)
  else isFalse (fun heq => h ((beq_eq_true_iff x y).mpr heq))

instance instDecidableLE (x y : RatQ) : Decidable (x ≤ y) :=
  if h : ble x y = true then isTrue ((ble_eq_true_iff x y).mp h)
  else isFalse (fun hle => h ((ble_eq_true_iff x y).mpr hle))

instance instDecidableLT (x y : RatQ) : Decidable (x < y) :=
  if h : blt x y = true then isTrue ((blt_eq_true_iff x y).mp h)
  else isFalse (fun hlt => h ((blt_eq_true_iff x y).mpr hlt))

-- Basic ring axioms

theorem add_comm (x y : RatQ) : x + y = y + x := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  apply sound
  unfold PreRat.eqv PreRat.add
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_comm (a.num * (b.den : Int)),
      Int.mul_comm (b.den : Int) (a.den : Int)]

theorem add_assoc (x y z : RatQ) : (x + y) + z = x + (y + z) := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  rcases exists_rep z with ⟨c, rfl⟩
  apply sound
  change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) + c.num * ((a.den * b.den : Nat) : Int))
      * ((a.den * (b.den * c.den) : Nat) : Int)
      = (a.num * ((b.den * c.den : Nat) : Int) + (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int))
      * (((a.den * b.den) * c.den : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  have hd : (a.den : Int) * ((b.den : Int) * (c.den : Int)) = (a.den : Int) * (b.den : Int) * (c.den : Int) :=
    (Int.mul_assoc _ _ _).symm
  rw [hd]
  have s1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((b.den : Int) * (c.den : Int)) :=
    Int.mul_assoc _ _ _
  have s2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
    Int.mul_right_comm _ _ _
  have s3 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) (b.den : Int), Int.mul_assoc]
  rw [s1, s2, s3, Int.add_assoc]

theorem add_left_comm (x y z : RatQ) : x + (y + z) = y + (x + z) := by
  rw [← add_assoc, add_comm x y, add_assoc]

theorem add_right_comm (x y z : RatQ) : (x + y) + z = (x + z) + y := by
  rw [add_assoc, add_comm y z, ← add_assoc]

theorem zero_add (x : RatQ) : (0 : RatQ) + x = x := by
  rcases exists_rep x with ⟨a, rfl⟩
  apply sound
  change ((0 : Int) * (a.den : Int) + a.num * (1 : Int)) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
  rw [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]

theorem add_zero (x : RatQ) : x + (0 : RatQ) = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : RatQ) : x + (-x) = (0 : RatQ) := by
  rcases exists_rep x with ⟨a, rfl⟩
  apply sound
  change (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * (1 : Int) = (0 : Int) * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem neg_add_cancel (x : RatQ) : (-x) + x = (0 : RatQ) := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (x y : RatQ) : x - y = x + (-y) := rfl

theorem sub_self (x : RatQ) : x - x = (0 : RatQ) := add_neg_cancel x

theorem sub_zero (x : RatQ) : x - (0 : RatQ) = x := by
  rcases exists_rep x with ⟨a, rfl⟩
  apply sound
  change (a.num * (1 : Int) + (-(0 : Int)) * (a.den : Int)) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  rw [Int.neg_zero, Int.zero_mul, Int.add_zero, Int.mul_one, Nat.mul_one]

theorem zero_sub (x : RatQ) : (0 : RatQ) - x = -x := by
  rw [sub_eq_add_neg, zero_add]

theorem neg_neg (x : RatQ) : -(-x) = x := by
  rcases exists_rep x with ⟨a, rfl⟩
  apply sound
  unfold PreRat.eqv PreRat.neg
  rw [Int.neg_neg]

theorem neg_zero : -(0 : RatQ) = (0 : RatQ) := by
  apply sound
  change (-(0 : Int)) * (1 : Int) = (0 : Int) * (1 : Int)
  rfl

theorem neg_add (x y : RatQ) : -(x + y) = (-x) + (-y) := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.neg
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem neg_sub (x y : RatQ) : -(x - y) = y - x := by
  rw [sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg, add_comm]

theorem add_sub_cancel (x y : RatQ) : (x + y) - y = x := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel (x y : RatQ) : (x - y) + y = x := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem eq_of_sub_eq_zero {x y : RatQ} (h : x - y = 0) : x = y := by
  calc x = (x - y) + y := (sub_add_cancel x y).symm
    _ = 0 + y := by rw [h]
    _ = y := zero_add y

theorem sub_eq_zero_iff (x y : RatQ) : x - y = 0 ↔ x = y :=
  ⟨eq_of_sub_eq_zero, fun h => by rw [h, sub_self]⟩

theorem mul_comm (x y : RatQ) : x * y = y * x := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  apply sound
  unfold PreRat.eqv PreRat.mul
  rw [Int.mul_comm a.num b.num, Int.natCast_mul, Int.natCast_mul, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem mul_assoc (x y z : RatQ) : (x * y) * z = x * (y * z) := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  rcases exists_rep z with ⟨c, rfl⟩
  apply sound
  unfold PreRat.eqv PreRat.mul
  rw [Int.mul_assoc a.num b.num c.num, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
      Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]

theorem mul_left_comm (x y z : RatQ) : x * (y * z) = y * (x * z) := by
  rw [← mul_assoc, mul_comm x y, mul_assoc]

theorem mul_right_comm (x y z : RatQ) : (x * y) * z = (x * z) * y := by
  rw [mul_assoc, mul_comm y z, ← mul_assoc]

theorem one_mul (x : RatQ) : (1 : RatQ) * x = x := by
  rcases exists_rep x with ⟨a, rfl⟩
  apply sound
  change ((1 : Int) * a.num) * (a.den : Int) = a.num * ((1 * a.den : Nat) : Int)
  rw [Int.one_mul, Nat.one_mul]

theorem mul_one (x : RatQ) : x * (1 : RatQ) = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : RatQ) : (0 : RatQ) * x = (0 : RatQ) := by
  rcases exists_rep x with ⟨a, rfl⟩
  apply sound
  change ((0 : Int) * a.num) * (1 : Int) = (0 : Int) * ((1 * a.den : Nat) : Int)
  rw [Int.zero_mul, Int.zero_mul, Int.zero_mul]

theorem mul_zero (x : RatQ) : x * (0 : RatQ) = (0 : RatQ) := by
  rw [mul_comm, zero_mul]

theorem left_distrib (x y z : RatQ) : x * (y + z) = x * y + x * z := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  rcases exists_rep z with ⟨c, rfl⟩
  apply sound
  change (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int)))
      * (((a.den * b.den) * (a.den * c.den) : Nat) : Int)
      = ((a.num * b.num) * ((a.den * c.den : Nat) : Int) + (a.num * c.num) * ((a.den * b.den : Nat) : Int))
      * ((a.den * (b.den * c.den) : Nat) : Int)
  rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have t1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
      = a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    calc a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
        = (a.num * b.num) * (c.den : Int) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) := by
            rw [← Int.mul_assoc a.num b.num (c.den : Int)]
      _ = (a.num * b.num) * ((c.den : Int) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))) := by
            rw [Int.mul_assoc]
      _ = (a.num * b.num) * (((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))) := by
            congr 1
            calc (c.den : Int) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
                = ((a.den : Int) * (b.den : Int)) * ((c.den : Int) * ((a.den : Int) * (c.den : Int))) :=
                    Int.mul_left_comm _ _ _
              _ = ((a.den : Int) * (b.den : Int)) * (((a.den : Int) * (c.den : Int)) * (c.den : Int)) := by
                    rw [Int.mul_comm (c.den : Int) ((a.den : Int) * (c.den : Int))]
              _ = ((a.den : Int) * (c.den : Int)) * (((a.den : Int) * (b.den : Int)) * (c.den : Int)) := by
                    rw [Int.mul_left_comm ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (c.den : Int))]
              _ = ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
                    rw [Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
      _ = a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
            rw [← Int.mul_assoc]
  have t2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
      = a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    calc a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))
        = (a.num * c.num) * (b.den : Int) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) := by
            rw [← Int.mul_assoc a.num c.num (b.den : Int)]
      _ = (a.num * c.num) * ((b.den : Int) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int)))) := by
            rw [Int.mul_assoc]
      _ = (a.num * c.num) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))) := by
            congr 1
            rw [Int.mul_left_comm (b.den : Int) ((a.den : Int) * (b.den : Int)),
                Int.mul_left_comm (b.den : Int) (a.den : Int) (c.den : Int)]
      _ = a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
            rw [← Int.mul_assoc]
  rw [t1, t2]

theorem right_distrib (x y z : RatQ) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : RatQ) : (-x) * y = -(x * y) := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.neg
  rw [Int.neg_mul]

theorem mul_neg (x y : RatQ) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_mul_neg (x y : RatQ) : (-x) * (-y) = x * y := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (x y z : RatQ) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, left_distrib, mul_neg]

theorem sub_mul (x y z : RatQ) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, sub_eq_add_neg, right_distrib, neg_mul]

-- Field axioms

theorem ofInt_zero : ofInt 0 = (0 : RatQ) := rfl
theorem ofInt_one : ofInt 1 = (1 : RatQ) := rfl
theorem ofNat_zero : ofNat 0 = (0 : RatQ) := rfl
theorem ofNat_one : ofNat 1 = (1 : RatQ) := rfl

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  apply sound
  change (a + b) * ((1 * 1 : Nat) : Int) = (a * (1 : Int) + b * (1 : Int)) * (1 : Int)
  omega

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply sound
  change (a * b) * ((1 * 1 : Nat) : Int) = (a * b) * (1 : Int)
  rfl

theorem ofNat_add (a b : Nat) : ofNat (a + b) = ofNat a + ofNat b := by
  change ofInt ((a + b : Nat) : Int) = ofInt (a : Int) + ofInt (b : Int)
  rw [Int.natCast_add, ofInt_add]

theorem ofNat_mul (a b : Nat) : ofNat (a * b) = ofNat a * ofNat b := by
  change ofInt ((a * b : Nat) : Int) = ofInt (a : Int) * ofInt (b : Int)
  rw [Int.natCast_mul, ofInt_mul]

theorem one_ne_zero : (1 : RatQ) ≠ (0 : RatQ) := by
  intro h
  have he := (mk_eq_mk_iff (PreRat.ofNat 1) (PreRat.ofNat 0)).mp h
  change (1 : Int) * (1 : Int) = (0 : Int) * (1 : Int) at he
  omega

theorem ofNat_ne_zero {n : Nat} (hn : n ≠ 0) : ofNat n ≠ (0 : RatQ) := by
  intro h
  have he := (mk_eq_mk_iff (PreRat.ofNat n) (PreRat.ofNat 0)).mp h
  change (n : Int) * (1 : Int) = (0 : Int) * (1 : Int) at he
  omega

theorem mul_inv_cancel {x : RatQ} (hx : x ≠ 0) : x * inv x = 1 := by
  rcases exists_rep x with ⟨a, rfl⟩
  have ha := hx
  apply sound
  have hne : a.num ≠ 0 := by
    intro h0
    apply ha
    apply sound
    change a.num * (1 : Int) = (0 : Int) * (a.den : Int)
    rw [h0, Int.zero_mul, Int.zero_mul]
  unfold PreRat.inv
  rw [dite_eq_right hne]
  by_cases hp : a.num > 0
  · rw [ite_eq_left hp]
    change (a.num * (a.den : Int)) * (1 : Int) = (1 : Int) * ((a.den * a.num.natAbs : Nat) : Int)
    have hna : (a.num.natAbs : Int) = a.num := by omega
    rw [Int.natCast_mul, hna, Int.mul_one, Int.one_mul, Int.mul_comm]
  · rw [ite_eq_right hp]
    change (a.num * (-(a.den : Int))) * (1 : Int) = (1 : Int) * ((a.den * a.num.natAbs : Nat) : Int)
    have hna : (a.num.natAbs : Int) = -a.num := by omega
    rw [Int.natCast_mul, hna, Int.mul_neg, Int.mul_neg, Int.mul_one, Int.one_mul, Int.mul_comm]

theorem inv_mul_cancel {x : RatQ} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

theorem div_eq_mul_inv (x y : RatQ) : x / y = x * inv y := rfl

theorem mul_div_cancel (x : RatQ) {y : RatQ} (hy : y ≠ 0) : (x * y) / y = x := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel hy, mul_one]

theorem div_mul_cancel (x : RatQ) {y : RatQ} (hy : y ≠ 0) : (x / y) * y = x := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hy, mul_one]

theorem mul_eq_zero {x y : RatQ} : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  change mk (PreRat.mul a b) = mk (PreRat.ofNat 0) ↔
    mk a = mk (PreRat.ofNat 0) ∨ mk b = mk (PreRat.ofNat 0)
  rw [mk_eq_mk_iff, mk_eq_mk_iff, mk_eq_mk_iff]
  change (a.num * b.num) * (1 : Int) = (0 : Int) * ((a.den * b.den : Nat) : Int)
    ↔ a.num * (1 : Int) = (0 : Int) * (a.den : Int) ∨ b.num * (1 : Int) = (0 : Int) * (b.den : Int)
  rw [Int.mul_one, Int.mul_one, Int.mul_one, Int.zero_mul, Int.zero_mul, Int.zero_mul]
  exact Int.mul_eq_zero

theorem mul_ne_zero {x y : RatQ} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp h with hx0 | hy0
  · exact hx hx0
  · exact hy hy0

-- Power laws

theorem pow_zero (x : RatQ) : x ^ (0 : Nat) = 1 := rfl
theorem pow_succ (x : RatQ) (n : Nat) : x ^ (n + 1) = (x ^ n) * x := rfl
theorem pow_one (x : RatQ) : x ^ (1 : Nat) = x := one_mul x
theorem pow_two (x : RatQ) : x ^ (2 : Nat) = x * x := by
  change (1 * x) * x = x * x
  rw [one_mul]

theorem one_pow (n : Nat) : (1 : RatQ) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, one_mul]

theorem zero_pow {n : Nat} (hn : n ≠ 0) : (0 : RatQ) ^ n = 0 := by
  cases n with
  | zero => exact absurd rfl hn
  | succ k => rw [pow_succ, mul_zero]

theorem pow_add (x : RatQ) (m n : Nat) : x ^ (m + n) = (x ^ m) * (x ^ n) := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem mul_pow (x y : RatQ) (n : Nat) : (x * y) ^ n = (x ^ n) * (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_mul]
  | succ k ih =>
      rw [pow_succ, pow_succ, pow_succ, ih]
      calc (x ^ k * y ^ k) * (x * y)
          = x ^ k * (y ^ k * (x * y)) := mul_assoc _ _ _
        _ = x ^ k * (x * (y ^ k * y)) := by rw [mul_left_comm (y ^ k) x y]
        _ = (x ^ k * x) * (y ^ k * y) := (mul_assoc _ _ _).symm

-- Order laws

theorem le_refl (x : RatQ) : x ≤ x := by
  rcases exists_rep x with ⟨a, rfl⟩
  change PreRat.le a a
  unfold PreRat.le
  exact Int.le_refl _

theorem le_trans {x y z : RatQ} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  rcases exists_rep z with ⟨c, rfl⟩
  have hab := hxy
  have hbc := hyz
  change PreRat.le a b at hab
  change PreRat.le b c at hbc
  change PreRat.le a c
  unfold PreRat.le at hab hbc ⊢
  have h1 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have p1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_int_pos)
    have p2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
      Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_int_pos)
    rw [Int.mul_right_comm a.num (c.den : Int) (b.den : Int)]
    rw [Int.mul_right_comm b.num (a.den : Int) (c.den : Int)] at p1
    rw [Int.mul_right_comm c.num (a.den : Int) (b.den : Int)]
    exact Int.le_trans p1 p2
  have hsub : 0 ≤ (c.num * (a.den : Int) - a.num * (c.den : Int)) * (b.den : Int) := by
    rw [Int.sub_mul]
    omega
  by_cases hlt : c.num * (a.den : Int) - a.num * (c.den : Int) < 0
  · have hneg := Int.mul_neg_of_neg_of_pos hlt b.den_int_pos
    omega
  · omega

theorem le_antisymm {x y : RatQ} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  have hab := hxy
  have hba := hyx
  apply sound
  change PreRat.le a b at hab
  change PreRat.le b a at hba
  unfold PreRat.le at hab hba
  unfold PreRat.eqv
  exact Int.le_antisymm hab hba

theorem le_total (x y : RatQ) : x ≤ y ∨ y ≤ x := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  change PreRat.le a b ∨ PreRat.le b a
  unfold PreRat.le
  exact Int.le_total _ _

theorem lt_irrefl (x : RatQ) : ¬ (x < x) := by
  rcases exists_rep x with ⟨a, rfl⟩
  intro h
  change PreRat.lt a a at h
  unfold PreRat.lt at h
  omega

theorem le_of_lt {x y : RatQ} (h : x < y) : x ≤ y := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  have hab := h
  change PreRat.lt a b at hab
  change PreRat.le a b
  unfold PreRat.lt at hab
  unfold PreRat.le
  exact Int.le_of_lt hab

theorem ne_of_lt {x y : RatQ} (h : x < y) : x ≠ y := by
  intro heq
  rw [heq] at h
  exact lt_irrefl y h

theorem ne_of_gt {x y : RatQ} (h : y < x) : x ≠ y :=
  fun heq => ne_of_lt h heq.symm

theorem lt_of_le_of_lt {x y z : RatQ} (hxy : x ≤ y) (hyz : y < z) : x < z := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  rcases exists_rep z with ⟨c, rfl⟩
  have hab := hxy
  have hbc := hyz
  change PreRat.le a b at hab
  change PreRat.lt b c at hbc
  change PreRat.lt a c
  unfold PreRat.le at hab
  unfold PreRat.lt at hbc ⊢
  have p1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt c.den_int_pos)
  have p2 : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc a.den_int_pos
  rw [Int.mul_right_comm b.num (a.den : Int) (c.den : Int)] at p1
  have h1 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_right_comm a.num (c.den : Int) (b.den : Int),
        Int.mul_right_comm c.num (a.den : Int) (b.den : Int)]
    exact Int.lt_of_le_of_lt p1 p2
  have hsub : 0 < (c.num * (a.den : Int) - a.num * (c.den : Int)) * (b.den : Int) := by
    rw [Int.sub_mul]
    omega
  by_cases hle : c.num * (a.den : Int) - a.num * (c.den : Int) ≤ 0
  · have hnp := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt b.den_int_pos)
    omega
  · omega

theorem lt_of_lt_of_le {x y z : RatQ} (hxy : x < y) (hyz : y ≤ z) : x < z := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  rcases exists_rep z with ⟨c, rfl⟩
  have hab := hxy
  have hbc := hyz
  change PreRat.lt a b at hab
  change PreRat.le b c at hbc
  change PreRat.lt a c
  unfold PreRat.lt at hab ⊢
  unfold PreRat.le at hbc
  have p1 : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab c.den_int_pos
  have p2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt a.den_int_pos)
  rw [Int.mul_right_comm b.num (a.den : Int) (c.den : Int)] at p1
  have h1 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_right_comm a.num (c.den : Int) (b.den : Int),
        Int.mul_right_comm c.num (a.den : Int) (b.den : Int)]
    exact Int.lt_of_lt_of_le p1 p2
  have hsub : 0 < (c.num * (a.den : Int) - a.num * (c.den : Int)) * (b.den : Int) := by
    rw [Int.sub_mul]
    omega
  by_cases hle : c.num * (a.den : Int) - a.num * (c.den : Int) ≤ 0
  · have hnp := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt b.den_int_pos)
    omega
  · omega

theorem lt_trans {x y z : RatQ} (hxy : x < y) (hyz : y < z) : x < z :=
  lt_of_lt_of_le hxy (le_of_lt hyz)

theorem not_lt_of_le {x y : RatQ} (h : x ≤ y) : ¬ (y < x) := by
  intro hlt
  exact lt_irrefl x (lt_of_le_of_lt h hlt)

theorem le_of_not_lt {x y : RatQ} (h : ¬ (y < x)) : x ≤ y := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  have hnt := h
  change ¬ PreRat.lt b a at hnt
  change PreRat.le a b
  unfold PreRat.lt at hnt
  unfold PreRat.le
  omega

theorem lt_of_not_le {x y : RatQ} (h : ¬ (y ≤ x)) : x < y := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  have hnl := h
  change ¬ PreRat.le b a at hnl
  change PreRat.lt a b
  unfold PreRat.le at hnl
  unfold PreRat.lt
  omega

theorem lt_iff_le_and_ne (x y : RatQ) : x < y ↔ x ≤ y ∧ x ≠ y := by
  constructor
  · intro h
    exact ⟨le_of_lt h, ne_of_lt h⟩
  · rintro ⟨hle, hne⟩
    apply lt_of_not_le
    intro hyx
    exact hne (le_antisymm hle hyx)

theorem add_le_add_right {x y : RatQ} (h : x ≤ y) (z : RatQ) : x + z ≤ y + z := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  rcases exists_rep z with ⟨c, rfl⟩
  have hab := h
  change PreRat.le a b at hab
  change PreRat.le (PreRat.add a c) (PreRat.add b c)
  unfold PreRat.le at hab ⊢
  unfold PreRat.add
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a.num * (c.den : Int) * ((b.den : Int) * (c.den : Int))
      ≤ b.num * (c.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hcc : (0 : Int) ≤ (c.den : Int) * (c.den : Int) :=
      Int.le_of_lt (Int.mul_pos c.den_int_pos c.den_int_pos)
    have hm := Int.mul_le_mul_of_nonneg_right hab hcc
    have hl : a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int))
        = a.num * (c.den : Int) * ((b.den : Int) * (c.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (b.den : Int) (c.den : Int), ← Int.mul_assoc]
    have hr : b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int))
        = b.num * (c.den : Int) * ((a.den : Int) * (c.den : Int)) := by
      rw [Int.mul_assoc, Int.mul_left_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    rw [hl, hr] at hm
    exact hm
  have h2 : c.num * (a.den : Int) * ((b.den : Int) * (c.den : Int))
      = c.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_left_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
  rw [h2]
  exact Int.add_le_add_right h1 _

theorem add_le_add_left {x y : RatQ} (h : x ≤ y) (z : RatQ) : z + x ≤ z + y := by
  rw [add_comm z x, add_comm z y]
  exact add_le_add_right h z

theorem add_le_add {a b c d : RatQ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_right {x y : RatQ} (h : x < y) (z : RatQ) : x + z < y + z := by
  have hle : x + z ≤ y + z := add_le_add_right (le_of_lt h) z
  have hne : x + z ≠ y + z := by
    intro heq
    have hxy : x = y := by
      calc x = (x + z) - z := (add_sub_cancel x z).symm
        _ = (y + z) - z := by rw [heq]
        _ = y := add_sub_cancel y z
    exact ne_of_lt h hxy
  exact (lt_iff_le_and_ne _ _).mpr ⟨hle, hne⟩

theorem add_lt_add_left {x y : RatQ} (h : x < y) (z : RatQ) : z + x < z + y := by
  rw [add_comm z x, add_comm z y]
  exact add_lt_add_right h z

theorem add_pos_of_pos_of_nonneg {x y : RatQ} (hx : 0 < x) (hy : 0 ≤ y) : 0 < x + y := by
  have h1 : x ≤ x + y := by
    have h := add_le_add_left hy x
    rw [add_zero] at h
    exact h
  exact lt_of_lt_of_le hx h1

theorem add_pos_of_nonneg_of_pos {x y : RatQ} (hx : 0 ≤ x) (hy : 0 < y) : 0 < x + y := by
  rw [add_comm]
  exact add_pos_of_pos_of_nonneg hy hx

theorem add_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  calc (0 : RatQ) = 0 + 0 := (add_zero 0).symm
    _ ≤ x + y := add_le_add hx hy

theorem sub_nonneg_iff (x y : RatQ) : (0 : RatQ) ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    have := add_le_add_right h y
    rw [zero_add, sub_add_cancel] at this
    exact this
  · intro h
    have := add_le_add_right h (-y)
    rw [add_neg_cancel] at this
    exact this

theorem sub_pos_iff (x y : RatQ) : (0 : RatQ) < x - y ↔ y < x := by
  constructor
  · intro h
    have := add_lt_add_right h y
    rw [zero_add, sub_add_cancel] at this
    exact this
  · intro h
    have := add_lt_add_right h (-y)
    rw [add_neg_cancel] at this
    exact this

theorem neg_le_neg {x y : RatQ} (h : x ≤ y) : -y ≤ -x := by
  have h1 : 0 ≤ y - x := (sub_nonneg_iff y x).mpr h
  have h2 := add_le_add_left h1 (-y)
  rw [add_zero, sub_eq_add_neg, ← add_assoc, neg_add_cancel, zero_add] at h2
  exact h2

theorem neg_pos_of_neg {x : RatQ} (h : x < 0) : 0 < -x := by
  have := (sub_pos_iff 0 x).mpr h
  rw [zero_sub] at this
  exact this

theorem mul_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  have ha := hx
  have hb := hy
  change (0 : Int) * (a.den : Int) ≤ a.num * (1 : Int) at ha
  change (0 : Int) * (b.den : Int) ≤ b.num * (1 : Int) at hb
  change (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.num) * (1 : Int)
  rw [Int.zero_mul, Int.mul_one] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem mul_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  rcases exists_rep x with ⟨a, rfl⟩
  rcases exists_rep y with ⟨b, rfl⟩
  have ha := hx
  have hb := hy
  change (0 : Int) * (a.den : Int) < a.num * (1 : Int) at ha
  change (0 : Int) * (b.den : Int) < b.num * (1 : Int) at hb
  change (0 : Int) * ((a.den * b.den : Nat) : Int) < (a.num * b.num) * (1 : Int)
  rw [Int.zero_mul, Int.mul_one] at ha hb ⊢
  exact Int.mul_pos ha hb

theorem mul_le_mul_of_nonneg_left {x y z : RatQ} (h : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y := by
  apply (sub_nonneg_iff _ _).mp
  rw [← mul_sub]
  exact mul_nonneg hz ((sub_nonneg_iff y x).mpr h)

theorem mul_le_mul_of_nonneg_right {x y z : RatQ} (h : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  rw [mul_comm x z, mul_comm y z]
  exact mul_le_mul_of_nonneg_left h hz

theorem mul_lt_mul_of_pos_left {x y z : RatQ} (h : x < y) (hz : 0 < z) : z * x < z * y := by
  apply (sub_pos_iff _ _).mp
  rw [← mul_sub]
  exact mul_pos hz ((sub_pos_iff y x).mpr h)

theorem mul_lt_mul_of_pos_right {x y z : RatQ} (h : x < y) (hz : 0 < z) : x * z < y * z := by
  rw [mul_comm x z, mul_comm y z]
  exact mul_lt_mul_of_pos_left h hz

theorem sq_nonneg (x : RatQ) : (0 : RatQ) ≤ x * x := by
  rcases le_total 0 x with h | h
  · exact mul_nonneg h h
  · have hn : 0 ≤ -x := by
      have := neg_le_neg h
      rw [neg_zero] at this
      exact this
    rw [← neg_mul_neg x x]
    exact mul_nonneg hn hn

theorem sq_pos_of_ne_zero {x : RatQ} (hx : x ≠ 0) : (0 : RatQ) < x * x := by
  have hle := sq_nonneg x
  have hne : (0 : RatQ) ≠ x * x := by
    intro h0
    rcases mul_eq_zero.mp h0.symm with h | h
    · exact hx h
    · exact hx h
  exact (lt_iff_le_and_ne 0 (x * x)).mpr ⟨hle, hne⟩

theorem sq_eq_zero_iff (x : RatQ) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · exact h1
    · exact h2
  · intro h
    rw [h, zero_mul]

theorem zero_lt_one : (0 : RatQ) < (1 : RatQ) := by
  change (0 : Int) * (1 : Int) < (1 : Int) * (1 : Int)
  omega

theorem zero_le_one : (0 : RatQ) ≤ (1 : RatQ) := le_of_lt zero_lt_one

theorem inv_pos {x : RatQ} (hx : 0 < x) : 0 < inv x := by
  have hne : x ≠ 0 := ne_of_gt hx
  apply lt_of_not_le
  intro hle
  have hmul : x * inv x ≤ x * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt hx)
  rw [mul_inv_cancel hne, mul_zero] at hmul
  exact not_lt_of_le hmul zero_lt_one

theorem div_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x / y :=
  mul_nonneg hx (le_of_lt (inv_pos hy))

theorem div_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x / y :=
  mul_pos hx (inv_pos hy)

theorem le_of_mul_pos_right {x y z : RatQ} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  have hm := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hz))
  rw [mul_assoc, mul_inv_cancel (ne_of_gt hz), mul_one,
      mul_assoc, mul_inv_cancel (ne_of_gt hz), mul_one] at hm
  exact hm

theorem lt_of_mul_pos_right {x y z : RatQ} (hz : 0 < z) (h : x * z < y * z) : x < y := by
  have hm := mul_lt_mul_of_pos_right h (inv_pos hz)
  rw [mul_assoc, mul_inv_cancel (ne_of_gt hz), mul_one,
      mul_assoc, mul_inv_cancel (ne_of_gt hz), mul_one] at hm
  exact hm

theorem abs_nonneg (x : RatQ) : (0 : RatQ) ≤ abs x := by
  rcases exists_rep x with ⟨a, rfl⟩
  change (0 : Int) * (a.den : Int) ≤ (a.num.natAbs : Int) * (1 : Int)
  rw [Int.zero_mul, Int.mul_one]
  exact Int.natCast_nonneg a.num.natAbs

theorem le_abs_self (x : RatQ) : x ≤ abs x := by
  rcases exists_rep x with ⟨a, rfl⟩
  change PreRat.le a (PreRat.abs a)
  unfold PreRat.le PreRat.abs
  have h1 : a.num ≤ (a.num.natAbs : Int) := by omega
  exact Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt a.den_int_pos)

theorem neg_le_abs_self (x : RatQ) : -x ≤ abs x := by
  rcases exists_rep x with ⟨a, rfl⟩
  change PreRat.le (PreRat.neg a) (PreRat.abs a)
  unfold PreRat.le PreRat.neg PreRat.abs
  have h1 : -a.num ≤ (a.num.natAbs : Int) := by omega
  exact Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt a.den_int_pos)

theorem pow_nonneg {x : RatQ} (hx : 0 ≤ x) (n : Nat) : (0 : RatQ) ≤ x ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact zero_le_one
  | succ k ih => rw [pow_succ]; exact mul_nonneg ih hx

theorem pow_pos {x : RatQ} (hx : 0 < x) (n : Nat) : (0 : RatQ) < x ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact zero_lt_one
  | succ k ih => rw [pow_succ]; exact mul_pos ih hx

theorem pow_le_pow_left {x y : RatQ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    x ^ n ≤ y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact le_refl 1
  | succ k ih =>
      rw [pow_succ, pow_succ]
      have hy : 0 ≤ y := le_trans hx hxy
      exact le_trans (mul_le_mul_of_nonneg_right ih hx)
                     (mul_le_mul_of_nonneg_left hxy (pow_nonneg hy k))

theorem pow_lt_pow_left {x y : RatQ} (hx : 0 ≤ x) (hxy : x < y) {n : Nat} (hn : 0 < n) :
    x ^ n < y ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          rw [pow_one, pow_one]
          exact hxy
      | succ m =>
          have ih' := ih (Nat.zero_lt_succ m)
          rw [pow_succ, pow_succ]
          have hy : 0 < y := lt_of_le_of_lt hx hxy
          have h1 : x ^ (m + 1) * x ≤ y ^ (m + 1) * x :=
            mul_le_mul_of_nonneg_right (le_of_lt ih') hx
          have h2 : y ^ (m + 1) * x < y ^ (m + 1) * y :=
            mul_lt_mul_of_pos_left hxy (pow_pos hy (m + 1))
          exact lt_of_le_of_lt h1 h2

/-- Constructive rational Bernoulli inequality: for `0 ≤ h` and all `k : Nat`,
`(1 : RatQ) + ofNat k * h ≤ (1 + h) ^ k`. -/
theorem bernoulli_ineq {h : RatQ} (hh : 0 ≤ h) (k : Nat) :
    (1 : RatQ) + ofNat k * h ≤ ((1 : RatQ) + h) ^ k := by
  induction k with
  | zero =>
      rw [pow_zero, ofNat_zero, zero_mul, add_zero]
      exact le_refl 1
  | succ m ih =>
      rw [pow_succ]
      have h1h : 0 ≤ (1 : RatQ) + h := add_nonneg zero_le_one hh
      have hstep : ((1 : RatQ) + ofNat m * h) * ((1 : RatQ) + h) ≤ ((1 : RatQ) + h) ^ m * ((1 : RatQ) + h) :=
        mul_le_mul_of_nonneg_right ih h1h
      have hexp : ((1 : RatQ) + ofNat m * h) * ((1 : RatQ) + h)
          = ((1 : RatQ) + ofNat (m + 1) * h) + ofNat m * (h * h) := by
        rw [ofNat_add, ofNat_one, right_distrib (ofNat m) (1 : RatQ) h, one_mul]
        rw [right_distrib (1 : RatQ) (ofNat m * h) ((1 : RatQ) + h),
            left_distrib (1 : RatQ) (1 : RatQ) h,
            left_distrib (ofNat m * h) (1 : RatQ) h,
            one_mul, one_mul, mul_one, mul_assoc (ofNat m) h h]
        calc (1 + h) + (ofNat m * h + ofNat m * (h * h))
            = 1 + (h + (ofNat m * h + ofNat m * (h * h))) := add_assoc _ _ _
          _ = 1 + ((ofNat m * h + h) + ofNat m * (h * h)) := by
                rw [← add_assoc h (ofNat m * h), add_comm h (ofNat m * h)]
          _ = (1 + (ofNat m * h + h)) + ofNat m * (h * h) := (add_assoc _ _ _).symm
      have hm_nn : (0 : RatQ) ≤ ofNat m := by
        change (0 : Int) * (1 : Int) ≤ (m : Int) * (1 : Int)
        omega
      have hsq : (0 : RatQ) ≤ ofNat m * (h * h) := mul_nonneg hm_nn (sq_nonneg h)
      have hbase : (1 : RatQ) + ofNat (m + 1) * h
          ≤ ((1 : RatQ) + ofNat (m + 1) * h) + ofNat m * (h * h) := by
        calc (1 : RatQ) + ofNat (m + 1) * h
            = ((1 : RatQ) + ofNat (m + 1) * h) + 0 := (add_zero _).symm
          _ ≤ ((1 : RatQ) + ofNat (m + 1) * h) + ofNat m * (h * h) := add_le_add_left hsq _
      rw [← hexp] at hbase
      exact le_trans hbase hstep

/-- Archimedean property for `RatQ`: for any `x : RatQ`, there exists `n : Nat` with `x < ofNat n`. -/
theorem exists_nat_gt (x : RatQ) : ∃ n : Nat, x < ofNat n := by
  rcases exists_rep x with ⟨a, rfl⟩
  refine ⟨a.num.natAbs + 1, ?_⟩
  change a.num * (1 : Int) < ((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int)
  have hdp := a.den_pos
  have hle : a.num ≤ (a.num.natAbs : Int) := by omega
  have h1 : (a.num.natAbs : Int) < ((a.num.natAbs + 1 : Nat) : Int) := by omega
  have h2 : ((a.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int) := by
    have : (1 : Int) ≤ (a.den : Int) := by omega
    exact Int.mul_le_mul_of_nonneg_left this (by omega)
  omega

end RatQ

-- ============================================================================
-- Finite Sums, Finite Products, and List Sums over RatQ
-- ============================================================================

def listSum : List RatQ → RatQ
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_nil : listSum [] = 0 := rfl
theorem listSum_cons (x : RatQ) (xs : List RatQ) : listSum (x :: xs) = x + listSum xs := rfl

theorem listSum_append (xs ys : List RatQ) : listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => rw [List.nil_append, listSum_nil, RatQ.zero_add]
  | cons x t ih => rw [List.cons_append, listSum_cons, listSum_cons, ih, RatQ.add_assoc]

theorem listSum_map_mul_left (c : RatQ) (xs : List α) (f : α → RatQ) :
    listSum (xs.map (fun a => c * f a)) = c * listSum (xs.map f) := by
  induction xs with
  | nil => rw [List.map_nil, List.map_nil, listSum_nil, RatQ.mul_zero]
  | cons x t ih =>
      rw [List.map_cons, List.map_cons, listSum_cons, listSum_cons, ih, RatQ.left_distrib]

theorem listSum_map_mul_right (c : RatQ) (xs : List α) (f : α → RatQ) :
    listSum (xs.map (fun a => f a * c)) = listSum (xs.map f) * c := by
  induction xs with
  | nil => rw [List.map_nil, List.map_nil, listSum_nil, RatQ.zero_mul]
  | cons x t ih =>
      rw [List.map_cons, List.map_cons, listSum_cons, listSum_cons, ih, RatQ.right_distrib]

def finSum : (n : Nat) → (Fin n → RatQ) → RatQ
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

def finProd : (n : Nat) → (Fin n → RatQ) → RatQ
  | 0, _ => 1
  | n + 1, f => finProd n (fun i => f i.castSucc) * f (Fin.last n)

theorem finSum_zero (f : Fin 0 → RatQ) : finSum 0 f = 0 := rfl

theorem finSum_succ (n : Nat) (f : Fin (n + 1) → RatQ) :
    finSum (n + 1) f = finSum n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem finProd_zero (f : Fin 0 → RatQ) : finProd 0 f = 1 := rfl

theorem finProd_succ (n : Nat) (f : Fin (n + 1) → RatQ) :
    finProd (n + 1) f = finProd n (fun i => f i.castSucc) * f (Fin.last n) := rfl

theorem finSum_congr (n : Nat) {f g : Fin n → RatQ} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [finSum_succ, finSum_succ, ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finProd_congr (n : Nat) {f g : Fin n → RatQ} (h : ∀ i, f i = g i) :
    finProd n f = finProd n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [finProd_succ, finProd_succ, ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_const_zero (n : Nat) : finSum n (fun _ => (0 : RatQ)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [finSum_succ, ih, RatQ.add_zero]

theorem finSum_add (n : Nat) (f g : Fin n → RatQ) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, finSum_zero, RatQ.add_zero]
  | succ k ih =>
      rw [finSum_succ, finSum_succ, finSum_succ, ih]
      calc (finSum k (fun i => f i.castSucc) + finSum k (fun i => g i.castSucc))
            + (f (Fin.last k) + g (Fin.last k))
          = finSum k (fun i => f i.castSucc)
            + (finSum k (fun i => g i.castSucc) + (f (Fin.last k) + g (Fin.last k))) := RatQ.add_assoc _ _ _
        _ = finSum k (fun i => f i.castSucc)
            + (f (Fin.last k) + (finSum k (fun i => g i.castSucc) + g (Fin.last k))) := by
              rw [RatQ.add_left_comm (finSum k (fun i => g i.castSucc)) (f (Fin.last k)) (g (Fin.last k))]
        _ = (finSum k (fun i => f i.castSucc) + f (Fin.last k))
            + (finSum k (fun i => g i.castSucc) + g (Fin.last k)) := (RatQ.add_assoc _ _ _).symm

theorem finSum_neg (n : Nat) (f : Fin n → RatQ) :
    finSum n (fun i => -f i) = -(finSum n f) := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, RatQ.neg_zero]
  | succ k ih => rw [finSum_succ, finSum_succ, ih, RatQ.neg_add]

theorem finSum_sub (n : Nat) (f g : Fin n → RatQ) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  rw [finSum_congr n (fun i => RatQ.sub_eq_add_neg (f i) (g i)), finSum_add, finSum_neg]
  rfl

theorem finSum_mul_left (n : Nat) (c : RatQ) (f : Fin n → RatQ) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, RatQ.mul_zero]
  | succ k ih => rw [finSum_succ, finSum_succ, RatQ.left_distrib, ih]

theorem finSum_mul_right (n : Nat) (c : RatQ) (f : Fin n → RatQ) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, RatQ.zero_mul]
  | succ k ih => rw [finSum_succ, finSum_succ, RatQ.right_distrib, ih]

theorem finSum_comm (m n : Nat) (f : Fin m → Fin n → RatQ) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
      rw [finSum_zero]
      have h : finSum n (fun j => finSum 0 (fun i => f i j)) = finSum n (fun _ => (0 : RatQ)) :=
        finSum_congr n (fun _ => rfl)
      rw [h, finSum_const_zero]
  | succ k ih =>
      rw [finSum_succ, ih]
      have h : finSum n (fun j => finSum (k + 1) (fun i => f i j))
          = finSum n (fun j => finSum k (fun i => f i.castSucc j) + f (Fin.last k) j) :=
        finSum_congr n (fun _ => rfl)
      rw [h, finSum_add]

theorem finSum_mul_finSum (m n : Nat) (f : Fin m → RatQ) (g : Fin n → RatQ) :
    finSum m f * finSum n g = finSum m (fun i => finSum n (fun j => f i * g j)) := by
  rw [finSum_mul_right]
  exact finSum_congr m (fun i => finSum_mul_left n (f i) g)

theorem finSum_nonneg (n : Nat) {f : Fin n → RatQ} (h : ∀ i, (0 : RatQ) ≤ f i) :
    (0 : RatQ) ≤ finSum n f := by
  induction n with
  | zero => exact RatQ.le_refl 0
  | succ k ih =>
      rw [finSum_succ]
      exact RatQ.add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_eq_zero_of_nonneg (n : Nat) {f : Fin n → RatQ}
    (hnn : ∀ i, (0 : RatQ) ≤ f i) (hz : finSum n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
      rw [finSum_succ] at hz
      have hsum_nn : (0 : RatQ) ≤ finSum k (fun i => f i.castSucc) :=
        finSum_nonneg k (fun i => hnn i.castSucc)
      have hlast_nn : (0 : RatQ) ≤ f (Fin.last k) := hnn (Fin.last k)
      have hlast_le : f (Fin.last k) ≤ 0 := by
        have hle := RatQ.add_le_add_right hsum_nn (f (Fin.last k))
        rw [RatQ.zero_add, hz] at hle
        exact hle
      have hlast_eq : f (Fin.last k) = 0 := RatQ.le_antisymm hlast_le hlast_nn
      have hsum_eq : finSum k (fun i => f i.castSucc) = 0 := by
        rw [hlast_eq, RatQ.add_zero] at hz
        exact hz
      have hprev := ih (fun i => hnn i.castSucc) hsum_eq
      intro i
      by_cases hlt : i.val < k
      · have heq : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
        rw [heq]
        exact hprev ⟨i.val, hlt⟩
      · have heq : i = Fin.last k := Fin.ext (by have := i.isLt; change i.val = k; omega)
        rw [heq]
        exact hlast_eq

theorem finSum_ite_eq (n : Nat) (k : Fin n) (f : Fin n → RatQ) :
    finSum n (fun i => if i = k then f i else 0) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
      rw [finSum_succ]
      by_cases hk : k.val < m
      · have hk_eq : k = Fin.castSucc ⟨k.val, hk⟩ := Fin.ext rfl
        have hne_last : Fin.last m ≠ k := by
          intro hc
          have hv := congrArg Fin.val hc
          change m = k.val at hv
          omega
        rw [ite_eq_right hne_last, RatQ.add_zero]
        have hcongr : finSum m (fun i => if i.castSucc = k then f i.castSucc else 0)
            = finSum m (fun i => if i = ⟨k.val, hk⟩ then f i.castSucc else 0) := by
          apply finSum_congr m
          intro i
          have hiff : i.castSucc = k ↔ i = ⟨k.val, hk⟩ := by
            constructor
            · intro h1; exact Fin.ext (by have hv := congrArg Fin.val h1; exact hv)
            · intro h1; exact Fin.ext (by have hv := congrArg Fin.val h1; exact hv)
          by_cases hi : i = ⟨k.val, hk⟩
          · rw [ite_eq_left (hiff.mpr hi), ite_eq_left hi]
          · rw [ite_eq_right (fun h => hi (hiff.mp h)), ite_eq_right hi]
        rw [hcongr, ih ⟨k.val, hk⟩ (fun i => f i.castSucc)]
        rw [← hk_eq]
      · have hk_eq : k = Fin.last m := Fin.ext (by have := k.isLt; change k.val = m; omega)
        rw [hk_eq, ite_eq_left rfl]
        have hz : finSum m (fun i => if i.castSucc = Fin.last m then f i.castSucc else 0)
            = finSum m (fun _ => (0 : RatQ)) := by
          apply finSum_congr m
          intro i
          have hne : i.castSucc ≠ Fin.last m := by
            intro hc
            have hv := congrArg Fin.val hc
            have hi := i.isLt
            change i.val = m at hv
            omega
          rw [ite_eq_right hne]
        rw [hz, finSum_const_zero, RatQ.zero_add]

theorem finSum_ite_eq' (n : Nat) (k : Fin n) (f : Fin n → RatQ) :
    finSum n (fun i => if k = i then f i else 0) = f k := by
  have hc : finSum n (fun i => if k = i then f i else 0)
      = finSum n (fun i => if i = k then f i else 0) := by
    apply finSum_congr n
    intro i
    by_cases h : i = k
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (fun hs => h hs.symm), ite_eq_right h]
  rw [hc, finSum_ite_eq]

/-- Split a finite sum over `Fin (a + b)` into `Fin a` plus `Fin b`. -/
theorem finSum_add_split (a b : Nat) (f : Fin (a + b) → RatQ) :
    finSum (a + b) f
      = finSum a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩)
      + finSum b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
      rw [finSum_zero, RatQ.add_zero]
      exact finSum_congr a (fun _ => rfl)
  | succ k ih =>
      change finSum ((a + k) + 1) f = _
      rw [finSum_succ, ih (fun i => f i.castSucc), finSum_succ, RatQ.add_assoc]
      rfl

theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin m → RatQ) :
    finSum m f = finSum n (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h
  rfl

/-- Exact bijection sum identity: summing over `Fin (m * n)` equals the double sum over
`Fin m` and `Fin n` under row-major encoding `i * n + j`. -/
theorem finSum_mul_split (m n : Nat) (f : Fin (m * n) → RatQ) :
    finSum (m * n) f
      = finSum m (fun i => finSum n (fun j =>
          f ⟨i.val * n + j.val, by
              have h1 : i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
              have h2 : i.val * n + n = (i.val + 1) * n := by
                rw [Nat.add_mul, Nat.one_mul]
              have h3 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n i.isLt
              omega⟩)) := by
  induction m with
  | zero =>
      rw [finSum_cast (Nat.zero_mul n) f]
      rfl
  | succ k ih =>
      have hmul : (k + 1) * n = k * n + n := by rw [Nat.add_mul, Nat.one_mul]
      rw [finSum_cast hmul f, finSum_add_split (k * n) n]
      rw [ih (fun idx => f ⟨idx.val, by
            have := idx.isLt
            have hle : k * n ≤ (k + 1) * n := Nat.mul_le_mul_right n (Nat.le_succ k)
            omega⟩)]
      rw [finSum_succ]
      rfl

-- ============================================================================
-- Exact Finite-Dimensional Rational Vector, Matrix, & Kronecker Algebra
-- ============================================================================

abbrev Vec (n : Nat) : Type := Fin n → RatQ
abbrev Mat (m n : Nat) : Type := Fin m → Fin n → RatQ

def vecZero (n : Nat) : Vec n := fun _ => 0
def vecAdd {n : Nat} (x y : Vec n) : Vec n := fun i => x i + y i
def vecSub {n : Nat} (x y : Vec n) : Vec n := fun i => x i - y i
def vecNeg {n : Nat} (x : Vec n) : Vec n := fun i => -x i
def vecScale {n : Nat} (c : RatQ) (x : Vec n) : Vec n := fun i => c * x i
def vecBasis (n : Nat) (k : Fin n) : Vec n := fun i => if i = k then 1 else 0

def vecDot (n : Nat) (x y : Vec n) : RatQ :=
  finSum n (fun i => x i * y i)

def vecNormSq (n : Nat) (x : Vec n) : RatQ :=
  vecDot n x x

def matZero (m n : Nat) : Mat m n := fun _ _ => 0
def matId (n : Nat) : Mat n n := fun i j => if i = j then 1 else 0
def matAdd {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => A i j + B i j
def matSub {m n : Nat} (A B : Mat m n) : Mat m n := fun i j => A i j - B i j
def matNeg {m n : Nat} (A : Mat m n) : Mat m n := fun i j => -A i j
def matScale {m n : Nat} (c : RatQ) (A : Mat m n) : Mat m n := fun i j => c * A i j
def matTranspose {m n : Nat} (A : Mat m n) : Mat n m := fun i j => A j i

def matVecMul {m n : Nat} (A : Mat m n) (x : Vec n) : Vec m :=
  fun i => finSum n (fun j => A i j * x j)

def matMul {m k n : Nat} (A : Mat m k) (B : Mat k n) : Mat m n :=
  fun i j => finSum k (fun r => A i r * B r j)

def matFrobSq {m n : Nat} (A : Mat m n) : RatQ :=
  finSum m (fun i => finSum n (fun j => A i j * A i j))

def matComm {n : Nat} (A B : Mat n n) : Mat n n :=
  matSub (matMul A B) (matMul B A)

def matNormalDefect {n : Nat} (A : Mat n n) : Mat n n :=
  matComm (matTranspose A) A

def matSkewPart {n : Nat} (A : Mat n n) : Mat n n :=
  matSub A (matTranspose A)

theorem nat_div_lt_of_lt_mul {a b c : Nat} (h : a < c * b) : a / b < c := by
  cases Nat.lt_or_ge (a / b) c with
  | inl hlt => exact hlt
  | inr hge =>
      have h1 : c * b ≤ (a / b) * b := Nat.mul_le_mul_right b hge
      have h2 : (a / b) * b ≤ b * (a / b) + a % b := by
        rw [Nat.mul_comm]
        exact Nat.le_add_right _ _
      rw [Nat.div_add_mod] at h2
      exact absurd (Nat.le_trans h1 h2) (Nat.not_le_of_gt h)

def vecKron {m n : Nat} (u : Vec m) (v : Vec n) : Vec (m * n) :=
  fun idx =>
    if hn : 0 < n then
      u ⟨idx.val / n, nat_div_lt_of_lt_mul idx.isLt⟩
      * v ⟨idx.val % n, Nat.mod_lt idx.val hn⟩
    else 0

def matKron {m1 n1 m2 n2 : Nat} (A : Mat m1 n1) (B : Mat m2 n2) : Mat (m1 * m2) (n1 * n2) :=
  fun i j =>
    if hm2 : 0 < m2 then
      if hn2 : 0 < n2 then
        A ⟨i.val / m2, nat_div_lt_of_lt_mul i.isLt⟩
          ⟨j.val / n2, nat_div_lt_of_lt_mul j.isLt⟩
        * B ⟨i.val % m2, Nat.mod_lt i.val hm2⟩ ⟨j.val % n2, Nat.mod_lt j.val hn2⟩
      else 0
    else 0

-- Vector & Matrix algebraic theorems

theorem vecDot_comm (n : Nat) (x y : Vec n) : vecDot n x y = vecDot n y x :=
  finSum_congr n (fun i => RatQ.mul_comm (x i) (y i))

theorem vecDot_add_left (n : Nat) (x y z : Vec n) :
    vecDot n (vecAdd x y) z = vecDot n x z + vecDot n y z := by
  unfold vecDot vecAdd
  rw [finSum_congr n (fun i => RatQ.right_distrib (x i) (y i) (z i)), finSum_add]

theorem vecDot_add_right (n : Nat) (x y z : Vec n) :
    vecDot n x (vecAdd y z) = vecDot n x y + vecDot n x z := by
  rw [vecDot_comm, vecDot_add_left, vecDot_comm n y x, vecDot_comm n z x]

theorem vecDot_scale_left (n : Nat) (c : RatQ) (x y : Vec n) :
    vecDot n (vecScale c x) y = c * vecDot n x y := by
  unfold vecDot vecScale
  rw [finSum_mul_left]
  exact finSum_congr n (fun i => RatQ.mul_assoc c (x i) (y i))

theorem vecDot_scale_right (n : Nat) (c : RatQ) (x y : Vec n) :
    vecDot n x (vecScale c y) = c * vecDot n x y := by
  rw [vecDot_comm, vecDot_scale_left, vecDot_comm]

theorem vecNormSq_nonneg (n : Nat) (x : Vec n) : (0 : RatQ) ≤ vecNormSq n x :=
  finSum_nonneg n (fun i => RatQ.sq_nonneg (x i))

theorem vecNormSq_eq_zero_iff (n : Nat) (x : Vec n) : vecNormSq n x = 0 ↔ x = vecZero n := by
  constructor
  · intro hz
    have hpt := finSum_eq_zero_of_nonneg n (fun i => RatQ.sq_nonneg (x i)) hz
    funext i
    exact (RatQ.sq_eq_zero_iff (x i)).mp (hpt i)
  · intro hx
    rw [hx]
    unfold vecNormSq vecDot vecZero
    rw [finSum_congr n (fun _ => RatQ.zero_mul 0), finSum_const_zero]

theorem matVecMul_add {m n : Nat} (A : Mat m n) (x y : Vec n) :
    matVecMul A (vecAdd x y) = vecAdd (matVecMul A x) (matVecMul A y) := by
  funext i
  unfold matVecMul vecAdd
  rw [finSum_congr n (fun j => RatQ.left_distrib (A i j) (x j) (y j)), finSum_add]

theorem matVecMul_scale {m n : Nat} (A : Mat m n) (c : RatQ) (x : Vec n) :
    matVecMul A (vecScale c x) = vecScale c (matVecMul A x) := by
  funext i
  unfold matVecMul vecScale
  rw [finSum_mul_left]
  exact finSum_congr n (fun j => RatQ.mul_left_comm (A i j) c (x j))

theorem matVecMul_zero {m n : Nat} (A : Mat m n) :
    matVecMul A (vecZero n) = vecZero m := by
  funext i
  unfold matVecMul vecZero
  rw [finSum_congr n (fun j => RatQ.mul_zero (A i j)), finSum_const_zero]

theorem vecDot_matVecMul_left {m n : Nat} (A : Mat m n) (x : Vec n) (y : Vec m) :
    vecDot m (matVecMul A x) y = vecDot n x (matVecMul (matTranspose A) y) := by
  unfold vecDot matVecMul matTranspose
  have h1 : finSum m (fun i => finSum n (fun j => A i j * x j) * y i)
      = finSum m (fun i => finSum n (fun j => A i j * x j * y i)) :=
    finSum_congr m (fun i => finSum_mul_right n (y i) (fun j => A i j * x j))
  have h2 : finSum n (fun j => x j * finSum m (fun i => A i j * y i))
      = finSum n (fun j => finSum m (fun i => x j * (A i j * y i))) :=
    finSum_congr n (fun j => finSum_mul_left m (x j) (fun i => A i j * y i))
  rw [h1, h2, finSum_comm m n]
  apply finSum_congr n
  intro j
  apply finSum_congr m
  intro i
  calc A i j * x j * y i
      = x j * A i j * y i := by rw [RatQ.mul_comm (A i j) (x j)]
    _ = x j * (A i j * y i) := RatQ.mul_assoc _ _ _

theorem matTranspose_transpose {m n : Nat} (A : Mat m n) :
    matTranspose (matTranspose A) = A := rfl

theorem matTranspose_mul {m k n : Nat} (A : Mat m k) (B : Mat k n) :
    matTranspose (matMul A B) = matMul (matTranspose B) (matTranspose A) := by
  funext i j
  unfold matTranspose matMul
  exact finSum_congr k (fun r => RatQ.mul_comm (A j r) (B r i))

theorem matMul_assoc {m k p n : Nat} (A : Mat m k) (B : Mat k p) (C : Mat p n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  have h1 : finSum p (fun s => finSum k (fun r => A i r * B r s) * C s j)
      = finSum p (fun s => finSum k (fun r => A i r * B r s * C s j)) :=
    finSum_congr p (fun s => finSum_mul_right k (C s j) (fun r => A i r * B r s))
  have h2 : finSum k (fun r => A i r * finSum p (fun s => B r s * C s j))
      = finSum k (fun r => finSum p (fun s => A i r * (B r s * C s j))) :=
    finSum_congr k (fun r => finSum_mul_left p (A i r) (fun s => B r s * C s j))
  rw [h1, h2, finSum_comm p k]
  exact finSum_congr k (fun r => finSum_congr p (fun s => RatQ.mul_assoc (A i r) (B r s) (C s j)))

theorem matMul_vecMul {m k n : Nat} (A : Mat m k) (B : Mat k n) (x : Vec n) :
    matVecMul (matMul A B) x = matVecMul A (matVecMul B x) := by
  funext i
  unfold matMul matVecMul
  have h1 : finSum n (fun j => finSum k (fun r => A i r * B r j) * x j)
      = finSum n (fun j => finSum k (fun r => A i r * B r j * x j)) :=
    finSum_congr n (fun j => finSum_mul_right k (x j) (fun r => A i r * B r j))
  have h2 : finSum k (fun r => A i r * finSum n (fun j => B r j * x j))
      = finSum k (fun r => finSum n (fun j => A i r * (B r j * x j))) :=
    finSum_congr k (fun r => finSum_mul_left n (A i r) (fun j => B r j * x j))
  rw [h1, h2, finSum_comm n k]
  exact finSum_congr k (fun r => finSum_congr n (fun j => RatQ.mul_assoc (A i r) (B r j) (x j)))

theorem matId_mul {m n : Nat} (A : Mat m n) : matMul (matId m) A = A := by
  funext i j
  unfold matMul matId
  have h : finSum m (fun r => (if i = r then (1 : RatQ) else 0) * A r j)
      = finSum m (fun r => if i = r then A r j else 0) := by
    apply finSum_congr m
    intro r
    by_cases he : i = r
    · rw [ite_eq_left he, ite_eq_left he, RatQ.one_mul]
    · rw [ite_eq_right he, ite_eq_right he, RatQ.zero_mul]
  rw [h, finSum_ite_eq' m i (fun r => A r j)]

theorem matMul_id {m n : Nat} (A : Mat m n) : matMul A (matId n) = A := by
  funext i j
  unfold matMul matId
  have h : finSum n (fun r => A i r * (if r = j then (1 : RatQ) else 0))
      = finSum n (fun r => if r = j then A i r else 0) := by
    apply finSum_congr n
    intro r
    by_cases he : r = j
    · rw [ite_eq_left he, ite_eq_left he, RatQ.mul_one]
    · rw [ite_eq_right he, ite_eq_right he, RatQ.mul_zero]
  rw [h, finSum_ite_eq n j (fun r => A i r)]

theorem matFrobSq_nonneg {m n : Nat} (A : Mat m n) : (0 : RatQ) ≤ matFrobSq A :=
  finSum_nonneg m (fun i => finSum_nonneg n (fun j => RatQ.sq_nonneg (A i j)))

theorem matFrobSq_zero (m n : Nat) : matFrobSq (matZero m n) = 0 := by
  unfold matFrobSq matZero
  have hinner : ∀ i : Fin m, finSum n (fun _ => (0 : RatQ) * 0) = 0 := fun _ => by
    rw [finSum_congr n (fun _ => RatQ.zero_mul 0), finSum_const_zero]
  rw [finSum_congr m hinner, finSum_const_zero]

theorem matFrobSq_eq_zero_iff {m n : Nat} (A : Mat m n) :
    matFrobSq A = 0 ↔ A = matZero m n := by
  constructor
  · intro hz
    have hrow := finSum_eq_zero_of_nonneg m
      (fun i => finSum_nonneg n (fun j => RatQ.sq_nonneg (A i j))) hz
    funext i j
    have hent := finSum_eq_zero_of_nonneg n (fun k => RatQ.sq_nonneg (A i k)) (hrow i) j
    exact (RatQ.sq_eq_zero_iff (A i j)).mp hent
  · intro hA
    rw [hA]
    exact matFrobSq_zero m n

-- Kronecker product identities

private theorem div_add_mod_eq {a b n : Nat} (hb : b < n) : (a * n + b) / n = a := by
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  rw [Nat.add_comm, Nat.add_mul_div_right b a hpos, Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem mod_add_mul_eq {a b n : Nat} (hb : b < n) : (a * n + b) % n = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem matKron_transpose {m1 n1 m2 n2 : Nat} (A : Mat m1 n1) (B : Mat m2 n2) :
    matTranspose (matKron A B) = matKron (matTranspose A) (matTranspose B) := by
  funext i j
  unfold matTranspose matKron
  by_cases hm2 : 0 < m2
  · by_cases hn2 : 0 < n2
    · rw [dite_eq_left hm2, dite_eq_left hn2, dite_eq_left hn2, dite_eq_left hm2]
    · rw [dite_eq_left hm2, dite_eq_right hn2, dite_eq_right hn2]
  · by_cases hn2 : 0 < n2
    · rw [dite_eq_right hm2, dite_eq_left hn2, dite_eq_right hm2]
    · rw [dite_eq_right hm2, dite_eq_right hn2]

theorem matKron_mul {m1 k1 n1 m2 k2 n2 : Nat}
    (A : Mat m1 k1) (B : Mat k1 n1) (C : Mat m2 k2) (D : Mat k2 n2) :
    matMul (matKron A C) (matKron B D) = matKron (matMul A B) (matMul C D) := by
  funext i j
  unfold matMul
  rw [finSum_mul_split k1 k2]
  by_cases hm2 : 0 < m2
  · by_cases hn2 : 0 < n2
    · by_cases hk2 : 0 < k2
      · unfold matKron
        rw [dite_eq_left hm2, dite_eq_left hn2]
        rw [finSum_mul_finSum k1 k2]
        apply finSum_congr k1
        intro r1
        apply finSum_congr k2
        intro r2
        rw [dite_eq_left hm2, dite_eq_left hk2, dite_eq_left hk2, dite_eq_left hn2]
        have hdiv : (r1.val * k2 + r2.val) / k2 = r1.val := div_add_mod_eq r2.isLt
        have hmod : (r1.val * k2 + r2.val) % k2 = r2.val := mod_add_mul_eq r2.isLt
        have hr1 : (⟨(r1.val * k2 + r2.val) / k2,
            nat_div_lt_of_lt_mul (by
              have h1 : r1.val * k2 + r2.val < (r1.val + 1) * k2 := by
                rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left r2.isLt _
              have h2 : (r1.val + 1) * k2 ≤ k1 * k2 := Nat.mul_le_mul_right k2 r1.isLt
              exact Nat.lt_of_lt_of_le h1 h2)⟩ : Fin k1) = r1 := Fin.ext hdiv
        have hr2 : (⟨(r1.val * k2 + r2.val) % k2, Nat.mod_lt _ hk2⟩ : Fin k2) = r2 := Fin.ext hmod
        rw [hr1, hr2]
        calc (A ⟨i.val / m2, _⟩ r1 * C ⟨i.val % m2, _⟩ r2)
              * (B r1 ⟨j.val / n2, _⟩ * D r2 ⟨j.val % n2, _⟩)
            = A ⟨i.val / m2, _⟩ r1 * (C ⟨i.val % m2, _⟩ r2
              * (B r1 ⟨j.val / n2, _⟩ * D r2 ⟨j.val % n2, _⟩)) := RatQ.mul_assoc _ _ _
          _ = A ⟨i.val / m2, _⟩ r1 * (B r1 ⟨j.val / n2, _⟩
              * (C ⟨i.val % m2, _⟩ r2 * D r2 ⟨j.val % n2, _⟩)) := by
                rw [RatQ.mul_left_comm (C ⟨i.val % m2, _⟩ r2) (B r1 ⟨j.val / n2, _⟩)]
          _ = (A ⟨i.val / m2, _⟩ r1 * B r1 ⟨j.val / n2, _⟩)
              * (C ⟨i.val % m2, _⟩ r2 * D r2 ⟨j.val % n2, _⟩) := (RatQ.mul_assoc _ _ _).symm
      · have hk2z : k2 = 0 := by omega
        subst hk2z
        unfold matKron
        rw [dite_eq_left hm2, dite_eq_left hn2]
        rw [finSum_congr k1 (fun _ => finSum_zero _), finSum_const_zero]
        exact (RatQ.mul_zero _).symm
    · have hn2z : n2 = 0 := by omega
      subst hn2z
      have h0 : j.val < 0 := Nat.lt_of_lt_of_eq j.isLt (Nat.mul_zero n1)
      exact absurd h0 (Nat.not_lt_zero _)
  · have hm2z : m2 = 0 := by omega
    subst hm2z
    have h0 : i.val < 0 := Nat.lt_of_lt_of_eq i.isLt (Nat.mul_zero m1)
    exact absurd h0 (Nat.not_lt_zero _)

theorem matKron_vecKron {m1 n1 m2 n2 : Nat}
    (A : Mat m1 n1) (B : Mat m2 n2) (u : Vec n1) (v : Vec n2) :
    matVecMul (matKron A B) (vecKron u v) = vecKron (matVecMul A u) (matVecMul B v) := by
  funext i
  unfold matVecMul
  rw [finSum_mul_split n1 n2]
  by_cases hm2 : 0 < m2
  · by_cases hn2 : 0 < n2
    · unfold matKron vecKron
      rw [dite_eq_left hm2, finSum_mul_finSum n1 n2]
      apply finSum_congr n1
      intro r1
      apply finSum_congr n2
      intro r2
      rw [dite_eq_left hm2, dite_eq_left hn2, dite_eq_left hn2]
      have hdiv : (r1.val * n2 + r2.val) / n2 = r1.val := div_add_mod_eq r2.isLt
      have hmod : (r1.val * n2 + r2.val) % n2 = r2.val := mod_add_mul_eq r2.isLt
      have hr1 : (⟨(r1.val * n2 + r2.val) / n2,
          nat_div_lt_of_lt_mul (by
            have h1 : r1.val * n2 + r2.val < (r1.val + 1) * n2 := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left r2.isLt _
            have h2 : (r1.val + 1) * n2 ≤ n1 * n2 := Nat.mul_le_mul_right n2 r1.isLt
            exact Nat.lt_of_lt_of_le h1 h2)⟩ : Fin n1) = r1 := Fin.ext hdiv
      have hr2 : (⟨(r1.val * n2 + r2.val) % n2, Nat.mod_lt _ hn2⟩ : Fin n2) = r2 := Fin.ext hmod
      rw [hr1, hr2]
      calc (A ⟨i.val / m2, _⟩ r1 * B ⟨i.val % m2, _⟩ r2) * (u r1 * v r2)
          = A ⟨i.val / m2, _⟩ r1 * (B ⟨i.val % m2, _⟩ r2 * (u r1 * v r2)) := RatQ.mul_assoc _ _ _
        _ = A ⟨i.val / m2, _⟩ r1 * (u r1 * (B ⟨i.val % m2, _⟩ r2 * v r2)) := by
              rw [RatQ.mul_left_comm (B ⟨i.val % m2, _⟩ r2) (u r1)]
        _ = (A ⟨i.val / m2, _⟩ r1 * u r1) * (B ⟨i.val % m2, _⟩ r2 * v r2) := (RatQ.mul_assoc _ _ _).symm
    · have hn2z : n2 = 0 := by omega
      subst hn2z
      unfold vecKron
      rw [dite_eq_left hm2]
      rw [finSum_congr n1 (fun _ => finSum_zero _), finSum_const_zero]
      exact (RatQ.mul_zero _).symm
  · have hm2z : m2 = 0 := by omega
    subst hm2z
    have h0 : i.val < 0 := Nat.lt_of_lt_of_eq i.isLt (Nat.mul_zero m1)
    exact absurd h0 (Nat.not_lt_zero _)

theorem vecDot_vecKron {m n : Nat} (u1 u2 : Vec m) (v1 v2 : Vec n) :
    vecDot (m * n) (vecKron u1 v1) (vecKron u2 v2) = vecDot m u1 u2 * vecDot n v1 v2 := by
  unfold vecDot
  rw [finSum_mul_split m n, finSum_mul_finSum m n]
  by_cases hn : 0 < n
  · apply finSum_congr m
    intro r1
    apply finSum_congr n
    intro r2
    unfold vecKron
    rw [dite_eq_left hn, dite_eq_left hn]
    have hdiv : (r1.val * n + r2.val) / n = r1.val := div_add_mod_eq r2.isLt
    have hmod : (r1.val * n + r2.val) % n = r2.val := mod_add_mul_eq r2.isLt
    have hr1 : (⟨(r1.val * n + r2.val) / n,
        nat_div_lt_of_lt_mul (by
          have h1 : r1.val * n + r2.val < (r1.val + 1) * n := by
            rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left r2.isLt _
          have h2 : (r1.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n r1.isLt
          exact Nat.lt_of_lt_of_le h1 h2)⟩ : Fin m) = r1 := Fin.ext hdiv
    have hr2 : (⟨(r1.val * n + r2.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = r2 := Fin.ext hmod
    rw [hr1, hr2]
    calc (u1 r1 * v1 r2) * (u2 r1 * v2 r2)
        = u1 r1 * (v1 r2 * (u2 r1 * v2 r2)) := RatQ.mul_assoc _ _ _
      _ = u1 r1 * (u2 r1 * (v1 r2 * v2 r2)) := by rw [RatQ.mul_left_comm (v1 r2) (u2 r1)]
      _ = (u1 r1 * u2 r1) * (v1 r2 * v2 r2) := (RatQ.mul_assoc _ _ _).symm
  · have hnz : n = 0 := by omega
    subst hnz
    rw [finSum_congr m (fun _ => finSum_zero _), finSum_const_zero]
    exact (finSum_congr m (fun _ => finSum_zero _)).trans (finSum_const_zero m) |>.symm

end NimbusSheaf
