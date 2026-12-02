/-
SPDX-License-Identifier: Apache-2.0
TrigCReal/RatQ.lean

Self-contained pure-Init constructive ordered field of rationals (`RatQ`),
self-contained constructive rational arithmetic (zero Mathlib,
never mutated):
  - ContinuumCore/RatQ.lean              sha256:3f7b726235a34085acf7916bb00b2715b8a331c918228500d9eee1a4238b2143
  - ContinuumCore/ConstructiveReal.lean  sha256:5ed4f097230370a342fd4b3f5e6176bc692176436af7e556849e5c9729a8fce0
  - ContinuumCore/SinEnclosure.lean      sha256:a7b939b460aae9b0e70f2da211857143a2411c4caa3dea3c94258053648a078e
  - VerifyAxioms.lean                    sha256:2c647b35894df3292b5a2532742fc0f409a96e17bb3a1ef6d2f6ca11c2998195

Axioms used: propext and Quot.sound only (zero Classical.choice, zero sorryAx).
-/

namespace TrigCReal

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
    · have := Int.mul_neg_of_neg_of_pos hlt hz
      omega
    · omega
  omega

private theorem int_lt_of_mul_pos_right {x y z : Int} (hz : 0 < z) (h : x * z < y * z) : x < y := by
  have hsub : 0 < (y - x) * z := by
    rw [Int.sub_mul]
    omega
  have hpos : 0 < y - x := by
    by_cases hle : y - x ≤ 0
    · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0 : Int) ≤ z)
      omega
    · omega
  omega

theorem eqv_refl (a : PreRat) : eqv a a := rfl
theorem eqv_symm {a b : PreRat} (h : eqv a b) : eqv b a := h.symm

theorem eqv_trans {a b c : PreRat} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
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
  else if 0 < a.num then ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩

def ceilNat (a : PreRat) : Nat :=
  if a.num ≤ 0 then 0 else (a.num.natAbs + a.den - 1) / a.den

def le (a b : PreRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : PreRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : PreRat) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance (a b : PreRat) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance (a b : PreRat) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

theorem add_resp {a1 a2 b1 b2 : PreRat} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (add a1 b1) (add a2 b2) := by
  unfold eqv add at *
  simp only [Int.natCast_mul, Int.add_mul]
  have t1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have t2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [t1, t2]

theorem neg_resp {a b : PreRat} (h : eqv a b) : eqv (neg a) (neg b) := by
  unfold eqv neg at *
  rw [Int.neg_mul, Int.neg_mul, h]

theorem mul_resp {a1 a2 b1 b2 : PreRat} (ha : eqv a1 a2) (hb : eqv b1 b2) :
    eqv (mul a1 b1) (mul a2 b2) := by
  unfold eqv mul at *
  simp only [Int.natCast_mul]
  calc (a1.num * b1.num) * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = (a2.num * b2.num) * ((a1.den : Int) * (b1.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]

theorem abs_resp {a b : PreRat} (h : eqv a b) : eqv (abs a) (abs b) := by
  unfold eqv abs at *
  have h1 : (a.num * (b.den : Int)).natAbs = (b.num * (a.den : Int)).natAbs :=
    congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
  have h2 : ((a.num.natAbs * b.den : Nat) : Int) = ((b.num.natAbs * a.den : Nat) : Int) :=
    congrArg (fun n : Nat => (n : Int)) h1
  simpa only [Int.natCast_mul] using h2

private theorem natAbs_cast_of_pos {n : Int} (h : 0 < n) : (n.natAbs : Int) = n := by omega
private theorem natAbs_cast_of_neg {n : Int} (h : n < 0) : (n.natAbs : Int) = -n := by omega

theorem inv_resp {a b : PreRat} (h : eqv a b) : eqv (inv a) (inv b) := by
  unfold eqv at h
  by_cases ha0 : a.num = 0
  · have hb0 : b.num = 0 := by
      rw [ha0, Int.zero_mul] at h
      rcases Int.mul_eq_zero.mp h.symm with h1 | h2
      · exact h1
      · exact absurd h2 a.den_int_ne_zero
    simp only [inv, ha0, hb0, ↓reduceDIte]
    exact eqv_refl zero
  · have hb0 : b.num ≠ 0 := by
      intro hb
      rw [hb, Int.zero_mul] at h
      rcases Int.mul_eq_zero.mp h with h1 | h2
      · exact ha0 h1
      · exact b.den_int_ne_zero h2
    have hda := a.den_int_pos
    have hdb := b.den_int_pos
    by_cases hap : 0 < a.num
    · have hbp : 0 < b.num := by
        have hpos : 0 < b.num * (a.den : Int) := by
          rw [← h]
          exact Int.mul_pos hap hdb
        by_cases hle : b.num ≤ 0
        · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0 : Int) ≤ (a.den : Int))
          omega
        · omega
      unfold eqv inv
      simp only [ha0, hb0, hap, hbp, ↓reduceDIte, ↓reduceIte]
      rw [natAbs_cast_of_pos hap, natAbs_cast_of_pos hbp, Int.mul_comm (a.den : Int),
          Int.mul_comm (b.den : Int), h]
    · have han : a.num < 0 := by omega
      have hbn : b.num < 0 := by
        have hneg : b.num * (a.den : Int) < 0 := by
          rw [← h]
          exact Int.mul_neg_of_neg_of_pos han hdb
        by_cases hge : 0 ≤ b.num
        · have := Int.mul_nonneg hge (by omega : (0 : Int) ≤ (a.den : Int))
          omega
        · omega
      have hbp_not : ¬ (0 < b.num) := by omega
      unfold eqv inv
      simp only [ha0, hb0, hap, hbp_not, ↓reduceDIte, ↓reduceIte]
      rw [natAbs_cast_of_neg han, natAbs_cast_of_neg hbn, Int.neg_mul_neg, Int.neg_mul_neg,
          Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int), h]

private theorem ceilDiv_spec (x y d : Nat) (hd : 0 < d) :
    x = (y + d - 1) / d ↔ (x * d ≥ y ∧ (x = 0 ∨ (x - 1) * d < y)) := by
  have hmod : d * ((y + d - 1) / d) + (y + d - 1) % d = y + d - 1 := Nat.div_add_mod (y + d - 1) d
  have hmul : (y + d - 1) / d * d = d * ((y + d - 1) / d) := Nat.mul_comm _ _
  have hlt : (y + d - 1) % d < d := Nat.mod_lt (y + d - 1) hd
  constructor
  · intro hx
    subst hx
    constructor
    · omega
    · by_cases h0 : (y + d - 1) / d = 0
      · exact Or.inl h0
      · right
        have hq : 1 ≤ (y + d - 1) / d := Nat.pos_of_ne_zero h0
        have hqd : d ≤ (y + d - 1) / d * d := by
          have := Nat.mul_le_mul_right d hq
          rwa [Nat.one_mul] at this
        have hsub : ((y + d - 1) / d - 1) * d = (y + d - 1) / d * d - d := by
          rw [Nat.sub_mul, Nat.one_mul]
        omega
  · intro ⟨hge, hmin⟩
    have hle1 : (y + d - 1) / d ≤ x := by
      by_cases hgt : x < (y + d - 1) / d
      · have h1 : (x + 1) * d ≤ (y + d - 1) / d * d := Nat.mul_le_mul_right d hgt
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      · omega
    have hle2 : x ≤ (y + d - 1) / d := by
      rcases hmin with rfl | hlt2
      · exact Nat.zero_le _
      · by_cases hgt : (y + d - 1) / d < x
        · have h1 : (y + d - 1) / d * d ≤ (x - 1) * d := Nat.mul_le_mul_right d (by omega)
          omega
        · omega
    omega

theorem ceilNat_resp {a b : PreRat} (h : eqv a b) : ceilNat a = ceilNat b := by
  unfold eqv at h
  have hda := a.den_int_pos
  have hdb := b.den_int_pos
  by_cases ha : a.num ≤ 0
  · have hb : b.num ≤ 0 := by
      have hle : b.num * (a.den : Int) ≤ 0 := by
        rw [← h]
        exact Int.mul_nonpos_of_nonpos_of_nonneg ha (by omega)
      by_cases hgt : 0 < b.num
      · have := Int.mul_pos hgt hda
        omega
      · omega
    simp only [ceilNat, ha, hb, ↓reduceIte]
  · have hap : 0 < a.num := by omega
    have hbp : 0 < b.num := by
      have hpos : 0 < b.num * (a.den : Int) := by
        rw [← h]
        exact Int.mul_pos hap hdb
      by_cases hle : b.num ≤ 0
      · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega : (0 : Int) ≤ (a.den : Int))
        omega
      · omega
    have hb_not : ¬ (b.num ≤ 0) := by omega
    simp only [ceilNat, ha, hb_not, ↓reduceIte]
    have hnat : a.num.natAbs * b.den = b.num.natAbs * a.den := by
      have hae : (a.num.natAbs : Int) = a.num := by omega
      have hbe : (b.num.natAbs : Int) = b.num := by omega
      have hcast : ((a.num.natAbs * b.den : Nat) : Int) = ((b.num.natAbs * a.den : Nat) : Int) := by
        simp only [Int.natCast_mul, hae, hbe]
        exact h
      exact Int.ofNat.inj hcast
    have ha_spec := (ceilDiv_spec ((a.num.natAbs + a.den - 1) / a.den) a.num.natAbs a.den a.den_pos).mp rfl
    apply (ceilDiv_spec ((a.num.natAbs + a.den - 1) / a.den) b.num.natAbs b.den b.den_pos).mpr
    constructor
    · have hmul : ((a.num.natAbs + a.den - 1) / a.den) * b.den * a.den =
          ((a.num.natAbs + a.den - 1) / a.den) * a.den * b.den := by
        rw [Nat.mul_right_comm]
      have hge1 : b.num.natAbs * a.den ≤ ((a.num.natAbs + a.den - 1) / a.den) * a.den * b.den := by
        rw [← hnat]
        exact Nat.mul_le_mul_right b.den ha_spec.1
      rw [← hmul] at hge1
      exact Nat.le_of_mul_le_mul_right hge1 a.den_pos
    · rcases ha_spec.2 with h0 | hlt
      · exact Or.inl h0
      · right
        have hmul : (((a.num.natAbs + a.den - 1) / a.den) - 1) * b.den * a.den =
            (((a.num.natAbs + a.den - 1) / a.den) - 1) * a.den * b.den := by
          rw [Nat.mul_right_comm]
        have hlt1 : (((a.num.natAbs + a.den - 1) / a.den) - 1) * a.den * b.den < a.num.natAbs * b.den :=
          Nat.mul_lt_mul_of_pos_right hlt b.den_pos
        rw [hnat, ← hmul] at hlt1
        rcases Nat.lt_or_ge ((((a.num.natAbs + a.den - 1) / a.den) - 1) * b.den) b.num.natAbs with hok | hge
        · exact hok
        · have hcontra := Nat.mul_le_mul_right a.den hge
          exact absurd hlt1 (Nat.not_lt.mpr hcontra)

theorem le_resp_imp {a1 a2 b1 b2 : PreRat} (ha : eqv a1 a2) (hb : eqv b1 b2)
    (h : le a1 b1) : le a2 b2 := by
  unfold eqv le at *
  have hpos : (0 : Int) < (a1.den : Int) * (b1.den : Int) :=
    Int.mul_pos a1.den_int_pos b1.den_int_pos
  apply int_le_of_mul_pos_right hpos
  have hL : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
      (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
    calc a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int))
        = (a2.num * (a1.den : Int)) * ((b2.den : Int) * (b1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (a1.num * (a2.den : Int)) * ((b2.den : Int) * (b1.den : Int)) := by rw [← ha]
      _ = (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hR : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
      (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
    calc b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int))
        = (b2.num * (b1.den : Int)) * ((a2.den : Int) * (a1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (b1.num * (b2.den : Int)) * ((a2.den : Int) * (a1.den : Int)) := by rw [← hb]
      _ = (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hL, hR]
  have h2 : (0 : Int) ≤ (a2.den : Int) * (b2.den : Int) :=
    Int.le_of_lt (Int.mul_pos a2.den_int_pos b2.den_int_pos)
  exact Int.mul_le_mul_of_nonneg_right h h2

theorem lt_resp_imp {a1 a2 b1 b2 : PreRat} (ha : eqv a1 a2) (hb : eqv b1 b2)
    (h : lt a1 b1) : lt a2 b2 := by
  unfold eqv lt at *
  have hpos : (0 : Int) < (a1.den : Int) * (b1.den : Int) :=
    Int.mul_pos a1.den_int_pos b1.den_int_pos
  apply int_lt_of_mul_pos_right hpos
  have hL : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
      (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
    calc a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int))
        = (a2.num * (a1.den : Int)) * ((b2.den : Int) * (b1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (a1.num * (a2.den : Int)) * ((b2.den : Int) * (b1.den : Int)) := by rw [← ha]
      _ = (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hR : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
      (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
    calc b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int))
        = (b2.num * (b1.den : Int)) * ((a2.den : Int) * (a1.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (b1.num * (b2.den : Int)) * ((a2.den : Int) * (a1.den : Int)) := by rw [← hb]
      _ = (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [hL, hR]
  have h2 : (0 : Int) < (a2.den : Int) * (b2.den : Int) :=
    Int.mul_pos a2.den_int_pos b2.den_int_pos
  have hsub : 0 < (b1.num * (a1.den : Int) - a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) :=
    Int.mul_pos (by omega) h2
  rw [Int.sub_mul] at hsub
  omega

end PreRat

def RatQ : Type := Quot PreRat.eqv

namespace RatQ

def mk (a : PreRat) : RatQ := Quot.mk PreRat.eqv a
def ofInt (n : Int) : RatQ := mk (PreRat.ofInt n)
def ofNat (n : Nat) : RatQ := mk (PreRat.ofNat n)
def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1

theorem sound {a b : PreRat} (h : PreRat.eqv a b) : mk a = mk b :=
  Quot.sound h

private theorem eqv_of_mk_eq {a b : PreRat} (h : mk a = mk b) : PreRat.eqv a b := by
  let P : RatQ → Prop := Quot.lift (fun c => PreRat.eqv a c)
    (fun _ _ hc => propext ⟨fun h1 => PreRat.eqv_trans h1 hc,
      fun h2 => PreRat.eqv_trans h2 (PreRat.eqv_symm hc)⟩)
  have ha : P (mk a) := PreRat.eqv_refl a
  rw [h] at ha
  exact ha

theorem mk_eq_mk_iff (a b : PreRat) : mk a = mk b ↔ PreRat.eqv a b :=
  ⟨eqv_of_mk_eq, sound⟩

private def lift2 {γ : Sort u} (f : PreRat → PreRat → γ)
    (hf : ∀ a1 a2 b1 b2, PreRat.eqv a1 a2 → PreRat.eqv b1 b2 → f a1 b1 = f a2 b2)
    (x y : RatQ) : γ :=
  Quot.lift
    (fun a => Quot.lift (fun b => f a b)
      (fun b1 b2 hb => hf a a b1 b2 (PreRat.eqv_refl a) hb) y)
    (fun a1 a2 ha =>
      Quot.ind
        (β := fun z =>
          Quot.lift (fun b => f a1 b)
            (fun b1 b2 hb => hf a1 a1 b1 b2 (PreRat.eqv_refl a1) hb) z =
          Quot.lift (fun b => f a2 b)
            (fun b1 b2 hb => hf a2 a2 b1 b2 (PreRat.eqv_refl a2) hb) z)
        (fun b => hf a1 a2 b b ha (PreRat.eqv_refl b)) y)
    x

def add (x y : RatQ) : RatQ :=
  lift2 (fun a b => mk (PreRat.add a b))
    (fun _ _ _ _ ha hb => sound (PreRat.add_resp ha hb)) x y

def neg : RatQ → RatQ :=
  Quot.lift (fun a => mk (PreRat.neg a)) (fun _ _ h => sound (PreRat.neg_resp h))

def sub (x y : RatQ) : RatQ := add x (neg y)

def mul (x y : RatQ) : RatQ :=
  lift2 (fun a b => mk (PreRat.mul a b))
    (fun _ _ _ _ ha hb => sound (PreRat.mul_resp ha hb)) x y

def abs : RatQ → RatQ :=
  Quot.lift (fun a => mk (PreRat.abs a)) (fun _ _ h => sound (PreRat.abs_resp h))

def inv : RatQ → RatQ :=
  Quot.lift (fun a => mk (PreRat.inv a)) (fun _ _ h => sound (PreRat.inv_resp h))

def div (x y : RatQ) : RatQ := mul x (inv y)

def invNat (n : Nat) : RatQ :=
  if h : 0 < n then mk ⟨1, n, h⟩ else zero

def ceilNat : RatQ → Nat :=
  Quot.lift PreRat.ceilNat (fun _ _ h => PreRat.ceilNat_resp h)

def pow (x : RatQ) : Nat → RatQ
  | 0 => one
  | n + 1 => mul (pow x n) x

def le (x y : RatQ) : Prop :=
  lift2 PreRat.le
    (fun _ _ _ _ ha hb => propext ⟨PreRat.le_resp_imp ha hb,
      PreRat.le_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_symm hb)⟩) x y

def lt (x y : RatQ) : Prop :=
  lift2 PreRat.lt
    (fun _ _ _ _ ha hb => propext ⟨PreRat.lt_resp_imp ha hb,
      PreRat.lt_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_symm hb)⟩) x y

instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Div RatQ := ⟨div⟩
instance : HPow RatQ Nat RatQ := ⟨pow⟩
instance (n : Nat) : OfNat RatQ n := ⟨ofNat n⟩
instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩

private def decideEqvAux (x y : RatQ) : Bool :=
  lift2 (fun a b => decide (PreRat.eqv a b))
    (fun _ _ _ _ ha hb => by
      simp only [decide_eq_decide]
      exact ⟨fun h => PreRat.eqv_trans (PreRat.eqv_trans (PreRat.eqv_symm ha) h) hb,
        fun h => PreRat.eqv_trans (PreRat.eqv_trans ha h) (PreRat.eqv_symm hb)⟩) x y

private theorem decideEqvAux_iff (x y : RatQ) : decideEqvAux x y = true ↔ x = y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change decide (PreRat.eqv a b) = true ↔ mk a = mk b
      rw [decide_eq_true_iff, mk_eq_mk_iff]

instance : DecidableEq RatQ := fun x y =>
  if h : decideEqvAux x y = true then isTrue ((decideEqvAux_iff x y).mp h)
  else isFalse (fun heq => h ((decideEqvAux_iff x y).mpr heq))

private def decideLeAux (x y : RatQ) : Bool :=
  lift2 (fun a b => decide (PreRat.le a b))
    (fun _ _ _ _ ha hb => by
      simp only [decide_eq_decide]
      exact ⟨PreRat.le_resp_imp ha hb,
        PreRat.le_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_symm hb)⟩) x y

private theorem decideLeAux_iff (x y : RatQ) : decideLeAux x y = true ↔ x ≤ y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change decide (PreRat.le a b) = true ↔ PreRat.le a b
      exact decide_eq_true_iff

instance (x y : RatQ) : Decidable (x ≤ y) :=
  if h : decideLeAux x y = true then isTrue ((decideLeAux_iff x y).mp h)
  else isFalse (fun hle => h ((decideLeAux_iff x y).mpr hle))

instance (x y : RatQ) : Decidable (RatQ.le x y) := inferInstanceAs (Decidable (x ≤ y))

private def decideLtAux (x y : RatQ) : Bool :=
  lift2 (fun a b => decide (PreRat.lt a b))
    (fun _ _ _ _ ha hb => by
      simp only [decide_eq_decide]
      exact ⟨PreRat.lt_resp_imp ha hb,
        PreRat.lt_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_symm hb)⟩) x y

private theorem decideLtAux_iff (x y : RatQ) : decideLtAux x y = true ↔ x < y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change decide (PreRat.lt a b) = true ↔ PreRat.lt a b
      exact decide_eq_true_iff

instance (x y : RatQ) : Decidable (x < y) :=
  if h : decideLtAux x y = true then isTrue ((decideLtAux_iff x y).mp h)
  else isFalse (fun hlt => h ((decideLtAux_iff x y).mpr hlt))

instance (x y : RatQ) : Decidable (RatQ.lt x y) := inferInstanceAs (Decidable (x < y))

/-! ### Ring identities -/

theorem add_comm (x y : RatQ) : x + y = y + x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      apply sound
      unfold PreRat.eqv PreRat.add
      simp only [Int.natCast_mul]
      rw [Int.add_comm (a.num * (b.den : Int)), Int.mul_comm (b.den : Int) (a.den : Int)]

theorem add_assoc (x y z : RatQ) : (x + y) + z = x + (y + z) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        apply sound
        unfold PreRat.eqv PreRat.add
        simp only [Int.natCast_mul, Int.add_mul]
        have h1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have h2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have h3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        rw [h1, h2, h3, Int.add_assoc]

theorem add_left_comm (x y z : RatQ) : x + (y + z) = y + (x + z) := by
  rw [← add_assoc, add_comm x y, add_assoc]

theorem zero_add (x : RatQ) : (0 : RatQ) + x = x := by
  induction x using Quot.ind with
  | _ a =>
    apply sound
    unfold PreRat.eqv PreRat.add PreRat.ofNat PreRat.ofInt
    simp only [Int.natCast_mul, Int.natCast_zero, Int.natCast_one, Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]

theorem add_zero (x : RatQ) : x + (0 : RatQ) = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : RatQ) : x + (-x) = (0 : RatQ) := by
  induction x using Quot.ind with
  | _ a =>
    apply sound
    unfold PreRat.eqv PreRat.add PreRat.neg PreRat.ofNat PreRat.ofInt
    simp only [Int.natCast_mul, Int.natCast_zero, Int.neg_mul, Int.add_right_neg, Int.zero_mul]

theorem neg_add_cancel (x : RatQ) : (-x) + x = (0 : RatQ) := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (x y : RatQ) : x - y = x + (-y) := rfl
theorem sub_self (x : RatQ) : x - x = 0 := add_neg_cancel x

theorem neg_zero : -(0 : RatQ) = 0 := by
  have := add_neg_cancel (0 : RatQ)
  rwa [zero_add] at this

theorem sub_zero (x : RatQ) : x - 0 = x := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (x : RatQ) : 0 - x = -x := by
  rw [sub_eq_add_neg, zero_add]

theorem neg_neg (x : RatQ) : -(-x) = x := by
  induction x using Quot.ind with
  | _ a =>
    apply sound
    unfold PreRat.eqv PreRat.neg
    rw [Int.neg_neg]

theorem sub_add_cancel (x y : RatQ) : (x - y) + y = x := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (x y : RatQ) : (x + y) - y = x := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem mul_comm (x y : RatQ) : x * y = y * x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      apply sound
      unfold PreRat.eqv PreRat.mul
      simp only [Int.natCast_mul]
      rw [Int.mul_comm a.num b.num, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem mul_assoc (x y z : RatQ) : (x * y) * z = x * (y * z) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        apply sound
        unfold PreRat.eqv PreRat.mul
        simp only [Int.natCast_mul, Int.mul_assoc]

theorem mul_left_comm (x y z : RatQ) : x * (y * z) = y * (x * z) := by
  rw [← mul_assoc, mul_comm x y, mul_assoc]

theorem one_mul (x : RatQ) : (1 : RatQ) * x = x := by
  induction x using Quot.ind with
  | _ a =>
    apply sound
    unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt
    simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]

theorem mul_one (x : RatQ) : x * (1 : RatQ) = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : RatQ) : (0 : RatQ) * x = (0 : RatQ) := by
  induction x using Quot.ind with
  | _ a =>
    apply sound
    unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt
    simp only [Int.natCast_zero, Int.zero_mul]

theorem mul_zero (x : RatQ) : x * (0 : RatQ) = (0 : RatQ) := by
  rw [mul_comm, zero_mul]

theorem mul_add (x y z : RatQ) : x * (y + z) = x * y + x * z := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        apply sound
        unfold PreRat.eqv PreRat.mul PreRat.add
        simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
        congr 1
        · simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        · simp only [Int.mul_assoc, Int.mul_left_comm]

theorem add_mul (x y z : RatQ) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : RatQ) : (-x) * y = -(x * y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      apply sound
      unfold PreRat.eqv PreRat.neg PreRat.mul
      rw [Int.neg_mul]

theorem mul_neg (x y : RatQ) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem mul_sub (x y z : RatQ) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (x y z : RatQ) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem neg_add (x y : RatQ) : -(x + y) = (-x) + (-y) := by
  have h : (x + y) + ((-x) + (-y)) = 0 := by
    rw [add_assoc, add_left_comm y (-x), ← add_assoc, add_neg_cancel, zero_add, add_neg_cancel]
  calc -(x + y) = -(x + y) + 0 := (add_zero _).symm
    _ = -(x + y) + ((x + y) + ((-x) + (-y))) := by rw [h]
    _ = (-(x + y) + (x + y)) + ((-x) + (-y)) := (add_assoc _ _ _).symm
    _ = 0 + ((-x) + (-y)) := by rw [neg_add_cancel]
    _ = (-x) + (-y) := zero_add _

theorem neg_sub (x y : RatQ) : -(x - y) = y - x := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

/-! ### Field identities -/

theorem mul_inv_cancel {x : RatQ} (hx : x ≠ 0) : x * inv x = 1 := by
  induction x using Quot.ind with
  | _ a =>
    have ha0 : a.num ≠ 0 := by
      intro h0
      apply hx
      apply sound
      unfold PreRat.eqv PreRat.ofNat PreRat.ofInt
      simp [h0]
    apply sound
    unfold PreRat.eqv PreRat.mul PreRat.inv PreRat.ofNat PreRat.ofInt
    simp only [ha0, ↓reduceDIte, Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
    by_cases hap : 0 < a.num
    · simp only [hap, ↓reduceIte]
      have hna : (a.num.natAbs : Int) = a.num := by omega
      rw [hna, Int.mul_comm]
    · simp only [hap, ↓reduceIte]
      have hna : (a.num.natAbs : Int) = -a.num := by omega
      rw [hna, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem inv_mul_cancel {x : RatQ} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm]; exact mul_inv_cancel hx

theorem div_self {x : RatQ} (hx : x ≠ 0) : x / x = 1 := mul_inv_cancel hx

theorem div_mul_cancel (x : RatQ) {y : RatQ} (hy : y ≠ 0) : (x / y) * y = x := by
  change (x * inv y) * y = x
  rw [mul_assoc, inv_mul_cancel hy, mul_one]

theorem mul_div_cancel (x : RatQ) {y : RatQ} (hy : y ≠ 0) : (x * y) / y = x := by
  change (x * y) * inv y = x
  rw [mul_assoc, mul_inv_cancel hy, mul_one]

theorem div_one (x : RatQ) : x / 1 = x := by
  have h1 : inv (1 : RatQ) = 1 := by
    have := mul_inv_cancel (x := (1 : RatQ)) (by decide)
    rwa [one_mul] at this
  change x * inv 1 = x
  rw [h1, mul_one]

theorem zero_div (x : RatQ) : (0 : RatQ) / x = 0 := zero_mul (inv x)

theorem div_add_div_same (x y z : RatQ) : x / z + y / z = (x + y) / z :=
  (add_mul x y (inv z)).symm

theorem div_sub_div_same (x y z : RatQ) : x / z - y / z = (x - y) / z :=
  (sub_mul x y (inv z)).symm

theorem mul_div_assoc (x y z : RatQ) : (x * y) / z = x * (y / z) :=
  mul_assoc x y (inv z)

theorem div_mul_eq_mul_div (x y z : RatQ) : (x / y) * z = (x * z) / y := by
  change (x * inv y) * z = (x * z) * inv y
  rw [mul_assoc, mul_comm (inv y) z, ← mul_assoc]

theorem mul_ne_zero {x y : RatQ} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro hxy
  have h1 : (x * y) * inv y = 0 := by rw [hxy, zero_mul]
  rw [mul_assoc, mul_inv_cancel hy, mul_one] at h1
  exact hx h1

theorem inv_mul_rev (x y : RatQ) (hx : x ≠ 0) (hy : y ≠ 0) : inv (x * y) = inv y * inv x := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have h1 : (x * y) * (inv y * inv x) = 1 := by
    rw [mul_assoc, ← mul_assoc y, mul_inv_cancel hy, one_mul, mul_inv_cancel hx]
  calc inv (x * y) = inv (x * y) * 1 := (mul_one _).symm
    _ = inv (x * y) * ((x * y) * (inv y * inv x)) := by rw [h1]
    _ = (inv (x * y) * (x * y)) * (inv y * inv x) := (mul_assoc _ _ _).symm
    _ = 1 * (inv y * inv x) := by rw [inv_mul_cancel hxy]
    _ = inv y * inv x := one_mul _

theorem div_mul_div (a b c d : RatQ) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  change (a * inv b) * (c * inv d) = (a * c) * inv (b * d)
  rw [inv_mul_rev b d hb hd, mul_comm (inv d) (inv b), mul_assoc, mul_left_comm (inv b) c, ← mul_assoc]

theorem invNat_eq_one_div (n : Nat) (hn : 0 < n) : invNat n = 1 / ofNat n := by
  unfold invNat
  simp only [hn, ↓reduceDIte]
  have hne : ofNat n ≠ 0 := by
    intro h0
    have heqv := (mk_eq_mk_iff (PreRat.ofNat n) (PreRat.ofNat 0)).mp h0
    unfold PreRat.eqv PreRat.ofNat PreRat.ofInt at heqv
    simp only [Int.natCast_zero, Int.natCast_one, Int.mul_one] at heqv
    omega
  have hmul : mk ⟨1, n, hn⟩ * ofNat n = 1 := by
    apply sound
    unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt
    simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one]
  calc mk ⟨1, n, hn⟩ = (mk ⟨1, n, hn⟩ * ofNat n) / ofNat n := (mul_div_cancel _ hne).symm
    _ = 1 / ofNat n := by rw [hmul]

/-! ### Casts and powers -/

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.ofInt
  simp

theorem ofInt_sub (a b : Int) : ofInt (a - b) = ofInt a - ofInt b := by
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.neg PreRat.ofInt
  simp [Int.sub_eq_add_neg]

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.ofInt
  simp

theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := by
  apply sound
  unfold PreRat.eqv PreRat.neg PreRat.ofInt
  simp

theorem ofInt_inj {a b : Int} (h : ofInt a = ofInt b) : a = b := by
  have he := (mk_eq_mk_iff _ _).mp h
  unfold PreRat.eqv PreRat.ofInt at he
  simp only [Int.natCast_one, Int.mul_one] at he
  exact he

theorem ofNat_eq_ofInt (n : Nat) : ofNat n = ofInt (n : Int) := rfl

theorem ofNat_add (a b : Nat) : ofNat (a + b) = ofNat a + ofNat b := by
  rw [ofNat_eq_ofInt, Int.natCast_add, ofInt_add]; rfl

theorem ofNat_mul (a b : Nat) : ofNat (a * b) = ofNat a * ofNat b := by
  rw [ofNat_eq_ofInt, Int.natCast_mul, ofInt_mul]; rfl

theorem ofNat_ne_zero {n : Nat} (hn : n ≠ 0) : ofNat n ≠ 0 := by
  intro h
  have h1 : (n : Int) = (0 : Int) := ofInt_inj h
  omega

theorem ofInt_ne_zero {a : Int} (ha : a ≠ 0) : ofInt a ≠ 0 := by
  intro h
  exact ha (ofInt_inj h)

theorem pow_zero (x : RatQ) : x ^ 0 = 1 := rfl
theorem pow_succ (x : RatQ) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : RatQ) : x ^ 1 = x := one_mul x

theorem pow_add (x : RatQ) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ n ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem mul_pow (x y : RatQ) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => simp [pow_zero, mul_one]
  | succ n ih =>
      rw [pow_succ, pow_succ, pow_succ, ih]
      rw [mul_assoc, mul_left_comm (y ^ n) x, ← mul_assoc]

theorem one_pow (n : Nat) : (1 : RatQ) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ih, one_mul]

theorem div_pow (x y : RatQ) (hy : y ≠ 0) (n : Nat) : (x / y) ^ n = x ^ n / y ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, div_one]
  | succ n ih =>
      have hyn : y ^ n ≠ 0 := by
        clear ih
        induction n with
        | zero => rw [pow_zero]; exact ofNat_ne_zero (n := 1) (by decide)
        | succ k ihk => rw [pow_succ]; exact mul_ne_zero ihk hy
      rw [pow_succ, pow_succ, pow_succ, ih, div_mul_div _ _ _ _ hyn hy]

theorem ofInt_pow (a : Int) (n : Nat) : ofInt (a ^ n) = (ofInt a) ^ n := by
  induction n with
  | zero => rw [Int.pow_zero, pow_zero]; rfl
  | succ n ih => rw [Int.pow_succ, ofInt_mul, pow_succ, ih]

theorem ofNat_pow (a n : Nat) : ofNat (a ^ n) = (ofNat a) ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, pow_zero]; rfl
  | succ n ih => rw [Nat.pow_succ, ofNat_mul, pow_succ, ih]

/-! ### Order lemmas -/

theorem le_refl (x : RatQ) : x ≤ x := by
  induction x using Quot.ind with
  | _ a => exact Int.le_refl _

theorem le_of_eq {x y : RatQ} (h : x = y) : x ≤ y := by
  rw [h]; exact le_refl y

theorem le_trans {x y z : RatQ} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        change PreRat.le a b at hxy
        change PreRat.le b c at hyz
        change PreRat.le a c
        unfold PreRat.le at *
        have h1 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
          have p1 := Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt c.den_int_pos)
          have p2 := Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt a.den_int_pos)
          have e1 : a.num * (b.den : Int) * (c.den : Int) = a.num * (c.den : Int) * (b.den : Int) :=
            Int.mul_right_comm _ _ _
          have e2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) :=
            Int.mul_right_comm _ _ _
          have e3 : c.num * (b.den : Int) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) :=
            Int.mul_right_comm _ _ _
          omega
        have hsub : 0 ≤ (c.num * (a.den : Int) - a.num * (c.den : Int)) * (b.den : Int) := by
          rw [Int.sub_mul]; omega
        by_cases hlt : c.num * (a.den : Int) - a.num * (c.den : Int) < 0
        · have := Int.mul_neg_of_neg_of_pos hlt b.den_int_pos
          omega
        · omega

theorem le_antisymm {x y : RatQ} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change PreRat.le a b at hxy
      change PreRat.le b a at hyx
      apply sound
      unfold PreRat.eqv PreRat.le at *
      omega

theorem le_total (x y : RatQ) : x ≤ y ∨ y ≤ x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change PreRat.le a b ∨ PreRat.le b a
      unfold PreRat.le
      omega

theorem lt_iff_le_not_le (x y : RatQ) : x < y ↔ x ≤ y ∧ ¬ y ≤ x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change PreRat.lt a b ↔ PreRat.le a b ∧ ¬ PreRat.le b a
      unfold PreRat.lt PreRat.le
      constructor
      · intro h
        exact ⟨by omega, fun hle => by omega⟩
      · intro ⟨_, hnot⟩
        omega

theorem le_of_lt {x y : RatQ} (h : x < y) : x ≤ y := ((lt_iff_le_not_le x y).mp h).1

theorem lt_of_lt_of_le {x y z : RatQ} (hxy : x < y) (hyz : y ≤ z) : x < z := by
  rw [lt_iff_le_not_le] at *
  exact ⟨le_trans hxy.1 hyz, fun hzx => hxy.2 (le_trans hyz hzx)⟩

theorem lt_of_le_of_lt {x y z : RatQ} (hxy : x ≤ y) (hyz : y < z) : x < z := by
  rw [lt_iff_le_not_le] at *
  exact ⟨le_trans hxy hyz.1, fun hzx => hyz.2 (le_trans hzx hxy)⟩

theorem lt_trans {x y z : RatQ} (hxy : x < y) (hyz : y < z) : x < z :=
  lt_of_lt_of_le hxy (le_of_lt hyz)

theorem ne_of_lt {x y : RatQ} (h : x < y) : x ≠ y := by
  intro heq; subst heq; exact ((lt_iff_le_not_le x x).mp h).2 (le_refl x)

theorem ne_of_gt {x y : RatQ} (h : y < x) : x ≠ y := (ne_of_lt h).symm

theorem not_le_of_lt {x y : RatQ} (h : x < y) : ¬ y ≤ x := ((lt_iff_le_not_le x y).mp h).2

instance : Trans (LE.le : RatQ → RatQ → Prop) (LE.le : RatQ → RatQ → Prop) (LE.le : RatQ → RatQ → Prop) :=
  ⟨fun h1 h2 => le_trans h1 h2⟩
instance : Trans (LE.le : RatQ → RatQ → Prop) (LT.lt : RatQ → RatQ → Prop) (LT.lt : RatQ → RatQ → Prop) :=
  ⟨fun h1 h2 => lt_of_le_of_lt h1 h2⟩
instance : Trans (LT.lt : RatQ → RatQ → Prop) (LE.le : RatQ → RatQ → Prop) (LT.lt : RatQ → RatQ → Prop) :=
  ⟨fun h1 h2 => lt_of_lt_of_le h1 h2⟩
instance : Trans (LT.lt : RatQ → RatQ → Prop) (LT.lt : RatQ → RatQ → Prop) (LT.lt : RatQ → RatQ → Prop) :=
  ⟨fun h1 h2 => lt_trans h1 h2⟩

theorem add_le_add_left {x y : RatQ} (h : x ≤ y) (z : RatQ) : z + x ≤ z + y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        change PreRat.le a b at h
        change PreRat.le (PreRat.add c a) (PreRat.add c b)
        unfold PreRat.le PreRat.add at *
        simp only [Int.natCast_mul, Int.add_mul]
        have he1 : c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int)) =
            c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have he2 : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) =
            (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have he3 : b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) =
            (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have hcc : (0 : Int) ≤ (c.den : Int) * (c.den : Int) :=
          Int.le_of_lt (Int.mul_pos c.den_int_pos c.den_int_pos)
        have hm := Int.mul_le_mul_of_nonneg_right h hcc
        omega

theorem add_le_add_right {x y : RatQ} (h : x ≤ y) (z : RatQ) : x + z ≤ y + z := by
  rw [add_comm x z, add_comm y z]; exact add_le_add_left h z

theorem add_le_add {a b c d : RatQ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem neg_le_neg {x y : RatQ} (h : x ≤ y) : -y ≤ -x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change PreRat.le a b at h
      change PreRat.le (PreRat.neg b) (PreRat.neg a)
      unfold PreRat.le PreRat.neg at *
      dsimp only at *
      rw [Int.neg_mul, Int.neg_mul]
      omega

theorem sub_le_sub {a b c d : RatQ} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c :=
  add_le_add h1 (neg_le_neg h2)

theorem sub_nonneg_iff {x y : RatQ} : (0 : RatQ) ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    have := add_le_add_right h y
    rwa [zero_add, sub_add_cancel] at this
  · intro h
    have := add_le_add_right h (-y)
    rwa [add_neg_cancel] at this

theorem mul_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change PreRat.le (PreRat.ofNat 0) a at hx
      change PreRat.le (PreRat.ofNat 0) b at hy
      change PreRat.le (PreRat.ofNat 0) (PreRat.mul a b)
      unfold PreRat.le PreRat.mul PreRat.ofNat PreRat.ofInt at *
      simp only [Int.natCast_zero, Int.natCast_one, Int.zero_mul, Int.mul_one] at *
      exact Int.mul_nonneg hx hy

theorem mul_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      change PreRat.lt (PreRat.ofNat 0) a at hx
      change PreRat.lt (PreRat.ofNat 0) b at hy
      change PreRat.lt (PreRat.ofNat 0) (PreRat.mul a b)
      unfold PreRat.lt PreRat.mul PreRat.ofNat PreRat.ofInt at *
      simp only [Int.natCast_zero, Int.natCast_one, Int.zero_mul, Int.mul_one] at *
      exact Int.mul_pos hx hy

theorem mul_le_mul_of_nonneg_left {x y z : RatQ} (h : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y := by
  rw [← sub_nonneg_iff] at h ⊢
  rw [← mul_sub]
  exact mul_nonneg hz h

theorem mul_le_mul_of_nonneg_right {x y z : RatQ} (h : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  rw [mul_comm x z, mul_comm y z]; exact mul_le_mul_of_nonneg_left h hz

theorem mul_le_mul_of_nonneg {a b c d : RatQ} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_left hcd ha) (mul_le_mul_of_nonneg_right hab (le_trans hc hcd))

theorem sq_nonneg (x : RatQ) : 0 ≤ x * x := by
  rcases le_total 0 x with h | h
  · exact mul_nonneg h h
  · have hn : 0 ≤ -x := by
      have := neg_le_neg h; rwa [neg_zero] at this
    have hsq := mul_nonneg hn hn
    rwa [neg_mul, mul_neg, neg_neg] at hsq

theorem inv_pos {x : RatQ} (hx : 0 < x) : 0 < inv x := by
  induction x using Quot.ind with
  | _ a =>
    change PreRat.lt (PreRat.ofNat 0) a at hx
    change PreRat.lt (PreRat.ofNat 0) (PreRat.inv a)
    unfold PreRat.lt PreRat.ofNat PreRat.ofInt at hx
    simp only [Int.natCast_zero, Int.natCast_one, Int.zero_mul, Int.mul_one] at hx
    have ha0 : a.num ≠ 0 := by omega
    unfold PreRat.lt PreRat.inv PreRat.ofNat PreRat.ofInt
    simp only [ha0, hx, ↓reduceDIte, ↓reduceIte, Int.natCast_zero, Int.natCast_one, Int.zero_mul, Int.mul_one]
    exact a.den_int_pos

theorem div_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x / y :=
  mul_nonneg hx (le_of_lt (inv_pos hy))

theorem div_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x / y :=
  mul_pos hx (inv_pos hy)

theorem div_le_iff {a b c : RatQ} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rwa [div_mul_cancel a (ne_of_gt hc)] at this
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rwa [mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one] at this

theorem le_div_iff {a b c : RatQ} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rwa [div_mul_cancel b (ne_of_gt hc)] at this
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rwa [mul_assoc, mul_inv_cancel (ne_of_gt hc), mul_one] at this

theorem div_le_div_of_nonneg_right {a b c : RatQ} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right hab (le_of_lt (inv_pos hc))

theorem ofNat_nonneg (n : Nat) : (0 : RatQ) ≤ ofNat n := by
  change PreRat.le (PreRat.ofNat 0) (PreRat.ofNat n)
  unfold PreRat.le PreRat.ofNat PreRat.ofInt
  simp only [Int.natCast_zero, Int.natCast_one, Int.mul_one]
  omega

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : RatQ) < ofNat n := by
  change PreRat.lt (PreRat.ofNat 0) (PreRat.ofNat n)
  unfold PreRat.lt PreRat.ofNat PreRat.ofInt
  simp only [Int.natCast_zero, Int.natCast_one, Int.mul_one]
  omega

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  change PreRat.le (PreRat.ofNat m) (PreRat.ofNat n)
  unfold PreRat.le PreRat.ofNat PreRat.ofInt
  simp only [Int.natCast_one, Int.mul_one]
  omega

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : ofNat m < ofNat n := by
  change PreRat.lt (PreRat.ofNat m) (PreRat.ofNat n)
  unfold PreRat.lt PreRat.ofNat PreRat.ofInt
  simp only [Int.natCast_one, Int.mul_one]
  omega

theorem invNat_pos {n : Nat} (hn : 0 < n) : (0 : RatQ) < invNat n := by
  rw [invNat_eq_one_div n hn]
  exact div_pos (ofNat_pos Nat.zero_lt_one) (ofNat_pos hn)

theorem invNat_nonneg {n : Nat} (hn : 0 < n) : (0 : RatQ) ≤ invNat n :=
  le_of_lt (invNat_pos hn)

theorem invNat_le_invNat {m n : Nat} (hm : 0 < m) (hmn : m ≤ n) : invNat n ≤ invNat m := by
  have hn : 0 < n := Nat.lt_of_lt_of_le hm hmn
  rw [invNat_eq_one_div m hm, invNat_eq_one_div n hn]
  rw [le_div_iff (ofNat_pos hm), div_mul_eq_mul_div, one_mul, div_le_iff (ofNat_pos hn), one_mul]
  exact ofNat_le_ofNat hmn

theorem le_ceilNat (x : RatQ) : x ≤ ofNat (ceilNat x) := by
  induction x using Quot.ind with
  | _ a =>
    change PreRat.le a (PreRat.ofNat (PreRat.ceilNat a))
    unfold PreRat.le PreRat.ceilNat PreRat.ofNat PreRat.ofInt
    simp only [Int.natCast_one, Int.mul_one]
    by_cases ha : a.num ≤ 0
    · simp only [ha, ↓reduceIte]; omega
    · simp only [ha, ↓reduceIte]
      have hmod := Nat.div_add_mod (a.num.natAbs + a.den - 1) a.den
      have hlt := Nat.mod_lt (a.num.natAbs + a.den - 1) a.den_pos
      have hmul : (a.num.natAbs + a.den - 1) / a.den * a.den =
          a.den * ((a.num.natAbs + a.den - 1) / a.den) := Nat.mul_comm _ _
      have hge : a.num.natAbs ≤ (a.num.natAbs + a.den - 1) / a.den * a.den := by omega
      have hna : (a.num.natAbs : Int) = a.num := by omega
      have hge_int : (a.num.natAbs : Int) ≤ (((a.num.natAbs + a.den - 1) / a.den * a.den : Nat) : Int) :=
        Int.ofNat_le.mpr hge
      rw [Int.natCast_mul] at hge_int
      omega

theorem ceilNat_le_of_le {x : RatQ} {n : Nat} (h : x ≤ ofNat n) : ceilNat x ≤ n := by
  induction x using Quot.ind with
  | _ a =>
    change PreRat.le a (PreRat.ofNat n) at h
    change PreRat.ceilNat a ≤ n
    unfold PreRat.le PreRat.ofNat PreRat.ofInt at h
    simp only [Int.natCast_one, Int.mul_one] at h
    unfold PreRat.ceilNat
    by_cases ha : a.num ≤ 0
    · simp only [ha, ↓reduceIte]; omega
    · simp only [ha, ↓reduceIte]
      have hna : (a.num.natAbs : Int) = a.num := by omega
      have hnat : a.num.natAbs ≤ n * a.den := by
        have hcast : (a.num.natAbs : Int) ≤ ((n * a.den : Nat) : Int) := by
          rw [Int.natCast_mul, hna]; exact h
        exact Int.ofNat_le.mp hcast
      have hmod : a.den * ((a.num.natAbs + a.den - 1) / a.den) + (a.num.natAbs + a.den - 1) % a.den =
          a.num.natAbs + a.den - 1 := Nat.div_add_mod _ _
      have hlt : (a.num.natAbs + a.den - 1) % a.den < a.den := Nat.mod_lt _ a.den_pos
      have hmul : (a.num.natAbs + a.den - 1) / a.den * a.den =
          a.den * ((a.num.natAbs + a.den - 1) / a.den) := Nat.mul_comm _ _
      by_cases hgt : n < (a.num.natAbs + a.den - 1) / a.den
      · have h1 : (n + 1) * a.den ≤ (a.num.natAbs + a.den - 1) / a.den * a.den :=
          Nat.mul_le_mul_right a.den hgt
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      · omega

theorem le_of_forall_add_invNat {x y c : RatQ} (_hc : 0 ≤ c)
    (h : ∀ k : Nat, x ≤ y + c * invNat (k + 1)) : x ≤ y := by
  rcases le_total x y with hxy | hyx
  · exact hxy
  · by_cases hlt : y < x
    · have hd : 0 < x - y := by
        rw [lt_iff_le_not_le] at hlt ⊢
        constructor
        · exact sub_nonneg_iff.mpr hlt.1
        · intro h0
          have h1 := add_le_add_right h0 y
          rw [sub_add_cancel, zero_add] at h1
          exact hlt.2 h1
      let K := ceilNat (c / (x - y))
      have hK := h K
      have hKpos : (0 : RatQ) < ofNat (K + 1) := ofNat_pos (Nat.succ_pos K)
      have hKgt : c / (x - y) < ofNat (K + 1) := by
        calc c / (x - y) ≤ ofNat K := le_ceilNat _
          _ < ofNat (K + 1) := ofNat_lt_ofNat (Nat.lt_succ_self K)
      have hmul : c < ofNat (K + 1) * (x - y) := by
        rw [lt_iff_le_not_le] at hKgt ⊢
        constructor
        · exact (div_le_iff hd).mp hKgt.1
        · intro hle
          apply hKgt.2
          exact (le_div_iff hd).mpr hle
      have hsmall : c * invNat (K + 1) < x - y := by
        rw [invNat_eq_one_div (K + 1) (Nat.succ_pos K), ← mul_div_assoc, mul_one]
        rw [lt_iff_le_not_le]
        constructor
        · rw [div_le_iff hKpos, mul_comm]; exact le_of_lt hmul
        · intro hle
          have := (le_div_iff hKpos).mp hle
          rw [mul_comm] at this
          exact not_le_of_lt hmul this
      have hcontra : x - y ≤ c * invNat (K + 1) := by
        have h1 := add_le_add_right hK (-y)
        rw [add_comm y (c * invNat (K + 1))] at h1
        change x - y ≤ (c * invNat (K + 1) + y) - y at h1
        rwa [add_sub_cancel] at h1
      exact absurd hcontra (not_le_of_lt hsmall)
    · have heq : x = y := by
        by_cases he : x = y
        · exact he
        · exfalso; apply hlt
          rw [lt_iff_le_not_le]
          exact ⟨hyx, fun h2 => he (le_antisymm h2 hyx)⟩
      rw [heq]; exact le_refl y

/-! ### Absolute value lemmas -/

theorem abs_nonneg (x : RatQ) : 0 ≤ abs x := by
  induction x using Quot.ind with
  | _ a =>
    change PreRat.le (PreRat.ofNat 0) (PreRat.abs a)
    unfold PreRat.le PreRat.abs PreRat.ofNat PreRat.ofInt
    simp only [Int.natCast_zero, Int.natCast_one, Int.zero_mul, Int.mul_one]
    omega

theorem abs_zero : abs (0 : RatQ) = 0 := by
  apply sound; unfold PreRat.eqv PreRat.abs PreRat.ofNat PreRat.ofInt; simp

theorem abs_neg (x : RatQ) : abs (-x) = abs x := by
  induction x using Quot.ind with
  | _ a =>
    apply sound
    unfold PreRat.eqv PreRat.abs PreRat.neg
    rw [Int.natAbs_neg]

theorem abs_of_nonneg {x : RatQ} (hx : 0 ≤ x) : abs x = x := by
  induction x using Quot.ind with
  | _ a =>
    change PreRat.le (PreRat.ofNat 0) a at hx
    unfold PreRat.le PreRat.ofNat PreRat.ofInt at hx
    simp only [Int.natCast_zero, Int.natCast_one, Int.zero_mul, Int.mul_one] at hx
    apply sound
    unfold PreRat.eqv PreRat.abs
    have hna : (a.num.natAbs : Int) = a.num := by omega
    rw [hna]

theorem abs_of_nonpos {x : RatQ} (hx : x ≤ 0) : abs x = -x := by
  have hn : 0 ≤ -x := by
    have := neg_le_neg hx; rwa [neg_zero] at this
  rw [← abs_neg, abs_of_nonneg hn]

theorem abs_le_iff {x b : RatQ} : abs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    constructor
    · intro hxb
      have hb0 : 0 ≤ b := le_trans h hxb
      have hnb : -b ≤ 0 := by have := neg_le_neg hb0; rwa [neg_zero] at this
      exact ⟨le_trans hnb h, hxb⟩
    · exact fun h2 => h2.2
  · rw [abs_of_nonpos h]
    constructor
    · intro hnx
      have hb0 : 0 ≤ b := le_trans (by have := neg_le_neg h; rwa [neg_zero] at this) hnx
      have hx_ge : -b ≤ x := by have := neg_le_neg hnx; rwa [neg_neg] at this
      exact ⟨hx_ge, le_trans h hb0⟩
    · intro ⟨h1, _⟩
      have := neg_le_neg h1
      rwa [neg_neg] at this

theorem le_abs_self (x : RatQ) : x ≤ abs x :=
  (abs_le_iff.mp (le_refl (abs x))).2

theorem neg_le_abs_self (x : RatQ) : -x ≤ abs x := by
  rw [← abs_neg]; exact le_abs_self (-x)

theorem abs_add_le (x y : RatQ) : abs (x + y) ≤ abs x + abs y := by
  rw [abs_le_iff]
  constructor
  · rw [neg_add]
    exact add_le_add (abs_le_iff.mp (le_refl (abs x))).1 (abs_le_iff.mp (le_refl (abs y))).1
  · exact add_le_add (le_abs_self x) (le_abs_self y)

theorem abs_sub_comm (x y : RatQ) : abs (x - y) = abs (y - x) := by
  rw [← neg_sub x y, abs_neg]

theorem abs_sub_le (x y z : RatQ) : abs (x - z) ≤ abs (x - y) + abs (y - z) := by
  have heq : x - z = (x - y) + (y - z) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-y),
        neg_add_cancel, zero_add]
  rw [heq]
  exact abs_add_le (x - y) (y - z)

theorem abs_mul (x y : RatQ) : abs (x * y) = abs x * abs y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      apply sound
      unfold PreRat.eqv PreRat.abs PreRat.mul
      rw [Int.natAbs_mul, Int.natCast_mul]

theorem abs_ofNat (n : Nat) : abs (ofNat n) = ofNat n :=
  abs_of_nonneg (ofNat_nonneg n)

theorem abs_pow (x : RatQ) (n : Nat) : abs (x ^ n) = (abs x) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact abs_ofNat 1
  | succ n ih => rw [pow_succ, pow_succ, abs_mul, ih]

theorem abs_eq_zero_iff {x : RatQ} : abs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 := abs_le_iff.mp (le_trans (le_of_eq h) (le_refl 0))
    rw [neg_zero] at h1
    exact le_antisymm h1.2 h1.1
  · intro h; rw [h]; exact abs_zero

theorem abs_div (x y : RatQ) (hy : 0 < y) : abs (x / y) = abs x / y := by
  have hne : y ≠ 0 := ne_of_gt hy
  have hmul : abs (x / y) * y = abs x := by
    calc abs (x / y) * y = abs (x / y) * abs y := by rw [abs_of_nonneg (le_of_lt hy)]
      _ = abs ((x / y) * y) := (abs_mul _ _).symm
      _ = abs x := by rw [div_mul_cancel x hne]
  calc abs (x / y) = (abs (x / y) * y) / y := (mul_div_cancel _ hne).symm
    _ = abs x / y := by rw [hmul]

theorem abs_sub_abs_le (x y : RatQ) : abs x - abs y ≤ abs (x - y) := by
  have h1 : x = (x - y) + y := (sub_add_cancel x y).symm
  have h2 : abs x ≤ abs (x - y) + abs y := by
    conv => lhs; rw [h1]
    exact abs_add_le (x - y) y
  have h3 := add_le_add_right h2 (-abs y)
  change abs x - abs y ≤ (abs (x - y) + abs y) - abs y at h3
  rwa [add_sub_cancel] at h3

end RatQ

end TrigCReal
