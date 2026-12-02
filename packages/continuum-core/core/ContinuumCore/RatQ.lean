/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The ContinuumCore Authors

ContinuumCore/RatQ.lean
Constructive ordered field of rationals (a quotient of pre-rationals), with decidable
equality and order, used by every ContinuumCore module.
Axioms used: propext and Quot.sound only. No external dependencies.
-/

namespace ContinuumCore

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

theorem eqv_refl (a : PreRat) : eqv a a := rfl

theorem eqv_symm {a b : PreRat} (h : eqv a b) : eqv b a := h.symm

private theorem int_mul_right_cancel {x y z : Int} (hz : z ≠ 0) (h : x * z = y * z) : x = y := by
  have hsub : (x - y) * z = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp hsub with hxy | hz0
  · omega
  · exact absurd hz0 hz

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
  if _ : 0 < a.num then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if _ : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    zero

def ceilNat (a : PreRat) : Nat :=
  if 0 < a.num then
    (a.num.toNat + a.den - 1) / a.den
  else
    0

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

theorem add_resp {a a' b b' : PreRat} (ha : eqv a a') (hb : eqv b b') :
    eqv (add a b) (add a' b') := by
  unfold eqv add at *
  simp only [Int.natCast_mul]
  calc (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) +
        (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
          rw [Int.add_mul]
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) +
        (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [ha, hb]
    _ = (a'.num * (b'.den : Int) + b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
          rw [Int.add_mul]
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem neg_resp {a a' : PreRat} (ha : eqv a a') : eqv (neg a) (neg a') := by
  unfold eqv neg at *
  simp only [Int.neg_mul, ha]

theorem mul_resp {a a' b b' : PreRat} (ha : eqv a a') (hb : eqv b b') :
    eqv (mul a b) (mul a' b') := by
  unfold eqv mul at *
  simp only [Int.natCast_mul]
  calc (a.num * b.num) * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha, hb]
    _ = (a'.num * b'.num) * ((a.den : Int) * (b.den : Int)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm]

theorem abs_resp {a a' : PreRat} (ha : eqv a a') : eqv (abs a) (abs a') := by
  unfold eqv abs at *
  have h1 : (a.num * (a'.den : Int)).natAbs = (a'.num * (a.den : Int)).natAbs := by rw [ha]
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
  have h2 : ((a.num.natAbs * a'.den : Nat) : Int) = ((a'.num.natAbs * a.den : Nat) : Int) :=
    congrArg Int.ofNat h1
  simpa only [Int.natCast_mul] using h2

private theorem sign_eq_of_eqv {a b : PreRat} (h : eqv a b) :
    (0 < a.num ↔ 0 < b.num) ∧ (a.num < 0 ↔ b.num < 0) := by
  have ha := a.den_int_pos
  have hb := b.den_int_pos
  unfold eqv at h
  constructor
  · constructor <;> intro hpos
    · have : 0 < a.num * (b.den : Int) := Int.mul_pos hpos hb
      rw [h] at this
      rcases Decidable.em (b.num ≤ 0) with hbn | hbn
      · have hle : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hbn (by omega)
        omega
      · omega
    · have : 0 < b.num * (a.den : Int) := Int.mul_pos hpos ha
      rw [← h] at this
      rcases Decidable.em (a.num ≤ 0) with han | han
      · have hle : a.num * (b.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg han (by omega)
        omega
      · omega
  · constructor <;> intro hneg
    · have : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos hneg hb
      rw [h] at this
      rcases Decidable.em (0 ≤ b.num) with hbp | hbp
      · have hge : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hbp (by omega)
        omega
      · omega
    · have : b.num * (a.den : Int) < 0 := Int.mul_neg_of_neg_of_pos hneg ha
      rw [← h] at this
      rcases Decidable.em (0 ≤ a.num) with hap | hap
      · have hge : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg hap (by omega)
        omega
      · omega

theorem inv_resp {a b : PreRat} (h : eqv a b) : eqv (inv a) (inv b) := by
  have hs := sign_eq_of_eqv h
  unfold inv
  rcases Decidable.em (0 < a.num) with hp | hp
  · have hpb : 0 < b.num := hs.1.mp hp
    simp only [hp, hpb, dite_true, eqv]
    have ha : (a.num.toNat : Int) = a.num := by omega
    have hb : (b.num.toNat : Int) = b.num := by omega
    rw [ha, hb]
    unfold eqv at h
    calc (a.den : Int) * b.num = b.num * (a.den : Int) := Int.mul_comm _ _
      _ = a.num * (b.den : Int) := h.symm
      _ = (b.den : Int) * a.num := Int.mul_comm _ _
  · have hpb : ¬ 0 < b.num := fun x => hp (hs.1.mpr x)
    simp only [hp, hpb, dite_false]
    rcases Decidable.em (a.num < 0) with hn | hn
    · have hnb : b.num < 0 := hs.2.mp hn
      simp only [hn, hnb, dite_true, eqv]
      have ha : ((-a.num).toNat : Int) = -a.num := by omega
      have hb : ((-b.num).toNat : Int) = -b.num := by omega
      rw [ha, hb]
      unfold eqv at h
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      calc (a.den : Int) * b.num = b.num * (a.den : Int) := Int.mul_comm _ _
        _ = a.num * (b.den : Int) := h.symm
        _ = (b.den : Int) * a.num := Int.mul_comm _ _
    · have hnb : ¬ b.num < 0 := fun x => hn (hs.2.mpr x)
      simp only [hn, hnb, dite_false]
      exact eqv_refl zero

private theorem nat_ceil_spec {p q : Nat} (hp : 0 < p) (hq : 0 < q) :
    ((p + q - 1) / q - 1) * q < p ∧ p ≤ ((p + q - 1) / q) * q := by
  have hdm : (p + q - 1) = q * ((p + q - 1) / q) + (p + q - 1) % q := (Nat.div_add_mod _ _).symm
  have hmod : (p + q - 1) % q < q := Nat.mod_lt _ hq
  have hmul : ((p + q - 1) / q) * q = q * ((p + q - 1) / q) := Nat.mul_comm _ _
  have hpos_div : 0 < (p + q - 1) / q := by
    have : q ≤ p + q - 1 := by omega
    exact Nat.div_pos this hq
  constructor
  · have hsub : ((p + q - 1) / q - 1) * q + q = ((p + q - 1) / q) * q := by
      have hk : ((p + q - 1) / q - 1) + 1 = (p + q - 1) / q := by omega
      calc ((p + q - 1) / q - 1) * q + q
          = (((p + q - 1) / q - 1) + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
        _ = ((p + q - 1) / q) * q := by rw [hk]
    omega
  · omega

private theorem nat_ceil_le_of_eq {p1 q1 p2 q2 : Nat} (hp1 : 0 < p1) (hq1 : 0 < q1)
    (hp2 : 0 < p2) (hq2 : 0 < q2) (heq : p1 * q2 = p2 * q1) :
    (p1 + q1 - 1) / q1 ≤ (p2 + q2 - 1) / q2 := by
  let k1 := (p1 + q1 - 1) / q1
  let k2 := (p2 + q2 - 1) / q2
  have h1 := nat_ceil_spec hp1 hq1
  have h2 := nat_ceil_spec hp2 hq2
  have hlt1 : (k1 - 1) * q1 * q2 < p1 * q2 := Nat.mul_lt_mul_of_pos_right h1.1 hq2
  have hle2 : p2 * q1 ≤ k2 * q2 * q1 := Nat.mul_le_mul_right q1 h2.2
  have hchain : (k1 - 1) * (q1 * q2) < k2 * (q1 * q2) := by
    have ha : (k1 - 1) * (q1 * q2) = (k1 - 1) * q1 * q2 := (Nat.mul_assoc _ _ _).symm
    have hb : k2 * (q1 * q2) = k2 * q2 * q1 := by
      rw [Nat.mul_comm q1 q2, Nat.mul_assoc]
    omega
  have hklt : k1 - 1 < k2 := by
    rcases Decidable.em (k1 - 1 < k2) with h | h
    · exact h
    · have hge : k2 ≤ k1 - 1 := Nat.le_of_not_lt h
      have := Nat.mul_le_mul_right (q1 * q2) hge
      omega
  change k1 ≤ k2
  omega

theorem ceilNat_resp {a b : PreRat} (h : eqv a b) : ceilNat a = ceilNat b := by
  have hs := sign_eq_of_eqv h
  unfold ceilNat
  rcases Decidable.em (0 < a.num) with hp | hp
  · have hpb : 0 < b.num := hs.1.mp hp
    simp only [hp, hpb, ↓reduceIte]
    have ha : (a.num.toNat : Int) = a.num := by omega
    have hb : (b.num.toNat : Int) = b.num := by omega
    have hnat_eq : a.num.toNat * b.den = b.num.toNat * a.den := by
      unfold eqv at h
      have : ((a.num.toNat * b.den : Nat) : Int) = ((b.num.toNat * a.den : Nat) : Int) := by
        simp only [Int.natCast_mul, ha, hb]
        exact h
      exact Int.ofNat.inj this
    have h1 := nat_ceil_le_of_eq (by omega) a.den_pos (by omega) b.den_pos hnat_eq
    have h2 := nat_ceil_le_of_eq (by omega) b.den_pos (by omega) a.den_pos hnat_eq.symm
    omega
  · have hpb : ¬ 0 < b.num := fun x => hp (hs.1.mpr x)
    simp only [hp, hpb, ↓reduceIte]

private theorem le_of_mul_pos {x y z : Int} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  rcases Decidable.em (x ≤ y) with hxy | hxy
  · exact hxy
  · have hlt : y < x := by omega
    have hmul : y * z < x * z := Int.mul_lt_mul_of_pos_right hlt hz
    omega

private theorem lt_of_mul_pos {x y z : Int} (hz : 0 < z) (h : x * z < y * z) : x < y := by
  rcases Decidable.em (x < y) with hxy | hxy
  · exact hxy
  · have hle : y ≤ x := by omega
    have hmul : y * z ≤ x * z := Int.mul_le_mul_of_nonneg_right hle (by omega)
    omega

theorem le_resp_imp {a a' b b' : PreRat} (ha : eqv a a') (hb : eqv b b') (h : le a b) :
    le a' b' := by
  unfold eqv le at *
  have hz : (0 : Int) < (a.den : Int) * (b.den : Int) := Int.mul_pos a.den_int_pos b.den_int_pos
  have hmul : (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) ≤
              (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    have lhs_eq : (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) =
        (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
      calc (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int))
          = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [← ha]
        _ = (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm]
    have rhs_eq : (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) =
        (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
      calc (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int))
          = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [← hb]
        _ = (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [lhs_eq, rhs_eq]
    have hp : (0 : Int) ≤ (a'.den : Int) * (b'.den : Int) :=
      Int.le_of_lt (Int.mul_pos a'.den_int_pos b'.den_int_pos)
    exact Int.mul_le_mul_of_nonneg_right h hp
  exact le_of_mul_pos hz hmul

theorem lt_resp_imp {a a' b b' : PreRat} (ha : eqv a a') (hb : eqv b b') (h : lt a b) :
    lt a' b' := by
  unfold eqv lt at *
  have hz : (0 : Int) < (a.den : Int) * (b.den : Int) := Int.mul_pos a.den_int_pos b.den_int_pos
  have hmul : (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) <
              (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    have lhs_eq : (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) =
        (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
      calc (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int))
          = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [← ha]
        _ = (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm]
    have rhs_eq : (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) =
        (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
      calc (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int))
          = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [← hb]
        _ = (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [lhs_eq, rhs_eq]
    have hp : (0 : Int) < (a'.den : Int) * (b'.den : Int) :=
      Int.mul_pos a'.den_int_pos b'.den_int_pos
    exact Int.mul_lt_mul_of_pos_right h hp
  exact lt_of_mul_pos hz hmul

end PreRat

/-- The rationals as the quotient RatQ = PreRat / eqv. -/
def RatQ : Type := Quot PreRat.eqv

namespace RatQ

private def lift₂ {β : Sort u} (f : PreRat → PreRat → β)
    (h1 : ∀ a b1 b2, PreRat.eqv b1 b2 → f a b1 = f a b2)
    (h2 : ∀ a1 a2 b, PreRat.eqv a1 a2 → f a1 b = f a2 b) : RatQ → RatQ → β :=
  Quot.lift (fun a => Quot.lift (f a) (h1 a))
    (fun a1 a2 ha => funext fun q => by
      induction q using Quot.ind with | _ b => exact h2 a1 a2 b ha)

def mk (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ :=
  Quot.mk PreRat.eqv ⟨n, d, hd⟩

def ofInt (n : Int) : RatQ := Quot.mk PreRat.eqv (PreRat.ofInt n)
def ofNat (n : Nat) : RatQ := Quot.mk PreRat.eqv (PreRat.ofNat n)
def zero : RatQ := ofNat 0
def one : RatQ := ofNat 1

theorem sound {a b : PreRat} (h : PreRat.eqv a b) :
    Quot.mk PreRat.eqv a = Quot.mk PreRat.eqv b :=
  Quot.sound h

def add : RatQ → RatQ → RatQ :=
  lift₂ (fun a b => Quot.mk PreRat.eqv (PreRat.add a b))
    (fun a _ _ hb => sound (PreRat.add_resp (PreRat.eqv_refl a) hb))
    (fun _ _ b ha => sound (PreRat.add_resp ha (PreRat.eqv_refl b)))

def neg : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk PreRat.eqv (PreRat.neg a))
    (fun _ _ ha => sound (PreRat.neg_resp ha))

def sub (a b : RatQ) : RatQ := add a (neg b)

def mul : RatQ → RatQ → RatQ :=
  lift₂ (fun a b => Quot.mk PreRat.eqv (PreRat.mul a b))
    (fun a _ _ hb => sound (PreRat.mul_resp (PreRat.eqv_refl a) hb))
    (fun _ _ b ha => sound (PreRat.mul_resp ha (PreRat.eqv_refl b)))

def abs : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk PreRat.eqv (PreRat.abs a))
    (fun _ _ ha => sound (PreRat.abs_resp ha))

def inv : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk PreRat.eqv (PreRat.inv a))
    (fun _ _ ha => sound (PreRat.inv_resp ha))

def div (a b : RatQ) : RatQ := mul a (inv b)

def invNat (n : Nat) : RatQ := inv (ofNat n)

def ceilNat : RatQ → Nat :=
  Quot.lift PreRat.ceilNat (fun _ _ h => PreRat.ceilNat_resp h)

def pow (a : RatQ) : Nat → RatQ
  | 0 => one
  | n + 1 => mul (pow a n) a

def le : RatQ → RatQ → Prop :=
  lift₂ PreRat.le
    (fun a _ _ hb => propext ⟨PreRat.le_resp_imp (PreRat.eqv_refl a) hb,
                               PreRat.le_resp_imp (PreRat.eqv_refl a) (PreRat.eqv_symm hb)⟩)
    (fun _ _ b ha => propext ⟨PreRat.le_resp_imp ha (PreRat.eqv_refl b),
                               PreRat.le_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_refl b)⟩)

def lt : RatQ → RatQ → Prop :=
  lift₂ PreRat.lt
    (fun a _ _ hb => propext ⟨PreRat.lt_resp_imp (PreRat.eqv_refl a) hb,
                               PreRat.lt_resp_imp (PreRat.eqv_refl a) (PreRat.eqv_symm hb)⟩)
    (fun _ _ b ha => propext ⟨PreRat.lt_resp_imp ha (PreRat.eqv_refl b),
                               PreRat.lt_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_refl b)⟩)

instance : Add RatQ := ⟨add⟩
instance : Neg RatQ := ⟨neg⟩
instance : Sub RatQ := ⟨sub⟩
instance : Mul RatQ := ⟨mul⟩
instance : Div RatQ := ⟨div⟩
instance : HPow RatQ Nat RatQ := ⟨pow⟩
instance (n : Nat) : OfNat RatQ n := ⟨ofNat n⟩
instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩

theorem mk_eq_mk_iff {a b : PreRat} :
    Quot.mk PreRat.eqv a = Quot.mk PreRat.eqv b ↔ PreRat.eqv a b := by
  constructor
  · intro h
    have h1 : le (Quot.mk PreRat.eqv a) (Quot.mk PreRat.eqv b) := by
      rw [h]; exact Int.le_refl _
    have h2 : le (Quot.mk PreRat.eqv b) (Quot.mk PreRat.eqv a) := by
      rw [h]; exact Int.le_refl _
    change PreRat.le a b at h1
    change PreRat.le b a at h2
    unfold PreRat.le at h1 h2
    unfold PreRat.eqv
    omega
  · exact sound

-- Decidable equality and order via Bool-valued lifts
private def eqBool : RatQ → RatQ → Bool :=
  lift₂ (fun a b => decide (PreRat.eqv a b))
    (fun a b1 b2 hb => by
      have hiff : PreRat.eqv a b1 ↔ PreRat.eqv a b2 :=
        ⟨fun h => PreRat.eqv_trans h hb, fun h => PreRat.eqv_trans h (PreRat.eqv_symm hb)⟩
      rcases Decidable.em (PreRat.eqv a b1) with h1 | h1
      · simp [h1, hiff.mp h1]
      · have h2 : ¬ PreRat.eqv a b2 := fun x => h1 (hiff.mpr x)
        simp [h1, h2])
    (fun a1 a2 b ha => by
      have hiff : PreRat.eqv a1 b ↔ PreRat.eqv a2 b :=
        ⟨fun h => PreRat.eqv_trans (PreRat.eqv_symm ha) h, fun h => PreRat.eqv_trans ha h⟩
      rcases Decidable.em (PreRat.eqv a1 b) with h1 | h1
      · simp [h1, hiff.mp h1]
      · have h2 : ¬ PreRat.eqv a2 b := fun x => h1 (hiff.mpr x)
        simp [h1, h2])

private theorem eqBool_iff (x y : RatQ) : eqBool x y = true ↔ x = y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  change decide (PreRat.eqv a b) = true ↔ Quot.mk PreRat.eqv a = Quot.mk PreRat.eqv b
  rw [decide_eq_true_eq, mk_eq_mk_iff]

instance : DecidableEq RatQ := fun x y =>
  match h : eqBool x y with
  | true => isTrue ((eqBool_iff x y).mp h)
  | false => isFalse (fun heq => by have := (eqBool_iff x y).mpr heq; rw [h] at this; cases this)

private def leBool : RatQ → RatQ → Bool :=
  lift₂ (fun a b => decide (PreRat.le a b))
    (fun a b1 b2 hb => by
      have hiff : PreRat.le a b1 ↔ PreRat.le a b2 :=
        ⟨PreRat.le_resp_imp (PreRat.eqv_refl a) hb,
         PreRat.le_resp_imp (PreRat.eqv_refl a) (PreRat.eqv_symm hb)⟩
      rcases Decidable.em (PreRat.le a b1) with h1 | h1
      · simp [h1, hiff.mp h1]
      · have h2 : ¬ PreRat.le a b2 := fun x => h1 (hiff.mpr x)
        simp [h1, h2])
    (fun a1 a2 b ha => by
      have hiff : PreRat.le a1 b ↔ PreRat.le a2 b :=
        ⟨PreRat.le_resp_imp ha (PreRat.eqv_refl b),
         PreRat.le_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_refl b)⟩
      rcases Decidable.em (PreRat.le a1 b) with h1 | h1
      · simp [h1, hiff.mp h1]
      · have h2 : ¬ PreRat.le a2 b := fun x => h1 (hiff.mpr x)
        simp [h1, h2])

private theorem leBool_iff (x y : RatQ) : leBool x y = true ↔ x ≤ y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  change decide (PreRat.le a b) = true ↔ PreRat.le a b
  exact ⟨of_decide_eq_true, decide_eq_true⟩

instance (x y : RatQ) : Decidable (x ≤ y) :=
  match h : leBool x y with
  | true => isTrue ((leBool_iff x y).mp h)
  | false => isFalse (fun hle => by have := (leBool_iff x y).mpr hle; rw [h] at this; cases this)

instance (x y : RatQ) : Decidable (RatQ.le x y) := inferInstanceAs (Decidable (x ≤ y))

private def ltBool : RatQ → RatQ → Bool :=
  lift₂ (fun a b => decide (PreRat.lt a b))
    (fun a b1 b2 hb => by
      have hiff : PreRat.lt a b1 ↔ PreRat.lt a b2 :=
        ⟨PreRat.lt_resp_imp (PreRat.eqv_refl a) hb,
         PreRat.lt_resp_imp (PreRat.eqv_refl a) (PreRat.eqv_symm hb)⟩
      rcases Decidable.em (PreRat.lt a b1) with h1 | h1
      · simp [h1, hiff.mp h1]
      · have h2 : ¬ PreRat.lt a b2 := fun x => h1 (hiff.mpr x)
        simp [h1, h2])
    (fun a1 a2 b ha => by
      have hiff : PreRat.lt a1 b ↔ PreRat.lt a2 b :=
        ⟨PreRat.lt_resp_imp ha (PreRat.eqv_refl b),
         PreRat.lt_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_refl b)⟩
      rcases Decidable.em (PreRat.lt a1 b) with h1 | h1
      · simp [h1, hiff.mp h1]
      · have h2 : ¬ PreRat.lt a2 b := fun x => h1 (hiff.mpr x)
        simp [h1, h2])

private theorem ltBool_iff (x y : RatQ) : ltBool x y = true ↔ x < y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  change decide (PreRat.lt a b) = true ↔ PreRat.lt a b
  exact ⟨of_decide_eq_true, decide_eq_true⟩

instance (x y : RatQ) : Decidable (x < y) :=
  match h : ltBool x y with
  | true => isTrue ((ltBool_iff x y).mp h)
  | false => isFalse (fun hlt => by have := (ltBool_iff x y).mpr hlt; rw [h] at this; cases this)

instance (x y : RatQ) : Decidable (RatQ.lt x y) := inferInstanceAs (Decidable (x < y))

def min (a b : RatQ) : RatQ := if a ≤ b then a else b
def max (a b : RatQ) : RatQ := if a ≤ b then b else a

/-! ### Commutative Ring Laws -/

theorem add_comm (x y : RatQ) : x + y = y + x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply sound
  unfold PreRat.eqv PreRat.add
  simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * (b.den : Int)) (b.num * (a.den : Int)), Int.mul_comm (b.den : Int) (a.den : Int)]

theorem add_assoc (x y z : RatQ) : (x + y) + z = x + (y + z) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  apply sound
  unfold PreRat.eqv PreRat.add
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc]
  have h2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have h3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
            c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  omega

theorem add_left_comm (x y z : RatQ) : x + (y + z) = y + (x + z) := by
  rw [← add_assoc, add_comm x y, add_assoc]

theorem zero_add (x : RatQ) : (0 : RatQ) + x = x := by
  induction x using Quot.ind with | _ a =>
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.ofNat PreRat.ofInt
  simp only [Int.natCast_mul, Int.ofNat_zero, Int.zero_mul, Int.zero_add, Int.ofNat_one, Int.mul_one, Int.one_mul]

theorem add_zero (x : RatQ) : x + 0 = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : RatQ) : x + (-x) = 0 := by
  induction x using Quot.ind with | _ a =>
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.neg PreRat.ofNat PreRat.ofInt
  simp only [Int.neg_mul, Int.ofNat_zero, Int.zero_mul, Int.ofNat_one, Int.mul_one]
  omega

theorem neg_add_cancel (x : RatQ) : (-x) + x = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (x y : RatQ) : x - y = x + (-y) := rfl

theorem sub_self (x : RatQ) : x - x = 0 := add_neg_cancel x

theorem sub_zero (x : RatQ) : x - 0 = x := by
  rw [sub_eq_add_neg]
  have h0 : -(0 : RatQ) = 0 := by
    apply sound; unfold PreRat.eqv PreRat.neg PreRat.ofNat PreRat.ofInt; simp
  rw [h0, add_zero]

theorem zero_sub (x : RatQ) : 0 - x = -x := by
  rw [sub_eq_add_neg, zero_add]

theorem neg_neg (x : RatQ) : -(-x) = x := by
  induction x using Quot.ind with | _ a =>
  apply sound
  unfold PreRat.eqv PreRat.neg
  simp [Int.neg_neg]

theorem sub_add_cancel (x y : RatQ) : (x - y) + y = x := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (x y : RatQ) : (x + y) - y = x := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem mul_comm (x y : RatQ) : x * y = y * x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply sound
  unfold PreRat.eqv PreRat.mul
  simp only [Int.natCast_mul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem mul_assoc (x y z : RatQ) : (x * y) * z = x * (y * z) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  apply sound
  unfold PreRat.eqv PreRat.mul
  simp only [Int.natCast_mul, Int.mul_assoc]

theorem mul_left_comm (x y z : RatQ) : x * (y * z) = y * (x * z) := by
  rw [← mul_assoc, mul_comm x y, mul_assoc]

theorem one_mul (x : RatQ) : (1 : RatQ) * x = x := by
  induction x using Quot.ind with | _ a =>
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt
  simp only [Int.natCast_mul, Int.ofNat_one, Int.one_mul]

theorem mul_one (x : RatQ) : x * 1 = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : RatQ) : (0 : RatQ) * x = 0 := by
  induction x using Quot.ind with | _ a =>
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt
  simp only [Int.ofNat_zero, Int.zero_mul]

theorem mul_zero (x : RatQ) : x * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem mul_add (x y z : RatQ) : x * (y + z) = x * y + x * z := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.add
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  have h1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  have h2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [h1, h2]

theorem add_mul (x y z : RatQ) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : RatQ) : (-x) * y = -(x * y) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.neg
  simp only [Int.neg_mul]

theorem mul_neg (x y : RatQ) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem mul_sub (x y z : RatQ) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (x y z : RatQ) : (x - y) * z = x * z - y * z := by
  rw [mul_comm, mul_sub, mul_comm z x, mul_comm z y]

theorem neg_add (x y : RatQ) : -(x + y) = (-x) + (-y) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.neg
  simp only [Int.neg_mul, Int.neg_add]

theorem neg_sub (x y : RatQ) : -(x - y) = y - x := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem neg_zero : -(0 : RatQ) = 0 := by
  apply sound
  unfold PreRat.eqv PreRat.neg PreRat.ofNat PreRat.ofInt
  simp

/-! ### Field Division & Inverse Laws -/

theorem mul_inv_cancel {x : RatQ} (hx : x ≠ 0) : x * inv x = 1 := by
  induction x using Quot.ind with | _ a =>
  have hne : a.num ≠ 0 := by
    intro h0
    apply hx
    apply sound
    unfold PreRat.eqv PreRat.ofNat PreRat.ofInt
    simp [h0]
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.inv PreRat.ofNat PreRat.ofInt
  rcases Decidable.em (0 < a.num) with hp | hp
  · simp only [hp, dite_true, Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.one_mul]
    have ha : (a.num.toNat : Int) = a.num := by omega
    rw [ha, Int.mul_comm]
  · have hn : a.num < 0 := by omega
    simp only [hp, hn, dite_false, dite_true, Int.natCast_mul, Int.ofNat_one, Int.mul_one, Int.one_mul]
    have ha : ((-a.num).toNat : Int) = -a.num := by omega
    rw [ha, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem inv_mul_cancel {x : RatQ} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

theorem div_self {x : RatQ} (hx : x ≠ 0) : x / x = 1 := mul_inv_cancel hx

theorem div_mul_cancel {x y : RatQ} (hy : y ≠ 0) : (x / y) * y = x := by
  change (x * inv y) * y = x
  rw [mul_assoc, inv_mul_cancel hy, mul_one]

theorem mul_div_cancel {x y : RatQ} (hy : y ≠ 0) : (x * y) / y = x := by
  change (x * y) * inv y = x
  rw [mul_assoc, mul_inv_cancel hy, mul_one]

theorem div_one (x : RatQ) : x / 1 = x := by
  have h1 : inv (1 : RatQ) = 1 := by
    have := mul_inv_cancel (by decide : (1 : RatQ) ≠ 0)
    rwa [one_mul] at this
  change x * inv 1 = x
  rw [h1, mul_one]

theorem zero_div (x : RatQ) : (0 : RatQ) / x = 0 := zero_mul (inv x)

theorem div_add_div_same (x y z : RatQ) : x / z + y / z = (x + y) / z := by
  change x * inv z + y * inv z = (x + y) * inv z
  rw [add_mul]

theorem div_sub_div_same (x y z : RatQ) : x / z - y / z = (x - y) / z := by
  change x * inv z - y * inv z = (x - y) * inv z
  rw [sub_mul]

theorem mul_div_assoc (x y z : RatQ) : x * (y / z) = (x * y) / z := by
  change x * (y * inv z) = (x * y) * inv z
  rw [mul_assoc]

theorem div_mul_eq_mul_div (x y z : RatQ) : (x / y) * z = (x * z) / y := by
  change (x * inv y) * z = (x * z) * inv y
  rw [mul_assoc, mul_comm (inv y) z, ← mul_assoc]

theorem inv_mul_rev {x y : RatQ} (hx : x ≠ 0) (hy : y ≠ 0) :
    inv (x * y) = inv y * inv x := by
  have hxy : x * y ≠ 0 := by
    intro h0
    have h1 : (inv y * inv x) * (x * y) = 1 := by
      calc (inv y * inv x) * (x * y) = inv y * ((inv x * x) * y) := by simp only [mul_assoc]
        _ = inv y * (1 * y) := by rw [inv_mul_cancel hx]
        _ = inv y * y := by rw [one_mul]
        _ = 1 := inv_mul_cancel hy
    rw [h0, mul_zero] at h1
    exact absurd h1 (by decide)
  calc inv (x * y) = 1 * inv (x * y) := (one_mul _).symm
    _ = ((inv y * inv x) * (x * y)) * inv (x * y) := by
        have h1 : (inv y * inv x) * (x * y) = 1 := by
          calc (inv y * inv x) * (x * y) = inv y * ((inv x * x) * y) := by simp only [mul_assoc]
            _ = inv y * (1 * y) := by rw [inv_mul_cancel hx]
            _ = inv y * y := by rw [one_mul]
            _ = 1 := inv_mul_cancel hy
        rw [h1]
    _ = (inv y * inv x) * ((x * y) * inv (x * y)) := mul_assoc _ _ _
    _ = (inv y * inv x) * 1 := by rw [mul_inv_cancel hxy]
    _ = inv y * inv x := mul_one _

theorem div_mul_div (a b c d : RatQ) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  change (a * inv b) * (c * inv d) = (a * c) * inv (b * d)
  rw [inv_mul_rev hb hd]
  calc (a * inv b) * (c * inv d) = a * ((inv b * c) * inv d) := by simp only [mul_assoc]
    _ = a * ((c * inv b) * inv d) := by rw [mul_comm (inv b) c]
    _ = (a * c) * (inv d * inv b) := by rw [mul_assoc, mul_assoc, mul_comm (inv b) (inv d)]

theorem inv_eq_of_mul_eq_one {x y : RatQ} (h : x * y = 1) : inv x = y := by
  have hx : x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h; exact absurd h (by decide)
  calc inv x = inv x * 1 := (mul_one _).symm
    _ = inv x * (x * y) := by rw [h]
    _ = (inv x * x) * y := (mul_assoc _ _ _).symm
    _ = 1 * y := by rw [inv_mul_cancel hx]
    _ = y := one_mul _

theorem inv_inv {x : RatQ} (hx : x ≠ 0) : inv (inv x) = x :=
  inv_eq_of_mul_eq_one (inv_mul_cancel hx)

theorem inv_div {x y : RatQ} (hx : x ≠ 0) (hy : y ≠ 0) : inv (x / y) = y / x := by
  apply inv_eq_of_mul_eq_one
  rw [div_mul_div x y y x hy hx, mul_comm y x]
  have hxy : x * y ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z => z * inv y) h0
    simp only [zero_mul] at h1
    rw [mul_assoc, mul_inv_cancel hy, mul_one] at h1
    exact hx h1
  exact div_self hxy

theorem one_div_eq_inv (x : RatQ) : (1 : RatQ) / x = inv x := one_mul (inv x)

theorem one_div_div {x y : RatQ} (hx : x ≠ 0) (hy : y ≠ 0) : (1 : RatQ) / (x / y) = y / x := by
  rw [one_div_eq_inv, inv_div hx hy]

theorem mul_ne_zero {x y : RatQ} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h0
  have h1 := congrArg (fun z => z * inv y) h0
  simp only [zero_mul] at h1
  rw [mul_assoc, mul_inv_cancel hy, mul_one] at h1
  exact hx h1

theorem inv_ne_zero {x : RatQ} (hx : x ≠ 0) : inv x ≠ 0 := by
  intro h0
  have h1 := mul_inv_cancel hx
  rw [h0, mul_zero] at h1
  exact absurd h1 (by decide)

theorem div_ne_zero {x y : RatQ} (hx : x ≠ 0) (hy : y ≠ 0) : x / y ≠ 0 :=
  mul_ne_zero hx (inv_ne_zero hy)

/-! ### Power & Embedding Laws -/

theorem pow_zero (x : RatQ) : x ^ 0 = 1 := rfl
theorem pow_succ (x : RatQ) (n : Nat) : x ^ (n + 1) = (x ^ n) * x := rfl
theorem pow_one (x : RatQ) : x ^ 1 = x := by rw [pow_succ, pow_zero, one_mul]

theorem pow_add (x : RatQ) (m n : Nat) : x ^ (m + n) = (x ^ m) * (x ^ n) := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

theorem mul_pow (x y : RatQ) (n : Nat) : (x * y) ^ n = (x ^ n) * (y ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    calc (x ^ k * y ^ k) * (x * y) = x ^ k * ((y ^ k * x) * y) := by simp only [mul_assoc]
      _ = x ^ k * ((x * y ^ k) * y) := by rw [mul_comm (y ^ k) x]
      _ = (x ^ k * x) * (y ^ k * y) := by simp only [mul_assoc]

theorem one_pow (n : Nat) : (1 : RatQ) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, one_mul]

theorem inv_pow {x : RatQ} (hx : x ≠ 0) (n : Nat) : (inv x) ^ n = inv (x ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact (inv_eq_of_mul_eq_one (one_mul 1)).symm
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    have hpow : x ^ k ≠ 0 := by
      clear ih
      induction k with
      | zero => rw [pow_zero]; exact (by decide : (1 : RatQ) ≠ 0)
      | succ j ihj => rw [pow_succ]; exact mul_ne_zero ihj hx
    rw [inv_mul_rev hpow hx, mul_comm]

theorem div_pow (x y : RatQ) (hy : y ≠ 0) (n : Nat) : (x / y) ^ n = (x ^ n) / (y ^ n) := by
  change (x * inv y) ^ n = (x ^ n) * inv (y ^ n)
  rw [mul_pow, inv_pow hy]

theorem ofNat_zero : ofNat 0 = 0 := rfl
theorem ofNat_one : ofNat 1 = 1 := rfl

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.ofNat PreRat.ofInt
  simp only [Int.ofNat_one, Int.mul_one, Nat.mul_one]
  omega

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt
  simp only [Int.ofNat_one, Int.mul_one, Nat.mul_one, Int.natCast_mul]

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.ofInt
  simp only [Int.ofNat_one, Int.mul_one, Nat.mul_one]

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.ofInt
  simp only [Int.ofNat_one, Int.mul_one, Nat.mul_one]

theorem ofInt_sub (a b : Int) : ofInt (a - b) = ofInt a - ofInt b := by
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.neg PreRat.ofInt
  simp only [Int.ofNat_one, Int.mul_one, Nat.mul_one]
  omega

theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := by
  apply sound
  unfold PreRat.eqv PreRat.neg PreRat.ofInt
  simp only [Int.ofNat_one, Int.mul_one]

theorem mk_eq_div (n : Int) (d : Nat) (hd : 0 < d) : mk n d hd = ofInt n / ofNat d := by
  have hd_pos : (0 : Int) < (d : Int) := by omega
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.inv PreRat.ofNat PreRat.ofInt
  dsimp only
  simp only [hd_pos, dite_true, Int.natCast_mul, Int.ofNat_one, Int.one_mul]
  have hdn : ((d : Int).toNat : Int) = (d : Int) := by omega
  rw [hdn, Int.mul_one]

/-! ### Linear Order Laws -/

theorem le_refl (x : RatQ) : x ≤ x := by
  induction x using Quot.ind with | _ a => exact Int.le_refl _

theorem le_antisymm {x y : RatQ} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  change PreRat.le a b at h1
  change PreRat.le b a at h2
  apply sound
  unfold PreRat.le at h1 h2
  unfold PreRat.eqv
  omega

theorem le_trans {x y z : RatQ} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  change PreRat.le a b at h1
  change PreRat.le b c at h2
  change PreRat.le a c
  unfold PreRat.le at *
  have ha := a.den_int_pos
  have hb := b.den_int_pos
  have hc := c.den_int_pos
  have m1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have m2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_right_comm]
  have hchain : (a.num * (c.den : Int)) * (b.den : Int) ≤ (c.num * (a.den : Int)) * (b.den : Int) := by
    have hL : a.num * (b.den : Int) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by
      rw [Int.mul_right_comm]
    have hR : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
      rw [Int.mul_right_comm]
    omega
  rcases Decidable.em (a.num * (c.den : Int) ≤ c.num * (a.den : Int)) with hres | hres
  · exact hres
  · have hlt : c.num * (a.den : Int) < a.num * (c.den : Int) := by omega
    have := Int.mul_lt_mul_of_pos_right hlt hb
    omega

theorem lt_iff_le_and_ne {x y : RatQ} : x < y ↔ x ≤ y ∧ x ≠ y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  change PreRat.lt a b ↔ PreRat.le a b ∧ Quot.mk PreRat.eqv a ≠ Quot.mk PreRat.eqv b
  rw [ne_eq, mk_eq_mk_iff]
  unfold PreRat.lt PreRat.le PreRat.eqv
  constructor
  · intro h
    exact ⟨Int.le_of_lt h, fun heq => by omega⟩
  · intro ⟨hle, hne⟩
    omega

theorem le_of_lt {x y : RatQ} (h : x < y) : x ≤ y := (lt_iff_le_and_ne.mp h).1
theorem ne_of_lt {x y : RatQ} (h : x < y) : x ≠ y := (lt_iff_le_and_ne.mp h).2
theorem ne_of_gt {x y : RatQ} (h : y < x) : x ≠ y := (ne_of_lt h).symm

theorem lt_of_lt_of_le {x y z : RatQ} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rw [lt_iff_le_and_ne]
  refine ⟨le_trans (le_of_lt h1) h2, ?_⟩
  intro heq
  subst heq
  exact (ne_of_lt h1) (le_antisymm (le_of_lt h1) h2)

theorem lt_of_le_of_lt {x y z : RatQ} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rw [lt_iff_le_and_ne]
  refine ⟨le_trans h1 (le_of_lt h2), ?_⟩
  intro heq
  subst heq
  exact (ne_of_lt h2) (le_antisymm (le_of_lt h2) h1)

theorem lt_trans {x y z : RatQ} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_lt_of_le h1 (le_of_lt h2)

instance : Trans (LE.le : RatQ → RatQ → Prop) (LE.le : RatQ → RatQ → Prop) (LE.le : RatQ → RatQ → Prop) :=
  ⟨le_trans⟩
instance : Trans (LE.le : RatQ → RatQ → Prop) (LT.lt : RatQ → RatQ → Prop) (LT.lt : RatQ → RatQ → Prop) :=
  ⟨lt_of_le_of_lt⟩
instance : Trans (LT.lt : RatQ → RatQ → Prop) (LE.le : RatQ → RatQ → Prop) (LT.lt : RatQ → RatQ → Prop) :=
  ⟨lt_of_lt_of_le⟩
instance : Trans (LT.lt : RatQ → RatQ → Prop) (LT.lt : RatQ → RatQ → Prop) (LT.lt : RatQ → RatQ → Prop) :=
  ⟨lt_trans⟩

theorem le_total (x y : RatQ) : x ≤ y ∨ y ≤ x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  change PreRat.le a b ∨ PreRat.le b a
  unfold PreRat.le
  omega

theorem not_lt_of_le {x y : RatQ} (h : x ≤ y) : ¬ y < x := by
  intro hlt
  exact ne_of_lt (lt_of_lt_of_le hlt h) rfl

theorem not_le_of_lt {x y : RatQ} (h : x < y) : ¬ y ≤ x := by
  intro hle
  exact not_lt_of_le hle h

theorem lt_or_ge (x y : RatQ) : x < y ∨ y ≤ x := by
  rcases Decidable.em (y ≤ x) with h | h
  · exact Or.inr h
  · left
    rcases le_total x y with hxy | hyx
    · exact lt_iff_le_and_ne.mpr ⟨hxy, fun heq => h (by rw [heq]; exact le_refl _)⟩
    · exact absurd hyx h

theorem le_or_gt (x y : RatQ) : x ≤ y ∨ y < x := by
  rcases lt_or_ge y x with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem le_of_not_gt {x y : RatQ} (h : ¬ y < x) : x ≤ y := by
  rcases le_or_gt x y with hle | hgt
  · exact hle
  · exact absurd hgt h

theorem add_le_add_left {x y : RatQ} (h : x ≤ y) (z : RatQ) : z + x ≤ z + y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  change PreRat.le a b at h
  change PreRat.le (PreRat.add c a) (PreRat.add c b)
  unfold PreRat.le PreRat.add at *
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int)) =
            c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h2 : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) =
            (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h3 : b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) =
            (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hc2 : (0 : Int) ≤ (c.den : Int) * (c.den : Int) :=
    Int.le_of_lt (Int.mul_pos c.den_int_pos c.den_int_pos)
  have hm := Int.mul_le_mul_of_nonneg_right h hc2
  omega

theorem add_le_add_right {x y : RatQ} (h : x ≤ y) (z : RatQ) : x + z ≤ y + z := by
  rw [add_comm x z, add_comm y z]
  exact add_le_add_left h z

theorem add_le_add {a b c d : RatQ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_left {x y : RatQ} (h : x < y) (z : RatQ) : z + x < z + y := by
  rw [lt_iff_le_and_ne]
  refine ⟨add_le_add_left (le_of_lt h) z, ?_⟩
  intro heq
  have h2 := congrArg (fun t => (-z) + t) heq
  simp only [← add_assoc, neg_add_cancel, zero_add] at h2
  exact ne_of_lt h h2

theorem add_lt_add_right {x y : RatQ} (h : x < y) (z : RatQ) : x + z < y + z := by
  rw [add_comm x z, add_comm y z]
  exact add_lt_add_left h z

theorem add_lt_add {a b c d : RatQ} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem neg_le_neg {x y : RatQ} (h : x ≤ y) : -y ≤ -x := by
  have h1 := add_le_add_right (add_le_add_left h (-x)) (-y)
  rw [neg_add_cancel, zero_add, add_comm (-x) y, add_assoc y (-x) (-y),
      add_comm (-x) (-y), ← add_assoc y (-y) (-x), add_neg_cancel, zero_add] at h1
  exact h1

theorem neg_lt_neg {x y : RatQ} (h : x < y) : -y < -x := by
  have h1 := add_lt_add_right (add_lt_add_left h (-x)) (-y)
  rw [neg_add_cancel, zero_add, add_comm (-x) y, add_assoc y (-x) (-y),
      add_comm (-x) (-y), ← add_assoc y (-y) (-x), add_neg_cancel, zero_add] at h1
  exact h1

theorem sub_le_sub {a b c d : RatQ} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d :=
  add_le_add h1 (neg_le_neg h2)

theorem sub_nonneg_iff {x y : RatQ} : 0 ≤ y - x ↔ x ≤ y := by
  constructor
  · intro h
    have := add_le_add_right h x
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
    exact this
  · intro h
    have := add_le_add_right h (-x)
    rwa [add_neg_cancel] at this

theorem sub_pos_iff {x y : RatQ} : 0 < y - x ↔ x < y := by
  constructor
  · intro h
    have := add_lt_add_right h x
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
    exact this
  · intro h
    have := add_lt_add_right h (-x)
    rwa [add_neg_cancel] at this

theorem mul_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  change PreRat.le PreRat.zero a at hx
  change PreRat.le PreRat.zero b at hy
  change PreRat.le PreRat.zero (PreRat.mul a b)
  unfold PreRat.le PreRat.zero PreRat.ofInt PreRat.mul at *
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at *
  exact Int.mul_nonneg hx hy

theorem mul_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  change PreRat.lt PreRat.zero a at hx
  change PreRat.lt PreRat.zero b at hy
  change PreRat.lt PreRat.zero (PreRat.mul a b)
  unfold PreRat.lt PreRat.zero PreRat.ofInt PreRat.mul at *
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at *
  exact Int.mul_pos hx hy

theorem mul_le_mul_of_nonneg_left {x y z : RatQ} (h : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y := by
  rw [← sub_nonneg_iff, ← mul_sub]
  exact mul_nonneg hz (sub_nonneg_iff.mpr h)

theorem mul_le_mul_of_nonneg_right {x y z : RatQ} (h : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  rw [mul_comm x z, mul_comm y z]
  exact mul_le_mul_of_nonneg_left h hz

theorem mul_le_mul_of_nonpos_right {x y z : RatQ} (h : x ≤ y) (hz : z ≤ 0) : y * z ≤ x * z := by
  have hnz : 0 ≤ -z := by
    have := neg_le_neg hz
    rwa [neg_zero] at this
  have h1 := mul_le_mul_of_nonneg_right h hnz
  rw [mul_neg, mul_neg] at h1
  have h2 := neg_le_neg h1
  rwa [neg_neg, neg_neg] at h2

theorem mul_lt_mul_of_pos_left {x y z : RatQ} (h : x < y) (hz : 0 < z) : z * x < z * y := by
  rw [← sub_pos_iff, ← mul_sub]
  exact mul_pos hz (sub_pos_iff.mpr h)

theorem mul_lt_mul_of_pos_right {x y z : RatQ} (h : x < y) (hz : 0 < z) : x * z < y * z := by
  rw [mul_comm x z, mul_comm y z]
  exact mul_lt_mul_of_pos_left h hz

theorem inv_pos {x : RatQ} (hx : 0 < x) : 0 < inv x := by
  induction x using Quot.ind with | _ a =>
  change PreRat.lt PreRat.zero a at hx
  change PreRat.lt PreRat.zero (PreRat.inv a)
  unfold PreRat.lt PreRat.zero PreRat.ofInt at hx
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at hx
  unfold PreRat.inv
  simp only [hx, dite_true, PreRat.lt, PreRat.zero, PreRat.ofInt,
    Int.zero_mul, Int.ofNat_one, Int.mul_one]
  exact a.den_int_pos

theorem div_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x / y :=
  mul_pos hx (inv_pos hy)

theorem div_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x / y :=
  mul_nonneg hx (le_of_lt (inv_pos hy))

theorem pow_nonneg {x : RatQ} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact le_of_lt (by decide : (0 : RatQ) < 1)
  | succ k ih => rw [pow_succ]; exact mul_nonneg ih hx

theorem pow_pos {x : RatQ} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact (by decide : (0 : RatQ) < 1)
  | succ k ih => rw [pow_succ]; exact mul_pos ih hx

theorem pow_le_pow {x y : RatQ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have hy : 0 ≤ y := le_trans hx hxy
    exact le_trans (mul_le_mul_of_nonneg_right ih hx) (mul_le_mul_of_nonneg_left hxy (pow_nonneg hy k))

theorem sq_nonneg (x : RatQ) : 0 ≤ x * x := by
  rcases le_total 0 x with h | h
  · exact mul_nonneg h h
  · have hneg : 0 ≤ -x := by
      have := neg_le_neg h; rwa [neg_zero] at this
    have hsq : (-x) * (-x) = x * x := by rw [neg_mul, mul_neg, neg_neg]
    rw [← hsq]
    exact mul_nonneg hneg hneg

theorem sq_pos {x : RatQ} (hx : x ≠ 0) : 0 < x * x := by
  rcases le_total 0 x with h | h
  · have hp : 0 < x := lt_iff_le_and_ne.mpr ⟨h, hx.symm⟩
    exact mul_pos hp hp
  · have hlt : x < 0 := lt_iff_le_and_ne.mpr ⟨h, hx⟩
    have hneg : 0 < -x := by
      have := neg_lt_neg hlt; rwa [neg_zero] at this
    have hsq : (-x) * (-x) = x * x := by rw [neg_mul, mul_neg, neg_neg]
    rw [← hsq]
    exact mul_pos hneg hneg

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  change PreRat.le (PreRat.ofNat m) (PreRat.ofNat n)
  unfold PreRat.le PreRat.ofNat PreRat.ofInt
  simp only [Int.ofNat_one, Int.mul_one]
  omega

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : ofNat m < ofNat n := by
  change PreRat.lt (PreRat.ofNat m) (PreRat.ofNat n)
  unfold PreRat.lt PreRat.ofNat PreRat.ofInt
  simp only [Int.ofNat_one, Int.mul_one]
  omega

theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : RatQ) < ofNat n :=
  ofNat_lt_ofNat h

theorem le_div_iff {x y z : RatQ} (hz : 0 < z) : x ≤ y / z ↔ x * z ≤ y := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hz)
    rwa [div_mul_cancel (ne_of_gt hz)] at this
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hz))
    change (x * z) * inv z ≤ y / z at this
    rwa [mul_assoc, mul_inv_cancel (ne_of_gt hz), mul_one] at this

theorem div_le_iff {x y z : RatQ} (hz : 0 < z) : x / z ≤ y ↔ x ≤ y * z := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hz)
    rwa [div_mul_cancel (ne_of_gt hz)] at this
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hz))
    change x / z ≤ (y * z) * inv z at this
    rwa [mul_assoc, mul_inv_cancel (ne_of_gt hz), mul_one] at this

theorem div_lt_iff {x y z : RatQ} (hz : 0 < z) : x / z < y ↔ x < y * z := by
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h hz
    rwa [div_mul_cancel (ne_of_gt hz)] at this
  · intro h
    have := mul_lt_mul_of_pos_right h (inv_pos hz)
    change x / z < (y * z) * inv z at this
    rwa [mul_assoc, mul_inv_cancel (ne_of_gt hz), mul_one] at this

theorem lt_div_iff {x y z : RatQ} (hz : 0 < z) : x < y / z ↔ x * z < y := by
  constructor
  · intro h
    have := mul_lt_mul_of_pos_right h hz
    rwa [div_mul_cancel (ne_of_gt hz)] at this
  · intro h
    have := mul_lt_mul_of_pos_right h (inv_pos hz)
    change (x * z) * inv z < y / z at this
    rwa [mul_assoc, mul_inv_cancel (ne_of_gt hz), mul_one] at this

theorem inv_le_inv {x y : RatQ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y) : inv y ≤ inv x := by
  have h1 : (1 : RatQ) / y ≤ (1 : RatQ) / x := by
    rw [div_le_iff hy]
    have h2 : (1 : RatQ) * x ≤ y := by rw [one_mul]; exact h
    have h3 : (1 : RatQ) ≤ y / x := (le_div_iff hx).mpr h2
    rwa [div_mul_eq_mul_div, one_mul]
  change (1 : RatQ) * inv y ≤ (1 : RatQ) * inv x at h1
  rwa [one_mul, one_mul] at h1

theorem inv_lt_inv {x y : RatQ} (hx : 0 < x) (hy : 0 < y) (h : x < y) : inv y < inv x := by
  have h1 : (1 : RatQ) / y < (1 : RatQ) / x := by
    rw [div_lt_iff hy]
    have h2 : (1 : RatQ) * x < y := by rw [one_mul]; exact h
    have h3 : (1 : RatQ) < y / x := (lt_div_iff hx).mpr h2
    rwa [div_mul_eq_mul_div, one_mul]
  change (1 : RatQ) * inv y < (1 : RatQ) * inv x at h1
  rwa [one_mul, one_mul] at h1

theorem div_le_div_of_nonneg_right {a b c : RatQ} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))

theorem div_le_div_of_nonneg_left {a b c : RatQ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (h : b ≤ c) : a / c ≤ a / b :=
  mul_le_mul_of_nonneg_left (inv_le_inv hb hc h) ha

/-! ### Absolute Value, Min/Max & Interval-Endpoint Helpers -/

theorem abs_nonneg (x : RatQ) : 0 ≤ abs x := by
  induction x using Quot.ind with | _ a =>
  change PreRat.le PreRat.zero (PreRat.abs a)
  unfold PreRat.le PreRat.zero PreRat.ofInt PreRat.abs
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one]
  omega

theorem abs_of_nonneg {x : RatQ} (hx : 0 ≤ x) : abs x = x := by
  induction x using Quot.ind with | _ a =>
  change PreRat.le PreRat.zero a at hx
  unfold PreRat.le PreRat.zero PreRat.ofInt at hx
  simp only [Int.zero_mul, Int.ofNat_one, Int.mul_one] at hx
  apply sound
  unfold PreRat.eqv PreRat.abs
  have : (a.num.natAbs : Int) = a.num := by omega
  simp [this]

theorem abs_neg (x : RatQ) : abs (-x) = abs x := by
  induction x using Quot.ind with | _ a =>
  apply sound
  unfold PreRat.eqv PreRat.abs PreRat.neg
  simp [Int.natAbs_neg]

theorem abs_of_nonpos {x : RatQ} (hx : x ≤ 0) : abs x = -x := by
  have hnx : 0 ≤ -x := by have := neg_le_neg hx; rwa [neg_zero] at this
  rw [← abs_neg, abs_of_nonneg hnx]

theorem abs_zero : abs 0 = 0 := abs_of_nonneg (le_refl 0)

theorem abs_sub_comm (x y : RatQ) : abs (x - y) = abs (y - x) := by
  rw [← neg_sub y x, abs_neg]

theorem le_abs_self (x : RatQ) : x ≤ abs x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact le_refl x
  · exact le_trans h (abs_nonneg x)

theorem neg_le_abs_self (x : RatQ) : -x ≤ abs x := by
  rw [← abs_neg]
  exact le_abs_self (-x)

theorem abs_le_iff {x y : RatQ} : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    constructor
    · have h1 := neg_le_neg (le_trans (neg_le_abs_self x) h)
      rwa [neg_neg] at h1
    · exact le_trans (le_abs_self x) h
  · intro ⟨hlo, hhi⟩
    rcases le_total 0 x with h | h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      have h1 := neg_le_neg hlo
      rwa [neg_neg] at h1

theorem abs_add_le (x y : RatQ) : abs (x + y) ≤ abs x + abs y := by
  rw [abs_le_iff]
  constructor
  · rw [neg_add]
    have hx : -abs x ≤ x := by have := neg_le_neg (neg_le_abs_self x); rwa [neg_neg] at this
    have hy : -abs y ≤ y := by have := neg_le_neg (neg_le_abs_self y); rwa [neg_neg] at this
    exact add_le_add hx hy
  · exact add_le_add (le_abs_self x) (le_abs_self y)

theorem abs_sub_le (x y z : RatQ) : abs (x - z) ≤ abs (x - y) + abs (y - z) := by
  have h : x - z = (x - y) + (y - z) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-y) y,
        neg_add_cancel, zero_add]
  rw [h]
  exact abs_add_le (x - y) (y - z)

theorem abs_mul (x y : RatQ) : abs (x * y) = abs x * abs y := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply sound
  unfold PreRat.eqv PreRat.abs PreRat.mul
  simp only [Int.natAbs_mul, Int.natCast_mul]

theorem abs_sub_of_le {x y : RatQ} (h : x ≤ y) : abs (y - x) = y - x :=
  abs_of_nonneg (sub_nonneg_iff.mpr h)

theorem min_le_left (a b : RatQ) : min a b ≤ a := by
  unfold min
  split
  · exact le_refl a
  · next h =>
    rcases le_total a b with hab | hba
    · exact absurd hab h
    · exact hba

theorem min_le_right (a b : RatQ) : min a b ≤ b := by
  unfold min
  split
  · next h => exact h
  · exact le_refl b

theorem le_min {c a b : RatQ} (ha : c ≤ a) (hb : c ≤ b) : c ≤ min a b := by
  unfold min
  split
  · exact ha
  · exact hb

theorem le_max_left (a b : RatQ) : a ≤ max a b := by
  unfold max
  split
  · next h => exact h
  · exact le_refl a

theorem le_max_right (a b : RatQ) : b ≤ max a b := by
  unfold max
  split
  · exact le_refl b
  · next h =>
    rcases le_total a b with hab | hba
    · exact absurd hab h
    · exact hba

theorem max_le {a b c : RatQ} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  unfold max
  split
  · exact hb
  · exact ha

theorem min_le_max (a b : RatQ) : min a b ≤ max a b :=
  le_trans (min_le_left a b) (le_max_left a b)

theorem mul_between_endpoints {a x b : RatQ} (hax : a ≤ x) (hxb : x ≤ b) (z : RatQ) :
    min (a * z) (b * z) ≤ x * z ∧ x * z ≤ max (a * z) (b * z) := by
  rcases le_total 0 z with hz | hz
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hax hz),
           le_trans (mul_le_mul_of_nonneg_right hxb hz) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hxb hz),
           le_trans (mul_le_mul_of_nonpos_right hax hz) (le_max_left _ _)⟩

/-! ### Constructive invNat, Ceil, Archimedean & Bernoulli Inequalities -/

theorem invNat_pos {n : Nat} (hn : 0 < n) : 0 < invNat n :=
  inv_pos (ofNat_pos hn)

theorem invNat_nonneg {n : Nat} (hn : 0 < n) : 0 ≤ invNat n :=
  le_of_lt (invNat_pos hn)

theorem invNat_le_invNat {m n : Nat} (hm : 0 < m) (hmn : m ≤ n) : invNat n ≤ invNat m :=
  inv_le_inv (ofNat_pos hm) (ofNat_pos (Nat.lt_of_lt_of_le hm hmn)) (ofNat_le_ofNat hmn)

theorem invNat_double (n : Nat) (hn : 0 < n) :
    invNat (2 * n) + invNat (2 * n) = invNat n := by
  unfold invNat
  have h2 : ofNat (2 * n) = ofNat 2 * ofNat n := ofNat_mul 2 n
  have hn_ne : ofNat n ≠ 0 := ne_of_gt (ofNat_pos hn)
  have h2_ne : (ofNat 2 : RatQ) ≠ 0 := by decide
  rw [h2, inv_mul_rev h2_ne hn_ne]
  have hadd : inv (ofNat n) * inv (ofNat 2) + inv (ofNat n) * inv (ofNat 2) =
      inv (ofNat n) * (inv (ofNat 2) + inv (ofNat 2)) := (mul_add _ _ _).symm
  rw [hadd]
  have hhalf : inv (ofNat 2) + inv (ofNat 2) = 1 := by decide
  rw [hhalf, mul_one]

theorem mul_invNat_mul {c k : Nat} (hc : 0 < c) (hk : 0 < k) :
    ofNat c * invNat (c * k) = invNat k := by
  unfold invNat
  have hc_ne : ofNat c ≠ 0 := ne_of_gt (ofNat_pos hc)
  have hk_ne : ofNat k ≠ 0 := ne_of_gt (ofNat_pos hk)
  rw [ofNat_mul, inv_mul_rev hc_ne hk_ne, mul_comm (inv (ofNat k)) (inv (ofNat c)),
      ← mul_assoc, mul_inv_cancel hc_ne, one_mul]

theorem ceilNat_ge (x : RatQ) : x ≤ ofNat (ceilNat x) := by
  induction x using Quot.ind with | _ a =>
  change PreRat.le a (PreRat.ofNat (PreRat.ceilNat a))
  unfold PreRat.le PreRat.ofNat PreRat.ofInt PreRat.ceilNat
  simp only [Int.ofNat_one, Int.mul_one]
  rcases Decidable.em (0 < a.num) with hp | hp
  · simp only [hp, ↓reduceIte]
    have ha : (a.num.toNat : Int) = a.num := by omega
    have hsp := PreRat.nat_ceil_spec (p := a.num.toNat) (q := a.den) (by omega) a.den_pos
    have hle : (a.num.toNat : Int) ≤ (((a.num.toNat + a.den - 1) / a.den * a.den : Nat) : Int) :=
      Int.ofNat_le.mpr hsp.2
    rw [ha, Int.natCast_mul] at hle
    exact hle
  · simp only [hp, ↓reduceIte, Int.ofNat_zero, Int.zero_mul]
    omega

theorem archimedean_nat (x : RatQ) : ∃ N : Nat, x < ofNat N := by
  refine ⟨ceilNat x + 1, ?_⟩
  exact lt_of_le_of_lt (ceilNat_ge x) (ofNat_lt_ofNat (Nat.lt_succ_self _))

theorem invNat_le_of_pos {eps : RatQ} (heps : 0 < eps) :
    invNat (ceilNat (inv eps) + 1) ≤ eps := by
  have h1 : inv eps ≤ ofNat (ceilNat (inv eps)) := ceilNat_ge (inv eps)
  have h2 : inv eps ≤ ofNat (ceilNat (inv eps) + 1) :=
    le_trans h1 (ofNat_le_ofNat (Nat.le_succ _))
  have h3 := inv_le_inv (inv_pos heps) (ofNat_pos (Nat.succ_pos _)) h2
  rwa [inv_inv (ne_of_gt heps)] at h3

theorem invNat_lt_of_pos {eps : RatQ} (heps : 0 < eps) :
    invNat (ceilNat (inv eps) + 1) < eps := by
  have h1 : inv eps < ofNat (ceilNat (inv eps) + 1) :=
    lt_of_le_of_lt (ceilNat_ge (inv eps)) (ofNat_lt_ofNat (Nat.lt_succ_self _))
  have h2 := inv_lt_inv (inv_pos heps) (ofNat_pos (Nat.succ_pos _)) h1
  rwa [inv_inv (ne_of_gt heps)] at h2

/-- Constructive Bishop epsilon-squeeze: if a <= b + c / (m + 1) for all m, then a <= b. -/
theorem le_of_forall_add_invNat {a b c : RatQ} (hc : 0 ≤ c)
    (h : ∀ m : Nat, a ≤ b + c * invNat (m + 1)) : a ≤ b := by
  apply le_of_not_gt
  intro hba
  have hdiff : 0 < a - b := sub_pos_iff.mpr hba
  rcases le_or_gt c 0 with hc0 | hcpos
  · have hceq : c = 0 := le_antisymm hc0 hc
    have h0 := h 0
    rw [hceq, zero_mul, add_zero] at h0
    exact not_lt_of_le h0 hba
  · let m := ceilNat (c / (a - b))
    have hcm : c / (a - b) < ofNat (m + 1) :=
      lt_of_le_of_lt (ceilNat_ge _) (ofNat_lt_ofNat (Nat.lt_succ_self m))
    have hlt : c < (a - b) * ofNat (m + 1) := by
      have h := (div_lt_iff hdiff).mp hcm
      rwa [mul_comm] at h
    have hmpos : (0 : RatQ) < ofNat (m + 1) := ofNat_pos (Nat.succ_pos m)
    have hdiv : c * invNat (m + 1) < a - b := by
      change c / ofNat (m + 1) < a - b
      exact (div_lt_iff hmpos).mpr hlt
    have hm_le := h m
    have hbad : a < a := by
      calc a ≤ b + c * invNat (m + 1) := hm_le
        _ < b + (a - b) := add_lt_add_left hdiv b
        _ = a := by rw [add_comm, sub_add_cancel]
    exact ne_of_lt hbad rfl

/-- Constructive Bernoulli's inequality: for x >= 0 and all n, 1 + n * x <= (1 + x)^n. -/
theorem bernoulli_ineq {x : RatQ} (hx : 0 ≤ x) (n : Nat) :
    1 + ofNat n * x ≤ (1 + x) ^ n := by
  induction n with
  | zero =>
    rw [ofNat_zero, zero_mul, add_zero, pow_zero]
    exact le_refl 1
  | succ k ih =>
    rw [pow_succ]
    have h1x : 0 ≤ 1 + x := le_trans (le_of_lt (by decide : (0 : RatQ) < 1))
      (by have := add_le_add_left hx 1; rwa [add_zero] at this)
    have hstep : (1 + ofNat k * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hexp : (1 + ofNat k * x) * (1 + x) =
        (1 + ofNat (k + 1) * x) + ofNat k * (x * x) := by
      rw [mul_add, mul_one, add_mul, one_mul, ofNat_add, ofNat_one, add_mul, one_mul]
      rw [mul_assoc (ofNat k) x x, ← add_assoc (1 + ofNat k * x) x (ofNat k * (x * x))]
      rw [add_assoc 1 (ofNat k * x) x]
    have hsq : 0 ≤ ofNat k * (x * x) :=
      mul_nonneg (ofNat_le_ofNat (Nat.zero_le k)) (sq_nonneg x)
    have hbase : 1 + ofNat (k + 1) * x ≤ (1 + ofNat k * x) * (1 + x) := by
      rw [hexp]
      have := add_le_add_left hsq (1 + ofNat (k + 1) * x)
      rwa [add_zero] at this
    exact le_trans hbase hstep

/-! ### Finite Summation over RatQ -/

def sumNat : Nat → (Nat → RatQ) → RatQ
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

theorem sumNat_zero (f : Nat → RatQ) : sumNat 0 f = 0 := rfl
theorem sumNat_succ (n : Nat) (f : Nat → RatQ) : sumNat (n + 1) f = sumNat n f + f n := rfl

theorem sumNat_congr {n : Nat} {f g : Nat → RatQ} (h : ∀ k, k < n → f k = g k) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem sumNat_add (n : Nat) (f g : Nat → RatQ) :
    sumNat n (fun k => f k + g k) = sumNat n f + sumNat n g := by
  induction n with
  | zero => exact (add_zero 0).symm
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ, sumNat_succ, ih]
    rw [add_assoc, ← add_assoc (sumNat k g), add_comm (sumNat k g) (f k),
        add_assoc (f k), ← add_assoc]

theorem sumNat_mul_left (n : Nat) (c : RatQ) (f : Nat → RatQ) :
    sumNat n (fun k => c * f k) = c * sumNat n f := by
  induction n with
  | zero => exact (mul_zero c).symm
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ, ih, mul_add]

theorem sumNat_mul_right (n : Nat) (f : Nat → RatQ) (c : RatQ) :
    sumNat n (fun k => f k * c) = sumNat n f * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ, ih, add_mul]

theorem sumNat_nonneg {n : Nat} {f : Nat → RatQ} (h : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ sumNat n f := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    rw [sumNat_succ]
    have h1 := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have h2 := h k (Nat.lt_succ_self k)
    have := add_le_add h1 h2
    rwa [zero_add] at this

theorem sumNat_le_sumNat {n : Nat} {f g : Nat → RatQ} (h : ∀ k, k < n → f k ≤ g k) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    rw [sumNat_succ, sumNat_succ]
    exact add_le_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k))

theorem sumNat_const (n : Nat) (c : RatQ) : sumNat n (fun _ => c) = ofNat n * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ k ih =>
    rw [sumNat_succ, ih, ofNat_add, add_mul, ofNat_one, one_mul]

theorem sumNat_split (m n : Nat) (f : Nat → RatQ) :
    sumNat (m + n) f = sumNat m f + sumNat n (fun k => f (m + k)) := by
  induction n with
  | zero => simp [sumNat_zero, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, sumNat_succ, sumNat_succ, ih, add_assoc]

end RatQ

end ContinuumCore
