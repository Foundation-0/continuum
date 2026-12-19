/-
SPDX-License-Identifier: Apache-2.0
PhysicsPack/RatQ.lean

Self-contained pure-Init constructive ordered field of rationals (`RatQ`)
plus finite-index sum/product algebra (`finSum`, `finProd`) for the
Pure-Init Lean 4.36.0 Physics Theorem Pack.

Axioms used: propext and Quot.sound only (zero Classical.choice, zero sorryAx,
zero Mathlib, zero native_decide).
-/

namespace PhysicsPack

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

theorem add_resp {a₁ a₂ b₁ b₂ : PreRat} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (add a₁ b₁) (add a₂ b₂) := by
  unfold eqv add at *
  simp only [Int.natCast_mul]
  have h1 : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by ac_rfl
      _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
      _ = a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl
  have h2 : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by ac_rfl
      _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
      _ = b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl
  rw [Int.add_mul, Int.add_mul, h1, h2]

theorem neg_resp {a₁ a₂ : PreRat} (ha : eqv a₁ a₂) : eqv (neg a₁) (neg a₂) := by
  unfold eqv neg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem mul_resp {a₁ a₂ b₁ b₂ : PreRat} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (mul a₁ b₁) (mul a₂ b₂) := by
  unfold eqv mul at *
  simp only [Int.natCast_mul]
  calc a₁.num * b₁.num * ((a₂.den : Int) * (b₂.den : Int))
      = (a₁.num * (a₂.den : Int)) * (b₁.num * (b₂.den : Int)) := by ac_rfl
    _ = (a₂.num * (a₁.den : Int)) * (b₂.num * (b₁.den : Int)) := by rw [ha, hb]
    _ = a₂.num * b₂.num * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl

private theorem int_natAbs_mul_pos {x y : Int} (hy : 0 < y) :
    ((x * y).natAbs : Int) = (x.natAbs : Int) * y := by
  rw [Int.natAbs_mul, Int.natCast_mul]
  have hy' : (y.natAbs : Int) = y := by omega
  rw [hy']

theorem abs_resp {a₁ a₂ : PreRat} (ha : eqv a₁ a₂) : eqv (abs a₁) (abs a₂) := by
  unfold eqv abs at *
  have h1 : ((a₁.num * (a₂.den : Int)).natAbs : Int) = ((a₂.num * (a₁.den : Int)).natAbs : Int) := by
    rw [ha]
  rw [int_natAbs_mul_pos a₂.den_int_pos, int_natAbs_mul_pos a₁.den_int_pos] at h1
  exact h1

theorem inv_resp {a₁ a₂ : PreRat} (ha : eqv a₁ a₂) : eqv (inv a₁) (inv a₂) := by
  unfold eqv at ha
  by_cases h1 : a₁.num = 0
  · have h2 : a₂.num = 0 := by
      rw [h1, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha.symm with h2 | hd1
      · exact h2
      · exact absurd hd1 a₁.den_int_ne_zero
    simp only [inv, h1, h2, ↓reduceDIte]
    exact eqv_refl zero
  · have h2 : a₂.num ≠ 0 := by
      intro h2z
      rw [h2z, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha with h1z | hd2
      · exact h1 h1z
      · exact a₂.den_int_ne_zero hd2
    have hpos_iff : a₁.num > 0 ↔ a₂.num > 0 := by
      have hd1 := a₁.den_int_pos
      have hd2 := a₂.den_int_pos
      constructor
      · intro hp1
        have hmul : 0 < a₁.num * (a₂.den : Int) := Int.mul_pos hp1 hd2
        rw [ha] at hmul
        by_cases hp2 : a₂.num > 0
        · exact hp2
        · have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : a₂.num ≤ 0) (by omega : (0 : Int) ≤ a₁.den)
          omega
      · intro hp2
        have hmul : 0 < a₂.num * (a₁.den : Int) := Int.mul_pos hp2 hd1
        rw [← ha] at hmul
        by_cases hp1 : a₁.num > 0
        · exact hp1
        · have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : a₁.num ≤ 0) (by omega : (0 : Int) ≤ a₂.den)
          omega
    by_cases hp1 : a₁.num > 0
    · have hp2 : a₂.num > 0 := hpos_iff.mp hp1
      simp only [inv, h1, h2, hp1, hp2, ↓reduceDIte, ↓reduceIte, eqv]
      have ha1 : (a₁.num.natAbs : Int) = a₁.num := by omega
      have ha2 : (a₂.num.natAbs : Int) = a₂.num := by omega
      rw [ha1, ha2, Int.mul_comm (a₁.den : Int) a₂.num, Int.mul_comm (a₂.den : Int) a₁.num]
      exact ha.symm
    · have hp2 : ¬ (a₂.num > 0) := fun h => hp1 (hpos_iff.mpr h)
      simp only [inv, h1, h2, hp1, hp2, ↓reduceDIte, ↓reduceIte, eqv]
      have ha1 : (a₁.num.natAbs : Int) = -a₁.num := by omega
      have ha2 : (a₂.num.natAbs : Int) = -a₂.num := by omega
      rw [ha1, ha2, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.mul_comm (a₁.den : Int) a₂.num, Int.mul_comm (a₂.den : Int) a₁.num]
      exact ha.symm

theorem le_resp_imp {a₁ a₂ b₁ b₂ : PreRat} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂)
    (hle : le a₁ b₁) : le a₂ b₂ := by
  unfold eqv le at *
  have hd : 0 < (a₁.den : Int) * (b₁.den : Int) := Int.mul_pos a₁.den_int_pos b₁.den_int_pos
  apply int_le_of_mul_pos_right hd
  have h1 : a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) =
      (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
    calc a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int))
        = (a₂.num * (a₁.den : Int)) * ((b₂.den : Int) * (b₁.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (b₂.den : Int), ← Int.mul_assoc]
      _ = (a₁.num * (a₂.den : Int)) * ((b₂.den : Int) * (b₁.den : Int)) := by rw [ha]
      _ = (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (b₂.den : Int) (b₁.den : Int),
                Int.mul_left_comm (a₂.den : Int), ← Int.mul_assoc]
  have h2 : b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) =
      (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
    calc b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int))
        = (b₂.num * (b₁.den : Int)) * ((a₂.den : Int) * (a₁.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a₁.den : Int) (b₁.den : Int),
                Int.mul_left_comm (a₂.den : Int), ← Int.mul_assoc]
      _ = (b₁.num * (b₂.den : Int)) * ((a₂.den : Int) * (a₁.den : Int)) := by rw [hb]
      _ = (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a₂.den : Int) (a₁.den : Int),
                Int.mul_left_comm (b₂.den : Int), ← Int.mul_assoc,
                Int.mul_comm (b₂.den : Int) (a₂.den : Int)]
  rw [h1, h2]
  have hd2 : (0 : Int) ≤ (a₂.den : Int) * (b₂.den : Int) :=
    Int.le_of_lt (Int.mul_pos a₂.den_int_pos b₂.den_int_pos)
  exact Int.mul_le_mul_of_nonneg_right hle hd2

theorem lt_resp_imp {a₁ a₂ b₁ b₂ : PreRat} (ha : eqv a₁ a₂) (hb : eqv b₁ b₂)
    (hlt : lt a₁ b₁) : lt a₂ b₂ := by
  unfold eqv lt at *
  have hd : 0 < (a₁.den : Int) * (b₁.den : Int) := Int.mul_pos a₁.den_int_pos b₁.den_int_pos
  apply int_lt_of_mul_pos_right hd
  have h1 : a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) =
      (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
    calc a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int))
        = (a₂.num * (a₁.den : Int)) * ((b₂.den : Int) * (b₁.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (b₂.den : Int), ← Int.mul_assoc]
      _ = (a₁.num * (a₂.den : Int)) * ((b₂.den : Int) * (b₁.den : Int)) := by rw [ha]
      _ = (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (b₂.den : Int) (b₁.den : Int),
                Int.mul_left_comm (a₂.den : Int), ← Int.mul_assoc]
  have h2 : b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) =
      (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
    calc b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int))
        = (b₂.num * (b₁.den : Int)) * ((a₂.den : Int) * (a₁.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a₁.den : Int) (b₁.den : Int),
                Int.mul_left_comm (a₂.den : Int), ← Int.mul_assoc]
      _ = (b₁.num * (b₂.den : Int)) * ((a₂.den : Int) * (a₁.den : Int)) := by rw [hb]
      _ = (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a₂.den : Int) (a₁.den : Int),
                Int.mul_left_comm (b₂.den : Int), ← Int.mul_assoc,
                Int.mul_comm (b₂.den : Int) (a₂.den : Int)]
  rw [h1, h2]
  have hd2 : 0 < (a₂.den : Int) * (b₂.den : Int) := Int.mul_pos a₂.den_int_pos b₂.den_int_pos
  exact Int.mul_lt_mul_of_pos_right hlt hd2

end PreRat

/-- Constructive rational numbers as a quotient of `PreRat` by cross-multiplication equivalence. -/
def RatQ : Type := Quot PreRat.eqv

namespace RatQ

def mk (a : PreRat) : RatQ := Quot.mk PreRat.eqv a
def ofInt (n : Int) : RatQ := mk (PreRat.ofInt n)
def ofNat (n : Nat) : RatQ := mk (PreRat.ofNat n)
def mkFrac (num : Int) (den : Nat) (h : 0 < den) : RatQ := mk ⟨num, den, h⟩
def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1

theorem sound {a b : PreRat} (h : PreRat.eqv a b) : mk a = mk b :=
  Quot.sound h

private theorem eqv_of_mk_eq {a b : PreRat} (h : mk a = mk b) : PreRat.eqv a b := by
  let P : RatQ → Prop := Quot.lift (fun x => PreRat.eqv a x) (fun x y hxy =>
    propext ⟨fun hax => PreRat.eqv_trans hax hxy, fun hay => PreRat.eqv_trans hay (PreRat.eqv_symm hxy)⟩)
  have hPa : P (mk a) := PreRat.eqv_refl a
  rw [h] at hPa
  exact hPa

theorem mk_eq_mk_iff {a b : PreRat} : mk a = mk b ↔ PreRat.eqv a b :=
  ⟨eqv_of_mk_eq, sound⟩

private def lift2 {γ : Sort u} (f : PreRat → PreRat → γ)
    (hf : ∀ a₁ a₂ b₁ b₂, PreRat.eqv a₁ a₂ → PreRat.eqv b₁ b₂ → f a₁ b₁ = f a₂ b₂)
    (x y : RatQ) : γ :=
  Quot.lift
    (fun a => Quot.lift (fun b => f a b)
      (fun b₁ b₂ hb => hf a a b₁ b₂ (PreRat.eqv_refl a) hb) y)
    (fun a₁ a₂ ha =>
      Quot.ind
        (β := fun z =>
          Quot.lift (fun b => f a₁ b)
            (fun b₁ b₂ hb => hf a₁ a₁ b₁ b₂ (PreRat.eqv_refl a₁) hb) z =
          Quot.lift (fun b => f a₂ b)
            (fun b₁ b₂ hb => hf a₂ a₂ b₁ b₂ (PreRat.eqv_refl a₂) hb) z)
        (fun b => hf a₁ a₂ b b ha (PreRat.eqv_refl b)) y)
    x

def add (x y : RatQ) : RatQ :=
  lift2 (fun a b => mk (PreRat.add a b))
    (fun _ _ _ _ ha hb => sound (PreRat.add_resp ha hb)) x y

def neg : RatQ → RatQ :=
  Quot.lift (fun a => mk (PreRat.neg a))
    (fun _ _ ha => sound (PreRat.neg_resp ha))

def sub (x y : RatQ) : RatQ := add x (neg y)

def mul (x y : RatQ) : RatQ :=
  lift2 (fun a b => mk (PreRat.mul a b))
    (fun _ _ _ _ ha hb => sound (PreRat.mul_resp ha hb)) x y

def abs : RatQ → RatQ :=
  Quot.lift (fun a => mk (PreRat.abs a))
    (fun _ _ ha => sound (PreRat.abs_resp ha))

def inv : RatQ → RatQ :=
  Quot.lift (fun a => mk (PreRat.inv a))
    (fun _ _ ha => sound (PreRat.inv_resp ha))

def div (x y : RatQ) : RatQ := mul x (inv y)

def pow (x : RatQ) : Nat → RatQ
  | 0 => one
  | n + 1 => mul (pow x n) x

def le (x y : RatQ) : Prop :=
  lift2 PreRat.le
    (fun _ _ _ _ ha hb => propext
      ⟨PreRat.le_resp_imp ha hb,
       PreRat.le_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_symm hb)⟩) x y

def lt (x y : RatQ) : Prop :=
  lift2 PreRat.lt
    (fun _ _ _ _ ha hb => propext
      ⟨PreRat.lt_resp_imp ha hb,
       PreRat.lt_resp_imp (PreRat.eqv_symm ha) (PreRat.eqv_symm hb)⟩) x y

instance instAdd : Add RatQ := ⟨add⟩
instance instNeg : Neg RatQ := ⟨neg⟩
instance instSub : Sub RatQ := ⟨sub⟩
instance instMul : Mul RatQ := ⟨mul⟩
instance instDiv : Div RatQ := ⟨div⟩
instance instHPowNat : HPow RatQ Nat RatQ := ⟨pow⟩
instance instOfNat (n : Nat) : OfNat RatQ n := ⟨ofNat n⟩
instance instLE : LE RatQ := ⟨le⟩
instance instLT : LT RatQ := ⟨lt⟩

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
      show decide (PreRat.eqv a b) = true ↔ mk a = mk b
      rw [decide_eq_true_eq]
      exact mk_eq_mk_iff.symm

instance instDecidableEq : DecidableEq RatQ := fun x y =>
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
      show decide (PreRat.le a b) = true ↔ PreRat.le a b
      exact decide_eq_true_iff

instance instDecidableLE (x y : RatQ) : Decidable (x ≤ y) :=
  if h : decideLeAux x y = true then isTrue ((decideLeAux_iff x y).mp h)
  else isFalse (fun hle => h ((decideLeAux_iff x y).mpr hle))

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
      show decide (PreRat.lt a b) = true ↔ PreRat.lt a b
      exact decide_eq_true_iff

instance instDecidableLT (x y : RatQ) : Decidable (x < y) :=
  if h : decideLtAux x y = true then isTrue ((decideLtAux_iff x y).mp h)
  else isFalse (fun hlt => h ((decideLtAux_iff x y).mpr hlt))

-- Ring and field identities

theorem add_comm (x y : RatQ) : x + y = y + x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      show mk (PreRat.add a b) = mk (PreRat.add b a)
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
        show mk (PreRat.add (PreRat.add a b) c) = mk (PreRat.add a (PreRat.add b c))
        apply sound
        unfold PreRat.eqv PreRat.add
        simp only [Int.natCast_mul]
        have hl : ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
            c.num * ((a.den : Int) * (b.den : Int))) =
            a.num * ((b.den : Int) * (c.den : Int)) +
            (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int) := by
          rw [Int.add_mul, Int.add_mul, Int.mul_assoc a.num, Int.mul_assoc b.num,
              Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc b.num,
              Int.mul_assoc c.num, Int.mul_comm (a.den : Int) (b.den : Int),
              ← Int.mul_assoc c.num, Int.add_assoc]
        rw [hl, Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]

theorem add_left_comm (x y z : RatQ) : x + (y + z) = y + (x + z) := by
  rw [← add_assoc, add_comm x y, add_assoc]

theorem zero_add (x : RatQ) : 0 + x = x := by
  induction x using Quot.ind with
  | _ a =>
    show mk (PreRat.add (PreRat.ofNat 0) a) = mk a
    apply sound
    unfold PreRat.eqv PreRat.add PreRat.ofNat PreRat.ofInt
    simp

theorem add_zero (x : RatQ) : x + 0 = x := by
  rw [add_comm, zero_add]

theorem add_neg_cancel (x : RatQ) : x + (-x) = 0 := by
  induction x using Quot.ind with
  | _ a =>
    show mk (PreRat.add a (PreRat.neg a)) = mk (PreRat.ofNat 0)
    apply sound
    unfold PreRat.eqv PreRat.add PreRat.neg PreRat.ofNat PreRat.ofInt
    simp [Int.neg_mul, Int.add_right_neg]

theorem neg_add_cancel (x : RatQ) : (-x) + x = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (x y : RatQ) : x - y = x + (-y) := rfl

theorem sub_self (x : RatQ) : x - x = 0 := add_neg_cancel x

theorem neg_zero : -(0 : RatQ) = 0 := by
  show mk (PreRat.neg (PreRat.ofNat 0)) = mk (PreRat.ofNat 0)
  apply sound
  unfold PreRat.eqv PreRat.neg PreRat.ofNat PreRat.ofInt
  simp

theorem sub_zero (x : RatQ) : x - 0 = x := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (x : RatQ) : 0 - x = -x := by
  rw [sub_eq_add_neg, zero_add]

theorem neg_neg (x : RatQ) : -(-x) = x := by
  induction x using Quot.ind with
  | _ a =>
    show mk (PreRat.neg (PreRat.neg a)) = mk a
    apply sound
    unfold PreRat.eqv PreRat.neg
    simp

theorem sub_add_cancel (x y : RatQ) : (x - y) + y = x := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (x y : RatQ) : (x + y) - y = x := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem neg_add (x y : RatQ) : -(x + y) = (-x) + (-y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      show mk (PreRat.neg (PreRat.add a b)) = mk (PreRat.add (PreRat.neg a) (PreRat.neg b))
      apply sound
      unfold PreRat.eqv PreRat.neg PreRat.add
      simp [Int.neg_add, Int.neg_mul]

theorem neg_sub (x y : RatQ) : -(x - y) = y - x := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem mul_comm (x y : RatQ) : x * y = y * x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      show mk (PreRat.mul a b) = mk (PreRat.mul b a)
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
        show mk (PreRat.mul (PreRat.mul a b) c) = mk (PreRat.mul a (PreRat.mul b c))
        apply sound
        unfold PreRat.eqv PreRat.mul
        simp only [Int.natCast_mul]
        rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]

theorem mul_left_comm (x y z : RatQ) : x * (y * z) = y * (x * z) := by
  rw [← mul_assoc, mul_comm x y, mul_assoc]

theorem one_mul (x : RatQ) : 1 * x = x := by
  induction x using Quot.ind with
  | _ a =>
    show mk (PreRat.mul (PreRat.ofNat 1) a) = mk a
    apply sound
    unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt
    simp

theorem mul_one (x : RatQ) : x * 1 = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : RatQ) : 0 * x = 0 := by
  induction x using Quot.ind with
  | _ a =>
    show mk (PreRat.mul (PreRat.ofNat 0) a) = mk (PreRat.ofNat 0)
    apply sound
    unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt
    simp

theorem mul_zero (x : RatQ) : x * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem mul_add (x y z : RatQ) : x * (y + z) = x * y + x * z := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        show mk (PreRat.mul a (PreRat.add b c)) = mk (PreRat.add (PreRat.mul a b) (PreRat.mul a c))
        apply sound
        unfold PreRat.eqv PreRat.mul PreRat.add
        simp only [Int.natCast_mul]
        rw [Int.mul_add, Int.add_mul, Int.add_mul]
        have t1 : a.num * (b.num * (c.den : Int)) *
            ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * b.num * ((a.den : Int) * (c.den : Int)) *
            ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
        have t2 : a.num * (c.num * (b.den : Int)) *
            ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
            a.num * c.num * ((a.den : Int) * (b.den : Int)) *
            ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
        rw [t1, t2]

theorem add_mul (x y z : RatQ) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : RatQ) : (-x) * y = -(x * y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      show mk (PreRat.mul (PreRat.neg a) b) = mk (PreRat.neg (PreRat.mul a b))
      apply sound
      unfold PreRat.eqv PreRat.mul PreRat.neg
      simp [Int.neg_mul]

theorem mul_neg (x y : RatQ) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem mul_sub (x y z : RatQ) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (x y z : RatQ) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem neg_one_mul (x : RatQ) : (-1) * x = -x := by
  rw [neg_mul, one_mul]

theorem one_ne_zero : (1 : RatQ) ≠ 0 := by
  intro h
  have he : PreRat.eqv (PreRat.ofNat 1) (PreRat.ofNat 0) := eqv_of_mk_eq h
  unfold PreRat.eqv PreRat.ofNat PreRat.ofInt at he
  simp at he

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  show mk (PreRat.ofNat (m + n)) = mk (PreRat.add (PreRat.ofNat m) (PreRat.ofNat n))
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.ofNat PreRat.ofInt
  simp [Int.natCast_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  show mk (PreRat.ofNat (m * n)) = mk (PreRat.mul (PreRat.ofNat m) (PreRat.ofNat n))
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt
  simp [Int.natCast_mul]

theorem ofInt_add (a b : Int) : ofInt (a + b) = ofInt a + ofInt b := by
  show mk (PreRat.ofInt (a + b)) = mk (PreRat.add (PreRat.ofInt a) (PreRat.ofInt b))
  apply sound
  unfold PreRat.eqv PreRat.add PreRat.ofInt
  simp

theorem ofInt_mul (a b : Int) : ofInt (a * b) = ofInt a * ofInt b := by
  show mk (PreRat.ofInt (a * b)) = mk (PreRat.mul (PreRat.ofInt a) (PreRat.ofInt b))
  apply sound
  unfold PreRat.eqv PreRat.mul PreRat.ofInt
  simp

theorem mul_inv_cancel {x : RatQ} (hx : x ≠ 0) : x * inv x = 1 := by
  induction x using Quot.ind with
  | _ a =>
    have hnum : a.num ≠ 0 := by
      intro hz
      apply hx
      show mk a = mk (PreRat.ofNat 0)
      apply sound
      unfold PreRat.eqv PreRat.ofNat PreRat.ofInt
      simp [hz]
    show mk (PreRat.mul a (PreRat.inv a)) = mk (PreRat.ofNat 1)
    apply sound
    by_cases hp : a.num > 0
    · simp only [PreRat.inv, hnum, hp, ↓reduceDIte, ↓reduceIte, PreRat.eqv, PreRat.mul,
        PreRat.ofNat, PreRat.ofInt, Int.natCast_mul]
      have hna : (a.num.natAbs : Int) = a.num := by omega
      rw [hna]
      simp [Int.mul_comm]
    · simp only [PreRat.inv, hnum, hp, ↓reduceDIte, ↓reduceIte, PreRat.eqv, PreRat.mul,
        PreRat.ofNat, PreRat.ofInt, Int.natCast_mul]
      have hna : (a.num.natAbs : Int) = -a.num := by omega
      rw [hna]
      simp [Int.mul_neg, Int.mul_comm]

theorem inv_mul_cancel {x : RatQ} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm, mul_inv_cancel hx]

theorem div_eq_mul_inv (x y : RatQ) : x / y = x * inv y := rfl

theorem div_self {x : RatQ} (hx : x ≠ 0) : x / x = 1 := mul_inv_cancel hx

theorem div_mul_cancel (x : RatQ) {y : RatQ} (hy : y ≠ 0) : (x / y) * y = x := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hy, mul_one]

theorem mul_div_cancel (x : RatQ) {y : RatQ} (hy : y ≠ 0) : (x * y) / y = x := by
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel hy, mul_one]

theorem div_one (x : RatQ) : x / 1 = x := by
  have h : (1 : RatQ) ≠ 0 := one_ne_zero
  calc x / 1 = (x * 1) / 1 := by rw [mul_one]
    _ = x := mul_div_cancel x h

theorem zero_div (x : RatQ) : 0 / x = 0 := zero_mul (inv x)

theorem add_div (x y z : RatQ) : (x + y) / z = x / z + y / z := add_mul x y (inv z)

theorem sub_div (x y z : RatQ) : (x - y) / z = x / z - y / z := sub_mul x y (inv z)

theorem mul_div_assoc (x y z : RatQ) : (x * y) / z = x * (y / z) := mul_assoc x y (inv z)

theorem mul_eq_zero {x y : RatQ} : x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      calc y = 1 * y := (one_mul y).symm
        _ = (inv x * x) * y := by rw [inv_mul_cancel hx]
        _ = inv x * (x * y) := mul_assoc _ _ _
        _ = inv x * 0 := by rw [h]
        _ = 0 := mul_zero _
  · rintro (rfl | rfl)
    · exact zero_mul y
    · exact mul_zero x

theorem mul_ne_zero {x y : RatQ} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  rcases mul_eq_zero.mp h with h1 | h2
  · exact hx h1
  · exact hy h2

theorem inv_ne_zero {x : RatQ} (hx : x ≠ 0) : inv x ≠ 0 := by
  intro h
  have h1 := mul_inv_cancel hx
  rw [h, mul_zero] at h1
  exact one_ne_zero h1.symm

theorem div_div_eq_mul_div (x y z : RatQ) {hy : y ≠ 0} {hz : z ≠ 0} :
    x / (y / z) = (x * z) / y := by
  have hyz : y / z ≠ 0 := mul_ne_zero hy (inv_ne_zero hz)
  have h1 : ((x * z) / y) * (y / z) = x := by
    calc ((x * z) / y) * (y / z)
        = (((x * z) / y) * y) * inv z := by rw [div_eq_mul_inv y z, ← mul_assoc]
      _ = (x * z) * inv z := by rw [div_mul_cancel _ hy]
      _ = x * (z * inv z) := mul_assoc _ _ _
      _ = x * 1 := by rw [mul_inv_cancel hz]
      _ = x := mul_one x
  calc x / (y / z) = (((x * z) / y) * (y / z)) / (y / z) := by rw [h1]
    _ = (x * z) / y := mul_div_cancel _ hyz

theorem div_mul_div (a b c d : RatQ) {hb : b ≠ 0} {hd : d ≠ 0} :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have h : ((a / b) * (c / d)) * (b * d) = a * c := by
    calc ((a / b) * (c / d)) * (b * d)
        = ((a / b) * b) * ((c / d) * d) := by
            rw [mul_assoc, mul_left_comm (c / d), ← mul_assoc, mul_assoc]
      _ = a * c := by rw [div_mul_cancel a hb, div_mul_cancel c hd]
  calc (a / b) * (c / d) = (((a / b) * (c / d)) * (b * d)) / (b * d) := (mul_div_cancel _ hbd).symm
    _ = (a * c) / (b * d) := by rw [h]

theorem div_add_div (a b c d : RatQ) {hb : b ≠ 0} {hd : d ≠ 0} :
    a / b + c / d = (a * d + c * b) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have h : (a / b + c / d) * (b * d) = a * d + c * b := by
    rw [add_mul]
    have h1 : (a / b) * (b * d) = a * d := by rw [← mul_assoc, div_mul_cancel a hb]
    have h2 : (c / d) * (b * d) = c * b := by rw [mul_comm b d, ← mul_assoc, div_mul_cancel c hd]
    rw [h1, h2]
  calc a / b + c / d = ((a / b + c / d) * (b * d)) / (b * d) := (mul_div_cancel _ hbd).symm
    _ = (a * d + c * b) / (b * d) := by rw [h]

theorem div_sub_div (a b c d : RatQ) {hb : b ≠ 0} {hd : d ≠ 0} :
    a / b - c / d = (a * d - c * b) / (b * d) := by
  rw [sub_eq_add_neg, show -(c / d) = (-c) / d by rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul],
      div_add_div a b (-c) d (hb := hb) (hd := hd), neg_mul, ← sub_eq_add_neg]

theorem div_eq_iff {a b c : RatQ} (hb : b ≠ 0) : a / b = c ↔ a = c * b := by
  constructor
  · intro h
    rw [← h, div_mul_cancel a hb]
  · intro h
    rw [h, mul_div_cancel c hb]

theorem eq_div_iff {a b c : RatQ} (hc : c ≠ 0) : a = b / c ↔ a * c = b := by
  constructor
  · intro h
    rw [h, div_mul_cancel b hc]
  · intro h
    rw [← h, mul_div_cancel a hc]

theorem pow_zero (x : RatQ) : x ^ 0 = 1 := rfl
theorem pow_succ (x : RatQ) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl
theorem pow_one (x : RatQ) : x ^ 1 = x := one_mul x
theorem pow_two (x : RatQ) : x ^ 2 = x * x := by rw [pow_succ, pow_one]

-- Order properties

theorem le_refl (x : RatQ) : x ≤ x := by
  induction x using Quot.ind with
  | _ a => exact Int.le_refl _

theorem le_trans {x y z : RatQ} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        show PreRat.le a c
        have h1 : PreRat.le a b := hxy
        have h2 : PreRat.le b c := hyz
        unfold PreRat.le at *
        have hb := b.den_int_pos
        have hle : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
          have t1 : a.num * (c.den : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) :=
            Int.mul_right_comm _ _ _
          have t2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) :=
            Int.mul_right_comm _ _ _
          have t3 : (c.num * (b.den : Int)) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) :=
            Int.mul_right_comm _ _ _
          have s1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.den_int_pos)
          have s2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.den_int_pos)
          rw [t1]
          exact Int.le_trans s1 (by rw [t2, ← t3]; exact s2)
        have hsub : 0 ≤ (c.num * (a.den : Int) - a.num * (c.den : Int)) * (b.den : Int) := by
          rw [Int.sub_mul]
          omega
        by_cases hlt : c.num * (a.den : Int) - a.num * (c.den : Int) < 0
        · have := Int.mul_neg_of_neg_of_pos hlt hb
          omega
        · omega

theorem le_antisymm {x y : RatQ} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      show mk a = mk b
      apply sound
      have h1 : PreRat.le a b := hxy
      have h2 : PreRat.le b a := hyx
      unfold PreRat.le at h1 h2
      unfold PreRat.eqv
      omega

theorem le_total (x y : RatQ) : x ≤ y ∨ y ≤ x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      show PreRat.le a b ∨ PreRat.le b a
      unfold PreRat.le
      omega

theorem lt_iff_le_not_le {x y : RatQ} : x < y ↔ x ≤ y ∧ ¬ (y ≤ x) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      show PreRat.lt a b ↔ PreRat.le a b ∧ ¬ PreRat.le b a
      unfold PreRat.lt PreRat.le
      constructor
      · intro h
        exact ⟨Int.le_of_lt h, Int.not_le.mpr h⟩
      · rintro ⟨_, hnot⟩
        exact Int.not_le.mp hnot

theorem le_of_lt {x y : RatQ} (h : x < y) : x ≤ y := (lt_iff_le_not_le.mp h).1

theorem not_le_of_lt {x y : RatQ} (h : x < y) : ¬ (y ≤ x) := (lt_iff_le_not_le.mp h).2

theorem lt_of_not_le {x y : RatQ} (h : ¬ (y ≤ x)) : x < y := by
  rcases le_total x y with hxy | hyx
  · exact lt_iff_le_not_le.mpr ⟨hxy, h⟩
  · exact absurd hyx h

theorem ne_of_lt {x y : RatQ} (h : x < y) : x ≠ y := by
  intro heq
  rw [heq] at h
  exact (lt_iff_le_not_le.mp h).2 (le_refl y)

theorem ne_of_gt {x y : RatQ} (h : y < x) : x ≠ y := (ne_of_lt h).symm

theorem lt_of_le_of_ne {x y : RatQ} (hle : x ≤ y) (hne : x ≠ y) : x < y := by
  apply lt_iff_le_not_le.mpr
  refine ⟨hle, fun hyx => hne (le_antisymm hle hyx)⟩

theorem lt_of_le_of_lt {x y z : RatQ} (hxy : x ≤ y) (hyz : y < z) : x < z := by
  apply lt_iff_le_not_le.mpr
  refine ⟨le_trans hxy (le_of_lt hyz), fun hzx => not_le_of_lt hyz (le_trans hzx hxy)⟩

theorem lt_of_lt_of_le {x y z : RatQ} (hxy : x < y) (hyz : y ≤ z) : x < z := by
  apply lt_iff_le_not_le.mpr
  refine ⟨le_trans (le_of_lt hxy) hyz, fun hzx => not_le_of_lt hxy (le_trans hyz hzx)⟩

theorem lt_trans {x y z : RatQ} (hxy : x < y) (hyz : y < z) : x < z :=
  lt_of_lt_of_le hxy (le_of_lt hyz)

instance instTransLeLe : Trans (LE.le : RatQ → RatQ → Prop) (LE.le : RatQ → RatQ → Prop) (LE.le : RatQ → RatQ → Prop) :=
  ⟨fun h1 h2 => le_trans h1 h2⟩
instance instTransLeLt : Trans (LE.le : RatQ → RatQ → Prop) (LT.lt : RatQ → RatQ → Prop) (LT.lt : RatQ → RatQ → Prop) :=
  ⟨fun h1 h2 => lt_of_le_of_lt h1 h2⟩
instance instTransLtLe : Trans (LT.lt : RatQ → RatQ → Prop) (LE.le : RatQ → RatQ → Prop) (LT.lt : RatQ → RatQ → Prop) :=
  ⟨fun h1 h2 => lt_of_lt_of_le h1 h2⟩
instance instTransLtLt : Trans (LT.lt : RatQ → RatQ → Prop) (LT.lt : RatQ → RatQ → Prop) (LT.lt : RatQ → RatQ → Prop) :=
  ⟨fun h1 h2 => lt_trans h1 h2⟩

theorem add_le_add_left {x y : RatQ} (h : x ≤ y) (z : RatQ) : z + x ≤ z + y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        show PreRat.le (PreRat.add c a) (PreRat.add c b)
        have hab : PreRat.le a b := h
        unfold PreRat.le PreRat.add at *
        simp only [Int.natCast_mul]
        rw [Int.add_mul, Int.add_mul]
        have h1 : c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int)) =
            c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := by ac_rfl
        have h2 : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) =
            (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
        have h3 : b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) =
            (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
        rw [h1, h2, h3]
        have hc2 : (0 : Int) ≤ (c.den : Int) * (c.den : Int) :=
          Int.le_of_lt (Int.mul_pos c.den_int_pos c.den_int_pos)
        have hmul := Int.mul_le_mul_of_nonneg_right hab hc2
        omega

theorem add_le_add_right {x y : RatQ} (h : x ≤ y) (z : RatQ) : x + z ≤ y + z := by
  rw [add_comm x z, add_comm y z]
  exact add_le_add_left h z

theorem add_le_add {a b c d : RatQ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_left {x y : RatQ} (h : x < y) (z : RatQ) : z + x < z + y := by
  apply lt_of_le_of_ne (add_le_add_left (le_of_lt h) z)
  intro heq
  apply ne_of_lt h
  calc x = (-z) + (z + x) := by rw [← add_assoc, neg_add_cancel, zero_add]
    _ = (-z) + (z + y) := by rw [heq]
    _ = y := by rw [← add_assoc, neg_add_cancel, zero_add]

theorem add_lt_add_right {x y : RatQ} (h : x < y) (z : RatQ) : x + z < y + z := by
  rw [add_comm x z, add_comm y z]
  exact add_lt_add_left h z

theorem add_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x + y := by
  calc (0 : RatQ) = 0 + 0 := (zero_add 0).symm
    _ ≤ x + y := add_le_add hx hy

theorem add_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x + y := by
  calc (0 : RatQ) = 0 + 0 := (zero_add 0).symm
    _ < x + 0 := add_lt_add_right hx 0
    _ < x + y := add_lt_add_left hy x

theorem add_pos_of_pos_of_nonneg {x y : RatQ} (hx : 0 < x) (hy : 0 ≤ y) : 0 < x + y := by
  calc (0 : RatQ) = 0 + 0 := (zero_add 0).symm
    _ < x + 0 := add_lt_add_right hx 0
    _ ≤ x + y := add_le_add_left hy x

theorem sub_nonneg {x y : RatQ} : 0 ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    have := add_le_add_right h y
    rw [zero_add, sub_add_cancel] at this
    exact this
  · intro h
    have := add_le_add_right h (-y)
    rw [add_neg_cancel, ← sub_eq_add_neg] at this
    exact this

theorem sub_pos {x y : RatQ} : 0 < x - y ↔ y < x := by
  constructor
  · intro h
    have := add_lt_add_right h y
    rw [zero_add, sub_add_cancel] at this
    exact this
  · intro h
    have := add_lt_add_right h (-y)
    rw [add_neg_cancel, ← sub_eq_add_neg] at this
    exact this

theorem neg_le_neg {x y : RatQ} (h : x ≤ y) : -y ≤ -x := by
  have h1 := add_le_add_right (add_le_add_left h (-x)) (-y)
  rw [neg_add_cancel, zero_add, add_assoc, add_neg_cancel, add_zero] at h1
  exact h1

theorem neg_nonneg_of_nonpos {x : RatQ} (h : x ≤ 0) : 0 ≤ -x := by
  have := neg_le_neg h
  rwa [neg_zero] at this

theorem mul_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      show PreRat.le (PreRat.ofNat 0) (PreRat.mul a b)
      have ha : PreRat.le (PreRat.ofNat 0) a := hx
      have hb : PreRat.le (PreRat.ofNat 0) b := hy
      unfold PreRat.le PreRat.mul PreRat.ofNat PreRat.ofInt at *
      simp at ha hb ⊢
      exact Int.mul_nonneg ha hb

theorem mul_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      show PreRat.lt (PreRat.ofNat 0) (PreRat.mul a b)
      have ha : PreRat.lt (PreRat.ofNat 0) a := hx
      have hb : PreRat.lt (PreRat.ofNat 0) b := hy
      unfold PreRat.lt PreRat.mul PreRat.ofNat PreRat.ofInt at *
      simp at ha hb ⊢
      exact Int.mul_pos ha hb

theorem mul_le_mul_of_nonneg_left {x y z : RatQ} (hxy : x ≤ y) (hz : 0 ≤ z) : z * x ≤ z * y := by
  apply sub_nonneg.mp
  rw [← mul_sub]
  exact mul_nonneg hz (sub_nonneg.mpr hxy)

theorem mul_le_mul_of_nonneg_right {x y z : RatQ} (hxy : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  rw [mul_comm x z, mul_comm y z]
  exact mul_le_mul_of_nonneg_left hxy hz

theorem mul_lt_mul_of_pos_left {x y z : RatQ} (hxy : x < y) (hz : 0 < z) : z * x < z * y := by
  apply sub_pos.mp
  rw [← mul_sub]
  exact mul_pos hz (sub_pos.mpr hxy)

theorem mul_lt_mul_of_pos_right {x y z : RatQ} (hxy : x < y) (hz : 0 < z) : x * z < y * z := by
  rw [mul_comm x z, mul_comm y z]
  exact mul_lt_mul_of_pos_left hxy hz

theorem le_of_mul_le_mul_right {x y z : RatQ} (h : x * z ≤ y * z) (hz : 0 < z) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hlt : y < x := lt_of_not_le hxy
    exact absurd h (not_le_of_lt (mul_lt_mul_of_pos_right hlt hz))

theorem inv_pos {x : RatQ} (hx : 0 < x) : 0 < inv x := by
  by_cases h : 0 < inv x
  · exact h
  · have hle : inv x ≤ 0 := by
      rcases le_total (inv x) 0 with h1 | h2
      · exact h1
      · exfalso
        exact h (lt_of_le_of_ne h2 (inv_ne_zero (ne_of_gt hx)).symm)
    have hmul : x * inv x ≤ x * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt hx)
    rw [mul_inv_cancel (ne_of_gt hx), mul_zero] at hmul
    have h10 : (0 : RatQ) < 1 := by
      show PreRat.lt (PreRat.ofNat 0) (PreRat.ofNat 1)
      unfold PreRat.lt PreRat.ofNat PreRat.ofInt
      simp
    exact absurd hmul (not_le_of_lt h10)

theorem div_pos {x y : RatQ} (hx : 0 < x) (hy : 0 < y) : 0 < x / y :=
  mul_pos hx (inv_pos hy)

theorem div_nonneg {x y : RatQ} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x / y :=
  mul_nonneg hx (le_of_lt (inv_pos hy))

theorem div_le_div_of_nonneg_right {x y z : RatQ} (hxy : x ≤ y) (hz : 0 < z) : x / z ≤ y / z :=
  mul_le_mul_of_nonneg_right hxy (le_of_lt (inv_pos hz))

theorem le_div_iff {x y z : RatQ} (hz : 0 < z) : x ≤ y / z ↔ x * z ≤ y := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hz)
    rwa [div_mul_cancel y (ne_of_gt hz)] at this
  · intro h
    have := div_le_div_of_nonneg_right h hz
    rwa [mul_div_cancel x (ne_of_gt hz)] at this

theorem div_le_iff {x y z : RatQ} (hz : 0 < z) : x / z ≤ y ↔ x ≤ y * z := by
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_right h (le_of_lt hz)
    rwa [div_mul_cancel x (ne_of_gt hz)] at this
  · intro h
    have := div_le_div_of_nonneg_right h hz
    rwa [mul_div_cancel y (ne_of_gt hz)] at this

theorem sq_nonneg (x : RatQ) : 0 ≤ x * x := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg hx hx
  · have hnx : 0 ≤ -x := neg_nonneg_of_nonpos hx
    have hsq : (-x) * (-x) = x * x := by rw [neg_mul, mul_neg, neg_neg]
    rw [← hsq]
    exact mul_nonneg hnx hnx

theorem sq_eq_zero_iff {x : RatQ} : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1 <;> exact h1
  · rintro rfl
    exact mul_zero 0

theorem pow_pos {x : RatQ} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero =>
    show PreRat.lt (PreRat.ofNat 0) (PreRat.ofNat 1)
    unfold PreRat.lt PreRat.ofNat PreRat.ofInt
    simp
  | succ k ih =>
    rw [pow_succ]
    exact mul_pos ih hx

theorem pow_nonneg {x : RatQ} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero =>
    show PreRat.le (PreRat.ofNat 0) (PreRat.ofNat 1)
    unfold PreRat.le PreRat.ofNat PreRat.ofInt
    simp
  | succ k ih =>
    rw [pow_succ]
    exact mul_nonneg ih hx

theorem one_lt_pow {x : RatQ} (hx : 1 < x) : ∀ {n : Nat}, 0 < n → 1 < x ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [pow_one]
      exact hx
    | succ m =>
      have hk : 1 < x ^ (m + 1) := ih (Nat.zero_lt_succ m)
      have hx0 : 0 < x := lt_trans (by
        show PreRat.lt (PreRat.ofNat 0) (PreRat.ofNat 1)
        unfold PreRat.lt PreRat.ofNat PreRat.ofInt
        simp) hx
      rw [pow_succ]
      calc (1 : RatQ) < x := hx
        _ = 1 * x := (one_mul x).symm
        _ < x ^ (m + 1) * x := mul_lt_mul_of_pos_right hk hx0

theorem pow_lt_one {x : RatQ} (hx0 : 0 < x) (hx1 : x < 1) : ∀ {n : Nat}, 0 < n → x ^ n < 1 := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [pow_one]
      exact hx1
    | succ m =>
      have hk : x ^ (m + 1) < 1 := ih (Nat.zero_lt_succ m)
      rw [pow_succ]
      calc x ^ (m + 1) * x < 1 * x := mul_lt_mul_of_pos_right hk hx0
        _ = x := one_mul x
        _ < 1 := hx1

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : RatQ) < ofNat n := by
  show PreRat.lt (PreRat.ofNat 0) (PreRat.ofNat n)
  unfold PreRat.lt PreRat.ofNat PreRat.ofInt
  simp
  omega

theorem ofNat_ne_zero {n : Nat} (hn : 0 < n) : ofNat n ≠ 0 :=
  ne_of_gt (ofNat_pos hn)

-- Absolute value properties

theorem abs_of_nonneg {x : RatQ} (hx : 0 ≤ x) : abs x = x := by
  induction x using Quot.ind with
  | _ a =>
    show mk (PreRat.abs a) = mk a
    apply sound
    have ha : PreRat.le (PreRat.ofNat 0) a := hx
    unfold PreRat.le PreRat.ofNat PreRat.ofInt at ha
    simp at ha
    unfold PreRat.eqv PreRat.abs
    have hna : (a.num.natAbs : Int) = a.num := by omega
    rw [hna]

theorem abs_of_nonpos {x : RatQ} (hx : x ≤ 0) : abs x = -x := by
  induction x using Quot.ind with
  | _ a =>
    show mk (PreRat.abs a) = mk (PreRat.neg a)
    apply sound
    have ha : PreRat.le a (PreRat.ofNat 0) := hx
    unfold PreRat.le PreRat.ofNat PreRat.ofInt at ha
    simp at ha
    unfold PreRat.eqv PreRat.abs PreRat.neg
    have hna : (a.num.natAbs : Int) = -a.num := by omega
    rw [hna]

theorem abs_nonneg (x : RatQ) : 0 ≤ abs x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hx
  · rw [abs_of_nonpos hx]; exact neg_nonneg_of_nonpos hx

theorem le_abs_self (x : RatQ) : x ≤ abs x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact le_refl x
  · rw [abs_of_nonpos hx]; exact le_trans hx (neg_nonneg_of_nonpos hx)

theorem neg_le_abs_self (x : RatQ) : -x ≤ abs x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hnx : -x ≤ 0 := by
      have := neg_le_neg hx
      rwa [neg_zero] at this
    exact le_trans hnx hx
  · rw [abs_of_nonpos hx]; exact le_refl (-x)

theorem abs_le {x y : RatQ} : abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self x) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self x) h)
    rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; exact h2
    · rw [abs_of_nonpos hx]
      have := neg_le_neg h1
      rwa [neg_neg] at this

theorem abs_mul_abs (x : RatQ) : abs x * abs x = x * x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, neg_mul, mul_neg, neg_neg]

theorem abs_eq_zero_iff {x : RatQ} : abs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : x * x = 0 := by rw [← abs_mul_abs, h, mul_zero]
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl
    exact abs_of_nonneg (le_refl 0)

theorem abs_neg (x : RatQ) : abs (-x) = abs x := by
  rcases le_total 0 x with hx | hx
  · have hnx : -x ≤ 0 := by
      have := neg_le_neg hx
      rwa [neg_zero] at this
    rw [abs_of_nonpos hnx, neg_neg, abs_of_nonneg hx]
  · rw [abs_of_nonneg (neg_nonneg_of_nonpos hx), abs_of_nonpos hx]

-- Finite-index sums and products over Fin n

def finSum : {n : Nat} → (Fin n → RatQ) → RatQ
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n)

def finProd : {n : Nat} → (Fin n → RatQ) → RatQ
  | 0, _ => 1
  | n + 1, f => finProd (fun i : Fin n => f i.castSucc) * f (Fin.last n)

theorem finSum_zero (f : Fin 0 → RatQ) : finSum f = 0 := rfl

theorem finSum_succ {n : Nat} (f : Fin (n + 1) → RatQ) :
    finSum f = finSum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := rfl

theorem finSum_congr {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_add {n : Nat} (f g : Fin n → RatQ) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => exact (add_zero 0).symm
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    rw [add_assoc, add_assoc, add_left_comm (finSum (fun i : Fin k => g i.castSucc))]

theorem finSum_sub {n : Nat} (f g : Fin n → RatQ) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => exact (sub_zero 0).symm
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
    rw [add_assoc, add_assoc, add_left_comm (-finSum (fun i : Fin k => g i.castSucc))]

theorem finSum_neg {n : Nat} (f : Fin n → RatQ) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => exact neg_zero.symm
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih, neg_add]

theorem finSum_const_zero (n : Nat) : finSum (fun _ : Fin n => (0 : RatQ)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [finSum_succ, ih, add_zero]

theorem finSum_const (n : Nat) (c : RatQ) :
    finSum (fun _ : Fin n => c) = ofNat n * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ k ih =>
    rw [finSum_succ, ih, ofNat_add k 1, add_mul, show ofNat 1 = 1 from rfl, one_mul]

theorem finSum_mul_left {n : Nat} (c : RatQ) (f : Fin n → RatQ) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => exact (mul_zero c).symm
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih, mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → RatQ) (c : RatQ) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => exact (zero_mul c).symm
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih, add_mul]

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → RatQ) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [finSum_zero]
    symm
    exact finSum_const_zero n
  | succ k ih =>
    rw [finSum_succ, ih]
    rw [← finSum_add]
    exact finSum_congr (fun j => rfl)

theorem finSum_nonneg {n : Nat} {f : Fin n → RatQ} (h : ∀ i, 0 ≤ f i) : 0 ≤ finSum f := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    rw [finSum_succ]
    exact add_nonneg (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_le_finSum {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    rw [finSum_succ, finSum_succ]
    exact add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_eq_zero_of_nonneg {n : Nat} {f : Fin n → RatQ}
    (hnn : ∀ i, 0 ≤ f i) (hsum : finSum f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    rw [finSum_succ] at hsum
    have hs1 : 0 ≤ finSum (fun i : Fin k => f i.castSucc) :=
      finSum_nonneg (fun i => hnn i.castSucc)
    have hs2 : 0 ≤ f (Fin.last k) := hnn (Fin.last k)
    have hlast : f (Fin.last k) = 0 := by
      have hle : f (Fin.last k) ≤ 0 := by
        calc f (Fin.last k) = 0 + f (Fin.last k) := (zero_add _).symm
          _ ≤ finSum (fun i : Fin k => f i.castSucc) + f (Fin.last k) := add_le_add_right hs1 _
          _ = 0 := hsum
      exact le_antisymm hle hs2
    have hinit : finSum (fun i : Fin k => f i.castSucc) = 0 := by
      rw [hlast, add_zero] at hsum
      exact hsum
    have hprev := ih (fun i => hnn i.castSucc) hinit
    intro i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast
    · intro j; exact hprev j

theorem finSum_single {n : Nat} (j : Fin n) (v : RatQ) :
    finSum (fun i : Fin n => if i = j then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    rw [finSum_succ]
    refine Fin.lastCases ?_ ?_ j
    · have hzero : finSum (fun i : Fin k => if i.castSucc = Fin.last k then v else 0) = 0 := by
        have hcongr : finSum (fun i : Fin k => if i.castSucc = Fin.last k then v else 0) =
            finSum (fun _ : Fin k => (0 : RatQ)) := by
          apply finSum_congr
          intro i
          have hne : i.castSucc ≠ Fin.last k := by
            intro h
            have hv := congrArg Fin.val h
            simp [Fin.castSucc, Fin.last] at hv
            omega
          simp [hne]
        rw [hcongr]
        exact finSum_const_zero k
      rw [hzero, zero_add]
      simp
    · intro j0
      have hlast : (if Fin.last k = j0.castSucc then v else 0) = 0 := by
        have hne : Fin.last k ≠ j0.castSucc := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.castSucc, Fin.last] at hv
          omega
        simp [hne]
      rw [hlast, add_zero]
      have hcongr : finSum (fun i : Fin k => if i.castSucc = j0.castSucc then v else 0) =
          finSum (fun i : Fin k => if i = j0 then v else 0) := by
        apply finSum_congr
        intro i
        have hiff : i.castSucc = j0.castSucc ↔ i = j0 := by
          constructor
          · intro h; exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h)
          · intro h; rw [h]
        by_cases hij : i = j0
        · simp [hij]
        · have hne : i.castSucc ≠ j0.castSucc := fun hc => hij (hiff.mp hc)
          simp [hij, hne]
      rw [hcongr]
      exact ih j0

theorem finSum_telescoping {n : Nat} (u : Nat → RatQ) :
    finSum (fun k : Fin n => u (k.val + 1) - u k.val) = u n - u 0 := by
  induction n with
  | zero =>
    rw [finSum_zero, sub_self]
  | succ m ih =>
    rw [finSum_succ]
    have hcongr : finSum (fun i : Fin m => u (i.castSucc.val + 1) - u i.castSucc.val) =
        finSum (fun i : Fin m => u (i.val + 1) - u i.val) :=
      finSum_congr (fun _ => rfl)
    rw [hcongr, ih]
    show (u m - u 0) + (u (m + 1) - u m) = u (m + 1) - u 0
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        add_comm (u m) (-u 0), add_assoc, add_left_comm (u m), add_neg_cancel, add_zero, add_comm]

theorem finProd_zero (f : Fin 0 → RatQ) : finProd f = 1 := rfl

theorem finProd_succ {n : Nat} (f : Fin (n + 1) → RatQ) :
    finProd f = finProd (fun i : Fin n => f i.castSucc) * f (Fin.last n) := rfl

theorem finProd_congr {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, f i = g i) :
    finProd f = finProd g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finProd_succ, finProd_succ, ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finProd_const (n : Nat) (c : RatQ) :
    finProd (fun _ : Fin n => c) = c ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finProd_succ, ih, pow_succ]

theorem finProd_mul {n : Nat} (f g : Fin n → RatQ) :
    finProd (fun i => f i * g i) = finProd f * finProd g := by
  induction n with
  | zero => exact (mul_one 1).symm
  | succ k ih =>
    rw [finProd_succ, finProd_succ, finProd_succ, ih]
    rw [mul_assoc, mul_assoc, mul_left_comm (finProd (fun i : Fin k => g i.castSucc))]

theorem finProd_pos {n : Nat} {f : Fin n → RatQ} (h : ∀ i, 0 < f i) : 0 < finProd f := by
  induction n with
  | zero =>
    show PreRat.lt (PreRat.ofNat 0) (PreRat.ofNat 1)
    unfold PreRat.lt PreRat.ofNat PreRat.ofInt
    simp
  | succ k ih =>
    rw [finProd_succ]
    exact mul_pos (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finProd_telescoping {n : Nat} (u : Nat → RatQ) (hpos : ∀ k, u k ≠ 0) :
    finProd (fun k : Fin n => u (k.val + 1) / u k.val) = u n / u 0 := by
  induction n with
  | zero =>
    rw [finProd_zero, div_self (hpos 0)]
  | succ m ih =>
    rw [finProd_succ]
    have hcongr : finProd (fun i : Fin m => u (i.castSucc.val + 1) / u i.castSucc.val) =
        finProd (fun i : Fin m => u (i.val + 1) / u i.val) :=
      finProd_congr (fun _ => rfl)
    rw [hcongr, ih]
    show (u m / u 0) * (u (m + 1) / u m) = u (m + 1) / u 0
    rw [div_mul_div (hb := hpos 0) (hd := hpos m), mul_comm (u m) (u (m + 1)),
        mul_comm (u 0) (u m)]
    have hne : u m * u 0 ≠ 0 := mul_ne_zero (hpos m) (hpos 0)
    rw [div_eq_iff hne]
    rw [mul_comm (u m) (u 0), ← mul_assoc, div_mul_cancel _ (hpos 0), mul_comm]

theorem ofNat_le_ofNat {m n : Nat} : ofNat m ≤ ofNat n ↔ m ≤ n := by
  show PreRat.le (PreRat.ofNat m) (PreRat.ofNat n) ↔ m ≤ n
  unfold PreRat.le PreRat.ofNat PreRat.ofInt
  simp

theorem one_pow (n : Nat) : (1 : RatQ) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, one_mul]

theorem pow_add (a : RatQ) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih => rw [← Nat.add_assoc, pow_succ, pow_succ, ih, mul_assoc]

theorem pow_mul (a : RatQ) (m n : Nat) : a ^ (m * n) = (a ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_succ, ih]

theorem pow_mul_pow (a b : RatQ) (n : Nat) : a ^ n * b ^ n = (a * b) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_mul]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ← ih, mul_assoc, mul_left_comm a (b ^ k) b,
        ← mul_assoc (a ^ k) (b ^ k), mul_assoc]

theorem inv_pow {a : RatQ} (ha : a ≠ 0) (n : Nat) : inv a ^ n = inv (a ^ n) := by
  have han : a ^ n ≠ 0 := by
    induction n with
    | zero => exact one_ne_zero
    | succ k ih => rw [pow_succ]; exact mul_ne_zero ih ha
  have h1 : a ^ n * inv a ^ n = 1 := by
    rw [pow_mul_pow, mul_inv_cancel ha, one_pow]
  calc inv a ^ n = 1 * inv a ^ n := (one_mul _).symm
    _ = (inv (a ^ n) * a ^ n) * inv a ^ n := by rw [inv_mul_cancel han]
    _ = inv (a ^ n) * (a ^ n * inv a ^ n) := mul_assoc _ _ _
    _ = inv (a ^ n) * 1 := by rw [h1]
    _ = inv (a ^ n) := mul_one _

theorem div_pow (a : RatQ) {b : RatQ} (hb : b ≠ 0) (n : Nat) : (a / b) ^ n = a ^ n / b ^ n := by
  rw [div_eq_mul_inv, ← pow_mul_pow, inv_pow hb, ← div_eq_mul_inv]

theorem pow_le_pow_left {a b : RatQ} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  have hb : 0 ≤ b := le_trans ha hab
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (mul_le_mul_of_nonneg_right ih ha) (mul_le_mul_of_nonneg_left hab (pow_nonneg hb k))

theorem pow_le_one {a : RatQ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : Nat) : a ^ n ≤ 1 := by
  rw [← one_pow n]
  exact pow_le_pow_left ha0 ha1 n

theorem bernoulli_ge {u : RatQ} (hu : -1 ≤ u) (n : Nat) :
    1 + ofNat n * u ≤ (1 + u) ^ n := by
  have h1u : 0 ≤ 1 + u := by
    have := add_le_add_left hu 1
    rwa [add_neg_cancel] at this
  induction n with
  | zero =>
    rw [pow_zero, show ofNat 0 = 0 from rfl, zero_mul, add_zero]
    exact le_refl 1
  | succ k ih =>
    rw [pow_succ, ofNat_add k 1, show ofNat 1 = 1 from rfl, add_mul, one_mul]
    have hmul := mul_le_mul_of_nonneg_right ih h1u
    have hexp : (1 + ofNat k * u) * (1 + u) =
        (1 + (ofNat k * u + u)) + ofNat k * (u * u) := by
      rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, mul_assoc,
          add_assoc 1 u, add_left_comm u (ofNat k * u), ← add_assoc 1 (ofNat k * u) u,
          ← add_assoc, ← add_assoc]
    rw [hexp] at hmul
    have hsq : 0 ≤ ofNat k * (u * u) :=
      mul_nonneg (ofNat_le_ofNat.mpr (Nat.zero_le k)) (sq_nonneg u)
    have hle : 1 + (ofNat k * u + u) ≤ (1 + (ofNat k * u + u)) + ofNat k * (u * u) := by
      calc 1 + (ofNat k * u + u) = (1 + (ofNat k * u + u)) + 0 := (add_zero _).symm
        _ ≤ (1 + (ofNat k * u + u)) + ofNat k * (u * u) := add_le_add_left hsq _
    exact le_trans hle hmul

theorem archimedean (x : RatQ) : ∃ n : Nat, 0 < n ∧ x < ofNat n := by
  induction x using Quot.ind with
  | _ a =>
    refine ⟨a.num.natAbs + 1, Nat.succ_pos _, ?_⟩
    show PreRat.lt a (PreRat.ofNat (a.num.natAbs + 1))
    unfold PreRat.lt PreRat.ofNat PreRat.ofInt
    have hd : (1 : Int) ≤ (a.den : Int) := Int.ofNat_le.mpr a.den_pos
    have hnum : a.num ≤ (a.num.natAbs : Int) := Int.le_natAbs
    have hmul : ((a.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((a.num.natAbs + 1 : Nat) : Int) * (a.den : Int) := by
      have hpos : (0 : Int) ≤ ((a.num.natAbs + 1 : Nat) : Int) := Int.natCast_nonneg _
      have := Int.mul_le_mul_of_nonneg_left hd hpos
      exact this
    simp only [Int.mul_one] at hmul ⊢
    omega

theorem exists_inv_lt {ε : RatQ} (hε : 0 < ε) : ∃ n : Nat, 0 < n ∧ 1 / ofNat n < ε := by
  rcases archimedean (1 / ε) with ⟨n, hn, hlt⟩
  refine ⟨n, hn, ?_⟩
  have hnpos : (0 : RatQ) < ofNat n := ofNat_pos hn
  have h1 : 1 < ofNat n * ε := by
    have := mul_lt_mul_of_pos_right hlt hε
    rwa [div_mul_cancel 1 (ne_of_gt hε)] at this
  have h2 := mul_lt_mul_of_pos_left h1 (inv_pos hnpos)
  rw [mul_one, ← mul_assoc, inv_mul_cancel (ne_of_gt hnpos), one_mul] at h2
  rwa [div_eq_mul_inv, one_mul]

end RatQ
end PhysicsPack
