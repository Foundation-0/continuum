-- SPDX-License-Identifier: Apache-2.0
-- W1c: Parametric all-flux clone-splitting Kirchhoff & boundary-current invariance
-- and parametric series/parallel logarithmic-moment cumulant identities with
-- exact-rational (-1, 0, +1) instantiation over a pure-Init constructive Q model.
-- Pure Init Lean 4.36.0 (0 Mathlib, 0 Classical.choice, 0 sorry).

namespace WallBreakerA

-- ==========================================================================
-- Part 0: Pure-Init Ordered Characteristic-0 Field & Constructive Q Model
-- ==========================================================================

/-- Minimal ordered field interface (satisfied by `R` and by the constructive
    rational model `qField` below, proving satisfiability without Classical.choice). -/
structure OrderedCharZeroField where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  lt : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_add_left : ∀ a b c, lt b c → lt (add a b) (add a c)
  lt_mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  lt_total : ∀ a b, lt a b ∨ a = b ∨ lt b a

def OrderedCharZeroField.sub (F : OrderedCharZeroField) (a b : F.R) : F.R :=
  F.add a (F.neg b)

def OrderedCharZeroField.le (F : OrderedCharZeroField) (a b : F.R) : Prop :=
  F.lt a b ∨ a = b

def OrderedCharZeroField.ofNat (F : OrderedCharZeroField) : Nat → F.R
  | 0 => F.zero
  | k + 1 => F.add (F.ofNat k) F.one

theorem OrderedCharZeroField.add_zero (F : OrderedCharZeroField) (a : F.R) :
    F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem OrderedCharZeroField.neg_add (F : OrderedCharZeroField) (a : F.R) :
    F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg]

theorem OrderedCharZeroField.mul_one (F : OrderedCharZeroField) (a : F.R) :
    F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem OrderedCharZeroField.right_distrib (F : OrderedCharZeroField) (a b c : F.R) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem OrderedCharZeroField.add_right_cancel (F : OrderedCharZeroField) (a b c : F.R)
    (h : F.add a c = F.add b c) : a = b := by
  have h1 := congrArg (fun x => F.add x (F.neg c)) h
  rw [F.add_assoc, F.add_neg, F.add_zero, F.add_assoc, F.add_neg, F.add_zero] at h1
  exact h1

theorem OrderedCharZeroField.mul_zero (F : OrderedCharZeroField) (a : F.R) :
    F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add F.zero (F.mul a F.zero) := by
    rw [← F.left_distrib, F.zero_add, F.zero_add]
  exact F.add_right_cancel (F.mul a F.zero) F.zero (F.mul a F.zero) h

theorem OrderedCharZeroField.zero_mul (F : OrderedCharZeroField) (a : F.R) :
    F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem OrderedCharZeroField.neg_unique (F : OrderedCharZeroField) (a b : F.R)
    (h : F.add a b = F.zero) : b = F.neg a := by
  have h1 : F.add b a = F.add (F.neg a) a := by
    rw [F.add_comm b a, h, F.neg_add]
  exact F.add_right_cancel b (F.neg a) a h1

theorem OrderedCharZeroField.neg_zero (F : OrderedCharZeroField) :
    F.neg F.zero = F.zero := by
  have h : F.add F.zero F.zero = F.zero := F.zero_add F.zero
  exact (F.neg_unique F.zero F.zero h).symm

theorem OrderedCharZeroField.neg_neg (F : OrderedCharZeroField) (a : F.R) :
    F.neg (F.neg a) = a := by
  exact (F.neg_unique (F.neg a) a (F.neg_add a)).symm

theorem OrderedCharZeroField.neg_add_distrib (F : OrderedCharZeroField) (a b : F.R) :
    F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have h : F.add (F.add a b) (F.add (F.neg a) (F.neg b)) = F.zero := by
    rw [F.add_assoc, ← F.add_assoc b (F.neg a) (F.neg b), F.add_comm b (F.neg a),
        F.add_assoc (F.neg a) b (F.neg b), F.add_neg, F.add_zero, F.add_neg]
  exact (F.neg_unique (F.add a b) (F.add (F.neg a) (F.neg b)) h).symm

theorem OrderedCharZeroField.mul_neg (F : OrderedCharZeroField) (a b : F.R) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul a (F.neg b)) = F.zero := by
    rw [← F.left_distrib, F.add_neg, F.mul_zero]
  exact F.neg_unique (F.mul a b) (F.mul a (F.neg b)) h

theorem OrderedCharZeroField.neg_mul (F : OrderedCharZeroField) (a b : F.R) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem OrderedCharZeroField.inv_mul_cancel (F : OrderedCharZeroField) (a : F.R)
    (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

theorem OrderedCharZeroField.sub_self (F : OrderedCharZeroField) (a : F.R) :
    F.sub a a = F.zero := by
  exact F.add_neg a

theorem OrderedCharZeroField.lt_add_right (F : OrderedCharZeroField) (a b c : F.R)
    (h : F.lt a b) : F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.lt_add_left c a b h

theorem OrderedCharZeroField.neg_pos_of_lt_zero (F : OrderedCharZeroField) (a : F.R)
    (h : F.lt a F.zero) : F.lt F.zero (F.neg a) := by
  have h1 := F.lt_add_left (F.neg a) a F.zero h
  rw [F.neg_add, F.add_zero] at h1
  exact h1

theorem OrderedCharZeroField.neg_lt_zero_of_pos (F : OrderedCharZeroField) (a : F.R)
    (h : F.lt F.zero a) : F.lt (F.neg a) F.zero := by
  have h1 := F.lt_add_left (F.neg a) F.zero a h
  rw [F.add_zero, F.neg_add] at h1
  exact h1

theorem OrderedCharZeroField.lt_of_sub_pos (F : OrderedCharZeroField) (a b : F.R)
    (h : F.lt F.zero (F.sub b a)) : F.lt a b := by
  have h1 := F.lt_add_right F.zero (F.sub b a) a h
  unfold OrderedCharZeroField.sub at h1
  rw [F.zero_add, F.add_assoc, F.neg_add, F.add_zero] at h1
  exact h1

theorem OrderedCharZeroField.ofNat_pos (F : OrderedCharZeroField) (m : Nat) (hm : 1 ≤ m) :
    F.lt F.zero (F.ofNat m) := by
  induction m with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hm)
  | succ k ih =>
    cases k with
    | zero =>
      change F.lt F.zero (F.add F.zero F.one)
      rw [F.zero_add]
      exact F.zero_lt_one
    | succ j =>
      have hk := ih (Nat.succ_le_succ (Nat.zero_le j))
      change F.lt F.zero (F.add (F.ofNat (j + 1)) F.one)
      have hstep : F.lt (F.ofNat (j + 1)) (F.add (F.ofNat (j + 1)) F.one) := by
        have h1 := F.lt_add_left (F.ofNat (j + 1)) F.zero F.one F.zero_lt_one
        rw [F.add_zero] at h1
        exact h1
      exact F.lt_trans F.zero (F.ofNat (j + 1)) (F.add (F.ofNat (j + 1)) F.one) hk hstep

theorem OrderedCharZeroField.ofNat_ne_zero (F : OrderedCharZeroField) (m : Nat) (hm : 1 ≤ m) :
    F.ofNat m ≠ F.zero := by
  intro heq
  have hpos := F.ofNat_pos m hm
  rw [heq] at hpos
  exact F.lt_irrefl F.zero hpos

theorem OrderedCharZeroField.ne_zero_of_pos (F : OrderedCharZeroField) (a : F.R)
    (ha : F.lt F.zero a) : a ≠ F.zero := by
  intro heq
  rw [heq] at ha
  exact F.lt_irrefl F.zero ha

theorem OrderedCharZeroField.inv_pos_of_pos (F : OrderedCharZeroField) (a : F.R)
    (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  have hne := F.ne_zero_of_pos a ha
  rcases F.lt_total F.zero (F.inv a) with hpos | heq | hneg
  · exact hpos
  · have hmul := F.mul_inv_cancel a hne
    rw [← heq, F.mul_zero] at hmul
    have h1 := F.zero_lt_one
    rw [← hmul] at h1
    exact False.elim (F.lt_irrefl F.zero h1)
  · have hnp : F.lt F.zero (F.neg (F.inv a)) := F.neg_pos_of_lt_zero (F.inv a) hneg
    have hprod : F.lt F.zero (F.mul a (F.neg (F.inv a))) := F.lt_mul_pos a (F.neg (F.inv a)) ha hnp
    rw [F.mul_neg, F.mul_inv_cancel a hne] at hprod
    have hneg1 : F.lt (F.neg F.one) F.zero := F.neg_lt_zero_of_pos F.one F.zero_lt_one
    exact False.elim (F.lt_irrefl F.zero (F.lt_trans F.zero (F.neg F.one) F.zero hprod hneg1))

theorem OrderedCharZeroField.sq_nonneg (F : OrderedCharZeroField) (a : F.R) :
    F.le F.zero (F.mul a a) := by
  rcases F.lt_total F.zero a with hpos | heq | hneg
  · exact Or.inl (F.lt_mul_pos a a hpos hpos)
  · rw [← heq, F.zero_mul]
    exact Or.inr rfl
  · have hnp := F.neg_pos_of_lt_zero a hneg
    have hprod := F.lt_mul_pos (F.neg a) (F.neg a) hnp hnp
    rw [F.neg_mul, F.mul_neg, F.neg_neg] at hprod
    exact Or.inl hprod

theorem OrderedCharZeroField.sq_pos_of_ne_zero (F : OrderedCharZeroField) (a : F.R)
    (ha : a ≠ F.zero) : F.lt F.zero (F.mul a a) := by
  rcases F.lt_total F.zero a with hpos | heq | hneg
  · exact F.lt_mul_pos a a hpos hpos
  · exact False.elim (ha heq.symm)
  · have hnp := F.neg_pos_of_lt_zero a hneg
    have hprod := F.lt_mul_pos (F.neg a) (F.neg a) hnp hnp
    rw [F.neg_mul, F.mul_neg, F.neg_neg] at hprod
    exact hprod

theorem OrderedCharZeroField.mul_nonneg (F : OrderedCharZeroField) (a b : F.R)
    (ha : F.le F.zero a) (hb : F.le F.zero b) : F.le F.zero (F.mul a b) := by
  rcases ha with hap | hae
  · rcases hb with hbp | hbe
    · exact Or.inl (F.lt_mul_pos a b hap hbp)
    · rw [← hbe, F.mul_zero]; exact Or.inr rfl
  · rw [← hae, F.zero_mul]; exact Or.inr rfl

theorem OrderedCharZeroField.add_nonneg (F : OrderedCharZeroField) (a b : F.R)
    (ha : F.le F.zero a) (hb : F.le F.zero b) : F.le F.zero (F.add a b) := by
  rcases ha with hap | hae
  · rcases hb with hbp | hbe
    · have h1 := F.lt_add_left a F.zero b hbp
      rw [F.add_zero] at h1
      exact Or.inl (F.lt_trans F.zero a (F.add a b) hap h1)
    · rw [← hbe, F.add_zero]; exact Or.inl hap
  · rw [← hae, F.zero_add]; exact hb

theorem OrderedCharZeroField.add_pos_of_pos_of_nonneg (F : OrderedCharZeroField) (a b : F.R)
    (ha : F.lt F.zero a) (hb : F.le F.zero b) : F.lt F.zero (F.add a b) := by
  rcases hb with hbp | hbe
  · have h1 := F.lt_add_left a F.zero b hbp
    rw [F.add_zero] at h1
    exact F.lt_trans F.zero a (F.add a b) ha h1
  · rw [← hbe, F.add_zero]; exact ha

theorem OrderedCharZeroField.add_pos_of_nonneg_of_pos (F : OrderedCharZeroField) (a b : F.R)
    (ha : F.le F.zero a) (hb : F.lt F.zero b) : F.lt F.zero (F.add a b) := by
  rw [F.add_comm]
  exact F.add_pos_of_pos_of_nonneg b a hb ha

-- Constructive Rational Model QFrac / QRat (0 Classical.choice)

/-- Exact unreduced rational fraction `num / den` with positive denominator `0 < den`. -/
structure QFrac where
  num : Int
  den : Nat
  hden : 0 < den

def QFrac.eqv (a b : QFrac) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

theorem QFrac.den_int_pos (a : QFrac) : (0 : Int) < Int.ofNat a.den :=
  Int.ofNat_lt.mpr a.hden

theorem QFrac.den_int_ne_zero (a : QFrac) : Int.ofNat a.den ≠ 0 := by
  intro h
  have hp := QFrac.den_int_pos a
  rw [h] at hp
  exact Int.lt_irrefl 0 hp

theorem QFrac.eqv_refl (a : QFrac) : QFrac.eqv a a := rfl

theorem QFrac.eqv_symm (a b : QFrac) (h : QFrac.eqv a b) : QFrac.eqv b a := h.symm

theorem QFrac.eqv_trans (a b c : QFrac) (hab : QFrac.eqv a b) (hbc : QFrac.eqv b c) :
    QFrac.eqv a c := by
  unfold QFrac.eqv at hab hbc ⊢
  have h1 : (a.num * Int.ofNat c.den) * Int.ofNat b.den =
      (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den) (Int.ofNat b.den), ← Int.mul_assoc, hab]
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den), ← Int.mul_assoc, hbc]
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right (QFrac.den_int_ne_zero b) h1

def QFrac.zero : QFrac := ⟨0, 1, by omega⟩
def QFrac.one : QFrac := ⟨1, 1, by omega⟩

def QFrac.add (a b : QFrac) : QFrac :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den,
   a.den * b.den,
   Nat.mul_pos a.hden b.hden⟩

def QFrac.neg (a : QFrac) : QFrac :=
  ⟨-a.num, a.den, a.hden⟩

def QFrac.mul (a b : QFrac) : QFrac :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def QFrac.inv (a : QFrac) : QFrac :=
  match a.num with
  | Int.ofNat 0 => ⟨0, 1, by omega⟩
  | Int.ofNat (k + 1) => ⟨Int.ofNat a.den, k + 1, by omega⟩
  | Int.negSucc k => ⟨-(Int.ofNat a.den), k + 1, by omega⟩

def QFrac.lt (a b : QFrac) : Prop :=
  a.num * Int.ofNat b.den < b.num * Int.ofNat a.den

theorem ofNat_mul_eq (m n : Nat) : Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := rfl

theorem QFrac.add_resp_left (a a' b : QFrac) (ha : QFrac.eqv a a') :
    QFrac.eqv (QFrac.add a b) (QFrac.add a' b) := by
  unfold QFrac.eqv at ha ⊢
  unfold QFrac.add
  have h1 : Int.ofNat (a'.den * b.den) = Int.ofNat a'.den * Int.ofNat b.den := ofNat_mul_eq a'.den b.den
  have h2 : Int.ofNat (a.den * b.den) = Int.ofNat a.den * Int.ofNat b.den := ofNat_mul_eq a.den b.den
  rw [h1, h2, Int.add_mul, Int.add_mul]
  have ht1 : (a.num * Int.ofNat b.den) * (Int.ofNat a'.den * Int.ofNat b.den) =
      (a'.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat b.den) := by
    rw [← Int.mul_assoc, Int.mul_assoc a.num (Int.ofNat b.den) (Int.ofNat a'.den),
        Int.mul_comm (Int.ofNat b.den) (Int.ofNat a'.den), ← Int.mul_assoc, ha]
    rw [Int.mul_assoc a'.num (Int.ofNat a.den) (Int.ofNat b.den),
        Int.mul_comm (Int.ofNat a.den) (Int.ofNat b.den), ← Int.mul_assoc, Int.mul_assoc,
        Int.mul_comm (Int.ofNat a.den) (Int.ofNat b.den)]
  have ht2 : (b.num * Int.ofNat a.den) * (Int.ofNat a'.den * Int.ofNat b.den) =
      (b.num * Int.ofNat a'.den) * (Int.ofNat a.den * Int.ofNat b.den) := by
    rw [← Int.mul_assoc, Int.mul_assoc b.num (Int.ofNat a.den) (Int.ofNat a'.den),
        Int.mul_comm (Int.ofNat a.den) (Int.ofNat a'.den), ← Int.mul_assoc, Int.mul_assoc]
  rw [ht1, ht2]

theorem QFrac.add_comm_eqv (a b : QFrac) : QFrac.eqv (QFrac.add a b) (QFrac.add b a) := by
  change (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat (b.den * a.den) =
    (b.num * Int.ofNat a.den + a.num * Int.ofNat b.den) * Int.ofNat (a.den * b.den)
  rw [Int.add_comm (a.num * Int.ofNat b.den), Nat.mul_comm b.den a.den]

theorem QFrac.add_resp_right (a b b' : QFrac) (hb : QFrac.eqv b b') :
    QFrac.eqv (QFrac.add a b) (QFrac.add a b') :=
  QFrac.eqv_trans _ _ _ (QFrac.add_comm_eqv a b)
    (QFrac.eqv_trans _ _ _ (QFrac.add_resp_left b b' a hb) (QFrac.add_comm_eqv b' a))

theorem QFrac.neg_resp (a a' : QFrac) (ha : QFrac.eqv a a') :
    QFrac.eqv (QFrac.neg a) (QFrac.neg a') := by
  unfold QFrac.eqv at ha ⊢
  unfold QFrac.neg
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem QFrac.mul_resp_left (a a' b : QFrac) (ha : QFrac.eqv a a') :
    QFrac.eqv (QFrac.mul a b) (QFrac.mul a' b) := by
  unfold QFrac.eqv at ha ⊢
  unfold QFrac.mul
  have h1 : Int.ofNat (a'.den * b.den) = Int.ofNat a'.den * Int.ofNat b.den := ofNat_mul_eq a'.den b.den
  have h2 : Int.ofNat (a.den * b.den) = Int.ofNat a.den * Int.ofNat b.den := ofNat_mul_eq a.den b.den
  rw [h1, h2]
  rw [← Int.mul_assoc, Int.mul_assoc a.num b.num (Int.ofNat a'.den),
      Int.mul_comm b.num (Int.ofNat a'.den), ← Int.mul_assoc, ha]
  rw [Int.mul_assoc a'.num (Int.ofNat a.den) b.num,
      Int.mul_comm (Int.ofNat a.den) b.num, ← Int.mul_assoc, Int.mul_assoc]

theorem QFrac.mul_comm_eqv (a b : QFrac) : QFrac.eqv (QFrac.mul a b) (QFrac.mul b a) := by
  change (a.num * b.num) * Int.ofNat (b.den * a.den) = (b.num * a.num) * Int.ofNat (a.den * b.den)
  rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]

theorem QFrac.mul_resp_right (a b b' : QFrac) (hb : QFrac.eqv b b') :
    QFrac.eqv (QFrac.mul a b) (QFrac.mul a b') :=
  QFrac.eqv_trans _ _ _ (QFrac.mul_comm_eqv a b)
    (QFrac.eqv_trans _ _ _ (QFrac.mul_resp_left b b' a hb) (QFrac.mul_comm_eqv b' a))

theorem QFrac.inv_resp (a b : QFrac) (hab : QFrac.eqv a b) :
    QFrac.eqv (QFrac.inv a) (QFrac.inv b) := by
  unfold QFrac.eqv at hab
  have ha_pos := QFrac.den_int_pos a
  have hb_pos := QFrac.den_int_pos b
  unfold QFrac.inv
  cases hna : a.num with
  | ofNat m =>
    cases m with
    | zero =>
      rw [hna] at hab
      change 0 * Int.ofNat b.den = b.num * Int.ofNat a.den at hab
      rw [Int.zero_mul] at hab
      cases hnb : b.num with
      | ofNat n =>
        cases n with
        | zero => rfl
        | succ k =>
          rw [hnb] at hab
          have hgt : (0 : Int) < Int.ofNat (k + 1) * Int.ofNat a.den :=
            Int.mul_pos (Int.ofNat_lt.mpr (Nat.zero_lt_succ k)) ha_pos
          rw [← hab] at hgt
          exact False.elim (Int.lt_irrefl 0 hgt)
      | negSucc k =>
        rw [hnb] at hab
        have hgt : (0 : Int) < Int.ofNat (k + 1) * Int.ofNat a.den :=
          Int.mul_pos (Int.ofNat_lt.mpr (Nat.zero_lt_succ k)) ha_pos
        have hns : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
        rw [hns, Int.neg_mul] at hab
        have h0 : Int.ofNat (k + 1) * Int.ofNat a.den = 0 := by
          have hneg := congrArg Neg.neg hab
          rw [Int.neg_zero, Int.neg_neg] at hneg
          exact hneg.symm
        rw [h0] at hgt
        exact False.elim (Int.lt_irrefl 0 hgt)
    | succ j =>
      rw [hna] at hab
      have hgt_l : (0 : Int) < Int.ofNat (j + 1) * Int.ofNat b.den :=
        Int.mul_pos (Int.ofNat_lt.mpr (Nat.zero_lt_succ j)) hb_pos
      cases hnb : b.num with
      | ofNat n =>
        cases n with
        | zero =>
          rw [hnb] at hab
          change Int.ofNat (j + 1) * Int.ofNat b.den = 0 * Int.ofNat a.den at hab
          rw [Int.zero_mul] at hab
          rw [hab] at hgt_l
          exact False.elim (Int.lt_irrefl 0 hgt_l)
        | succ k =>
          rw [hnb] at hab
          unfold QFrac.eqv
          rw [Int.mul_comm (Int.ofNat a.den) (Int.ofNat (k + 1)),
              Int.mul_comm (Int.ofNat b.den) (Int.ofNat (j + 1))]
          exact hab.symm
      | negSucc k =>
        rw [hnb] at hab
        have hgt_r : (0 : Int) < Int.ofNat (k + 1) * Int.ofNat a.den :=
          Int.mul_pos (Int.ofNat_lt.mpr (Nat.zero_lt_succ k)) ha_pos
        have hns : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
        rw [hns, Int.neg_mul] at hab
        have hneg_r : -(Int.ofNat (k + 1) * Int.ofNat a.den) < 0 := by
          have h := Int.add_lt_add_left hgt_r (-(Int.ofNat (k + 1) * Int.ofNat a.den))
          rw [Int.add_zero, Int.add_left_neg] at h
          exact h
        rw [← hab] at hneg_r
        exact False.elim (Int.lt_irrefl 0 (Int.lt_trans hgt_l hneg_r))
  | negSucc j =>
    rw [hna] at hab
    have hgt_l : (0 : Int) < Int.ofNat (j + 1) * Int.ofNat b.den :=
      Int.mul_pos (Int.ofNat_lt.mpr (Nat.zero_lt_succ j)) hb_pos
    have hnsj : Int.negSucc j = -(Int.ofNat (j + 1)) := rfl
    rw [hnsj, Int.neg_mul] at hab
    cases hnb : b.num with
    | ofNat n =>
      cases n with
      | zero =>
        rw [hnb] at hab
        change -(Int.ofNat (j + 1) * Int.ofNat b.den) = 0 * Int.ofNat a.den at hab
        rw [Int.zero_mul] at hab
        have h0 : Int.ofNat (j + 1) * Int.ofNat b.den = 0 := by
          have hneg := congrArg Neg.neg hab
          rw [Int.neg_zero, Int.neg_neg] at hneg
          exact hneg
        rw [h0] at hgt_l
        exact False.elim (Int.lt_irrefl 0 hgt_l)
      | succ k =>
        rw [hnb] at hab
        have hgt_r : (0 : Int) < Int.ofNat (k + 1) * Int.ofNat a.den :=
          Int.mul_pos (Int.ofNat_lt.mpr (Nat.zero_lt_succ k)) ha_pos
        have hneg_l : -(Int.ofNat (j + 1) * Int.ofNat b.den) < 0 := by
          have h := Int.add_lt_add_left hgt_l (-(Int.ofNat (j + 1) * Int.ofNat b.den))
          rw [Int.add_zero, Int.add_left_neg] at h
          exact h
        rw [hab] at hneg_l
        exact False.elim (Int.lt_irrefl 0 (Int.lt_trans hgt_r hneg_l))
    | negSucc k =>
      rw [hnb] at hab
      unfold QFrac.eqv
      have hnsk : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
      rw [hnsk, Int.neg_mul] at hab
      have hpos_eq : Int.ofNat (j + 1) * Int.ofNat b.den = Int.ofNat (k + 1) * Int.ofNat a.den := by
        have hneg := congrArg Neg.neg hab
        rw [Int.neg_neg, Int.neg_neg] at hneg
        exact hneg
      rw [Int.neg_mul, Int.neg_mul, Int.mul_comm (Int.ofNat a.den) (Int.ofNat (k + 1)),
          Int.mul_comm (Int.ofNat b.den) (Int.ofNat (j + 1)), hpos_eq]

theorem QFrac.lt_resp_left (a a' b : QFrac) (ha : QFrac.eqv a a') (hlt : QFrac.lt a b) :
    QFrac.lt a' b := by
  unfold QFrac.eqv at ha
  unfold QFrac.lt at hlt ⊢
  have h1 : (a.num * Int.ofNat b.den) * Int.ofNat a'.den <
      (b.num * Int.ofNat a.den) * Int.ofNat a'.den :=
    Int.mul_lt_mul_of_pos_right hlt (QFrac.den_int_pos a')
  have hL : (a.num * Int.ofNat b.den) * Int.ofNat a'.den =
      (a'.num * Int.ofNat b.den) * Int.ofNat a.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat a'.den), ← Int.mul_assoc, ha]
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat b.den), ← Int.mul_assoc]
  have hR : (b.num * Int.ofNat a.den) * Int.ofNat a'.den =
      (b.num * Int.ofNat a'.den) * Int.ofNat a.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat a'.den), ← Int.mul_assoc]
  rw [hL, hR] at h1
  have hnn : (0 : Int) ≤ Int.ofNat a.den := by
    have := QFrac.den_int_pos a
    omega
  exact Int.lt_of_mul_lt_mul_right h1 hnn

theorem QFrac.lt_resp_right (a b b' : QFrac) (hb : QFrac.eqv b b') (hlt : QFrac.lt a b) :
    QFrac.lt a b' := by
  unfold QFrac.eqv at hb
  unfold QFrac.lt at hlt ⊢
  have h1 : (a.num * Int.ofNat b.den) * Int.ofNat b'.den <
      (b.num * Int.ofNat a.den) * Int.ofNat b'.den :=
    Int.mul_lt_mul_of_pos_right hlt (QFrac.den_int_pos b')
  have hL : (a.num * Int.ofNat b.den) * Int.ofNat b'.den =
      (a.num * Int.ofNat b'.den) * Int.ofNat b.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat b'.den), ← Int.mul_assoc]
  have hR : (b.num * Int.ofNat a.den) * Int.ofNat b'.den =
      (b'.num * Int.ofNat a.den) * Int.ofNat b.den := by
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat b'.den), ← Int.mul_assoc, hb]
    rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den), ← Int.mul_assoc]
  rw [hL, hR] at h1
  have hnn : (0 : Int) ≤ Int.ofNat b.den := by
    have := QFrac.den_int_pos b
    omega
  exact Int.lt_of_mul_lt_mul_right h1 hnn

/-- Pure-`Init` constructive rational numbers `Q` as `Quot QFrac.eqv` (0 `Classical.choice`). -/
abbrev QRat : Type := Quot QFrac.eqv

def QRat.mk (n : Int) (d : Nat) (hd : 0 < d) : QRat :=
  Quot.mk QFrac.eqv ⟨n, d, hd⟩

theorem qrat_exact (a b : QFrac)
    (h : Quot.mk QFrac.eqv a = Quot.mk QFrac.eqv b) : QFrac.eqv a b := by
  let f : QRat → Prop := Quot.lift (fun x => QFrac.eqv a x) (by
    intro x y hxy
    exact propext ⟨fun hax => QFrac.eqv_trans a x y hax hxy,
                   fun hay => QFrac.eqv_trans a y x hay (QFrac.eqv_symm x y hxy)⟩)
  have ha : f (Quot.mk QFrac.eqv a) := QFrac.eqv_refl a
  rw [h] at ha
  exact ha

def QRat.zero : QRat := Quot.mk QFrac.eqv QFrac.zero
def QRat.one : QRat := Quot.mk QFrac.eqv QFrac.one

def QRat.add : QRat → QRat → QRat :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk QFrac.eqv (QFrac.add a b))
      (fun b b' hb => Quot.sound (QFrac.add_resp_right a b b' hb)))
    (fun a a' ha => funext (fun y => by
      induction y using Quot.ind with
      | _ b => exact Quot.sound (QFrac.add_resp_left a a' b ha)))

def QRat.neg : QRat → QRat :=
  Quot.lift (fun a => Quot.mk QFrac.eqv (QFrac.neg a))
    (fun a a' ha => Quot.sound (QFrac.neg_resp a a' ha))

def QRat.mul : QRat → QRat → QRat :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk QFrac.eqv (QFrac.mul a b))
      (fun b b' hb => Quot.sound (QFrac.mul_resp_right a b b' hb)))
    (fun a a' ha => funext (fun y => by
      induction y using Quot.ind with
      | _ b => exact Quot.sound (QFrac.mul_resp_left a a' b ha)))

def QRat.inv : QRat → QRat :=
  Quot.lift (fun a => Quot.mk QFrac.eqv (QFrac.inv a))
    (fun a a' ha => Quot.sound (QFrac.inv_resp a a' ha))

def QRat.lt : QRat → QRat → Prop :=
  Quot.lift
    (fun a => Quot.lift (fun b => QFrac.lt a b)
      (fun b b' hb => propext ⟨QFrac.lt_resp_right a b b' hb,
                               QFrac.lt_resp_right a b' b (QFrac.eqv_symm b b' hb)⟩))
    (fun a a' ha => funext (fun y => by
      induction y using Quot.ind with
      | _ b => exact propext ⟨QFrac.lt_resp_left a a' b ha,
                              QFrac.lt_resp_left a' a b (QFrac.eqv_symm a a' ha)⟩))

/-- Constructive rational field `qField : OrderedCharZeroField`, proving satisfiability
    of `OrderedCharZeroField` without `Classical.choice`. -/
def qField : OrderedCharZeroField where
  R := QRat
  zero := QRat.zero
  one := QRat.one
  add := QRat.add
  neg := QRat.neg
  mul := QRat.mul
  inv := QRat.inv
  lt := QRat.lt
  add_comm := by
    intro x y
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => exact Quot.sound (QFrac.add_comm_eqv a b)
  add_assoc := by
    intro x y z
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          apply Quot.sound
          change ((a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat c.den +
            c.num * Int.ofNat (a.den * b.den)) * Int.ofNat (a.den * (b.den * c.den)) =
            (a.num * Int.ofNat (b.den * c.den) +
            (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) * Int.ofNat a.den) *
            Int.ofNat (a.den * b.den * c.den)
          have h1 : Int.ofNat (a.den * (b.den * c.den)) =
              Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den) := by
            rw [ofNat_mul_eq, ofNat_mul_eq]
          have h2 : Int.ofNat (a.den * b.den) = Int.ofNat a.den * Int.ofNat b.den := ofNat_mul_eq a.den b.den
          have h3 : Int.ofNat (b.den * c.den) = Int.ofNat b.den * Int.ofNat c.den := ofNat_mul_eq b.den c.den
          have h4 : Int.ofNat (a.den * b.den * c.den) =
              (Int.ofNat a.den * Int.ofNat b.den) * Int.ofNat c.den := by
            rw [ofNat_mul_eq, ofNat_mul_eq]
          rw [h1, h2, h3, h4]
          have hden_eq : Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den) =
              (Int.ofNat a.den * Int.ofNat b.den) * Int.ofNat c.den := (Int.mul_assoc _ _ _).symm
          rw [hden_eq]
          apply congrArg (fun t => t * ((Int.ofNat a.den * Int.ofNat b.den) * Int.ofNat c.den))
          rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.add_assoc]
          rw [Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den),
              Int.mul_assoc c.num (Int.ofNat b.den) (Int.ofNat a.den),
              Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den)]
  zero_add := by
    intro x
    induction x using Quot.ind with
    | _ a =>
      apply Quot.sound
      change (0 * Int.ofNat a.den + a.num * 1) * Int.ofNat a.den =
        a.num * Int.ofNat (1 * a.den)
      rw [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]
  add_neg := by
    intro x
    induction x using Quot.ind with
    | _ a =>
      apply Quot.sound
      change (a.num * Int.ofNat a.den + (-a.num) * Int.ofNat a.den) * 1 =
        0 * Int.ofNat (a.den * a.den)
      rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
  mul_comm := by
    intro x y
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b => exact Quot.sound (QFrac.mul_comm_eqv a b)
  mul_assoc := by
    intro x y z
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          apply Quot.sound
          change (a.num * b.num * c.num) * Int.ofNat (a.den * (b.den * c.den)) =
            (a.num * (b.num * c.num)) * Int.ofNat (a.den * b.den * c.den)
          rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]
  one_mul := by
    intro x
    induction x using Quot.ind with
    | _ a =>
      apply Quot.sound
      change (1 * a.num) * Int.ofNat a.den = a.num * Int.ofNat (1 * a.den)
      rw [Int.one_mul, Nat.one_mul]
  left_distrib := by
    intro x y z
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          apply Quot.sound
          change (a.num * (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den)) *
            Int.ofNat (a.den * b.den * (a.den * c.den)) =
            (a.num * b.num * Int.ofNat (a.den * c.den) +
            a.num * c.num * Int.ofNat (a.den * b.den)) * Int.ofNat (a.den * (b.den * c.den))
          have hd1 : Int.ofNat (a.den * b.den * (a.den * c.den)) =
              (Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den) := by
            rw [ofNat_mul_eq, ofNat_mul_eq, ofNat_mul_eq]
          have hd2 : Int.ofNat (a.den * (b.den * c.den)) =
              Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den) := by
            rw [ofNat_mul_eq, ofNat_mul_eq]
          have hd3 : Int.ofNat (a.den * b.den) = Int.ofNat a.den * Int.ofNat b.den := ofNat_mul_eq a.den b.den
          have hd4 : Int.ofNat (a.den * c.den) = Int.ofNat a.den * Int.ofNat c.den := ofNat_mul_eq a.den c.den
          rw [hd1, hd2, hd3, hd4, Int.mul_add, Int.add_mul, Int.add_mul]
          have ht1 : (a.num * (b.num * Int.ofNat c.den)) *
              ((Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den)) =
              (a.num * b.num * (Int.ofNat a.den * Int.ofNat c.den)) *
              (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by
            rw [← Int.mul_assoc a.num b.num (Int.ofNat c.den)]
            rw [Int.mul_assoc (a.num * b.num) (Int.ofNat c.den) _]
            rw [Int.mul_assoc (a.num * b.num) (Int.ofNat a.den * Int.ofNat c.den) _]
            apply congrArg (fun t => (a.num * b.num) * t)
            rw [← Int.mul_assoc (Int.ofNat c.den), Int.mul_comm (Int.ofNat c.den) (Int.ofNat a.den * Int.ofNat b.den)]
            rw [Int.mul_assoc (Int.ofNat a.den) (Int.ofNat b.den) (Int.ofNat c.den)]
            rw [Int.mul_comm (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) (Int.ofNat a.den * Int.ofNat c.den)]
          have ht2 : (a.num * (c.num * Int.ofNat b.den)) *
              ((Int.ofNat a.den * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den)) =
              (a.num * c.num * (Int.ofNat a.den * Int.ofNat b.den)) *
              (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by
            rw [← Int.mul_assoc a.num c.num (Int.ofNat b.den)]
            rw [Int.mul_assoc (a.num * c.num) (Int.ofNat b.den) _]
            rw [Int.mul_assoc (a.num * c.num) (Int.ofNat a.den * Int.ofNat b.den) _]
            apply congrArg (fun t => (a.num * c.num) * t)
            rw [Int.mul_comm (Int.ofNat a.den * Int.ofNat b.den) (Int.ofNat a.den * Int.ofNat c.den)]
            rw [← Int.mul_assoc (Int.ofNat b.den)]
            rw [Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den * Int.ofNat c.den)]
            rw [Int.mul_assoc (Int.ofNat a.den) (Int.ofNat c.den) (Int.ofNat b.den)]
            rw [Int.mul_comm (Int.ofNat c.den) (Int.ofNat b.den)]
            rw [Int.mul_comm (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) (Int.ofNat a.den * Int.ofNat b.den)]
          rw [ht1, ht2]
  mul_inv_cancel := by
    intro x
    induction x using Quot.ind with
    | _ a =>
      intro hne
      have hnum_ne : a.num ≠ 0 := by
        intro hz
        apply hne
        apply Quot.sound
        change a.num * 1 = 0 * Int.ofNat a.den
        rw [hz, Int.zero_mul, Int.zero_mul]
      apply Quot.sound
      rcases a with ⟨anum, aden, ahden⟩
      cases anum with
      | ofNat m =>
        cases m with
        | zero => exact False.elim (hnum_ne rfl)
        | succ k =>
          change (Int.ofNat (k + 1) * Int.ofNat aden) * 1 = 1 * Int.ofNat (aden * (k + 1))
          rw [Int.mul_one, Int.one_mul, ofNat_mul_eq, Int.mul_comm]
      | negSucc k =>
        change (Int.negSucc k * (-Int.ofNat aden)) * 1 = 1 * Int.ofNat (aden * (k + 1))
        have hns : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
        rw [hns, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_one, Int.one_mul,
            ofNat_mul_eq, Int.mul_comm]
  zero_lt_one := by
    unfold QRat.lt QRat.zero QRat.one QFrac.lt QFrac.zero QFrac.one
    decide
  lt_irrefl := by
    intro x
    induction x using Quot.ind with
    | _ a =>
      intro h
      unfold QRat.lt QFrac.lt at h
      exact Int.lt_irrefl _ h
  lt_trans := by
    intro x y z
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          intro hab hbc
          unfold QRat.lt QFrac.lt at hab hbc ⊢
          have h1 := Int.mul_lt_mul_of_pos_right hab (QFrac.den_int_pos c)
          have h2 := Int.mul_lt_mul_of_pos_right hbc (QFrac.den_int_pos a)
          have hmid : (b.num * Int.ofNat a.den) * Int.ofNat c.den =
              (b.num * Int.ofNat c.den) * Int.ofNat a.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den), ← Int.mul_assoc]
          rw [hmid] at h1
          have hlt := Int.lt_trans h1 h2
          have hL : (a.num * Int.ofNat b.den) * Int.ofNat c.den =
              (a.num * Int.ofNat c.den) * Int.ofNat b.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat c.den), ← Int.mul_assoc]
          have hR : (c.num * Int.ofNat b.den) * Int.ofNat a.den =
              (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den), ← Int.mul_assoc]
          rw [hL, hR] at hlt
          have hnn : (0 : Int) ≤ Int.ofNat b.den := Int.le_of_lt (QFrac.den_int_pos b)
          exact Int.lt_of_mul_lt_mul_right hlt hnn
  lt_add_left := by
    intro x y z
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        induction z using Quot.ind with
        | _ c =>
          intro hbc
          unfold QRat.lt QFrac.lt at hbc ⊢
          change (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat (a.den * c.den) <
            (a.num * Int.ofNat c.den + c.num * Int.ofNat a.den) * Int.ofNat (a.den * b.den)
          have hd1 : Int.ofNat (a.den * c.den) = Int.ofNat a.den * Int.ofNat c.den := ofNat_mul_eq a.den c.den
          have hd2 : Int.ofNat (a.den * b.den) = Int.ofNat a.den * Int.ofNat b.den := ofNat_mul_eq a.den b.den
          rw [hd1, hd2, Int.add_mul, Int.add_mul]
          have hsame : (a.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat c.den) =
              (a.num * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat b.den) := by
            rw [Int.mul_assoc, Int.mul_assoc]
            apply congrArg (fun t => a.num * t)
            rw [← Int.mul_assoc, Int.mul_comm (Int.ofNat b.den) (Int.ofNat a.den), Int.mul_assoc]
            rw [← Int.mul_assoc (Int.ofNat c.den), Int.mul_comm (Int.ofNat c.den) (Int.ofNat a.den),
                Int.mul_assoc, Int.mul_comm (Int.ofNat c.den) (Int.ofNat b.den)]
          rw [hsame]
          have hsq : (0 : Int) < Int.ofNat a.den * Int.ofNat a.den :=
            Int.mul_pos (QFrac.den_int_pos a) (QFrac.den_int_pos a)
          have hstep := Int.mul_lt_mul_of_pos_right hbc hsq
          have hL : (b.num * Int.ofNat a.den) * (Int.ofNat a.den * Int.ofNat c.den) =
              (b.num * Int.ofNat c.den) * (Int.ofNat a.den * Int.ofNat a.den) := by
            rw [Int.mul_assoc, Int.mul_assoc]
            apply congrArg (fun t => b.num * t)
            rw [← Int.mul_assoc (Int.ofNat a.den), Int.mul_comm (Int.ofNat a.den * Int.ofNat a.den) (Int.ofNat c.den)]
          have hR : (c.num * Int.ofNat a.den) * (Int.ofNat a.den * Int.ofNat b.den) =
              (c.num * Int.ofNat b.den) * (Int.ofNat a.den * Int.ofNat a.den) := by
            rw [Int.mul_assoc, Int.mul_assoc]
            apply congrArg (fun t => c.num * t)
            rw [← Int.mul_assoc (Int.ofNat a.den), Int.mul_comm (Int.ofNat a.den * Int.ofNat a.den) (Int.ofNat b.den)]
          rw [hL, hR]
          exact Int.add_lt_add_left hstep _
  lt_mul_pos := by
    intro x y
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        intro ha hb
        change (0 : Int) * Int.ofNat a.den < a.num * 1 at ha
        change (0 : Int) * Int.ofNat b.den < b.num * 1 at hb
        change (0 : Int) * Int.ofNat (a.den * b.den) < (a.num * b.num) * 1
        rw [Int.zero_mul, Int.mul_one] at ha hb ⊢
        exact Int.mul_pos ha hb
  lt_total := by
    intro x y
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        unfold QRat.lt QFrac.lt
        rcases Int.lt_trichotomy (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den) with hlt | heq | hgt
        · exact Or.inl hlt
        · exact Or.inr (Or.inl (Quot.sound heq))
        · exact Or.inr (Or.inr hgt)

-- ==========================================================================
-- Part 1: Parametric All-Flux Clone-Splitting Kirchhoff & Boundary Invariance
-- ==========================================================================

/-- Sum of `m` identical copies of `x` in any `OrderedCharZeroField` (total current
    summed over `m` parallel clones of an interior subgraph). -/
def cloneSumF (F : OrderedCharZeroField) : Nat → F.R → F.R
  | 0, _ => F.zero
  | k + 1, x => F.add x (cloneSumF F k x)

/-- Exact identity: `cloneSumF F m x = ofNat m * x` for all `m : Nat` and `x : F.R`. -/
theorem w1c_cloneSumF_eq_mul (F : OrderedCharZeroField) (m : Nat) (x : F.R) :
    cloneSumF F m x = F.mul (F.ofNat m) x := by
  induction m with
  | zero =>
    change F.zero = F.mul F.zero x
    rw [F.zero_mul]
  | succ k ih =>
    unfold cloneSumF OrderedCharZeroField.ofNat
    rw [ih, F.right_distrib, F.one_mul, F.add_comm]

/-- Kirchhoff nodal current residual at an interior vertex with potential `u0`
    incident to edges `(v_i, w_i)` under an arbitrary nonlinear edge-flux law `phi`:
    `sum_i w_i * phi(v_i - u0)`. -/
def kirchhoffResidual (F : OrderedCharZeroField) (phi : F.R → F.R) (u0 : F.R) :
    List (F.R × F.R) → F.R
  | [] => F.zero
  | (v_i, w_i) :: rest =>
    F.add (F.mul w_i (phi (F.sub v_i u0))) (kirchhoffResidual F phi u0 rest)

/-- Scale every edge conductance weight `w_i` by factor `s` (e.g. `s = 1 / m`). -/
def scaleEdges (F : OrderedCharZeroField) (s : F.R) :
    List (F.R × F.R) → List (F.R × F.R)
  | [] => []
  | (v_i, w_i) :: rest => (v_i, F.mul w_i s) :: scaleEdges F s rest

/-- Single-edge boundary current injected at terminal `v_i` into interior node `u0`
    across weight `w_i` under arbitrary nonlinear flux law `phi`: `w_i * phi(v_i - u0)`. -/
def boundaryCurrent (F : OrderedCharZeroField) (phi : F.R → F.R) (v_i u0 w_i : F.R) : F.R :=
  F.mul w_i (phi (F.sub v_i u0))

/-- Total current leaving boundary port `v_b` across a list of incident interior
    nodes & weights `(u_j, w_j)` under arbitrary nonlinear flux law `phi`. -/
def portCurrent (F : OrderedCharZeroField) (phi : F.R → F.R) (v_b : F.R) :
    List (F.R × F.R) → F.R
  | [] => F.zero
  | (u_j, w_j) :: rest =>
    F.add (F.mul w_j (phi (F.sub v_b u_j))) (portCurrent F phi v_b rest)

/-- Scaling edge weights by `s` scales the nonlinear Kirchhoff residual by `s` for ANY `phi`. -/
theorem w1c_kirchhoffResidual_scale (F : OrderedCharZeroField) (phi : F.R → F.R)
    (s u0 : F.R) (edges : List (F.R × F.R)) :
    kirchhoffResidual F phi u0 (scaleEdges F s edges) =
      F.mul s (kirchhoffResidual F phi u0 edges) := by
  induction edges with
  | nil =>
    unfold scaleEdges kirchhoffResidual
    rw [F.mul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨v_i, w_i⟩
    unfold scaleEdges kirchhoffResidual
    rw [ih, F.left_distrib]
    have hterm : F.mul (F.mul w_i s) (phi (F.sub v_i u0)) =
        F.mul s (F.mul w_i (phi (F.sub v_i u0))) := by
      rw [F.mul_comm w_i s, F.mul_assoc]
    rw [hterm]

/-- Scaling incident edge weights by `s` scales total port current by `s` for ANY `phi`. -/
theorem w1c_portCurrent_scale (F : OrderedCharZeroField) (phi : F.R → F.R)
    (s v_b : F.R) (portEdges : List (F.R × F.R)) :
    portCurrent F phi v_b (scaleEdges F s portEdges) =
      F.mul s (portCurrent F phi v_b portEdges) := by
  induction portEdges with
  | nil =>
    unfold scaleEdges portCurrent
    rw [F.mul_zero]
  | cons hd tl ih =>
    rcases hd with ⟨u_j, w_j⟩
    unfold scaleEdges portCurrent
    rw [ih, F.left_distrib]
    have hterm : F.mul (F.mul w_j s) (phi (F.sub v_b u_j)) =
        F.mul s (F.mul w_j (phi (F.sub v_b u_j))) := by
      rw [F.mul_comm w_j s, F.mul_assoc]
    rw [hterm]

/-- Parametric All-Flux Clone-Splitting Gauge Invariance Theorem:
    Over ANY ordered characteristic-0 field `F` (e.g. `R` or `qField`) and ANY abstract
    nonlinear edge-flux function `phi : F.R -> F.R` (in particular every `r > 1` power law
    `phi_r(t) = |t|^{r-2} t` simultaneously), splitting an interior vertex `u0` with
    incident weights `w_i` into `m >= 1` identical parallel clones `u_1 = ... = u_m = u0`
    each carrying weight `w_i / m = w_i * inv(m)`:
    (1) preserves exact Kirchhoff nodal balance on every clone (`<->`),
    (2) preserves the exact total boundary current at every boundary terminal `(v_i, w_i)`, AND
    (3) preserves the exact total multi-edge port current at every boundary port `v_b`. -/
theorem w1c_clone_splitting_gauge_invariance (F : OrderedCharZeroField) (phi : F.R → F.R)
    (m : Nat) (hm : 1 ≤ m) (u0 : F.R) (edges : List (F.R × F.R)) :
    let invM := F.inv (F.ofNat m)
    (kirchhoffResidual F phi u0 (scaleEdges F invM edges) = F.zero ↔
      kirchhoffResidual F phi u0 edges = F.zero) ∧
    (∀ v_i w_i : F.R,
      cloneSumF F m (boundaryCurrent F phi v_i u0 (F.mul w_i invM)) =
        boundaryCurrent F phi v_i u0 w_i) ∧
    (∀ v_b : F.R, ∀ portEdges : List (F.R × F.R),
      cloneSumF F m (portCurrent F phi v_b (scaleEdges F invM portEdges)) =
        portCurrent F phi v_b portEdges) := by
  have hmne : F.ofNat m ≠ F.zero := F.ofNat_ne_zero m hm
  refine ⟨?_, ?_, ?_⟩
  · rw [w1c_kirchhoffResidual_scale]
    constructor
    · intro hscaled
      have hmul := congrArg (fun t => F.mul (F.ofNat m) t) hscaled
      rw [← F.mul_assoc, F.mul_inv_cancel (F.ofNat m) hmne, F.one_mul, F.mul_zero] at hmul
      exact hmul
    · intro hzero
      rw [hzero, F.mul_zero]
  · intro v_i w_i
    unfold boundaryCurrent
    rw [w1c_cloneSumF_eq_mul]
    rw [← F.mul_assoc, F.mul_comm (F.ofNat m) (F.mul w_i (F.inv (F.ofNat m))),
        F.mul_assoc w_i (F.inv (F.ofNat m)) (F.ofNat m),
        F.inv_mul_cancel (F.ofNat m) hmne, F.mul_one]
  · intro v_b portEdges
    rw [w1c_portCurrent_scale, w1c_cloneSumF_eq_mul, ← F.mul_assoc,
        F.mul_inv_cancel (F.ofNat m) hmne, F.one_mul]

/-- Multi-Node Interior Subgraph Corollary: splitting an entire interior subgraph
    with potentials `u : Nat -> F.R` and per-node incident lists `inc : Nat -> List (F.R x F.R)`
    into `m >= 1` parallel clones with `1/m`-scaled weights preserves simultaneous Kirchhoff
    balance across ALL interior nodes (`<->`) and ALL multi-edge boundary port currents. -/
theorem w1c_clone_splitting_subgraph_invariance (F : OrderedCharZeroField) (phi : F.R → F.R)
    (m : Nat) (hm : 1 ≤ m) (u : Nat → F.R) (inc : Nat → List (F.R × F.R)) :
    let invM := F.inv (F.ofNat m)
    ((∀ a : Nat, kirchhoffResidual F phi (u a) (scaleEdges F invM (inc a)) = F.zero) ↔
      (∀ a : Nat, kirchhoffResidual F phi (u a) (inc a) = F.zero)) ∧
    (∀ v_b : F.R, ∀ portEdges : List (F.R × F.R),
      cloneSumF F m (portCurrent F phi v_b (scaleEdges F invM portEdges)) =
        portCurrent F phi v_b portEdges) := by
  constructor
  · constructor
    · intro h a
      exact (w1c_clone_splitting_gauge_invariance F phi m hm (u a) (inc a)).1.mp (h a)
    · intro h a
      exact (w1c_clone_splitting_gauge_invariance F phi m hm (u a) (inc a)).1.mpr (h a)
  · exact (w1c_clone_splitting_gauge_invariance F phi m hm F.zero []).2.2

-- ==========================================================================
-- Part 2: Parametric Series & Parallel Log-Moment Cumulant Identities
--         + Exact-Rational (-1, 0, +1) Triple Instantiation
-- ==========================================================================

/-- Total weight `sum w_i` of a finite weighted log-depth distribution `(w_i, x_i)`. -/
def weightSum (F : OrderedCharZeroField) : List (F.R × F.R) → F.R
  | [] => F.zero
  | (w, _) :: xs => F.add w (weightSum F xs)

/-- First unnormalized moment `sum w_i * x_i`. -/
def firstMom (F : OrderedCharZeroField) : List (F.R × F.R) → F.R
  | [] => F.zero
  | (w, x) :: xs => F.add (F.mul w x) (firstMom F xs)

/-- Second unnormalized moment `sum w_i * x_i^2`. -/
def secondMom (F : OrderedCharZeroField) : List (F.R × F.R) → F.R
  | [] => F.zero
  | (w, x) :: xs => F.add (F.mul w (F.mul x x)) (secondMom F xs)

/-- Centered squared-deviation sum `sum w_i * (x_i - mu)^2`. -/
def centeredSqSum (F : OrderedCharZeroField) (mu : F.R) : List (F.R × F.R) → F.R
  | [] => F.zero
  | (w, x) :: xs =>
    F.add (F.mul w (F.mul (F.sub x mu) (F.sub x mu))) (centeredSqSum F mu xs)

/-- Normalized expectation `E[X] = (sum w_i x_i) / (sum w_i)`. -/
def expectation (F : OrderedCharZeroField) (dist : List (F.R × F.R)) : F.R :=
  F.mul (firstMom F dist) (F.inv (weightSum F dist))

/-- Normalized second moment `E[X^2] = (sum w_i x_i^2) / (sum w_i)`. -/
def secondExpect (F : OrderedCharZeroField) (dist : List (F.R × F.R)) : F.R :=
  F.mul (secondMom F dist) (F.inv (weightSum F dist))

/-- Normalized centered variance `Var(X) = (sum w_i (x_i - E[X])^2) / (sum w_i)`. -/
def variance (F : OrderedCharZeroField) (dist : List (F.R × F.R)) : F.R :=
  F.mul (centeredSqSum F (expectation F dist) dist) (F.inv (weightSum F dist))

/-- Non-negativity predicate on all weights in a distribution. -/
def allWeightsNonneg (F : OrderedCharZeroField) : List (F.R × F.R) → Prop
  | [] => True
  | (w, _) :: xs => F.le F.zero w ∧ allWeightsNonneg F xs

/-- Constant-value predicate: every entry has `x_i = c`. -/
def isConstantVal (F : OrderedCharZeroField) (c : F.R) : List (F.R × F.R) → Prop
  | [] => True
  | (_, x) :: xs => x = c ∧ isConstantVal F c xs

/-- Non-degeneracy predicate: at least one entry carries `0 < w_i` and `x_i != mu`. -/
def hasNonDegenerateDev (F : OrderedCharZeroField) (mu : F.R) : List (F.R × F.R) → Prop
  | [] => False
  | (w, x) :: xs => (F.lt F.zero w ∧ x ≠ mu) ∨ hasNonDegenerateDev F mu xs

theorem w1c_field_two_mul (F : OrderedCharZeroField) (a : F.R) :
    F.mul (F.ofNat 2) a = F.add a a := by
  change F.mul (F.add (F.add F.zero F.one) F.one) a = F.add a a
  rw [F.zero_add, F.right_distrib, F.one_mul]

theorem w1c_sub_sq_expand (F : OrderedCharZeroField) (x mu : F.R) :
    F.mul (F.sub x mu) (F.sub x mu) =
      F.add (F.mul x x)
        (F.add (F.neg (F.mul (F.ofNat 2) (F.mul mu x))) (F.mul mu mu)) := by
  unfold OrderedCharZeroField.sub
  rw [F.left_distrib, F.right_distrib, F.right_distrib]
  rw [F.mul_neg, F.neg_mul, F.neg_mul, F.mul_neg, F.neg_neg]
  rw [F.mul_comm x mu]
  rw [w1c_field_two_mul, F.neg_add_distrib]
  rw [F.add_assoc, ← F.add_assoc (F.neg (F.mul mu x)) (F.neg (F.mul mu x)) (F.mul mu mu)]

/-- Parametric Steiner / König-Huygens Expansion for ANY finite distribution `dist`:
    `sum w_i (x_i - mu)^2 = sum w_i x_i^2 - 2 mu (sum w_i x_i) + mu^2 (sum w_i)`. -/
theorem w1c_centeredSqSum_expand (F : OrderedCharZeroField) (mu : F.R)
    (dist : List (F.R × F.R)) :
    centeredSqSum F mu dist =
      F.add (secondMom F dist)
        (F.add (F.neg (F.mul (F.ofNat 2) (F.mul mu (firstMom F dist))))
               (F.mul (F.mul mu mu) (weightSum F dist))) := by
  induction dist with
  | nil =>
    unfold centeredSqSum secondMom firstMom weightSum
    rw [F.mul_zero, F.mul_zero, F.mul_zero, F.neg_zero, F.zero_add, F.zero_add]
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩
    unfold centeredSqSum secondMom firstMom weightSum
    rw [ih, w1c_sub_sq_expand]
    rw [F.left_distrib w (F.mul x x) _, F.left_distrib w (F.neg _) _]
    rw [F.left_distrib mu (F.mul w x) (firstMom F tl), F.left_distrib (F.ofNat 2)]
    rw [F.neg_add_distrib, F.left_distrib (F.mul mu mu) w (weightSum F tl)]
    have hmid : F.mul w (F.neg (F.mul (F.ofNat 2) (F.mul mu x))) =
        F.neg (F.mul (F.ofNat 2) (F.mul mu (F.mul w x))) := by
      rw [F.mul_neg, F.mul_comm w (F.mul (F.ofNat 2) (F.mul mu x)),
          F.mul_assoc (F.ofNat 2) (F.mul mu x) w, F.mul_assoc mu x w, F.mul_comm x w]
    have hlast : F.mul w (F.mul mu mu) = F.mul (F.mul mu mu) w := F.mul_comm w (F.mul mu mu)
    rw [hmid, hlast]
    -- Reassociate `(A1 + (B1 + C1)) + (A2 + (B2 + C2)) = (A1 + A2) + ((B1 + B2) + (C1 + C2))`
    let A1 := F.mul w (F.mul x x)
    let B1 := F.neg (F.mul (F.ofNat 2) (F.mul mu (F.mul w x)))
    let C1 := F.mul (F.mul mu mu) w
    let A2 := secondMom F tl
    let B2 := F.neg (F.mul (F.ofNat 2) (F.mul mu (firstMom F tl)))
    let C2 := F.mul (F.mul mu mu) (weightSum F tl)
    change F.add (F.add A1 (F.add B1 C1)) (F.add A2 (F.add B2 C2)) =
      F.add (F.add A1 A2) (F.add (F.add B1 B2) (F.add C1 C2))
    rw [F.add_assoc A1 (F.add B1 C1) (F.add A2 (F.add B2 C2))]
    rw [F.add_assoc A1 A2 (F.add (F.add B1 B2) (F.add C1 C2))]
    apply congrArg (fun t => F.add A1 t)
    rw [← F.add_assoc (F.add B1 C1) A2 (F.add B2 C2), F.add_comm (F.add B1 C1) A2]
    rw [F.add_assoc A2 (F.add B1 C1) (F.add B2 C2)]
    apply congrArg (fun t => F.add A2 t)
    rw [F.add_assoc B1 C1 (F.add B2 C2), ← F.add_assoc C1 B2 C2, F.add_comm C1 B2,
        F.add_assoc B2 C1 C2, ← F.add_assoc B1 B2 (F.add C1 C2)]

/-- Parametric Variance Formula for ANY finite distribution `dist` with `weightSum != 0`:
    `Var(X) = E[X^2] - E[X]^2`. -/
theorem w1c_variance_eq_second_minus_sq_mean (F : OrderedCharZeroField)
    (dist : List (F.R × F.R)) (hW : weightSum F dist ≠ F.zero) :
    variance F dist =
      F.sub (secondExpect F dist) (F.mul (expectation F dist) (expectation F dist)) := by
  unfold variance secondExpect OrderedCharZeroField.sub
  let mu := expectation F dist
  let invW := F.inv (weightSum F dist)
  rw [w1c_centeredSqSum_expand F mu dist]
  rw [F.right_distrib, F.right_distrib, F.neg_mul]
  have h1 : F.mul (F.mul (F.ofNat 2) (F.mul mu (firstMom F dist))) invW =
      F.add (F.mul mu mu) (F.mul mu mu) := by
    rw [w1c_field_two_mul, F.right_distrib]
    have hmu : F.mul (F.mul mu (firstMom F dist)) invW = F.mul mu mu := by
      rw [F.mul_assoc]
      rfl
    rw [hmu]
  have h2 : F.mul (F.mul (F.mul mu mu) (weightSum F dist)) invW = F.mul mu mu := by
    rw [F.mul_assoc, F.mul_inv_cancel (weightSum F dist) hW, F.mul_one]
  rw [h1, h2, F.neg_add_distrib, F.add_assoc, F.neg_add, F.add_zero]

/-- Centered squared-deviation sum is non-negative whenever all weights are `>= 0`. -/
theorem w1c_centeredSqSum_nonneg (F : OrderedCharZeroField) (mu : F.R)
    (dist : List (F.R × F.R)) (hnn : allWeightsNonneg F dist) :
    F.le F.zero (centeredSqSum F mu dist) := by
  induction dist with
  | nil =>
    unfold centeredSqSum
    exact Or.inr rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩
    rcases hnn with ⟨hw, htl⟩
    unfold centeredSqSum
    have hsq := F.sq_nonneg (F.sub x mu)
    have hterm := F.mul_nonneg w (F.mul (F.sub x mu) (F.sub x mu)) hw hsq
    exact F.add_nonneg _ _ hterm (ih htl)

/-- Parametric Variance Non-Negativity: `Var(X) >= 0` for EVERY positive-total-weight
    non-negative distribution `dist`. -/
theorem w1c_variance_nonneg (F : OrderedCharZeroField) (dist : List (F.R × F.R))
    (hnn : allWeightsNonneg F dist) (hWpos : F.lt F.zero (weightSum F dist)) :
    F.le F.zero (variance F dist) := by
  unfold variance
  have hinv := F.inv_pos_of_pos (weightSum F dist) hWpos
  exact F.mul_nonneg _ _ (w1c_centeredSqSum_nonneg F (expectation F dist) dist hnn) (Or.inl hinv)

/-- Strict positivity of centered squared-deviation sum when any entry has `w > 0` and `x != mu`. -/
theorem w1c_centeredSqSum_pos (F : OrderedCharZeroField) (mu : F.R)
    (dist : List (F.R × F.R)) (hnn : allWeightsNonneg F dist)
    (hnd : hasNonDegenerateDev F mu dist) :
    F.lt F.zero (centeredSqSum F mu dist) := by
  induction dist with
  | nil =>
    unfold hasNonDegenerateDev at hnd
    exact False.elim hnd
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩
    rcases hnn with ⟨hw, htl⟩
    unfold hasNonDegenerateDev at hnd
    unfold centeredSqSum
    rcases hnd with ⟨hwpos, hne⟩ | hnd_tl
    · have hsub_ne : F.sub x mu ≠ F.zero := by
        intro hz
        unfold OrderedCharZeroField.sub at hz
        have h1 := congrArg (fun t => F.add t mu) hz
        rw [F.add_assoc, F.neg_add, F.add_zero, F.zero_add] at h1
        exact hne h1
      have hsq_pos := F.sq_pos_of_ne_zero (F.sub x mu) hsub_ne
      have hterm_pos := F.lt_mul_pos w (F.mul (F.sub x mu) (F.sub x mu)) hwpos hsq_pos
      exact F.add_pos_of_pos_of_nonneg _ _ hterm_pos (w1c_centeredSqSum_nonneg F mu tl htl)
    · have hsq := F.sq_nonneg (F.sub x mu)
      have hterm := F.mul_nonneg w (F.mul (F.sub x mu) (F.sub x mu)) hw hsq
      exact F.add_pos_of_nonneg_of_pos _ _ hterm (ih htl hnd_tl)

/-- Parametric Strict Positivity of Variance for any non-degenerate distribution. -/
theorem w1c_variance_pos_of_nondegenerate (F : OrderedCharZeroField)
    (dist : List (F.R × F.R)) (hnn : allWeightsNonneg F dist)
    (hWpos : F.lt F.zero (weightSum F dist))
    (hnd : hasNonDegenerateDev F (expectation F dist) dist) :
    F.lt F.zero (variance F dist) := by
  unfold variance
  exact F.lt_mul_pos _ _ (w1c_centeredSqSum_pos F (expectation F dist) dist hnn hnd)
    (F.inv_pos_of_pos (weightSum F dist) hWpos)

theorem w1c_firstMom_const (F : OrderedCharZeroField) (c : F.R)
    (dist : List (F.R × F.R)) (hc : isConstantVal F c dist) :
    firstMom F dist = F.mul (weightSum F dist) c := by
  induction dist with
  | nil =>
    unfold firstMom weightSum
    rw [F.zero_mul]
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩
    rcases hc with ⟨hxc, htl⟩
    unfold firstMom weightSum
    rw [hxc, ih htl, F.right_distrib]

theorem w1c_centeredSqSum_const (F : OrderedCharZeroField) (c : F.R)
    (dist : List (F.R × F.R)) (hc : isConstantVal F c dist) :
    centeredSqSum F c dist = F.zero := by
  induction dist with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, x⟩
    rcases hc with ⟨hxc, htl⟩
    unfold centeredSqSum
    rw [hxc, F.sub_self, F.zero_mul, F.mul_zero, F.zero_add, ih htl]

/-- Parametric Zero-Variance Theorem: any constant distribution (`x_i = c`) with `weightSum != 0`
    has `E[X] = c` and `Var(X) = 0`. -/
theorem w1c_variance_zero_of_const (F : OrderedCharZeroField) (c : F.R)
    (dist : List (F.R × F.R)) (hc : isConstantVal F c dist)
    (hW : weightSum F dist ≠ F.zero) :
    expectation F dist = c ∧ variance F dist = F.zero := by
  have hE : expectation F dist = c := by
    unfold expectation
    rw [w1c_firstMom_const F c dist hc, F.mul_comm (weightSum F dist) c, F.mul_assoc,
        F.mul_inv_cancel (weightSum F dist) hW, F.mul_one]
  constructor
  · exact hE
  · unfold variance
    rw [hE, w1c_centeredSqSum_const F c dist hc, F.zero_mul]

/-- Series-chain formal first logarithmic cumulant at `r = 2` (in `ln 2` units):
    `kappa_1^{ser} = -E[X]` from `g(t) = -t ln F(t)` at `t = 1`. -/
def seriesKappa1 (F : OrderedCharZeroField) (dist : List (F.R × F.R)) : F.R :=
  F.neg (expectation F dist)

/-- Series-chain formal second logarithmic cumulant at `r = 2` (in `(ln 2)^2` units):
    `g''(1) = -2 F'(1) - F''(1) + F'(1)^2`, where `F'(1) = E[X]` and `F''(1) = E[X^2] - 2 E[X]`. -/
def seriesKappa2 (F : OrderedCharZeroField) (dist : List (F.R × F.R)) : F.R :=
  F.add (F.neg (F.mul (F.ofNat 2) (expectation F dist)))
    (F.add (F.neg (F.sub (secondExpect F dist) (F.mul (F.ofNat 2) (expectation F dist))))
      (F.mul (expectation F dist) (expectation F dist)))

/-- Series-chain formal second conductance derivative `C''(2) / (ln 2)^2 = kappa_2 + kappa_1^2`. -/
def seriesC2 (F : OrderedCharZeroField) (dist : List (F.R × F.R)) : F.R :=
  F.add (seriesKappa2 F dist) (F.mul (seriesKappa1 F dist) (seriesKappa1 F dist))

/-- Parallel-branch formal first logarithmic cumulant at `r = 2` (in `ln 2` units):
    `kappa_1^{par} = C'(2) = -E[Y]`. -/
def parallelKappa1 (F : OrderedCharZeroField) (dist : List (F.R × F.R)) : F.R :=
  F.neg (expectation F dist)

/-- Parallel-branch formal second logarithmic cumulant at `r = 2` (in `(ln 2)^2` units):
    `kappa_2^{par} = C''(2) - C'(2)^2 = E[Y^2] - (-E[Y])^2`. -/
def parallelKappa2 (F : OrderedCharZeroField) (dist : List (F.R × F.R)) : F.R :=
  F.sub (secondExpect F dist) (F.mul (parallelKappa1 F dist) (parallelKappa1 F dist))

/-- Parallel-branch formal second conductance derivative `C''(2) / (ln 2)^2 = kappa_2 + kappa_1^2`. -/
def parallelC2 (F : OrderedCharZeroField) (dist : List (F.R × F.R)) : F.R :=
  F.add (parallelKappa2 F dist) (F.mul (parallelKappa1 F dist) (parallelKappa1 F dist))

/-- Parametric Series-vs-Parallel Cumulant Identity Theorem:
    For EVERY finite distribution `dist` with `weightSum != 0`:
    - `seriesKappa2 = -Var(X)`,
    - `parallelKappa2 = +Var(X)`,
    - `seriesC2 = E[X]^2 - Var(X)`,
    - `parallelC2 = E[X]^2 + Var(X)`. -/
theorem w1c_series_parallel_cumulant_identities (F : OrderedCharZeroField)
    (dist : List (F.R × F.R)) (hW : weightSum F dist ≠ F.zero) :
    seriesKappa2 F dist = F.neg (variance F dist) ∧
    parallelKappa2 F dist = variance F dist ∧
    seriesC2 F dist = F.sub (F.mul (expectation F dist) (expectation F dist)) (variance F dist) ∧
    parallelC2 F dist = F.add (F.mul (expectation F dist) (expectation F dist)) (variance F dist) := by
  have hvar := w1c_variance_eq_second_minus_sq_mean F dist hW
  have hser : seriesKappa2 F dist = F.neg (variance F dist) := by
    unfold seriesKappa2 OrderedCharZeroField.sub
    rw [hvar]
    unfold OrderedCharZeroField.sub
    rw [F.neg_add_distrib, F.neg_neg]
    rw [F.neg_add_distrib, F.neg_neg]
    let t := F.mul (F.ofNat 2) (expectation F dist)
    let s2 := secondExpect F dist
    let sq := F.mul (expectation F dist) (expectation F dist)
    change F.add (F.neg t) (F.add (F.add (F.neg s2) t) sq) = F.add (F.neg s2) sq
    rw [← F.add_assoc (F.neg t) (F.add (F.neg s2) t) sq]
    rw [F.add_comm (F.neg s2) t, ← F.add_assoc (F.neg t) t (F.neg s2), F.neg_add, F.zero_add]
  have hpar : parallelKappa2 F dist = variance F dist := by
    unfold parallelKappa2 parallelKappa1
    rw [F.neg_mul, F.mul_neg, F.neg_neg]
    exact hvar.symm
  refine ⟨hser, hpar, ?_, ?_⟩
  · unfold seriesC2 seriesKappa1 OrderedCharZeroField.sub
    rw [hser, F.neg_mul, F.mul_neg, F.neg_neg, F.add_comm]
  · unfold parallelC2 parallelKappa1
    rw [hpar, F.neg_mul, F.mul_neg, F.neg_neg, F.add_comm]

/-- Parametric Cumulant Sign-Separation Theorem:
    For ANY three positive-weight distributions `(dSer, dUnif, dPar)` sharing identical
    expectation `mu`, where `dUnif` is constant (`mu`) and `dSer`, `dPar` are non-degenerate,
    all three share the identical first cumulant `-mu` while strictly separating at second order:
    `seriesKappa2 dSer < 0 = seriesKappa2 dUnif < parallelKappa2 dPar` and
    `seriesC2 dSer < seriesC2 dUnif < parallelC2 dPar`. -/
theorem w1c_cumulant_sign_separation (F : OrderedCharZeroField) (mu : F.R)
    (dSer dUnif dPar : List (F.R × F.R))
    (hnnS : allWeightsNonneg F dSer) (hWS : F.lt F.zero (weightSum F dSer))
    (hES : expectation F dSer = mu) (hndS : hasNonDegenerateDev F mu dSer)
    (hWU : F.lt F.zero (weightSum F dUnif)) (hcU : isConstantVal F mu dUnif)
    (hnnP : allWeightsNonneg F dPar) (hWP : F.lt F.zero (weightSum F dPar))
    (hEP : expectation F dPar = mu) (hndP : hasNonDegenerateDev F mu dPar) :
    seriesKappa1 F dSer = seriesKappa1 F dUnif ∧
    seriesKappa1 F dUnif = parallelKappa1 F dPar ∧
    F.lt (seriesKappa2 F dSer) F.zero ∧
    seriesKappa2 F dUnif = F.zero ∧
    F.lt F.zero (parallelKappa2 F dPar) ∧
    F.lt (seriesC2 F dSer) (seriesC2 F dUnif) ∧
    F.lt (seriesC2 F dUnif) (parallelC2 F dPar) := by
  have hWSne := F.ne_zero_of_pos _ hWS
  have hWUne := F.ne_zero_of_pos _ hWU
  have hWPne := F.ne_zero_of_pos _ hWP
  have hU := w1c_variance_zero_of_const F mu dUnif hcU hWUne
  have hS_id := w1c_series_parallel_cumulant_identities F dSer hWSne
  have hU_id := w1c_series_parallel_cumulant_identities F dUnif hWUne
  have hP_id := w1c_series_parallel_cumulant_identities F dPar hWPne
  have hVS_pos : F.lt F.zero (variance F dSer) := by
    have hndS' : hasNonDegenerateDev F (expectation F dSer) dSer := by
      rw [hES]; exact hndS
    exact w1c_variance_pos_of_nondegenerate F dSer hnnS hWS hndS'
  have hVP_pos : F.lt F.zero (variance F dPar) := by
    have hndP' : hasNonDegenerateDev F (expectation F dPar) dPar := by
      rw [hEP]; exact hndP
    exact w1c_variance_pos_of_nondegenerate F dPar hnnP hWP hndP'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold seriesKappa1; rw [hES, hU.1]
  · unfold seriesKappa1 parallelKappa1; rw [hU.1, hEP]
  · rw [hS_id.1]; exact F.neg_lt_zero_of_pos _ hVS_pos
  · rw [hU_id.1, hU.2, F.neg_zero]
  · rw [hP_id.2.1]; exact hVP_pos
  · rw [hS_id.2.2.1, hU_id.2.2.1, hES, hU.1, hU.2]
    unfold OrderedCharZeroField.sub
    rw [F.neg_zero, F.add_zero]
    have hlt := F.lt_add_left (F.mul mu mu) (F.neg (variance F dSer)) F.zero
      (F.neg_lt_zero_of_pos _ hVS_pos)
    rw [F.add_zero] at hlt
    exact hlt
  · rw [hU_id.2.2.1, hP_id.2.2.2, hU.1, hU.2, hEP]
    unfold OrderedCharZeroField.sub
    rw [F.neg_zero, F.add_zero]
    have hlt := F.lt_add_left (F.mul mu mu) F.zero (variance F dPar) hVP_pos
    rw [F.add_zero] at hlt
    exact hlt

-- Exact-Rational Instantiation on the Concrete (-1, 0, +1) Network Triple

/-- Helper constructing a rational series-edge entry `(1/c, k)` from integer conductance
    `c > 0` and integer log-depth `k`. -/
def seriesEdgeQ (c : Nat) (hc : 0 < c) (k : Nat) : QRat × QRat :=
  (QRat.mk 1 c hc, QRat.mk (Int.ofNat k) 1 (by omega))

/-- Helper constructing a rational parallel-branch entry `(num/den, k)` from branch weight
    `num/den` and branch log-length `k`. -/
def parallelBranchQ (num : Int) (den : Nat) (hd : 0 < den) (k : Nat) : QRat × QRat :=
  (QRat.mk num den hd, QRat.mk (Int.ofNat k) 1 (by omega))

/-- Twin 1 (Asymmetric 5-edge series chain `c = [2, 8, 8, 8, 8]`):
    resistance fractions `p = [1/2, 1/8, 1/8, 1/8, 1/8]`, log-depths `k = [1, 3, 3, 3, 3]`. -/
def twinAsymSeriesQ : List (QRat × QRat) :=
  [ seriesEdgeQ 2 (by omega) 1,
    seriesEdgeQ 8 (by omega) 3,
    seriesEdgeQ 8 (by omega) 3,
    seriesEdgeQ 8 (by omega) 3,
    seriesEdgeQ 8 (by omega) 3 ]

/-- Twin 2 (Uniform 4-edge series chain `c = [4, 4, 4, 4]`):
    resistance fractions `p = [1/4, 1/4, 1/4, 1/4]`, log-depths `k = [2, 2, 2, 2]`. -/
def twinUnifSeries4Q : List (QRat × QRat) :=
  [ seriesEdgeQ 4 (by omega) 2,
    seriesEdgeQ 4 (by omega) 2,
    seriesEdgeQ 4 (by omega) 2,
    seriesEdgeQ 4 (by omega) 2 ]

/-- Twin 3 (Parallel mixture of 2-edge chain + 8-edge chain, equal 1/2 weights):
    branch weights `w = [1/2, 1/2]`, log-depths `k = [1, 3]`. -/
def twinParMix28Q : List (QRat × QRat) :=
  [ parallelBranchQ 1 2 (by omega) 1,
    parallelBranchQ 1 2 (by omega) 3 ]

/-- Exact Rational Symbolic-Moment `(-1, 0, +1)` Sharpness-Wall Theorem:
    Instantiating the general parametric formulas `weightSum`, `expectation`,
    `seriesKappa1/2`, `parallelKappa1/2`, `seriesC2`, `parallelC2` over `qField` on the
    three concrete networks proves:
    - All three are unit-normalized (`weightSum = 1`, matching `Lambda_2 = 1`),
    - All three have identical mean `E[X] = 2` (matching `kappa_1 = -2`, i.e., `C'(2) = -2 ln 2`),
    - Their exact second cumulants separate strictly as `(-1, 0, +1)`:
      `seriesKappa2 asym = -1 < seriesKappa2 unif = 0 < parallelKappa2 par = +1`,
    - Their exact second-derivative ratios separate as `(3, 4, 5)`.
    (Scope note: Lean proves the exact rational symbolic-moment triple; analytic `ln 2` /
    `C'(2), C''(2)` graph derivatives are independently verified in Python Decimal(100).) -/
theorem w1c_sharpness_wall_cumulant_triple :
    weightSum qField twinAsymSeriesQ = qField.one ∧
    weightSum qField twinUnifSeries4Q = qField.one ∧
    weightSum qField twinParMix28Q = qField.one ∧
    expectation qField twinAsymSeriesQ = qField.ofNat 2 ∧
    expectation qField twinUnifSeries4Q = qField.ofNat 2 ∧
    expectation qField twinParMix28Q = qField.ofNat 2 ∧
    seriesKappa2 qField twinAsymSeriesQ = qField.neg qField.one ∧
    seriesKappa2 qField twinUnifSeries4Q = qField.zero ∧
    parallelKappa2 qField twinParMix28Q = qField.one ∧
    qField.lt (seriesKappa2 qField twinAsymSeriesQ) (seriesKappa2 qField twinUnifSeries4Q) ∧
    qField.lt (seriesKappa2 qField twinUnifSeries4Q) (parallelKappa2 qField twinParMix28Q) ∧
    seriesC2 qField twinAsymSeriesQ = qField.ofNat 3 ∧
    seriesC2 qField twinUnifSeries4Q = qField.ofNat 4 ∧
    parallelC2 qField twinParMix28Q = qField.ofNat 5 := by
  have hW_asym : weightSum qField twinAsymSeriesQ = qField.one := Quot.sound rfl
  have hW_unif : weightSum qField twinUnifSeries4Q = qField.one := Quot.sound rfl
  have hW_par : weightSum qField twinParMix28Q = qField.one := Quot.sound rfl
  have hM1_asym : firstMom qField twinAsymSeriesQ = qField.ofNat 2 := Quot.sound rfl
  have hM1_unif : firstMom qField twinUnifSeries4Q = qField.ofNat 2 := Quot.sound rfl
  have hM1_par : firstMom qField twinParMix28Q = qField.ofNat 2 := Quot.sound rfl
  have hM2_asym : secondMom qField twinAsymSeriesQ = qField.ofNat 5 := Quot.sound rfl
  have hM2_unif : secondMom qField twinUnifSeries4Q = qField.ofNat 4 := Quot.sound rfl
  have hM2_par : secondMom qField twinParMix28Q = qField.ofNat 5 := Quot.sound rfl
  have h1ne : qField.one ≠ qField.zero :=
    qField.ne_zero_of_pos qField.one qField.zero_lt_one
  have hinv1 : qField.inv qField.one = qField.one := by
    have h := qField.mul_inv_cancel qField.one h1ne
    rw [qField.one_mul] at h
    exact h
  have hE_asym : expectation qField twinAsymSeriesQ = qField.ofNat 2 := by
    unfold expectation; rw [hM1_asym, hW_asym, hinv1, qField.mul_one]
  have hE_unif : expectation qField twinUnifSeries4Q = qField.ofNat 2 := by
    unfold expectation; rw [hM1_unif, hW_unif, hinv1, qField.mul_one]
  have hE_par : expectation qField twinParMix28Q = qField.ofNat 2 := by
    unfold expectation; rw [hM1_par, hW_par, hinv1, qField.mul_one]
  have hS2_asym : secondExpect qField twinAsymSeriesQ = qField.ofNat 5 := by
    unfold secondExpect; rw [hM2_asym, hW_asym, hinv1, qField.mul_one]
  have hS2_unif : secondExpect qField twinUnifSeries4Q = qField.ofNat 4 := by
    unfold secondExpect; rw [hM2_unif, hW_unif, hinv1, qField.mul_one]
  have hS2_par : secondExpect qField twinParMix28Q = qField.ofNat 5 := by
    unfold secondExpect; rw [hM2_par, hW_par, hinv1, qField.mul_one]
  have hW_asym_ne : weightSum qField twinAsymSeriesQ ≠ qField.zero := by rw [hW_asym]; exact h1ne
  have hW_unif_ne : weightSum qField twinUnifSeries4Q ≠ qField.zero := by rw [hW_unif]; exact h1ne
  have hW_par_ne : weightSum qField twinParMix28Q ≠ qField.zero := by rw [hW_par]; exact h1ne
  have hV_asym : variance qField twinAsymSeriesQ = qField.one := by
    rw [w1c_variance_eq_second_minus_sq_mean qField twinAsymSeriesQ hW_asym_ne, hS2_asym, hE_asym]
    exact Quot.sound rfl
  have hV_unif : variance qField twinUnifSeries4Q = qField.zero := by
    rw [w1c_variance_eq_second_minus_sq_mean qField twinUnifSeries4Q hW_unif_ne, hS2_unif, hE_unif]
    exact Quot.sound rfl
  have hV_par : variance qField twinParMix28Q = qField.one := by
    rw [w1c_variance_eq_second_minus_sq_mean qField twinParMix28Q hW_par_ne, hS2_par, hE_par]
    exact Quot.sound rfl
  have hid_asym := w1c_series_parallel_cumulant_identities qField twinAsymSeriesQ hW_asym_ne
  have hid_unif := w1c_series_parallel_cumulant_identities qField twinUnifSeries4Q hW_unif_ne
  have hid_par := w1c_series_parallel_cumulant_identities qField twinParMix28Q hW_par_ne
  have hK_asym : seriesKappa2 qField twinAsymSeriesQ = qField.neg qField.one := by
    rw [hid_asym.1, hV_asym]
  have hK_unif : seriesKappa2 qField twinUnifSeries4Q = qField.zero := by
    rw [hid_unif.1, hV_unif, qField.neg_zero]
  have hK_par : parallelKappa2 qField twinParMix28Q = qField.one := by
    rw [hid_par.2.1, hV_par]
  have hC_asym : seriesC2 qField twinAsymSeriesQ = qField.ofNat 3 := by
    rw [hid_asym.2.2.1, hE_asym, hV_asym]
    exact Quot.sound rfl
  have hC_unif : seriesC2 qField twinUnifSeries4Q = qField.ofNat 4 := by
    rw [hid_unif.2.2.1, hE_unif, hV_unif]
    exact Quot.sound rfl
  have hC_par : parallelC2 qField twinParMix28Q = qField.ofNat 5 := by
    rw [hid_par.2.2.2, hE_par, hV_par]
    exact Quot.sound rfl
  refine ⟨hW_asym, hW_unif, hW_par, hE_asym, hE_unif, hE_par,
          hK_asym, hK_unif, hK_par, ?_, ?_, hC_asym, hC_unif, hC_par⟩
  · rw [hK_asym, hK_unif]
    exact qField.neg_lt_zero_of_pos qField.one qField.zero_lt_one
  · rw [hK_unif, hK_par]
    exact qField.zero_lt_one

end WallBreakerA
