/-
TaylorAD Group 2: exact cleared-denominator reciprocal / division recurrence and
non-negative integer power rule in Z[e]/(e^3) (pure Init, Int).
-/

import TaylorAD.TaylorRing

namespace TaylorAD.RecipPow

def recipNumer (w : TaylorRing.Ser3) : TaylorRing.Ser3 :=
  (w.1 * w.1, -(w.1 * w.2.1), w.2.1 * w.2.1 - w.1 * w.2.2)

def spow : TaylorRing.Ser3 → Nat → TaylorRing.Ser3
  | _, 0 => TaylorRing.sone
  | a, n + 1 => TaylorRing.smul a (spow a n)

theorem recip_cleared_identity (w : TaylorRing.Ser3) :
    TaylorRing.smul w (recipNumer w) = (w.1 * w.1 * w.1, 0, 0) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [TaylorRing.smul, recipNumer, Int.mul_assoc]
  · simp only [TaylorRing.smul, recipNumer, Int.mul_neg, Int.mul_comm,
      Int.mul_left_comm]
    omega
  · simp only [TaylorRing.smul, recipNumer, Int.sub_eq_add_neg, Int.mul_add,
      Int.mul_neg, Int.mul_comm, Int.mul_left_comm]
    omega

theorem recip_recurrence_c0 (w : TaylorRing.Ser3) :
    w.1 * (recipNumer w).1 = w.1 * w.1 * w.1 := by
  simp only [recipNumer, Int.mul_assoc]

theorem recip_recurrence_c1 (w : TaylorRing.Ser3) :
    w.1 * (recipNumer w).2.1 + w.2.1 * (recipNumer w).1 = 0 := by
  simp only [recipNumer, Int.mul_neg, Int.mul_comm, Int.mul_left_comm]
  omega

theorem recip_recurrence_c2 (w : TaylorRing.Ser3) :
    w.1 * (recipNumer w).2.2 + w.2.1 * (recipNumer w).2.1 +
      w.2.2 * (recipNumer w).1 = 0 := by
  simp only [recipNumer, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
    Int.mul_comm, Int.mul_left_comm]
  omega

theorem recip_unique_c0 (w s : TaylorRing.Ser3) (hw : w.1 ≠ 0)
    (h : TaylorRing.smul w s = (w.1 * w.1 * w.1, 0, 0)) :
    s.1 = (recipNumer w).1 := by
  have h0 : w.1 * s.1 = w.1 * w.1 * w.1 := congrArg Prod.fst h
  have hfactor : w.1 * (s.1 - w.1 * w.1) = 0 := by
    simp only [Int.mul_sub, Int.mul_assoc] at *
    omega
  cases Int.mul_eq_zero.mp hfactor with
  | inl hz => exact absurd hz hw
  | inr hz =>
    simp only [recipNumer]
    omega

theorem recip_unique_c1 (w s : TaylorRing.Ser3) (hw : w.1 ≠ 0)
    (h : TaylorRing.smul w s = (w.1 * w.1 * w.1, 0, 0))
    (hs0 : s.1 = (recipNumer w).1) : s.2.1 = (recipNumer w).2.1 := by
  have h1 : w.1 * s.2.1 + w.2.1 * s.1 = 0 := congrArg (fun p => p.2.1) h
  have hr1 : w.1 * (recipNumer w).2.1 + w.2.1 * (recipNumer w).1 = 0 :=
    recip_recurrence_c1 w
  rw [hs0] at h1
  have hfactor : w.1 * (s.2.1 - (recipNumer w).2.1) = 0 := by
    simp only [Int.mul_sub]
    omega
  cases Int.mul_eq_zero.mp hfactor with
  | inl hz => exact absurd hz hw
  | inr hz => omega

theorem recip_unique (w s : TaylorRing.Ser3) (hw : w.1 ≠ 0)
    (h : TaylorRing.smul w s = (w.1 * w.1 * w.1, 0, 0)) :
    s = recipNumer w := by
  have hs0 : s.1 = (recipNumer w).1 := recip_unique_c0 w s hw h
  have hs1 : s.2.1 = (recipNumer w).2.1 := recip_unique_c1 w s hw h hs0
  have h2 : w.1 * s.2.2 + w.2.1 * s.2.1 + w.2.2 * s.1 = 0 :=
    congrArg (fun p => p.2.2) h
  have hr2 : w.1 * (recipNumer w).2.2 + w.2.1 * (recipNumer w).2.1 +
      w.2.2 * (recipNumer w).1 = 0 := recip_recurrence_c2 w
  rw [hs0, hs1] at h2
  have hs2 : s.2.2 = (recipNumer w).2.2 := by
    have hfactor : w.1 * (s.2.2 - (recipNumer w).2.2) = 0 := by
      simp only [Int.mul_sub]
      omega
    cases Int.mul_eq_zero.mp hfactor with
    | inl hz => exact absurd hz hw
    | inr hz => omega
  exact Prod.ext hs0 (Prod.ext hs1 hs2)

theorem div_cleared_identity (u w : TaylorRing.Ser3) :
    TaylorRing.smul w (TaylorRing.smul u (recipNumer w)) =
      (w.1 * w.1 * w.1 * u.1, w.1 * w.1 * w.1 * u.2.1,
        w.1 * w.1 * w.1 * u.2.2) := by
  have step1 : TaylorRing.smul w (TaylorRing.smul u (recipNumer w)) =
      TaylorRing.smul u (TaylorRing.smul w (recipNumer w)) := by
    rw [← TaylorRing.smul_assoc, TaylorRing.smul_comm w u, TaylorRing.smul_assoc]
  rw [step1, recip_cleared_identity]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [TaylorRing.smul, Int.mul_comm]
  · simp only [TaylorRing.smul, Int.mul_comm, Int.mul_left_comm]
    omega
  · simp only [TaylorRing.smul, Int.mul_comm, Int.mul_left_comm]
    omega

theorem spow_one (a : TaylorRing.Ser3) : spow a 1 = a := by
  show TaylorRing.smul a TaylorRing.sone = a
  rw [TaylorRing.smul_comm]
  exact TaylorRing.sone_mul a

theorem seed_pow_two_deriv (x : Int) :
    (spow (TaylorRing.seed x) 2).2.1 = 2 * x := by
  show (TaylorRing.smul (x, 1, 0)
    (TaylorRing.smul (x, 1, 0) (1, 0, 0))).2.1 = 2 * x
  simp only [TaylorRing.smul]
  omega

theorem seed_pow_three_deriv (x : Int) :
    (spow (TaylorRing.seed x) 3).2.1 = 3 * (x * x) := by
  show (TaylorRing.smul (x, 1, 0) (TaylorRing.smul (x, 1, 0)
    (TaylorRing.smul (x, 1, 0) (1, 0, 0)))).2.1 = 3 * (x * x)
  simp only [TaylorRing.smul, Int.mul_add, Int.mul_one, Int.one_mul,
    Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]
  omega

theorem seed_pow_two_second (x : Int) :
    (spow (TaylorRing.seed x) 2).2.2 = 1 := by
  show (TaylorRing.smul (x, 1, 0)
    (TaylorRing.smul (x, 1, 0) (1, 0, 0))).2.2 = 1
  simp only [TaylorRing.smul]
  omega

theorem nonvacuity_recip_pow :
    ((2 : Int) ≠ 0 ∧
      TaylorRing.smul (2, 1, 3) (recipNumer (2, 1, 3)) = (8, 0, 0)) ∧
    (recipNumer (2, 1, 3) = (4, -2, -5)) ∧
    (spow (TaylorRing.seed 5) 2) = (25, 10, 1) ∧
    (spow (TaylorRing.seed 5) 3).2.1 = 75 :=
  ⟨⟨by decide, rfl⟩, rfl, rfl, rfl⟩

end TaylorAD.RecipPow
