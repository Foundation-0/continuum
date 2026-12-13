/-
  SPDX-License-Identifier: Apache-2.0
  CaelisCayleyTriangle.lean
  Pure-Init Lean 4.36.0 Theory for Caelis (3-Body Cayley Triangle Relational Lift)
  Zero Mathlib, zero external packages, zero sorry, zero axiom,
  literal [] axiom set on every public theorem.
-/

namespace CaelisCayleyTriangle

/-! =========================================================================
    SECTION 0: AXIOM-FREE INTEGER ARITHMETIC, ORDER, FINITE SUMS & VECTORS
    ========================================================================= -/

def ZDiff (p n : Nat) : Int := Int.subNatNat p n

theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_assoc_af (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ a ih =>
    rw [nat_add_mul_af a 1 b, Nat.one_mul, nat_add_mul_af (a * b) b c, ih]
    rw [nat_add_mul_af a 1 (b * c), Nat.one_mul]

theorem nat_add_left_cancel_af {k a b : Nat} (h : k + a = k + b) : a = b := by
  induction k with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem nat_add_right_cancel_af {k a b : Nat} (h : a + k = b + k) : a = b := by
  rw [Nat.add_comm a k, Nat.add_comm b k] at h
  exact nat_add_left_cancel_af h

theorem nat_mul_cancel_pos_af {k a b : Nat} (hk : 0 < k) (h : k * a = k * b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b' =>
      rw [Nat.mul_zero, Nat.mul_succ] at h
      cases k with
      | zero => exact False.elim (Nat.lt_irrefl 0 hk)
      | succ k' =>
        rw [Nat.add_succ] at h
        exact False.elim (Nat.noConfusion h)
  | succ a' ih =>
    cases b with
    | zero =>
      rw [Nat.mul_zero, Nat.mul_succ] at h
      cases k with
      | zero => exact False.elim (Nat.lt_irrefl 0 hk)
      | succ k' =>
        rw [Nat.add_succ] at h
        exact False.elim (Nat.noConfusion h)
    | succ b' =>
      rw [Nat.mul_succ, Nat.mul_succ] at h
      have h1 : k * a' = k * b' := nat_add_right_cancel_af h
      exact congrArg Nat.succ (ih h1)

theorem nat_le_of_mul_pos_right_af {a b d : Nat} (hd : 0 < d) (h : a * d ≤ b * d) : a ≤ b := by
  cases Nat.le_total a b with
  | inl hle => exact hle
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq =>
      rw [heq]
      exact Nat.le_refl a
    | inr hlt =>
      have h1 : b * d < a * d := Nat.mul_lt_mul_of_pos_right hlt hd
      exact False.elim (Nat.not_lt_of_ge h h1)

theorem nat_beq_true_eq_af {a b : Nat} (h : Nat.beq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b' => exact False.elim (Bool.noConfusion h)
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Bool.noConfusion h)
    | succ b' => exact congrArg Nat.succ (ih h)

theorem nat_beq_self_af (a : Nat) : Nat.beq a a = true := by
  induction a with
  | zero => rfl
  | succ a' ih => exact ih

theorem nat_beq_false_of_ne_af {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (nat_beq_true_eq_af hb))

theorem nat_blt_true_lt_af {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (Bool.noConfusion h)
    | succ b' => exact Nat.zero_lt_succ b'
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Bool.noConfusion h)
    | succ b' => exact Nat.succ_lt_succ (ih h)

theorem nat_blt_of_lt_af {a b : Nat} (h : a < b) : Nat.blt a b = true := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ b' => rfl
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero (Nat.succ a') h)
    | succ b' => exact ih (Nat.lt_of_succ_lt_succ h)

theorem nat_blt_false_of_ge_af {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases hb : Nat.blt a b with
  | false => rfl
  | true => exact False.elim (Nat.not_lt_of_ge h (nat_blt_true_lt_af hb))

theorem zdiff_pos (p : Nat) : ZDiff p 0 = Int.ofNat p := by
  unfold ZDiff Int.subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]

theorem zdiff_neg_zero (n : Nat) : ZDiff 0 (n + 1) = Int.negSucc n := rfl

theorem zdiff_succ_succ (p n : Nat) : ZDiff (p + 1) (n + 1) = ZDiff p n := by
  unfold ZDiff Int.subNatNat
  have h1 : (n + 1) - (p + 1) = n - p := Nat.succ_sub_succ_eq_sub n p
  have h2 : (p + 1) - (n + 1) = p - n := Nat.succ_sub_succ_eq_sub p n
  rw [h1]
  cases hsub : n - p with
  | zero => exact congrArg Int.ofNat h2
  | succ k => rfl

theorem zdiff_add_add (p n k : Nat) : ZDiff (p + k) (n + k) = ZDiff p n := by
  induction k with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, Nat.add_succ, zdiff_succ_succ]
    exact ih

theorem zdiff_pos_shift (k n : Nat) : ZDiff (n + k) n = Int.ofNat k := by
  rw [Nat.add_comm n k]
  have h := zdiff_add_add k 0 n
  rw [Nat.zero_add] at h
  rw [h]
  exact zdiff_pos k

theorem zdiff_neg_shift (p k : Nat) : ZDiff p (p + (k + 1)) = Int.negSucc k := by
  rw [Nat.add_comm p (k + 1)]
  have h := zdiff_add_add 0 (k + 1) p
  rw [Nat.zero_add] at h
  rw [h]
  rfl

theorem zdiff_self_zero (p : Nat) : ZDiff p p = 0 := by
  have h := zdiff_pos_shift 0 p
  rw [Nat.add_zero] at h
  exact h

theorem nat_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ k : Nat, a + k = b := by
  induction h with
  | refl => exact ⟨0, Nat.add_zero a⟩
  | step _ ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [← Nat.add_assoc, hk]

theorem zdiff_decomp (p n : Nat) :
    (∃ k : Nat, p = n + k ∧ ZDiff p n = Int.ofNat k) ∨
    (∃ k : Nat, n = p + (k + 1) ∧ ZDiff p n = Int.negSucc k) := by
  cases Nat.le_total n p with
  | inl hle =>
    apply Or.inl
    rcases nat_exists_add_of_le hle with ⟨k, hk⟩
    refine ⟨k, hk.symm, ?_⟩
    have hz := zdiff_pos_shift k n
    rw [hk] at hz
    exact hz
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq =>
      apply Or.inl
      exists 0
      rw [heq, Nat.add_zero]
      exact ⟨rfl, zdiff_self_zero n⟩
    | inr hlt =>
      apply Or.inr
      have hle1 : p + 1 ≤ n := hlt
      rcases nat_exists_add_of_le hle1 with ⟨k, hk⟩
      have hk2 : p + (k + 1) = n := by
        rw [Nat.add_comm k 1, ← Nat.add_assoc]
        exact hk
      refine ⟨k, hk2.symm, ?_⟩
      have hz := zdiff_neg_shift p k
      rw [hk2] at hz
      exact hz

theorem zdiff_eq_of_cross {a b c d : Nat} (h : a + d = c + b) : ZDiff a b = ZDiff c d := by
  have h1 : ZDiff a b = ZDiff (a + d) (b + d) := (zdiff_add_add a b d).symm
  have h2 : ZDiff c d = ZDiff (c + b) (d + b) := (zdiff_add_add c d b).symm
  rw [h1, h2, h, Nat.add_comm b d]

theorem zdiff_cross_of_eq {a b c d : Nat} (h : ZDiff a b = ZDiff c d) : a + d = c + b := by
  cases zdiff_decomp a b with
  | inl hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2] at h
      have hk : k1 = k2 := Int.ofNat.inj h
      rw [hk1, hk2, hk]
      rw [Nat.add_assoc, Nat.add_comm k2 d, ← Nat.add_assoc, Nat.add_comm b d]
      rw [Nat.add_assoc, Nat.add_comm b k2, ← Nat.add_assoc]
    | inr hcd =>
      rcases hcd with ⟨k2, _, hd2⟩
      rw [hd1, hd2] at h
      exact False.elim (Int.noConfusion h)
  | inr hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, _, hd2⟩
      rw [hd1, hd2] at h
      exact False.elim (Int.noConfusion h)
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2] at h
      have hk : k1 = k2 := Int.negSucc.inj h
      rw [hk1, hk2, hk]
      rw [← Nat.add_assoc a c (k2 + 1), Nat.add_comm a c, Nat.add_assoc c a (k2 + 1)]

theorem int_as_zdiff (x : Int) : ∃ p n : Nat, x = ZDiff p n := by
  cases x with
  | ofNat p => exact ⟨p, 0, (zdiff_pos p).symm⟩
  | negSucc n => exact ⟨0, n + 1, rfl⟩

theorem nat_four_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), Nat.add_comm b (c + d)]
  rw [Nat.add_assoc c d b, Nat.add_comm d b, ← Nat.add_assoc a c (b + d)]

theorem zdiff_add (a b c d : Nat) : ZDiff a b + ZDiff c d = ZDiff (a + c) (b + d) := by
  cases zdiff_decomp a b with
  | inl hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hsum : Int.ofNat k1 + Int.ofNat k2 = ZDiff (k1 + k2) 0 := (zdiff_pos (k1 + k2)).symm
      rw [hsum]
      apply zdiff_eq_of_cross
      rw [Nat.add_zero, hk1, hk2, nat_four_swap b k1 d k2, Nat.add_comm (b + d) (k1 + k2)]
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hsum : Int.ofNat k1 + Int.negSucc k2 = ZDiff k1 (k2 + 1) := rfl
      rw [hsum]
      apply zdiff_eq_of_cross
      rw [hk1, hk2]
      rw [Nat.add_comm k1 (b + (c + (k2 + 1))), Nat.add_assoc b (c + (k2 + 1)) k1]
      rw [Nat.add_assoc c (k2 + 1) k1, Nat.add_comm (k2 + 1) k1]
      rw [← Nat.add_assoc c k1 (k2 + 1), ← Nat.add_assoc b (c + k1) (k2 + 1)]
      rw [Nat.add_comm c k1, ← Nat.add_assoc b k1 c]
  | inr hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hsum : Int.negSucc k1 + Int.ofNat k2 = ZDiff k2 (k1 + 1) := rfl
      rw [hsum]
      apply zdiff_eq_of_cross
      rw [hk1, hk2]
      rw [Nat.add_comm k2 ((a + (k1 + 1)) + d), Nat.add_assoc (a + (k1 + 1)) d k2]
      rw [Nat.add_assoc a (k1 + 1) (d + k2), Nat.add_comm (k1 + 1) (d + k2)]
      rw [← Nat.add_assoc a (d + k2) (k1 + 1)]
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hsum : Int.negSucc k1 + Int.negSucc k2 = ZDiff 0 ((k1 + 1) + (k2 + 1)) := by
        have h1 : Int.negSucc k1 + Int.negSucc k2 = Int.negSucc (k1 + k2 + 1) := rfl
        have h2 : (k1 + 1) + (k2 + 1) = (k1 + k2 + 1) + 1 := by
          rw [nat_four_swap k1 1 k2 1, ← Nat.add_assoc (k1 + k2) 1 1]
        rw [h1, h2]
        rfl
      rw [hsum]
      apply zdiff_eq_of_cross
      rw [Nat.zero_add, hk1, hk2, nat_four_swap a (k1 + 1) c (k2 + 1)]

theorem zdiff_neg (a b : Nat) : -(ZDiff a b) = ZDiff b a := by
  cases zdiff_decomp a b with
  | inl hab =>
    rcases hab with ⟨k, hk, hd⟩
    rw [hd]
    cases k with
    | zero =>
      rw [Nat.add_zero] at hk
      rw [hk, zdiff_self_zero]
      rfl
    | succ k' =>
      have hneg : -(Int.ofNat (k' + 1)) = Int.negSucc k' := rfl
      rw [hneg, hk]
      exact (zdiff_neg_shift b k').symm
  | inr hab =>
    rcases hab with ⟨k, hk, hd⟩
    rw [hd]
    have hneg : -(Int.negSucc k) = Int.ofNat (k + 1) := rfl
    rw [hneg, hk]
    exact (zdiff_pos_shift (k + 1) a).symm

theorem zdiff_mul (a b c d : Nat) : ZDiff a b * ZDiff c d = ZDiff (a * c + b * d) (a * d + b * c) := by
  cases zdiff_decomp a b with
  | inl hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hmul : Int.ofNat k1 * Int.ofNat k2 = ZDiff (k1 * k2) 0 := (zdiff_pos (k1 * k2)).symm
      rw [hmul]
      apply zdiff_eq_of_cross
      rw [Nat.add_zero, hk1, hk2]
      rw [nat_add_mul_af b k1 (d + k2), Nat.mul_add b d k2, Nat.mul_add k1 d k2]
      rw [nat_add_mul_af b k1 d]
      rw [Nat.add_comm (k1 * k2) ((b * d + k1 * d) + (b * d + b * k2))]
      rw [nat_four_swap (b * d) (k1 * d) (b * d) (b * k2)]
      rw [Nat.add_assoc (b * d + b * d) (k1 * d + b * k2) (k1 * k2)]
      rw [nat_four_swap (b * d) (b * k2) (k1 * d) (k1 * k2)]
      rw [Nat.add_assoc (b * d + k1 * d) (b * k2 + k1 * k2) (b * d)]
      rw [Nat.add_comm (b * k2 + k1 * k2) (b * d)]
      rw [← Nat.add_assoc (b * d + k1 * d) (b * d) (b * k2 + k1 * k2)]
      rw [Nat.add_assoc (b * d) (k1 * d) (b * d), Nat.add_comm (k1 * d) (b * d)]
      rw [← Nat.add_assoc (b * d) (b * d) (k1 * d)]
      rw [Nat.add_assoc (b * d + b * d) (k1 * d) (b * k2 + k1 * k2)]
      rw [← Nat.add_assoc (k1 * d) (b * k2) (k1 * k2)]
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hmul : Int.ofNat k1 * Int.negSucc k2 = ZDiff 0 (k1 * (k2 + 1)) := by
        cases k1 with
        | zero =>
          show Int.negOfNat (0 * (k2 + 1)) = ZDiff 0 (0 * (k2 + 1))
          rw [Nat.zero_mul]
          rfl
        | succ k1' =>
          have h1 : Int.ofNat (k1' + 1) * Int.negSucc k2 = Int.negSucc (k1' * (k2 + 1) + k2) := by
            show Int.negOfNat ((k1' + 1) * (k2 + 1)) = Int.negSucc (k1' * (k2 + 1) + k2)
            rw [nat_add_mul_af k1' 1 (k2 + 1), Nat.one_mul, ← Nat.add_assoc]
            rfl
          have h2 : (k1' + 1) * (k2 + 1) = (k1' * (k2 + 1) + k2) + 1 := by
            rw [nat_add_mul_af k1' 1 (k2 + 1), Nat.one_mul, ← Nat.add_assoc]
          rw [h1, h2]
          rfl
      rw [hmul]
      apply zdiff_eq_of_cross
      rw [Nat.zero_add, hk1, hk2]
      rw [nat_add_mul_af b k1 (c + (k2 + 1)), Nat.mul_add b c (k2 + 1), Nat.mul_add k1 c (k2 + 1)]
      rw [nat_add_mul_af b k1 c]
      rw [nat_four_swap (b * c) (b * (k2 + 1)) (k1 * c) (k1 * (k2 + 1))]
      rw [Nat.add_assoc (b * c + k1 * c) (b * (k2 + 1) + k1 * (k2 + 1)) (b * c)]
      rw [Nat.add_comm (b * (k2 + 1) + k1 * (k2 + 1)) (b * c)]
      rw [← Nat.add_assoc (b * c) (b * (k2 + 1)) (k1 * (k2 + 1))]
      rw [← Nat.add_assoc (b * c + k1 * c) (b * c + b * (k2 + 1)) (k1 * (k2 + 1))]
  | inr hab =>
    rcases hab with ⟨k1, hk1, hd1⟩
    cases zdiff_decomp c d with
    | inl hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hmul : Int.negSucc k1 * Int.ofNat k2 = ZDiff 0 ((k1 + 1) * k2) := by
        cases k2 with
        | zero =>
          rw [Nat.mul_zero]
          rfl
        | succ k2' =>
          have h1 : Int.negSucc k1 * Int.ofNat (k2' + 1) = Int.negSucc ((k1 + 1) * k2' + k1) := by
            show Int.negOfNat ((k1 + 1) * (k2' + 1)) = Int.negSucc ((k1 + 1) * k2' + k1)
            rw [Nat.mul_add (k1 + 1) k2' 1, Nat.mul_one, ← Nat.add_assoc]
            rfl
          have h2 : (k1 + 1) * (k2' + 1) = ((k1 + 1) * k2' + k1) + 1 := by
            rw [Nat.mul_add (k1 + 1) k2' 1, Nat.mul_one, ← Nat.add_assoc]
          rw [h1, h2]
          rfl
      rw [hmul]
      apply zdiff_eq_of_cross
      rw [Nat.zero_add, hk1, hk2]
      rw [Nat.mul_add a d k2, nat_add_mul_af a (k1 + 1) d, nat_add_mul_af a (k1 + 1) (d + k2)]
      rw [Nat.mul_add a d k2, Nat.mul_add (k1 + 1) d k2]
      rw [nat_four_swap (a * d) (a * k2) (a * d) ((k1 + 1) * d)]
      rw [Nat.add_assoc (a * d + a * d) (a * k2 + (k1 + 1) * d) ((k1 + 1) * k2)]
      rw [Nat.add_assoc (a * k2) ((k1 + 1) * d) ((k1 + 1) * k2)]
      rw [Nat.add_comm (a * d) ((a * d + a * k2) + ((k1 + 1) * d + (k1 + 1) * k2))]
      rw [Nat.add_assoc (a * d + a * k2) ((k1 + 1) * d + (k1 + 1) * k2) (a * d)]
      rw [Nat.add_comm ((k1 + 1) * d + (k1 + 1) * k2) (a * d)]
      rw [← Nat.add_assoc (a * d + a * k2) (a * d) ((k1 + 1) * d + (k1 + 1) * k2)]
      rw [Nat.add_assoc (a * d) (a * k2) (a * d), Nat.add_comm (a * k2) (a * d)]
      rw [← Nat.add_assoc (a * d) (a * d) (a * k2)]
      rw [Nat.add_assoc (a * d + a * d) (a * k2) ((k1 + 1) * d + (k1 + 1) * k2)]
    | inr hcd =>
      rcases hcd with ⟨k2, hk2, hd2⟩
      rw [hd1, hd2]
      have hmul : Int.negSucc k1 * Int.negSucc k2 = ZDiff ((k1 + 1) * (k2 + 1)) 0 :=
        (zdiff_pos ((k1 + 1) * (k2 + 1))).symm
      rw [hmul]
      apply zdiff_eq_of_cross
      rw [Nat.add_zero, hk1, hk2]
      rw [Nat.mul_add a c (k2 + 1), nat_add_mul_af a (k1 + 1) c]
      rw [nat_add_mul_af a (k1 + 1) (c + (k2 + 1)), Nat.mul_add a c (k2 + 1), Nat.mul_add (k1 + 1) c (k2 + 1)]
      rw [Nat.add_comm ((k1 + 1) * (k2 + 1)) ((a * c + a * (k2 + 1)) + (a * c + (k1 + 1) * c))]
      rw [Nat.add_comm (a * c) ((a * c + a * (k2 + 1)) + ((k1 + 1) * c + (k1 + 1) * (k2 + 1)))]
      rw [Nat.add_assoc (a * c + a * (k2 + 1)) ((k1 + 1) * c + (k1 + 1) * (k2 + 1)) (a * c)]
      rw [Nat.add_comm ((k1 + 1) * c + (k1 + 1) * (k2 + 1)) (a * c)]
      rw [← Nat.add_assoc (a * c) ((k1 + 1) * c) ((k1 + 1) * (k2 + 1))]
      rw [← Nat.add_assoc (a * c + a * (k2 + 1)) (a * c + (k1 + 1) * c) ((k1 + 1) * (k2 + 1))]
      exact (Nat.add_zero _).symm

theorem iadd_comm (x y : Int) : x + y = y + x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_add, zdiff_add, Nat.add_comm a c, Nat.add_comm b d]

theorem iadd_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rcases int_as_zdiff z with ⟨e, f, rfl⟩
  rw [zdiff_add, zdiff_add, zdiff_add, zdiff_add, Nat.add_assoc, Nat.add_assoc]

theorem iadd_four_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [iadd_assoc a b (c + d), iadd_comm b (c + d)]
  rw [iadd_assoc c d b, iadd_comm d b, ← iadd_assoc a c (b + d)]

theorem iadd_zero (x : Int) : x + 0 = x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  have h0 : (0 : Int) = ZDiff 0 0 := rfl
  rw [h0, zdiff_add, Nat.add_zero, Nat.add_zero]

theorem izero_add (x : Int) : 0 + x = x := by
  rw [iadd_comm, iadd_zero]

theorem iadd_neg_right (x : Int) : x + -x = 0 := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rw [zdiff_neg, zdiff_add, Nat.add_comm b a]
  exact zdiff_self_zero (a + b)

theorem iadd_neg_left (x : Int) : -x + x = 0 := by
  rw [iadd_comm, iadd_neg_right]

theorem ineg_neg (x : Int) : -(-x) = x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rw [zdiff_neg, zdiff_neg]

theorem ineg_add (x y : Int) : -(x + y) = -x + -y := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_add, zdiff_neg, zdiff_neg, zdiff_neg, zdiff_add]

theorem isub_eq (x y : Int) : x - y = x + -y := rfl

theorem isub_self (x : Int) : x - x = 0 := iadd_neg_right x

theorem imul_comm (x y : Int) : x * y = y * x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_mul, zdiff_mul, Nat.mul_comm a c, Nat.mul_comm b d, Nat.mul_comm a d, Nat.mul_comm b c]
  rw [Nat.add_comm (d * a) (c * b)]

theorem imul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rcases int_as_zdiff z with ⟨e, f, rfl⟩
  rw [zdiff_mul, zdiff_mul, zdiff_mul, zdiff_mul]
  apply zdiff_eq_of_cross
  rw [nat_add_mul_af, nat_add_mul_af, nat_add_mul_af, nat_add_mul_af]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af]
  rw [nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af, nat_mul_assoc_af]
  rw [nat_four_swap (a * (c * e)) (b * (d * e)) (a * (d * f)) (b * (c * f))]
  rw [Nat.add_comm (b * (d * e)) (b * (c * f))]
  rw [nat_four_swap (a * (c * f)) (b * (d * f)) (a * (d * e)) (b * (c * e))]
  rw [Nat.add_comm (b * (d * f)) (b * (c * e))]

theorem imul_four_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [imul_assoc a b (c * d), imul_comm b (c * d)]
  rw [imul_assoc c d b, imul_comm d b, ← imul_assoc a c (b * d)]

theorem imul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rcases int_as_zdiff z with ⟨e, f, rfl⟩
  rw [zdiff_add, zdiff_mul, zdiff_mul, zdiff_mul, zdiff_add]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_four_swap (a * c) (a * e) (b * d) (b * f)]
  rw [nat_four_swap (a * d) (a * f) (b * c) (b * e)]

theorem iadd_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [imul_comm, imul_add, imul_comm z x, imul_comm z y]

theorem imul_zero (x : Int) : x * 0 = 0 := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  have h0 : (0 : Int) = ZDiff 0 0 := rfl
  rw [h0, zdiff_mul, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]

theorem izero_mul (x : Int) : 0 * x = 0 := by
  rw [imul_comm, imul_zero]

theorem imul_one (x : Int) : x * 1 = x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  have h1 : (1 : Int) = ZDiff 1 0 := rfl
  rw [h1, zdiff_mul, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]

theorem ione_mul (x : Int) : 1 * x = x := by
  rw [imul_comm, imul_one]

theorem ineg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_neg, zdiff_mul, zdiff_mul, zdiff_neg]
  rw [Nat.add_comm (b * c) (a * d), Nat.add_comm (b * d) (a * c)]

theorem imul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [imul_comm, ineg_mul, imul_comm]

theorem imul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [isub_eq, isub_eq, imul_add, imul_neg]

theorem isub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [isub_eq, isub_eq, iadd_mul, ineg_mul]

theorem iadd_left_cancel {k x y : Int} (h : k + x = k + y) : x = y := by
  have h1 : -k + (k + x) = -k + (k + y) := congrArg (fun t => -k + t) h
  rw [← iadd_assoc, ← iadd_assoc, iadd_neg_left, izero_add, izero_add] at h1
  exact h1

theorem iadd_right_cancel {k x y : Int} (h : x + k = y + k) : x = y := by
  rw [iadd_comm x k, iadd_comm y k] at h
  exact iadd_left_cancel h

theorem isub_eq_zero_iff {x y : Int} : x - y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 : (x - y) + y = 0 + y := congrArg (fun t => t + y) h
    rw [isub_eq, iadd_assoc, iadd_neg_left, iadd_zero, izero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact isub_self y

theorem itwo_mul (x : Int) : 2 * x = x + x := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, iadd_mul, ione_mul]

theorem ifour_mul (x : Int) : 4 * x = (x + x) + (x + x) := by
  have h4 : (4 : Int) = 2 + 2 := rfl
  rw [h4, iadd_mul, itwo_mul]

theorem i_add_sq (u v : Int) : (u + v) * (u + v) = (u * u + v * v) + 2 * (u * v) := by
  rw [iadd_mul, imul_add, imul_add, imul_comm v u]
  rw [iadd_four_swap (u * u) (u * v) (u * v) (v * v)]
  rw [iadd_comm (u * v) (v * v), ← iadd_assoc (u * u + u * v) (v * v) (u * v)]
  rw [iadd_assoc (u * u) (u * v) (v * v), iadd_comm (u * v) (v * v)]
  rw [← iadd_assoc (u * u) (v * v) (u * v), iadd_assoc (u * u + v * v) (u * v) (u * v)]
  rw [← itwo_mul (u * v)]

theorem i_sub_sq (u v : Int) : (u - v) * (u - v) = (u * u + v * v) - 2 * (u * v) := by
  rw [isub_eq, i_add_sq, ineg_mul, imul_neg, ineg_neg, imul_neg, imul_neg, ← isub_eq]

theorem i_sub_sq_add_4mul (u v : Int) :
    (u - v) * (u - v) + 4 * (u * v) = (u + v) * (u + v) := by
  rw [i_sub_sq, i_add_sq, isub_eq, iadd_assoc]
  have h24 : -(2 * (u * v)) + 4 * (u * v) = 2 * (u * v) := by
    have h4 : (4 : Int) = 2 + 2 := rfl
    rw [h4, iadd_mul, ← iadd_assoc, iadd_neg_left, izero_add]
  rw [h24]

theorem i_brahmagupta (p q x y : Int) :
    (p * x - q * y) * (p * x - q * y) + (q * x + p * y) * (q * x + p * y) =
    (p * p + q * q) * (x * x + y * y) := by
  rw [i_sub_sq, i_add_sq, isub_eq]
  have hmid : (p * x) * (q * y) = (q * x) * (p * y) := by
    rw [imul_four_swap p x q y, imul_four_swap q x p y, imul_comm p q]
  rw [hmid]
  rw [iadd_four_swap ((p * x) * (p * x) + (q * y) * (q * y)) (-(2 * ((q * x) * (p * y))))
                     ((q * x) * (q * x) + (p * y) * (p * y)) (2 * ((q * x) * (p * y)))]
  rw [iadd_neg_left, iadd_zero]
  rw [imul_four_swap p x p x, imul_four_swap q y q y, imul_four_swap q x q x, imul_four_swap p y p y]
  rw [iadd_four_swap (p * p * (x * x)) (q * q * (y * y)) (q * q * (x * x)) (p * p * (y * y))]
  rw [iadd_comm (q * q * (y * y)) (p * p * (y * y))]
  rw [← iadd_mul (p * p) (q * q) (x * x), ← iadd_mul (p * p) (q * q) (y * y), ← imul_add]

theorem izdiff_le_iff_nonneg (x y : Int) : (x ≤ y) ↔ (∃ k : Nat, y = x + Int.ofNat k) := by
  constructor
  · intro h
    have hnn : Int.NonNeg (y - x) := h
    generalize hd : y - x = d at hnn
    cases hnn with
    | mk k =>
      exists k
      have h1 : x + (y - x) = x + Int.ofNat k := congrArg (fun t => x + t) hd
      rw [isub_eq, iadd_comm y (-x), ← iadd_assoc, iadd_neg_right, izero_add] at h1
      exact h1
  · intro h
    rcases h with ⟨k, hk⟩
    have h1 : y - x = Int.ofNat k := by
      rw [hk, isub_eq, iadd_comm x (Int.ofNat k), iadd_assoc, iadd_neg_right, iadd_zero]
    show Int.NonNeg (y - x)
    rw [h1]
    exact Int.NonNeg.mk k

theorem ile_refl_af (x : Int) : x ≤ x := by
  apply (izdiff_le_iff_nonneg x x).2
  exists 0
  exact (iadd_zero x).symm

theorem ile_trans_af {x y z : Int} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  rcases (izdiff_le_iff_nonneg x y).1 hxy with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg y z).1 hyz with ⟨k2, hk2⟩
  apply (izdiff_le_iff_nonneg x z).2
  exists (k1 + k2)
  rw [hk2, hk1, iadd_assoc]
  rfl

theorem iadd_le_iadd_af {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rcases (izdiff_le_iff_nonneg a b).1 h1 with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg c d).1 h2 with ⟨k2, hk2⟩
  apply (izdiff_le_iff_nonneg (a + c) (b + d)).2
  exists (k1 + k2)
  rw [hk1, hk2]
  have hnat : Int.ofNat (k1 + k2) = Int.ofNat k1 + Int.ofNat k2 := rfl
  rw [hnat, iadd_four_swap]

theorem imul_nonneg_af {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rcases (izdiff_le_iff_nonneg 0 x).1 hx with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 0 y).1 hy with ⟨k2, hk2⟩
  rw [izero_add] at hk1
  rw [izero_add] at hk2
  apply (izdiff_le_iff_nonneg 0 (x * y)).2
  exists (k1 * k2)
  rw [izero_add, hk1, hk2]
  rfl

theorem isq_nonneg_af (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    apply (izdiff_le_iff_nonneg 0 (Int.ofNat n * Int.ofNat n)).2
    exists (n * n)
    rw [izero_add]
    rfl
  | negSucc n =>
    apply (izdiff_le_iff_nonneg 0 (Int.negSucc n * Int.negSucc n)).2
    exists ((n + 1) * (n + 1))
    rw [izero_add]
    rfl

/- Finite sums, vectors, and matrices (exact Int) -/

def finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n (fun _ => 0) + 0 = 0
    rw [ih, iadd_zero]

theorem finSum_ext (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n f + f n = finSum n g + g n
    have hlt : n < n + 1 := Nat.lt_succ_self n
    rw [ih (fun i hi => h i (Nat.lt_trans hi hlt)), h n hlt]

theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n (fun i => f i + g i) + (f n + g n) = (finSum n f + f n) + (finSum n g + g n)
    rw [ih, iadd_four_swap]

theorem finSum_scale (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => exact (imul_zero c).symm
  | succ n ih =>
    show finSum n (fun i => c * f i) + c * f n = c * (finSum n f + f n)
    rw [ih, imul_add]

theorem finSum_scale_right (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  have h1 : finSum n (fun i => f i * c) = finSum n (fun i => c * f i) :=
    finSum_ext n _ _ (fun i _ => imul_comm (f i) c)
  rw [h1, finSum_scale, imul_comm]

theorem finSum_neg (n : Nat) (f : Nat → Int) :
    finSum n (fun i => -(f i)) = -(finSum n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n (fun i => -(f i)) + -(f n) = -(finSum n f + f n)
    rw [ih, ineg_add]

theorem finSum_sub (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  rw [isub_eq]
  have h1 : finSum n (fun i => f i - g i) = finSum n (fun i => f i + -(g i)) := rfl
  rw [h1, finSum_add, finSum_neg]

theorem finSum_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact ile_refl_af 0
  | succ n ih =>
    show 0 ≤ finSum n f + f n
    have hlt : n < n + 1 := Nat.lt_succ_self n
    have h3 := iadd_le_iadd_af (ih (fun i hi => h i (Nat.lt_trans hi hlt))) (h n hlt)
    rw [iadd_zero] at h3
    exact h3

theorem finSum_swap (m n : Nat) (f : Nat → Nat → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero n).symm
  | succ m ih =>
    show finSum m (fun i => finSum n (fun j => f i j)) + finSum n (fun j => f m j) =
         finSum n (fun j => finSum m (fun i => f i j) + f m j)
    rw [ih, finSum_add]

theorem finSum_delta (n k : Nat) (hk : k < n) (v : Int) :
    finSum n (fun i => if Nat.beq i k then v else 0) = v := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    show finSum n (fun i => if Nat.beq i k then v else 0) + (if Nat.beq n k then v else 0) = v
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl heq =>
      have hprev : finSum n (fun i => if Nat.beq i k then v else 0) = 0 := by
        have hEqZ : finSum n (fun i => if Nat.beq i k then v else 0) = finSum n (fun _ => 0) := by
          apply finSum_ext
          intro i hi
          have hne : i ≠ k := by
            rw [heq]
            exact Nat.ne_of_lt hi
          rw [nat_beq_false_of_ne_af hne]
          rfl
        rw [hEqZ, finSum_zero]
      rw [hprev, ← heq, nat_beq_self_af, izero_add]
      rfl
    | inr hlt =>
      rw [nat_beq_false_of_ne_af (Nat.ne_of_gt hlt), ih hlt]
      exact iadd_zero v

abbrev Vec := Nat → Int
abbrev Mat := Nat → Nat → Int

def dot (d : Nat) (x y : Vec) : Int := finSum d (fun i => x i * y i)
def normSq (d : Nat) (x : Vec) : Int := dot d x x
def matVec (d : Nat) (M : Mat) (x : Vec) : Vec := fun i => finSum d (fun j => M i j * x j)
def matT (M : Mat) : Mat := fun i j => M j i
def matMul (d : Nat) (A B : Mat) : Mat := fun i j => finSum d (fun k => A i k * B k j)
def vecAdd (x y : Vec) : Vec := fun i => x i + y i
def vecSub (x y : Vec) : Vec := fun i => x i - y i
def vecScale (c : Int) (x : Vec) : Vec := fun i => c * x i
def spikeVec (k : Nat) (c : Int) : Vec := fun i => if Nat.beq i k then c else 0

theorem dot_comm (d : Nat) (x y : Vec) : dot d x y = dot d y x := by
  unfold dot
  exact finSum_ext d _ _ (fun i _ => imul_comm (x i) (y i))

theorem dot_add_left (d : Nat) (x y z : Vec) :
    dot d (vecAdd x y) z = dot d x z + dot d y z := by
  unfold dot vecAdd
  have h1 : finSum d (fun i => (x i + y i) * z i) = finSum d (fun i => x i * z i + y i * z i) :=
    finSum_ext d _ _ (fun i _ => iadd_mul (x i) (y i) (z i))
  rw [h1, finSum_add]

theorem dot_add_right (d : Nat) (x y z : Vec) :
    dot d x (vecAdd y z) = dot d x y + dot d x z := by
  rw [dot_comm, dot_add_left, dot_comm d y x, dot_comm d z x]

theorem dot_sub_left (d : Nat) (x y z : Vec) :
    dot d (vecSub x y) z = dot d x z - dot d y z := by
  unfold dot vecSub
  have h1 : finSum d (fun i => (x i - y i) * z i) = finSum d (fun i => x i * z i - y i * z i) :=
    finSum_ext d _ _ (fun i _ => isub_mul (x i) (y i) (z i))
  rw [h1, finSum_sub]

theorem dot_sub_right (d : Nat) (x y z : Vec) :
    dot d x (vecSub y z) = dot d x y - dot d x z := by
  rw [dot_comm, dot_sub_left, dot_comm d y x, dot_comm d z x]

theorem dot_scale_left (d : Nat) (c : Int) (x y : Vec) :
    dot d (vecScale c x) y = c * dot d x y := by
  unfold dot vecScale
  have h1 : finSum d (fun i => (c * x i) * y i) = finSum d (fun i => c * (x i * y i)) :=
    finSum_ext d _ _ (fun i _ => imul_assoc c (x i) (y i))
  rw [h1, finSum_scale]

theorem dot_scale_right (d : Nat) (c : Int) (x y : Vec) :
    dot d x (vecScale c y) = c * dot d x y := by
  rw [dot_comm, dot_scale_left, dot_comm]

theorem normSq_nonneg (d : Nat) (x : Vec) : 0 ≤ normSq d x := by
  unfold normSq dot
  exact finSum_nonneg d (fun i => x i * x i) (fun i _ => isq_nonneg_af (x i))

theorem normSq_diff_eq_dot_add_sub (d : Nat) (y x : Vec) :
    dot d (vecAdd y x) (vecSub y x) = normSq d y - normSq d x := by
  unfold normSq
  rw [dot_add_left, dot_sub_right, dot_sub_right, dot_comm d x y]
  rw [isub_eq, isub_eq, isub_eq]
  rw [iadd_four_swap (dot d y y) (-(dot d y x)) (dot d y x) (-(dot d x x))]
  rw [iadd_assoc (dot d y y) (dot d y x), ← iadd_assoc (dot d y x) (-(dot d y x)), iadd_neg_right, izero_add]

theorem dot_matVec_transpose (d : Nat) (M : Mat) (x y : Vec) :
    dot d (matVec d M x) y = dot d x (matVec d (matT M) y) := by
  unfold dot matVec matT
  have hL : finSum d (fun i => finSum d (fun j => M i j * x j) * y i) =
            finSum d (fun i => finSum d (fun j => (M i j * x j) * y i)) :=
    finSum_ext d _ _ (fun i _ => (finSum_scale_right d (y i) (fun j => M i j * x j)).symm)
  have hR : finSum d (fun j => x j * finSum d (fun i => M i j * y i)) =
            finSum d (fun j => finSum d (fun i => x j * (M i j * y i))) :=
    finSum_ext d _ _ (fun j _ => (finSum_scale d (x j) (fun i => M i j * y i)).symm)
  rw [hL, hR, finSum_swap]
  apply finSum_ext
  intro j _
  apply finSum_ext
  intro i _
  rw [imul_comm (M i j) (x j), imul_assoc (x j) (M i j) (y i)]

theorem matVec_add (d : Nat) (M : Mat) (x y : Vec) (i : Nat) :
    matVec d M (vecAdd x y) i = matVec d M x i + matVec d M y i := by
  unfold matVec vecAdd
  have h1 : finSum d (fun j => M i j * (x j + y j)) = finSum d (fun j => M i j * x j + M i j * y j) :=
    finSum_ext d _ _ (fun j _ => imul_add (M i j) (x j) (y j))
  rw [h1, finSum_add]

theorem matVec_mul_assoc (d : Nat) (A B : Mat) (x : Vec) (i : Nat) :
    matVec d (matMul d A B) x i = matVec d A (matVec d B x) i := by
  unfold matVec matMul
  have hL : finSum d (fun j => finSum d (fun k => A i k * B k j) * x j) =
            finSum d (fun j => finSum d (fun k => (A i k * B k j) * x j)) :=
    finSum_ext d _ _ (fun j _ => (finSum_scale_right d (x j) (fun k => A i k * B k j)).symm)
  have hR : finSum d (fun k => A i k * finSum d (fun j => B k j * x j)) =
            finSum d (fun k => finSum d (fun j => A i k * (B k j * x j))) :=
    finSum_ext d _ _ (fun k _ => (finSum_scale d (A i k) (fun j => B k j * x j)).symm)
  rw [hL, hR, finSum_swap]
  apply finSum_ext
  intro k _
  apply finSum_ext
  intro j _
  exact imul_assoc (A i k) (B k j) (x j)
/-! =========================================================================
    SECTION 0b: ADDITIONAL ORDER, CANCELLATION & VECTOR HELPERS
    ========================================================================= -/

def eyeMat : Mat := fun i j => if Nat.beq i j then 1 else 0
def basisVec (k : Nat) : Vec := fun i => if Nat.beq i k then 1 else 0

theorem ile_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  rcases (izdiff_le_iff_nonneg 0 (b - a)).1 h with ⟨k, hk⟩
  rw [izero_add] at hk
  apply (izdiff_le_iff_nonneg a b).2
  exists k
  have h1 : a + (b - a) = a + Int.ofNat k := congrArg (fun t => a + t) hk
  rw [isub_eq, iadd_comm b (-a), ← iadd_assoc, iadd_neg_right, izero_add] at h1
  exact h1

theorem int_zero_or_pos_of_nonneg {a : Int} (h : 0 ≤ a) : a = 0 ∨ 1 ≤ a := by
  rcases (izdiff_le_iff_nonneg 0 a).1 h with ⟨k, hk⟩
  rw [izero_add] at hk
  cases k with
  | zero => exact Or.inl hk
  | succ m =>
    apply Or.inr
    apply (izdiff_le_iff_nonneg 1 a).2
    exists m
    rw [hk]
    have h1 : Int.ofNat (m + 1) = (1 : Int) + Int.ofNat m := by
      rw [Nat.add_comm m 1]
      rfl
    exact h1

theorem int_mul_pos_of_pos {a b : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  rcases (izdiff_le_iff_nonneg 1 a).1 ha with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 1 b).1 hb with ⟨k2, hk2⟩
  apply (izdiff_le_iff_nonneg 1 (a * b)).2
  exists (k1 + k2 + k1 * k2)
  rw [hk1, hk2, imul_add, iadd_mul, iadd_mul, imul_one, ione_mul, imul_one]
  rw [iadd_assoc (1 : Int) (Int.ofNat k1) (Int.ofNat k2 + Int.ofNat k1 * Int.ofNat k2)]
  rw [← iadd_assoc (Int.ofNat k1) (Int.ofNat k2) (Int.ofNat k1 * Int.ofNat k2)]
  rfl

theorem int_nonneg_of_mul_pos_left {c x : Int} (hc : 1 ≤ c) (h : 0 ≤ c * x) : 0 ≤ x := by
  rcases (izdiff_le_iff_nonneg 1 c).1 hc with ⟨k, hk⟩
  have hck : c = Int.ofNat (k + 1) := by
    rw [hk, Nat.add_comm k 1]
    rfl
  cases x with
  | ofNat n =>
    apply (izdiff_le_iff_nonneg 0 (Int.ofNat n)).2
    exists n
    rw [izero_add]
  | negSucc m =>
    rw [hck] at h
    rcases (izdiff_le_iff_nonneg 0 (Int.ofNat (k + 1) * Int.negSucc m)).1 h with ⟨r, hr⟩
    rw [izero_add] at hr
    have hprod : Int.ofNat (k + 1) * Int.negSucc m = Int.negSucc (k * (m + 1) + m) := by
      change Int.negSucc ((k + 1) * (m + 1) - 1) = Int.negSucc (k * (m + 1) + m)
      have hpos : (k + 1) * (m + 1) = (k * (m + 1) + m) + 1 := by
        rw [nat_add_mul_af k 1 (m + 1), Nat.one_mul, ← Nat.add_assoc]
      rw [hpos]
      rfl
    rw [hprod] at hr
    exact False.elim (Int.noConfusion hr)

theorem int_nonneg_of_two_mul {x : Int} (h : 0 ≤ 2 * x) : 0 ≤ x := by
  have h2 : (1 : Int) ≤ 2 := by
    apply (izdiff_le_iff_nonneg 1 2).2
    exists 1
  exact int_nonneg_of_mul_pos_left h2 h

theorem int_eq_zero_of_add_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) :
    a = 0 ∧ b = 0 := by
  rcases (izdiff_le_iff_nonneg 0 a).1 ha with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 0 b).1 hb with ⟨k2, hk2⟩
  rw [izero_add] at hk1
  rw [izero_add] at hk2
  rw [hk1, hk2] at hab
  have hnat : Int.ofNat (k1 + k2) = Int.ofNat 0 := hab
  have hsum : k1 + k2 = 0 := Int.ofNat.inj hnat
  cases k1 with
  | zero =>
    rw [Nat.zero_add] at hsum
    exact ⟨hk1, by rw [hk2, hsum]; rfl⟩
  | succ m =>
    rw [Nat.succ_add] at hsum
    exact False.elim (Nat.noConfusion hsum)

theorem int_eq_zero_of_sq_zero {a : Int} (h : a * a = 0) : a = 0 := by
  cases a with
  | ofNat n =>
    have hn : n * n = 0 := Int.ofNat.inj h
    cases n with
    | zero => rfl
    | succ m =>
      rw [Nat.succ_mul, Nat.add_succ] at hn
      exact False.elim (Nat.noConfusion hn)
  | negSucc n =>
    have hn : (n + 1) * (n + 1) = 0 := Int.ofNat.inj h
    rw [Nat.succ_mul, Nat.add_succ] at hn
    exact False.elim (Nat.noConfusion hn)

theorem normSq_scale (d : Nat) (c : Int) (x : Vec) :
    normSq d (vecScale c x) = (c * c) * normSq d x := by
  unfold normSq
  rw [dot_scale_left, dot_scale_right, ← imul_assoc]

theorem normSq_zero_entry (d : Nat) (v : Vec) (h : normSq d v = 0) :
    ∀ i, i < d → v i = 0 := by
  induction d with
  | zero =>
    intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have hsplit : normSq n v + v n * v n = 0 := h
    have hboth := int_eq_zero_of_add_nonneg (normSq_nonneg n v) (isq_nonneg_af (v n)) hsplit
    intro i hi
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl heq =>
      rw [heq]
      exact int_eq_zero_of_sq_zero hboth.2
    | inr hlt => exact ih hboth.1 i hlt

theorem dot_zero_of_normSq_zero (d : Nat) (u v : Vec) (h : normSq d v = 0) :
    dot d u v = 0 := by
  unfold dot
  have h0 : finSum d (fun i => u i * v i) = finSum d (fun _ => 0) := by
    apply finSum_ext
    intro i hi
    rw [normSq_zero_entry d v h i hi, imul_zero]
  rw [h0, finSum_zero]

/-! =========================================================================
    SECTION 1: ARBITRARY-DIMENSION LAGRANGE IDENTITY & CAUCHY-SCHWARZ
    ========================================================================= -/

def lagrangeSum (d : Nat) (u v : Vec) : Int :=
  finSum d (fun i => finSum d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i)))

theorem lagrangeSum_nonneg (d : Nat) (u v : Vec) : 0 ≤ lagrangeSum d u v := by
  unfold lagrangeSum
  apply finSum_nonneg
  intro i _
  apply finSum_nonneg
  intro j _
  exact isq_nonneg_af (u i * v j - u j * v i)

theorem lagrange_term_expand (ui uj vi vj : Int) :
    (ui * vj - uj * vi) * (ui * vj - uj * vi) =
    ((ui * ui) * (vj * vj) - 2 * ((ui * vi) * (uj * vj))) + (uj * uj) * (vi * vi) := by
  rw [i_sub_sq]
  rw [imul_four_swap ui vj ui vj, imul_four_swap uj vi uj vi]
  have hmid : (ui * vj) * (uj * vi) = (ui * vi) * (uj * vj) := by
    rw [imul_four_swap ui vj uj vi, imul_comm vj vi, imul_four_swap ui uj vi vj]
  rw [hmid, isub_eq, isub_eq]
  rw [iadd_assoc ((ui * ui) * (vj * vj)) ((uj * uj) * (vi * vi)) (-(2 * ((ui * vi) * (uj * vj))))]
  rw [iadd_comm ((uj * uj) * (vi * vi)) (-(2 * ((ui * vi) * (uj * vj))))]
  rw [← iadd_assoc]

theorem lagrange_identity (d : Nat) (u v : Vec) :
    lagrangeSum d u v = 2 * (normSq d u * normSq d v - dot d u v * dot d u v) := by
  unfold lagrangeSum
  have hexp :
      finSum d (fun i => finSum d (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) =
      finSum d (fun i => finSum d (fun j =>
        ((u i * u i) * (v j * v j) - 2 * ((u i * v i) * (u j * v j))) +
        (u j * u j) * (v i * v i))) :=
    finSum_ext d _ _ (fun i _ => finSum_ext d _ _ (fun j _ => lagrange_term_expand (u i) (u j) (v i) (v j)))
  rw [hexp]
  have hsplit1 :
      finSum d (fun i => finSum d (fun j =>
        ((u i * u i) * (v j * v j) - 2 * ((u i * v i) * (u j * v j))) +
        (u j * u j) * (v i * v i))) =
      finSum d (fun i =>
        (finSum d (fun j => (u i * u i) * (v j * v j)) -
         finSum d (fun j => 2 * ((u i * v i) * (u j * v j)))) +
        finSum d (fun j => (u j * u j) * (v i * v i))) :=
    finSum_ext d _ _ (fun i _ => by rw [finSum_add, finSum_sub])
  rw [hsplit1, finSum_add, finSum_sub]
  have hT1 : finSum d (fun i => finSum d (fun j => (u i * u i) * (v j * v j))) =
      normSq d u * normSq d v := by
    have h1 : finSum d (fun i => finSum d (fun j => (u i * u i) * (v j * v j))) =
        finSum d (fun i => (u i * u i) * normSq d v) :=
      finSum_ext d _ _ (fun i _ => finSum_scale d (u i * u i) (fun j => v j * v j))
    rw [h1, finSum_scale_right]
    rfl
  have hT3 : finSum d (fun i => finSum d (fun j => (u j * u j) * (v i * v i))) =
      normSq d u * normSq d v := by
    rw [finSum_swap]
    have h1 : finSum d (fun j => finSum d (fun i => (u j * u j) * (v i * v i))) =
        finSum d (fun j => (u j * u j) * normSq d v) :=
      finSum_ext d _ _ (fun j _ => finSum_scale d (u j * u j) (fun i => v i * v i))
    rw [h1, finSum_scale_right]
    rfl
  have hT2 : finSum d (fun i => finSum d (fun j => 2 * ((u i * v i) * (u j * v j)))) =
      2 * (dot d u v * dot d u v) := by
    have h1 : finSum d (fun i => finSum d (fun j => 2 * ((u i * v i) * (u j * v j)))) =
        finSum d (fun i => 2 * ((u i * v i) * dot d u v)) :=
      finSum_ext d _ _ (fun i _ => by rw [finSum_scale, finSum_scale]; rfl)
    rw [h1, finSum_scale, finSum_scale_right]
    rfl
  rw [hT1, hT2, hT3]
  rw [isub_eq, iadd_assoc, iadd_comm (-(2 * (dot d u v * dot d u v))) (normSq d u * normSq d v)]
  rw [← iadd_assoc, ← itwo_mul, ← isub_eq, ← imul_sub]

theorem gramDet2_nonneg (d : Nat) (u v : Vec) :
    0 ≤ normSq d u * normSq d v - dot d u v * dot d u v := by
  apply int_nonneg_of_two_mul
  rw [← lagrange_identity d u v]
  exact lagrangeSum_nonneg d u v

theorem cauchy_schwarz_int (d : Nat) (u v : Vec) :
    dot d u v * dot d u v ≤ normSq d u * normSq d v :=
  ile_of_sub_nonneg (gramDet2_nonneg d u v)

/-! =========================================================================
    SECTION 2: EXACT O(d)/SO(d), SCALED-ORTHOGONAL & RESCALING INVARIANCE
    ========================================================================= -/

def IsScaledOrthogonal (d : Nat) (c : Int) (Q : Mat) : Prop :=
  ∀ x y : Vec, dot d (matVec d Q x) (matVec d Q y) = c * dot d x y

def IsOrthogonal (d : Nat) (Q : Mat) : Prop :=
  ∀ x y : Vec, dot d (matVec d Q x) (matVec d Q y) = dot d x y

theorem orth_is_scaled_orth_one (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) :
    IsScaledOrthogonal d 1 Q := by
  intro x y
  rw [ione_mul]
  exact hQ x y

theorem matT_mul_eq_scaled_eye_implies_scaled_orth (d : Nat) (c : Int) (Q : Mat)
    (hM : ∀ i j, i < d → j < d → matMul d (matT Q) Q i j = c * eyeMat i j) :
    IsScaledOrthogonal d c Q := by
  intro x y
  rw [dot_matVec_transpose]
  have hvec : ∀ i, i < d → matVec d (matT Q) (matVec d Q y) i = c * y i := by
    intro i hi
    rw [← matVec_mul_assoc]
    unfold matVec
    have h1 : finSum d (fun j => matMul d (matT Q) Q i j * y j) =
        finSum d (fun j => if Nat.beq j i then c * y i else 0) := by
      apply finSum_ext
      intro j hj
      rw [hM i j hi hj]
      unfold eyeMat
      cases hb : Nat.beq i j with
      | true =>
        have heq : i = j := nat_beq_true_eq_af hb
        rw [heq, nat_beq_self_af]
        change (c * 1) * y j = c * y j
        rw [imul_one]
      | false =>
        have hne : j ≠ i := by
          intro hji
          rw [hji, nat_beq_self_af] at hb
          exact Bool.noConfusion hb
        rw [nat_beq_false_of_ne_af hne]
        change (c * 0) * y j = 0
        rw [imul_zero, izero_mul]
    rw [h1]
    exact finSum_delta d i hi (c * y i)
  unfold dot
  have h2 : finSum d (fun i => x i * matVec d (matT Q) (matVec d Q y) i) =
      finSum d (fun i => c * (x i * y i)) := by
    apply finSum_ext
    intro i hi
    rw [hvec i hi, imul_comm (x i) (c * y i), imul_assoc, imul_comm (y i) (x i)]
  rw [h2, finSum_scale]

theorem matT_mul_eq_eye_implies_orth (d : Nat) (Q : Mat)
    (hM : ∀ i j, i < d → j < d → matMul d (matT Q) Q i j = eyeMat i j) :
    IsOrthogonal d Q := by
  have hs := matT_mul_eq_scaled_eye_implies_scaled_orth d 1 Q (fun i j hi hj => by
    rw [ione_mul]; exact hM i j hi hj)
  intro x y
  rw [hs x y, ione_mul]

/-- Exact cyclic triple Gram product p_{ijk} = <u,v><v,w><w,u>. -/
def tripleProd (d : Nat) (u v w : Vec) : Int :=
  dot d u v * dot d v w * dot d w u

/-- Exact 3x3 Gram determinant det G(u, v, w) in arbitrary dimension d. -/
def gramDet3 (d : Nat) (u v w : Vec) : Int :=
  normSq d u * normSq d v * normSq d w
  + 2 * (dot d u v * dot d v w * dot d w u)
  - normSq d u * (dot d v w * dot d v w)
  - normSq d v * (dot d w u * dot d w u)
  - normSq d w * (dot d u v * dot d u v)

/-- Spherical equal-norm specialization det G_{ijk} on S^{d-1}(S). -/
def sphereGramDet3 (S a b c : Int) : Int :=
  S * S * S + 2 * (a * b * c) - S * (a * a + b * b + c * c)

theorem poly_sphereGramDet3 (S a b c : Int) :
    S * S * S + 2 * (a * b * c) - S * (b * b) - S * (c * c) - S * (a * a) =
    sphereGramDet3 S a b c := by
  unfold sphereGramDet3
  rw [imul_add, imul_add]
  rw [isub_eq, isub_eq, isub_eq, isub_eq, ineg_add, ineg_add]
  rw [iadd_assoc (S * S * S + 2 * (a * b * c)) (-(S * (b * b))) (-(S * (c * c)))]
  rw [iadd_assoc (S * S * S + 2 * (a * b * c)) (-(S * (b * b)) + -(S * (c * c))) (-(S * (a * a)))]
  rw [iadd_comm (-(S * (b * b)) + -(S * (c * c))) (-(S * (a * a)))]
  rw [← iadd_assoc (-(S * (a * a))) (-(S * (b * b))) (-(S * (c * c)))]

theorem gramDet3_eq_sphereGramDet3 (d : Nat) (S : Int) (u v w : Vec)
    (hu : normSq d u = S) (hv : normSq d v = S) (hw : normSq d w = S) :
    gramDet3 d u v w = sphereGramDet3 S (dot d u v) (dot d v w) (dot d w u) := by
  unfold gramDet3
  rw [hu, hv, hw]
  exact poly_sphereGramDet3 S (dot d u v) (dot d v w) (dot d w u)

theorem dot_orth_invariant (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v : Vec) :
    dot d (matVec d Q u) (matVec d Q v) = dot d u v :=
  hQ u v

theorem normSq_orth_invariant (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u : Vec) :
    normSq d (matVec d Q u) = normSq d u :=
  hQ u u

theorem tripleProd_orth_invariant (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v w : Vec) :
    tripleProd d (matVec d Q u) (matVec d Q v) (matVec d Q w) = tripleProd d u v w := by
  unfold tripleProd
  rw [hQ u v, hQ v w, hQ w u]

theorem tripleProd_orth_zero_drift (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v w : Vec) :
    tripleProd d (matVec d Q u) (matVec d Q v) (matVec d Q w) - tripleProd d u v w = 0 := by
  rw [tripleProd_orth_invariant d Q hQ u v w, isub_self]

theorem gramDet3_orth_invariant (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v w : Vec) :
    gramDet3 d (matVec d Q u) (matVec d Q v) (matVec d Q w) = gramDet3 d u v w := by
  unfold gramDet3 normSq
  rw [hQ u u, hQ v v, hQ w w, hQ u v, hQ v w, hQ w u]

theorem gramDet3_orth_zero_drift (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v w : Vec) :
    gramDet3 d (matVec d Q u) (matVec d Q v) (matVec d Q w) - gramDet3 d u v w = 0 := by
  rw [gramDet3_orth_invariant d Q hQ u v w, isub_self]

theorem tripleProd_scaled_orth (d : Nat) (c : Int) (Q : Mat) (hQ : IsScaledOrthogonal d c Q)
    (u v w : Vec) :
    tripleProd d (matVec d Q u) (matVec d Q v) (matVec d Q w) =
    (c * c * c) * tripleProd d u v w := by
  unfold tripleProd
  rw [hQ u v, hQ v w, hQ w u]
  rw [imul_four_swap c (dot d u v) c (dot d v w)]
  rw [imul_four_swap (c * c) (dot d u v * dot d v w) c (dot d w u)]

theorem poly_gramDet3_scaled (c su sv sw a b g : Int) :
    (c * su) * (c * sv) * (c * sw)
    + 2 * ((c * a) * (c * b) * (c * g))
    - (c * su) * ((c * b) * (c * b))
    - (c * sv) * ((c * g) * (c * g))
    - (c * sw) * ((c * a) * (c * a)) =
    (c * c * c) * (su * sv * sw + 2 * (a * b * g) - su * (b * b) - sv * (g * g) - sw * (a * a)) := by
  have h1 : (c * su) * (c * sv) * (c * sw) = (c * c * c) * (su * sv * sw) := by
    rw [imul_four_swap c su c sv, imul_four_swap (c * c) (su * sv) c sw]
  have h2 : 2 * ((c * a) * (c * b) * (c * g)) = (c * c * c) * (2 * (a * b * g)) := by
    rw [imul_four_swap c a c b, imul_four_swap (c * c) (a * b) c g]
    rw [← imul_assoc 2 (c * c * c) (a * b * g), imul_comm 2 (c * c * c), imul_assoc]
  have h3 : (c * su) * ((c * b) * (c * b)) = (c * c * c) * (su * (b * b)) := by
    rw [imul_four_swap c b c b, imul_four_swap c su (c * c) (b * b), imul_comm c (c * c)]
  have h4 : (c * sv) * ((c * g) * (c * g)) = (c * c * c) * (sv * (g * g)) := by
    rw [imul_four_swap c g c g, imul_four_swap c sv (c * c) (g * g), imul_comm c (c * c)]
  have h5 : (c * sw) * ((c * a) * (c * a)) = (c * c * c) * (sw * (a * a)) := by
    rw [imul_four_swap c a c a, imul_four_swap c sw (c * c) (a * a), imul_comm c (c * c)]
  rw [h1, h2, h3, h4, h5, ← imul_add, ← imul_sub, ← imul_sub, ← imul_sub]

theorem gramDet3_scaled_orth (d : Nat) (c : Int) (Q : Mat) (hQ : IsScaledOrthogonal d c Q)
    (u v w : Vec) :
    gramDet3 d (matVec d Q u) (matVec d Q v) (matVec d Q w) =
    (c * c * c) * gramDet3 d u v w := by
  unfold gramDet3 normSq
  rw [hQ u u, hQ v v, hQ w w, hQ u v, hQ v w, hQ w u]
  exact poly_gramDet3_scaled c (dot d u u) (dot d v v) (dot d w w) (dot d u v) (dot d v w) (dot d w u)

theorem poly_triple_scale_coeff (r1 r2 r3 : Int) :
    ((r1 * r2) * (r2 * r3)) * (r3 * r1) = (r1 * r1) * (r2 * r2) * (r3 * r3) := by
  have h1 : (r1 * r2) * (r2 * r3) = (r1 * r3) * (r2 * r2) := by
    rw [imul_four_swap r1 r2 r2 r3, imul_comm r1 r2, imul_four_swap r2 r1 r2 r3]
    rw [imul_comm (r2 * r2) (r1 * r3)]
  rw [h1, imul_comm r3 r1, imul_assoc (r1 * r3) (r2 * r2) (r1 * r3)]
  rw [imul_comm (r2 * r2) (r1 * r3), ← imul_assoc (r1 * r3) (r1 * r3) (r2 * r2)]
  rw [imul_four_swap r1 r3 r1 r3]
  rw [imul_assoc (r1 * r1) (r3 * r3) (r2 * r2), imul_comm (r3 * r3) (r2 * r2)]
  rw [← imul_assoc (r1 * r1) (r2 * r2) (r3 * r3)]

theorem tripleProd_scale (d : Nat) (r1 r2 r3 : Int) (u v w : Vec) :
    tripleProd d (vecScale r1 u) (vecScale r2 v) (vecScale r3 w) =
    ((r1 * r1) * (r2 * r2) * (r3 * r3)) * tripleProd d u v w := by
  unfold tripleProd
  rw [dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right]
  rw [← imul_assoc r1 r2 (dot d u v), ← imul_assoc r2 r3 (dot d v w), ← imul_assoc r3 r1 (dot d w u)]
  rw [imul_four_swap (r1 * r2) (dot d u v) (r2 * r3) (dot d v w)]
  rw [imul_four_swap ((r1 * r2) * (r2 * r3)) (dot d u v * dot d v w) (r3 * r1) (dot d w u)]
  rw [poly_triple_scale_coeff r1 r2 r3]

theorem poly_gramDet3_scale_triple (r1 r2 r3 su sv sw a b g : Int) :
    ((r1 * r1) * su) * ((r2 * r2) * sv) * ((r3 * r3) * sw)
    + 2 * ((r1 * (r2 * a)) * (r2 * (r3 * b)) * (r3 * (r1 * g)))
    - ((r1 * r1) * su) * ((r2 * (r3 * b)) * (r2 * (r3 * b)))
    - ((r2 * r2) * sv) * ((r3 * (r1 * g)) * (r3 * (r1 * g)))
    - ((r3 * r3) * sw) * ((r1 * (r2 * a)) * (r1 * (r2 * a))) =
    ((r1 * r1) * (r2 * r2) * (r3 * r3)) *
      (su * sv * sw + 2 * (a * b * g) - su * (b * b) - sv * (g * g) - sw * (a * a)) := by
  have h1 : ((r1 * r1) * su) * ((r2 * r2) * sv) * ((r3 * r3) * sw) =
      ((r1 * r1) * (r2 * r2) * (r3 * r3)) * (su * sv * sw) := by
    rw [imul_four_swap (r1 * r1) su (r2 * r2) sv]
    rw [imul_four_swap ((r1 * r1) * (r2 * r2)) (su * sv) (r3 * r3) sw]
  have h2 : 2 * ((r1 * (r2 * a)) * (r2 * (r3 * b)) * (r3 * (r1 * g))) =
      ((r1 * r1) * (r2 * r2) * (r3 * r3)) * (2 * (a * b * g)) := by
    rw [← imul_assoc r1 r2 a, ← imul_assoc r2 r3 b, ← imul_assoc r3 r1 g]
    rw [imul_four_swap (r1 * r2) a (r2 * r3) b]
    rw [imul_four_swap ((r1 * r2) * (r2 * r3)) (a * b) (r3 * r1) g]
    rw [poly_triple_scale_coeff r1 r2 r3]
    rw [← imul_assoc 2 ((r1 * r1) * (r2 * r2) * (r3 * r3)) (a * b * g)]
    rw [imul_comm 2 ((r1 * r1) * (r2 * r2) * (r3 * r3)), imul_assoc]
  have h3 : ((r1 * r1) * su) * ((r2 * (r3 * b)) * (r2 * (r3 * b))) =
      ((r1 * r1) * (r2 * r2) * (r3 * r3)) * (su * (b * b)) := by
    rw [← imul_assoc r2 r3 b, imul_four_swap (r2 * r3) b (r2 * r3) b]
    rw [imul_four_swap r2 r3 r2 r3]
    rw [imul_four_swap (r1 * r1) su ((r2 * r2) * (r3 * r3)) (b * b), ← imul_assoc (r1 * r1) (r2 * r2) (r3 * r3)]
  have h4 : ((r2 * r2) * sv) * ((r3 * (r1 * g)) * (r3 * (r1 * g))) =
      ((r1 * r1) * (r2 * r2) * (r3 * r3)) * (sv * (g * g)) := by
    rw [← imul_assoc r3 r1 g, imul_four_swap (r3 * r1) g (r3 * r1) g]
    rw [imul_four_swap r3 r1 r3 r1]
    rw [imul_four_swap (r2 * r2) sv ((r3 * r3) * (r1 * r1)) (g * g)]
    have hc : (r2 * r2) * ((r3 * r3) * (r1 * r1)) = (r1 * r1) * (r2 * r2) * (r3 * r3) := by
      rw [imul_comm (r3 * r3) (r1 * r1), ← imul_assoc (r2 * r2) (r1 * r1) (r3 * r3)]
      rw [imul_comm (r2 * r2) (r1 * r1)]
    rw [hc]
  have h5 : ((r3 * r3) * sw) * ((r1 * (r2 * a)) * (r1 * (r2 * a))) =
      ((r1 * r1) * (r2 * r2) * (r3 * r3)) * (sw * (a * a)) := by
    rw [← imul_assoc r1 r2 a, imul_four_swap (r1 * r2) a (r1 * r2) a]
    rw [imul_four_swap r1 r2 r1 r2]
    rw [imul_four_swap (r3 * r3) sw ((r1 * r1) * (r2 * r2)) (a * a)]
    rw [imul_comm (r3 * r3) ((r1 * r1) * (r2 * r2))]
  rw [h1, h2, h3, h4, h5, ← imul_add, ← imul_sub, ← imul_sub, ← imul_sub]

theorem gramDet3_scale (d : Nat) (r1 r2 r3 : Int) (u v w : Vec) :
    gramDet3 d (vecScale r1 u) (vecScale r2 v) (vecScale r3 w) =
    ((r1 * r1) * (r2 * r2) * (r3 * r3)) * gramDet3 d u v w := by
  unfold gramDet3
  rw [normSq_scale, normSq_scale, normSq_scale]
  rw [dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right]
  exact poly_gramDet3_scale_triple r1 r2 r3 (normSq d u) (normSq d v) (normSq d w)
    (dot d u v) (dot d v w) (dot d w u)

/-- Cleared-denominator exact scale invariance of normalized det G / (||u||^2 ||v||^2 ||w||^2). -/
theorem gramDet3_positive_rescale_ratio_exact (d : Nat) (r1 r2 r3 : Int) (u v w : Vec) :
    gramDet3 d (vecScale r1 u) (vecScale r2 v) (vecScale r3 w) *
      (normSq d u * normSq d v * normSq d w) =
    gramDet3 d u v w *
      (normSq d (vecScale r1 u) * normSq d (vecScale r2 v) * normSq d (vecScale r3 w)) := by
  rw [gramDet3_scale, normSq_scale, normSq_scale, normSq_scale]
  rw [imul_four_swap (r1 * r1) (normSq d u) (r2 * r2) (normSq d v)]
  rw [imul_four_swap ((r1 * r1) * (r2 * r2)) (normSq d u * normSq d v) (r3 * r3) (normSq d w)]
  rw [imul_comm (gramDet3 d u v w) (((r1 * r1) * (r2 * r2) * (r3 * r3)) * (normSq d u * normSq d v * normSq d w))]
  rw [imul_assoc ((r1 * r1) * (r2 * r2) * (r3 * r3)) (gramDet3 d u v w) (normSq d u * normSq d v * normSq d w)]
  rw [imul_assoc ((r1 * r1) * (r2 * r2) * (r3 * r3)) (normSq d u * normSq d v * normSq d w) (gramDet3 d u v w)]
  rw [imul_comm (gramDet3 d u v w) (normSq d u * normSq d v * normSq d w)]

/-- Joint O(d) x (R_{>0})^3 exact cleared-denominator invariance (0 residual). -/
theorem gramDet3_orth_and_rescale_ratio_exact (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q)
    (r1 r2 r3 : Int) (u v w : Vec) :
    gramDet3 d (matVec d Q (vecScale r1 u)) (matVec d Q (vecScale r2 v)) (matVec d Q (vecScale r3 w)) *
      (normSq d u * normSq d v * normSq d w) -
    gramDet3 d u v w *
      (normSq d (matVec d Q (vecScale r1 u)) * normSq d (matVec d Q (vecScale r2 v)) *
       normSq d (matVec d Q (vecScale r3 w))) = 0 := by
  rw [gramDet3_orth_invariant d Q hQ]
  rw [normSq_orth_invariant d Q hQ, normSq_orth_invariant d Q hQ, normSq_orth_invariant d Q hQ]
  rw [gramDet3_positive_rescale_ratio_exact d r1 r2 r3 u v w, isub_self]

/-- Cleared-denominator exact invariance of normalized det G under scaled-orthogonal maps (e.g. Had_d). -/
theorem gramDet3_scaled_orth_ratio_exact (d : Nat) (c : Int) (Q : Mat)
    (hQ : IsScaledOrthogonal d c Q) (u v w : Vec) :
    gramDet3 d (matVec d Q u) (matVec d Q v) (matVec d Q w) *
      (normSq d u * normSq d v * normSq d w) =
    gramDet3 d u v w *
      (normSq d (matVec d Q u) * normSq d (matVec d Q v) * normSq d (matVec d Q w)) := by
  rw [gramDet3_scaled_orth d c Q hQ]
  have hu : normSq d (matVec d Q u) = c * normSq d u := hQ u u
  have hv : normSq d (matVec d Q v) = c * normSq d v := hQ v v
  have hw : normSq d (matVec d Q w) = c * normSq d w := hQ w w
  rw [hu, hv, hw]
  rw [imul_four_swap c (normSq d u) c (normSq d v)]
  rw [imul_four_swap (c * c) (normSq d u * normSq d v) c (normSq d w)]
  rw [imul_comm (gramDet3 d u v w) ((c * c * c) * (normSq d u * normSq d v * normSq d w))]
  rw [imul_assoc (c * c * c) (gramDet3 d u v w) (normSq d u * normSq d v * normSq d w)]
  rw [imul_assoc (c * c * c) (normSq d u * normSq d v * normSq d w) (gramDet3 d u v w)]
  rw [imul_comm (gramDet3 d u v w) (normSq d u * normSq d v * normSq d w)]

/-! =========================================================================
    SECTION 3: UNCONDITIONAL GRAM PSD NON-NEGATIVITY (det G_{ijk} >= 0)
    ========================================================================= -/

/-- Orthogonal projection of u perpendicular to v (cleared-denominator exact Int). -/
def projPerp (d : Nat) (u v : Vec) : Vec :=
  vecSub (vecScale (normSq d v) u) (vecScale (dot d u v) v)

theorem dot_projPerp_v (d : Nat) (u v : Vec) :
    dot d (projPerp d u v) v = 0 := by
  unfold projPerp
  rw [dot_sub_left, dot_scale_left, dot_scale_left]
  change normSq d v * dot d u v - dot d u v * normSq d v = 0
  rw [imul_comm (dot d u v) (normSq d v), isub_self]

theorem poly_normSq_projPerp (su sv a : Int) :
    (sv * (sv * su) - sv * (a * a)) - (a * (sv * a) - a * (a * sv)) =
    sv * (su * sv - a * a) := by
  have h1 : sv * (sv * su) - sv * (a * a) = sv * (su * sv - a * a) := by
    rw [imul_comm sv su, ← imul_sub]
  have h2 : a * (sv * a) - a * (a * sv) = 0 := by
    rw [imul_comm sv a, isub_self]
  rw [h1, h2, isub_eq]
  have hneg0 : -(0 : Int) = 0 := rfl
  rw [hneg0, iadd_zero]

theorem normSq_projPerp (d : Nat) (u v : Vec) :
    normSq d (projPerp d u v) =
    normSq d v * (normSq d u * normSq d v - dot d u v * dot d u v) := by
  unfold normSq projPerp
  rw [dot_sub_left, dot_sub_right, dot_sub_right]
  rw [dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right]
  rw [dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right]
  rw [dot_comm d v u]
  exact poly_normSq_projPerp (dot d u u) (dot d v v) (dot d u v)

theorem dot_projPerp_projPerp (d : Nat) (u v w : Vec) :
    dot d (projPerp d u v) (projPerp d w v) =
    normSq d v * (normSq d v * dot d u w - dot d u v * dot d w v) := by
  unfold projPerp
  rw [dot_sub_left, dot_sub_right, dot_sub_right]
  rw [dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right]
  rw [dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right]
  rw [dot_comm d v w]
  change (normSq d v * (normSq d v * dot d u w) - normSq d v * (dot d w v * dot d u v)) -
         (dot d u v * (normSq d v * dot d w v) - dot d u v * (dot d w v * normSq d v)) =
         normSq d v * (normSq d v * dot d u w - dot d u v * dot d w v)
  have hcancel : dot d u v * (normSq d v * dot d w v) - dot d u v * (dot d w v * normSq d v) = 0 := by
    rw [imul_comm (normSq d v) (dot d w v), isub_self]
  rw [hcancel, isub_eq]
  have hneg0 : -(0 : Int) = 0 := rfl
  rw [hneg0, iadd_zero, imul_comm (dot d w v) (dot d u v), ← imul_sub]

theorem poly_gramDet3_schur (su sv sw a b c : Int) :
    sv * (su * sv * sw + 2 * (a * b * c) - su * (b * b) - sv * (c * c) - sw * (a * a)) =
    (su * sv - a * a) * (sw * sv - b * b) - (sv * c - a * b) * (sv * c - a * b) := by
  rw [isub_mul, imul_sub, imul_sub, i_sub_sq]
  rw [imul_sub, imul_sub, imul_sub, imul_add]
  have r1 : (su * sv) * (sw * sv) = sv * (su * sv * sw) := by
    rw [imul_four_swap su sv sw sv, imul_comm (su * sw) (sv * sv)]
    rw [imul_assoc sv sv (su * sw), imul_comm sv (su * sw), imul_assoc su sw sv]
    rw [imul_comm sw sv, ← imul_assoc su sv sw]
  have r2 : (su * sv) * (b * b) = sv * (su * (b * b)) := by
    rw [imul_comm su sv, imul_assoc]
  have r3 : (a * a) * (sw * sv) = sv * (sw * (a * a)) := by
    rw [imul_comm sw sv, imul_comm (a * a) (sv * sw), imul_assoc]
  have r4 : (a * a) * (b * b) = (a * b) * (a * b) := (imul_four_swap a b a b).symm
  have r5 : (sv * c) * (sv * c) = sv * (sv * (c * c)) := by
    rw [imul_four_swap sv c sv c, imul_assoc]
  have r6 : 2 * ((sv * c) * (a * b)) = sv * (2 * (a * b * c)) := by
    rw [imul_comm (sv * c) (a * b), imul_comm sv c, ← imul_assoc (a * b) c sv]
    rw [imul_comm (a * b * c) sv, ← imul_assoc 2 sv (a * b * c), imul_comm 2 sv, imul_assoc]
  rw [r1, r2, r3, r4, r5, r6]
  have hfin : ∀ T1 T2 T3 T4 T5 K : Int,
      T1 + T2 - T3 - T4 - T5 =
      ((T1 - T3) - (T5 - K)) - (T4 + K - T2) := by
    intro T1 T2 T3 T4 T5 K
    rw [isub_eq, isub_eq, isub_eq, isub_eq, isub_eq, isub_eq, isub_eq, isub_eq]
    rw [ineg_add, ineg_add, ineg_add, ineg_neg, ineg_neg]
    rw [← iadd_assoc (T1 + -T3) (-T5) K]
    rw [iadd_assoc (-T4) (-K) T2, iadd_comm (-K) T2, ← iadd_assoc (-T4) T2 (-K)]
    rw [iadd_four_swap ((T1 + -T3) + -T5) K (-T4 + T2) (-K)]
    rw [iadd_neg_right K, iadd_zero]
    rw [iadd_comm (-T4) T2]
    rw [iadd_assoc (T1 + -T3) (-T5) (T2 + -T4)]
    rw [iadd_comm (-T5) (T2 + -T4)]
    rw [← iadd_assoc (T1 + -T3) (T2 + -T4) (-T5)]
    rw [iadd_four_swap T1 (-T3) T2 (-T4)]
    rw [← iadd_assoc (T1 + T2) (-T3) (-T4)]
  exact hfin (sv * (su * sv * sw)) (sv * (2 * (a * b * c))) (sv * (su * (b * b)))
    (sv * (sv * (c * c))) (sv * (sw * (a * a))) ((a * b) * (a * b))

/-- Exact polynomial Schur-complement factorization:
    (||v||^2)^3 * det G(u,v,w) = ||projPerp u v||^2 ||projPerp w v||^2 - <projPerp u v, projPerp w v>^2. -/
theorem gramDet3_schur_identity (d : Nat) (u v w : Vec) :
    normSq d v * normSq d v * normSq d v * gramDet3 d u v w =
    normSq d (projPerp d u v) * normSq d (projPerp d w v) -
    dot d (projPerp d u v) (projPerp d w v) * dot d (projPerp d u v) (projPerp d w v) := by
  rw [normSq_projPerp d u v, normSq_projPerp d w v, dot_projPerp_projPerp d u v w]
  unfold gramDet3
  rw [dot_comm d w v, dot_comm d u w]
  rw [imul_four_swap (normSq d v) (normSq d u * normSq d v - dot d u v * dot d u v)
        (normSq d v) (normSq d w * normSq d v - dot d v w * dot d v w)]
  rw [imul_four_swap (normSq d v) (normSq d v * dot d w u - dot d u v * dot d v w)
        (normSq d v) (normSq d v * dot d w u - dot d u v * dot d v w)]
  rw [← imul_sub (normSq d v * normSq d v)]
  rw [imul_assoc (normSq d v * normSq d v) (normSq d v)]
  apply congrArg (fun t => (normSq d v * normSq d v) * t)
  exact poly_gramDet3_schur (normSq d u) (normSq d v) (normSq d w) (dot d u v) (dot d v w) (dot d w u)

/-- Unconditional Gram PSD non-negativity det G(u, v, w) >= 0 in arbitrary dimension d. -/
theorem gramDet3_nonneg (d : Nat) (u v w : Vec) : 0 ≤ gramDet3 d u v w := by
  cases int_zero_or_pos_of_nonneg (normSq_nonneg d v) with
  | inl hv0 =>
    have huv : dot d u v = 0 := dot_zero_of_normSq_zero d u v hv0
    have hvw : dot d v w = 0 := by rw [dot_comm]; exact dot_zero_of_normSq_zero d w v hv0
    have hdet0 : gramDet3 d u v w = 0 := by
      unfold gramDet3
      rw [hv0, huv, hvw]
      rw [imul_zero, izero_mul, izero_mul, izero_mul, imul_zero]
      rw [imul_zero, izero_mul, imul_zero]
      rw [iadd_zero, isub_self, isub_self, isub_self]
    rw [hdet0]
    exact ile_refl_af 0
  | inr hvpos =>
    have hcube : 1 ≤ normSq d v * normSq d v * normSq d v :=
      int_mul_pos_of_pos (int_mul_pos_of_pos hvpos hvpos) hvpos
    apply int_nonneg_of_mul_pos_left hcube
    rw [gramDet3_schur_identity d u v w]
    exact gramDet2_nonneg d (projPerp d u v) (projPerp d w v)

theorem sphereGramDet3_nonneg (d : Nat) (S : Int) (u v w : Vec)
    (hu : normSq d u = S) (hv : normSq d v = S) (hw : normSq d w = S) :
    0 ≤ sphereGramDet3 S (dot d u v) (dot d v w) (dot d w u) := by
  rw [← gramDet3_eq_sphereGramDet3 d S u v w hu hv hw]
  exact gramDet3_nonneg d u v w

/-! =========================================================================
    SECTION 4: CAYLEY-MENGER CHORD IDENTITIES, S_3 SYMMETRY & WITNESSES
    ========================================================================= -/

def chordSq (d : Nat) (u v : Vec) : Int := normSq d (vecSub u v)

theorem chordSq_eq (d : Nat) (u v : Vec) :
    chordSq d u v = normSq d u + normSq d v - 2 * dot d u v := by
  unfold chordSq normSq
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm d v u]
  rw [isub_eq, isub_eq, isub_eq, isub_eq, ineg_add, ineg_neg]
  rw [iadd_assoc (dot d u u) (-(dot d u v)) (-(dot d u v) + dot d v v)]
  rw [← iadd_assoc (-(dot d u v)) (-(dot d u v)) (dot d v v)]
  rw [← ineg_add, ← itwo_mul]
  rw [iadd_comm (-(2 * dot d u v)) (dot d v v), ← iadd_assoc]

theorem chordSq_sphere_eq (d : Nat) (S : Int) (u v : Vec)
    (hu : normSq d u = S) (hv : normSq d v = S) :
    chordSq d u v = 2 * (S - dot d u v) := by
  rw [chordSq_eq, hu, hv, ← itwo_mul, ← imul_sub]

theorem chordSq_orth_invariant (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v : Vec) :
    chordSq d (matVec d Q u) (matVec d Q v) = chordSq d u v := by
  rw [chordSq_eq, chordSq_eq, normSq_orth_invariant d Q hQ u, normSq_orth_invariant d Q hQ v, hQ u v]

/-- 4x4 Heron / Cayley-Menger triangle determinant (= 16 * Area(u,v,w)^2). -/
def cm3 (d12 d23 d31 : Int) : Int :=
  2 * (d12 * d23 + d23 * d31 + d31 * d12) - (d12 * d12 + d23 * d23 + d31 * d31)

theorem poly_cm3_heron (A B P : Int) :
    cm3 A (A + B - 2 * P) B = 4 * (A * B - P * P) := by
  unfold cm3
  have hAB : (A + B - 2 * P) * (A + B - 2 * P) =
      (A + B) * (A + B) + (2 * P) * (2 * P) - 2 * ((A + B) * (2 * P)) := i_sub_sq (A + B) (2 * P)
  have hsqAB : (A + B) * (A + B) = A * A + 2 * (A * B) + B * B := by
    rw [iadd_mul, imul_add, imul_add, imul_comm B A, iadd_assoc (A * A) (A * B)]
    rw [← iadd_assoc (A * B) (A * B) (B * B), ← itwo_mul, ← iadd_assoc]
  have h4P : (2 * P) * (2 * P) = 4 * (P * P) := by
    rw [imul_four_swap 2 P 2 P]
    rfl
  rw [hAB, hsqAB, h4P, imul_sub 4 (A * B) (P * P)]
  rw [imul_sub A (A + B) (2 * P), isub_mul (A + B) (2 * P) B]
  rw [imul_add A A B, iadd_mul A B B, imul_comm B A]
  have hP1 : A * (2 * P) + 2 * P * B = (A + B) * (2 * P) := by
    rw [iadd_mul, imul_comm (2 * P) B]
  have h2l : 2 * ((A * A + A * B - A * (2 * P)) + (A * B + B * B - 2 * P * B) + A * B) =
      2 * (A * A) + 2 * (B * B) + 6 * (A * B) - 2 * ((A + B) * (2 * P)) := by
    rw [isub_eq, isub_eq]
    rw [iadd_four_swap (A * A + A * B) (-(A * (2 * P))) (A * B + B * B) (-(2 * P * B))]
    rw [← ineg_add, hP1]
    rw [iadd_assoc ((A * A + A * B) + (A * B + B * B)) (-((A + B) * (2 * P))) (A * B)]
    rw [iadd_comm (-((A + B) * (2 * P))) (A * B)]
    rw [← iadd_assoc ((A * A + A * B) + (A * B + B * B)) (A * B) (-((A + B) * (2 * P)))]
    rw [← isub_eq, imul_sub]
    apply congrArg (fun t => t - 2 * ((A + B) * (2 * P)))
    rw [iadd_comm (A * B) (B * B), iadd_four_swap (A * A) (A * B) (B * B) (A * B)]
    rw [← itwo_mul (A * B)]
    rw [iadd_assoc (A * A + B * B) (2 * (A * B)) (A * B)]
    have h3 : 2 * (A * B) + A * B = 3 * (A * B) := by
      have h3n : (3 : Int) = 2 + 1 := rfl
      rw [h3n, iadd_mul, ione_mul]
    rw [h3, imul_add, imul_add]
    have h6 : 2 * (3 * (A * B)) = 6 * (A * B) := by
      rw [← imul_assoc]
      rfl
    rw [h6]
  have h2r :
      A * A + (A * A + 2 * (A * B) + B * B + 4 * (P * P) - 2 * ((A + B) * (2 * P))) + B * B =
      (2 * (A * A) + 2 * (B * B) + 2 * (A * B) - 2 * ((A + B) * (2 * P))) + 4 * (P * P) := by
    rw [isub_eq, isub_eq]
    rw [iadd_assoc (A * A + 2 * (A * B) + B * B) (4 * (P * P)) (-(2 * ((A + B) * (2 * P))))]
    rw [iadd_comm (4 * (P * P)) (-(2 * ((A + B) * (2 * P))))]
    rw [← iadd_assoc (A * A + 2 * (A * B) + B * B) (-(2 * ((A + B) * (2 * P)))) (4 * (P * P))]
    rw [← iadd_assoc (A * A) (A * A + 2 * (A * B) + B * B + -(2 * ((A + B) * (2 * P)))) (4 * (P * P))]
    rw [iadd_assoc (A * A + (A * A + 2 * (A * B) + B * B + -(2 * ((A + B) * (2 * P))))) (4 * (P * P)) (B * B)]
    rw [iadd_comm (4 * (P * P)) (B * B)]
    rw [← iadd_assoc (A * A + (A * A + 2 * (A * B) + B * B + -(2 * ((A + B) * (2 * P))))) (B * B) (4 * (P * P))]
    apply congrArg (fun t => t + 4 * (P * P))
    rw [← iadd_assoc (A * A) (A * A + 2 * (A * B) + B * B) (-(2 * ((A + B) * (2 * P))))]
    rw [iadd_assoc (A * A + (A * A + 2 * (A * B) + B * B)) (-(2 * ((A + B) * (2 * P)))) (B * B)]
    rw [iadd_comm (-(2 * ((A + B) * (2 * P)))) (B * B)]
    rw [← iadd_assoc (A * A + (A * A + 2 * (A * B) + B * B)) (B * B) (-(2 * ((A + B) * (2 * P))))]
    apply congrArg (fun t => t + -(2 * ((A + B) * (2 * P))))
    rw [← iadd_assoc (A * A) (A * A + 2 * (A * B)) (B * B)]
    rw [← iadd_assoc (A * A) (A * A) (2 * (A * B)), ← itwo_mul (A * A)]
    rw [iadd_assoc (2 * (A * A) + 2 * (A * B)) (B * B) (B * B), ← itwo_mul (B * B)]
    rw [iadd_assoc (2 * (A * A)) (2 * (A * B)) (2 * (B * B)), iadd_comm (2 * (A * B)) (2 * (B * B))]
    rw [← iadd_assoc]
  rw [h2l, h2r]
  have h6_2 : 6 * (A * B) = 2 * (A * B) + 4 * (A * B) := by
    have h6n : (6 : Int) = 2 + 4 := rfl
    rw [h6n, iadd_mul]
  rw [h6_2]
  have hcancel : ∀ X Y Q R : Int,
      ((X + (Q + R)) - Y) - (((X + Q) - Y) + (4 * (P * P))) = R - 4 * (P * P) := by
    intro X Y Q R
    rw [isub_eq, isub_eq, isub_eq, isub_eq, ineg_add, ineg_add, ineg_neg]
    rw [← iadd_assoc X Q R, iadd_assoc (X + Q) R (-Y), iadd_comm R (-Y), ← iadd_assoc (X + Q) (-Y) R]
    have hneg : -((X + Q) + -Y) = -(X + Q) + Y := by
      rw [ineg_add (X + Q) (-Y), ineg_neg]
    rw [← hneg]
    rw [iadd_assoc ((X + Q) + -Y) R (-((X + Q) + -Y) + -(4 * (P * P)))]
    rw [iadd_comm R (-((X + Q) + -Y) + -(4 * (P * P)))]
    rw [iadd_assoc (-((X + Q) + -Y)) (-(4 * (P * P))) R]
    rw [← iadd_assoc ((X + Q) + -Y) (-((X + Q) + -Y)) (-(4 * (P * P)) + R)]
    rw [iadd_neg_right, izero_add, iadd_comm]
  exact hcancel (2 * (A * A) + 2 * (B * B)) (2 * ((A + B) * (2 * P))) (2 * (A * B)) (4 * (A * B))

theorem cm3_eq_4_gramDet2_diff (d : Nat) (u v w : Vec) :
    cm3 (chordSq d u v) (chordSq d v w) (chordSq d w u) =
    4 * (normSq d (vecSub v u) * normSq d (vecSub w u) -
         dot d (vecSub v u) (vecSub w u) * dot d (vecSub v u) (vecSub w u)) := by
  have h12 : chordSq d u v = normSq d (vecSub v u) := by
    rw [chordSq_eq]
    unfold normSq
    rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm d v u]
    rw [isub_eq, isub_eq, isub_eq, isub_eq, ineg_add, ineg_neg]
    rw [iadd_assoc (dot d v v) (-(dot d u v)) (-(dot d u v) + dot d u u)]
    rw [← iadd_assoc (-(dot d u v)) (-(dot d u v)) (dot d u u)]
    rw [← ineg_add, ← itwo_mul]
    rw [iadd_comm (-(2 * dot d u v)) (dot d u u), ← iadd_assoc, iadd_comm (dot d v v) (dot d u u)]
  have h31 : chordSq d w u = normSq d (vecSub w u) := rfl
  have h23 : chordSq d v w =
      normSq d (vecSub v u) + normSq d (vecSub w u) - 2 * dot d (vecSub v u) (vecSub w u) := by
    have hdiff : ∀ i, vecSub v w i = vecSub (vecSub v u) (vecSub w u) i := by
      intro i
      unfold vecSub
      rw [isub_eq, isub_eq, isub_eq, isub_eq, ineg_add, ineg_neg]
      rw [iadd_assoc (v i) (-(u i)) (-(w i) + u i)]
      rw [iadd_comm (-(w i)) (u i), ← iadd_assoc (-(u i)) (u i) (-(w i)), iadd_neg_left, izero_add]
    have hns : chordSq d v w = chordSq d (vecSub v u) (vecSub w u) := by
      unfold chordSq normSq dot
      exact finSum_ext d _ _ (fun i _ => by rw [hdiff i])
    rw [hns, chordSq_eq]
  rw [h12, h23, h31]
  exact poly_cm3_heron (normSq d (vecSub v u)) (normSq d (vecSub w u)) (dot d (vecSub v u) (vecSub w u))

theorem cm3_nonneg (d : Nat) (u v w : Vec) :
    0 ≤ cm3 (chordSq d u v) (chordSq d v w) (chordSq d w u) := by
  rw [cm3_eq_4_gramDet2_diff]
  have h4 : (0 : Int) ≤ 4 := by
    apply (izdiff_le_iff_nonneg 0 4).2
    exists 4
  exact imul_nonneg_af h4 (gramDet2_nonneg d (vecSub v u) (vecSub w u))

theorem cm3_orth_invariant (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v w : Vec) :
    cm3 (chordSq d (matVec d Q u) (matVec d Q v))
        (chordSq d (matVec d Q v) (matVec d Q w))
        (chordSq d (matVec d Q w) (matVec d Q u)) =
    cm3 (chordSq d u v) (chordSq d v w) (chordSq d w u) := by
  rw [chordSq_orth_invariant d Q hQ u v, chordSq_orth_invariant d Q hQ v w,
      chordSq_orth_invariant d Q hQ w u]

/-- 5x5 origin-tetrahedron Cayley-Menger determinant in terms of squared norms and chord lengths. -/
def cm4Origin (d : Nat) (u v w : Vec) : Int :=
  8 * (normSq d u * normSq d v * normSq d w)
  + 2 * ((normSq d u + normSq d v - chordSq d u v) *
         (normSq d v + normSq d w - chordSq d v w) *
         (normSq d w + normSq d u - chordSq d w u))
  - 2 * normSq d u * ((normSq d v + normSq d w - chordSq d v w) * (normSq d v + normSq d w - chordSq d v w))
  - 2 * normSq d v * ((normSq d w + normSq d u - chordSq d w u) * (normSq d w + normSq d u - chordSq d w u))
  - 2 * normSq d w * ((normSq d u + normSq d v - chordSq d u v) * (normSq d u + normSq d v - chordSq d u v))

theorem poly_cm4Origin_eq_8 (s1 s2 s3 a b c : Int) :
    8 * (s1 * s2 * s3) + 2 * ((2 * a) * (2 * b) * (2 * c))
    - 2 * s1 * ((2 * b) * (2 * b)) - 2 * s2 * ((2 * c) * (2 * c)) - 2 * s3 * ((2 * a) * (2 * a)) =
    8 * (s1 * s2 * s3 + 2 * (a * b * c) - s1 * (b * b) - s2 * (c * c) - s3 * (a * a)) := by
  have h8a : (2 : Int) * 2 * 2 = 8 := rfl
  have h8b : (2 : Int) * (2 * 2) = 8 := rfl
  have t2 : 2 * (2 * a * (2 * b) * (2 * c)) = 8 * (2 * (a * b * c)) := by
    rw [imul_four_swap 2 a 2 b, imul_four_swap (2 * 2) (a * b) 2 c]
    rw [← imul_assoc 2 (2 * 2 * 2) (a * b * c), imul_comm 2 (2 * 2 * 2), imul_assoc, h8a]
  have t3 : 2 * s1 * (2 * b * (2 * b)) = 8 * (s1 * (b * b)) := by
    rw [imul_four_swap 2 b 2 b, imul_four_swap 2 s1 (2 * 2) (b * b), h8b]
  have t4 : 2 * s2 * (2 * c * (2 * c)) = 8 * (s2 * (c * c)) := by
    rw [imul_four_swap 2 c 2 c, imul_four_swap 2 s2 (2 * 2) (c * c), h8b]
  have t5 : 2 * s3 * (2 * a * (2 * a)) = 8 * (s3 * (a * a)) := by
    rw [imul_four_swap 2 a 2 a, imul_four_swap 2 s3 (2 * 2) (a * a), h8b]
  rw [t2, t3, t4, t5, ← imul_add, ← imul_sub, ← imul_sub, ← imul_sub]

/-- Exact identity: 5x5 origin-tetrahedron Cayley-Menger determinant equals 8 * det G(u,v,w). -/
theorem cm4Origin_eq_8_gramDet3 (d : Nat) (u v w : Vec) :
    cm4Origin d u v w = 8 * gramDet3 d u v w := by
  unfold cm4Origin gramDet3
  have h12 : normSq d u + normSq d v - chordSq d u v = 2 * dot d u v := by
    rw [chordSq_eq, isub_eq, isub_eq, ineg_add, ineg_neg]
    rw [← iadd_assoc (normSq d u + normSq d v) (-(normSq d u + normSq d v)) (2 * dot d u v)]
    rw [iadd_neg_right, izero_add]
  have h23 : normSq d v + normSq d w - chordSq d v w = 2 * dot d v w := by
    rw [chordSq_eq, isub_eq, isub_eq, ineg_add, ineg_neg]
    rw [← iadd_assoc (normSq d v + normSq d w) (-(normSq d v + normSq d w)) (2 * dot d v w)]
    rw [iadd_neg_right, izero_add]
  have h31 : normSq d w + normSq d u - chordSq d w u = 2 * dot d w u := by
    rw [chordSq_eq, isub_eq, isub_eq, ineg_add, ineg_neg]
    rw [← iadd_assoc (normSq d w + normSq d u) (-(normSq d w + normSq d u)) (2 * dot d w u)]
    rw [iadd_neg_right, izero_add]
  rw [h12, h23, h31]
  exact poly_cm4Origin_eq_8 (normSq d u) (normSq d v) (normSq d w) (dot d u v) (dot d v w) (dot d w u)

theorem cm4Origin_nonneg (d : Nat) (u v w : Vec) : 0 ≤ cm4Origin d u v w := by
  rw [cm4Origin_eq_8_gramDet3]
  have h8 : (0 : Int) ≤ 8 := by
    apply (izdiff_le_iff_nonneg 0 8).2
    exists 8
  exact imul_nonneg_af h8 (gramDet3_nonneg d u v w)

theorem cm4Origin_orth_invariant (d : Nat) (Q : Mat) (hQ : IsOrthogonal d Q) (u v w : Vec) :
    cm4Origin d (matVec d Q u) (matVec d Q v) (matVec d Q w) = cm4Origin d u v w := by
  rw [cm4Origin_eq_8_gramDet3, cm4Origin_eq_8_gramDet3, gramDet3_orth_invariant d Q hQ]

/- Full S_3 triangle symmetry of tripleProd and gramDet3 -/

theorem tripleProd_swap_uv (d : Nat) (u v w : Vec) :
    tripleProd d v u w = tripleProd d u v w := by
  unfold tripleProd
  rw [dot_comm d v u, dot_comm d u w, dot_comm d w v]
  rw [imul_assoc (dot d u v) (dot d w u) (dot d v w), imul_comm (dot d w u) (dot d v w)]
  rw [← imul_assoc]

theorem tripleProd_swap_vw (d : Nat) (u v w : Vec) :
    tripleProd d u w v = tripleProd d u v w := by
  unfold tripleProd
  rw [dot_comm d u w, dot_comm d w v, dot_comm d v u]
  rw [imul_assoc (dot d w u) (dot d v w) (dot d u v), imul_comm (dot d w u) (dot d v w * dot d u v)]
  rw [imul_comm (dot d v w) (dot d u v)]

theorem tripleProd_cycle (d : Nat) (u v w : Vec) :
    tripleProd d v w u = tripleProd d u v w := by
  unfold tripleProd
  rw [imul_comm (dot d v w * dot d w u) (dot d u v), ← imul_assoc]

theorem gramDet3_swap_uv (d : Nat) (u v w : Vec) :
    gramDet3 d v u w = gramDet3 d u v w := by
  unfold gramDet3
  rw [dot_comm d v u, dot_comm d u w, dot_comm d w v]
  rw [imul_comm (normSq d v) (normSq d u)]
  have ht : dot d u v * dot d w u * dot d v w = dot d u v * dot d v w * dot d w u := by
    rw [imul_assoc, imul_comm (dot d w u) (dot d v w), ← imul_assoc]
  rw [ht]
  rw [isub_eq, isub_eq, isub_eq, isub_eq, isub_eq, isub_eq]
  rw [iadd_assoc (normSq d u * normSq d v * normSq d w + 2 * (dot d u v * dot d v w * dot d w u))
        (-(normSq d v * (dot d w u * dot d w u))) (-(normSq d u * (dot d v w * dot d v w)))]
  rw [iadd_comm (-(normSq d v * (dot d w u * dot d w u))) (-(normSq d u * (dot d v w * dot d v w)))]
  rw [← iadd_assoc]

theorem gramDet3_swap_vw (d : Nat) (u v w : Vec) :
    gramDet3 d u w v = gramDet3 d u v w := by
  unfold gramDet3
  rw [dot_comm d u w, dot_comm d w v, dot_comm d v u]
  rw [imul_assoc (normSq d u) (normSq d w) (normSq d v), imul_comm (normSq d w) (normSq d v),
      ← imul_assoc (normSq d u) (normSq d v) (normSq d w)]
  have ht : dot d w u * dot d v w * dot d u v = dot d u v * dot d v w * dot d w u := by
    rw [imul_assoc, imul_comm (dot d w u) (dot d v w * dot d u v), imul_comm (dot d v w) (dot d u v)]
  rw [ht]
  rw [isub_eq, isub_eq, isub_eq, isub_eq, isub_eq]
  rw [iadd_assoc ((normSq d u * normSq d v * normSq d w + 2 * (dot d u v * dot d v w * dot d w u)) +
        -(normSq d u * (dot d v w * dot d v w)))
        (-(normSq d w * (dot d u v * dot d u v))) (-(normSq d v * (dot d w u * dot d w u)))]
  rw [iadd_comm (-(normSq d w * (dot d u v * dot d u v))) (-(normSq d v * (dot d w u * dot d w u)))]
  rw [← iadd_assoc]

theorem gramDet3_cycle (d : Nat) (u v w : Vec) :
    gramDet3 d v w u = gramDet3 d u v w := by
  rw [gramDet3_swap_vw d v u w, gramDet3_swap_uv d u v w]

theorem poly_gramDet3_coplanar_aux (α β su sv a p q : Int)
    (hp : p = α * su + β * a) (hq : q = α * a + β * sv) :
    su * sv * (α * p + β * q) + 2 * (a * q * p) - su * (q * q) - sv * (p * p) -
    (α * p + β * q) * (a * a) = 0 := by
  have hL1 : su * q - a * p = β * (su * sv - a * a) := by
    rw [hp, hq, imul_add, imul_add, imul_comm su (α * a), imul_comm a (α * su)]
    rw [imul_assoc α a su, imul_comm a su, ← imul_assoc α su a]
    rw [isub_eq, ineg_add, iadd_assoc (α * su * a) (su * (β * sv)) (-(α * su * a) + -(a * (β * a)))]
    rw [iadd_comm (su * (β * sv)) (-(α * su * a) + -(a * (β * a)))]
    rw [iadd_assoc (-(α * su * a)) (-(a * (β * a))) (su * (β * sv))]
    rw [← iadd_assoc (α * su * a) (-(α * su * a)) (-(a * (β * a)) + su * (β * sv))]
    rw [iadd_neg_right, izero_add, iadd_comm, ← isub_eq]
    rw [imul_comm su (β * sv), imul_assoc β sv su, imul_comm sv su]
    rw [imul_comm a (β * a), imul_assoc β a a, ← imul_sub]
  have hL2 : sv * p - a * q = α * (su * sv - a * a) := by
    rw [hp, hq, imul_add, imul_add, imul_comm sv (β * a), imul_comm a (β * sv)]
    rw [imul_assoc β a sv, imul_comm a sv, ← imul_assoc β sv a]
    rw [isub_eq, ineg_add]
    rw [iadd_four_swap (sv * (α * su)) (β * sv * a) (-(a * (α * a))) (-(β * sv * a))]
    rw [iadd_neg_right, iadd_zero, ← isub_eq]
    rw [imul_comm sv (α * su), imul_assoc α su sv]
    rw [imul_comm a (α * a), imul_assoc α a a, ← imul_sub]
  have hcomb : su * (q * q) + sv * (p * p) - 2 * (a * q * p) =
      (α * p + β * q) * (su * sv - a * a) := by
    have hsplit : su * (q * q) + sv * (p * p) - 2 * (a * q * p) =
        q * (su * q - a * p) + p * (sv * p - a * q) := by
      rw [imul_sub, imul_sub, imul_comm q (su * q), imul_assoc su q q]
      rw [imul_comm p (sv * p), imul_assoc sv p p]
      have hqp1 : q * (a * p) = a * q * p := by
        rw [imul_comm q (a * p), imul_assoc a p q, imul_comm p q, ← imul_assoc]
      have hqp2 : p * (a * q) = a * q * p := imul_comm p (a * q)
      rw [hqp1, hqp2]
      rw [isub_eq, isub_eq, isub_eq, iadd_four_swap (su * (q * q)) (-(a * q * p)) (sv * (p * p)) (-(a * q * p))]
      rw [← ineg_add, ← itwo_mul]
    rw [hsplit, hL1, hL2, iadd_mul]
    rw [imul_comm q (β * (su * sv - a * a)), imul_assoc β (su * sv - a * a) q]
    rw [imul_comm (su * sv - a * a) q, ← imul_assoc β q (su * sv - a * a)]
    rw [imul_comm p (α * (su * sv - a * a)), imul_assoc α (su * sv - a * a) p]
    rw [imul_comm (su * sv - a * a) p, ← imul_assoc α p (su * sv - a * a)]
    rw [iadd_comm]
  have hrew : ∀ M1 M2 M3 M4 M5 : Int,
      M1 + M2 - M3 - M4 - M5 = (M1 - M5) - (M3 + M4 - M2) := by
    intro M1 M2 M3 M4 M5
    rw [isub_eq, isub_eq, isub_eq, isub_eq, isub_eq, isub_eq]
    rw [ineg_add, ineg_add, ineg_neg]
    rw [iadd_assoc (M1 + M2 + -M3) (-M4) (-M5), iadd_comm (-M4) (-M5), ← iadd_assoc (M1 + M2 + -M3) (-M5) (-M4)]
    rw [iadd_assoc (M1 + M2) (-M3) (-M5), iadd_comm (-M3) (-M5), ← iadd_assoc (M1 + M2) (-M5) (-M3)]
    rw [iadd_assoc M1 M2 (-M5), iadd_comm M2 (-M5), ← iadd_assoc M1 (-M5) M2]
    rw [iadd_assoc (M1 + -M5) M2 (-M3), iadd_assoc (M1 + -M5) (M2 + -M3) (-M4)]
    rw [iadd_comm M2 (-M3), iadd_assoc (-M3) M2 (-M4), iadd_comm M2 (-M4), ← iadd_assoc (-M3) (-M4) M2]
  rw [hrew (su * sv * (α * p + β * q)) (2 * (a * q * p)) (su * (q * q)) (sv * (p * p)) ((α * p + β * q) * (a * a))]
  rw [hcomb, imul_comm (su * sv) (α * p + β * q), ← imul_sub, isub_self]

theorem poly_gramDet3_coplanar (α β su sv a : Int) :
    su * sv * (α * (α * su + β * a) + β * (α * a + β * sv))
    + 2 * (a * (α * a + β * sv) * (α * su + β * a))
    - su * ((α * a + β * sv) * (α * a + β * sv))
    - sv * ((α * su + β * a) * (α * su + β * a))
    - (α * (α * su + β * a) + β * (α * a + β * sv)) * (a * a) = 0 :=
  poly_gramDet3_coplanar_aux α β su sv a (α * su + β * a) (α * a + β * sv) rfl rfl

/-- Coplanar / linear-dependence degeneracy theorem: if w = alpha*u + beta*v, det G(u,v,w) = 0. -/
theorem gramDet3_coplanar_zero (d : Nat) (α β : Int) (u v : Vec) :
    gramDet3 d u v (vecAdd (vecScale α u) (vecScale β v)) = 0 := by
  have hwu : dot d (vecAdd (vecScale α u) (vecScale β v)) u = α * normSq d u + β * dot d u v := by
    unfold normSq
    rw [dot_add_left, dot_scale_left, dot_scale_left, dot_comm d v u]
  have hvw : dot d v (vecAdd (vecScale α u) (vecScale β v)) = α * dot d u v + β * normSq d v := by
    unfold normSq
    rw [dot_add_right, dot_scale_right, dot_scale_right, dot_comm d v u]
  have hsw : normSq d (vecAdd (vecScale α u) (vecScale β v)) =
      α * (α * normSq d u + β * dot d u v) + β * (α * dot d u v + β * normSq d v) := by
    change dot d (vecAdd (vecScale α u) (vecScale β v)) (vecAdd (vecScale α u) (vecScale β v)) = _
    rw [dot_add_left, dot_scale_left, dot_scale_left]
    rw [dot_comm d u (vecAdd (vecScale α u) (vecScale β v)), hwu, hvw]
  unfold gramDet3
  rw [hsw, hwu, hvw]
  exact poly_gramDet3_coplanar α β (normSq d u) (normSq d v) (dot d u v)

/-- Orthogonal triad maximizer: pairwise orthogonal vectors achieve det G = ||u||^2 ||v||^2 ||w||^2. -/
theorem gramDet3_orthogonal_eq_prod (d : Nat) (u v w : Vec)
    (h1 : dot d u v = 0) (h2 : dot d v w = 0) (h3 : dot d w u = 0) :
    gramDet3 d u v w = normSq d u * normSq d v * normSq d w := by
  unfold gramDet3
  rw [h1, h2, h3, izero_mul, izero_mul, imul_zero, imul_zero, imul_zero, imul_zero]
  rw [iadd_zero, isub_eq, isub_eq, isub_eq]
  have hneg0 : -(0 : Int) = 0 := rfl
  rw [hneg0, iadd_zero, iadd_zero, iadd_zero]

/- Concrete 3D witnesses: orthogonal triad (det G = 1, CM4 = 8) vs coplanar triad (det G = 0). -/

theorem witness_orth_triad_gramDet3 :
    gramDet3 3 (basisVec 0) (basisVec 1) (basisVec 2) = 1 := rfl

theorem witness_orth_triad_cm4Origin :
    cm4Origin 3 (basisVec 0) (basisVec 1) (basisVec 2) = 8 := rfl

theorem witness_coplanar_triad_gramDet3 :
    gramDet3 3 (basisVec 0) (basisVec 1) (vecAdd (basisVec 0) (basisVec 1)) = 0 := rfl

theorem witness_orth_vs_coplanar_separation :
    gramDet3 3 (basisVec 0) (basisVec 1) (basisVec 2) ≠
    gramDet3 3 (basisVec 0) (basisVec 1) (vecAdd (basisVec 0) (basisVec 1)) := by
  intro h
  have h10 : (1 : Int) = 0 := h
  exact Nat.noConfusion (Int.ofNat.inj h10)

/-! =========================================================================
    SECTION 5: 3-BODY TRIANGLE ASSOCIATIVITY SEPARATION (SHATTERING E1 WALL)
    ========================================================================= -/

abbrev Magma4 := Nat → Nat → Nat

def all4 (p : Nat → Bool) : Bool := p 0 && p 1 && p 2 && p 3
def all3 (p : Nat → Bool) : Bool := p 0 && p 1 && p 2
def sum4 (f : Nat → Nat) : Nat := f 0 + f 1 + f 2 + f 3

def isComm4Bool (m : Magma4) : Bool :=
  all4 (fun a => all4 (fun b => Nat.beq (m a b) (m b a)))

def isAssoc4Bool (m : Magma4) : Bool :=
  all4 (fun a => all4 (fun b => all4 (fun c => Nat.beq (m (m a b) c) (m a (m b c)))))

/-- Canonical order-4 associative commutative group Z_4. -/
def z4Magma : Magma4 := fun a b =>
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 3 | 1, 3 => 0
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => 2
  | _, _ => 0

/-- Canonical order-4 associative commutative Klein four-group V_4. -/
def v4Magma : Magma4 := fun a b =>
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0
  | _, _ => 0

/-- Commutative NON-associative Latin-square quasigroup matching Z_4's full 1-hop node summary. -/
def nonAssocQuasigroup4 : Magma4 := fun a b =>
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3 | 0, 3 => 2
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 3
  | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 2 | 3, 1 => 3 | 3, 2 => 1 | 3, 3 => 0
  | _, _ => 0

theorem z4_is_comm : isComm4Bool z4Magma = true := rfl
theorem z4_is_assoc : isAssoc4Bool z4Magma = true := rfl
theorem v4_is_comm : isComm4Bool v4Magma = true := rfl
theorem v4_is_assoc : isAssoc4Bool v4Magma = true := rfl
theorem nonAssoc_is_comm : isComm4Bool nonAssocQuasigroup4 = true := rfl
theorem nonAssoc_not_assoc : isAssoc4Bool nonAssocQuasigroup4 = false := rfl

theorem nonAssoc_explicit_witness :
    nonAssocQuasigroup4 (nonAssocQuasigroup4 0 2) 3 ≠
    nonAssocQuasigroup4 0 (nonAssocQuasigroup4 2 3) := by
  intro h
  exact Nat.noConfusion h

/-- Extract slot alpha in {0,1,2} from triple (a, b, m a b). -/
def tripleSlot (m : Magma4) (a b slot : Nat) : Nat :=
  match slot with
  | 0 => a
  | 1 => b
  | _ => m a b

/-- 1-hop pairwise degree count for triple (a,b) on channel (alpha, beta). -/
def pairwiseDegree (m : Magma4) (a b alpha beta : Nat) : Nat :=
  sum4 (fun x => sum4 (fun y => if Nat.beq (tripleSlot m a b alpha) (tripleSlot m x y beta) then 1 else 0))

/-- Check whether every triple in m has uniform degree 4 across all 9 pairwise slot channels. -/
def allPairwiseDegreesEq4 (m : Magma4) : Bool :=
  all4 (fun a => all4 (fun b => all3 (fun alpha => all3 (fun beta => Nat.beq (pairwiseDegree m a b alpha beta) 4))))

/-- 1-hop self-match counts across the 16 triples for each pattern class 0..4. -/
def selfMatchClass (m : Magma4) (a b : Nat) : Nat :=
  let c := m a b
  let ab := Nat.beq a b
  let ac := Nat.beq a c
  let bc := Nat.beq b c
  if ab && ac then 0
  else if ab then 1
  else if ac then 2
  else if bc then 3
  else 4

def selfMatchClassCount (m : Magma4) (cls : Nat) : Nat :=
  sum4 (fun a => sum4 (fun b => if Nat.beq (selfMatchClass m a b) cls then 1 else 0))

def selfMatchHistogram (m : Magma4) : Nat × Nat × Nat × Nat × Nat :=
  (selfMatchClassCount m 0, selfMatchClassCount m 1, selfMatchClassCount m 2,
   selfMatchClassCount m 3, selfMatchClassCount m 4)

/-- Exact 3-body Cayley triangle associativity match count (64 iff associative). -/
def assocTriangleMatchCount (m : Magma4) : Nat :=
  sum4 (fun a => sum4 (fun b => sum4 (fun c => if Nat.beq (m (m a b) c) (m a (m b c)) then 1 else 0)))

def assocViolationCount (m : Magma4) : Nat :=
  64 - assocTriangleMatchCount m

theorem z4_all_pairwise_degrees_eq_4 : allPairwiseDegreesEq4 z4Magma = true := rfl
theorem nonAssoc_all_pairwise_degrees_eq_4 : allPairwiseDegreesEq4 nonAssocQuasigroup4 = true := rfl

theorem z4_vs_nonAssoc_identical_self_match_histogram :
    selfMatchHistogram z4Magma = selfMatchHistogram nonAssocQuasigroup4 := rfl

theorem z4_assoc_triangle_count : assocTriangleMatchCount z4Magma = 64 := rfl
theorem v4_assoc_triangle_count : assocTriangleMatchCount v4Magma = 64 := rfl
theorem nonAssoc_assoc_triangle_count : assocTriangleMatchCount nonAssocQuasigroup4 = 32 := rfl
theorem nonAssoc_violation_count : assocViolationCount nonAssocQuasigroup4 = 32 := rfl

theorem triangle_lift_separates_z4_nonAssoc :
    assocTriangleMatchCount z4Magma ≠ assocTriangleMatchCount nonAssocQuasigroup4 := by
  intro h
  have h1 : (64 : Nat) = 32 := h
  have h2 : (32 : Nat) = 0 := nat_add_left_cancel_af (k := 32) h1
  exact Nat.noConfusion h2

theorem triangle_lift_separation_gap_32 :
    assocTriangleMatchCount z4Magma - assocTriangleMatchCount nonAssocQuasigroup4 = 32 := rfl

/-- Symbol bijection conjugation of an order-4 magma by permutation p with inverse pinv. -/
def conjMagma (m : Magma4) (p pinv : Nat → Nat) : Magma4 :=
  fun a b => p (m (pinv a) (pinv b))

theorem conj_preserves_comm (m : Magma4) (p pinv : Nat → Nat)
    (hcomm : ∀ a b, m a b = m b a) :
    ∀ a b, conjMagma m p pinv a b = conjMagma m p pinv b a := by
  intro a b
  unfold conjMagma
  rw [hcomm (pinv a) (pinv b)]

theorem conj_preserves_assoc (m : Magma4) (p pinv : Nat → Nat)
    (hinv : ∀ x, pinv (p x) = x)
    (hassoc : ∀ a b c, m (m a b) c = m a (m b c)) :
    ∀ a b c, conjMagma m p pinv (conjMagma m p pinv a b) c =
             conjMagma m p pinv a (conjMagma m p pinv b c) := by
  intro a b c
  unfold conjMagma
  rw [hinv, hinv, hassoc]

theorem conj_preserves_nonassoc (m : Magma4) (p pinv : Nat → Nat)
    (hleft : ∀ x, pinv (p x) = x)
    (a b c : Nat) (hneq : m (m a b) c ≠ m a (m b c)) :
    conjMagma m p pinv (conjMagma m p pinv (p a) (p b)) (p c) ≠
    conjMagma m p pinv (p a) (conjMagma m p pinv (p b) (p c)) := by
  intro heq
  unfold conjMagma at heq
  rw [hleft a, hleft b, hleft c, hleft (m a b), hleft (m b c)] at heq
  have h1 : pinv (p (m (m a b) c)) = pinv (p (m a (m b c))) := congrArg pinv heq
  rw [hleft, hleft] at h1
  exact hneq h1

end CaelisCayleyTriangle
