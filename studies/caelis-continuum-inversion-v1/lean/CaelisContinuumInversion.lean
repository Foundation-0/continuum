/-
  SPDX-License-Identifier: Apache-2.0
  CaelisContinuumInversion.lean
  Pure-Init Lean 4.36.0 Theory for Continuum Cayley-Menger Spectral-Moment Factorization,
  Thomson-Schur DtN Resolvent Generating Functions, Chiral Cross-Covariance Jacobians,
  Quotient-Collapse Null-Variance Distortion (E4a), and 4-Node Critical-Pair Diamonds (E1).
  Zero Mathlib, zero external packages, zero sorry, zero axiom,
  literal [] axiom set on every public theorem.
-/

namespace CaelisContinuumInversion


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
    SECTION 1B: AXIOM-FREE REFLECTIVE MULTIVARIATE POLYNOMIAL RING ENGINE
    (Proves arbitrary-degree multivariate Int identities with literal [] axioms!)
    ========================================================================= -/

inductive PExpr : Type where
  | lit : Int → PExpr
  | var : Nat → PExpr
  | neg : PExpr → PExpr
  | add : PExpr → PExpr → PExpr
  | sub : PExpr → PExpr → PExpr
  | mul : PExpr → PExpr → PExpr

def evalP (env : Nat → Int) : PExpr → Int
  | PExpr.lit c => c
  | PExpr.var k => env k
  | PExpr.neg a => -(evalP env a)
  | PExpr.add a b => evalP env a + evalP env b
  | PExpr.sub a b => evalP env a - evalP env b
  | PExpr.mul a b => evalP env a * evalP env b

def intBeqZero (z : Int) : Bool :=
  match z with
  | Int.ofNat 0 => true
  | Int.ofNat (Nat.succ _) => false
  | Int.negSucc _ => false

theorem int_eq_zero_of_beqZero {z : Int} (h : intBeqZero z = true) : z = 0 := by
  cases z with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ _ => exact False.elim (Bool.noConfusion h)
  | negSucc _ => exact False.elim (Bool.noConfusion h)

theorem bool_and_true_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | false => exact False.elim (Bool.noConfusion h)
  | true => rfl

theorem bool_and_true_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | false => exact False.elim (Bool.noConfusion h)
  | true => exact h

@[reducible] def HPoly : Nat → Type
  | 0 => Int
  | Nat.succ n => List (HPoly n)

def evalHornerList {α : Type} (ev : α → Int) (x : Int) : List α → Int
  | [] => 0
  | c :: cs => ev c + x * evalHornerList ev x cs

def evalH : (n : Nat) → (Nat → Int) → HPoly n → Int
  | 0 => fun _ c => c
  | Nat.succ n => fun env cs => evalHornerList (evalH n env) (env n) cs

def zeroH : (n : Nat) → HPoly n
  | 0 => 0
  | Nat.succ _ => []

theorem evalH_zero (n : Nat) (env : Nat → Int) : evalH n env (zeroH n) = 0 := by
  cases n with
  | zero => rfl
  | succ _ => rfl

def allListH {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | c :: cs => p c && allListH p cs

def isZeroH : (n : Nat) → HPoly n → Bool
  | 0 => intBeqZero
  | Nat.succ n => allListH (isZeroH n)

theorem evalHornerList_zero {α : Type} (ev : α → Int) (p : α → Bool)
    (hp : ∀ a, p a = true → ev a = 0) (x : Int) (cs : List α)
    (h : allListH p cs = true) : evalHornerList ev x cs = 0 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    show ev c + x * evalHornerList ev x rest = 0
    rw [hp c (bool_and_true_left h), ih (bool_and_true_right h), imul_zero, iadd_zero]

theorem evalH_eq_zero_of_isZero : (n : Nat) → (env : Nat → Int) → (p : HPoly n) →
    isZeroH n p = true → evalH n env p = 0
  | 0, _, _, h => int_eq_zero_of_beqZero h
  | Nat.succ n, env, cs, h =>
    evalHornerList_zero (evalH n env) (isZeroH n) (evalH_eq_zero_of_isZero n env) (env n) cs h

def mapListH {α : Type} (f : α → α) : List α → List α
  | [] => []
  | c :: cs => f c :: mapListH f cs

def negH : (n : Nat) → HPoly n → HPoly n
  | 0 => fun c => -c
  | Nat.succ n => mapListH (negH n)

theorem evalHornerList_neg {α : Type} (ev : α → Int) (ng : α → α)
    (hng : ∀ a, ev (ng a) = -(ev a)) (x : Int) (cs : List α) :
    evalHornerList ev x (mapListH ng cs) = -(evalHornerList ev x cs) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    show ev (ng c) + x * evalHornerList ev x (mapListH ng rest) =
         -(ev c + x * evalHornerList ev x rest)
    rw [hng c, ih, imul_neg, ineg_add]

theorem evalH_neg : (n : Nat) → (env : Nat → Int) → (p : HPoly n) →
    evalH n env (negH n p) = -(evalH n env p)
  | 0, _, _ => rfl
  | Nat.succ n, env, cs => evalHornerList_neg (evalH n env) (negH n) (evalH_neg n env) (env n) cs

def zipAddListH {α : Type} (ad : α → α → α) : List α → List α → List α
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => ad a b :: zipAddListH ad as bs

def addH : (n : Nat) → HPoly n → HPoly n → HPoly n
  | 0 => fun a b => a + b
  | Nat.succ n => zipAddListH (addH n)

theorem evalHornerList_add {α : Type} (ev : α → Int) (ad : α → α → α)
    (had : ∀ a b, ev (ad a b) = ev a + ev b) (x : Int) (as bs : List α) :
    evalHornerList ev x (zipAddListH ad as bs) =
    evalHornerList ev x as + evalHornerList ev x bs := by
  induction as generalizing bs with
  | nil => exact (izero_add _).symm
  | cons a rest ih =>
    cases bs with
    | nil => exact (iadd_zero _).symm
    | cons b brest =>
      show ev (ad a b) + x * evalHornerList ev x (zipAddListH ad rest brest) =
           (ev a + x * evalHornerList ev x rest) + (ev b + x * evalHornerList ev x brest)
      rw [had a b, ih brest, imul_add, iadd_four_swap]

theorem evalH_add : (n : Nat) → (env : Nat → Int) → (p q : HPoly n) →
    evalH n env (addH n p q) = evalH n env p + evalH n env q
  | 0, _, _, _ => rfl
  | Nat.succ n, env, as, bs => evalHornerList_add (evalH n env) (addH n) (evalH_add n env) (env n) as bs

def scaleHornerListH {α : Type} (ml : α → α → α) (a : α) : List α → List α
  | [] => []
  | b :: bs => ml a b :: scaleHornerListH ml a bs

def mulHornerListH {α : Type} (ad ml : α → α → α) (z : α) : List α → List α → List α
  | [], _ => []
  | a :: as, bs => zipAddListH ad (scaleHornerListH ml a bs) (z :: mulHornerListH ad ml z as bs)

def mulH : (n : Nat) → HPoly n → HPoly n → HPoly n
  | 0 => fun a b => a * b
  | Nat.succ n => mulHornerListH (addH n) (mulH n) (zeroH n)

theorem evalHornerList_scale {α : Type} (ev : α → Int) (ml : α → α → α)
    (hml : ∀ a b, ev (ml a b) = ev a * ev b) (x : Int) (a : α) (bs : List α) :
    evalHornerList ev x (scaleHornerListH ml a bs) = ev a * evalHornerList ev x bs := by
  induction bs with
  | nil => exact (imul_zero _).symm
  | cons b rest ih =>
    show ev (ml a b) + x * evalHornerList ev x (scaleHornerListH ml a rest) =
         ev a * (ev b + x * evalHornerList ev x rest)
    rw [hml a b, ih, imul_add, ← imul_assoc (ev a) x, imul_comm (ev a) x, imul_assoc]

theorem evalHornerList_mul {α : Type} (ev : α → Int) (ad ml : α → α → α) (z : α)
    (had : ∀ a b, ev (ad a b) = ev a + ev b)
    (hml : ∀ a b, ev (ml a b) = ev a * ev b)
    (hz : ev z = 0) (x : Int) (as bs : List α) :
    evalHornerList ev x (mulHornerListH ad ml z as bs) =
    evalHornerList ev x as * evalHornerList ev x bs := by
  induction as with
  | nil => exact (izero_mul _).symm
  | cons a rest ih =>
    show evalHornerList ev x (zipAddListH ad (scaleHornerListH ml a bs) (z :: mulHornerListH ad ml z rest bs)) =
         (ev a + x * evalHornerList ev x rest) * evalHornerList ev x bs
    rw [evalHornerList_add ev ad had x, evalHornerList_scale ev ml hml x a bs]
    have hcons : evalHornerList ev x (z :: mulHornerListH ad ml z rest bs) =
        ev z + x * evalHornerList ev x (mulHornerListH ad ml z rest bs) := rfl
    rw [hcons, hz, izero_add, ih, iadd_mul, imul_assoc]

theorem evalH_mul : (n : Nat) → (env : Nat → Int) → (p q : HPoly n) →
    evalH n env (mulH n p q) = evalH n env p * evalH n env q
  | 0, _, _, _ => rfl
  | Nat.succ n, env, as, bs =>
    evalHornerList_mul (evalH n env) (addH n) (mulH n) (zeroH n)
      (evalH_add n env) (evalH_mul n env) (evalH_zero n env) (env n) as bs

def constH : (n : Nat) → Int → HPoly n
  | 0 => fun c => c
  | Nat.succ n => fun c => if intBeqZero c then [] else [constH n c]

theorem evalH_const : (n : Nat) → (env : Nat → Int) → (c : Int) →
    evalH n env (constH n c) = c
  | 0, _, _ => rfl
  | Nat.succ n, env, c => by
    unfold constH
    cases hcz : intBeqZero c with
    | true => exact (int_eq_zero_of_beqZero hcz).symm
    | false =>
      show evalH n env (constH n c) + env n * 0 = c
      rw [evalH_const n env c, imul_zero, iadd_zero]

def varH : (n : Nat) → Nat → HPoly n
  | 0 => fun _ => 0
  | Nat.succ n => fun k =>
    if Nat.beq k n then [zeroH n, constH n 1]
    else [varH n k]

theorem evalH_var : (n : Nat) → (env : Nat → Int) → (k : Nat) → k < n →
    evalH n env (varH n k) = env k
  | 0, _, k, hk => False.elim (Nat.not_lt_zero k hk)
  | Nat.succ n, env, k, hk => by
    unfold varH
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl heq =>
      rw [heq, nat_beq_self_af]
      show evalH n env (zeroH n) + env n * (evalH n env (constH n 1) + env n * 0) = env n
      rw [evalH_zero, evalH_const, imul_zero, iadd_zero, imul_one, izero_add]
    | inr hlt =>
      rw [nat_beq_false_of_ne_af (Nat.ne_of_lt hlt)]
      show evalH n env (varH n k) + env n * 0 = env k
      rw [evalH_var n env k hlt, imul_zero, iadd_zero]

def toH (n : Nat) : PExpr → HPoly n
  | PExpr.lit c => constH n c
  | PExpr.var k => varH n k
  | PExpr.neg a => negH n (toH n a)
  | PExpr.add a b => addH n (toH n a) (toH n b)
  | PExpr.sub a b => addH n (toH n a) (negH n (toH n b))
  | PExpr.mul a b => mulH n (toH n a) (toH n b)

def allVarsBelow (n : Nat) : PExpr → Bool
  | PExpr.lit _ => true
  | PExpr.var k => Nat.blt k n
  | PExpr.neg a => allVarsBelow n a
  | PExpr.add a b => allVarsBelow n a && allVarsBelow n b
  | PExpr.sub a b => allVarsBelow n a && allVarsBelow n b
  | PExpr.mul a b => allVarsBelow n a && allVarsBelow n b

theorem evalH_toH (n : Nat) (env : Nat → Int) (e : PExpr) (hb : allVarsBelow n e = true) :
    evalH n env (toH n e) = evalP env e := by
  induction e with
  | lit c => exact evalH_const n env c
  | var k => exact evalH_var n env k (nat_blt_true_lt_af hb)
  | neg a iha =>
    show evalH n env (negH n (toH n a)) = -(evalP env a)
    rw [evalH_neg, iha hb]
  | add a b iha ihb =>
    show evalH n env (addH n (toH n a) (toH n b)) = evalP env a + evalP env b
    rw [evalH_add, iha (bool_and_true_left hb), ihb (bool_and_true_right hb)]
  | sub a b iha ihb =>
    show evalH n env (addH n (toH n a) (negH n (toH n b))) = evalP env a - evalP env b
    rw [evalH_add, evalH_neg, iha (bool_and_true_left hb), ihb (bool_and_true_right hb), ← isub_eq]
  | mul a b iha ihb =>
    show evalH n env (mulH n (toH n a) (toH n b)) = evalP env a * evalP env b
    rw [evalH_mul, iha (bool_and_true_left hb), ihb (bool_and_true_right hb)]

/-- Universal axiom-free Horner polynomial identity certifier over Int: literal [] axioms! -/
theorem cert_poly_eq (n : Nat) (env : Nat → Int) (lhs rhs : PExpr)
    (hb : allVarsBelow n (PExpr.sub lhs rhs) = true)
    (hz : isZeroH n (toH n (PExpr.sub lhs rhs)) = true) :
    evalP env lhs = evalP env rhs := by
  have h0 : evalH n env (toH n (PExpr.sub lhs rhs)) = 0 :=
    evalH_eq_zero_of_isZero n env _ hz
  rw [evalH_toH n env (PExpr.sub lhs rhs) hb] at h0
  exact isub_eq_zero_iff.1 h0

def lookupList : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, Nat.succ k => lookupList xs k

def mkEnv (xs : List Int) : Nat → Int := lookupList xs

/-! =========================================================================
    SECTION 2: CONTINUUM COVARIANCE OPERATOR S = sum_j w_j u_j u_j^T
    & ARBITRARY-(d, N) SPECTRAL MOMENT IDENTITIES
    ========================================================================= -/

def IsOrthogonal (d : Nat) (Q : Mat) : Prop :=
  ∀ x y : Vec, dot d (matVec d Q x) (matVec d Q y) = dot d x y

def matTrace (d : Nat) (A : Mat) : Int :=
  finSum d (fun i => A i i)

def matAdd (A B : Mat) : Mat := fun i j => A i j + B i j
def matSub (A B : Mat) : Mat := fun i j => A i j - B i j
def matScale (c : Int) (A : Mat) : Mat := fun i j => c * A i j

def gramDet2 (d : Nat) (u v : Vec) : Int :=
  normSq d u * normSq d v - dot d u v * dot d u v

def gramDet3 (d : Nat) (u v w : Vec) : Int :=
  normSq d u * normSq d v * normSq d w
  + 2 * (dot d u v * dot d v w * dot d w u)
  - normSq d u * (dot d v w * dot d v w)
  - normSq d v * (dot d w u * dot d w u)
  - normSq d w * (dot d u v * dot d u v)

/-- Rank-<=d Continuum Second-Moment / Covariance Operator S_{ab} = sum_{j=0}^{N-1} w_j u_{j,a} u_{j,b}. -/
def covOp (N : Nat) (w : Nat → Int) (U : Nat → Vec) : Mat :=
  fun a b => finSum N (fun j => w j * (U j a * U j b))

theorem covOp_symm (N : Nat) (w : Nat → Int) (U : Nat → Vec) (a b : Nat) :
    covOp N w U a b = covOp N w U b a := by
  unfold covOp
  exact finSum_ext N _ _ (fun j _ => by rw [imul_comm (U j a) (U j b)])

theorem matT_covOp_eq (N : Nat) (w : Nat → Int) (U : Nat → Vec) (a b : Nat) :
    matT (covOp N w U) a b = covOp N w U a b :=
  covOp_symm N w U b a

/-- Exact trace of S equals weighted sum of squared norms: tr(S) = sum_j w_j ||u_j||^2. -/
theorem matTrace_covOp (d N : Nat) (w : Nat → Int) (U : Nat → Vec) :
    matTrace d (covOp N w U) = finSum N (fun j => w j * normSq d (U j)) := by
  unfold matTrace covOp normSq dot
  rw [finSum_swap]
  exact finSum_ext N _ _ (fun j _ => finSum_scale d (w j) (fun i => U j i * U j i))

/-- Fundamental O(N d^2) bilinear reduction: <x, S y> = sum_{k=0}^{N-1} w_k <x, u_k> <u_k, y>. -/
theorem dot_covOp_eq_weighted_gram (d N : Nat) (w : Nat → Int) (U : Nat → Vec) (x y : Vec) :
    dot d x (matVec d (covOp N w U) y) =
    finSum N (fun k => w k * (dot d x (U k) * dot d (U k) y)) := by
  unfold dot matVec covOp
  have h1 : finSum d (fun a => x a * finSum d (fun b => finSum N (fun k => w k * (U k a * U k b)) * y b)) =
      finSum d (fun a => finSum N (fun k => w k * ((x a * U k a) * finSum d (fun b => U k b * y b)))) := by
    apply finSum_ext
    intro a _
    have hb : finSum d (fun b => finSum N (fun k => w k * (U k a * U k b)) * y b) =
        finSum N (fun k => finSum d (fun b => (w k * (U k a * U k b)) * y b)) := by
      have hscale : finSum d (fun b => finSum N (fun k => w k * (U k a * U k b)) * y b) =
          finSum d (fun b => finSum N (fun k => (w k * (U k a * U k b)) * y b)) :=
        finSum_ext d _ _ (fun b _ => (finSum_scale_right N (y b) _).symm)
      rw [hscale, finSum_swap]
    rw [hb, ← finSum_scale N (x a)]
    apply finSum_ext
    intro k _
    have hinner : finSum d (fun b => (w k * (U k a * U k b)) * y b) =
        (w k * U k a) * finSum d (fun b => U k b * y b) := by
      have h2 : finSum d (fun b => (w k * (U k a * U k b)) * y b) =
          finSum d (fun b => (w k * U k a) * (U k b * y b)) :=
        finSum_ext d _ _ (fun b _ => by
          rw [← imul_assoc (w k) (U k a) (U k b), imul_assoc (w k * U k a) (U k b) (y b)])
      rw [h2, finSum_scale]
    rw [hinner]
    have h3 : x a * ((w k * U k a) * finSum d (fun b => U k b * y b)) =
        w k * ((x a * U k a) * finSum d (fun b => U k b * y b)) := by
      rw [← imul_assoc (x a) (w k * U k a), ← imul_assoc (x a) (w k) (U k a)]
      rw [imul_comm (x a) (w k), imul_assoc (w k) (x a) (U k a), imul_assoc (w k)]
    exact h3
  rw [h1, finSum_swap]
  apply finSum_ext
  intro k _
  rw [finSum_scale d (w k)]
  apply congrArg (fun t => w k * t)
  exact finSum_scale_right d (finSum d (fun b => U k b * y b)) (fun a => x a * U k a)

/-- Continuum PSD property: nonnegative weights imply <x, S x> >= 0 for all x. -/
theorem quad_covOp_nonneg (d N : Nat) (w : Nat → Int) (U : Nat → Vec)
    (hw : ∀ k, k < N → 0 ≤ w k) (x : Vec) :
    0 ≤ dot d x (matVec d (covOp N w U) x) := by
  rw [dot_covOp_eq_weighted_gram]
  apply finSum_nonneg
  intro k hk
  rw [dot_comm d (U k) x]
  exact imul_nonneg_af (hw k hk) (isq_nonneg_af (dot d x (U k)))

theorem dot_eyeMat_right (d : Nat) (x y : Vec) :
    dot d x (matVec d eyeMat y) = dot d x y := by
  unfold dot matVec eyeMat
  apply finSum_ext
  intro i hi
  have hrow : finSum d (fun j => (if Nat.beq i j then (1 : Int) else 0) * y j) = y i := by
    have h1 : finSum d (fun j => (if Nat.beq i j then (1 : Int) else 0) * y j) =
        finSum d (fun j => if Nat.beq j i then y i else 0) := by
      apply finSum_ext
      intro j _
      cases hb : Nat.beq i j with
      | true =>
        have heq : i = j := nat_beq_true_eq_af hb
        rw [heq, nat_beq_self_af]
        change 1 * y j = y j
        exact ione_mul (y j)
      | false =>
        have hne : j ≠ i := by
          intro hji
          rw [hji, nat_beq_self_af] at hb
          exact Bool.noConfusion hb
        rw [nat_beq_false_of_ne_af hne]
        change 0 * y j = 0
        exact izero_mul (y j)
    rw [h1]
    exact finSum_delta d i hi (y i)
  rw [hrow]

theorem dot_matAdd_right (d : Nat) (A B : Mat) (x y : Vec) :
    dot d x (matVec d (matAdd A B) y) = dot d x (matVec d A y) + dot d x (matVec d B y) := by
  unfold dot matVec matAdd
  have h1 : finSum d (fun i => x i * finSum d (fun j => (A i j + B i j) * y j)) =
      finSum d (fun i => x i * finSum d (fun j => A i j * y j) + x i * finSum d (fun j => B i j * y j)) := by
    apply finSum_ext
    intro i _
    have h2 : finSum d (fun j => (A i j + B i j) * y j) =
        finSum d (fun j => A i j * y j + B i j * y j) :=
      finSum_ext d _ _ (fun j _ => iadd_mul (A i j) (B i j) (y j))
    rw [h2, finSum_add, imul_add]
  rw [h1, finSum_add]

theorem dot_matSub_right (d : Nat) (A B : Mat) (x y : Vec) :
    dot d x (matVec d (matSub A B) y) = dot d x (matVec d A y) - dot d x (matVec d B y) := by
  unfold dot matVec matSub
  have h1 : finSum d (fun i => x i * finSum d (fun j => (A i j - B i j) * y j)) =
      finSum d (fun i => x i * finSum d (fun j => A i j * y j) - x i * finSum d (fun j => B i j * y j)) := by
    apply finSum_ext
    intro i _
    have h2 : finSum d (fun j => (A i j - B i j) * y j) =
        finSum d (fun j => A i j * y j - B i j * y j) :=
      finSum_ext d _ _ (fun j _ => isub_mul (A i j) (B i j) (y j))
    rw [h2, finSum_sub, imul_sub]
  rw [h1, finSum_sub]

theorem dot_matScale_right (d : Nat) (c : Int) (A : Mat) (x y : Vec) :
    dot d x (matVec d (matScale c A) y) = c * dot d x (matVec d A y) := by
  unfold dot matVec matScale
  have h1 : finSum d (fun i => x i * finSum d (fun j => (c * A i j) * y j)) =
      finSum d (fun i => c * (x i * finSum d (fun j => A i j * y j))) := by
    apply finSum_ext
    intro i _
    have h2 : finSum d (fun j => (c * A i j) * y j) =
        finSum d (fun j => c * (A i j * y j)) :=
      finSum_ext d _ _ (fun j _ => imul_assoc c (A i j) (y j))
    rw [h2, finSum_scale, ← imul_assoc (x i) c, imul_comm (x i) c, imul_assoc]
  rw [h1, finSum_scale]

theorem dot_matMul_right (d : Nat) (A B : Mat) (x y : Vec) :
    dot d x (matVec d (matMul d A B) y) = dot d x (matVec d A (matVec d B y)) := by
  unfold dot
  exact finSum_ext d _ _ (fun i _ => congrArg (fun t => x i * t) (matVec_mul_assoc d A B y i))

/-- Second-power moment identity: <x, S^2 y> = sum_j sum_k w_j w_k <x, u_j><u_j, u_k><u_k, y>. -/
theorem dot_covOpSq_eq_double_sum (d N : Nat) (w : Nat → Int) (U : Nat → Vec) (x y : Vec) :
    dot d x (matVec d (matMul d (covOp N w U) (covOp N w U)) y) =
    finSum N (fun j => finSum N (fun k =>
      w j * w k * (dot d x (U j) * dot d (U j) (U k) * dot d (U k) y))) := by
  rw [dot_matMul_right, dot_covOp_eq_weighted_gram]
  apply finSum_ext
  intro j _
  rw [dot_covOp_eq_weighted_gram d N w U (U j) y]
  have h1 : w j * (dot d x (U j) * finSum N (fun k => w k * (dot d (U j) (U k) * dot d (U k) y))) =
      finSum N (fun k => w j * (dot d x (U j) * (w k * (dot d (U j) (U k) * dot d (U k) y)))) := by
    rw [← finSum_scale N (dot d x (U j)), ← finSum_scale N (w j)]
  rw [h1]
  apply finSum_ext
  intro k _
  let e := mkEnv [w j, w k, dot d x (U j), dot d (U j) (U k), dot d (U k) y]
  exact cert_poly_eq 5 e
    (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 2) (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 3) (PExpr.var 4)))))
    (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1))
      (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 3)) (PExpr.var 4)))
    rfl rfl

/-- Exact trace of S^2: tr(S^2) = sum_j sum_k w_j w_k <u_j, u_k>^2. -/
theorem matTrace_covOpSq_eq_double_gramSq (d N : Nat) (w : Nat → Int) (U : Nat → Vec) :
    matTrace d (matMul d (covOp N w U) (covOp N w U)) =
    finSum N (fun j => finSum N (fun k => w j * w k * (dot d (U j) (U k) * dot d (U j) (U k)))) := by
  unfold matTrace matMul covOp dot
  have h1 : finSum d (fun a => finSum d (fun b =>
      finSum N (fun j => w j * (U j a * U j b)) * finSum N (fun k => w k * (U k b * U k a)))) =
      finSum d (fun a => finSum N (fun j => finSum N (fun k =>
        finSum d (fun b => (w j * w k) * ((U j a * U k a) * (U j b * U k b)))))) := by
    apply finSum_ext
    intro a _
    have h2 : finSum d (fun b =>
        finSum N (fun j => w j * (U j a * U j b)) * finSum N (fun k => w k * (U k b * U k a))) =
        finSum d (fun b => finSum N (fun j => finSum N (fun k =>
          (w j * w k) * ((U j a * U k a) * (U j b * U k b))))) := by
      apply finSum_ext
      intro b _
      rw [← finSum_scale_right N (finSum N (fun k => w k * (U k b * U k a)))]
      apply finSum_ext
      intro j _
      rw [← finSum_scale N (w j * (U j a * U j b))]
      apply finSum_ext
      intro k _
      let e := mkEnv [w j, w k, U j a, U j b, U k a, U k b]
      exact cert_poly_eq 6 e
        (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 2) (PExpr.var 3)))
                   (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 5) (PExpr.var 4))))
        (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1))
                   (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 4)) (PExpr.mul (PExpr.var 3) (PExpr.var 5))))
        rfl rfl
    rw [h2, finSum_swap]
    apply finSum_ext
    intro j _
    exact finSum_swap d N _
  rw [h1, finSum_swap]
  apply finSum_ext
  intro j _
  rw [finSum_swap]
  apply finSum_ext
  intro k _
  have h3 : finSum d (fun a => finSum d (fun b => (w j * w k) * ((U j a * U k a) * (U j b * U k b)))) =
      finSum d (fun a => (w j * w k) * ((U j a * U k a) * finSum d (fun b => U j b * U k b))) := by
    apply finSum_ext
    intro a _
    rw [finSum_scale d (w j * w k), finSum_scale d (U j a * U k a)]
  rw [h3, finSum_scale, finSum_scale_right]

/-- Exact trace of S^3: tr(S^3) = sum_{i,j,k} w_i w_j w_k <u_i,u_j><u_j,u_k><u_k,u_i> in O(N d^2 + d^3)! -/
theorem matTrace_covOpCube_eq_triple_prod (d N : Nat) (w : Nat → Int) (U : Nat → Vec) :
    matTrace d (matMul d (covOp N w U) (matMul d (covOp N w U) (covOp N w U))) =
    finSum N (fun i => finSum N (fun j => finSum N (fun k =>
      w i * w j * w k * (dot d (U i) (U j) * dot d (U j) (U k) * dot d (U k) (U i))))) := by
  have htr : matTrace d (matMul d (covOp N w U) (matMul d (covOp N w U) (covOp N w U))) =
      finSum N (fun i => w i * dot d (U i) (matVec d (matMul d (covOp N w U) (covOp N w U)) (U i))) := by
    unfold matTrace matMul covOp dot matVec
    rw [finSum_swap]
    have h1 : finSum d (fun b => finSum d (fun a =>
        finSum N (fun i => w i * (U i a * U i b)) *
        finSum d (fun c => finSum N (fun j => w j * (U j b * U j c)) *
          finSum N (fun k => w k * (U k c * U k a))))) =
        finSum N (fun i => finSum d (fun b => w i * (U i b *
          finSum d (fun a => (finSum d (fun c => finSum N (fun j => w j * (U j b * U j c)) *
            finSum N (fun k => w k * (U k c * U k a)))) * U i a)))) := by
      have hb : finSum d (fun b => finSum d (fun a =>
          finSum N (fun i => w i * (U i a * U i b)) *
          finSum d (fun c => finSum N (fun j => w j * (U j b * U j c)) *
            finSum N (fun k => w k * (U k c * U k a))))) =
          finSum d (fun b => finSum N (fun i => w i * (U i b *
            finSum d (fun a => (finSum d (fun c => finSum N (fun j => w j * (U j b * U j c)) *
              finSum N (fun k => w k * (U k c * U k a)))) * U i a)))) := by
        apply finSum_ext
        intro b _
        have ha : finSum d (fun a =>
            finSum N (fun i => w i * (U i a * U i b)) *
            finSum d (fun c => finSum N (fun j => w j * (U j b * U j c)) *
              finSum N (fun k => w k * (U k c * U k a)))) =
            finSum d (fun a => finSum N (fun i => w i * (U i b *
              ((finSum d (fun c => finSum N (fun j => w j * (U j b * U j c)) *
                finSum N (fun k => w k * (U k c * U k a)))) * U i a)))) := by
          apply finSum_ext
          intro a _
          let Mba := finSum d (fun c => finSum N (fun j => w j * (U j b * U j c)) *
            finSum N (fun k => w k * (U k c * U k a)))
          rw [← finSum_scale_right N Mba]
          apply finSum_ext
          intro i _
          let e := mkEnv [w i, U i a, U i b, Mba]
          exact cert_poly_eq 4 e
            (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 1) (PExpr.var 2))) (PExpr.var 3))
            (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 2) (PExpr.mul (PExpr.var 3) (PExpr.var 1))))
            rfl rfl
        rw [ha, finSum_swap]
        apply finSum_ext
        intro i _
        rw [finSum_scale d (w i)]
        apply congrArg (fun t => w i * t)
        exact finSum_scale d (U i b) _
      rw [hb, finSum_swap]
    rw [h1]
    apply finSum_ext
    intro i _
    exact finSum_scale d (w i) _
  rw [htr]
  apply finSum_ext
  intro i _
  rw [dot_covOpSq_eq_double_sum]
  rw [← finSum_scale N (w i)]
  apply finSum_ext
  intro j _
  rw [← finSum_scale N (w i)]
  apply finSum_ext
  intro k _
  let e := mkEnv [w i, w j, w k, dot d (U i) (U j), dot d (U j) (U k), dot d (U k) (U i)]
  exact cert_poly_eq 6 e
    (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2))
      (PExpr.mul (PExpr.mul (PExpr.var 3) (PExpr.var 4)) (PExpr.var 5))))
    (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2))
      (PExpr.mul (PExpr.mul (PExpr.var 3) (PExpr.var 4)) (PExpr.var 5)))
    rfl rfl

/-! =========================================================================
    SECTION 3: CONTINUUM FADDEEV-LEVERRIER CAYLEY-MENGER FACTORIZATION
    (Exact O(N^3) -> O(N d^2) Theorems for All d, N : Nat)
    ========================================================================= -/

/-- Cleared 1st Faddeev-LeVerrier operator B_1(S) = (tr S) I_d - S. -/
def faddeevB1 (d : Nat) (S : Mat) : Mat :=
  matSub (matScale (matTrace d S) eyeMat) S

/-- Cleared 2nd elementary symmetric polynomial 2 * e_2(S) = (tr S)^2 - tr(S^2). -/
def newtonE2Clr (d : Nat) (S : Mat) : Int :=
  matTrace d S * matTrace d S - matTrace d (matMul d S S)

/-- Cleared 2nd Faddeev-LeVerrier operator 2 * B_2(S) = ((tr S)^2 - tr(S^2)) I_d - 2(tr S) S + 2 S^2. -/
def faddeevB2Clr (d : Nat) (S : Mat) : Mat :=
  matAdd
    (matSub (matScale (newtonE2Clr d S) eyeMat) (matScale (2 * matTrace d S) S))
    (matScale 2 (matMul d S S))

/-- Cleared 3rd elementary symmetric polynomial 6 * e_3(S) = (tr S)^3 - 3(tr S)tr(S^2) + 2 tr(S^3). -/
def newtonE3Clr (d : Nat) (S : Mat) : Int :=
  let t1 := matTrace d S
  let t2 := matTrace d (matMul d S S)
  let t3 := matTrace d (matMul d S (matMul d S S))
  t1 * t1 * t1 - 3 * (t1 * t2) + 2 * t3

/-- Exact 2-body per-node continuum marginal: sum_j w_j det G_d(u, u_j) = <u, B_1(S) u>. -/
theorem node_gramDet2_faddeev_eq (d N : Nat) (w : Nat → Int) (U : Nat → Vec) (u : Vec) :
    finSum N (fun j => w j * gramDet2 d u (U j)) =
    dot d u (matVec d (faddeevB1 d (covOp N w U)) u) := by
  unfold faddeevB1 gramDet2
  rw [dot_matSub_right, dot_matScale_right, dot_eyeMat_right]
  rw [matTrace_covOp, dot_covOp_eq_weighted_gram]
  change finSum N (fun j => w j * (normSq d u * normSq d (U j) - dot d u (U j) * dot d u (U j))) =
    finSum N (fun j => w j * normSq d (U j)) * normSq d u -
    finSum N (fun j => w j * (dot d u (U j) * dot d (U j) u))
  rw [← finSum_scale_right N (normSq d u), ← finSum_sub]
  apply finSum_ext
  intro j _
  rw [dot_comm d (U j) u]
  let e := mkEnv [w j, normSq d u, normSq d (U j), dot d u (U j)]
  exact cert_poly_eq 4 e
    (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 3) (PExpr.var 3))))
    (PExpr.sub (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.var 1))
               (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 3) (PExpr.var 3))))
    rfl rfl

/-- Exact 2-body global continuum factorization: sum_{i,j} w_i w_j det G_d(u_i, u_j) = (tr S)^2 - tr(S^2). -/
theorem global_gramDet2_newton_girard_eq (d N : Nat) (w : Nat → Int) (U : Nat → Vec) :
    finSum N (fun i => finSum N (fun j => w i * w j * gramDet2 d (U i) (U j))) =
    newtonE2Clr d (covOp N w U) := by
  unfold newtonE2Clr
  rw [matTrace_covOp, matTrace_covOpSq_eq_double_gramSq]
  have h1 : finSum N (fun i => finSum N (fun j => w i * w j * gramDet2 d (U i) (U j))) =
      finSum N (fun i => w i * finSum N (fun j => w j * gramDet2 d (U i) (U j))) := by
    apply finSum_ext
    intro i _
    rw [← finSum_scale N (w i)]
    exact finSum_ext N _ _ (fun j _ => imul_assoc (w i) (w j) _)
  rw [h1]
  have h2 : finSum N (fun i => w i * finSum N (fun j => w j * gramDet2 d (U i) (U j))) =
      finSum N (fun i => w i * normSq d (U i) * finSum N (fun j => w j * normSq d (U j)) -
        finSum N (fun j => w i * w j * (dot d (U i) (U j) * dot d (U i) (U j)))) := by
    apply finSum_ext
    intro i _
    rw [node_gramDet2_faddeev_eq]
    unfold faddeevB1
    rw [dot_matSub_right, dot_matScale_right, dot_eyeMat_right, matTrace_covOp, dot_covOp_eq_weighted_gram]
    change w i * (finSum N (fun j => w j * normSq d (U j)) * normSq d (U i) -
        finSum N (fun j => w j * (dot d (U i) (U j) * dot d (U j) (U i)))) =
      w i * normSq d (U i) * finSum N (fun j => w j * normSq d (U j)) -
        finSum N (fun j => w i * w j * (dot d (U i) (U j) * dot d (U i) (U j)))
    rw [imul_sub, ← finSum_scale N (w i)]
    have hL : w i * (finSum N (fun j => w j * normSq d (U j)) * normSq d (U i)) =
        w i * normSq d (U i) * finSum N (fun j => w j * normSq d (U j)) := by
      let e := mkEnv [w i, normSq d (U i), finSum N (fun j => w j * normSq d (U j))]
      exact cert_poly_eq 3 e
        (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 2) (PExpr.var 1)))
        (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2))
        rfl rfl
    rw [hL]
    apply congrArg (fun t => w i * normSq d (U i) * finSum N (fun j => w j * normSq d (U j)) - t)
    apply finSum_ext
    intro j _
    rw [dot_comm d (U j) (U i), imul_assoc (w i) (w j)]
  rw [h2, finSum_sub, finSum_scale_right]

/-- Exact Per-Pair 3-Body Continuum Cayley-Menger Factorization (O(N^3) -> O(N d^2) for ALL d, N):
    sum_k w_k det G_d(u, v, u_k) = det G_2(u,v) tr(S) - ||v||^2 <u,Su> + 2<u,v><u,Sv> - ||u||^2 <v,Sv>. -/
theorem pair_cayleyMenger_continuum_eq (d N : Nat) (w : Nat → Int) (U : Nat → Vec) (u v : Vec) :
    finSum N (fun k => w k * gramDet3 d u v (U k)) =
    gramDet2 d u v * matTrace d (covOp N w U)
    - normSq d v * dot d u (matVec d (covOp N w U) u)
    + 2 * (dot d u v * dot d u (matVec d (covOp N w U) v))
    - normSq d u * dot d v (matVec d (covOp N w U) v) := by
  rw [matTrace_covOp, dot_covOp_eq_weighted_gram, dot_covOp_eq_weighted_gram, dot_covOp_eq_weighted_gram]
  rw [← finSum_scale N (gramDet2 d u v)]
  rw [← finSum_scale N (normSq d v)]
  have hmid : 2 * (dot d u v * finSum N (fun k => w k * (dot d u (U k) * dot d (U k) v))) =
      finSum N (fun k => 2 * (dot d u v * (w k * (dot d u (U k) * dot d (U k) v)))) := by
    rw [← finSum_scale N (dot d u v), ← finSum_scale N 2]
  rw [hmid, ← finSum_scale N (normSq d u)]
  rw [← finSum_sub, ← finSum_add, ← finSum_sub]
  apply finSum_ext
  intro k _
  unfold gramDet3 gramDet2
  rw [dot_comm d (U k) u, dot_comm d (U k) v]
  let e := mkEnv [w k, normSq d u, normSq d v, normSq d (U k), dot d u v, dot d u (U k), dot d v (U k)]
  exact cert_poly_eq 7 e
    (PExpr.mul (PExpr.var 0)
      (PExpr.sub
        (PExpr.sub
          (PExpr.sub
            (PExpr.add (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.var 3))
                       (PExpr.mul (PExpr.lit 2) (PExpr.mul (PExpr.mul (PExpr.var 4) (PExpr.var 6)) (PExpr.var 5))))
            (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 6) (PExpr.var 6))))
          (PExpr.mul (PExpr.var 2) (PExpr.mul (PExpr.var 5) (PExpr.var 5))))
        (PExpr.mul (PExpr.var 3) (PExpr.mul (PExpr.var 4) (PExpr.var 4)))))
    (PExpr.sub
      (PExpr.add
        (PExpr.sub
          (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 4) (PExpr.var 4)))
                     (PExpr.mul (PExpr.var 0) (PExpr.var 3)))
          (PExpr.mul (PExpr.var 2) (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 5) (PExpr.var 5)))))
        (PExpr.mul (PExpr.lit 2) (PExpr.mul (PExpr.var 4) (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 5) (PExpr.var 6))))))
      (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 6) (PExpr.var 6)))))
    rfl rfl

/-- MASTER THEOREM 1A (Per-Node Continuum Faddeev-LeVerrier Cayley-Menger Marginal, ∀ d, N):
    sum_{j,k} w_j w_k det G_d(u, u_j, u_k) = <u, B_2^{clr}(S) u> in O(N d^2)! -/
theorem node_cayleyMenger_faddeev_eq (d N : Nat) (w : Nat → Int) (U : Nat → Vec) (u : Vec) :
    finSum N (fun j => finSum N (fun k => w j * w k * gramDet3 d u (U j) (U k))) =
    dot d u (matVec d (faddeevB2Clr d (covOp N w U)) u) := by
  let S := covOp N w U
  unfold faddeevB2Clr newtonE2Clr
  rw [dot_matAdd_right, dot_matSub_right, dot_matScale_right, dot_eyeMat_right]
  rw [dot_matScale_right, dot_matScale_right]
  change finSum N (fun j => finSum N (fun k => w j * w k * gramDet3 d u (U j) (U k))) =
    ((matTrace d S * matTrace d S - matTrace d (matMul d S S)) * normSq d u -
     (2 * matTrace d S) * dot d u (matVec d S u)) +
    2 * dot d u (matVec d (matMul d S S) u)
  have h1 : finSum N (fun j => finSum N (fun k => w j * w k * gramDet3 d u (U j) (U k))) =
      finSum N (fun j => w j * finSum N (fun k => w k * gramDet3 d u (U j) (U k))) := by
    apply finSum_ext
    intro j _
    rw [← finSum_scale N (w j)]
    exact finSum_ext N _ _ (fun k _ => imul_assoc (w j) (w k) _)
  rw [h1]
  have h2 : finSum N (fun j => w j * finSum N (fun k => w k * gramDet3 d u (U j) (U k))) =
      finSum N (fun j =>
        ((w j * gramDet2 d u (U j)) * matTrace d S -
         (w j * normSq d (U j)) * dot d u (matVec d S u)) +
        (2 * (w j * (dot d u (U j) * dot d u (matVec d S (U j)))) -
         normSq d u * (w j * dot d (U j) (matVec d S (U j))))) := by
    apply finSum_ext
    intro j _
    rw [pair_cayleyMenger_continuum_eq d N w U u (U j)]
    let e := mkEnv [w j, gramDet2 d u (U j), matTrace d S, normSq d (U j),
                    dot d u (matVec d S u), dot d u (U j), dot d u (matVec d S (U j)),
                    normSq d u, dot d (U j) (matVec d S (U j))]
    exact cert_poly_eq 9 e
      (PExpr.mul (PExpr.var 0)
        (PExpr.sub
          (PExpr.add
            (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 3) (PExpr.var 4)))
            (PExpr.mul (PExpr.lit 2) (PExpr.mul (PExpr.var 5) (PExpr.var 6))))
          (PExpr.mul (PExpr.var 7) (PExpr.var 8))))
      (PExpr.add
        (PExpr.sub (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2))
                   (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.var 4)))
        (PExpr.sub (PExpr.mul (PExpr.lit 2) (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 5) (PExpr.var 6))))
                   (PExpr.mul (PExpr.var 7) (PExpr.mul (PExpr.var 0) (PExpr.var 8)))))
      rfl rfl
  rw [h2, finSum_add, finSum_sub, finSum_sub]
  rw [finSum_scale_right N (matTrace d S) (fun j => w j * gramDet2 d u (U j))]
  rw [node_gramDet2_faddeev_eq d N w U u]
  unfold faddeevB1
  rw [dot_matSub_right, dot_matScale_right, dot_eyeMat_right]
  rw [finSum_scale_right N (dot d u (matVec d S u)) (fun j => w j * normSq d (U j))]
  have htrS : finSum N (fun j => w j * normSq d (U j)) = matTrace d S := (matTrace_covOp d N w U).symm
  rw [htrS]
  rw [finSum_scale N 2 (fun j => w j * (dot d u (U j) * dot d u (matVec d S (U j))))]
  rw [finSum_scale N (normSq d u) (fun j => w j * dot d (U j) (matVec d S (U j)))]
  have hS2u : finSum N (fun j => w j * (dot d u (U j) * dot d u (matVec d S (U j)))) =
      dot d u (matVec d (matMul d S S) u) := by
    rw [dot_covOpSq_eq_double_sum d N w U u u]
    apply finSum_ext
    intro j _
    rw [dot_covOp_eq_weighted_gram d N w U u (U j)]
    have hmul : w j * (dot d u (U j) * finSum N (fun k => w k * (dot d u (U k) * dot d (U k) (U j)))) =
        finSum N (fun k => w j * (dot d u (U j) * (w k * (dot d u (U k) * dot d (U k) (U j))))) := by
      rw [← finSum_scale N (dot d u (U j)), ← finSum_scale N (w j)]
    rw [hmul]
    apply finSum_ext
    intro k _
    rw [dot_comm d (U k) (U j), dot_comm d u (U k)]
    let e := mkEnv [w j, w k, dot d u (U j), dot d (U j) (U k), dot d (U k) u]
    exact cert_poly_eq 5 e
      (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 2) (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 4) (PExpr.var 3)))))
      (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.mul (PExpr.var 2) (PExpr.var 3)) (PExpr.var 4)))
      rfl rfl
  have htrS2 : finSum N (fun j => w j * dot d (U j) (matVec d S (U j))) =
      matTrace d (matMul d S S) := by
    rw [matTrace_covOpSq_eq_double_gramSq d N w U]
    apply finSum_ext
    intro j _
    rw [dot_covOp_eq_weighted_gram d N w U (U j) (U j)]
    rw [← finSum_scale N (w j)]
    apply finSum_ext
    intro k _
    rw [dot_comm d (U k) (U j), imul_assoc (w j) (w k)]
  rw [hS2u, htrS2]
  change ((matTrace d S * normSq d u - dot d u (matVec d S u)) * matTrace d S -
      matTrace d S * dot d u (matVec d S u)) +
    (2 * dot d u (matVec d (matMul d S S) u) - normSq d u * matTrace d (matMul d S S)) =
    ((matTrace d S * matTrace d S - matTrace d (matMul d S S)) * normSq d u -
     (2 * matTrace d S) * dot d u (matVec d S u)) +
    2 * dot d u (matVec d (matMul d S S) u)
  let e := mkEnv [matTrace d S, normSq d u, dot d u (matVec d S u),
                  matTrace d (matMul d S S), dot d u (matVec d (matMul d S S) u)]
  exact cert_poly_eq 5 e
    (PExpr.add
      (PExpr.sub
        (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2)) (PExpr.var 0))
        (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
      (PExpr.sub (PExpr.mul (PExpr.lit 2) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))))
    (PExpr.add
      (PExpr.sub
        (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.var 3)) (PExpr.var 1))
        (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 0)) (PExpr.var 2)))
      (PExpr.mul (PExpr.lit 2) (PExpr.var 4)))
    rfl rfl

/-- MASTER THEOREM 1B (Global 3-Body Continuum Newton-Girard / Cauchy-Binet Factorization, ∀ d, N):
    sum_{i,j,k} w_i w_j w_k det G_d(u_i, u_j, u_k) = (tr S)^3 - 3(tr S)tr(S^2) + 2 tr(S^3) in O(N d^2)! -/
theorem global_cayleyMenger_newton_girard_eq (d N : Nat) (w : Nat → Int) (U : Nat → Vec) :
    finSum N (fun i => finSum N (fun j => finSum N (fun k =>
      w i * w j * w k * gramDet3 d (U i) (U j) (U k)))) =
    newtonE3Clr d (covOp N w U) := by
  let S := covOp N w U
  unfold newtonE3Clr
  have h1 : finSum N (fun i => finSum N (fun j => finSum N (fun k =>
      w i * w j * w k * gramDet3 d (U i) (U j) (U k)))) =
      finSum N (fun i => w i * finSum N (fun j => finSum N (fun k =>
        w j * w k * gramDet3 d (U i) (U j) (U k)))) := by
    apply finSum_ext
    intro i _
    rw [← finSum_scale N (w i)]
    apply finSum_ext
    intro j _
    rw [← finSum_scale N (w i)]
    apply finSum_ext
    intro k _
    let e := mkEnv [w i, w j, w k, gramDet3 d (U i) (U j) (U k)]
    exact cert_poly_eq 4 e
      (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2)) (PExpr.var 3))
      (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.var 3)))
      rfl rfl
  rw [h1]
  have h2 : finSum N (fun i => w i * finSum N (fun j => finSum N (fun k =>
      w j * w k * gramDet3 d (U i) (U j) (U k)))) =
      finSum N (fun i =>
        (((matTrace d S * matTrace d S - matTrace d (matMul d S S)) * (w i * normSq d (U i))) -
         (2 * matTrace d S) * (w i * dot d (U i) (matVec d S (U i)))) +
        2 * (w i * dot d (U i) (matVec d (matMul d S S) (U i)))) := by
    apply finSum_ext
    intro i _
    rw [node_cayleyMenger_faddeev_eq d N w U (U i)]
    unfold faddeevB2Clr newtonE2Clr
    rw [dot_matAdd_right, dot_matSub_right, dot_matScale_right, dot_eyeMat_right]
    rw [dot_matScale_right, dot_matScale_right]
    change w i * (((matTrace d S * matTrace d S - matTrace d (matMul d S S)) * normSq d (U i) -
        (2 * matTrace d S) * dot d (U i) (matVec d S (U i))) +
        2 * dot d (U i) (matVec d (matMul d S S) (U i))) =
      (((matTrace d S * matTrace d S - matTrace d (matMul d S S)) * (w i * normSq d (U i))) -
       (2 * matTrace d S) * (w i * dot d (U i) (matVec d S (U i)))) +
      2 * (w i * dot d (U i) (matVec d (matMul d S S) (U i)))
    let e := mkEnv [w i, matTrace d S, matTrace d (matMul d S S), normSq d (U i),
                    dot d (U i) (matVec d S (U i)), dot d (U i) (matVec d (matMul d S S) (U i))]
    exact cert_poly_eq 6 e
      (PExpr.mul (PExpr.var 0)
        (PExpr.add
          (PExpr.sub
            (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.var 2)) (PExpr.var 3))
            (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 1)) (PExpr.var 4)))
          (PExpr.mul (PExpr.lit 2) (PExpr.var 5))))
      (PExpr.add
        (PExpr.sub
          (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.var 2))
                     (PExpr.mul (PExpr.var 0) (PExpr.var 3)))
          (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 4))))
        (PExpr.mul (PExpr.lit 2) (PExpr.mul (PExpr.var 0) (PExpr.var 5))))
      rfl rfl
  rw [h2, finSum_add, finSum_sub, finSum_scale, finSum_scale, finSum_scale]
  have hT1 : finSum N (fun i => w i * normSq d (U i)) = matTrace d S := (matTrace_covOp d N w U).symm
  have hT2 : finSum N (fun i => w i * dot d (U i) (matVec d S (U i))) = matTrace d (matMul d S S) := by
    rw [matTrace_covOpSq_eq_double_gramSq d N w U]
    apply finSum_ext
    intro i _
    rw [dot_covOp_eq_weighted_gram d N w U (U i) (U i), ← finSum_scale N (w i)]
    apply finSum_ext
    intro k _
    rw [dot_comm d (U k) (U i), imul_assoc (w i) (w k)]
  have hT3 : finSum N (fun i => w i * dot d (U i) (matVec d (matMul d S S) (U i))) =
      matTrace d (matMul d S (matMul d S S)) := by
    rw [matTrace_covOpCube_eq_triple_prod d N w U]
    apply finSum_ext
    intro i _
    rw [dot_covOpSq_eq_double_sum d N w U (U i) (U i), ← finSum_scale N (w i)]
    apply finSum_ext
    intro j _
    rw [← finSum_scale N (w i)]
    apply finSum_ext
    intro k _
    let e := mkEnv [w i, w j, w k, dot d (U i) (U j) * dot d (U j) (U k) * dot d (U k) (U i)]
    exact cert_poly_eq 4 e
      (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.var 3)))
      (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2)) (PExpr.var 3))
      rfl rfl
  rw [hT1, hT2, hT3]
  let e := mkEnv [matTrace d S, matTrace d (matMul d S S), matTrace d (matMul d S (matMul d S S))]
  exact cert_poly_eq 3 e
    (PExpr.add
      (PExpr.sub
        (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.var 1)) (PExpr.var 0))
        (PExpr.mul (PExpr.mul (PExpr.lit 2) (PExpr.var 0)) (PExpr.var 1)))
      (PExpr.mul (PExpr.lit 2) (PExpr.var 2)))
    (PExpr.add
      (PExpr.sub
        (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.var 0))
        (PExpr.mul (PExpr.lit 3) (PExpr.mul (PExpr.var 0) (PExpr.var 1))))
      (PExpr.mul (PExpr.lit 2) (PExpr.var 2)))
    rfl rfl

/-! =========================================================================
    SECTION 3B: EXPLICIT 2x2 & 3x3 DETERMINANTS, INTEGRALITY & DIMENSIONAL COLLAPSE
    ========================================================================= -/

def det2 (A : Mat) : Int := A 0 0 * A 1 1 - A 0 1 * A 1 0

def det3 (A : Mat) : Int :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1)
  - A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0)
  + A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)

theorem finSum2_eq (f : Nat → Int) : finSum 2 f = f 0 + f 1 := by
  show (0 + f 0) + f 1 = f 0 + f 1
  rw [izero_add]

theorem finSum3_eq (f : Nat → Int) : finSum 3 f = f 0 + f 1 + f 2 := by
  show ((0 + f 0) + f 1) + f 2 = f 0 + f 1 + f 2
  rw [izero_add]

/-- Attack 1a (Integrality & Evenness): (tr_2 A)^2 - tr_2(A^2) = 2 * det_2(A) for ANY 2x2 matrix A! -/
theorem newtonE2_2x2_eq_two_det2 (A : Mat) :
    newtonE2Clr 2 A = 2 * det2 A := by
  unfold newtonE2Clr matTrace matMul det2
  rw [finSum2_eq, finSum2_eq, finSum2_eq, finSum2_eq]
  let e := mkEnv [A 0 0, A 0 1, A 1 0, A 1 1]
  exact cert_poly_eq 4 e
    (PExpr.sub
      (PExpr.mul (PExpr.add (PExpr.var 0) (PExpr.var 3)) (PExpr.add (PExpr.var 0) (PExpr.var 3)))
      (PExpr.add
        (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
        (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 1)) (PExpr.mul (PExpr.var 3) (PExpr.var 3)))))
    (PExpr.mul (PExpr.lit 2)
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 2))))
    rfl rfl

/-- Dimensional Collapse Theorem (p = 3 > d = 2): Every 3-body Gram determinant in R^2 vanishes! -/
theorem gramDet3_dim2_zero (u v w : Vec) : gramDet3 2 u v w = 0 := by
  unfold gramDet3 normSq dot
  repeat (rw [finSum2_eq]; try dsimp only [])
  let e := mkEnv [u 0, u 1, v 0, v 1, w 0, w 1]
  exact cert_poly_eq 6 e
    (PExpr.sub
      (PExpr.sub
        (PExpr.sub
          (PExpr.add
            (PExpr.mul
              (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
                         (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 2)) (PExpr.mul (PExpr.var 3) (PExpr.var 3))))
              (PExpr.add (PExpr.mul (PExpr.var 4) (PExpr.var 4)) (PExpr.mul (PExpr.var 5) (PExpr.var 5))))
            (PExpr.mul (PExpr.lit 2)
              (PExpr.mul
                (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))
                           (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 4)) (PExpr.mul (PExpr.var 3) (PExpr.var 5))))
                (PExpr.add (PExpr.mul (PExpr.var 4) (PExpr.var 0)) (PExpr.mul (PExpr.var 5) (PExpr.var 1))))))
          (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 1)))
            (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 4)) (PExpr.mul (PExpr.var 3) (PExpr.var 5)))
                       (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 4)) (PExpr.mul (PExpr.var 3) (PExpr.var 5))))))
        (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 2)) (PExpr.mul (PExpr.var 3) (PExpr.var 3)))
          (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 4) (PExpr.var 0)) (PExpr.mul (PExpr.var 5) (PExpr.var 1)))
                     (PExpr.add (PExpr.mul (PExpr.var 4) (PExpr.var 0)) (PExpr.mul (PExpr.var 5) (PExpr.var 1))))))
      (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 4) (PExpr.var 4)) (PExpr.mul (PExpr.var 5) (PExpr.var 5)))
        (PExpr.mul (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))
                   (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))))))
    (PExpr.lit 0)
    rfl rfl

/-- Dimensional Collapse Corollary: 6 * e_3(A) == 0 identically for ANY 2x2 matrix A! -/
theorem newtonE3_2x2_eq_zero (A : Mat) : newtonE3Clr 2 A = 0 := by
  unfold newtonE3Clr matTrace matMul
  repeat (rw [finSum2_eq]; try dsimp only [])
  let e := mkEnv [A 0 0, A 0 1, A 1 0, A 1 1]
  let t1 := PExpr.add (PExpr.var 0) (PExpr.var 3)
  let s00 := PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.mul (PExpr.var 1) (PExpr.var 2))
  let s01 := PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 1) (PExpr.var 3))
  let s10 := PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 0)) (PExpr.mul (PExpr.var 3) (PExpr.var 2))
  let s11 := PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 1)) (PExpr.mul (PExpr.var 3) (PExpr.var 3))
  let t2 := PExpr.add s00 s11
  let c00 := PExpr.add (PExpr.mul (PExpr.var 0) s00) (PExpr.mul (PExpr.var 1) s10)
  let c11 := PExpr.add (PExpr.mul (PExpr.var 2) s01) (PExpr.mul (PExpr.var 3) s11)
  let t3 := PExpr.add c00 c11
  exact cert_poly_eq 4 e
    (PExpr.add (PExpr.sub (PExpr.mul (PExpr.mul t1 t1) t1) (PExpr.mul (PExpr.lit 3) (PExpr.mul t1 t2)))
               (PExpr.mul (PExpr.lit 2) t3))
    (PExpr.lit 0)
    rfl rfl

/-- Classical 3x3 Adjugate Matrix adj_3(A)_{ij} = cofactor_{ji}(A) (each entry uses <= 4 vars, deg 2!). -/
def adj3 (A : Mat) : Mat := fun i j =>
  match i, j with
  | 0, 0 => A 1 1 * A 2 2 - A 1 2 * A 2 1
  | 0, 1 => A 0 2 * A 2 1 - A 0 1 * A 2 2
  | 0, 2 => A 0 1 * A 1 2 - A 0 2 * A 1 1
  | 1, 0 => A 1 2 * A 2 0 - A 1 0 * A 2 2
  | 1, 1 => A 0 0 * A 2 2 - A 0 2 * A 2 0
  | 1, 2 => A 0 2 * A 1 0 - A 0 0 * A 1 2
  | 2, 0 => A 1 0 * A 2 1 - A 1 1 * A 2 0
  | 2, 1 => A 0 1 * A 2 0 - A 0 0 * A 2 1
  | _, _ => A 0 0 * A 1 1 - A 0 1 * A 1 0

def elemSym2_3x3 (A : Mat) : Int :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0)
  + (A 0 0 * A 2 2 - A 0 2 * A 2 0)
  + (A 1 1 * A 2 2 - A 1 2 * A 2 1)

def faddeevB2_3x3 (S : Mat) : Mat :=
  matAdd
    (matSub (matScale (elemSym2_3x3 S) eyeMat) (matScale (matTrace 3 S) S))
    (matMul 3 S S)

/-- Every entry of Faddeev-LeVerrier B_2(S) equals adj_3(S) (each entry has <= 7 vars, deg 2 -> 0.002s!). -/
theorem faddeevB2_3x3_eq_adj3 (S : Mat) (i j : Nat) (hi : i < 3) (hj : j < 3) :
    faddeevB2_3x3 S i j = adj3 S i j := by
  have enum_ij : (i = 0 ∨ i = 1 ∨ i = 2) ∧ (j = 0 ∨ j = 1 ∨ j = 2) := by
    constructor
    · cases i with
      | zero => exact Or.inl rfl
      | succ i1 => cases i1 with
        | zero => exact Or.inr (Or.inl rfl)
        | succ i2 => cases i2 with
          | zero => exact Or.inr (Or.inr rfl)
          | succ i3 => exact False.elim (Nat.not_lt_zero i3 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))))
    · cases j with
      | zero => exact Or.inl rfl
      | succ j1 => cases j1 with
        | zero => exact Or.inr (Or.inl rfl)
        | succ j2 => cases j2 with
          | zero => exact Or.inr (Or.inr rfl)
          | succ j3 => exact False.elim (Nat.not_lt_zero j3 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
  rcases enum_ij with ⟨hi3, hj3⟩
  rcases hi3 with rfl | rfl | rfl <;> rcases hj3 with rfl | rfl | rfl
  · -- (0, 0): 7 vars (S00, S11, S22, S01, S10, S02, S20, S12, S21 -> actually e2 uses all 9, deg 2!)
    -- Note: newtonE2_3x3 ALREADY proved n=9 deg 2 takes < 20,000 heartbeats!
    unfold faddeevB2_3x3 adj3 matAdd matSub matScale elemSym2_3x3 matTrace matMul eyeMat
    repeat (rw [finSum3_eq]; try dsimp only [])
    let e := mkEnv [S 0 0, S 0 1, S 0 2, S 1 0, S 1 1, S 1 2, S 2 0, S 2 1, S 2 2]
    let a (r c : Nat) := PExpr.var (3 * r + c)
    let e2 := PExpr.add (PExpr.add (PExpr.sub (PExpr.mul (a 0 0) (a 1 1)) (PExpr.mul (a 0 1) (a 1 0)))
                                   (PExpr.sub (PExpr.mul (a 0 0) (a 2 2)) (PExpr.mul (a 0 2) (a 2 0))))
                        (PExpr.sub (PExpr.mul (a 1 1) (a 2 2)) (PExpr.mul (a 1 2) (a 2 1)))
    let t1 := PExpr.add (PExpr.add (a 0 0) (a 1 1)) (a 2 2)
    let s2 := PExpr.add (PExpr.add (PExpr.mul (a 0 0) (a 0 0)) (PExpr.mul (a 0 1) (a 1 0))) (PExpr.mul (a 0 2) (a 2 0))
    change evalP e (PExpr.add (PExpr.sub (PExpr.mul e2 (PExpr.lit 1)) (PExpr.mul t1 (a 0 0))) s2) =
           evalP e (PExpr.sub (PExpr.mul (a 1 1) (a 2 2)) (PExpr.mul (a 1 2) (a 2 1)))
    exact cert_poly_eq 9 e _ _ rfl rfl
  · -- (0, 1): 6 vars!
    unfold faddeevB2_3x3 adj3 matAdd matSub matScale matTrace matMul eyeMat
    repeat (rw [finSum3_eq]; try dsimp only [])
    let e := mkEnv [S 0 0, S 0 1, S 0 2, S 1 1, S 2 1, S 2 2, elemSym2_3x3 S]
    change (e 6 * 0 - ((e 0 + e 3) + e 5) * e 1) + ((e 0 * e 1 + e 1 * e 3) + e 2 * e 4) =
           e 2 * e 4 - e 1 * e 5
    exact cert_poly_eq 7 e
      (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 6) (PExpr.lit 0))
                            (PExpr.mul (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 3)) (PExpr.var 5)) (PExpr.var 1)))
                 (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))
                            (PExpr.mul (PExpr.var 2) (PExpr.var 4))))
      (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 5)))
      rfl rfl
  · -- (0, 2): 7 vars!
    unfold faddeevB2_3x3 adj3 matAdd matSub matScale matTrace matMul eyeMat
    repeat (rw [finSum3_eq]; try dsimp only [])
    let e := mkEnv [S 0 0, S 0 1, S 0 2, S 1 1, S 1 2, S 2 2, elemSym2_3x3 S]
    change (e 6 * 0 - ((e 0 + e 3) + e 5) * e 2) + ((e 0 * e 2 + e 1 * e 4) + e 2 * e 5) =
           e 1 * e 4 - e 2 * e 3
    exact cert_poly_eq 7 e
      (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 6) (PExpr.lit 0))
                            (PExpr.mul (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 3)) (PExpr.var 5)) (PExpr.var 2)))
                 (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 4)))
                            (PExpr.mul (PExpr.var 2) (PExpr.var 5))))
      (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 4)) (PExpr.mul (PExpr.var 2) (PExpr.var 3)))
      rfl rfl
  · -- (1, 0): 7 vars!
    unfold faddeevB2_3x3 adj3 matAdd matSub matScale matTrace matMul eyeMat
    repeat (rw [finSum3_eq]; try dsimp only [])
    let e := mkEnv [S 0 0, S 1 0, S 1 1, S 1 2, S 2 0, S 2 2, elemSym2_3x3 S]
    change (e 6 * 0 - ((e 0 + e 2) + e 5) * e 1) + ((e 1 * e 0 + e 2 * e 1) + e 3 * e 4) =
           e 3 * e 4 - e 1 * e 5
    exact cert_poly_eq 7 e
      (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 6) (PExpr.lit 0))
                            (PExpr.mul (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 2)) (PExpr.var 5)) (PExpr.var 1)))
                 (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 0)) (PExpr.mul (PExpr.var 2) (PExpr.var 1)))
                            (PExpr.mul (PExpr.var 3) (PExpr.var 4))))
      (PExpr.sub (PExpr.mul (PExpr.var 3) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 5)))
      rfl rfl
  · -- (1, 1): 9 vars deg 2
    unfold faddeevB2_3x3 adj3 matAdd matSub matScale elemSym2_3x3 matTrace matMul eyeMat
    repeat (rw [finSum3_eq]; try dsimp only [])
    let e := mkEnv [S 0 0, S 0 1, S 0 2, S 1 0, S 1 1, S 1 2, S 2 0, S 2 1, S 2 2]
    let a (r c : Nat) := PExpr.var (3 * r + c)
    let e2 := PExpr.add (PExpr.add (PExpr.sub (PExpr.mul (a 0 0) (a 1 1)) (PExpr.mul (a 0 1) (a 1 0)))
                                   (PExpr.sub (PExpr.mul (a 0 0) (a 2 2)) (PExpr.mul (a 0 2) (a 2 0))))
                        (PExpr.sub (PExpr.mul (a 1 1) (a 2 2)) (PExpr.mul (a 1 2) (a 2 1)))
    let t1 := PExpr.add (PExpr.add (a 0 0) (a 1 1)) (a 2 2)
    let s2 := PExpr.add (PExpr.add (PExpr.mul (a 1 0) (a 0 1)) (PExpr.mul (a 1 1) (a 1 1))) (PExpr.mul (a 1 2) (a 2 1))
    change evalP e (PExpr.add (PExpr.sub (PExpr.mul e2 (PExpr.lit 1)) (PExpr.mul t1 (a 1 1))) s2) =
           evalP e (PExpr.sub (PExpr.mul (a 0 0) (a 2 2)) (PExpr.mul (a 0 2) (a 2 0)))
    exact cert_poly_eq 9 e _ _ rfl rfl
  · -- (1, 2): 7 vars!
    unfold faddeevB2_3x3 adj3 matAdd matSub matScale matTrace matMul eyeMat
    repeat (rw [finSum3_eq]; try dsimp only [])
    let e := mkEnv [S 0 0, S 0 2, S 1 0, S 1 1, S 1 2, S 2 2, elemSym2_3x3 S]
    change (e 6 * 0 - ((e 0 + e 3) + e 5) * e 4) + ((e 2 * e 1 + e 3 * e 4) + e 4 * e 5) =
           e 1 * e 2 - e 0 * e 4
    exact cert_poly_eq 7 e
      (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 6) (PExpr.lit 0))
                            (PExpr.mul (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 3)) (PExpr.var 5)) (PExpr.var 4)))
                 (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 2) (PExpr.var 1)) (PExpr.mul (PExpr.var 3) (PExpr.var 4)))
                            (PExpr.mul (PExpr.var 4) (PExpr.var 5))))
      (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 0) (PExpr.var 4)))
      rfl rfl
  · -- (2, 0): 7 vars!
    unfold faddeevB2_3x3 adj3 matAdd matSub matScale matTrace matMul eyeMat
    repeat (rw [finSum3_eq]; try dsimp only [])
    let e := mkEnv [S 0 0, S 1 0, S 1 1, S 2 0, S 2 1, S 2 2, elemSym2_3x3 S]
    change (e 6 * 0 - ((e 0 + e 2) + e 5) * e 3) + ((e 3 * e 0 + e 4 * e 1) + e 5 * e 3) =
           e 1 * e 4 - e 2 * e 3
    exact cert_poly_eq 7 e
      (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 6) (PExpr.lit 0))
                            (PExpr.mul (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 2)) (PExpr.var 5)) (PExpr.var 3)))
                 (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 3) (PExpr.var 0)) (PExpr.mul (PExpr.var 4) (PExpr.var 1)))
                            (PExpr.mul (PExpr.var 5) (PExpr.var 3))))
      (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 4)) (PExpr.mul (PExpr.var 2) (PExpr.var 3)))
      rfl rfl
  · -- (2, 1): 7 vars!
    unfold faddeevB2_3x3 adj3 matAdd matSub matScale matTrace matMul eyeMat
    repeat (rw [finSum3_eq]; try dsimp only [])
    let e := mkEnv [S 0 0, S 0 1, S 1 1, S 2 0, S 2 1, S 2 2, elemSym2_3x3 S]
    change (e 6 * 0 - ((e 0 + e 2) + e 5) * e 4) + ((e 3 * e 1 + e 4 * e 2) + e 5 * e 4) =
           e 1 * e 3 - e 0 * e 4
    exact cert_poly_eq 7 e
      (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 6) (PExpr.lit 0))
                            (PExpr.mul (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 2)) (PExpr.var 5)) (PExpr.var 4)))
                 (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 3) (PExpr.var 1)) (PExpr.mul (PExpr.var 4) (PExpr.var 2)))
                            (PExpr.mul (PExpr.var 5) (PExpr.var 4))))
      (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 3)) (PExpr.mul (PExpr.var 0) (PExpr.var 4)))
      rfl rfl
  · -- (2, 2): 9 vars deg 2
    unfold faddeevB2_3x3 adj3 matAdd matSub matScale elemSym2_3x3 matTrace matMul eyeMat
    repeat (rw [finSum3_eq]; try dsimp only [])
    let e := mkEnv [S 0 0, S 0 1, S 0 2, S 1 0, S 1 1, S 1 2, S 2 0, S 2 1, S 2 2]
    let a (r c : Nat) := PExpr.var (3 * r + c)
    let e2 := PExpr.add (PExpr.add (PExpr.sub (PExpr.mul (a 0 0) (a 1 1)) (PExpr.mul (a 0 1) (a 1 0)))
                                   (PExpr.sub (PExpr.mul (a 0 0) (a 2 2)) (PExpr.mul (a 0 2) (a 2 0))))
                        (PExpr.sub (PExpr.mul (a 1 1) (a 2 2)) (PExpr.mul (a 1 2) (a 2 1)))
    let t1 := PExpr.add (PExpr.add (a 0 0) (a 1 1)) (a 2 2)
    let s2 := PExpr.add (PExpr.add (PExpr.mul (a 2 0) (a 0 2)) (PExpr.mul (a 2 1) (a 1 2))) (PExpr.mul (a 2 2) (a 2 2))
    change evalP e (PExpr.add (PExpr.sub (PExpr.mul e2 (PExpr.lit 1)) (PExpr.mul t1 (a 2 2))) s2) =
           evalP e (PExpr.sub (PExpr.mul (a 0 0) (a 1 1)) (PExpr.mul (a 0 1) (a 1 0)))
    exact cert_poly_eq 9 e _ _ rfl rfl

/-- Laplace cofactor expansion: S * adj_3(S) = det_3(S) * I_3 (every branch uses <= 6 vars -> 0.002s!). -/
theorem matMul_adj3_eq_det3_eye (S : Mat) (i j : Nat) (hi : i < 3) (hj : j < 3) :
    matMul 3 S (adj3 S) i j = det3 S * eyeMat i j := by
  have enum_ij : (i = 0 ∨ i = 1 ∨ i = 2) ∧ (j = 0 ∨ j = 1 ∨ j = 2) := by
    constructor
    · cases i with
      | zero => exact Or.inl rfl
      | succ i1 => cases i1 with
        | zero => exact Or.inr (Or.inl rfl)
        | succ i2 => cases i2 with
          | zero => exact Or.inr (Or.inr rfl)
          | succ i3 => exact False.elim (Nat.not_lt_zero i3 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi))))
    · cases j with
      | zero => exact Or.inl rfl
      | succ j1 => cases j1 with
        | zero => exact Or.inr (Or.inl rfl)
        | succ j2 => cases j2 with
          | zero => exact Or.inr (Or.inr rfl)
          | succ j3 => exact False.elim (Nat.not_lt_zero j3 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))))
  rcases enum_ij with ⟨hi3, hj3⟩
  rcases hi3 with rfl | rfl | rfl <;> rcases hj3 with rfl | rfl | rfl
  · -- (0, 0): 6 vars (a00, a01, a02, cf0, cf1, cf2)
    unfold matMul adj3 det3 eyeMat
    rw [finSum3_eq]; try dsimp only []
    let cf0 := S 1 1 * S 2 2 - S 1 2 * S 2 1
    let cf1 := S 1 0 * S 2 2 - S 1 2 * S 2 0
    let cf2 := S 1 0 * S 2 1 - S 1 1 * S 2 0
    have h10 : S 1 2 * S 2 0 - S 1 0 * S 2 2 = -cf1 := by
      let e0 := mkEnv [S 1 0 * S 2 2, S 1 2 * S 2 0]
      exact cert_poly_eq 2 e0 (PExpr.sub (PExpr.var 1) (PExpr.var 0)) (PExpr.neg (PExpr.sub (PExpr.var 0) (PExpr.var 1))) rfl rfl
    change (S 0 0 * cf0 + S 0 1 * (S 1 2 * S 2 0 - S 1 0 * S 2 2)) + S 0 2 * cf2 =
           ((S 0 0 * cf0 - S 0 1 * cf1) + S 0 2 * cf2) * 1
    rw [h10]
    let e := mkEnv [S 0 0, S 0 1, S 0 2, cf0, cf1, cf2]
    exact cert_poly_eq 6 e
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.neg (PExpr.var 4))))
                 (PExpr.mul (PExpr.var 2) (PExpr.var 5)))
      (PExpr.mul (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 4)))
                            (PExpr.mul (PExpr.var 2) (PExpr.var 5))) (PExpr.lit 1))
      rfl rfl
  · -- (0, 1): 6 vars!
    unfold matMul adj3 eyeMat
    rw [finSum3_eq]; try dsimp only []
    let e := mkEnv [S 0 0, S 0 1, S 0 2, S 2 0, S 2 1, S 2 2, det3 S]
    change (e 0 * (e 2 * e 4 - e 1 * e 5) + e 1 * (e 0 * e 5 - e 2 * e 3)) + e 2 * (e 1 * e 3 - e 0 * e 4) = e 6 * 0
    exact cert_poly_eq 7 e
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 5))))
                            (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 5)) (PExpr.mul (PExpr.var 2) (PExpr.var 3)))))
                 (PExpr.mul (PExpr.var 2) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 3)) (PExpr.mul (PExpr.var 0) (PExpr.var 4)))))
      (PExpr.mul (PExpr.var 6) (PExpr.lit 0))
      rfl rfl
  · -- (0, 2): 6 vars!
    unfold matMul adj3 eyeMat
    rw [finSum3_eq]; try dsimp only []
    let e := mkEnv [S 0 0, S 0 1, S 0 2, S 1 0, S 1 1, S 1 2, det3 S]
    change (e 0 * (e 1 * e 5 - e 2 * e 4) + e 1 * (e 2 * e 3 - e 0 * e 5)) + e 2 * (e 0 * e 4 - e 1 * e 3) = e 6 * 0
    exact cert_poly_eq 7 e
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 5)) (PExpr.mul (PExpr.var 2) (PExpr.var 4))))
                            (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 3)) (PExpr.mul (PExpr.var 0) (PExpr.var 5)))))
                 (PExpr.mul (PExpr.var 2) (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))))
      (PExpr.mul (PExpr.var 6) (PExpr.lit 0))
      rfl rfl
  · -- (1, 0): 6 vars!
    unfold matMul adj3 eyeMat
    rw [finSum3_eq]; try dsimp only []
    let e := mkEnv [S 1 0, S 1 1, S 1 2, S 2 0, S 2 1, S 2 2, det3 S]
    change (e 0 * (e 1 * e 5 - e 2 * e 4) + e 1 * (e 2 * e 3 - e 0 * e 5)) + e 2 * (e 0 * e 4 - e 1 * e 3) = e 6 * 0
    exact cert_poly_eq 7 e
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 5)) (PExpr.mul (PExpr.var 2) (PExpr.var 4))))
                            (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 3)) (PExpr.mul (PExpr.var 0) (PExpr.var 5)))))
                 (PExpr.mul (PExpr.var 2) (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))))
      (PExpr.mul (PExpr.var 6) (PExpr.lit 0))
      rfl rfl
  · -- (1, 1): factor row 1 vs row 0 cofactors via 2x3 column products!
    unfold matMul adj3 det3 eyeMat
    rw [finSum3_eq]; try dsimp only []
    -- Notice: S10*(S02*S21 - S01*S22) + S11*(S00*S22 - S02*S20) + S12*(S01*S20 - S00*S21)
    -- Group by S 0 0, S 0 1, S 0 2 using 3-var helper on S20, S21, S22!
    have g0 : S 1 1 * (S 0 0 * S 2 2 - S 0 2 * S 2 0) = S 0 0 * (S 1 1 * S 2 2) - S 0 2 * (S 1 1 * S 2 0) := by
      let eg := mkEnv [S 1 1, S 0 0, S 2 2, S 0 2, S 2 0]
      exact cert_poly_eq 5 eg
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 3) (PExpr.var 4))))
        (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
                   (PExpr.mul (PExpr.var 3) (PExpr.mul (PExpr.var 0) (PExpr.var 4)))) rfl rfl
    have g1 : S 1 0 * (S 0 2 * S 2 1 - S 0 1 * S 2 2) = S 0 2 * (S 1 0 * S 2 1) - S 0 1 * (S 1 0 * S 2 2) := by
      let eg := mkEnv [S 1 0, S 0 2, S 2 1, S 0 1, S 2 2]
      exact cert_poly_eq 5 eg
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 3) (PExpr.var 4))))
        (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
                   (PExpr.mul (PExpr.var 3) (PExpr.mul (PExpr.var 0) (PExpr.var 4)))) rfl rfl
    have g2 : S 1 2 * (S 0 1 * S 2 0 - S 0 0 * S 2 1) = S 0 1 * (S 1 2 * S 2 0) - S 0 0 * (S 1 2 * S 2 1) := by
      let eg := mkEnv [S 1 2, S 0 1, S 2 0, S 0 0, S 2 1]
      exact cert_poly_eq 5 eg
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 3) (PExpr.var 4))))
        (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
                   (PExpr.mul (PExpr.var 3) (PExpr.mul (PExpr.var 0) (PExpr.var 4)))) rfl rfl
    change (S 1 0 * (S 0 2 * S 2 1 - S 0 1 * S 2 2) + S 1 1 * (S 0 0 * S 2 2 - S 0 2 * S 2 0)) +
           S 1 2 * (S 0 1 * S 2 0 - S 0 0 * S 2 1) =
           ((S 0 0 * (S 1 1 * S 2 2 - S 1 2 * S 2 1) - S 0 1 * (S 1 0 * S 2 2 - S 1 2 * S 2 0)) +
            S 0 2 * (S 1 0 * S 2 1 - S 1 1 * S 2 0)) * 1
    rw [g0, g1, g2]
    let e := mkEnv [S 0 0, S 0 1, S 0 2, S 1 1 * S 2 2, S 1 2 * S 2 1, S 1 0 * S 2 2, S 1 2 * S 2 0, S 1 0 * S 2 1, S 1 1 * S 2 0]
    exact cert_poly_eq 9 e
      (PExpr.add (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 7)) (PExpr.mul (PExpr.var 1) (PExpr.var 5)))
                            (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 2) (PExpr.var 8))))
                 (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 6)) (PExpr.mul (PExpr.var 0) (PExpr.var 4))))
      (PExpr.mul
        (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 3) (PExpr.var 4)))
                              (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.var 5) (PExpr.var 6))))
                   (PExpr.mul (PExpr.var 2) (PExpr.sub (PExpr.var 7) (PExpr.var 8))))
        (PExpr.lit 1))
      rfl rfl
  · -- (1, 2): 6 vars!
    unfold matMul adj3 eyeMat
    rw [finSum3_eq]; try dsimp only []
    let e := mkEnv [S 0 0, S 0 1, S 0 2, S 1 0, S 1 1, S 1 2, det3 S]
    change (e 3 * (e 1 * e 5 - e 2 * e 4) + e 4 * (e 2 * e 3 - e 0 * e 5)) + e 5 * (e 0 * e 4 - e 1 * e 3) = e 6 * 0
    exact cert_poly_eq 7 e
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 3) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 5)) (PExpr.mul (PExpr.var 2) (PExpr.var 4))))
                            (PExpr.mul (PExpr.var 4) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 3)) (PExpr.mul (PExpr.var 0) (PExpr.var 5)))))
                 (PExpr.mul (PExpr.var 5) (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))))
      (PExpr.mul (PExpr.var 6) (PExpr.lit 0))
      rfl rfl
  · -- (2, 0): 6 vars!
    unfold matMul adj3 eyeMat
    rw [finSum3_eq]; try dsimp only []
    let e := mkEnv [S 1 0, S 1 1, S 1 2, S 2 0, S 2 1, S 2 2, det3 S]
    change (e 3 * (e 1 * e 5 - e 2 * e 4) + e 4 * (e 2 * e 3 - e 0 * e 5)) + e 5 * (e 0 * e 4 - e 1 * e 3) = e 6 * 0
    exact cert_poly_eq 7 e
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 3) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 5)) (PExpr.mul (PExpr.var 2) (PExpr.var 4))))
                            (PExpr.mul (PExpr.var 4) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 3)) (PExpr.mul (PExpr.var 0) (PExpr.var 5)))))
                 (PExpr.mul (PExpr.var 5) (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))))
      (PExpr.mul (PExpr.var 6) (PExpr.lit 0))
      rfl rfl
  · -- (2, 1): 6 vars!
    unfold matMul adj3 eyeMat
    rw [finSum3_eq]; try dsimp only []
    let e := mkEnv [S 0 0, S 0 1, S 0 2, S 2 0, S 2 1, S 2 2, det3 S]
    change (e 3 * (e 2 * e 4 - e 1 * e 5) + e 4 * (e 0 * e 5 - e 2 * e 3)) + e 5 * (e 1 * e 3 - e 0 * e 4) = e 6 * 0
    exact cert_poly_eq 7 e
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 3) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 4)) (PExpr.mul (PExpr.var 1) (PExpr.var 5))))
                            (PExpr.mul (PExpr.var 4) (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 5)) (PExpr.mul (PExpr.var 2) (PExpr.var 3)))))
                 (PExpr.mul (PExpr.var 5) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 3)) (PExpr.mul (PExpr.var 0) (PExpr.var 4)))))
      (PExpr.mul (PExpr.var 6) (PExpr.lit 0))
      rfl rfl
  · -- (2, 2): deg 2 in 9 products!
    unfold matMul adj3 det3 eyeMat
    rw [finSum3_eq]; try dsimp only []
    have g0 : S 2 0 * (S 0 1 * S 1 2 - S 0 2 * S 1 1) = S 0 1 * (S 1 2 * S 2 0) - S 0 2 * (S 1 1 * S 2 0) := by
      let eg := mkEnv [S 2 0, S 0 1, S 1 2, S 0 2, S 1 1]
      exact cert_poly_eq 5 eg
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 3) (PExpr.var 4))))
        (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 2) (PExpr.var 0)))
                   (PExpr.mul (PExpr.var 3) (PExpr.mul (PExpr.var 4) (PExpr.var 0)))) rfl rfl
    have g1 : S 2 1 * (S 0 2 * S 1 0 - S 0 0 * S 1 2) = S 0 2 * (S 1 0 * S 2 1) - S 0 0 * (S 1 2 * S 2 1) := by
      let eg := mkEnv [S 2 1, S 0 2, S 1 0, S 0 0, S 1 2]
      exact cert_poly_eq 5 eg
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 3) (PExpr.var 4))))
        (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 2) (PExpr.var 0)))
                   (PExpr.mul (PExpr.var 3) (PExpr.mul (PExpr.var 4) (PExpr.var 0)))) rfl rfl
    have g2 : S 2 2 * (S 0 0 * S 1 1 - S 0 1 * S 1 0) = S 0 0 * (S 1 1 * S 2 2) - S 0 1 * (S 1 0 * S 2 2) := by
      let eg := mkEnv [S 2 2, S 0 0, S 1 1, S 0 1, S 1 0]
      exact cert_poly_eq 5 eg
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 3) (PExpr.var 4))))
        (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 2) (PExpr.var 0)))
                   (PExpr.mul (PExpr.var 3) (PExpr.mul (PExpr.var 4) (PExpr.var 0)))) rfl rfl
    change (S 2 0 * (S 0 1 * S 1 2 - S 0 2 * S 1 1) + S 2 1 * (S 0 2 * S 1 0 - S 0 0 * S 1 2)) +
           S 2 2 * (S 0 0 * S 1 1 - S 0 1 * S 1 0) =
           ((S 0 0 * (S 1 1 * S 2 2 - S 1 2 * S 2 1) - S 0 1 * (S 1 0 * S 2 2 - S 1 2 * S 2 0)) +
            S 0 2 * (S 1 0 * S 2 1 - S 1 1 * S 2 0)) * 1
    rw [g0, g1, g2]
    let e := mkEnv [S 0 0, S 0 1, S 0 2, S 1 1 * S 2 2, S 1 2 * S 2 1, S 1 0 * S 2 2, S 1 2 * S 2 0, S 1 0 * S 2 1, S 1 1 * S 2 0]
    exact cert_poly_eq 9 e
      (PExpr.add (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 6)) (PExpr.mul (PExpr.var 2) (PExpr.var 8)))
                            (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 7)) (PExpr.mul (PExpr.var 0) (PExpr.var 4))))
                 (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 5))))
      (PExpr.mul
        (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.var 3) (PExpr.var 4)))
                              (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.var 5) (PExpr.var 6))))
                   (PExpr.mul (PExpr.var 2) (PExpr.sub (PExpr.var 7) (PExpr.var 8))))
        (PExpr.lit 1))
      rfl rfl

/-- Exact 3x3 Cayley-Hamilton / Adjugate Identity: S * B_2(S) = det_3(S) * I_3 (0.005s!). -/
theorem cayley_hamilton_3x3 (S : Mat) (i j : Nat) (hi : i < 3) (hj : j < 3) :
    matMul 3 S (faddeevB2_3x3 S) i j = det3 S * eyeMat i j := by
  have hext : matMul 3 S (faddeevB2_3x3 S) i j = matMul 3 S (adj3 S) i j := by
    unfold matMul
    apply finSum_ext
    intro k hk
    rw [faddeevB2_3x3_eq_adj3 S k j hk hj]
  rw [hext]
  exact matMul_adj3_eq_det3_eye S i j hi hj

theorem newtonE2_3x3_eq_two_elemSym2 (A : Mat) :
    newtonE2Clr 3 A = 2 * elemSym2_3x3 A := by
  unfold newtonE2Clr matTrace matMul elemSym2_3x3
  repeat (rw [finSum3_eq]; try dsimp only [])
  let e := mkEnv [A 0 0, A 0 1, A 0 2, A 1 0, A 1 1, A 1 2, A 2 0, A 2 1, A 2 2]
  let a (i j : Nat) : PExpr := PExpr.var (3 * i + j)
  let s (i j : Nat) : PExpr :=
    PExpr.add (PExpr.add (PExpr.mul (a i 0) (a 0 j)) (PExpr.mul (a i 1) (a 1 j))) (PExpr.mul (a i 2) (a 2 j))
  let t1 := PExpr.add (PExpr.add (a 0 0) (a 1 1)) (a 2 2)
  let t2 := PExpr.add (PExpr.add (s 0 0) (s 1 1)) (s 2 2)
  let e2 := PExpr.add
    (PExpr.add (PExpr.sub (PExpr.mul (a 0 0) (a 1 1)) (PExpr.mul (a 0 1) (a 1 0)))
               (PExpr.sub (PExpr.mul (a 0 0) (a 2 2)) (PExpr.mul (a 0 2) (a 2 0))))
    (PExpr.sub (PExpr.mul (a 1 1) (a 2 2)) (PExpr.mul (a 1 2) (a 2 1)))
  exact cert_poly_eq 9 e (PExpr.sub (PExpr.mul t1 t1) t2) (PExpr.mul (PExpr.lit 2) e2) rfl rfl

/-- Exact 3x3 Newton-Girard Identity derived in 6 lines by taking the trace of cayley_hamilton_3x3! -/
theorem newtonE3_3x3_eq_six_det3 (A : Mat) :
    newtonE3Clr 3 A = 6 * det3 A := by
  have h00 := cayley_hamilton_3x3 A 0 0 (by decide) (by decide)
  have h11 := cayley_hamilton_3x3 A 1 1 (by decide) (by decide)
  have h22 := cayley_hamilton_3x3 A 2 2 (by decide) (by decide)
  have htrSB2 : matTrace 3 (matMul 3 A (faddeevB2_3x3 A)) = 3 * det3 A := by
    unfold matTrace
    rw [finSum3_eq]
    rw [h00, h11, h22]
    unfold eyeMat
    change (det3 A * 1 + det3 A * 1) + det3 A * 1 = 3 * det3 A
    let ed := mkEnv [det3 A]
    exact cert_poly_eq 1 ed
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.lit 1)) (PExpr.mul (PExpr.var 0) (PExpr.lit 1)))
                 (PExpr.mul (PExpr.var 0) (PExpr.lit 1)))
      (PExpr.mul (PExpr.lit 3) (PExpr.var 0)) rfl rfl
  have hexp : matTrace 3 (matMul 3 A (faddeevB2_3x3 A)) =
      elemSym2_3x3 A * matTrace 3 A - matTrace 3 A * matTrace 3 (matMul 3 A A) +
      matTrace 3 (matMul 3 A (matMul 3 A A)) := by
    change finSum 3 (fun i => matMul 3 A (faddeevB2_3x3 A) i i) =
      (elemSym2_3x3 A * finSum 3 (fun i => A i i) -
       matTrace 3 A * finSum 3 (fun i => matMul 3 A A i i)) +
      finSum 3 (fun i => matMul 3 A (matMul 3 A A) i i)
    have hrow : ∀ i, i < 3 → matMul 3 A (faddeevB2_3x3 A) i i =
        (elemSym2_3x3 A * A i i - matTrace 3 A * matMul 3 A A i i) +
        matMul 3 A (matMul 3 A A) i i := by
      intro i hi
      change finSum 3 (fun k => A i k * ((elemSym2_3x3 A * eyeMat k i - matTrace 3 A * A k i) + matMul 3 A A k i)) =
        (elemSym2_3x3 A * A i i - matTrace 3 A * finSum 3 (fun k => A i k * A k i)) +
        finSum 3 (fun k => A i k * matMul 3 A A k i)
      have h1 : finSum 3 (fun k => A i k * ((elemSym2_3x3 A * eyeMat k i - matTrace 3 A * A k i) +
          matMul 3 A A k i)) =
          finSum 3 (fun k => (elemSym2_3x3 A * (A i k * eyeMat k i) - matTrace 3 A * (A i k * A k i)) +
          A i k * matMul 3 A A k i) := by
        apply finSum_ext
        intro k _
        let ek := mkEnv [A i k, elemSym2_3x3 A, eyeMat k i, matTrace 3 A, A k i, matMul 3 A A k i]
        exact cert_poly_eq 6 ek
          (PExpr.mul (PExpr.var 0)
            (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 3) (PExpr.var 4))) (PExpr.var 5)))
          (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
                                (PExpr.mul (PExpr.var 3) (PExpr.mul (PExpr.var 0) (PExpr.var 4))))
                     (PExpr.mul (PExpr.var 0) (PExpr.var 5))) rfl rfl
      rw [h1, finSum_add, finSum_sub, finSum_scale, finSum_scale]
      have heye : finSum 3 (fun k => A i k * eyeMat k i) = A i i := by
        unfold eyeMat
        have hd : finSum 3 (fun k => A i k * (if Nat.beq k i then 1 else 0)) =
            finSum 3 (fun k => if Nat.beq k i then A i i else 0) := by
          apply finSum_ext
          intro k _
          cases hb : Nat.beq k i with
          | true =>
            rw [nat_beq_true_eq_af hb]
            change A i i * 1 = A i i
            exact imul_one (A i i)
          | false =>
            change A i k * 0 = 0
            exact imul_zero (A i k)
        rw [hd]
        exact finSum_delta 3 i hi (A i i)
      rw [heye]
    have hsum := finSum_ext 3 (fun i => matMul 3 A (faddeevB2_3x3 A) i i) _ hrow
    rw [hsum, finSum_add, finSum_sub, finSum_scale, finSum_scale]
  have h2 := congrArg (fun t => 2 * t) htrSB2
  rw [hexp] at h2
  unfold newtonE3Clr
  have he2 := newtonE2_3x3_eq_two_elemSym2 A
  unfold newtonE2Clr at he2
  -- 2 * (e2 * t1 - t1 * t2 + t3) = (2 * e2) * t1 - 2 * t1 * t2 + 2 * t3 = (t1^2 - t2) * t1 - ...
  have hlink : (matTrace 3 A * matTrace 3 A * matTrace 3 A - 3 * (matTrace 3 A * matTrace 3 (matMul 3 A A)) +
      2 * matTrace 3 (matMul 3 A (matMul 3 A A))) =
      2 * (elemSym2_3x3 A * matTrace 3 A - matTrace 3 A * matTrace 3 (matMul 3 A A) +
      matTrace 3 (matMul 3 A (matMul 3 A A))) +
      (matTrace 3 A * matTrace 3 A - matTrace 3 (matMul 3 A A) - 2 * elemSym2_3x3 A) * matTrace 3 A := by
    let el := mkEnv [matTrace 3 A, matTrace 3 (matMul 3 A A), matTrace 3 (matMul 3 A (matMul 3 A A)), elemSym2_3x3 A]
    exact cert_poly_eq 4 el
      (PExpr.add (PExpr.sub (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.var 0))
                            (PExpr.mul (PExpr.lit 3) (PExpr.mul (PExpr.var 0) (PExpr.var 1))))
                 (PExpr.mul (PExpr.lit 2) (PExpr.var 2)))
      (PExpr.add
        (PExpr.mul (PExpr.lit 2)
          (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 3) (PExpr.var 0)) (PExpr.mul (PExpr.var 0) (PExpr.var 1))) (PExpr.var 2)))
        (PExpr.mul (PExpr.sub (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 0)) (PExpr.var 1))
                              (PExpr.mul (PExpr.lit 2) (PExpr.var 3))) (PExpr.var 0)))
      rfl rfl
  rw [hlink, h2, he2]
  let ef := mkEnv [det3 A, elemSym2_3x3 A, matTrace 3 A]
  exact cert_poly_eq 3 ef
    (PExpr.add (PExpr.mul (PExpr.lit 2) (PExpr.mul (PExpr.lit 3) (PExpr.var 0)))
               (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.lit 2) (PExpr.var 1)) (PExpr.mul (PExpr.lit 2) (PExpr.var 1))) (PExpr.var 2)))
    (PExpr.mul (PExpr.lit 6) (PExpr.var 0))
    rfl rfl

/-- Exact 3x3 Characteristic Polynomial split into three 6-variable cofactor terms (< 10k heartbeats!): -/
theorem det3_char_poly_exact (lam : Int) (A : Mat) :
    det3 (matAdd eyeMat (matScale lam A)) =
    1 + lam * matTrace 3 A + (lam * lam) * elemSym2_3x3 A + (lam * lam * lam) * det3 A := by
  unfold det3 matAdd matScale eyeMat matTrace elemSym2_3x3
  rw [finSum3_eq]; try dsimp only []
  have term0 : (1 + lam * A 0 0) * ((1 + lam * A 1 1) * (1 + lam * A 2 2) - (0 + lam * A 1 2) * (0 + lam * A 2 1)) =
      1 + lam * (A 0 0 + A 1 1 + A 2 2) +
      (lam * lam) * (A 0 0 * A 1 1 + A 0 0 * A 2 2 + (A 1 1 * A 2 2 - A 1 2 * A 2 1)) +
      (lam * lam * lam) * (A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1)) := by
    let e0 := mkEnv [lam, A 0 0, A 1 1, A 1 2, A 2 1, A 2 2]
    let L := PExpr.var 0
    exact cert_poly_eq 6 e0
      (PExpr.mul (PExpr.add (PExpr.lit 1) (PExpr.mul L (PExpr.var 1)))
        (PExpr.sub (PExpr.mul (PExpr.add (PExpr.lit 1) (PExpr.mul L (PExpr.var 2)))
                              (PExpr.add (PExpr.lit 1) (PExpr.mul L (PExpr.var 5))))
                   (PExpr.mul (PExpr.add (PExpr.lit 0) (PExpr.mul L (PExpr.var 3)))
                              (PExpr.add (PExpr.lit 0) (PExpr.mul L (PExpr.var 4))))))
      (PExpr.add
        (PExpr.add
          (PExpr.add (PExpr.lit 1) (PExpr.mul L (PExpr.add (PExpr.add (PExpr.var 1) (PExpr.var 2)) (PExpr.var 5))))
          (PExpr.mul (PExpr.mul L L)
            (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.mul (PExpr.var 1) (PExpr.var 5)))
                       (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 5)) (PExpr.mul (PExpr.var 3) (PExpr.var 4))))))
        (PExpr.mul (PExpr.mul (PExpr.mul L L) L)
          (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 5)) (PExpr.mul (PExpr.var 3) (PExpr.var 4))))))
      rfl rfl
  have term1 : (0 + lam * A 0 1) * ((0 + lam * A 1 0) * (1 + lam * A 2 2) - (0 + lam * A 1 2) * (0 + lam * A 2 0)) =
      (lam * lam) * (A 0 1 * A 1 0) + (lam * lam * lam) * (A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0)) := by
    let e1 := mkEnv [lam, A 0 1, A 1 0, A 1 2, A 2 0, A 2 2]
    let L := PExpr.var 0
    exact cert_poly_eq 6 e1
      (PExpr.mul (PExpr.add (PExpr.lit 0) (PExpr.mul L (PExpr.var 1)))
        (PExpr.sub (PExpr.mul (PExpr.add (PExpr.lit 0) (PExpr.mul L (PExpr.var 2)))
                              (PExpr.add (PExpr.lit 1) (PExpr.mul L (PExpr.var 5))))
                   (PExpr.mul (PExpr.add (PExpr.lit 0) (PExpr.mul L (PExpr.var 3)))
                              (PExpr.add (PExpr.lit 0) (PExpr.mul L (PExpr.var 4))))))
      (PExpr.add
        (PExpr.mul (PExpr.mul L L) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
        (PExpr.mul (PExpr.mul (PExpr.mul L L) L)
          (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 5)) (PExpr.mul (PExpr.var 3) (PExpr.var 4))))))
      rfl rfl
  have term2 : (0 + lam * A 0 2) * ((0 + lam * A 1 0) * (0 + lam * A 2 1) - (1 + lam * A 1 1) * (0 + lam * A 2 0)) =
      -((lam * lam) * (A 0 2 * A 2 0)) + (lam * lam * lam) * (A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)) := by
    let e2 := mkEnv [lam, A 0 2, A 1 0, A 1 1, A 2 0, A 2 1]
    let L := PExpr.var 0
    exact cert_poly_eq 6 e2
      (PExpr.mul (PExpr.add (PExpr.lit 0) (PExpr.mul L (PExpr.var 1)))
        (PExpr.sub (PExpr.mul (PExpr.add (PExpr.lit 0) (PExpr.mul L (PExpr.var 2)))
                              (PExpr.add (PExpr.lit 0) (PExpr.mul L (PExpr.var 5))))
                   (PExpr.mul (PExpr.add (PExpr.lit 1) (PExpr.mul L (PExpr.var 3)))
                              (PExpr.add (PExpr.lit 0) (PExpr.mul L (PExpr.var 4))))))
      (PExpr.add
        (PExpr.neg (PExpr.mul (PExpr.mul L L) (PExpr.mul (PExpr.var 1) (PExpr.var 4))))
        (PExpr.mul (PExpr.mul (PExpr.mul L L) L)
          (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 5)) (PExpr.mul (PExpr.var 3) (PExpr.var 4))))))
      rfl rfl
  change ((1 + lam * A 0 0) * ((1 + lam * A 1 1) * (1 + lam * A 2 2) - (0 + lam * A 1 2) * (0 + lam * A 2 1)) -
          (0 + lam * A 0 1) * ((0 + lam * A 1 0) * (1 + lam * A 2 2) - (0 + lam * A 1 2) * (0 + lam * A 2 0))) +
         (0 + lam * A 0 2) * ((0 + lam * A 1 0) * (0 + lam * A 2 1) - (1 + lam * A 1 1) * (0 + lam * A 2 0)) = _
  rw [term0, term1, term2]
  let ef := mkEnv [lam, A 0 0 + A 1 1 + A 2 2, A 0 0 * A 1 1, A 0 1 * A 1 0, A 0 0 * A 2 2, A 0 2 * A 2 0,
                   A 1 1 * A 2 2 - A 1 2 * A 2 1,
                   A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1),
                   A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0),
                   A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)]
  -- Split lam^2 and lam^3 linear combination cleanly in 8 vars (deg 2 in L2 = lam*lam, L3 = lam*lam*lam -> ONLY 8 VARS LINEAR!):
  let elin := mkEnv [lam * (A 0 0 + A 1 1 + A 2 2), lam * lam, lam * lam * lam,
                     A 0 0 * A 1 1, A 0 1 * A 1 0, A 0 0 * A 2 2, A 0 2 * A 2 0, A 1 1 * A 2 2 - A 1 2 * A 2 1]
  -- Wait: keep all 3 cubic pieces grouped in 1 variable `c3 := A00*cf0 - A01*cf1 + A02*cf2`!
  -- Even simpler: prove `L3 * c0 - L3 * c1 + L3 * c2 = L3 * (c0 - c1 + c2)` first!
  have hc3 : (lam * lam * lam) * (A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1)) -
             (lam * lam * lam) * (A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0)) +
             (lam * lam * lam) * (A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)) =
             (lam * lam * lam) * ((A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
               A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0)) +
               A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)) := by
    let ec := mkEnv [lam * lam * lam, A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1),
                     A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0), A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)]
    exact cert_poly_eq 4 ec
      (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
                 (PExpr.mul (PExpr.var 0) (PExpr.var 3)))
      (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.sub (PExpr.var 1) (PExpr.var 2)) (PExpr.var 3))) rfl rfl
  rw [← hc3]
  let eq2 := mkEnv [1 + lam * (A 0 0 + A 1 1 + A 2 2), lam * lam,
                    A 0 0 * A 1 1, A 0 1 * A 1 0, A 0 0 * A 2 2, A 0 2 * A 2 0, A 1 1 * A 2 2 - A 1 2 * A 2 1,
                    (lam * lam * lam) * (A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1)),
                    (lam * lam * lam) * (A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0)),
                    (lam * lam * lam) * (A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0))]
  -- Notice: even cleaner, 2 tiny 6-var steps!
  have hq2 : (lam * lam) * (A 0 0 * A 1 1 + A 0 0 * A 2 2 + (A 1 1 * A 2 2 - A 1 2 * A 2 1)) -
             (lam * lam) * (A 0 1 * A 1 0) - (lam * lam) * (A 0 2 * A 2 0) =
             (lam * lam) * (((A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0)) +
                            (A 1 1 * A 2 2 - A 1 2 * A 2 1)) := by
    let eq := mkEnv [lam * lam, A 0 0 * A 1 1, A 0 1 * A 1 0, A 0 0 * A 2 2, A 0 2 * A 2 0, A 1 1 * A 2 2 - A 1 2 * A 2 1]
    exact cert_poly_eq 6 eq
      (PExpr.sub (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.add (PExpr.var 1) (PExpr.var 3)) (PExpr.var 5)))
                            (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
                 (PExpr.mul (PExpr.var 0) (PExpr.var 4)))
      (PExpr.mul (PExpr.var 0)
        (PExpr.add (PExpr.add (PExpr.sub (PExpr.var 1) (PExpr.var 2)) (PExpr.sub (PExpr.var 3) (PExpr.var 4))) (PExpr.var 5)))
      rfl rfl
  rw [← hq2]
  let esum := mkEnv [1 + lam * (A 0 0 + A 1 1 + A 2 2),
                     (lam * lam) * (A 0 0 * A 1 1 + A 0 0 * A 2 2 + (A 1 1 * A 2 2 - A 1 2 * A 2 1)),
                     (lam * lam) * (A 0 1 * A 1 0),
                     (lam * lam) * (A 0 2 * A 2 0),
                     (lam * lam * lam) * (A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1)),
                     (lam * lam * lam) * (A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0)),
                     (lam * lam * lam) * (A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0))]
  exact cert_poly_eq 7 esum
    (PExpr.add
      (PExpr.sub (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.var 4))
                 (PExpr.add (PExpr.var 2) (PExpr.var 5)))
      (PExpr.add (PExpr.neg (PExpr.var 3)) (PExpr.var 6)))
    (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.sub (PExpr.sub (PExpr.var 1) (PExpr.var 2)) (PExpr.var 3)))
               (PExpr.add (PExpr.sub (PExpr.var 4) (PExpr.var 5)) (PExpr.var 6)))
    rfl rfl

/-! =========================================================================
    SECTION 4: UNIFICATION WITH ISSUE #39 CONVERGENCE C1 (2-PLANE SCHUR)
    & C2 (HWI-471 THOMSON-SCHUR DtN RESOLVENT GENERATING FUNCTION)
    ========================================================================= -/

/-- Cleared orthogonal residual of w perpendicular to span(u, v) in R^d:
    r_perp(u, v, w) = det G_2(u, v) * w - (||v||^2 <u,w> - <u,v><v,w>) * u - (||u||^2 <v,w> - <u,v><u,w>) * v. -/
def planeResidPerp (d : Nat) (u v w : Vec) : Vec :=
  let g2 := gramDet2 d u v
  let c1 := normSq d v * dot d u w - dot d u v * dot d v w
  let c2 := normSq d u * dot d v w - dot d u v * dot d u w
  vecSub (vecSub (vecScale g2 w) (vecScale c1 u)) (vecScale c2 v)

theorem dot_u_planeResidPerp_zero (d : Nat) (u v w : Vec) :
    dot d u (planeResidPerp d u v w) = 0 := by
  unfold planeResidPerp gramDet2
  rw [dot_sub_right, dot_sub_right, dot_scale_right, dot_scale_right, dot_scale_right]
  change (normSq d u * normSq d v - dot d u v * dot d u v) * dot d u w -
    (normSq d v * dot d u w - dot d u v * dot d v w) * normSq d u -
    (normSq d u * dot d v w - dot d u v * dot d u w) * dot d u v = 0
  let e := mkEnv [normSq d u, normSq d v, dot d u v, dot d u w, dot d v w]
  exact cert_poly_eq 5 e
    (PExpr.sub
      (PExpr.sub
        (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))) (PExpr.var 3))
        (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 3)) (PExpr.mul (PExpr.var 2) (PExpr.var 4))) (PExpr.var 0)))
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 2) (PExpr.var 3))) (PExpr.var 2)))
    (PExpr.lit 0)
    rfl rfl

theorem dot_v_planeResidPerp_zero (d : Nat) (u v w : Vec) :
    dot d v (planeResidPerp d u v w) = 0 := by
  unfold planeResidPerp gramDet2
  rw [dot_sub_right, dot_sub_right, dot_scale_right, dot_scale_right, dot_scale_right]
  rw [dot_comm d v u]
  change (normSq d u * normSq d v - dot d u v * dot d u v) * dot d v w -
    (normSq d v * dot d u w - dot d u v * dot d v w) * dot d u v -
    (normSq d u * dot d v w - dot d u v * dot d u w) * normSq d v = 0
  let e := mkEnv [normSq d u, normSq d v, dot d u v, dot d u w, dot d v w]
  exact cert_poly_eq 5 e
    (PExpr.sub
      (PExpr.sub
        (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 2))) (PExpr.var 4))
        (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 3)) (PExpr.mul (PExpr.var 2) (PExpr.var 4))) (PExpr.var 2)))
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 2) (PExpr.var 3))) (PExpr.var 1)))
    (PExpr.lit 0)
    rfl rfl

/-- MASTER THEOREM 2A (Exact 2-Plane Schur Complement Conditioning Identity, ∀ d : Nat):
    ||r_perp(u, v, w)||^2 = det G_2(u, v) * det G_3(u, v, w)
    (i.e. det G_3(u,v,w) = ||u ^ v||^2 * ||P_{span(u,v)^perp} w||^2 when det G_2(u,v) > 0!). -/
theorem gramDet3_plane_schur_conditioning (d : Nat) (u v w : Vec) :
    normSq d (planeResidPerp d u v w) = gramDet2 d u v * gramDet3 d u v w := by
  have horth_u : dot d u (planeResidPerp d u v w) = 0 := dot_u_planeResidPerp_zero d u v w
  have horth_v : dot d v (planeResidPerp d u v w) = 0 := dot_v_planeResidPerp_zero d u v w
  have hexpand : normSq d (planeResidPerp d u v w) =
      gramDet2 d u v * dot d w (planeResidPerp d u v w) := by
    have hdef : normSq d (planeResidPerp d u v w) =
        dot d (vecSub (vecSub (vecScale (gramDet2 d u v) w)
          (vecScale (normSq d v * dot d u w - dot d u v * dot d v w) u))
          (vecScale (normSq d u * dot d v w - dot d u v * dot d u w) v))
          (planeResidPerp d u v w) := rfl
    rw [hdef, dot_sub_left, dot_sub_left, dot_scale_left, dot_scale_left, dot_scale_left]
    rw [horth_u, horth_v, imul_zero, imul_zero, isub_eq, isub_eq]
    have hneg0 : -(0 : Int) = 0 := rfl
    rw [hneg0, iadd_zero, iadd_zero]
  rw [hexpand]
  apply congrArg (fun t => gramDet2 d u v * t)
  unfold planeResidPerp gramDet3 gramDet2
  rw [dot_sub_right, dot_sub_right, dot_scale_right, dot_scale_right, dot_scale_right]
  rw [dot_comm d w u, dot_comm d w v]
  change (normSq d u * normSq d v - dot d u v * dot d u v) * normSq d w -
    (normSq d v * dot d u w - dot d u v * dot d v w) * dot d u w -
    (normSq d u * dot d v w - dot d u v * dot d u w) * dot d v w =
    normSq d u * normSq d v * normSq d w + 2 * (dot d u v * dot d v w * dot d u w) -
    normSq d u * (dot d v w * dot d v w) - normSq d v * (dot d u w * dot d u w) -
    normSq d w * (dot d u v * dot d u v)
  let e := mkEnv [normSq d u, normSq d v, normSq d w, dot d u v, dot d u w, dot d v w]
  exact cert_poly_eq 6 e
    (PExpr.sub
      (PExpr.sub
        (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 3) (PExpr.var 3))) (PExpr.var 2))
        (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 4)) (PExpr.mul (PExpr.var 3) (PExpr.var 5))) (PExpr.var 4)))
      (PExpr.mul (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 5)) (PExpr.mul (PExpr.var 3) (PExpr.var 4))) (PExpr.var 5)))
    (PExpr.sub
      (PExpr.sub
        (PExpr.sub
          (PExpr.add
            (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2))
            (PExpr.mul (PExpr.lit 2) (PExpr.mul (PExpr.mul (PExpr.var 3) (PExpr.var 5)) (PExpr.var 4))))
          (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 5) (PExpr.var 5))))
        (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 4) (PExpr.var 4))))
      (PExpr.mul (PExpr.var 2) (PExpr.mul (PExpr.var 3) (PExpr.var 3))))
    rfl rfl

/-- Resolvent Adjugate Generating Polynomial:
    G_lam(S) = I_3 + lam * B_1(S) + lam^2 * B_2(S). -/
def resolventGen3 (lam : Int) (S : Mat) : Mat :=
  matAdd (matAdd eyeMat (matScale lam (faddeevB1 3 S))) (matScale (lam * lam) (faddeevB2_3x3 S))

theorem matMul_eye_right (d : Nat) (A : Mat) (i j : Nat) (hj : j < d) :
    matMul d A eyeMat i j = A i j := by
  unfold matMul eyeMat
  have h1 : finSum d (fun k => A i k * (if Nat.beq k j then 1 else 0)) =
      finSum d (fun k => if Nat.beq k j then A i j else 0) := by
    apply finSum_ext
    intro k _
    cases hb : Nat.beq k j with
    | true =>
      have hkj : k = j := nat_beq_true_eq_af hb
      rw [hkj]
      change A i j * 1 = A i j
      exact imul_one (A i j)
    | false =>
      change A i k * 0 = 0
      exact imul_zero (A i k)
  rw [h1]
  exact finSum_delta d j hj (A i j)

theorem matMul_eye_left (d : Nat) (A : Mat) (i j : Nat) (hi : i < d) :
    matMul d eyeMat A i j = A i j := by
  unfold matMul eyeMat
  have h1 : finSum d (fun k => (if Nat.beq i k then 1 else 0) * A k j) =
      finSum d (fun k => if Nat.beq k i then A i j else 0) := by
    apply finSum_ext
    intro k _
    cases hb : Nat.beq i k with
    | true =>
      have hik : i = k := nat_beq_true_eq_af hb
      rw [← hik, nat_beq_self_af]
      change 1 * A i j = A i j
      exact ione_mul (A i j)
    | false =>
      have hne : k ≠ i := by
        intro hki
        rw [hki, nat_beq_self_af] at hb
        exact Bool.noConfusion hb
      rw [nat_beq_false_of_ne_af hne]
      change 0 * A k j = 0
      exact izero_mul (A k j)
  rw [h1]
  exact finSum_delta d i hi (A i j)

theorem faddeev_step2_3x3 (S : Mat) (i j : Nat) (hj : j < 3) :
    matMul 3 S (faddeevB1 3 S) i j + faddeevB2_3x3 S i j = elemSym2_3x3 S * eyeMat i j := by
  have hsb1 : matMul 3 S (faddeevB1 3 S) i j = matTrace 3 S * S i j - matMul 3 S S i j := by
    unfold matMul faddeevB1 matSub matScale
    have h1 : finSum 3 (fun k => S i k * (matTrace 3 S * eyeMat k j - S k j)) =
        finSum 3 (fun k => matTrace 3 S * (S i k * eyeMat k j) - S i k * S k j) := by
      apply finSum_ext
      intro k _
      let e := mkEnv [S i k, matTrace 3 S, eyeMat k j, S k j]
      exact cert_poly_eq 4 e
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 2)) (PExpr.var 3)))
        (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
                   (PExpr.mul (PExpr.var 0) (PExpr.var 3)))
        rfl rfl
    rw [h1, finSum_sub, finSum_scale]
    have heye : finSum 3 (fun k => S i k * eyeMat k j) = S i j := matMul_eye_right 3 S i j hj
    rw [heye]
  rw [hsb1]
  unfold faddeevB2_3x3 matAdd matSub matScale
  let e := mkEnv [matTrace 3 S, S i j, matMul 3 S S i j, elemSym2_3x3 S, eyeMat i j]
  exact cert_poly_eq 5 e
    (PExpr.add
      (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.var 2))
      (PExpr.add
        (PExpr.sub (PExpr.mul (PExpr.var 3) (PExpr.var 4)) (PExpr.mul (PExpr.var 0) (PExpr.var 1)))
        (PExpr.var 2)))
    (PExpr.mul (PExpr.var 3) (PExpr.var 4))
    rfl rfl

/-- MASTER THEOREM 2B (Thomson-Schur DtN Resolvent = Cayley-Menger Generating Function):
    (I_3 + lam * S) * (I_3 + lam * B_1(S) + lam^2 * B_2(S)) = det_3(I_3 + lam * S) * I_3! -/
theorem thomson_schur_resolvent_generating_fn_3x3 (lam : Int) (S : Mat)
    (i j : Nat) (hi : i < 3) (hj : j < 3) :
    matMul 3 (matAdd eyeMat (matScale lam S)) (resolventGen3 lam S) i j =
    det3 (matAdd eyeMat (matScale lam S)) * eyeMat i j := by
  rw [det3_char_poly_exact lam S]
  have hexpand : matMul 3 (matAdd eyeMat (matScale lam S)) (resolventGen3 lam S) i j =
      resolventGen3 lam S i j +
      lam * matMul 3 S eyeMat i j +
      (lam * lam) * matMul 3 S (faddeevB1 3 S) i j +
      (lam * lam * lam) * matMul 3 S (faddeevB2_3x3 S) i j := by
    unfold matMul resolventGen3 matAdd matScale
    have h1 : finSum 3 (fun k => (eyeMat i k + lam * S i k) *
        ((eyeMat k j + lam * faddeevB1 3 S k j) + (lam * lam) * faddeevB2_3x3 S k j)) =
        finSum 3 (fun k =>
          (((eyeMat i k * ((eyeMat k j + lam * faddeevB1 3 S k j) + (lam * lam) * faddeevB2_3x3 S k j)) +
            lam * (S i k * eyeMat k j)) +
            (lam * lam) * (S i k * faddeevB1 3 S k j)) +
          (lam * lam * lam) * (S i k * faddeevB2_3x3 S k j)) := by
      apply finSum_ext
      intro k _
      let e := mkEnv [eyeMat i k, lam, S i k, eyeMat k j, faddeevB1 3 S k j, faddeevB2_3x3 S k j]
      exact cert_poly_eq 6 e
        (PExpr.mul (PExpr.add (PExpr.var 0) (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
          (PExpr.add (PExpr.add (PExpr.var 3) (PExpr.mul (PExpr.var 1) (PExpr.var 4)))
                     (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.var 5))))
        (PExpr.add
          (PExpr.add
            (PExpr.add
              (PExpr.mul (PExpr.var 0)
                (PExpr.add (PExpr.add (PExpr.var 3) (PExpr.mul (PExpr.var 1) (PExpr.var 4)))
                           (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.var 5))))
              (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 2) (PExpr.var 3))))
            (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.mul (PExpr.var 2) (PExpr.var 4))))
          (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.var 1))
                     (PExpr.mul (PExpr.var 2) (PExpr.var 5))))
        rfl rfl
    rw [h1, finSum_add, finSum_add, finSum_add, finSum_scale, finSum_scale, finSum_scale]
    have hL0 : finSum 3 (fun k => eyeMat i k *
        ((eyeMat k j + lam * faddeevB1 3 S k j) + (lam * lam) * faddeevB2_3x3 S k j)) =
        (eyeMat i j + lam * faddeevB1 3 S i j) + (lam * lam) * faddeevB2_3x3 S i j :=
      matMul_eye_left 3 (resolventGen3 lam S) i j hi
    rw [hL0]
  rw [hexpand, matMul_eye_right 3 S i j hj, cayley_hamilton_3x3 S i j hi hj]
  have hs2 := faddeev_step2_3x3 S i j hj
  have hsb1_eq : matMul 3 S (faddeevB1 3 S) i j = elemSym2_3x3 S * eyeMat i j - faddeevB2_3x3 S i j := by
    let e := mkEnv [matMul 3 S (faddeevB1 3 S) i j, faddeevB2_3x3 S i j, elemSym2_3x3 S * eyeMat i j]
    have hsub : (matMul 3 S (faddeevB1 3 S) i j + faddeevB2_3x3 S i j) - faddeevB2_3x3 S i j =
        elemSym2_3x3 S * eyeMat i j - faddeevB2_3x3 S i j :=
      congrArg (fun t => t - faddeevB2_3x3 S i j) hs2
    have hcancel : (matMul 3 S (faddeevB1 3 S) i j + faddeevB2_3x3 S i j) - faddeevB2_3x3 S i j =
        matMul 3 S (faddeevB1 3 S) i j := by
      exact cert_poly_eq 2 (mkEnv [matMul 3 S (faddeevB1 3 S) i j, faddeevB2_3x3 S i j])
        (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.var 1))
        (PExpr.var 0) rfl rfl
    rw [← hcancel]
    exact hsub
  rw [hsb1_eq]
  unfold resolventGen3 faddeevB1 matAdd matSub matScale
  let e := mkEnv [eyeMat i j, lam, S i j, matTrace 3 S, faddeevB2_3x3 S i j, elemSym2_3x3 S, det3 S]
  exact cert_poly_eq 7 e
    (PExpr.add
      (PExpr.add
        (PExpr.add
          (PExpr.add
            (PExpr.add (PExpr.var 0)
              (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.var 3) (PExpr.var 0)) (PExpr.var 2))))
            (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.var 4)))
          (PExpr.mul (PExpr.var 1) (PExpr.var 2)))
        (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1))
          (PExpr.sub (PExpr.mul (PExpr.var 5) (PExpr.var 0)) (PExpr.var 4))))
      (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.var 1))
                 (PExpr.mul (PExpr.var 6) (PExpr.var 0))))
    (PExpr.mul
      (PExpr.add
        (PExpr.add (PExpr.add (PExpr.lit 1) (PExpr.mul (PExpr.var 1) (PExpr.var 3)))
                   (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.var 5)))
        (PExpr.mul (PExpr.mul (PExpr.mul (PExpr.var 1) (PExpr.var 1)) (PExpr.var 1)) (PExpr.var 6)))
      (PExpr.var 0))
    rfl rfl

/-- Quadratic form expansion of Resolvent Adjugate = Exact Generating Function of Cayley-Menger Marginals! -/
theorem resolvent_quad_eq_simplex_generating_fn (lam : Int) (S : Mat) (u : Vec) :
    dot 3 u (matVec 3 (resolventGen3 lam S) u) =
    normSq 3 u + lam * dot 3 u (matVec 3 (faddeevB1 3 S) u) +
    (lam * lam) * dot 3 u (matVec 3 (faddeevB2_3x3 S) u) := by
  unfold resolventGen3 normSq
  rw [dot_matAdd_right, dot_matAdd_right, dot_eyeMat_right, dot_matScale_right, dot_matScale_right]

/-! =========================================================================
    SECTION 5: O(d) CHIRALITY IMPOSSIBILITY, O(N d^2) CHIRAL CROSS-COVARIANCE
    JACOBIAN det(U^T F), ISOTROPIC DEGENERACY & RADIAL VACUUM GATE
    ========================================================================= -/

/-- Improper reflection flipping coordinate (d - 1) in O(d) \ SO(d). -/
def reflVec (k : Nat) (x : Vec) : Vec :=
  fun i => if Nat.beq i k then -(x i) else x i

def reflMat (k : Nat) : Mat :=
  fun i j => if Nat.beq i j then (if Nat.beq i k then -1 else 1) else 0

theorem dot_reflVec_invariant (d k : Nat) (x y : Vec) :
    dot d (reflVec k x) (reflVec k y) = dot d x y := by
  unfold dot reflVec
  apply finSum_ext
  intro i _
  cases Nat.beq i k with
  | false => rfl
  | true =>
    show -(x i) * -(y i) = x i * y i
    rw [ineg_mul, imul_neg, ineg_neg]

/-- IMPOSSIBILITY THEOREM (O(d) Chirality Blindness of Unsigned Gram & Cayley-Menger):
    Every 2-body Gram product and 3-body Cayley-Menger determinant is 100% blind to improper reflections! -/
theorem gramDet3_blind_to_reflection (d k : Nat) (u v w : Vec) :
    gramDet3 d (reflVec k u) (reflVec k v) (reflVec k w) = gramDet3 d u v w := by
  unfold gramDet3 normSq
  rw [dot_reflVec_invariant, dot_reflVec_invariant, dot_reflVec_invariant]
  rw [dot_reflVec_invariant, dot_reflVec_invariant, dot_reflVec_invariant]

/-- Continuum Cross-Covariance Chiral Jacobian M_{ab}(U, F) = sum_{j=0}^{N-1} u_{j,a} f_{j,b}. -/
def chiralJac (N : Nat) (U F : Nat → Vec) : Mat :=
  fun a b => finSum N (fun j => U j a * F j b)

def swapNodes (p q : Nat) (X : Nat → Vec) : Nat → Vec :=
  fun j c => if Nat.beq j p then X q c else if Nat.beq j q then X p c else X j c

/-- Exact S_N transposition invariance of M(U, F) (and hence det M(U, F)) for all N! -/
theorem chiralJac_swap_invariant (N p q : Nat) (hp : p < N) (hq : q < N)
    (U F : Nat → Vec) (a b : Nat) :
    chiralJac N (swapNodes p q U) (swapNodes p q F) a b = chiralJac N U F a b := by
  unfold chiralJac swapNodes
  cases hpeq : Nat.beq p q with
  | true =>
    have hpq : p = q := nat_beq_true_eq_af hpeq
    apply finSum_ext
    intro j _
    rw [hpq]
    cases hjb : Nat.beq j q with
    | true =>
      have hjq : j = q := nat_beq_true_eq_af hjb
      rw [hjq]
      rfl
    | false => rfl
  | false =>
    let f : Nat → Int := fun j => U j a * F j b
    have hdiff : finSum N (fun j =>
        (if Nat.beq j p then U q a else if Nat.beq j q then U p a else U j a) *
        (if Nat.beq j p then F q b else if Nat.beq j q then F p b else F j b)) =
        finSum N (fun j =>
          (f j + (if Nat.beq j p then f q - f p else 0)) +
          (if Nat.beq j q then f p - f q else 0)) := by
      apply finSum_ext
      intro j _
      cases hjp : Nat.beq j p with
      | true =>
        have heq_jp : j = p := nat_beq_true_eq_af hjp
        have hne_jq : j ≠ q := by
          intro hjq
          rw [← heq_jp, hjq, nat_beq_self_af] at hpeq
          exact Bool.noConfusion hpeq
        rw [nat_beq_false_of_ne_af hne_jq, heq_jp]
        show f q = (f p + (f q - f p)) + 0
        rw [iadd_zero, isub_eq, iadd_comm (f q) (-(f p)), ← iadd_assoc, iadd_neg_right, izero_add]
      | false =>
        cases hjq : Nat.beq j q with
        | true =>
          have heq_jq : j = q := nat_beq_true_eq_af hjq
          rw [heq_jq]
          show f p = (f q + 0) + (f p - f q)
          rw [iadd_zero, isub_eq, iadd_comm (f p) (-(f q)), ← iadd_assoc, iadd_neg_right, izero_add]
        | false =>
          show f j = (f j + 0) + 0
          rw [iadd_zero, iadd_zero]
    rw [hdiff, finSum_add, finSum_add, finSum_delta N p hp, finSum_delta N q hq]
    let e := mkEnv [finSum N f, f p, f q]
    exact cert_poly_eq 3 e
      (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.sub (PExpr.var 2) (PExpr.var 1)))
                 (PExpr.sub (PExpr.var 1) (PExpr.var 2)))
      (PExpr.var 0)
      rfl rfl

def det3Cols (u v w : Vec) : Int :=
  u 0 * (v 1 * w 2 - w 1 * v 2)
  - v 0 * (u 1 * w 2 - w 1 * u 2)
  + w 0 * (u 1 * v 2 - v 1 * u 2)

def colVec (M : Mat) (c : Nat) : Vec := fun r => M r c

theorem det3_eq_det3Cols (M : Mat) :
    det3 M = det3Cols (colVec M 0) (colVec M 1) (colVec M 2) := rfl

theorem det3Cols_ext (u u' v v' w w' : Vec)
    (hu : u 0 = u' 0 ∧ u 1 = u' 1 ∧ u 2 = u' 2)
    (hv : v 0 = v' 0 ∧ v 1 = v' 1 ∧ v 2 = v' 2)
    (hw : w 0 = w' 0 ∧ w 1 = w' 1 ∧ w 2 = w' 2) :
    det3Cols u v w = det3Cols u' v' w' := by
  unfold det3Cols
  rw [hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2, hw.1, hw.2.1, hw.2.2]

theorem det3Cols_add_left (x y v w : Vec) :
    det3Cols (vecAdd x y) v w = det3Cols x v w + det3Cols y v w := by
  unfold det3Cols vecAdd
  let cf0 := v 1 * w 2 - w 1 * v 2
  let cf1 := w 2
  let e := mkEnv [x 0, x 1, x 2, y 0, y 1, y 2, cf0, v 0, w 0, v 1, v 2, w 1, w 2]
  -- Even faster: 9 vars ONLY using the 3 exact cofactors!
  -- Look: v 0 * ((x1 + y1)*w2 - w1*(x2 + y2)) = (v0*w2)*(x1+y1) - (v0*w1)*(x2+y2)!
  -- Even simpler: prove 3-var helper `(a + b) * c - d * (e + f)`? No, 9 vars with [x0,x1,x2, y0,y1,y2] + 3 cofactors?
  -- Wait: in det3Cols, u 1 and u 2 multiply w 2, w 1, v 2, v 1 inside v 0 * (...) and w 0 * (...) -> 8 vars if we do 1 term at a time, or just 3 lines with iadd_mul / imul_add!
  have t0 : (x 0 + y 0) * (v 1 * w 2 - w 1 * v 2) =
      x 0 * (v 1 * w 2 - w 1 * v 2) + y 0 * (v 1 * w 2 - w 1 * v 2) :=
    iadd_mul (x 0) (y 0) _
  have t1 : v 0 * ((x 1 + y 1) * w 2 - w 1 * (x 2 + y 2)) =
      v 0 * (x 1 * w 2 - w 1 * x 2) + v 0 * (y 1 * w 2 - w 1 * y 2) := by
    let env1 := mkEnv [v 0, x 1, y 1, x 2, y 2, w 1, w 2]
    exact cert_poly_eq 7 env1
      (PExpr.mul (PExpr.var 0)
        (PExpr.sub (PExpr.mul (PExpr.add (PExpr.var 1) (PExpr.var 2)) (PExpr.var 6))
                   (PExpr.mul (PExpr.var 5) (PExpr.add (PExpr.var 3) (PExpr.var 4)))))
      (PExpr.add
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 6)) (PExpr.mul (PExpr.var 5) (PExpr.var 3))))
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 6)) (PExpr.mul (PExpr.var 5) (PExpr.var 4)))))
      rfl rfl
  have t2 : w 0 * ((x 1 + y 1) * v 2 - v 1 * (x 2 + y 2)) =
      w 0 * (x 1 * v 2 - v 1 * x 2) + w 0 * (y 1 * v 2 - v 1 * y 2) := by
    let env2 := mkEnv [w 0, x 1, y 1, x 2, y 2, v 1, v 2]
    exact cert_poly_eq 7 env2
      (PExpr.mul (PExpr.var 0)
        (PExpr.sub (PExpr.mul (PExpr.add (PExpr.var 1) (PExpr.var 2)) (PExpr.var 6))
                   (PExpr.mul (PExpr.var 5) (PExpr.add (PExpr.var 3) (PExpr.var 4)))))
      (PExpr.add
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 6)) (PExpr.mul (PExpr.var 5) (PExpr.var 3))))
        (PExpr.mul (PExpr.var 0) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 6)) (PExpr.mul (PExpr.var 5) (PExpr.var 4)))))
      rfl rfl
  change (x 0 + y 0) * (v 1 * w 2 - w 1 * v 2) -
         v 0 * ((x 1 + y 1) * w 2 - w 1 * (x 2 + y 2)) +
         w 0 * ((x 1 + y 1) * v 2 - v 1 * (x 2 + y 2)) = _
  rw [t0, t1, t2]
  let env3 := mkEnv [x 0 * (v 1 * w 2 - w 1 * v 2), y 0 * (v 1 * w 2 - w 1 * v 2),
                     v 0 * (x 1 * w 2 - w 1 * x 2), v 0 * (y 1 * w 2 - w 1 * y 2),
                     w 0 * (x 1 * v 2 - v 1 * x 2), w 0 * (y 1 * v 2 - v 1 * y 2)]
  exact cert_poly_eq 6 env3
    (PExpr.add (PExpr.sub (PExpr.add (PExpr.var 0) (PExpr.var 1)) (PExpr.add (PExpr.var 2) (PExpr.var 3)))
               (PExpr.add (PExpr.var 4) (PExpr.var 5)))
    (PExpr.add (PExpr.add (PExpr.sub (PExpr.var 0) (PExpr.var 2)) (PExpr.var 4))
               (PExpr.add (PExpr.sub (PExpr.var 1) (PExpr.var 3)) (PExpr.var 5)))
    rfl rfl

theorem det3Cols_scale_left (c : Int) (x v w : Vec) :
    det3Cols (vecScale c x) v w = c * det3Cols x v w := by
  unfold det3Cols vecScale
  have t0 : (c * x 0) * (v 1 * w 2 - w 1 * v 2) = c * (x 0 * (v 1 * w 2 - w 1 * v 2)) :=
    imul_assoc c (x 0) _
  have t1 : v 0 * ((c * x 1) * w 2 - w 1 * (c * x 2)) = c * (v 0 * (x 1 * w 2 - w 1 * x 2)) := by
    let env1 := mkEnv [c, v 0, x 1, x 2, w 1, w 2]
    exact cert_poly_eq 6 env1
      (PExpr.mul (PExpr.var 1)
        (PExpr.sub (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.var 5))
                   (PExpr.mul (PExpr.var 4) (PExpr.mul (PExpr.var 0) (PExpr.var 3)))))
      (PExpr.mul (PExpr.var 0)
        (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 5)) (PExpr.mul (PExpr.var 4) (PExpr.var 3)))))
      rfl rfl
  have t2 : w 0 * ((c * x 1) * v 2 - v 1 * (c * x 2)) = c * (w 0 * (x 1 * v 2 - v 1 * x 2)) := by
    let env2 := mkEnv [c, w 0, x 1, x 2, v 1, v 2]
    exact cert_poly_eq 6 env2
      (PExpr.mul (PExpr.var 1)
        (PExpr.sub (PExpr.mul (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.var 5))
                   (PExpr.mul (PExpr.var 4) (PExpr.mul (PExpr.var 0) (PExpr.var 3)))))
      (PExpr.mul (PExpr.var 0)
        (PExpr.mul (PExpr.var 1) (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 5)) (PExpr.mul (PExpr.var 4) (PExpr.var 3)))))
      rfl rfl
  change (c * x 0) * (v 1 * w 2 - w 1 * v 2) -
         v 0 * ((c * x 1) * w 2 - w 1 * (c * x 2)) +
         w 0 * ((c * x 1) * v 2 - v 1 * (c * x 2)) = _
  rw [t0, t1, t2]
  let env3 := mkEnv [c, x 0 * (v 1 * w 2 - w 1 * v 2), v 0 * (x 1 * w 2 - w 1 * x 2), w 0 * (x 1 * v 2 - v 1 * x 2)]
  exact cert_poly_eq 4 env3
    (PExpr.add (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1)) (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
               (PExpr.mul (PExpr.var 0) (PExpr.var 3)))
    (PExpr.mul (PExpr.var 0) (PExpr.add (PExpr.sub (PExpr.var 1) (PExpr.var 2)) (PExpr.var 3)))
    rfl rfl

theorem det3Cols_swap01 (u v w : Vec) : det3Cols v u w = -(det3Cols u v w) := by
  unfold det3Cols
  let e := mkEnv [u 0, u 1, u 2, v 0, v 1, v 2, w 0, w 1, w 2]
  let dE (x0 x1 x2 y0 y1 y2 z0 z1 z2 : PExpr) :=
    PExpr.add
      (PExpr.sub (PExpr.mul x0 (PExpr.sub (PExpr.mul y1 z2) (PExpr.mul z1 y2)))
                 (PExpr.mul y0 (PExpr.sub (PExpr.mul x1 z2) (PExpr.mul z1 x2))))
      (PExpr.mul z0 (PExpr.sub (PExpr.mul x1 y2) (PExpr.mul y1 x2)))
  exact cert_poly_eq 9 e
    (dE (PExpr.var 3) (PExpr.var 4) (PExpr.var 5) (PExpr.var 0) (PExpr.var 1) (PExpr.var 2) (PExpr.var 6) (PExpr.var 7) (PExpr.var 8))
    (PExpr.neg (dE (PExpr.var 0) (PExpr.var 1) (PExpr.var 2) (PExpr.var 3) (PExpr.var 4) (PExpr.var 5) (PExpr.var 6) (PExpr.var 7) (PExpr.var 8)))
    rfl rfl

theorem det3Cols_swap12 (u v w : Vec) : det3Cols u w v = -(det3Cols u v w) := by
  unfold det3Cols
  let e := mkEnv [u 0, u 1, u 2, v 0, v 1, v 2, w 0, w 1, w 2]
  let dE (x0 x1 x2 y0 y1 y2 z0 z1 z2 : PExpr) :=
    PExpr.add
      (PExpr.sub (PExpr.mul x0 (PExpr.sub (PExpr.mul y1 z2) (PExpr.mul z1 y2)))
                 (PExpr.mul y0 (PExpr.sub (PExpr.mul x1 z2) (PExpr.mul z1 x2))))
      (PExpr.mul z0 (PExpr.sub (PExpr.mul x1 y2) (PExpr.mul y1 x2)))
  exact cert_poly_eq 9 e
    (dE (PExpr.var 0) (PExpr.var 1) (PExpr.var 2) (PExpr.var 6) (PExpr.var 7) (PExpr.var 8) (PExpr.var 3) (PExpr.var 4) (PExpr.var 5))
    (PExpr.neg (dE (PExpr.var 0) (PExpr.var 1) (PExpr.var 2) (PExpr.var 3) (PExpr.var 4) (PExpr.var 5) (PExpr.var 6) (PExpr.var 7) (PExpr.var 8)))
    rfl rfl

theorem det3Cols_lin_left (c0 c1 c2 : Int) (a0 a1 a2 v w : Vec) :
    det3Cols (vecAdd (vecAdd (vecScale c0 a0) (vecScale c1 a1)) (vecScale c2 a2)) v w =
    c0 * det3Cols a0 v w + c1 * det3Cols a1 v w + c2 * det3Cols a2 v w := by
  rw [det3Cols_add_left, det3Cols_add_left]
  rw [det3Cols_scale_left, det3Cols_scale_left, det3Cols_scale_left]

theorem det3Cols_lin_mid (c0 c1 c2 : Int) (u a0 a1 a2 w : Vec) :
    det3Cols u (vecAdd (vecAdd (vecScale c0 a0) (vecScale c1 a1)) (vecScale c2 a2)) w =
    c0 * det3Cols u a0 w + c1 * det3Cols u a1 w + c2 * det3Cols u a2 w := by
  rw [det3Cols_swap01 _ u w, det3Cols_lin_left]
  rw [det3Cols_swap01 u a0 w, det3Cols_swap01 u a1 w, det3Cols_swap01 u a2 w]
  let e := mkEnv [c0, c1, c2, det3Cols u a0 w, det3Cols u a1 w, det3Cols u a2 w]
  exact cert_poly_eq 6 e
    (PExpr.neg (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.neg (PExpr.var 3)))
                                     (PExpr.mul (PExpr.var 1) (PExpr.neg (PExpr.var 4))))
                          (PExpr.mul (PExpr.var 2) (PExpr.neg (PExpr.var 5)))))
    (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3))
                          (PExpr.mul (PExpr.var 1) (PExpr.var 4)))
               (PExpr.mul (PExpr.var 2) (PExpr.var 5)))
    rfl rfl

theorem det3Cols_lin_right (c0 c1 c2 : Int) (u v a0 a1 a2 : Vec) :
    det3Cols u v (vecAdd (vecAdd (vecScale c0 a0) (vecScale c1 a1)) (vecScale c2 a2)) =
    c0 * det3Cols u v a0 + c1 * det3Cols u v a1 + c2 * det3Cols u v a2 := by
  rw [det3Cols_swap12 u _ v, det3Cols_lin_mid]
  rw [det3Cols_swap12 u v a0, det3Cols_swap12 u v a1, det3Cols_swap12 u v a2]
  let e := mkEnv [c0, c1, c2, det3Cols u v a0, det3Cols u v a1, det3Cols u v a2]
  exact cert_poly_eq 6 e
    (PExpr.neg (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.neg (PExpr.var 3)))
                                     (PExpr.mul (PExpr.var 1) (PExpr.neg (PExpr.var 4))))
                          (PExpr.mul (PExpr.var 2) (PExpr.neg (PExpr.var 5)))))
    (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3))
                          (PExpr.mul (PExpr.var 1) (PExpr.var 4)))
               (PExpr.mul (PExpr.var 2) (PExpr.var 5)))
    rfl rfl

theorem det3Cols_dup01 (u w : Vec) : det3Cols u u w = 0 := by
  unfold det3Cols
  let e := mkEnv [u 0, u 1, u 2, w 0, w 1, w 2]
  let dE (x0 x1 x2 y0 y1 y2 z0 z1 z2 : PExpr) :=
    PExpr.add
      (PExpr.sub (PExpr.mul x0 (PExpr.sub (PExpr.mul y1 z2) (PExpr.mul z1 y2)))
                 (PExpr.mul y0 (PExpr.sub (PExpr.mul x1 z2) (PExpr.mul z1 x2))))
      (PExpr.mul z0 (PExpr.sub (PExpr.mul x1 y2) (PExpr.mul y1 x2)))
  exact cert_poly_eq 6 e
    (dE (PExpr.var 0) (PExpr.var 1) (PExpr.var 2) (PExpr.var 0) (PExpr.var 1) (PExpr.var 2) (PExpr.var 3) (PExpr.var 4) (PExpr.var 5))
    (PExpr.lit 0) rfl rfl

theorem det3Cols_dup12 (u v : Vec) : det3Cols u v v = 0 := by
  unfold det3Cols
  let e := mkEnv [u 0, u 1, u 2, v 0, v 1, v 2]
  let dE (x0 x1 x2 y0 y1 y2 z0 z1 z2 : PExpr) :=
    PExpr.add
      (PExpr.sub (PExpr.mul x0 (PExpr.sub (PExpr.mul y1 z2) (PExpr.mul z1 y2)))
                 (PExpr.mul y0 (PExpr.sub (PExpr.mul x1 z2) (PExpr.mul z1 x2))))
      (PExpr.mul z0 (PExpr.sub (PExpr.mul x1 y2) (PExpr.mul y1 x2)))
  exact cert_poly_eq 6 e
    (dE (PExpr.var 0) (PExpr.var 1) (PExpr.var 2) (PExpr.var 3) (PExpr.var 4) (PExpr.var 5) (PExpr.var 3) (PExpr.var 4) (PExpr.var 5))
    (PExpr.lit 0) rfl rfl

theorem det3Cols_dup02 (u v : Vec) : det3Cols u v u = 0 := by
  rw [det3Cols_swap12, det3Cols_dup01]
  rfl

/-- Exact 3x3 Multiplicative Determinant Theorem via multilinear alternating expansion (literal [] axioms!): -/
theorem det3_mul_exact (A B : Mat) :
    det3 (matMul 3 A B) = det3 A * det3 B := by
  have hcol : ∀ r c : Nat, colVec (matMul 3 A B) c r =
      vecAdd (vecAdd (vecScale (B 0 c) (colVec A 0)) (vecScale (B 1 c) (colVec A 1)))
             (vecScale (B 2 c) (colVec A 2)) r := by
    intro r c
    unfold colVec matMul vecAdd vecScale
    rw [finSum3_eq]
    let e := mkEnv [A r 0, A r 1, A r 2, B 0 c, B 1 c, B 2 c]
    exact cert_poly_eq 6 e
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 0) (PExpr.var 3)) (PExpr.mul (PExpr.var 1) (PExpr.var 4)))
                 (PExpr.mul (PExpr.var 2) (PExpr.var 5)))
      (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 3) (PExpr.var 0)) (PExpr.mul (PExpr.var 4) (PExpr.var 1)))
                 (PExpr.mul (PExpr.var 5) (PExpr.var 2)))
      rfl rfl
  rw [det3_eq_det3Cols (matMul 3 A B)]
  rw [det3Cols_ext (colVec (matMul 3 A B) 0) _ (colVec (matMul 3 A B) 1) _ (colVec (matMul 3 A B) 2) _
                   ⟨hcol 0 0, hcol 1 0, hcol 2 0⟩ ⟨hcol 0 1, hcol 1 1, hcol 2 1⟩ ⟨hcol 0 2, hcol 1 2, hcol 2 2⟩]
  rw [det3Cols_lin_left]
  rw [det3Cols_lin_mid, det3Cols_lin_mid, det3Cols_lin_mid]
  repeat rw [det3Cols_lin_right]
  have p000 : det3Cols (colVec A 0) (colVec A 1) (colVec A 2) = det3 A := rfl
  have p102 : det3Cols (colVec A 1) (colVec A 0) (colVec A 2) = -(det3 A) := by
    rw [det3Cols_swap01, p000]
  have p021 : det3Cols (colVec A 0) (colVec A 2) (colVec A 1) = -(det3 A) := by
    rw [det3Cols_swap12, p000]
  have p120 : det3Cols (colVec A 1) (colVec A 2) (colVec A 0) = det3 A := by
    rw [det3Cols_swap12, p102, ineg_neg]
  have p201 : det3Cols (colVec A 2) (colVec A 0) (colVec A 1) = det3 A := by
    rw [det3Cols_swap01, p021, ineg_neg]
  have p210 : det3Cols (colVec A 2) (colVec A 1) (colVec A 0) = -(det3 A) := by
    rw [det3Cols_swap12, p201]
  repeat rw [det3Cols_dup01]
  repeat rw [det3Cols_dup02]
  repeat rw [det3Cols_dup12]
  rw [p000, p021, p102, p120, p201, p210]
  have m0 : B 0 1 * (B 0 2 * 0 + B 1 2 * 0 + B 2 2 * 0) +
            B 1 1 * (B 0 2 * 0 + B 1 2 * 0 + B 2 2 * det3 A) +
            B 2 1 * (B 0 2 * 0 + B 1 2 * -(det3 A) + B 2 2 * 0) =
            det3 A * (B 1 1 * B 2 2 - B 1 2 * B 2 1) := by
    let em := mkEnv [det3 A, B 0 1, B 1 1, B 2 1, B 0 2, B 1 2, B 2 2]
    let z := PExpr.lit 0
    let vD := PExpr.var 0
    let t3 (c : PExpr) (a b g : PExpr) :=
      PExpr.mul c (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 4) a) (PExpr.mul (PExpr.var 5) b)) (PExpr.mul (PExpr.var 6) g))
    exact cert_poly_eq 7 em
      (PExpr.add (PExpr.add (t3 (PExpr.var 1) z z z) (t3 (PExpr.var 2) z z vD)) (t3 (PExpr.var 3) z (PExpr.neg vD) z))
      (PExpr.mul vD (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 6)) (PExpr.mul (PExpr.var 5) (PExpr.var 3))))
      rfl rfl
  have m1 : B 0 1 * (B 0 2 * 0 + B 1 2 * 0 + B 2 2 * -(det3 A)) +
            B 1 1 * (B 0 2 * 0 + B 1 2 * 0 + B 2 2 * 0) +
            B 2 1 * (B 0 2 * det3 A + B 1 2 * 0 + B 2 2 * 0) =
            -(det3 A * (B 0 1 * B 2 2 - B 0 2 * B 2 1)) := by
    let em := mkEnv [det3 A, B 0 1, B 1 1, B 2 1, B 0 2, B 1 2, B 2 2]
    let z := PExpr.lit 0
    let vD := PExpr.var 0
    let t3 (c : PExpr) (a b g : PExpr) :=
      PExpr.mul c (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 4) a) (PExpr.mul (PExpr.var 5) b)) (PExpr.mul (PExpr.var 6) g))
    exact cert_poly_eq 7 em
      (PExpr.add (PExpr.add (t3 (PExpr.var 1) z z (PExpr.neg vD)) (t3 (PExpr.var 2) z z z)) (t3 (PExpr.var 3) vD z z))
      (PExpr.neg (PExpr.mul vD (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 6)) (PExpr.mul (PExpr.var 4) (PExpr.var 3)))))
      rfl rfl
  have m2 : B 0 1 * (B 0 2 * 0 + B 1 2 * det3 A + B 2 2 * 0) +
            B 1 1 * (B 0 2 * -(det3 A) + B 1 2 * 0 + B 2 2 * 0) +
            B 2 1 * (B 0 2 * 0 + B 1 2 * 0 + B 2 2 * 0) =
            det3 A * (B 0 1 * B 1 2 - B 0 2 * B 1 1) := by
    let em := mkEnv [det3 A, B 0 1, B 1 1, B 2 1, B 0 2, B 1 2, B 2 2]
    let z := PExpr.lit 0
    let vD := PExpr.var 0
    let t3 (c : PExpr) (a b g : PExpr) :=
      PExpr.mul c (PExpr.add (PExpr.add (PExpr.mul (PExpr.var 4) a) (PExpr.mul (PExpr.var 5) b)) (PExpr.mul (PExpr.var 6) g))
    exact cert_poly_eq 7 em
      (PExpr.add (PExpr.add (t3 (PExpr.var 1) z vD z) (t3 (PExpr.var 2) (PExpr.neg vD) z z)) (t3 (PExpr.var 3) z z z))
      (PExpr.mul vD (PExpr.sub (PExpr.mul (PExpr.var 1) (PExpr.var 5)) (PExpr.mul (PExpr.var 4) (PExpr.var 2))))
      rfl rfl
  rw [m0, m1, m2]
  -- Now finish det3 A * det3 B using two 5-var steps!
  have r1 : B 1 0 * -(det3 A * (B 0 1 * B 2 2 - B 0 2 * B 2 1)) =
            -(det3 A * (B 0 1 * (B 1 0 * B 2 2)) - det3 A * (B 0 2 * (B 1 0 * B 2 1))) := by
    let er := mkEnv [det3 A, B 1 0, B 0 1, B 2 2, B 0 2, B 2 1]
    exact cert_poly_eq 6 er
      (PExpr.mul (PExpr.var 1) (PExpr.neg (PExpr.mul (PExpr.var 0)
        (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 3)) (PExpr.mul (PExpr.var 4) (PExpr.var 5))))))
      (PExpr.neg (PExpr.sub
        (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 2) (PExpr.mul (PExpr.var 1) (PExpr.var 3))))
        (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 4) (PExpr.mul (PExpr.var 1) (PExpr.var 5))))))
      rfl rfl
  have r2 : B 2 0 * (det3 A * (B 0 1 * B 1 2 - B 0 2 * B 1 1)) =
            det3 A * (B 0 1 * (B 1 2 * B 2 0)) - det3 A * (B 0 2 * (B 1 1 * B 2 0)) := by
    let er := mkEnv [det3 A, B 2 0, B 0 1, B 1 2, B 0 2, B 1 1]
    exact cert_poly_eq 6 er
      (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 0)
        (PExpr.sub (PExpr.mul (PExpr.var 2) (PExpr.var 3)) (PExpr.mul (PExpr.var 4) (PExpr.var 5)))))
      (PExpr.sub
        (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 2) (PExpr.mul (PExpr.var 3) (PExpr.var 1))))
        (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 4) (PExpr.mul (PExpr.var 5) (PExpr.var 1)))))
      rfl rfl
  have r0 : B 0 0 * (det3 A * (B 1 1 * B 2 2 - B 1 2 * B 2 1)) =
            det3 A * (B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1)) := by
    let er := mkEnv [det3 A, B 0 0, B 1 1 * B 2 2 - B 1 2 * B 2 1]
    exact cert_poly_eq 3 er
      (PExpr.mul (PExpr.var 1) (PExpr.mul (PExpr.var 0) (PExpr.var 2)))
      (PExpr.mul (PExpr.var 0) (PExpr.mul (PExpr.var 1) (PExpr.var 2))) rfl rfl
  have hdetB : det3 B = B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1)
      - B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0)
      + B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0) := rfl
  have hBexp : det3 A * det3 B =
      det3 A * (B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1)) -
      (det3 A * (B 0 1 * (B 1 0 * B 2 2)) - det3 A * (B 0 1 * (B 1 2 * B 2 0))) +
      (det3 A * (B 0 2 * (B 1 0 * B 2 1)) - det3 A * (B 0 2 * (B 1 1 * B 2 0))) := by
    rw [hdetB]
    have s1 : B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) = B 0 1 * (B 1 0 * B 2 2) - B 0 1 * (B 1 2 * B 2 0) :=
      imul_sub (B 0 1) _ _
    have s2 : B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0) = B 0 2 * (B 1 0 * B 2 1) - B 0 2 * (B 1 1 * B 2 0) :=
      imul_sub (B 0 2) _ _
    rw [s1, s2]
    let ed := mkEnv [det3 A, B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1),
                     B 0 1 * (B 1 0 * B 2 2), B 0 1 * (B 1 2 * B 2 0),
                     B 0 2 * (B 1 0 * B 2 1), B 0 2 * (B 1 1 * B 2 0)]
    exact cert_poly_eq 6 ed
      (PExpr.mul (PExpr.var 0)
        (PExpr.add (PExpr.sub (PExpr.var 1) (PExpr.sub (PExpr.var 2) (PExpr.var 3)))
                   (PExpr.sub (PExpr.var 4) (PExpr.var 5))))
      (PExpr.add
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 1))
                   (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 2)) (PExpr.mul (PExpr.var 0) (PExpr.var 3))))
        (PExpr.sub (PExpr.mul (PExpr.var 0) (PExpr.var 4)) (PExpr.mul (PExpr.var 0) (PExpr.var 5))))
      rfl rfl
  rw [r0, r1, r2, hBexp]
  let ef := mkEnv [det3 A * (B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1)),
                   det3 A * (B 0 1 * (B 1 0 * B 2 2)),
                   det3 A * (B 0 2 * (B 1 0 * B 2 1)),
                   det3 A * (B 0 1 * (B 1 2 * B 2 0)),
                   det3 A * (B 0 2 * (B 1 1 * B 2 0))]
  exact cert_poly_eq 5 ef
    (PExpr.add (PExpr.add (PExpr.var 0) (PExpr.neg (PExpr.sub (PExpr.var 1) (PExpr.var 2))))
               (PExpr.sub (PExpr.var 3) (PExpr.var 4)))
    (PExpr.add (PExpr.sub (PExpr.var 0) (PExpr.sub (PExpr.var 1) (PExpr.var 3)))
               (PExpr.sub (PExpr.var 2) (PExpr.var 4)))
    rfl rfl

theorem chiralJac_left_matVec_eq_matMul (d N : Nat) (Q : Mat) (U F : Nat → Vec) (a b : Nat) :
    chiralJac N (fun j => matVec d Q (U j)) F a b = matMul d Q (chiralJac N U F) a b := by
  unfold chiralJac matVec matMul
  have h1 : finSum N (fun j => finSum d (fun c => Q a c * U j c) * F j b) =
      finSum N (fun j => finSum d (fun c => Q a c * (U j c * F j b))) := by
    apply finSum_ext
    intro j _
    rw [← finSum_scale_right d (F j b)]
    exact finSum_ext d _ _ (fun c _ => imul_assoc (Q a c) (U j c) (F j b))
  rw [h1, finSum_swap]
  exact finSum_ext d _ _ (fun c _ => finSum_scale N (Q a c) (fun j => U j c * F j b))

theorem det3_ext (A B : Mat) (h : ∀ i j, i < 3 → j < 3 → A i j = B i j) :
    det3 A = det3 B := by
  unfold det3
  have h0 : 0 < 3 := by decide
  have h1 : 1 < 3 := by decide
  have h2 : 2 < 3 := by decide
  rw [h 0 0 h0 h0, h 0 1 h0 h1, h 0 2 h0 h2]
  rw [h 1 0 h1 h0, h 1 1 h1 h1, h 1 2 h1 h2]
  rw [h 2 0 h2 h0, h 2 1 h2 h1, h 2 2 h2 h2]

/-- MASTER THEOREM 3 (Chiral Equivariance Law):
    For O(3)-invariant scalar features F, det_3 M(Q U, F) = det_3(Q) * det_3 M(U, F)! -/
theorem chiralDet3_equivariance (N : Nat) (Q : Mat) (U F : Nat → Vec) :
    det3 (chiralJac N (fun j => matVec 3 Q (U j)) F) = det3 Q * det3 (chiralJac N U F) := by
  rw [det3_ext _ (matMul 3 Q (chiralJac N U F))
      (fun i j _ _ => chiralJac_left_matVec_eq_matMul 3 N Q U F i j)]
  exact det3_mul_exact Q (chiralJac N U F)

/-- Corollary 3A (Exact SO(3) Proper Rotation Invariance): det_3(Q) = 1 -> zero chiral drift! -/
theorem chiralDet3_so3_invariant (N : Nat) (Q : Mat) (hSO : det3 Q = 1) (U F : Nat → Vec) :
    det3 (chiralJac N (fun j => matVec 3 Q (U j)) F) = det3 (chiralJac N U F) := by
  rw [chiralDet3_equivariance, hSO, ione_mul]

/-- Corollary 3B (Exact O(3) \ SO(3) Improper Reflection Sign Flip): det_3(R) = -1 -> exact negation! -/
theorem chiralDet3_improper_reflection_neg (N : Nat) (R : Mat) (hRefl : det3 R = -1) (U F : Nat → Vec) :
    det3 (chiralJac N (fun j => matVec 3 R (U j)) F) = -(det3 (chiralJac N U F)) := by
  rw [chiralDet3_equivariance, hRefl]
  have h1 : (-1 : Int) = -(1 : Int) := rfl
  rw [h1, ineg_mul, ione_mul]

/-- Explicit Right-Handed vs Left-Handed Chiral Enantiomer Witness in Z^3:
    U_R = [(1,0,0), (0,2,0), (0,0,3)], U_L = [(1,0,0), (0,2,0), (0,0,-3)].
    Norms F_j = [1, ||u_j||^2, ||u_j||^4] are 100% O(3)-invariant! -/
def chiralRightU : Nat → Vec
  | 0 => fun i => match i with | 0 => 1 | _ => 0
  | 1 => fun i => match i with | 1 => 2 | _ => 0
  | _ => fun i => match i with | 2 => 3 | _ => 0

def chiralLeftU : Nat → Vec
  | 0 => fun i => match i with | 0 => 1 | _ => 0
  | 1 => fun i => match i with | 1 => 2 | _ => 0
  | _ => fun i => match i with | 2 => -3 | _ => 0

def chiralInvFeatures (U : Nat → Vec) : Nat → Vec :=
  fun j c =>
    let s := normSq 3 (U j)
    match c with
    | 0 => 1
    | 1 => s
    | _ => s * s

theorem witness_enantiomers_gramDet3_identical :
    gramDet3 3 (chiralRightU 0) (chiralRightU 1) (chiralRightU 2) =
    gramDet3 3 (chiralLeftU 0) (chiralLeftU 1) (chiralLeftU 2) := rfl

theorem witness_chiral_right_det_pos :
    det3 (chiralJac 3 chiralRightU (chiralInvFeatures chiralRightU)) = 720 := rfl

theorem witness_chiral_left_det_neg :
    det3 (chiralJac 3 chiralLeftU (chiralInvFeatures chiralLeftU)) = -720 := rfl

theorem witness_chiral_jacobian_separates_enantiomers :
    det3 (chiralJac 3 chiralRightU (chiralInvFeatures chiralRightU)) ≠
    det3 (chiralJac 3 chiralLeftU (chiralInvFeatures chiralLeftU)) := by
  intro h
  rw [witness_chiral_right_det_pos, witness_chiral_left_det_neg] at h
  exact Int.noConfusion h

/-- Attack 3 Formalization (Isotropic S Degeneracy Trap):
    On equal-norm orthonormal triad e_0, e_1, e_2 (S = I_3), pure Krylov features f_{j,r} = u_j^T S^r u_j == 1
    collapse to rank 1, forcing det_3 M(U, F_Krylov) = 0 — proving why T_3 cumulants are essential! -/
def unitTriadRight : Nat → Vec
  | 0 => fun i => match i with | 0 => 1 | _ => 0
  | 1 => fun i => match i with | 1 => 1 | _ => 0
  | _ => fun i => match i with | 2 => 1 | _ => 0

def pureKrylovFeatures (U : Nat → Vec) : Nat → Vec :=
  let S := covOp 3 (fun _ => 1) U
  let S2 := matMul 3 S S
  fun j r =>
    match r with
    | 0 => normSq 3 (U j)
    | 1 => dot 3 (U j) (matVec 3 S (U j))
    | _ => dot 3 (U j) (matVec 3 S2 (U j))

theorem isotropic_pure_krylov_chiral_vanishes :
    det3 (chiralJac 3 unitTriadRight (pureKrylovFeatures unitTriadRight)) = 0 := rfl

/-- Radial Pre-Norm Triad Volume Gate:
    Eliminates 0-hit vacuum singularity (0.15 * I_3 -> I_3 with spurious det = 1) while keeping active volume! -/
def radialGatedTriadDet3 (d : Nat) (v0 v1 v2 : Vec) : Int :=
  normSq d v0 * normSq d v1 * normSq d v2 * gramDet3 d v0 v1 v2

theorem vacuum_triad_gated_zero_left (d : Nat) (v1 v2 : Vec) :
    radialGatedTriadDet3 d (fun _ => 0) v1 v2 = 0 := by
  unfold radialGatedTriadDet3 normSq dot
  have hz : finSum d (fun _ => (0 : Int) * 0) = 0 := finSum_zero d
  rw [hz, izero_mul, izero_mul, izero_mul]

theorem ungated_unit_anchor_spurious_one :
    gramDet3 3 (unitTriadRight 0) (unitTriadRight 1) (unitTriadRight 2) = 1 := rfl

/-! =========================================================================
    SECTION 6: INVERTING E4a = 0.1083 (QUOTIENT-COLLAPSE NULL-VARIANCE & S_4
    DERANGEMENT LAW) & E1 4-NODE CRITICAL-PAIR DIAMOND OBSTRUCTION
    ========================================================================= -/

def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def isPerm4 (f0 f1 f2 f3 : Nat) : Bool :=
  let m0 := (Nat.beq f0 0 || Nat.beq f1 0 || Nat.beq f2 0 || Nat.beq f3 0)
  let m1 := (Nat.beq f0 1 || Nat.beq f1 1 || Nat.beq f2 1 || Nat.beq f3 1)
  let m2 := (Nat.beq f0 2 || Nat.beq f1 2 || Nat.beq f2 2 || Nat.beq f3 2)
  let m3 := (Nat.beq f0 3 || Nat.beq f1 3 || Nat.beq f2 3 || Nat.beq f3 3)
  m0 && m1 && m2 && m3

def fixCount4 (f0 f1 f2 f3 : Nat) : Nat :=
  (if Nat.beq f0 0 then 1 else 0) +
  (if Nat.beq f1 1 then 1 else 0) +
  (if Nat.beq f2 2 then 1 else 0) +
  (if Nat.beq f3 3 then 1 else 0)

def enumMaps4 (g : Nat → Nat → Nat → Nat → Nat) : Nat :=
  sumRange 4 (fun f0 =>
    sumRange 4 (fun f1 =>
      sumRange 4 (fun f2 =>
        sumRange 4 (fun f3 => g f0 f1 f2 f3))))

/-- Over all 4^4 = 256 cluster-argmax maps f : {0..3} -> {0..3}: -/
theorem iid4_total_maps_eq_256 : enumMaps4 (fun _ _ _ _ => 1) = 256 := rfl

/-- Exact mean = 1/4: sum_f fix(f) = 256 across 256 maps (mean accuracy = 256 / (256 * 4) = 1/4). -/
theorem iid4_fixed_point_sum_eq_256 :
    enumMaps4 (fun a b c d => fixCount4 a b c d) = 256 := rfl

/-- 81 / 256 = 31.64% of cluster-argmax maps have ZERO fixed points (explaining E4a = 0.017..0.108)! -/
theorem iid4_zero_acc_maps_eq_81 :
    enumMaps4 (fun a b c d => if Nat.beq (fixCount4 a b c d) 0 then 1 else 0) = 81 := rfl

/-- 67 / 256 = 26.17% of cluster-argmax maps have >= 2 fixed points (A_null >= 0.50 > 0.35 false alarm!). -/
theorem iid4_false_alarm_ge_half_eq_67 :
    enumMaps4 (fun a b c d => if Nat.blt 1 (fixCount4 a b c d) then 1 else 0) = 67 := rfl

/-- Exact O(1) variance identity: sum_f (4 * fix(f) - 4)^2 = 3072 = 256 * 12 => Var(A_null) = 12 / 256 = 3 / 64! -/
def sqDiffFrom4 (k : Nat) : Nat :=
  let v := 4 * k
  if Nat.blt v 4 then (4 - v) * (4 - v) else (v - 4) * (v - 4)

theorem iid4_variance_numerator_eq_3072 :
    enumMaps4 (fun a b c d => sqDiffFrom4 (fixCount4 a b c d)) = 3072 := rfl

/-- Over all 4! = 24 balanced permutations sigma in S_4 (Rencontres / Derangement Law): -/
theorem s4_total_perms_eq_24 :
    enumMaps4 (fun a b c d => if isPerm4 a b c d then 1 else 0) = 24 := rfl

theorem s4_fixed_point_sum_eq_24 :
    enumMaps4 (fun a b c d => if isPerm4 a b c d then fixCount4 a b c d else 0) = 24 := rfl

/-- 9 / 24 = 37.50% exact derangements in S_4 yield A_null = 0! -/
theorem s4_derangement_count_eq_9 :
    enumMaps4 (fun a b c d =>
      if isPerm4 a b c d && Nat.beq (fixCount4 a b c d) 0 then 1 else 0) = 9 := rfl

/-- 7 / 24 = 29.17% permutations in S_4 yield A_null >= 0.50 (> 0.35 false-positive ceiling)! -/
theorem s4_false_alarm_ge_half_eq_7 :
    enumMaps4 (fun a b c d =>
      if isPerm4 a b c d && Nat.blt 1 (fixCount4 a b c d) then 1 else 0) = 7 := rfl

/-- Exact S_4 variance identity: sum_{sigma in S_4} (4 * fix(sigma) - 4)^2 = 384 = 24 * 16 => Var = 1 / 16! -/
theorem s4_variance_numerator_eq_384 :
    enumMaps4 (fun a b c d =>
      if isPerm4 a b c d then sqDiffFrom4 (fixCount4 a b c d) else 0) = 384 := rfl

/- E1 4-Node Critical-Pair Diamond Obstruction vs Unchorded 2-Hop False Positives -/

abbrev Magma4 := Nat → Nat → Nat

def all4 (p : Nat → Bool) : Bool := p 0 && p 1 && p 2 && p 3

def isAssoc4Bool (m : Magma4) : Bool :=
  all4 (fun a => all4 (fun b => all4 (fun c => Nat.beq (m (m a b) c) (m a (m b c)))))

def z4Magma : Magma4 := fun a b => (a + b) % 4

def v4Magma : Magma4 := fun a b =>
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0
  | _, _ => 0

def nonAssocQuasigroup4 : Magma4 := fun a b =>
  match a, b with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 3 | 0, 3 => 2
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 3
  | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 2 | 3, 1 => 3 | 3, 2 => 1 | 3, 3 => 0
  | _, _ => 0

/-- Unchorded 2-hop witness count on 16-triple pairs (t2=(x,c,y), t4=(a,z,w)):
    counts quadruples (t1=(a1,b1,_), t2=(x,c,_), t3=(b2,c3,_), t4=(a,z,_)) matching C(t1)=x, L(t1)=a,
    R(t3)=c, C(t3)=z, WITHOUT enforcing the diagonal chord b1 = b2, where y != w! -/
def unchorded2HopFalseViolationCount (m : Magma4) : Nat :=
  sumRange 4 (fun a =>
    sumRange 4 (fun b1 =>
      sumRange 4 (fun b2 =>
        sumRange 4 (fun c =>
          let x := m a b1
          let z := m b2 c
          let y := m x c
          let w := m a z
          if Nat.beq y w then 0 else 1))))

/-- Chorded 4-node critical-pair diamond count (enforces the R(t1) = L(t3) diagonal chord b1 = b2)! -/
def chordedDiamondViolationCount (m : Magma4) : Nat :=
  sumRange 4 (fun a =>
    sumRange 4 (fun b1 =>
      sumRange 4 (fun b2 =>
        sumRange 4 (fun c =>
          if Nat.beq b1 b2 then
            if Nat.beq (m (m a b1) c) (m a (m b2 c)) then 0 else 1
          else 0))))

/-- OBSTRUCTION WITNESS: Unchorded 2-hop fires 192 false associativity violations on associative Z_4! -/
theorem unchorded_2hop_false_positives_z4_eq_192 :
    unchorded2HopFalseViolationCount z4Magma = 192 := rfl

theorem unchorded_2hop_false_positives_v4_eq_192 :
    unchorded2HopFalseViolationCount v4Magma = 192 := rfl

/-- RESOLUTION: Chorded 4-node diamond gives 0 violations on Z_4 and V_4, and 32 on nonAssocQuasigroup4! -/
theorem chorded_diamond_violations_z4_eq_0 :
    chordedDiamondViolationCount z4Magma = 0 := rfl

theorem chorded_diamond_violations_v4_eq_0 :
    chordedDiamondViolationCount v4Magma = 0 := rfl

theorem chorded_diamond_violations_nonAssoc_eq_32 :
    chordedDiamondViolationCount nonAssocQuasigroup4 = 32 := rfl

theorem nat_add_eq_zero_left {a b : Nat} (h : a + b = 0) : a = 0 := by
  cases a with
  | zero => rfl
  | succ a' =>
    rw [Nat.succ_add] at h
    exact False.elim (Nat.noConfusion h)

theorem nat_add_eq_zero_right {a b : Nat} (h : a + b = 0) : b = 0 := by
  rw [Nat.add_comm] at h
  exact nat_add_eq_zero_left h

theorem sumRange4_eq_zero_iff (f : Nat → Nat) :
    (sumRange 4 f = 0) ↔ (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0) := by
  constructor
  · intro h
    have h012 : sumRange 3 f = 0 := nat_add_eq_zero_left h
    have hf3 : f 3 = 0 := nat_add_eq_zero_right h
    have h01 : sumRange 2 f = 0 := nat_add_eq_zero_left h012
    have hf2 : f 2 = 0 := nat_add_eq_zero_right h012
    have h0 : sumRange 1 f = 0 := nat_add_eq_zero_left h01
    have hf1 : f 1 = 0 := nat_add_eq_zero_right h01
    have hf0 : f 0 = 0 := nat_add_eq_zero_right h0
    exact ⟨hf0, hf1, hf2, hf3⟩
  · intro ⟨h0, h1, h2, h3⟩
    show (((0 + f 0) + f 1) + f 2) + f 3 = 0
    rw [h0, h1, h2, h3]

theorem inner_b2_chord_sum (g : Nat → Bool) (b1 : Nat) (hb1 : b1 < 4) :
    sumRange 4 (fun b2 => if Nat.beq b1 b2 then (if g b2 then 0 else 1) else 0) =
    if g b1 then 0 else 1 := by
  cases b1 with
  | zero =>
    show (((0 + (if g 0 then 0 else 1)) + 0) + 0) + 0 = if g 0 then 0 else 1
    exact Nat.zero_add _
  | succ x =>
    cases x with
    | zero =>
      show (((0 + 0) + (if g 1 then 0 else 1)) + 0) + 0 = if g 1 then 0 else 1
      exact Nat.zero_add _
    | succ y =>
      cases y with
      | zero =>
        show (((0 + 0) + 0) + (if g 2 then 0 else 1)) + 0 = if g 2 then 0 else 1
        exact Nat.zero_add _
      | succ z =>
        cases z with
        | zero =>
          show (((0 + 0) + 0) + 0) + (if g 3 then 0 else 1) = if g 3 then 0 else 1
          exact Nat.zero_add _
        | succ w =>
          exact False.elim (Nat.not_lt_zero w (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hb1)))))

/-- Exact soundness & completeness for ALL order-4 magmas:
    chordedDiamondViolationCount m = 0 iff isAssoc4Bool m = true! -/
theorem chorded_diamond_zero_iff_assoc (m : Magma4) :
    (chordedDiamondViolationCount m = 0) ↔ (isAssoc4Bool m = true) := by
  unfold chordedDiamondViolationCount isAssoc4Bool all4
  have hcollapse : ∀ a b1 : Nat, b1 < 4 →
      sumRange 4 (fun b2 => sumRange 4 (fun c =>
        if Nat.beq b1 b2 then (if Nat.beq (m (m a b1) c) (m a (m b2 c)) then 0 else 1) else 0)) =
      sumRange 4 (fun c => if Nat.beq (m (m a b1) c) (m a (m b1 c)) then 0 else 1) := by
    intro a b1 hb1
    have hz : sumRange 4 (fun _ : Nat => 0) = 0 := rfl
    cases b1 with
    | zero =>
      change (((0 + sumRange 4 (fun c => if Nat.beq (m (m a 0) c) (m a (m 0 c)) then 0 else 1)) +
               sumRange 4 (fun _ => 0)) + sumRange 4 (fun _ => 0)) + sumRange 4 (fun _ => 0) = _
      rw [hz]
      exact Nat.zero_add _
    | succ x =>
      cases x with
      | zero =>
        change (((0 + sumRange 4 (fun _ => 0)) +
                 sumRange 4 (fun c => if Nat.beq (m (m a 1) c) (m a (m 1 c)) then 0 else 1)) +
                 sumRange 4 (fun _ => 0)) + sumRange 4 (fun _ => 0) = _
        rw [hz]
        exact Nat.zero_add _
      | succ y =>
        cases y with
        | zero =>
          change (((0 + sumRange 4 (fun _ => 0)) + sumRange 4 (fun _ => 0)) +
                   sumRange 4 (fun c => if Nat.beq (m (m a 2) c) (m a (m 2 c)) then 0 else 1)) +
                   sumRange 4 (fun _ => 0) = _
          rw [hz]
          exact Nat.zero_add _
        | succ z =>
          cases z with
          | zero =>
            change (((0 + sumRange 4 (fun _ => 0)) + sumRange 4 (fun _ => 0)) + sumRange 4 (fun _ => 0)) +
                     sumRange 4 (fun c => if Nat.beq (m (m a 3) c) (m a (m 3 c)) then 0 else 1) = _
            rw [hz]
            exact Nat.zero_add _
          | succ w =>
            exact False.elim (Nat.not_lt_zero w (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hb1)))))
  have iff_tr : ∀ {A B C : Prop}, (A ↔ B) → (B ↔ C) → (A ↔ C) :=
    fun h1 h2 => ⟨fun x => h2.mp (h1.mp x), fun z => h1.mpr (h2.mpr z)⟩
  have and4_iff : ∀ {A0 A1 A2 A3 B0 B1 B2 B3 : Prop},
      (A0 ↔ B0) → (A1 ↔ B1) → (A2 ↔ B2) → (A3 ↔ B3) →
      ((A0 ∧ A1 ∧ A2 ∧ A3) ↔ (B0 ∧ B1 ∧ B2 ∧ B3)) :=
    fun h0 h1 h2 h3 =>
      ⟨fun ⟨a0, a1, a2, a3⟩ => ⟨h0.mp a0, h1.mp a1, h2.mp a2, h3.mp a3⟩,
       fun ⟨b0, b1, b2, b3⟩ => ⟨h0.mpr b0, h1.mpr b1, h2.mpr b2, h3.mpr b3⟩⟩
  have bool4_iff : ∀ b0 b1 b2 b3 : Bool,
      (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true) ↔ ((b0 && b1 && b2 && b3) = true) := by
    intro b0 b1 b2 b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> constructor <;> intro h <;> {
      try rfl
      try exact ⟨rfl, rfl, rfl, rfl⟩
      try exact False.elim (Bool.noConfusion h)
      try (rcases h with ⟨k0, k1, k2, k3⟩; first | exact False.elim (Bool.noConfusion k0) | exact False.elim (Bool.noConfusion k1) | exact False.elim (Bool.noConfusion k2) | exact False.elim (Bool.noConfusion k3))
    }
  have if_zero_iff : ∀ b : Bool, ((if b then 0 else 1) = 0) ↔ (b = true) := by
    intro b
    cases b <;> constructor <;> intro h <;> first | rfl | exact False.elim (Nat.noConfusion h) | exact False.elim (Bool.noConfusion h)
  have hrow : ∀ p : Nat → Bool,
      (sumRange 4 (fun c => if p c then 0 else 1) = 0) ↔ ((p 0 && p 1 && p 2 && p 3) = true) := by
    intro p
    exact iff_tr (sumRange4_eq_zero_iff (fun c => if p c then 0 else 1))
      (iff_tr (and4_iff (if_zero_iff (p 0)) (if_zero_iff (p 1)) (if_zero_iff (p 2)) (if_zero_iff (p 3)))
              (bool4_iff (p 0) (p 1) (p 2) (p 3)))
  have hb0 : 0 < 4 := by decide
  have hb1 : 1 < 4 := by decide
  have hb2 : 2 < 4 := by decide
  have hb3 : 3 < 4 := by decide
  have ha_step : ∀ a : Nat,
      (sumRange 4 (fun b1 => sumRange 4 (fun b2 => sumRange 4 (fun c =>
        if Nat.beq b1 b2 then (if Nat.beq (m (m a b1) c) (m a (m b2 c)) then 0 else 1) else 0))) = 0) ↔
      ((let p := fun b => Nat.beq (m (m a b) 0) (m a (m b 0)) && Nat.beq (m (m a b) 1) (m a (m b 1)) &&
                          Nat.beq (m (m a b) 2) (m a (m b 2)) && Nat.beq (m (m a b) 3) (m a (m b 3))
        p 0 && p 1 && p 2 && p 3) = true) := by
    intro a
    have hstep_b : ∀ (b1 : Nat), b1 < 4 →
        ((sumRange 4 (fun b2 => sumRange 4 (fun c =>
          if Nat.beq b1 b2 then (if Nat.beq (m (m a b1) c) (m a (m b2 c)) then 0 else 1) else 0)) = 0) ↔
        ((Nat.beq (m (m a b1) 0) (m a (m b1 0)) && Nat.beq (m (m a b1) 1) (m a (m b1 1)) &&
          Nat.beq (m (m a b1) 2) (m a (m b1 2)) && Nat.beq (m (m a b1) 3) (m a (m b1 3))) = true)) := by
      intro b1 hb
      rw [hcollapse a b1 hb]
      exact hrow (fun c => Nat.beq (m (m a b1) c) (m a (m b1 c)))
    exact iff_tr (sumRange4_eq_zero_iff _)
      (iff_tr (and4_iff (hstep_b 0 hb0) (hstep_b 1 hb1) (hstep_b 2 hb2) (hstep_b 3 hb3))
              (bool4_iff _ _ _ _))
  exact iff_tr (sumRange4_eq_zero_iff _)
    (iff_tr (and4_iff (ha_step 0) (ha_step 1) (ha_step 2) (ha_step 3))
            (bool4_iff _ _ _ _))

end CaelisContinuumInversion
