/-
  ContinuumExtranumeric.lean
  Pure-Init Lean 4.36.0 Theory for EXP-CONTSPH-V1 (Continuum-SiliSphere)
  Zero Mathlib, zero external packages, zero sorry, zero axiom,
  literal [] axiom set on every public theorem.
  Ready for Foundation-0/ground0.
-/

namespace ContinuumExtranumeric

/-! =========================================================================
    SECTION 0: AXIOM-FREE ARITHMETIC, VECTORS, MATRICES, AND FINITE SUMS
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

theorem matVec_spike (d k : Nat) (hk : k < d) (M : Mat) (c : Int) (i : Nat) :
    matVec d M (spikeVec k c) i = M i k * c := by
  unfold matVec spikeVec
  have h1 : finSum d (fun j => M i j * (if Nat.beq j k then c else 0)) =
            finSum d (fun j => if Nat.beq j k then M i k * c else 0) := by
    apply finSum_ext
    intro j _
    cases hb : Nat.beq j k with
    | false => exact imul_zero (M i j)
    | true =>
      rw [nat_beq_true_eq_af hb]
      rfl
  rw [h1, finSum_delta d k hk (M i k * c)]

theorem spikeVec_normSq (d k : Nat) (hk : k < d) (c : Int) :
    normSq d (spikeVec k c) = c * c := by
  unfold normSq dot spikeVec
  have h1 : finSum d (fun i => (if Nat.beq i k then c else 0) * (if Nat.beq i k then c else 0)) =
            finSum d (fun i => if Nat.beq i k then c * c else 0) := by
    apply finSum_ext
    intro i _
    cases Nat.beq i k <;> rfl
  rw [h1, finSum_delta d k hk (c * c)]


/-! =========================================================================
    SECTION 1: GAUGE-GROUP ACTION & EXTRANUMERIC INVARIANT QUOTIENT (G_gauge)
    ========================================================================= -/

structure GaugeAction (G X : Type) where
  idEl : G
  comp : G → G → G
  inv : G → G
  act : G → X → X
  act_id : ∀ x : X, act idEl x = x
  act_comp : ∀ (g h : G) (x : X), act (comp g h) x = act g (act h x)
  act_inv_left : ∀ (g : G) (x : X), act (inv g) (act g x) = x
  act_inv_right : ∀ (g : G) (x : X), act g (act (inv g) x) = x

def SameOrbit {G X : Type} (A : GaugeAction G X) (x y : X) : Prop :=
  ∃ g : G, A.act g x = y

def IsGaugeInvariant {G X Y : Type} (A : GaugeAction G X) (f : X → Y) : Prop :=
  ∀ (g : G) (x : X), f (A.act g x) = f x

def IsGaugeEquivariant {G X Z : Type} (A1 : GaugeAction G X) (A2 : GaugeAction G Z) (T : X → Z) : Prop :=
  ∀ (g : G) (x : X), T (A1.act g x) = A2.act g (T x)

def IsGaugeQuotient {G X Q : Type} (A : GaugeAction G X) (q : X → Q) : Prop :=
  IsGaugeInvariant A q ∧
  (∀ x y : X, q x = q y → SameOrbit A x y) ∧
  (∀ u : Q, ∃ x : X, q x = u)

theorem sameOrbit_refl {G X : Type} (A : GaugeAction G X) (x : X) : SameOrbit A x x :=
  ⟨A.idEl, A.act_id x⟩

theorem sameOrbit_symm {G X : Type} (A : GaugeAction G X) {x y : X} (h : SameOrbit A x y) :
    SameOrbit A y x := by
  rcases h with ⟨g, hg⟩
  refine ⟨A.inv g, ?_⟩
  rw [← hg]
  exact A.act_inv_left g x

theorem sameOrbit_trans {G X : Type} (A : GaugeAction G X) {x y z : X}
    (h1 : SameOrbit A x y) (h2 : SameOrbit A y z) : SameOrbit A x z := by
  rcases h1 with ⟨g1, hg1⟩
  rcases h2 with ⟨g2, hg2⟩
  refine ⟨A.comp g2 g1, ?_⟩
  rw [A.act_comp, hg1, hg2]

theorem gauge_invariant_sameOrbit_eq {G X Y : Type} {A : GaugeAction G X} {f : X → Y}
    (hf : IsGaugeInvariant A f) {x y : X} (horb : SameOrbit A x y) : f x = f y := by
  rcases horb with ⟨g, hg⟩
  rw [← hg]
  exact (hf g x).symm

theorem gauge_invariant_zero_orbit_drift {G X Y : Type} {A : GaugeAction G X} {f : X → Y}
    (hf : IsGaugeInvariant A f) (g1 g2 : G) (x : X) :
    f (A.act g1 x) = f (A.act g2 x) := by
  rw [hf g1 x, hf g2 x]

theorem gauge_invariant_comp {G X Y Z : Type} {A : GaugeAction G X} {f : X → Y}
    (hf : IsGaugeInvariant A f) (k : Y → Z) :
    IsGaugeInvariant A (fun x => k (f x)) := by
  intro g x
  exact congrArg k (hf g x)

theorem gauge_equivariant_comp_invariant {G X Z Y : Type}
    {A1 : GaugeAction G X} {A2 : GaugeAction G Z} {T : X → Z} {f : Z → Y}
    (hT : IsGaugeEquivariant A1 A2 T) (hf : IsGaugeInvariant A2 f) :
    IsGaugeInvariant A1 (fun x => f (T x)) := by
  intro g x
  show f (T (A1.act g x)) = f (T x)
  rw [hT g x, hf g (T x)]

theorem gauge_equivariant_comp {G X Z W : Type}
    {A1 : GaugeAction G X} {A2 : GaugeAction G Z} {A3 : GaugeAction G W}
    {T1 : X → Z} {T2 : Z → W}
    (h1 : IsGaugeEquivariant A1 A2 T1) (h2 : IsGaugeEquivariant A2 A3 T2) :
    IsGaugeEquivariant A1 A3 (fun x => T2 (T1 x)) := by
  intro g x
  show T2 (T1 (A1.act g x)) = A3.act g (T2 (T1 x))
  rw [h1 g x, h2 g (T1 x)]

theorem gauge_equivariant_id {G X : Type} (A : GaugeAction G X) :
    IsGaugeEquivariant A A (fun x => x) := fun _ _ => rfl

def iterMap {X : Type} : Nat → (X → X) → X → X
  | 0, _, x => x
  | n + 1, T, x => T (iterMap n T x)

theorem gauge_equivariant_iter {G X : Type} {A : GaugeAction G X} {T : X → X}
    (hT : IsGaugeEquivariant A A T) (n : Nat) :
    IsGaugeEquivariant A A (iterMap n T) := by
  induction n with
  | zero => exact gauge_equivariant_id A
  | succ n ih =>
    intro g x
    show T (iterMap n T (A.act g x)) = A.act g (T (iterMap n T x))
    rw [ih g x, hT g (iterMap n T x)]

theorem quotient_comp_invariant {G X Q Y : Type} {A : GaugeAction G X} {q : X → Q}
    (hq : IsGaugeQuotient A q) (h : Q → Y) :
    IsGaugeInvariant A (fun x => h (q x)) :=
  gauge_invariant_comp hq.1 h

theorem quotient_factor_unique {G X Q Y : Type} {A : GaugeAction G X} {q : X → Q}
    (hq : IsGaugeQuotient A q) {f : X → Y} {h1 h2 : Q → Y}
    (hf1 : ∀ x, f x = h1 (q x)) (hf2 : ∀ x, f x = h2 (q x)) :
    ∀ u : Q, h1 u = h2 u := by
  intro u
  rcases hq.2.2 u with ⟨x, hx⟩
  rw [← hx, ← hf1 x, ← hf2 x]

theorem quotient_universality_constructive {G X Q Y : Type} {A : GaugeAction G X}
    {q : X → Q} (hq : IsGaugeQuotient A q) (sec : Q → X) (hsec : ∀ u : Q, q (sec u) = u)
    (f : X → Y) :
    IsGaugeInvariant A f ↔
    (∃ h : Q → Y, (∀ x : X, f x = h (q x)) ∧ (∀ h' : Q → Y, (∀ x : X, f x = h' (q x)) → ∀ u : Q, h' u = h u)) := by
  constructor
  · intro hf
    exists (fun u => f (sec u))
    constructor
    · intro x
      have hqEq : q x = q (sec (q x)) := (hsec (q x)).symm
      exact gauge_invariant_sameOrbit_eq hf (hq.2.1 x (sec (q x)) hqEq)
    · intro h' hh' u
      have h1 : f (sec u) = h' (q (sec u)) := hh' (sec u)
      rw [hsec u] at h1
      exact h1.symm
  · intro hfac
    rcases hfac with ⟨h, hh, _⟩
    intro g x
    rw [hh (A.act g x), hh x, hq.1 g x]

theorem orbit_distinction_implies_non_orbit {G X Y : Type} {A : GaugeAction G X} {f : X → Y}
    (hf : IsGaugeInvariant A f) {x y : X} (hne : f x ≠ f y) :
    ¬ SameOrbit A x y := by
  intro horb
  exact hne (gauge_invariant_sameOrbit_eq hf horb)

theorem reynolds_two_point_involution_invariant {X : Type} (inv : X → X)
    (hinv : ∀ x, inv (inv x) = x) (f : X → Int) (x : X) :
    f (inv x) + f (inv (inv x)) = f x + f (inv x) := by
  rw [hinv x, iadd_comm]

def signGaugeAct (g : Bool) (x : Int) : Int := if g then -x else x

def signGaugeAction : GaugeAction Bool Int where
  idEl := false
  comp := fun g h => xor g h
  inv := fun g => g
  act := signGaugeAct
  act_id := fun _ => rfl
  act_comp := by
    intro g h x
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · show x = -(-x)
      exact (ineg_neg x).symm
  act_inv_left := by
    intro g x
    cases g
    · rfl
    · show -(-x) = x
      exact ineg_neg x
  act_inv_right := by
    intro g x
    cases g
    · rfl
    · show -(-x) = x
      exact ineg_neg x

theorem signGauge_sq_invariant : IsGaugeInvariant signGaugeAction (fun x => x * x) := by
  intro g x
  cases g
  · rfl
  · show (-x) * (-x) = x * x
    rw [ineg_mul, imul_neg, ineg_neg]

structure SignedTri where
  s01 : Int
  s12 : Int
  s20 : Int

structure SwitchZ2 where
  v0 : Bool
  v1 : Bool
  v2 : Bool

def boolSign (b : Bool) : Int := if b then -1 else 1

theorem boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> rfl

theorem boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> rfl

def switchTriAct (g : SwitchZ2) (t : SignedTri) : SignedTri :=
  { s01 := boolSign g.v0 * t.s01 * boolSign g.v1
    s12 := boolSign g.v1 * t.s12 * boolSign g.v2
    s20 := boolSign g.v2 * t.s20 * boolSign g.v0 }

def switchTriAction : GaugeAction SwitchZ2 SignedTri where
  idEl := ⟨false, false, false⟩
  comp := fun g h => ⟨xor g.v0 h.v0, xor g.v1 h.v1, xor g.v2 h.v2⟩
  inv := fun g => g
  act := switchTriAct
  act_id := by
    intro t
    cases t with
    | mk a b c =>
      show SignedTri.mk (1 * a * 1) (1 * b * 1) (1 * c * 1) = SignedTri.mk a b c
      rw [ione_mul, imul_one, ione_mul, imul_one, ione_mul, imul_one]
  act_comp := by
    intro g h t
    cases g with
    | mk g0 g1 g2 =>
      cases h with
      | mk h0 h1 h2 =>
        cases t with
        | mk a b c =>
          unfold switchTriAct
          have step : ∀ (u1 u2 w1 w2 x : Int),
              (u1 * u2) * x * (w1 * w2) = u1 * (u2 * x * w2) * w1 := by
            intro u1 u2 w1 w2 x
            rw [imul_assoc u1 u2 x, imul_assoc u1 (u2 * x) (w1 * w2)]
            rw [imul_comm w1 w2, ← imul_assoc (u2 * x) w2 w1, ← imul_assoc u1 (u2 * x * w2) w1]
          rw [boolSign_xor g0 h0, boolSign_xor g1 h1, boolSign_xor g2 h2]
          rw [step, step, step]
  act_inv_left := by
    intro g t
    cases g with
    | mk g0 g1 g2 =>
      cases t with
      | mk a b c =>
        unfold switchTriAct
        have step : ∀ (u w : Bool) (x : Int),
            boolSign u * (boolSign u * x * boolSign w) * boolSign w = x := by
          intro u w x
          rw [← imul_assoc (boolSign u) (boolSign u * x) (boolSign w)]
          rw [← imul_assoc (boolSign u) (boolSign u) x, boolSign_sq u, ione_mul]
          rw [imul_assoc x (boolSign w) (boolSign w), boolSign_sq w, imul_one]
        rw [step, step, step]
  act_inv_right := by
    intro g t
    cases g with
    | mk g0 g1 g2 =>
      cases t with
      | mk a b c =>
        unfold switchTriAct
        have step : ∀ (u w : Bool) (x : Int),
            boolSign u * (boolSign u * x * boolSign w) * boolSign w = x := by
          intro u w x
          rw [← imul_assoc (boolSign u) (boolSign u * x) (boolSign w)]
          rw [← imul_assoc (boolSign u) (boolSign u) x, boolSign_sq u, ione_mul]
          rw [imul_assoc x (boolSign w) (boolSign w), boolSign_sq w, imul_one]
        rw [step, step, step]


/-! =========================================================================
    SECTION 2: DISCRETE-TOKENIZATION & FIXED-GRID ALIASING OBSTRUCTIONS
    ========================================================================= -/

structure TwoDigitToken where
  dHigh : Nat
  dLow : Nat

def radixSlice2 (base n : Nat) : TwoDigitToken :=
  ⟨n / base, n % base⟩

theorem radix_token_drift_10_vs_3 : radixSlice2 10 12 ≠ radixSlice2 3 12 := by
  intro h
  have h1 : (radixSlice2 10 12).dHigh = (radixSlice2 3 12).dHigh := congrArg TwoDigitToken.dHigh h
  exact Nat.noConfusion (Nat.succ.inj h1)

theorem radix_token_drift_10_vs_7 : radixSlice2 10 14 ≠ radixSlice2 7 14 := by
  intro h
  have h1 : (radixSlice2 10 14).dHigh = (radixSlice2 7 14).dHigh := congrArg TwoDigitToken.dHigh h
  exact Nat.noConfusion (Nat.succ.inj h1)

theorem radix_token_drift_10_vs_13 : radixSlice2 10 13 ≠ radixSlice2 13 13 := by
  intro h
  have h1 : (radixSlice2 10 13).dLow = (radixSlice2 13 13).dLow := congrArg TwoDigitToken.dLow h
  exact Nat.noConfusion h1

theorem radix_token_drift_2_vs_7 : radixSlice2 2 5 ≠ radixSlice2 7 5 := by
  intro h
  have h1 : (radixSlice2 2 5).dHigh = (radixSlice2 7 5).dHigh := congrArg TwoDigitToken.dHigh h
  exact Nat.noConfusion h1

theorem radix_cross_base_exact_alias_10_7 : radixSlice2 10 13 = radixSlice2 7 10 := rfl
theorem radix_cross_base_exact_alias_10_3 : radixSlice2 10 12 = radixSlice2 3 5 := rfl
theorem radix_cross_base_exact_alias_10_13 : radixSlice2 10 12 = radixSlice2 13 15 := rfl

theorem radix_slicing_aliasing_dichotomy_base7 {Y : Type} (dec : TwoDigitToken → Y)
    (h_sep : dec (radixSlice2 10 13) ≠ dec (radixSlice2 10 10)) :
    dec (radixSlice2 7 10) ≠ dec (radixSlice2 10 10) := by
  rw [← radix_cross_base_exact_alias_10_7]
  exact h_sep

theorem radix_slicing_aliasing_dichotomy_base3 {Y : Type} (dec : TwoDigitToken → Y)
    (h_sep : dec (radixSlice2 10 12) ≠ dec (radixSlice2 10 5)) :
    dec (radixSlice2 3 5) ≠ dec (radixSlice2 10 5) := by
  rw [← radix_cross_base_exact_alias_10_3]
  exact h_sep

theorem radix_slicing_aliasing_dichotomy_base13 {Y : Type} (dec : TwoDigitToken → Y)
    (h_sep : dec (radixSlice2 10 12) ≠ dec (radixSlice2 10 15)) :
    dec (radixSlice2 13 15) ≠ dec (radixSlice2 10 15) := by
  rw [← radix_cross_base_exact_alias_10_13]
  exact h_sep

theorem radix_zero_drift_forces_collapse {Y : Type} (dec : TwoDigitToken → Y)
    (h_nodrift : dec (radixSlice2 7 10) = dec (radixSlice2 10 10)) :
    dec (radixSlice2 10 13) = dec (radixSlice2 10 10) := by
  rw [radix_cross_base_exact_alias_10_7]
  exact h_nodrift

def gridBucket (step x : Nat) : Nat :=
  if Nat.blt x step then 0 else x / step

theorem gridBucket_eq_zero_of_lt {step x : Nat} (h : x < step) : gridBucket step x = 0 := by
  unfold gridBucket
  rw [nat_blt_of_lt_af h]
  rfl

theorem gridBucket_scale_collision_witness : gridBucket 10 1 = gridBucket 10 2 := rfl

theorem gridBucket_scale_separation_at_10x :
    gridBucket 10 (10 * 1) ≠ gridBucket 10 (10 * 2) := by
  intro h
  have h1 : (1 : Nat) = 2 := h
  exact Nat.noConfusion (Nat.succ.inj h1)

theorem fixed_grid_scale_obstruction_step2 {Y : Type} (step : Nat) (hstep : 2 ≤ step)
    (dec : Nat → Nat → Y)
    (h_scale_inv : ∀ (s x y : Nat), 0 < s →
      dec (gridBucket step (s * x)) (gridBucket step (s * y)) =
      dec (gridBucket step x) (gridBucket step y)) :
    dec (gridBucket step 0) (gridBucket step step) =
    dec (gridBucket step 0) (gridBucket step 0) := by
  have hlt1 : 1 < step := hstep
  have hpos : 0 < step := Nat.lt_trans (Nat.zero_lt_succ 0) hlt1
  have hb0 : gridBucket step 0 = 0 := gridBucket_eq_zero_of_lt hpos
  have hb1 : gridBucket step 1 = 0 := gridBucket_eq_zero_of_lt hlt1
  have hA := h_scale_inv step 0 1 hpos
  rw [Nat.mul_zero, Nat.mul_one, hb0, hb1] at hA
  rw [hb0]
  exact hA

theorem fixed_grid_ratio_obstruction_step3 {Y : Type} (step : Nat) (hstep : 3 ≤ step)
    (dec : Nat → Nat → Y)
    (h_scale_inv : ∀ (s x y : Nat), 0 < s →
      dec (gridBucket step (s * x)) (gridBucket step (s * y)) =
      dec (gridBucket step x) (gridBucket step y)) :
    dec (gridBucket step step) (gridBucket step (2 * step)) =
    dec (gridBucket step step) (gridBucket step step) := by
  have hlt2 : 2 < step := hstep
  have hlt1 : 1 < step := Nat.lt_trans (Nat.lt_succ_self 1) hlt2
  have hpos : 0 < step := Nat.lt_trans (Nat.zero_lt_succ 0) hlt1
  have hb1 : gridBucket step 1 = 0 := gridBucket_eq_zero_of_lt hlt1
  have hb2 : gridBucket step 2 = 0 := gridBucket_eq_zero_of_lt hlt2
  have hA := h_scale_inv step 1 2 hpos
  have hB := h_scale_inv step 1 1 hpos
  rw [Nat.mul_one, Nat.mul_comm step 2, hb1, hb2] at hA
  rw [Nat.mul_one, hb1] at hB
  rw [hA, ← hB]

theorem fixed_grid_monotone_cubic_warp_drift :
    gridBucket 10 (2 * 2 * 2) ≠ gridBucket 10 (3 * 3 * 3) := by
  intro h
  exact Nat.noConfusion h

theorem fixed_grid_monotone_warp_breaks_invariance {Y : Type} (dec : Nat → Y)
    (h_sep : dec (gridBucket 10 27) ≠ dec (gridBucket 10 3)) :
    dec (gridBucket 10 (3 * 3 * 3)) ≠ dec (gridBucket 10 3) := h_sep

theorem nat_pigeonhole_aliasing_2_to_1 (f : Nat → Nat)
    (h0 : f 0 < 1) (h1 : f 1 < 1) : f 0 = f 1 := by
  have e0 : f 0 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
  have e1 : f 1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h1)
  rw [e0, e1]

theorem nat_pigeonhole_aliasing_3_to_2 (f : Nat → Nat)
    (h0 : f 0 < 2) (h1 : f 1 < 2) (h2 : f 2 < 2) :
    f 0 = f 1 ∨ f 0 = f 2 ∨ f 1 = f 2 := by
  cases hf0 : f 0 with
  | zero =>
    cases hf1 : f 1 with
    | zero => exact Or.inl rfl
    | succ a =>
      rw [hf1] at h1
      have ha : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h1))
      cases hf2 : f 2 with
      | zero => exact Or.inr (Or.inl rfl)
      | succ b =>
        rw [hf2] at h2
        have hb : b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h2))
        rw [ha, hb]
        exact Or.inr (Or.inr rfl)
  | succ c =>
    rw [hf0] at h0
    have hc : c = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h0))
    cases hf1 : f 1 with
    | zero =>
      cases hf2 : f 2 with
      | zero => exact Or.inr (Or.inr rfl)
      | succ b =>
        rw [hf2] at h2
        have hb : b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h2))
        rw [hc, hb]
        exact Or.inr (Or.inl rfl)
    | succ a =>
      rw [hf1] at h1
      have ha : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ h1))
      rw [hc, ha]
      exact Or.inl rfl

theorem finite_token_bucket_aliasing_obstruction {Y : Type}
    (enc : Nat → Nat) (dec : Nat → Y)
    (h0 : enc 0 < 2) (h1 : enc 1 < 2) (h2 : enc 2 < 2) :
    dec (enc 0) = dec (enc 1) ∨ dec (enc 0) = dec (enc 2) ∨ dec (enc 1) = dec (enc 2) := by
  cases nat_pigeonhole_aliasing_3_to_2 enc h0 h1 h2 with
  | inl e01 => exact Or.inl (congrArg dec e01)
  | inr hr =>
    cases hr with
    | inl e02 => exact Or.inr (Or.inl (congrArg dec e02))
    | inr e12 => exact Or.inr (Or.inr (congrArg dec e12))


/-! =========================================================================
    SECTION 3: SPHERICAL / RELATIONAL GAUGE-EQUIVARIANT OPERATORS (SILISPHERE)
    ========================================================================= -/

/- 3A. Rational Cayley Orthogonal, Cayley-SU(2), and Skew-Symmetric Woodbury -/

def cayley2DX (a b x y : Int) : Int := (a * a - b * b) * x - (2 * (a * b)) * y
def cayley2DY (a b x y : Int) : Int := (2 * (a * b)) * x + (a * a - b * b) * y

theorem pythagorean_cayley_id (a b : Int) :
    (a * a - b * b) * (a * a - b * b) + (2 * (a * b)) * (2 * (a * b)) =
    (a * a + b * b) * (a * a + b * b) := by
  have h4 : (2 * (a * b)) * (2 * (a * b)) = 4 * ((a * a) * (b * b)) := by
    rw [imul_four_swap 2 (a * b) 2 (a * b), imul_four_swap a b a b]
    rfl
  rw [h4]
  exact i_sub_sq_add_4mul (a * a) (b * b)

theorem cayley2D_normSq_exact (a b x y : Int) :
    cayley2DX a b x y * cayley2DX a b x y + cayley2DY a b x y * cayley2DY a b x y =
    ((a * a + b * b) * (a * a + b * b)) * (x * x + y * y) := by
  unfold cayley2DX cayley2DY
  rw [i_brahmagupta (a * a - b * b) (2 * (a * b)) x y, pythagorean_cayley_id a b]

theorem rot2D_dot_algebra (p q x1 y1 x2 y2 : Int) :
    (p * x1 - q * y1) * (p * x2 - q * y2) + (q * x1 + p * y1) * (q * x2 + p * y2) =
    (p * p + q * q) * (x1 * x2 + y1 * y2) := by
  rw [isub_mul, imul_sub, imul_sub, iadd_mul, imul_add, imul_add]
  rw [isub_eq, isub_eq, isub_eq, ineg_add, ineg_neg]
  have hc1 : (p * x1) * (q * y2) = (q * x1) * (p * y2) := by
    rw [imul_four_swap p x1 q y2, imul_four_swap q x1 p y2, imul_comm p q]
  have hc2 : (q * y1) * (p * x2) = (p * y1) * (q * x2) := by
    rw [imul_four_swap q y1 p x2, imul_four_swap p y1 q x2, imul_comm q p]
  rw [hc1, hc2]
  rw [iadd_four_swap ((p * x1) * (p * x2)) (-(q * x1 * (p * y2))) (-(p * y1 * (q * x2))) ((q * y1) * (q * y2))]
  rw [iadd_four_swap ((q * x1) * (q * x2)) ((q * x1) * (p * y2)) ((p * y1) * (q * x2)) ((p * y1) * (p * y2))]
  rw [iadd_four_swap ((p * x1) * (p * x2) + -(p * y1 * (q * x2))) (-(q * x1 * (p * y2)) + (q * y1) * (q * y2))
                     ((q * x1) * (q * x2) + (p * y1) * (q * x2)) ((q * x1) * (p * y2) + (p * y1) * (p * y2))]
  rw [iadd_four_swap ((p * x1) * (p * x2)) (-(p * y1 * (q * x2))) ((q * x1) * (q * x2)) ((p * y1) * (q * x2))]
  rw [iadd_neg_left, iadd_zero]
  rw [iadd_comm (-(q * x1 * (p * y2))) ((q * y1) * (q * y2))]
  rw [iadd_four_swap ((q * y1) * (q * y2)) (-(q * x1 * (p * y2))) ((q * x1) * (p * y2)) ((p * y1) * (p * y2))]
  rw [← iadd_assoc ((q * y1) * (q * y2) + (q * x1) * (p * y2)) (-(q * x1 * (p * y2))) ((p * y1) * (p * y2))]
  rw [iadd_assoc ((q * y1) * (q * y2)) ((q * x1) * (p * y2)) (-(q * x1 * (p * y2)))]
  rw [iadd_neg_right, iadd_zero]
  rw [imul_four_swap p x1 p x2, imul_four_swap q x1 q x2, imul_four_swap q y1 q y2, imul_four_swap p y1 p y2]
  rw [iadd_comm (q * q * (y1 * y2)) (p * p * (y1 * y2))]
  rw [← iadd_mul (p * p) (q * q) (x1 * x2), ← iadd_mul (p * p) (q * q) (y1 * y2), ← imul_add]

theorem cayley2D_dot_exact (a b x1 y1 x2 y2 : Int) :
    cayley2DX a b x1 y1 * cayley2DX a b x2 y2 + cayley2DY a b x1 y1 * cayley2DY a b x2 y2 =
    ((a * a + b * b) * (a * a + b * b)) * (x1 * x2 + y1 * y2) := by
  unfold cayley2DX cayley2DY
  rw [rot2D_dot_algebra (a * a - b * b) (2 * (a * b)) x1 y1 x2 y2, pythagorean_cayley_id a b]

/- 4D Quaternionic Cayley-SU(2) (matching modeling_silisphere_v2.py:290) -/
structure QuatZ where
  q0 : Int
  q1 : Int
  q2 : Int
  q3 : Int

def quatNormSq (q : QuatZ) : Int :=
  q.q0 * q.q0 + q.q1 * q.q1 + q.q2 * q.q2 + q.q3 * q.q3

def cayleySU2Den (w1 w2 w3 : Int) : Int :=
  1 + (w1 * w1 + w2 * w2 + w3 * w3)

def cayleySU2Num (w1 w2 w3 : Int) : QuatZ :=
  { q0 := 1 - (w1 * w1 + w2 * w2 + w3 * w3)
    q1 := 2 * w1
    q2 := 2 * w2
    q3 := 2 * w3 }

theorem cayleySU2Den_ge_one (w1 w2 w3 : Int) : 1 ≤ cayleySU2Den w1 w2 w3 := by
  unfold cayleySU2Den
  have h12 := iadd_le_iadd_af (isq_nonneg_af w1) (isq_nonneg_af w2)
  rw [iadd_zero] at h12
  have h123 := iadd_le_iadd_af h12 (isq_nonneg_af w3)
  rw [iadd_zero] at h123
  have hres := iadd_le_iadd_af (ile_refl_af 1) h123
  rw [iadd_zero] at hres
  exact hres

theorem cayleySU2_unit_norm_exact (w1 w2 w3 : Int) :
    quatNormSq (cayleySU2Num w1 w2 w3) = cayleySU2Den w1 w2 w3 * cayleySU2Den w1 w2 w3 := by
  unfold quatNormSq cayleySU2Num cayleySU2Den
  have h1 : (2 * w1) * (2 * w1) = 4 * (w1 * w1) := by
    rw [imul_four_swap 2 w1 2 w1]
    rfl
  have h2 : (2 * w2) * (2 * w2) = 4 * (w2 * w2) := by
    rw [imul_four_swap 2 w2 2 w2]
    rfl
  have h3 : (2 * w3) * (2 * w3) = 4 * (w3 * w3) := by
    rw [imul_four_swap 2 w3 2 w3]
    rfl
  rw [h1, h2, h3]
  rw [iadd_assoc ((1 - (w1 * w1 + w2 * w2 + w3 * w3)) * (1 - (w1 * w1 + w2 * w2 + w3 * w3))) (4 * (w1 * w1)) (4 * (w2 * w2))]
  rw [iadd_assoc ((1 - (w1 * w1 + w2 * w2 + w3 * w3)) * (1 - (w1 * w1 + w2 * w2 + w3 * w3))) (4 * (w1 * w1) + 4 * (w2 * w2)) (4 * (w3 * w3))]
  rw [← imul_add 4 (w1 * w1) (w2 * w2), ← imul_add 4 (w1 * w1 + w2 * w2) (w3 * w3)]
  have h1s : 4 * (1 * (w1 * w1 + w2 * w2 + w3 * w3)) = 4 * (w1 * w1 + w2 * w2 + w3 * w3) := by rw [ione_mul]
  rw [← h1s]
  exact i_sub_sq_add_4mul 1 (w1 * w1 + w2 * w2 + w3 * w3)

def quatMul (a b : QuatZ) : QuatZ :=
  { q0 := a.q0 * b.q0 - a.q1 * b.q1 - a.q2 * b.q2 - a.q3 * b.q3
    q1 := a.q0 * b.q1 + a.q1 * b.q0 + a.q2 * b.q3 - a.q3 * b.q2
    q2 := a.q0 * b.q2 - a.q1 * b.q3 + a.q2 * b.q0 + a.q3 * b.q1
    q3 := a.q0 * b.q3 + a.q1 * b.q2 - a.q2 * b.q1 + a.q3 * b.q0 }

def quatConj (q : QuatZ) : QuatZ := ⟨q.q0, -q.q1, -q.q2, -q.q3⟩

theorem quatConj_normSq (q : QuatZ) : quatNormSq (quatConj q) = quatNormSq q := by
  unfold quatNormSq quatConj
  rw [ineg_mul, imul_neg, ineg_neg, ineg_mul, imul_neg, ineg_neg, ineg_mul, imul_neg, ineg_neg]

theorem quatMul_conj_scalar (q : QuatZ) : (quatMul q (quatConj q)).q0 = quatNormSq q := by
  unfold quatMul quatConj quatNormSq
  rw [imul_neg, imul_neg, imul_neg, isub_eq, isub_eq, isub_eq, ineg_neg, ineg_neg, ineg_neg]

theorem quatMul_conj_imag1 (q : QuatZ) : (quatMul q (quatConj q)).q1 = 0 := by
  cases q with
  | mk a b c d =>
    show a * -b + b * a + c * -d - d * -c = 0
    rw [imul_neg, imul_neg, imul_neg, imul_comm b a, iadd_neg_left, izero_add]
    rw [isub_eq, ineg_neg, imul_comm d c, iadd_neg_left]

theorem quatMul_conj_imag2 (q : QuatZ) : (quatMul q (quatConj q)).q2 = 0 := by
  cases q with
  | mk a b c d =>
    show a * -c - b * -d + c * a + d * -b = 0
    rw [imul_neg, imul_neg, imul_neg, isub_eq, ineg_neg]
    rw [iadd_assoc (-(a * c)) (b * d) (c * a)]
    rw [iadd_comm (b * d) (c * a), ← iadd_assoc (-(a * c)) (c * a) (b * d)]
    rw [imul_comm c a, iadd_neg_left, izero_add, imul_comm d b, iadd_neg_right]

theorem quatMul_conj_imag3 (q : QuatZ) : (quatMul q (quatConj q)).q3 = 0 := by
  cases q with
  | mk a b c d =>
    show a * -d + b * -c - c * -b + d * a = 0
    rw [imul_neg, imul_neg, imul_neg, isub_eq, ineg_neg]
    rw [iadd_assoc (-(a * d)) (-(b * c)) (c * b)]
    rw [imul_comm c b, iadd_neg_left, iadd_zero, imul_comm d a, iadd_neg_left]

/- Skew-Symmetric Matrix & Arbitrary-Dimension Woodbury-Cayley Exact Norm Preservation -/
def IsSkewSym (d : Nat) (K : Mat) : Prop :=
  ∀ i j : Nat, i < d → j < d → K i j = -(K j i)

def skewRank1 (a b : Vec) : Mat := fun i j => b i * a j - a i * b j

theorem skewRank1_isSkewSym (d : Nat) (a b : Vec) : IsSkewSym d (skewRank1 a b) := by
  intro i j _ _
  unfold skewRank1
  rw [isub_eq, isub_eq, ineg_add, ineg_neg, imul_comm (b j) (a i), imul_comm (a j) (b i), iadd_comm]

theorem skew_quad_eq_neg_self (d : Nat) (K : Mat) (hK : IsSkewSym d K) (x : Vec) :
    dot d x (matVec d K x) = -(dot d x (matVec d K x)) := by
  have hT : dot d (matVec d K x) x = dot d x (matVec d (matT K) x) := dot_matVec_transpose d K x x
  rw [dot_comm] at hT
  have hNeg : dot d x (matVec d (matT K) x) = -(dot d x (matVec d K x)) := by
    unfold dot matVec matT
    rw [← finSum_neg]
    apply finSum_ext
    intro i hi
    rw [← imul_neg, ← finSum_neg]
    apply congrArg (fun t => x i * t)
    apply finSum_ext
    intro j hj
    rw [← ineg_mul, hK j i hj hi]
  exact Eq.trans hT hNeg

theorem i_eq_neg_implies_zero {x : Int} (h : x = -x) : x = 0 := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rw [zdiff_neg] at h
  have hcr : a + a = b + b := zdiff_cross_of_eq h
  have h2a : 2 * a = 2 * b := by
    have ha : 2 * a = a + a := by
      have h2 : (2 : Nat) = 1 + 1 := rfl
      rw [h2, nat_add_mul_af, Nat.one_mul]
    have hb : 2 * b = b + b := by
      have h2 : (2 : Nat) = 1 + 1 := rfl
      rw [h2, nat_add_mul_af, Nat.one_mul]
    rw [ha, hb]
    exact hcr
  have hab : a = b := nat_mul_cancel_pos_af (Nat.zero_lt_succ 1) h2a
  rw [hab]
  exact zdiff_self_zero b

theorem skew_quad_zero (d : Nat) (K : Mat) (hK : IsSkewSym d K) (x : Vec) :
    dot d x (matVec d K x) = 0 :=
  i_eq_neg_implies_zero (skew_quad_eq_neg_self d K hK x)

theorem skewRank1_quad_zero (d : Nat) (a b x : Vec) :
    dot d x (matVec d (skewRank1 a b) x) = 0 :=
  skew_quad_zero d (skewRank1 a b) (skewRank1_isSkewSym d a b) x

/- Arbitrary-Dimension Cayley / Woodbury-Cayley Exact Hypersphere Norm Conservation:
   If (I - K) y = (I + K) x (cleared-denominator implicit midpoint / Cayley transform)
   for ANY skew-symmetric K (including any rank-r Woodbury generator), then normSq d y = normSq d x! -/
theorem cayley_implicit_midpoint_normSq_exact (d : Nat) (K : Mat) (hK : IsSkewSym d K)
    (x y : Vec) (hstep : ∀ i, i < d → y i - matVec d K y i = x i + matVec d K x i) :
    normSq d y = normSq d x := by
  have hdiff : ∀ i, i < d → vecSub y x i = matVec d K (vecAdd y x) i := by
    intro i hi
    have hs := hstep i hi
    rw [matVec_add]
    unfold vecSub
    have h1 : (y i - matVec d K y i) + matVec d K y i = (x i + matVec d K x i) + matVec d K y i :=
      congrArg (fun t => t + matVec d K y i) hs
    rw [isub_eq, iadd_assoc, iadd_neg_left, iadd_zero] at h1
    have h2 : y i - x i = ((x i + matVec d K x i) + matVec d K y i) - x i :=
      congrArg (fun t => t - x i) h1
    rw [isub_eq, isub_eq, iadd_assoc (x i) (matVec d K x i) (matVec d K y i)] at h2
    rw [iadd_comm (x i) (matVec d K x i + matVec d K y i)] at h2
    rw [iadd_assoc (matVec d K x i + matVec d K y i) (x i) (-x i), iadd_neg_right, iadd_zero] at h2
    rw [iadd_comm (matVec d K x i) (matVec d K y i)] at h2
    exact h2
  have hdotEq : dot d (vecAdd y x) (vecSub y x) = dot d (vecAdd y x) (matVec d K (vecAdd y x)) := by
    unfold dot
    apply finSum_ext
    intro i hi
    rw [hdiff i hi]
  rw [normSq_diff_eq_dot_add_sub, skew_quad_zero d K hK (vecAdd y x)] at hdotEq
  exact isub_eq_zero_iff.1 hdotEq

theorem cayley_woodbury_rank1_normSq_exact (d : Nat) (a b x y : Vec)
    (hstep : ∀ i, i < d → y i - matVec d (skewRank1 a b) y i = x i + matVec d (skewRank1 a b) x i) :
    normSq d y = normSq d x :=
  cayley_implicit_midpoint_normSq_exact d (skewRank1 a b) (skewRank1_isSkewSym d a b) x y hstep

/- 3B. Scaled-Orthogonal Matrices, Had4, and Had16 (H_4 ⊗ H_4) Isotropic Mixing -/

def IsScaledOrth (d : Nat) (s : Int) (Q : Mat) : Prop :=
  ∀ i j : Nat, i < d → j < d →
    finSum d (fun k => Q k i * Q k j) = if Nat.beq i j then s else 0

theorem scaled_orth_preserves_dot {d : Nat} {s : Int} {Q : Mat}
    (hQ : IsScaledOrth d s Q) (x y : Vec) :
    dot d (matVec d Q x) (matVec d Q y) = s * dot d x y := by
  unfold dot matVec
  have hL : finSum d (fun k => finSum d (fun i => Q k i * x i) * finSum d (fun j => Q k j * y j)) =
            finSum d (fun k => finSum d (fun i => finSum d (fun j => (Q k i * x i) * (Q k j * y j)))) := by
    apply finSum_ext
    intro k _
    rw [← finSum_scale_right]
    apply finSum_ext
    intro i _
    rw [← finSum_scale]
  rw [hL, finSum_swap d d]
  have hsw : finSum d (fun i => finSum d (fun k => finSum d (fun j => (Q k i * x i) * (Q k j * y j)))) =
             finSum d (fun i => finSum d (fun j => finSum d (fun k => (Q k i * Q k j) * (x i * y j)))) := by
    apply finSum_ext
    intro i _
    rw [finSum_swap d d]
    apply finSum_ext
    intro j _
    apply finSum_ext
    intro k _
    exact imul_four_swap (Q k i) (x i) (Q k j) (y j)
  rw [hsw, ← finSum_scale]
  apply finSum_ext
  intro i hi
  have hinner : finSum d (fun j => finSum d (fun k => (Q k i * Q k j) * (x i * y j))) =
                finSum d (fun j => if Nat.beq j i then s * (x i * y i) else 0) := by
    apply finSum_ext
    intro j hj
    rw [finSum_scale_right, hQ i j hi hj]
    cases hb : Nat.beq i j with
    | false =>
      have hji : Nat.beq j i = false := by
        apply nat_beq_false_of_ne_af
        intro heq
        rw [heq, nat_beq_self_af] at hb
        exact Bool.noConfusion hb
      rw [hji]
      show 0 * (x i * y j) = 0
      exact izero_mul _
    | true =>
      have hij : i = j := nat_beq_true_eq_af hb
      rw [← hij, nat_beq_self_af]
      rfl
  rw [hinner, finSum_delta d i hi (s * (x i * y i))]

theorem scaled_orth_preserves_normSq {d : Nat} {s : Int} {Q : Mat}
    (hQ : IsScaledOrth d s Q) (x : Vec) :
    normSq d (matVec d Q x) = s * normSq d x :=
  scaled_orth_preserves_dot hQ x x

theorem scaled_orth_preserves_cosSq_ratio {d : Nat} {s : Int} {Q : Mat}
    (hQ : IsScaledOrth d s Q) (x y : Vec) :
    dot d (matVec d Q x) (matVec d Q y) * dot d (matVec d Q x) (matVec d Q y) * (normSq d x * normSq d y) =
    dot d x y * dot d x y * (normSq d (matVec d Q x) * normSq d (matVec d Q y)) := by
  rw [scaled_orth_preserves_dot hQ x y, scaled_orth_preserves_normSq hQ x, scaled_orth_preserves_normSq hQ y]
  rw [imul_four_swap s (dot d x y) s (dot d x y), imul_four_swap s (normSq d x) s (normSq d y)]
  rw [imul_assoc (s * s) (dot d x y * dot d x y) (normSq d x * normSq d y)]
  rw [imul_comm (dot d x y * dot d x y) (s * s * (normSq d x * normSq d y))]
  rw [imul_assoc (s * s) (normSq d x * normSq d y) (dot d x y * dot d x y)]
  rw [imul_comm (normSq d x * normSq d y) (dot d x y * dot d x y)]

theorem scaled_orth_comp {d : Nat} {s1 s2 : Int} {Q1 Q2 : Mat}
    (h1 : IsScaledOrth d s1 Q1) (h2 : IsScaledOrth d s2 Q2) :
    IsScaledOrth d (s1 * s2) (matMul d Q1 Q2) := by
  intro i j hi hj
  have hcol : ∀ u : Nat, u < d → ∀ k : Nat, matMul d Q1 Q2 k u = matVec d Q1 (fun r => Q2 r u) k :=
    fun _ _ _ => rfl
  have hdot : finSum d (fun k => matMul d Q1 Q2 k i * matMul d Q1 Q2 k j) =
              dot d (matVec d Q1 (fun r => Q2 r i)) (matVec d Q1 (fun r => Q2 r j)) := rfl
  rw [hdot, scaled_orth_preserves_dot h1]
  unfold dot
  rw [h2 i j hi hj]
  cases Nat.beq i j
  · exact imul_zero s1
  · rfl

/- Exact Had_4 and Had_16 = H_4 ⊗ H_4 Isotropic Mixing Matrices -/
def had2Entry (i j : Nat) : Int :=
  match i % 2, j % 2 with
  | 1, 1 => -1
  | _, _ => 1

def had4Mat (i j : Nat) : Int :=
  had2Entry (i / 2) (j / 2) * had2Entry (i % 2) (j % 2)

def divMod4Aux : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    match divMod4Aux n with
    | (q, 0) => (q, 1)
    | (q, 1) => (q, 2)
    | (q, 2) => (q, 3)
    | (q, _) => (q + 1, 0)

def div4 (n : Nat) : Nat := (divMod4Aux n).1
def mod4 (n : Nat) : Nat := (divMod4Aux n).2

def had16Mat (i j : Nat) : Int :=
  had4Mat (div4 i) (div4 j) * had4Mat (mod4 i) (mod4 j)

theorem had2Entry_sq (i j : Nat) : had2Entry i j * had2Entry i j = 1 := by
  unfold had2Entry
  cases i % 2 with
  | zero => rfl
  | succ a =>
    cases a with
    | zero =>
      cases j % 2 with
      | zero => rfl
      | succ b =>
        cases b <;> rfl
    | succ _ => rfl

theorem had4Mat_sq (i j : Nat) : had4Mat i j * had4Mat i j = 1 := by
  unfold had4Mat
  rw [imul_four_swap, had2Entry_sq, had2Entry_sq]
  rfl

theorem had16Mat_sq (i j : Nat) : had16Mat i j * had16Mat i j = 1 := by
  unfold had16Mat
  rw [imul_four_swap, had4Mat_sq, had4Mat_sq]
  rfl

theorem had4_is_scaled_orth : IsScaledOrth 4 4 had4Mat := by
  intro i j hi hj
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j1 =>
      cases j1 with
      | zero => rfl
      | succ j2 =>
        cases j2 with
        | zero => rfl
        | succ j3 =>
          cases j3 with
          | zero => rfl
          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))))
  | succ i1 =>
    cases i1 with
    | zero =>
      cases j with
      | zero => rfl
      | succ j1 =>
        cases j1 with
        | zero => rfl
        | succ j2 =>
          cases j2 with
          | zero => rfl
          | succ j3 =>
            cases j3 with
            | zero => rfl
            | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))))
    | succ i2 =>
      cases i2 with
      | zero =>
        cases j with
        | zero => rfl
        | succ j1 =>
          cases j1 with
          | zero => rfl
          | succ j2 =>
            cases j2 with
            | zero => rfl
            | succ j3 =>
              cases j3 with
              | zero => rfl
              | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))))
      | succ i3 =>
        cases i3 with
        | zero =>
          cases j with
          | zero => rfl
          | succ j1 =>
            cases j1 with
            | zero => rfl
            | succ j2 =>
              cases j2 with
              | zero => rfl
              | succ j3 =>
                cases j3 with
                | zero => rfl
                | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj)))))
        | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hi)))))

theorem had4_preserves_dot (x y : Vec) :
    dot 4 (matVec 4 had4Mat x) (matVec 4 had4Mat y) = 4 * dot 4 x y :=
  scaled_orth_preserves_dot had4_is_scaled_orth x y

theorem had4_preserves_normSq (x : Vec) :
    normSq 4 (matVec 4 had4Mat x) = 4 * normSq 4 x :=
  scaled_orth_preserves_normSq had4_is_scaled_orth x

theorem had4_spike_coord_sq (k : Nat) (hk : k < 4) (c : Int) (i : Nat) :
    matVec 4 had4Mat (spikeVec k c) i * matVec 4 had4Mat (spikeVec k c) i = c * c := by
  rw [matVec_spike 4 k hk had4Mat c i, imul_four_swap, had4Mat_sq i k, ione_mul]

theorem had4_spike_dispersion_4x (k : Nat) (hk : k < 4) (c : Int) (i : Nat) :
    4 * (matVec 4 had4Mat (spikeVec k c) i * matVec 4 had4Mat (spikeVec k c) i) =
    normSq 4 (matVec 4 had4Mat (spikeVec k c)) := by
  rw [had4_spike_coord_sq k hk c i, had4_preserves_normSq, spikeVec_normSq 4 k hk c]

/- Kronecker factorization of finSum 16 -> finSum 4 of finSum 4 -/
theorem finSum_add_split (a b : Nat) (f : Nat → Int) :
    finSum (a + b) f = finSum a f + finSum b (fun i => f (a + i)) := by
  induction b with
  | zero =>
    rw [Nat.add_zero]
    show finSum a f = finSum a f + 0
    exact (iadd_zero (finSum a f)).symm
  | succ b ih =>
    rw [Nat.add_succ]
    show finSum (a + b) f + f (a + b) = finSum a f + (finSum b (fun i => f (a + i)) + f (a + b))
    rw [ih, iadd_assoc]

theorem finSum_16_eq_4x4 (f : Nat → Int) :
    finSum 16 f = finSum 4 (fun q => finSum 4 (fun r => f (4 * q + r))) := by
  have h1 : finSum 16 f = finSum 12 f + finSum 4 (fun r => f (12 + r)) := finSum_add_split 12 4 f
  have h2 : finSum 12 f = finSum 8 f + finSum 4 (fun r => f (8 + r)) := finSum_add_split 8 4 f
  have h3 : finSum 8 f = finSum 4 f + finSum 4 (fun r => f (4 + r)) := finSum_add_split 4 4 f
  have h4 : finSum 4 f = 0 + finSum 4 (fun r => f (0 + r)) := by
    rw [izero_add]
    exact finSum_ext 4 f (fun r => f (0 + r)) (fun r _ => congrArg f (Nat.zero_add r).symm)
  rw [h1, h2, h3, h4]
  rfl

theorem divMod4Aux_step4 (n q r : Nat) (hr : r < 4) (h : divMod4Aux n = (q, r)) :
    divMod4Aux (n + 4) = (q + 1, r) := by
  cases r with
  | zero =>
    have h1 : divMod4Aux (n + 1) = (q, 1) := by unfold divMod4Aux; rw [h]; rfl
    have h2 : divMod4Aux (n + 2) = (q, 2) := by unfold divMod4Aux; rw [h1]; rfl
    have h3 : divMod4Aux (n + 3) = (q, 3) := by unfold divMod4Aux; rw [h2]; rfl
    unfold divMod4Aux; rw [h3]; rfl
  | succ r1 =>
    cases r1 with
    | zero =>
      have h1 : divMod4Aux (n + 1) = (q, 2) := by unfold divMod4Aux; rw [h]; rfl
      have h2 : divMod4Aux (n + 2) = (q, 3) := by unfold divMod4Aux; rw [h1]; rfl
      have h3 : divMod4Aux (n + 3) = (q + 1, 0) := by unfold divMod4Aux; rw [h2]; rfl
      unfold divMod4Aux; rw [h3]; rfl
    | succ r2 =>
      cases r2 with
      | zero =>
        have h1 : divMod4Aux (n + 1) = (q, 3) := by unfold divMod4Aux; rw [h]; rfl
        have h2 : divMod4Aux (n + 2) = (q + 1, 0) := by unfold divMod4Aux; rw [h1]; rfl
        have h3 : divMod4Aux (n + 3) = (q + 1, 1) := by unfold divMod4Aux; rw [h2]; rfl
        unfold divMod4Aux; rw [h3]; rfl
      | succ r3 =>
        cases r3 with
        | zero =>
          have h1 : divMod4Aux (n + 1) = (q + 1, 0) := by unfold divMod4Aux; rw [h]; rfl
          have h2 : divMod4Aux (n + 2) = (q + 1, 1) := by unfold divMod4Aux; rw [h1]; rfl
          have h3 : divMod4Aux (n + 3) = (q + 1, 2) := by unfold divMod4Aux; rw [h2]; rfl
          unfold divMod4Aux; rw [h3]; rfl
        | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr)))))

theorem divMod4Aux_4q_r (q r : Nat) (hr : r < 4) : divMod4Aux (4 * q + r) = (q, r) := by
  induction q with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    cases r with
    | zero => rfl
    | succ r1 =>
      cases r1 with
      | zero => rfl
      | succ r2 =>
        cases r2 with
        | zero => rfl
        | succ r3 =>
          cases r3 with
          | zero => rfl
          | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hr)))))
  | succ q ih =>
    have hstep : 4 * (q + 1) + r = (4 * q + r) + 4 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc (4 * q) 4 r, Nat.add_comm 4 r, ← Nat.add_assoc]
    rw [hstep]
    exact divMod4Aux_step4 (4 * q + r) q r hr ih

theorem div4_4q_r (q r : Nat) (hr : r < 4) : div4 (4 * q + r) = q := by
  unfold div4
  rw [divMod4Aux_4q_r q r hr]

theorem mod4_4q_r (q r : Nat) (hr : r < 4) : mod4 (4 * q + r) = r := by
  unfold mod4
  rw [divMod4Aux_4q_r q r hr]

theorem div4_mod4_decomp_16 (n : Nat) (h : n < 16) :
    div4 n < 4 ∧ mod4 n < 4 ∧ 4 * div4 n + mod4 n = n := by
  cases n with
  | zero => exact ⟨Nat.zero_lt_succ 3, Nat.zero_lt_succ 3, rfl⟩
  | succ n1 =>
    cases n1 with
    | zero => exact ⟨Nat.zero_lt_succ 3, Nat.succ_lt_succ (Nat.zero_lt_succ 2), rfl⟩
    | succ n2 =>
      cases n2 with
      | zero => exact ⟨Nat.zero_lt_succ 3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)), rfl⟩
      | succ n3 =>
        cases n3 with
        | zero => exact ⟨Nat.zero_lt_succ 3, Nat.lt_succ_self 3, rfl⟩
        | succ n4 =>
          have h4 : n4 < 12 := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))
          cases n4 with
          | zero => exact ⟨Nat.succ_lt_succ (Nat.zero_lt_succ 2), Nat.zero_lt_succ 3, rfl⟩
          | succ n5 =>
            cases n5 with
            | zero => exact ⟨Nat.succ_lt_succ (Nat.zero_lt_succ 2), Nat.succ_lt_succ (Nat.zero_lt_succ 2), rfl⟩
            | succ n6 =>
              cases n6 with
              | zero => exact ⟨Nat.succ_lt_succ (Nat.zero_lt_succ 2), Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)), rfl⟩
              | succ n7 =>
                cases n7 with
                | zero => exact ⟨Nat.succ_lt_succ (Nat.zero_lt_succ 2), Nat.lt_succ_self 3, rfl⟩
                | succ n8 =>
                  have h8 : n8 < 8 := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h4)))
                  cases n8 with
                  | zero => exact ⟨Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)), Nat.zero_lt_succ 3, rfl⟩
                  | succ n9 =>
                    cases n9 with
                    | zero => exact ⟨Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)), Nat.succ_lt_succ (Nat.zero_lt_succ 2), rfl⟩
                    | succ n10 =>
                      cases n10 with
                      | zero => exact ⟨Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)), Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)), rfl⟩
                      | succ n11 =>
                        cases n11 with
                        | zero => exact ⟨Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)), Nat.lt_succ_self 3, rfl⟩
                        | succ n12 =>
                          have h12 : n12 < 4 := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h8)))
                          cases n12 with
                          | zero => exact ⟨Nat.lt_succ_self 3, Nat.zero_lt_succ 3, rfl⟩
                          | succ n13 =>
                            cases n13 with
                            | zero => exact ⟨Nat.lt_succ_self 3, Nat.succ_lt_succ (Nat.zero_lt_succ 2), rfl⟩
                            | succ n14 =>
                              cases n14 with
                              | zero => exact ⟨Nat.lt_succ_self 3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)), rfl⟩
                              | succ n15 =>
                                cases n15 with
                                | zero => exact ⟨Nat.lt_succ_self 3, Nat.lt_succ_self 3, rfl⟩
                                | succ _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h12)))))

theorem had16_is_scaled_orth : IsScaledOrth 16 16 had16Mat := by
  intro i j hi hj
  rcases div4_mod4_decomp_16 i hi with ⟨hid, him, hieq⟩
  rcases div4_mod4_decomp_16 j hj with ⟨hjd, hjm, hjeq⟩
  rw [finSum_16_eq_4x4]
  have hterm : finSum 4 (fun q => finSum 4 (fun r => had16Mat (4 * q + r) i * had16Mat (4 * q + r) j)) =
               finSum 4 (fun q => (had4Mat q (div4 i) * had4Mat q (div4 j)) *
                                  finSum 4 (fun r => had4Mat r (mod4 i) * had4Mat r (mod4 j))) := by
    apply finSum_ext
    intro q _
    rw [← finSum_scale]
    apply finSum_ext
    intro r hr
    unfold had16Mat
    rw [div4_4q_r q r hr, mod4_4q_r q r hr]
    exact imul_four_swap (had4Mat q (div4 i)) (had4Mat r (mod4 i)) (had4Mat q (div4 j)) (had4Mat r (mod4 j))
  rw [hterm, finSum_scale_right]
  rw [had4_is_scaled_orth (div4 i) (div4 j) hid hjd]
  rw [had4_is_scaled_orth (mod4 i) (mod4 j) him hjm]
  cases hq : Nat.beq (div4 i) (div4 j) with
  | false =>
    have hne : i ≠ j := by
      intro heq
      rw [heq, nat_beq_self_af] at hq
      exact Bool.noConfusion hq
    rw [nat_beq_false_of_ne_af hne]
    show 0 * (if Nat.beq (mod4 i) (mod4 j) then 4 else 0) = 0
    exact izero_mul _
  | true =>
    cases hr : Nat.beq (mod4 i) (mod4 j) with
    | false =>
      have hne : i ≠ j := by
        intro heq
        rw [heq, nat_beq_self_af] at hr
        exact Bool.noConfusion hr
      rw [nat_beq_false_of_ne_af hne]
      rfl
    | true =>
      have hqEq : div4 i = div4 j := nat_beq_true_eq_af hq
      have hrEq : mod4 i = mod4 j := nat_beq_true_eq_af hr
      have hij : i = j := by
        rw [← hieq, ← hjeq, hqEq, hrEq]
      rw [hij, nat_beq_self_af]
      rfl

theorem had16_preserves_dot (x y : Vec) :
    dot 16 (matVec 16 had16Mat x) (matVec 16 had16Mat y) = 16 * dot 16 x y :=
  scaled_orth_preserves_dot had16_is_scaled_orth x y

theorem had16_preserves_normSq (x : Vec) :
    normSq 16 (matVec 16 had16Mat x) = 16 * normSq 16 x :=
  scaled_orth_preserves_normSq had16_is_scaled_orth x

theorem had16_spike_coord_sq (k : Nat) (hk : k < 16) (c : Int) (i : Nat) :
    matVec 16 had16Mat (spikeVec k c) i * matVec 16 had16Mat (spikeVec k c) i = c * c := by
  rw [matVec_spike 16 k hk had16Mat c i, imul_four_swap, had16Mat_sq i k, ione_mul]

theorem had16_spike_dispersion_16x (k : Nat) (hk : k < 16) (c : Int) (i : Nat) :
    16 * (matVec 16 had16Mat (spikeVec k c) i * matVec 16 had16Mat (spikeVec k c) i) =
    normSq 16 (matVec 16 had16Mat (spikeVec k c)) := by
  rw [had16_spike_coord_sq k hk c i, had16_preserves_normSq, spikeVec_normSq 16 k hk c]

/- 3C. Continuum Relational, Cross-Ratio, Order-Type, and Signed-Cycle Lifts -/

/- E1 Lift: Pairwise Coincidence Matrix is 100% invariant under ANY injective radix/symbol bijection -/
def coincLift (stream : Nat → Nat) (i j : Nat) : Bool :=
  Nat.beq (stream i) (stream j)

theorem coincLift_injective_invariant (sigma : Nat → Nat)
    (hinj : ∀ u v : Nat, sigma u = sigma v → u = v)
    (stream : Nat → Nat) (i j : Nat) :
    coincLift (fun k => sigma (stream k)) i j = coincLift stream i j := by
  unfold coincLift
  cases hb : Nat.beq (stream i) (stream j) with
  | true =>
    show Nat.beq (sigma (stream i)) (sigma (stream j)) = true
    rw [nat_beq_true_eq_af hb, nat_beq_self_af]
  | false =>
    apply nat_beq_false_of_ne_af
    intro heq
    have hEq := hinj (stream i) (stream j) heq
    rw [hEq, nat_beq_self_af] at hb
    exact Bool.noConfusion hb

/- Non-collapse separation witness on E1: Commutative vs Non-Commutative Cayley entries -/
def commStream : Nat → Nat
  | 0 => 1
  | 1 => 1
  | _ => 0

def nonCommStream : Nat → Nat
  | 0 => 1
  | 1 => 2
  | _ => 0

theorem coincLift_separates_comm_vs_noncomm :
    coincLift commStream 0 1 ≠ coincLift nonCommStream 0 1 := by
  intro h
  exact Bool.noConfusion h

/- E2 Lift: Cleared-Denominator Projective Cross-Ratio Invariance under Translation, Scale, Affine -/
def crNum (a b c d : Int) : Int := (a - c) * (b - d)
def crDen (a b c d : Int) : Int := (a - d) * (b - c)

theorem i_sub_translate (x y t : Int) : (x + t) - (y + t) = x - y := by
  rw [isub_eq, isub_eq, ineg_add, iadd_four_swap x t (-y) (-t), iadd_neg_right, iadd_zero]

theorem crNum_translation_invariant (a b c d t : Int) :
    crNum (a + t) (b + t) (c + t) (d + t) = crNum a b c d := by
  unfold crNum
  rw [i_sub_translate, i_sub_translate]

theorem crDen_translation_invariant (a b c d t : Int) :
    crDen (a + t) (b + t) (c + t) (d + t) = crDen a b c d := by
  unfold crDen
  rw [i_sub_translate, i_sub_translate]

theorem crNum_scale_equivariant (a b c d s : Int) :
    crNum (s * a) (s * b) (s * c) (s * d) = (s * s) * crNum a b c d := by
  unfold crNum
  rw [← imul_sub, ← imul_sub, imul_four_swap]

theorem crDen_scale_equivariant (a b c d s : Int) :
    crDen (s * a) (s * b) (s * c) (s * d) = (s * s) * crDen a b c d := by
  unfold crDen
  rw [← imul_sub, ← imul_sub, imul_four_swap]

theorem crossRatio_affine_invariant_cleared (a b c d s t : Int) :
    crNum (s * a + t) (s * b + t) (s * c + t) (s * d + t) * crDen a b c d =
    crNum a b c d * crDen (s * a + t) (s * b + t) (s * c + t) (s * d + t) := by
  rw [crNum_translation_invariant, crDen_translation_invariant]
  rw [crNum_scale_equivariant, crDen_scale_equivariant]
  rw [imul_assoc, imul_comm (crNum a b c d) (s * s * crDen a b c d)]
  rw [imul_assoc (s * s) (crDen a b c d) (crNum a b c d), imul_comm (crDen a b c d) (crNum a b c d)]

theorem crossRatio_separates_harmonic_vs_nonharmonic :
    crNum 0 2 1 3 * crDen 0 4 1 3 ≠ crNum 0 4 1 3 * crDen 0 2 1 3 := by
  intro h
  have h1 : (-9 : Int) = 3 := h
  exact Int.noConfusion h1

/- E3 Lift A: Strict Order-Type Invariance under Arbitrary Strictly-Increasing Warps -/
def strictOrderLift (x y : Nat) : Bool := Nat.blt x y

theorem strictOrderLift_monotone_invariant (phi : Nat → Nat)
    (hmono : ∀ u v : Nat, u < v → phi u < phi v) (x y : Nat) :
    strictOrderLift (phi x) (phi y) = strictOrderLift x y := by
  unfold strictOrderLift
  cases Nat.le_total y x with
  | inl hge =>
    have hphi : phi y ≤ phi x := by
      cases Nat.eq_or_lt_of_le hge with
      | inl heq =>
        rw [heq]
        exact Nat.le_refl (phi x)
      | inr hlt => exact Nat.le_of_lt (hmono y x hlt)
    rw [nat_blt_false_of_ge_af hge, nat_blt_false_of_ge_af hphi]
  | inr hle =>
    cases Nat.eq_or_lt_of_le hle with
    | inl heq =>
      rw [heq, nat_blt_false_of_ge_af (Nat.le_refl y), nat_blt_false_of_ge_af (Nat.le_refl (phi y))]
    | inr hlt =>
      rw [nat_blt_of_lt_af hlt, nat_blt_of_lt_af (hmono x y hlt)]

theorem strictOrderLift_separates_asc_vs_desc :
    strictOrderLift 1 5 ≠ strictOrderLift 5 1 := by
  intro h
  exact Bool.noConfusion h

/- E3 Lift B: Signed-Cycle Frustration Parity Exact Invariance under Vertex Z2 Switching Gauge -/
def cycleFrustration (t : SignedTri) : Int := t.s01 * t.s12 * t.s20

theorem signedCycle_algebra_id (u0 u1 u2 a b c : Int)
    (hu0 : u0 * u0 = 1) (hu1 : u1 * u1 = 1) (hu2 : u2 * u2 = 1) :
    (u0 * a * u1) * (u1 * b * u2) * (u2 * c * u0) = a * b * c := by
  rw [imul_assoc (u0 * a) u1 (u1 * b * u2)]
  rw [← imul_assoc u1 (u1 * b) u2, ← imul_assoc u1 u1 b, hu1, ione_mul]
  rw [imul_assoc (u0 * a) (b * u2) (u2 * c * u0)]
  rw [imul_assoc b u2 (u2 * c * u0), ← imul_assoc u2 (u2 * c) u0, ← imul_assoc u2 u2 c, hu2, ione_mul]
  rw [imul_comm c u0, ← imul_assoc b u0 c, imul_comm b u0, imul_assoc u0 b c]
  rw [← imul_assoc (u0 * a) u0 (b * c), imul_comm u0 a, imul_assoc a u0 u0, hu0, imul_one]
  rw [← imul_assoc a b c]

theorem signedCycle_switch_invariant :
    IsGaugeInvariant switchTriAction cycleFrustration := by
  intro g t
  cases g with
  | mk v0 v1 v2 =>
    cases t with
    | mk a b c =>
      unfold switchTriAction switchTriAct cycleFrustration
      exact signedCycle_algebra_id (boolSign v0) (boolSign v1) (boolSign v2) a b c
        (boolSign_sq v0) (boolSign_sq v1) (boolSign_sq v2)

theorem signedCycle_zero_orbit_drift (g1 g2 : SwitchZ2) (t : SignedTri) :
    cycleFrustration (switchTriAction.act g1 t) = cycleFrustration (switchTriAction.act g2 t) :=
  gauge_invariant_zero_orbit_drift signedCycle_switch_invariant g1 g2 t

def balancedTri : SignedTri := ⟨1, 1, 1⟩
def frustratedTri : SignedTri := ⟨1, 1, -1⟩

theorem signedCycle_separates_balanced_vs_frustrated :
    cycleFrustration balancedTri ≠ cycleFrustration frustratedTri := by
  intro h
  have h1 : (1 : Int) = -1 := h
  exact Int.noConfusion h1

theorem signedCycle_not_same_orbit :
    ¬ SameOrbit switchTriAction balancedTri frustratedTri :=
  orbit_distinction_implies_non_orbit signedCycle_switch_invariant signedCycle_separates_balanced_vs_frustrated


/-! =========================================================================
    SECTION 4: EXACT COMPATIBILITY WITH PC-WSC & PLATONIC GAUGE BRIDGE
    ========================================================================= -/

def BenignNullspace (d nB : Nat) (Xb : Mat) (dw : Vec) : Prop :=
  ∀ k : Nat, k < nB → dot d (fun j => Xb k j) dw = 0

def rowTransform (d : Nat) (X Q : Mat) : Mat :=
  fun k i => finSum d (fun j => Q i j * X k j)

theorem rowTransform_dot_scaled_orth {d : Nat} {s : Int} {Q : Mat}
    (hQ : IsScaledOrth d s Q) (X : Mat) (k : Nat) (v : Vec) :
    dot d (fun i => rowTransform d X Q k i) (matVec d Q v) =
    s * dot d (fun j => X k j) v := by
  have hEq : (fun i => rowTransform d X Q k i) = matVec d Q (fun j => X k j) := rfl
  rw [hEq]
  exact scaled_orth_preserves_dot hQ (fun j => X k j) v

theorem benignNullspace_preserved_by_scaled_orth {d nB : Nat} {s : Int} {Q : Mat}
    (hQ : IsScaledOrth d s Q) {Xb : Mat} {dw : Vec}
    (hnull : BenignNullspace d nB Xb dw) :
    BenignNullspace d nB (rowTransform d Xb Q) (matVec d Q dw) := by
  intro k hk
  rw [rowTransform_dot_scaled_orth hQ Xb k dw, hnull k hk, imul_zero]

theorem benignNullspace_preserved_by_had16 {nB : Nat} {Xb : Mat} {dw : Vec}
    (hnull : BenignNullspace 16 nB Xb dw) :
    BenignNullspace 16 nB (rowTransform 16 Xb had16Mat) (matVec 16 had16Mat dw) :=
  benignNullspace_preserved_by_scaled_orth had16_is_scaled_orth hnull

def gramQuadForm (d n : Nat) (X : Mat) (v : Vec) : Int :=
  finSum n (fun k => dot d (fun j => X k j) v * dot d (fun j => X k j) v)

def dualGramQuad (d nB nM : Nat) (Xb Xm : Mat) (lam : Int) (v : Vec) : Int :=
  gramQuadForm d nB Xb v + lam * gramQuadForm d nM Xm v

theorem gramQuadForm_nonneg (d n : Nat) (X : Mat) (v : Vec) : 0 ≤ gramQuadForm d n X v := by
  unfold gramQuadForm
  exact finSum_nonneg n _ (fun k _ => isq_nonneg_af _)

theorem dualGramQuad_nonneg (d nB nM : Nat) (Xb Xm : Mat) {lam : Int} (hlam : 0 ≤ lam) (v : Vec) :
    0 ≤ dualGramQuad d nB nM Xb Xm lam v := by
  unfold dualGramQuad
  have h1 := gramQuadForm_nonneg d nB Xb v
  have h2 := imul_nonneg_af hlam (gramQuadForm_nonneg d nM Xm v)
  have h3 := iadd_le_iadd_af h1 h2
  rw [iadd_zero] at h3
  exact h3

theorem gramQuadForm_scaled_orth_invariance {d n : Nat} {s : Int} {Q : Mat}
    (hQ : IsScaledOrth d s Q) (X : Mat) (v : Vec) :
    gramQuadForm d n (rowTransform d X Q) (matVec d Q v) = (s * s) * gramQuadForm d n X v := by
  unfold gramQuadForm
  rw [← finSum_scale]
  apply finSum_ext
  intro k _
  rw [rowTransform_dot_scaled_orth hQ X k v, imul_four_swap]

theorem dualGramQuad_scaled_orth_invariance {d nB nM : Nat} {s : Int} {Q : Mat}
    (hQ : IsScaledOrth d s Q) (Xb Xm : Mat) (lam : Int) (v : Vec) :
    dualGramQuad d nB nM (rowTransform d Xb Q) (rowTransform d Xm Q) lam (matVec d Q v) =
    (s * s) * dualGramQuad d nB nM Xb Xm lam v := by
  unfold dualGramQuad
  rw [gramQuadForm_scaled_orth_invariance hQ Xb v, gramQuadForm_scaled_orth_invariance hQ Xm v]
  rw [← imul_assoc lam (s * s), imul_comm lam (s * s), imul_assoc (s * s) lam, ← imul_add]

theorem dualGramQuad_had16_invariance (nB nM : Nat) (Xb Xm : Mat) (lam : Int) (v : Vec) :
    dualGramQuad 16 nB nM (rowTransform 16 Xb had16Mat) (rowTransform 16 Xm had16Mat) lam (matVec 16 had16Mat v) =
    256 * dualGramQuad 16 nB nM Xb Xm lam v :=
  @dualGramQuad_scaled_orth_invariance 16 nB nM 16 had16Mat had16_is_scaled_orth Xb Xm lam v

theorem dualGramQuad_nullspace_collapses_benign {d nB nM : Nat} {Xb Xm : Mat} {dw : Vec}
    (hnull : BenignNullspace d nB Xb dw) (lam : Int) :
    dualGramQuad d nB nM Xb Xm lam dw = lam * gramQuadForm d nM Xm dw := by
  unfold dualGramQuad gramQuadForm
  have hB : finSum nB (fun k => dot d (fun j => Xb k j) dw * dot d (fun j => Xb k j) dw) = 0 := by
    have hZ : finSum nB (fun k => dot d (fun j => Xb k j) dw * dot d (fun j => Xb k j) dw) =
              finSum nB (fun _ => 0) := by
      apply finSum_ext
      intro k hk
      rw [hnull k hk, imul_zero]
    rw [hZ, finSum_zero]
  rw [hB, izero_add]

/- L-Layer Compositionality of Continuum-SiliSphere + PC-WSC Certs -/
structure LayerDriftCert where
  driftNum : Nat
  budgetNum : Nat

def sumDrift : List LayerDriftCert → Nat
  | [] => 0
  | c :: cs => c.driftNum + sumDrift cs

def sumBudget : List LayerDriftCert → Nat
  | [] => 0
  | c :: cs => c.budgetNum + sumBudget cs

def allLayerCertsValid : List LayerDriftCert → Prop
  | [] => True
  | c :: cs => c.driftNum ≤ c.budgetNum ∧ allLayerCertsValid cs

theorem multilayer_pcwsc_drift_sum_bound (cs : List LayerDriftCert)
    (h : allLayerCertsValid cs) : sumDrift cs ≤ sumBudget cs := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c rest ih =>
    exact Nat.add_le_add h.1 (ih h.2)

def composeLayers {X : Type} : List (X → X) → X → X
  | [], x => x
  | T :: Ts, x => composeLayers Ts (T x)

def allLayersEquivariant {G X : Type} (A : GaugeAction G X) : List (X → X) → Prop
  | [] => True
  | T :: Ts => IsGaugeEquivariant A A T ∧ allLayersEquivariant A Ts

theorem multilayer_gauge_equivariance {G X : Type} (A : GaugeAction G X)
    (layers : List (X → X)) (h : allLayersEquivariant A layers) :
    IsGaugeEquivariant A A (composeLayers layers) := by
  induction layers with
  | nil => exact gauge_equivariant_id A
  | cons T Ts ih =>
    intro g x
    show composeLayers Ts (T (A.act g x)) = A.act g (composeLayers Ts (T x))
    rw [h.1 g x, ih h.2 g (T x)]

theorem multilayer_continuum_zero_orbit_drift {G X Y : Type} (A : GaugeAction G X)
    (layers : List (X → X)) (hL : allLayersEquivariant A layers)
    (readout : X → Y) (hR : IsGaugeInvariant A readout) (g1 g2 : G) (x : X) :
    readout (composeLayers layers (A.act g1 x)) = readout (composeLayers layers (A.act g2 x)) :=
  gauge_invariant_zero_orbit_drift
    (gauge_equivariant_comp_invariant (multilayer_gauge_equivariance A layers hL) hR) g1 g2 x

def allLayersNormPreserving (d : Nat) : List (Vec → Vec) → Prop
  | [] => True
  | T :: Ts => (∀ x : Vec, normSq d (T x) = normSq d x) ∧ allLayersNormPreserving d Ts

theorem multilayer_sphere_normSq_preservation (d : Nat) (layers : List (Vec → Vec))
    (h : allLayersNormPreserving d layers) (x : Vec) :
    normSq d (composeLayers layers x) = normSq d x := by
  induction layers generalizing x with
  | nil => rfl
  | cons T Ts ih =>
    show normSq d (composeLayers Ts (T x)) = normSq d x
    rw [ih h.2 (T x), h.1 x]

def allMatScaledOrth (d : Nat) (s : Int) : List Mat → Prop
  | [] => True
  | Q :: Qs => IsScaledOrth d s Q ∧ allMatScaledOrth d s Qs

def applyMatList (d : Nat) : List Mat → Vec → Vec
  | [], x => x
  | Q :: Qs, x => applyMatList d Qs (matVec d Q x)

def transformRowList (d : Nat) : List Mat → Mat → Mat
  | [], X => X
  | Q :: Qs, X => transformRowList d Qs (rowTransform d X Q)

theorem multilayer_benign_nullspace_preserved (d nB : Nat) (s : Int) (Qs : List Mat)
    (hQs : allMatScaledOrth d s Qs) (Xb : Mat) (dw : Vec)
    (hnull : BenignNullspace d nB Xb dw) :
    BenignNullspace d nB (transformRowList d Qs Xb) (applyMatList d Qs dw) := by
  induction Qs generalizing Xb dw with
  | nil => exact hnull
  | cons Q rest ih =>
    exact ih hQs.2 (rowTransform d Xb Q) (matVec d Q dw)
      (benignNullspace_preserved_by_scaled_orth hQs.1 hnull)

theorem multilayer_dualGram_nonneg_preserved (d nB nM : Nat) (s : Int) (Qs : List Mat)
    (hQs : allMatScaledOrth d s Qs) (Xb Xm : Mat) {lam : Int} (hlam : 0 ≤ lam) (v : Vec) :
    0 ≤ dualGramQuad d nB nM (transformRowList d Qs Xb) (transformRowList d Qs Xm) lam (applyMatList d Qs v) := by
  induction Qs generalizing Xb Xm v with
  | nil => exact dualGramQuad_nonneg d nB nM Xb Xm hlam v
  | cons Q rest ih =>
    exact ih hQs.2 (rowTransform d Xb Q) (rowTransform d Xm Q) (matVec d Q v)

end ContinuumExtranumeric
