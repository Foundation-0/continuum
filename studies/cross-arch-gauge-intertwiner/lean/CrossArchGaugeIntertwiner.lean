-- SPDX-License-Identifier: Apache-2.0
import Init

namespace CrossArchGaugeIntertwiner

/- Integer arithmetic and finite sums adapted from the sibling study
   caelis-v1/lean/CaelisCayleyTriangle.lean. We use differences of naturals
   to prove the ring laws without quotient or extensionality principles. -/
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

theorem itwo_mul (x : Int) : 2 * x = x + x := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, iadd_mul, ione_mul]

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

/- Positive diagonal gauges. Each tensor has a common positive denominator.
   The input may already be normalized. If Dᵢ = aᵢ/s and D⁻¹ᵢ = bᵢ/t,
   then aᵢ bᵢ = st, the common output denominator multiplier. -/

def relu : Int → Int
  | .ofNat n => .ofNat n
  | .negSucc _ => 0

theorem relu_scale (a : Nat) (x : Int) :
    relu (Int.ofNat a * x) = Int.ofNat a * relu x := by
  cases x with
  | ofNat => rfl
  | negSucc n =>
    change relu (Int.ofNat a * Int.negSucc n) = Int.ofNat a * 0
    rw [imul_zero]
    cases a with
    | zero => exact congrArg relu (izero_mul _)
    | succ k => rfl

abbrev Vec := Nat → Int
abbrev Mat := Nat → Vec

def dot (n : Nat) (u v : Vec) := finSum n (fun i => u i * v i)
def scale (a : Int) (x : Vec) : Vec := fun i => a * x i
def project (n : Nat) (W : Mat) (x : Vec) : Vec := fun i => dot n (W i) x

theorem dot_scale (n : Nat) (a : Int) (u x : Vec) :
    dot n (scale a u) x = a * dot n u x := by
  unfold dot scale
  rw [← finSum_scale]
  exact finSum_ext _ _ _ (fun i _ => imul_assoc _ _ _)

theorem dot_swap (n : Nat) (u x : Vec) : dot n u x = dot n x u :=
  finSum_ext n _ _ (fun i _ => imul_comm (u i) (x i))

theorem project_scale (n : Nat) (W : Mat) (a : Int) (x : Vec) (i : Nat) :
    project n W (scale a x) i = a * project n W x i := by
  unfold project
  rw [dot_swap, dot_scale, dot_swap]

theorem project_add (n : Nat) (W : Mat) (x b : Vec) (i : Nat) :
    project n W (fun j => x j + b j) i = project n W x i + project n W b i := by
  unfold project dot
  rw [← finSum_add]
  exact finSum_ext _ _ _ (fun _ _ => imul_add _ _ _)

def forward (n m : Nat) (U V : Mat) (x : Vec) :=
  project m V (fun j => relu (project n U x j))

def rows (a : Nat → Nat) (U : Mat) : Mat := fun j => scale (a j) (U j)
def cols (b : Vec) (V : Mat) : Mat := fun i j => b j * V i j

theorem hidden_scale (n : Nat) (a : Nat → Nat) (U : Mat) (x : Vec) (j : Nat) :
    relu (project n (rows a U) x j) = Int.ofNat (a j) * relu (project n U x j) := by
  unfold project rows
  rw [dot_scale ]
  exact relu_scale _ _

theorem gauge_term (a : Nat) (b w z k : Int) (h : b * Int.ofNat a = k) :
    b * w * relu (Int.ofNat a * z) = k * (w * relu z) := by
  rw [relu_scale, imul_four_swap, h]

theorem prenorm_gauge (n m : Nat) (U V : Mat) (x : Vec) (a : Nat → Nat) (b : Vec)
    (k : Int) (h : ∀ j, j < m → b j * Int.ofNat (a j) = k) (i : Nat) :
    forward n m (rows a U) (cols b V) x i = k * forward n m U V x i := by
  unfold forward
  change finSum m (fun j => b j * V i j * relu (project n (rows a U) x j)) =
    k * finSum m (fun j => V i j * relu (project n U x j))
  rw [← finSum_scale]
  apply finSum_ext
  intro j hj
  rw [hidden_scale, imul_four_swap, h j hj]

theorem prenorm_gauge_drift (n m : Nat) (U V : Mat) (x : Vec) (a : Nat → Nat) (b : Vec)
    (k : Int) (h : ∀ j, j < m → b j * Int.ofNat (a j) = k) :
    let e := fun i => forward n m (rows a U) (cols b V) x i - k * forward n m U V x i
    ∀ r, dot r e e = 0 := by
  intro e r
  apply Eq.trans _ (finSum_zero r)
  apply finSum_ext
  intro i _
  unfold e
  rw [prenorm_gauge n m U V x a b k h, isub_self, imul_zero]

/- Planar rotations in homogeneous coordinates. A pair (u,v) acts by
   [[u,-v],[v,u]] divided by its indicated length. -/

abbrev Plane := Int × Int
def plus (x y : Plane) : Plane := (x.1 + y.1, x.2 + y.2)
def times (s : Int) (x : Plane) : Plane := (s * x.1, s * x.2)
def energy (x : Plane) := x.1 * x.1 + x.2 * x.2
def rot (r x : Plane) : Plane := (r.1*x.1 - r.2*x.2, r.2*x.1 + r.1*x.2)
def adj (r : Plane) : Plane := (r.1, -r.2)
def givens (p q : Int) : Plane := (p*p - q*q, 2*(p*q))

theorem rot_add (r x b : Plane) : rot r (plus x b) = plus (rot r x) (rot r b) := by
  unfold rot plus
  apply Prod.ext
  · change r.1*(x.1+b.1) - r.2*(x.2+b.2) = _
    rw [imul_add, imul_add, isub_eq, ineg_add, iadd_four_swap]
    rfl
  · change r.2*(x.1+b.1) + r.1*(x.2+b.2) = _
    rw [imul_add, imul_add, iadd_four_swap]

def affinePart (n : Nat) (W : Mat) (x : Vec) : Plane :=
  (project n W x 0, project n W x 1)

theorem rotary_bias_linearity (n : Nat) (W : Mat) (x : Vec) (r b : Plane) :
    rot r (plus (affinePart n W x) b) = plus (rot r (affinePart n W x)) (rot r b) :=
  rot_add _ _ _

theorem rot_energy (r x : Plane) : energy (rot r x) = energy r * energy x :=
  i_brahmagupta _ _ _ _

theorem givens_energy (p q : Int) : energy (givens p q) = (p*p+q*q)*(p*p+q*q) := by
  have h : givens p q = rot (p,q) (p,q) := by
    change (p*p-q*q, 2*(p*q)) = (p*p-q*q, q*p+p*q)
    rw [itwo_mul, imul_comm q p]
  rw [h, rot_energy]
  rfl

theorem givens_orthogonal (p q : Int) (x : Plane) :
    energy (rot (givens p q) x) = (p*p+q*q)*(p*p+q*q)*energy x := by
  rw [rot_energy, givens_energy]

theorem rot_compose (r s x : Plane) : rot r (rot s x) = rot (rot r s) x := by
  obtain ⟨a,b⟩ := r
  obtain ⟨c,d⟩ := s
  obtain ⟨u,v⟩ := x
  apply Prod.ext
  · change a*(c*u-d*v)-b*(d*u+c*v) = (a*c-b*d)*u-(b*c+a*d)*v
    rw [imul_sub, imul_add, isub_mul, iadd_mul, imul_assoc, imul_assoc, imul_assoc,
        imul_assoc, isub_eq, isub_eq, isub_eq, isub_eq, ineg_add, ineg_add, iadd_four_swap,
        iadd_comm (-(a*(d*v)))]
  · change b*(c*u-d*v)+a*(d*u+c*v) = (b*c+a*d)*u+(a*c-b*d)*v
    rw [imul_sub, imul_add, iadd_mul, isub_mul, imul_assoc, imul_assoc, imul_assoc,
        imul_assoc, isub_eq, isub_eq, iadd_four_swap, iadd_comm (-(b*(d*v)))]

theorem rot_identity (x : Plane) : rot (1,0) x = x := by
  change (1*x.1-0*x.2, 0*x.1+1*x.2) = x
  rw [ione_mul, izero_mul, izero_mul, ione_mul, izero_add, isub_eq, show -(0:Int) = 0 by rfl,
      iadd_zero]

theorem adj_product (r : Plane) : rot (adj r) r = (energy r,0) := by
  change (r.1*r.1 - -r.2*r.2, -r.2*r.1+r.1*r.2) = _
  rw [ineg_mul, ineg_mul, isub_eq, ineg_neg, imul_comm r.2 r.1, iadd_neg_left]
  rfl

theorem rot_inverse (r x : Plane) : rot (adj r) (rot r x) = times (energy r) x := by
  rw [rot_compose, adj_product]
  change (energy r*x.1-0*x.2, 0*x.1+energy r*x.2) = _
  rw [izero_mul, izero_mul, izero_add, isub_eq, show -(0:Int) = 0 by rfl, iadd_zero]
  rfl

theorem rotation_closed (r s : Plane) (d e : Int)
    (hr : energy r = d*d) (hs : energy s = e*e) :
    energy (rot r s) = (d*e)*(d*e) := by
  rw [rot_energy, hr, hs, imul_four_swap]

theorem times_assoc (a b : Int) (x : Plane) : times a (times b x) = times (a*b) x := by
  change (a*(b*x.1), a*(b*x.2)) = _
  rw [← imul_assoc, ← imul_assoc]
  rfl

theorem times_swap (a b : Int) (x : Plane) : times a (times b x) = times b (times a x) := by
  rw [times_assoc, imul_comm, times_assoc]

theorem times_plus (a : Int) (x y : Plane) :
    times a (plus x y) = plus (times a x) (times a y) := by
  change (a*(x.1+y.1), a*(x.2+y.2)) = _
  rw [imul_add, imul_add]
  rfl

theorem times_energy (a : Int) (x : Plane) : energy (times a x) = a*a*energy x := by
  change a*x.1*(a*x.1) + a*x.2*(a*x.2) = _
  rw [imul_four_swap, imul_four_swap a x.2, ← imul_add]
  rfl

theorem rot_scale (r x : Plane) (a : Int) : rot r (times a x) = times a (rot r x) := by
  have h (b z : Int) : b*(a*z) = a*(b*z) := by
    rw [← imul_assoc, imul_comm b a, imul_assoc]
  change (r.1*(a*x.1)-r.2*(a*x.2), r.2*(a*x.1)+r.1*(a*x.2)) = _
  rw [h, h, h, h, ← imul_sub, ← imul_add]
  rfl

/-- Given a rational RMS witness n/t, 2n² = t²‖x‖². -/
theorem rms_rotation (r x : Plane) (d n t : Int) (hr : energy r = d*d)
    (hx : 2*(n*n) = t*t*energy x) :
    2*((d*n)*(d*n)) = t*t*energy (rot r x) := by
  rw [rot_energy, hr, imul_four_swap d n, ← imul_assoc, imul_comm 2, imul_assoc, hx,
      ← imul_assoc (d*d), imul_comm (d*d), imul_assoc]

/-- Inverse rotation in the next linear layer cancels a basis change
    even when a common pre-normalization factor t/n is present. -/
theorem orthogonal_prenorm (r x : Plane) (d t : Int) (hr : energy r = d*d) :
    rot (adj r) (times t (rot r x)) = times (d*d) (times t x) := by
  rw [rot_scale, rot_inverse, hr, times_swap]

theorem rot_comm (r s : Plane) : rot r s = rot s r := by
  unfold rot
  rw [imul_comm r.1 s.1, imul_comm r.2 s.2, imul_comm r.2 s.1, imul_comm r.1 s.2, iadd_comm]

theorem right_inverse (r x : Plane) : rot r (rot (adj r) x) = times (energy r) x := by
  rw [rot_compose, rot_comm r (adj r), ← rot_compose, rot_inverse]

theorem rotated_bias_compose (r s x b : Plane) :
    rot r (plus (rot s x) (rot s b)) = plus (rot (rot r s) x) (rot (rot r s) b) := by
  rw [rot_add, rot_compose, rot_compose]

def rowAction (u x : Plane) := u.1*x.1 + u.2*x.2

theorem rotated_row (r u x : Plane) :
    rowAction u (rot (adj r) x) = rowAction (rot r u) x := by
  have h (a b c : Int) : a*(b*c) = b*a*c := by rw [← imul_assoc, imul_comm a b]
  change u.1*(r.1*x.1 - -r.2*x.2) + u.2*(-r.2*x.1 + r.1*x.2) =
    (r.1*u.1-r.2*u.2)*x.1 + (r.2*u.1+r.1*u.2)*x.2
  rw [ineg_mul, ineg_mul, isub_eq, ineg_neg, imul_add, imul_add, imul_neg,
      h, h, h, h, iadd_four_swap, isub_mul, iadd_mul]
  rfl

theorem orthogonal_linear_layer (r u x : Plane) (d t : Int) (hr : energy r = d*d) :
    rowAction (rot r u) (times t (rot r x)) = d*d*rowAction u (times t x) := by
  rw [← rotated_row, orthogonal_prenorm r x d t hr]
  have h (a b c : Int) : a*(b*c) = b*(a*c) := by
    rw [← imul_assoc, imul_comm a b, imul_assoc]
  change u.1*(d*d*(t*x.1)) + u.2*(d*d*(t*x.2)) = _
  rw [h u.1, h u.2, ← imul_add]
  rfl

/- A normalized direction is stored as v/n. Equivalence of two
   fractions is componentwise equality after cross multiplication. -/

def same (v : Plane) (n : Int) (w : Plane) (m : Int) := times m v = times n w

theorem length_scaled (v : Plane) (a n : Int) (h : energy v = n*n) :
    energy (times a v) = (a*n)*(a*n) := by
  rw [times_energy, h, imul_four_swap]

theorem unit_direction (v : Plane) (n : Int) (h : energy v = n*n) :
    energy (times n v) = n*n*(n*n) := by
  rw [times_energy, h]

/-- For scale a/b and original vector v/d of length n/d, the scaled
    length is an/(bd). The normalized vector loses both denominators. -/
theorem scale_annihilation (v : Plane) (a n : Nat) :
    same (times (Int.ofNat (a+1)) v) (Int.ofNat (a+1)*Int.ofNat (n+1))
      v (Int.ofNat (n+1)) := by
  unfold same
  rw [times_assoc, imul_comm]

def residual (x v : Plane) (den gain : Int) := plus (times den x) (times gain v)

theorem gain_rescue (x v : Plane) (n d : Int) :
    same (residual x v (d*n) n) (d*n) (plus (times d x) v) d := by
  unfold same residual
  rw [times_plus, times_plus, times_swap d, times_assoc d n]

theorem scaled_rescue (x v : Plane) (a n d : Int) :
    same (residual x (times a v) (d*(a*n)) (a*n)) (d*(a*n))
      (plus (times d x) (times a v)) d :=
  gain_rescue _ _ _ _

theorem iadd_left_cancel {k x y : Int} (h : k + x = k + y) : x = y := by
  have h1 : -k + (k + x) = -k + (k + y) := congrArg (fun t => -k + t) h
  rw [← iadd_assoc, ← iadd_assoc, iadd_neg_left, izero_add, izero_add] at h1
  exact h1

theorem square_strict (a b : Nat) (h : a < b) : a*a < b*b :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_right h (Nat.lt_of_le_of_lt (Nat.zero_le _) h))

theorem square_cancel (a b : Nat) (h : a*a = b*b) : a = b := by
  cases Nat.lt_trichotomy a b with
  | inl lt => exact False.elim (Nat.ne_of_lt (square_strict _ _ lt) h)
  | inr rest =>
    cases rest with
    | inl eq => exact eq
    | inr gt => exact False.elim (Nat.ne_of_lt (square_strict _ _ gt) h.symm)

theorem gain_unique (x v : Plane) (d : Int) (g n : Nat) (hn : 0 < n)
    (hv : energy v = Int.ofNat (n*n))
    (h : residual x v d (Int.ofNat g) = residual x v d (Int.ofNat n)) : g = n := by
  have he : times (Int.ofNat g) v = times (Int.ofNat n) v := by
    apply Prod.ext
    · exact iadd_left_cancel (congrArg Prod.fst h)
    · exact iadd_left_cancel (congrArg Prod.snd h)
  have e := congrArg energy he
  rw [times_energy, times_energy, hv] at e
  apply square_cancel
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hn hn)
  exact Int.ofNat.inj e

/-- For v/d of length n/d, compare x + (g/d)(v/n) with x + v/d
    at denominator dn. Clearing a further common factor allows arbitrary
    nonnegative rational gains. -/
theorem gain_iff (x v : Plane) (d : Int) (g n : Nat) (hn : 0 < n)
    (hv : energy v = Int.ofNat (n*n)) :
    residual x v (d*Int.ofNat n) (Int.ofNat g) =
      times (Int.ofNat n) (plus (times d x) v) ↔ g = n := by
  rw [times_plus, times_assoc, imul_comm (Int.ofNat n) d]
  constructor
  · exact gain_unique x v _ g n hn hv
  · intro eq
    rw [eq]
    rfl

theorem mixing_collapse (m n : Nat) (hm : 0 < m) :
    n*m = 1*m ↔ n = 1 := by
  constructor
  · exact Nat.eq_of_mul_eq_mul_right hm
  · intro h
    rw [h]

/- For c and |z| on a common positive grid, work in units of that grid.
   Both positive branches have the form c*u/(k+u). The negative
   branches are their odd reflections. -/

def rNum (c z : Nat) := c*z
def rDen (c z : Nat) := c+z
def tailTerm (c z : Nat) := z*(c+z)
def qNum (c z : Nat) := c*tailTerm c z
def qDen (c z : Nat) := c*c+tailTerm c z
def cube (z : Nat) := z*z*z
def slopeNum (c z : Nat) := c*c*(c*c+2*(c*z))

theorem tail_expand (c z : Nat) : tailTerm c z = c*z+z*z := by
  unfold tailTerm
  rw [Nat.mul_add, Nat.mul_comm z c]

theorem q_formula (c z : Nat) : qDen c z = c*c+c*z+z*z := by
  unfold qDen
  rw [tail_expand, Nat.add_assoc]

theorem r_positive_den (c z : Nat) (hc : 0 < c) : 0 < rDen c z :=
  Nat.lt_of_lt_of_le hc (Nat.le_add_right _ _)

theorem q_positive_den (c z : Nat) (hc : 0 < c) : 0 < qDen c z :=
  Nat.lt_of_lt_of_le (Nat.mul_pos hc hc) (Nat.le_add_right _ _)

theorem envelope (c k u : Nat) (hc : 0 < c) (hk : 0 < k) :
    c*u < c*(k+u) := by
  apply Nat.mul_lt_mul_of_pos_left _ hc
  rw [Nat.add_comm]
  exact Nat.lt_add_of_pos_right hk

theorem r_bound (c z : Nat) (hc : 0 < c) : rNum c z < c*rDen c z :=
  envelope _ _ _ hc hc

theorem q_bound (c z : Nat) (hc : 0 < c) : qNum c z < c*qDen c z :=
  envelope _ _ _ hc (Nat.mul_pos hc hc)

theorem tail_strict (c x y : Nat) (hc : 0 < c) (h : x < y) :
    tailTerm c x < tailTerm c y :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (r_positive_den c x hc))
    (Nat.mul_le_mul_left y (Nat.add_le_add_left (Nat.le_of_lt h) c))

theorem ratio_strict (c k u v : Nat) (hc : 0 < c) (hk : 0 < k) (h : u < v) :
    c*u*(k+v) < c*v*(k+u) := by
  rw [nat_mul_assoc_af, nat_mul_assoc_af, Nat.mul_add u, Nat.mul_add v, Nat.mul_comm u v]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h hk) _) hc

theorem r_strict (c x y : Nat) (hc : 0 < c) (h : x < y) :
    rNum c x*rDen c y < rNum c y*rDen c x :=
  ratio_strict _ _ _ _ hc hc h

theorem q_strict (c x y : Nat) (hc : 0 < c) (h : x < y) :
    qNum c x*qDen c y < qNum c y*qDen c x :=
  ratio_strict _ _ _ _ hc (Nat.mul_pos hc hc) (tail_strict c x y hc h)

theorem cubic_identity (c z : Nat) : qNum c z + cube z = z*qDen c z := by
  unfold qNum cube
  rw [q_formula, Nat.mul_add z, Nat.mul_add z, tail_expand, Nat.mul_add c,
      Nat.mul_comm z (c*c), Nat.mul_comm z (c*z), Nat.mul_comm z (z*z),
      ← nat_mul_assoc_af c, ← nat_mul_assoc_af c]

theorem cubic_bound (c z : Nat) : cube z*(c*c) ≤ cube z*qDen c z :=
  Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem decade_shrink (c z : Nat) :
    cube z*((10*c)*(10*c)) = (100*cube z)*(c*c) := by
  have h : 10*c*(10*c) = 100*(c*c) := by
    rw [nat_mul_assoc_af, ← nat_mul_assoc_af c, Nat.mul_comm c 10,
        nat_mul_assoc_af 10 c c, ← nat_mul_assoc_af]
  rw [h, ← nat_mul_assoc_af, Nat.mul_comm (cube z)]

theorem slope_positive (c z : Nat) (hc : 0 < c) : 0 < slopeNum c z :=
  Nat.mul_pos (Nat.mul_pos hc hc)
    (Nat.lt_of_lt_of_le (Nat.mul_pos hc hc) (Nat.le_add_right _ _))

theorem slope_bound (c z : Nat) : slopeNum c z ≤ qDen c z*qDen c z := by
  let a := c*c
  let b := c*z
  have h : a+b ≤ qDen c z := by
    rw [q_formula]
    exact Nat.le_add_right _ _
  apply Nat.le_trans _ (Nat.mul_le_mul h h)
  change a*(a+2*b) ≤ (a+b)*(a+b)
  rw [show 2*b = b+b by rw [Nat.mul_comm]; exact Nat.mul_two _,
      Nat.mul_add, Nat.mul_add, nat_add_mul_af, Nat.mul_add a, Nat.mul_add b,
      Nat.mul_comm b a, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right _ _) _) _

/- Signed order on grid indices. Negative indices carry a strictly
   positive magnitude. Compare the fractions by cross multiplication. -/
def gridLT : Int → Int → Prop
  | .ofNat x, .ofNat y => x < y
  | .negSucc x, .negSucc y => y+1 < x+1
  | .negSucc _, .ofNat _ => True
  | .ofNat _, .negSucc _ => False

def oddLT (num den : Nat → Nat) : Int → Int → Prop
  | .ofNat x, .ofNat y => num x * den y < num y * den x
  | .negSucc x, .negSucc y => num (y+1) * den (x+1) < num (x+1) * den (y+1)
  | .negSucc x, .ofNat y => 0 < num (x+1)*den y + num y*den (x+1)
  | .ofNat _, .negSucc _ => False

theorem odd_strict (num den : Nat → Nat)
    (pos : ∀ z, 0 < num (z+1)) (valid : ∀ z, 0 < den z)
    (inc : ∀ x y, x < y → num x * den y < num y * den x)
    (x y : Int) (h : gridLT x y) : oddLT num den x y := by
  cases x with
  | ofNat x =>
    cases y with
    | ofNat y => exact inc x y h
    | negSucc => exact h
  | negSucc x =>
    cases y with
    | negSucc y => exact inc (y+1) (x+1) h
    | ofNat y => exact Nat.lt_of_lt_of_le (Nat.mul_pos (pos x) (valid y)) (Nat.le_add_right _ _)

theorem r_signed_strict (c : Nat) (hc : 0 < c) (x y : Int) (h : gridLT x y) :
    oddLT (rNum c) (rDen c) x y :=
  odd_strict _ _ (fun z => Nat.mul_pos hc (Nat.succ_pos z))
    (fun z => r_positive_den c z hc) (fun a b => r_strict c a b hc) x y h

theorem q_signed_strict (c : Nat) (hc : 0 < c) (x y : Int) (h : gridLT x y) :
    oddLT (qNum c) (qDen c) x y :=
  odd_strict (qNum c) (qDen c) (fun z => Nat.mul_pos hc (Nat.mul_pos (Nat.succ_pos z)
    (r_positive_den c (z+1) hc))) (fun z => q_positive_den c z hc)
    (fun a b => q_strict c a b hc) x y h

theorem slope_outlier (c : Nat) (hc : 0 < c) :
    400*slopeNum c (10*c) < qDen c (10*c)*qDen c (10*c) := by
  have m (a b : Nat) : a*c*(b*c) = (a*b)*(c*c) := by
    rw [nat_mul_assoc_af, ← nat_mul_assoc_af c b, Nat.mul_comm c b,
        nat_mul_assoc_af b, nat_mul_assoc_af]
  have t : c*(10*c) = 10*(c*c) := by
    rw [← nat_mul_assoc_af, Nat.mul_comm c 10, nat_mul_assoc_af]
  have d : qDen c (10*c) = 111*(c*c) := by
    rw [q_formula, t, m, show 111 = (1+10)+10*10 by rfl,
        nat_add_mul_af, nat_add_mul_af, Nat.one_mul]
  have s : slopeNum c (10*c) = 21*((c*c)*(c*c)) := by
    unfold slopeNum
    have j : c*c + 2*(10*(c*c)) = 21*(c*c) := by
      rw [← nat_mul_assoc_af 2, show 21 = 1+2*10 by rfl, nat_add_mul_af 1, Nat.one_mul]
    rw [t, j, ← nat_mul_assoc_af, Nat.mul_comm (c*c) 21, nat_mul_assoc_af]
  rw [s, d, ← nat_mul_assoc_af 400]
  have e (a b : Nat) : a*b*(a*b) = a*a*(b*b) := by
    rw [nat_mul_assoc_af, ← nat_mul_assoc_af b a, Nat.mul_comm b a,
        nat_mul_assoc_af a b, nat_mul_assoc_af]
  rw [e 111 (c*c)]
  exact Nat.mul_lt_mul_of_pos_right (show 400*21 < 111*111 by decide) (Nat.mul_pos (Nat.mul_pos hc hc) (Nat.mul_pos hc hc))

/- Exact witnesses. All entries below are integer numerators. -/

def pairRow (a b : Int) : Vec := fun i => if i == 0 then a else b
def twoRows (a b c d : Int) : Mat := fun i => if i == 0 then pairRow a b else pairRow c d
def firstTwo (x : Vec) : Plane := (x 0, x 1)
def negativeGauge := pairRow 1 (-1)
def w₁ := twoRows 1 1 (-1) 2
-- Twice the output weights, so that the result has denominator two.
def w₂ := twoRows 2 1 4 (-2)
def sample := pairRow 1 (-1)
def mutantRows : Mat := fun i => scale (negativeGauge i) (w₁ i)

theorem negative_relu : relu ((-1)*(-3)) ≠ (-1)*relu (-3) := by decide +kernel

theorem original_output : firstTwo (forward 2 2 w₁ w₂ sample) = (0,0) := by decide +kernel

theorem negative_output :
    firstTwo (forward 2 2 mutantRows (cols negativeGauge w₂) sample) = (-3,6) := by
  decide +kernel

def delta (x y : Plane) : Plane := (x.1-y.1, x.2-y.2)

theorem negative_gauge_drift :
    energy (delta (firstTwo (forward 2 2 mutantRows (cols negativeGauge w₂) sample))
      (firstTwo (forward 2 2 w₁ w₂ sample))) = 45 := by
  rw [original_output, negative_output]
  decide +kernel

def roundGrid (n d : Int) := (2*n+d)/(2*d)
def quant (v : Plane) (d : Int) : Plane := (roundGrid v.1 d, roundGrid v.2 d)
def signal : Plane := (3,4)
def bias := times 50 (5,12)
def total := plus (times 13 signal) bias

theorem bias_ratio : energy bias = 13*13*100*energy signal := by decide +kernel

theorem folded_grid : quant total 13 = (22,50) := by decide +kernel

theorem folded_error : energy (delta (times 13 (quant total 13)) total) = 13 := by
  decide +kernel

theorem isolated_error :
    energy (delta (plus (times 13 (quant signal 1)) bias) total) = 0 := by decide +kernel

theorem bias_fold_mutant :
    energy (delta (plus (times 13 (quant signal 1)) bias) total) <
    energy (delta (times 13 (quant total 13)) total) := by decide +kernel

def input : Plane := (6,8)
def branch := times 10 signal

theorem half_block : times 2 signal = input := by decide +kernel

theorem scaled_length : energy branch = 50*50 := by decide +kernel

theorem direction_unchanged : same branch 50 signal 5 := by
  unfold same
  decide +kernel

theorem bare_mixing : energy branch = 25*energy input ∧ energy input = 100 := by
  decide +kernel

theorem omitted_gain_error :
    energy (delta (residual input branch 50 1) (times 50 (plus input branch))) =
      50*50*2401 := by decide +kernel

theorem rescued_residual : residual input branch 50 50 = times 50 (36,48) := by
  decide +kernel

theorem undersized_cap :
    2*(100*qDen 10 100 - qNum 10 100) > 100*qDen 10 100 := by decide +kernel

theorem relative_error : (100*qDen 10 100 - qNum 10 100)*111 =
    100*(100*qDen 10 100) := by decide +kernel

theorem tail_separation :
    (rNum 30 1000*rDen 30 500 - rNum 30 500*rDen 30 1000)*5459 =
      4500*(rDen 30 500*rDen 30 1000) := by decide +kernel

theorem smooth_tail_distinct :
    0 < rNum 30 1000*rDen 30 500 - rNum 30 500*rDen 30 1000 ∧
    rNum 30 1000*rDen 30 500 - rNum 30 500*rDen 30 1000 <
      rDen 30 500*rDen 30 1000 := by decide +kernel

/-- Integer bucket index for grid step 1/10 after upper clamping. -/
def bucket (c z : Int) := roundGrid (10 * min c z) 1

theorem saturated_collision : bucket 30 500 = 300 ∧ bucket 30 1000 = 300 := by
  decide +kernel

theorem no_left_inverse (undo : Int → Int) (h : ∀ z, undo (bucket 30 z) = z) : False := by
  have eq := congrArg undo (saturated_collision.left.trans saturated_collision.right.symm)
  rw [h, h] at eq
  exact (show (500 : Int) ≠ 1000 by decide +kernel) eq

end CrossArchGaugeIntertwiner
