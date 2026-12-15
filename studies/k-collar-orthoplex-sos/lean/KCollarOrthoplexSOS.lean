-- SPDX-License-Identifier: Apache-2.0
-- Arithmetic adapted from studies/caelis-v1/lean/CaelisCayleyTriangle.lean
namespace KCollar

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

theorem zdiff_pos (p : Nat) : ZDiff p 0 = Int.ofNat p := by
  unfold ZDiff Int.subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]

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

/- Restarted budgets and finite sums. -/
theorem mulSwap (a b c : Nat) : a * (b * c) = b * (a * c) := by
  rw [← nat_mul_assoc_af, Nat.mul_comm a b, nat_mul_assoc_af]

theorem powSum (b n m : Nat) : b^(n+m) = b^n * b^m := by
  induction m with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ m ih => rw [← Nat.add_assoc, Nat.pow_succ, ih, Nat.pow_succ b m, nat_mul_assoc_af]

theorem cancelLE {x y z : Nat} (h : x + z ≤ y + z) : x ≤ y := by
  induction z with
  | zero => exact h
  | succ z ih => exact ih (Nat.le_of_succ_le_succ h)

theorem difference (j d : Nat) : j + d - j = d := by
  induction j with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ j ih => rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub, ih]

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem totalCongr {f g : Nat → Nat} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    total f n = total g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total f n + f n = total g n + g n
    rw [ih (fun i hi => h i (Nat.le.step hi)), h n (Nat.le_refl _)]

theorem splitHead (f : Nat → Nat) (n : Nat) :
    total f (n+1) = f 0 + total (fun i => f (i+1)) n := by
  induction n with
  | zero => exact Nat.zero_add _
  | succ n ih =>
    change total f (n+1) + f (n+1) = _ + (_ + _)
    rw [ih, Nat.add_assoc]

theorem iterateStep (a b n : Nat) (f : Nat → Nat)
    (h : ∀ j, j < n → b * f (j+1) ≤ a * f j) :
    b^n * f n ≤ a^n * f 0 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.pow_succ, nat_mul_assoc_af, Nat.pow_succ, nat_mul_assoc_af]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (h n (Nat.le_refl _)))
    rw [mulSwap, mulSwap (a^n)]
    exact Nat.mul_le_mul_left _ (ih fun j hj => h j (Nat.le.step hj))

def suffixSum (v : Nat → Nat) (j N : Nat) :=
  total (fun i => v (j+i)) (N+1-j)

theorem suffixHead (v : Nat → Nat) (j N : Nat) (h : j ≤ N) :
    suffixSum v j N = v j + suffixSum v (j+1) N := by
  obtain ⟨d, rfl⟩ := nat_exists_add_of_le h
  unfold suffixSum
  rw [Nat.succ_sub_succ_eq_sub, difference, Nat.add_assoc, difference, splitHead]
  apply congrArg (v j + ·)
  apply totalCongr
  intro i _
  rw [Nat.add_assoc, Nat.add_comm 1]

def Budget (v : Nat → Nat) (N p q : Nat) :=
  ∀ j, j < N → q * suffixSum v (j+1) N ≤ p * v j

theorem restartStep {v N p q} (h : Budget v N p q) (j : Nat) (hj : j < N) :
    (q+p) * suffixSum v (j+1) N ≤ p * suffixSum v j N := by
  rw [nat_add_mul_af, suffixHead v j N (Nat.le_of_lt hj), Nat.mul_add]
  exact Nat.add_le_add (h j hj) (Nat.le_refl _)

theorem restartBound {v N p q} (h : Budget v N p q) (hn : 1 ≤ N) :
    q * (q+p)^(N-1) * v N ≤ p^N * v 0 := by
  cases N with
  | zero => cases hn
  | succ n =>
    have t := iterateStep p (q+p) n (fun i => suffixSum v (i+1) (n+1))
      (fun i hi => restartStep h _ (Nat.succ_le_succ hi))
    have e : suffixSum v (n+1) (n+1) = v (n+1) := by
      rw [suffixHead v _ _ (Nat.le_refl _)]
      unfold suffixSum
      rw [Nat.sub_self]
      rfl
    rw [e] at t
    rw [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, nat_mul_assoc_af]
    apply Nat.le_trans (Nat.mul_le_mul_left q t)
    rw [mulSwap, Nat.pow_succ, nat_mul_assoc_af]
    exact Nat.mul_le_mul_left _ (h 0 (Nat.succ_pos _))

def extremal (N p q j : Nat) :=
  match N-j with
  | 0 => p^j
  | d+1 => q * (p^j * (q+p)^d)

theorem extremalTail (p q j d : Nat) :
    suffixSum (extremal (j+d) p q) j (j+d) = p^j * (q+p)^d := by
  induction d generalizing j with
  | zero =>
    rw [Nat.add_zero, suffixHead _ j j (Nat.le_refl _), Nat.pow_zero, Nat.mul_one]
    unfold suffixSum extremal
    rw [Nat.sub_self, Nat.sub_self]
    rfl
  | succ d ih =>
    rw [suffixHead _ j _ (Nat.le_add_right _ _)]
    have e : extremal (j+(d+1)) p q j = q * (p^j * (q+p)^d) := by
      unfold extremal
      rw [difference]
    rw [e, ← Nat.add_assoc, Nat.add_right_comm j d 1, ih, Nat.pow_succ, Nat.pow_succ]
    rw [Nat.mul_comm ((q+p)^d), nat_add_mul_af, Nat.mul_add, mulSwap (p^j) q, ← nat_mul_assoc_af (p^j) p]

theorem sharp (N p q : Nat) (hn : 1 ≤ N) :
    Budget (extremal N p q) N p q ∧
    q * (q+p)^(N-1) * extremal N p q N = p^N * extremal N p q 0 := by
  constructor
  · intro j hj
    obtain ⟨d, rfl⟩ := nat_exists_add_of_le hj
    rw [extremalTail, Nat.pow_succ]
    have e : j+1+d-j = d+1 := by rw [Nat.add_right_comm, Nat.add_assoc, difference]
    unfold extremal
    rw [e]
    change q * (p^j * p * (q+p)^d) ≤ p * (q * (p^j * (q+p)^d))
    rw [Nat.mul_comm (p^j), nat_mul_assoc_af, mulSwap q p]
    exact Nat.le_refl _
  · cases N with
    | zero => cases hn
    | succ n =>
      unfold extremal
      rw [Nat.sub_self, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      change q * (q+p)^n * p^(n+1) = p^(n+1) * (q * (p^0 * (q+p)^n))
      rw [Nat.pow_zero, Nat.one_mul, Nat.mul_comm]

theorem extremalEndpoints (n p q : Nat) :
    extremal (n+1) p q 0 = q * (q+p)^n ∧ extremal (n+1) p q (n+1) = p^(n+1) := by
  unfold extremal
  rw [Nat.sub_self, Nat.sub_zero]
  change q * (p^0 * (q+p)^n) = _ ∧ p^(n+1) = _
  rw [Nat.pow_zero, Nat.one_mul]
  exact ⟨rfl,rfl⟩

theorem totalScale (c n : Nat) (f : Nat → Nat) :
    c * total f n = total (fun i => c * f i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change c * (total f n + f n) = _ + _
    rw [Nat.mul_add, ih]

theorem totalAdd (n : Nat) (f g : Nat → Nat) :
    total f n + total g n = total (fun i => f i + g i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (total f n + f n) + (total g n + g n) = _ + _
    rw [nat_four_swap, ih]

/- Homogeneous collar weights and Lyapunov decay. -/
def H (k a b m : Nat) := total (fun r => a^r * b^(k-1-r)) (k-m)
def W (k a b : Nat) (v : Nat → Nat) (j : Nat) :=
  total (fun m => H k a b m * v (j+m)) k
def window (k : Nat) (v : Nat → Nat) (j : Nat) :=
  total (fun i => v (j+1+i)) k

theorem weightOutside (k a b m : Nat) (h : k ≤ m) : H k a b m = 0 := by
  obtain ⟨d, rfl⟩ := nat_exists_add_of_le h
  have e : k - (k+d) = 0 := by
    induction k with
    | zero => rw [Nat.zero_sub]
    | succ k ih => rw [Nat.succ_add, Nat.succ_sub_succ_eq_sub]; exact ih (Nat.le_add_right _ _)
  unfold H
  rw [e]
  rfl

theorem weightStep (k a b m : Nat) (hm : m < k) :
    b * H k a b m = b^k + a * H k a b (m+1) := by
  obtain ⟨d, rfl⟩ := nat_exists_add_of_le hm
  have e : m+1+d-m = d+1 := by rw [Nat.add_right_comm, Nat.add_assoc, difference]
  unfold H
  rw [e, difference, splitHead, Nat.mul_add, Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
  rw [Nat.add_right_comm m 1 d, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
    Nat.pow_succ b, Nat.mul_comm b]
  apply congrArg (b^(m+d)*b + ·)
  rw [totalScale, totalScale]
  apply totalCongr
  intro i hi
  obtain ⟨t, ht⟩ := nat_exists_add_of_le (Nat.le_trans hi (Nat.le_add_left d m))
  rw [← ht, difference, Nat.add_right_comm i 1 t, Nat.add_assoc, difference,
    Nat.pow_succ, Nat.pow_succ, mulSwap b, Nat.mul_comm b, ← nat_mul_assoc_af,
    Nat.mul_comm (a^i), nat_mul_assoc_af, nat_mul_assoc_af]

theorem shiftW (k a b : Nat) (v : Nat → Nat) (j : Nat) :
    W k a b v j = H k a b 0 * v j +
      total (fun i => H k a b (i+1) * v (j+1+i)) k := by
  have h := splitHead (fun i => H k a b i * v (j+i)) k
  change W k a b v j + H k a b k * v (j+k) = _ at h
  have e : H k a b k = 0 := by unfold H; rw [Nat.sub_self]; rfl
  rw [e, Nat.zero_mul, Nat.add_zero] at h
  rw [h]
  apply congrArg (H k a b 0 * v j + ·)
  apply totalCongr
  intro i _
  rw [Nat.add_assoc, Nat.add_comm 1]

theorem telescope (k a b : Nat) (v : Nat → Nat) (j : Nat) :
    b * W k a b v (j+1) + a * H k a b 0 * v j =
    a * W k a b v j + b^k * window k v j := by
  rw [shiftW k a b v j, Nat.mul_add, Nat.add_assoc, Nat.add_comm, nat_mul_assoc_af]
  apply congrArg (a * (H k a b 0 * v j) + ·)
  unfold W window
  rw [totalScale, totalScale, totalScale, totalAdd]
  apply totalCongr
  intro i hi
  rw [← nat_mul_assoc_af, weightStep _ _ _ _ hi, nat_add_mul_af, Nat.add_comm,
    nat_mul_assoc_af]

def Collar (k a b : Nat) (v : Nat → Nat) (j : Nat) :=
  b^k * window k v j ≤ a * H k a b 0 * v j

theorem collarDecay (k a b n : Nat) (v : Nat → Nat)
    (h : ∀ j, j < n → Collar k a b v j) :
    b^n * W k a b v n ≤ a^n * W k a b v 0 := by
  apply iterateStep
  intro j hj
  apply cancelLE (z := a * H k a b 0 * v j)
  rw [telescope]
  exact Nat.add_le_add (Nat.le_refl _) (h j hj)

theorem endpoint (k a b n : Nat) (v : Nat → Nat) (hk : 1 ≤ k)
    (h : ∀ j, j < n → Collar k a b v j) :
    b^(n+k-1) * v (n+k-1) ≤ a^n * W k a b v 0 := by
  apply Nat.le_trans _ (collarDecay k a b n v h)
  cases k with
  | zero => cases hk
  | succ k =>
    rw [← Nat.add_assoc, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, powSum, nat_mul_assoc_af]
    apply Nat.mul_le_mul_left
    have e : H (k+1) a b k = b^k := by
      unfold H
      rw [difference, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      change 0 + a^0 * b^(k-0) = _
      rw [Nat.zero_add, Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    unfold W
    rw [total, e]
    exact Nat.le_add_left _ _

def burst (a b : Nat) : Nat → Nat
  | 0 => b^2
  | 1 => a*b + a^2
  | _ => 0

theorem burstGap (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    Collar 2 a b (burst a b) 0 ∧
    a * burst a b 0 < b * burst a b 1 ∧
    b * burst a b 1 ≤ a * W 2 a b (burst a b) 0 := by
  have c : Collar 2 a b (burst a b) 0 := by
    change b^2 * (0 + (a*b + a^2) + 0) ≤ a * (0 + a^0*b^1 + a^1*b^0) * b^2
    simp only [Nat.zero_add, Nat.add_zero, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
      Nat.mul_one, Nat.mul_add]
    rw [← Nat.mul_add, Nat.mul_comm (b*b)]
    exact Nat.le_refl _
  refine ⟨c, ?_, ?_⟩
  · change a * b^2 < b * (a*b + a^2)
    rw [Nat.mul_add, mulSwap b a, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [Nat.pow_succ a, Nat.pow_succ a, Nat.pow_zero, Nat.one_mul]
    exact Nat.add_lt_add_left (Nat.mul_pos hb (Nat.mul_pos ha ha)) _
  · have t := collarDecay 2 a b 1 (burst a b) (by
      intro j hj
      cases j with
      | zero => exact c
      | succ j => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hj)))
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at t
    apply Nat.le_trans _ t
    apply Nat.mul_le_mul_left
    rw [shiftW]
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    change burst a b 1 ≤ (0 + a^0*b^1 + a^1*b^0) * burst a b 1
    simp only [Nat.zero_add, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
    have u := Nat.mul_le_mul_right (burst a b 1) (Nat.le_trans hb (Nat.le_add_right b a))
    rw [Nat.one_mul] at u
    exact u

/- Ordered Gram sums. For either sign on axis i, the other sign contributes
   f(-1). On each different axis both signs contribute f(0). -/
def axisBlock (f : Int → Nat) (i j : Nat) :=
  if i = j then f (-1) else 2 * f 0

/-- Gram entry of signed coordinate axes. -/
def signedGram (i j : Nat) (s t : Bool) : Int :=
  if i = j then (if s = t then 1 else -1) else 0

def offDiagonal (f : Int → Nat) (i j : Nat) (s t : Bool) :=
  if i = j ∧ s = t then 0 else f (signedGram i j s t)

theorem signedRow (f : Int → Nat) (i j : Nat) (s : Bool) :
    offDiagonal f i j s true + offDiagonal f i j s false = axisBlock f i j := by
  unfold offDiagonal signedGram axisBlock
  by_cases e : i = j
  · rw [ite_eq_left e, ite_eq_left e, ite_eq_left e]
    subst j
    cases s with
    | false =>
      rw [ite_eq_right (fun h => Bool.false_ne_true h.2),
        ite_eq_left (And.intro (Eq.refl i) (Eq.refl false)), Nat.add_zero]
      rfl
    | true =>
      rw [ite_eq_left (And.intro (Eq.refl i) (Eq.refl true)),
        ite_eq_right (fun h => Bool.false_ne_true h.2.symm), Nat.zero_add]
      rfl
  · rw [ite_eq_right e, ite_eq_right e, ite_eq_right e,
      ite_eq_right (fun h => e h.1), ite_eq_right (fun h => e h.1)]
    rw [show 2 = 1+1 from rfl, nat_add_mul_af, Nat.one_mul]

def gramSum (r : Nat) (f : Int → Nat) :=
  total (fun i => 2 * total (axisBlock f i) r) r

theorem constantSum (n c : Nat) : total (fun _ => c) n = n*c := by
  induction n with
  | zero => exact (Nat.zero_mul c).symm
  | succ n ih => rw [total, ih, nat_add_mul_af, Nat.one_mul]

theorem axisRow (f : Int → Nat) (n i : Nat) (hi : i < n+1) :
    total (axisBlock f i) (n+1) = f (-1) + n * (2 * f 0) := by
  induction n with
  | zero =>
    cases i with
    | zero => rw [total, Nat.zero_mul, Nat.add_zero]; exact Nat.zero_add _
    | succ i => cases Nat.le_of_succ_le_succ hi
  | succ n ih =>
    rw [total]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl h =>
      subst i
      have t : total (axisBlock f (n+1)) (n+1) = total (fun _ => 2*f 0) (n+1) := by
        apply totalCongr
        intro j hj
        unfold axisBlock
        rw [ite_eq_right (Ne.symm (Nat.ne_of_lt hj))]
      rw [t, constantSum, Nat.add_comm]
      unfold axisBlock
      rw [ite_eq_left rfl]
    | inr h =>
      rw [ih h, Nat.add_assoc, nat_add_mul_af, Nat.one_mul]
      unfold axisBlock
      rw [ite_eq_right (Nat.ne_of_lt h)]

theorem gramFormula (r : Nat) (hr : 1 ≤ r) (f : Int → Nat) :
    gramSum r f = 2*r*f (-1) + 4*r*(r-1)*f 0 := by
  cases r with
  | zero => cases hr
  | succ n =>
    have t : gramSum (n+1) f =
        total (fun _ => 2 * (f (-1) + n * (2*f 0))) (n+1) := by
      apply totalCongr
      intro i hi
      rw [axisRow f n i hi]
    rw [t, constantSum, Nat.succ_sub_succ_eq_sub, Nat.sub_zero,
      Nat.mul_add, Nat.mul_add, ← nat_mul_assoc_af (n+1) 2, Nat.mul_comm (n+1) 2]
    apply congrArg (2*(n+1)*f (-1) + ·)
    rw [mulSwap n 2, ← nat_mul_assoc_af 2 2, ← nat_mul_assoc_af, Nat.mul_comm (n+1) 4,
      ← nat_mul_assoc_af]

def kernel (m : Nat) (u : Int) := (1+u).toNat ^ m

theorem orthoplex (r m : Nat) (hr : 1 ≤ r) (hm : 1 ≤ m) :
    gramSum r (fun u => if u = -1 then 1 else 0) = 2*r ∧
    gramSum r (fun u => if u = 0 then 1 else 0) = 4*r*(r-1) ∧
    2*r*(2*r-1) = 2*r + 4*r*(r-1) ∧
    gramSum r (kernel m) = 4*r*(r-1) := by
  rw [gramFormula r hr, gramFormula r hr, gramFormula r hr]
  change 2*r*1 + 4*r*(r-1)*0 = _ ∧ 2*r*0 + 4*r*(r-1)*1 = _ ∧
    _ ∧ 2*r*0^m + 4*r*(r-1)*1^m = _
  rw [Nat.zero_pow hm, Nat.one_pow, Nat.mul_one, Nat.mul_zero, Nat.add_zero,
    Nat.mul_zero, Nat.mul_one, Nat.zero_add]
  refine ⟨rfl, rfl, ?_, rfl⟩
  cases r with
  | zero => cases hr
  | succ n =>
    have e : 2*(n+1)-1 = 1 + 2*n := by
      rw [Nat.mul_add, Nat.mul_one, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.add_comm]
    rw [e, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.mul_add _ 1, Nat.mul_one,
      ← nat_mul_assoc_af, Nat.mul_comm _ 2, ← nat_mul_assoc_af]

theorem positiveAxis (r : Nat) (v : Nat → Int) (h : ∃ i, i < r ∧ v i ≠ 0) :
    ∃ i, i < r ∧ (0 < v i ∨ 0 < -v i) := by
  obtain ⟨i, hi, hv⟩ := h
  refine ⟨i, hi, ?_⟩
  have pos (n : Nat) : (0 : Int) < Int.ofNat (n+1) := by
    apply (izdiff_le_iff_nonneg _ _).2
    exact ⟨n, congrArg Int.ofNat (Nat.add_comm n 1)⟩
  cases e : v i with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (hv e)
    | succ n => exact Or.inl (pos n)
  | negSucc n => exact Or.inr (pos n)

abbrev Vec := Int × Int × Int
def dot (u v : Vec) := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

def pairs : List Vec → List Int
  | [] => []
  | u::us => us.map (dot u) ++ us.map (fun v => dot v u) ++ pairs us

def energy (ds : List Int) (D : Int) (m : Nat) :=
  ds.foldl (fun acc d => acc + (D+d)^m) 0

def tetra : List Vec := [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
def pent : List Vec := [(3,4,0),(3,-4,0),(-3,4,0),(-3,-4,0),(-5,0,0)]
def seven : List Vec := [(3,0,0),(-3,0,0),(0,3,0),(0,-3,0),(0,0,3),(0,0,-3),(2,2,1)]

theorem simplex :
    tetra.all (fun v => decide (dot v v = 3)) = true ∧
    pairs tetra = List.replicate 12 (-1) ∧
    energy (pairs tetra) 3 2 = 12*2^2 ∧ energy (pairs tetra) 3 3 = 12*2^3 ∧
    energy (pairs tetra) 3 4 = 12*2^4 ∧ energy (pairs tetra) 0 2 = 12 := by decide

def jump (vs : List Vec) (D peak base : Int) : Bool :=
  vs.all (fun v => decide (dot v v = D)) &&
  (pairs vs).any (fun d => decide (d = peak)) && (pairs vs).all (fun d => decide (d ≤ peak)) &&
  decide (0 < peak) && [2,4,6].all (fun m => decide (base*D^m < energy (pairs vs) D m))

set_option maxHeartbeats 2000000 in
theorem fivePoint : jump pent 25 15 8 = true ∧ (pairs pent).any (fun d => decide (d = 7)) = true := by decide

set_option maxHeartbeats 2000000 in
theorem sevenPoint : jump seven 9 6 24 = true := by decide

/- Integer polynomial identities. -/
theorem square (x : Int) : x^2 = x*x := by
  have h (n : Nat) : n^2 = n*n := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  cases x with
  | ofNat n => exact congrArg Int.ofNat (h n)
  | negSucc n => exact congrArg Int.ofNat (h (n+1))

theorem fourth (x : Int) : x^4 = x^2*x^2 := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (powSum n 2 2)
  | negSucc n => exact congrArg Int.ofNat (powSum (n+1) 2 2)

theorem addSwap (x y z : Int) : x + (y + z) = y + (x + z) := by
  rw [← iadd_assoc, iadd_comm x y, iadd_assoc]

theorem productSwap (x y z : Int) : x * (y * z) = y * (x * z) := by
  rw [← imul_assoc, imul_comm x y, imul_assoc]

def motzkin (x y : Int) := x^4*y^2 + x^2*y^4 - 3*x^2*y^2 + 1

theorem quadratic (s : Int) : s*(s-3) = (s-2)^2 + (s-4) := by
  calc
    _ = s*(s-3) + ((s+4) + -(s+4)) := by rw [iadd_neg_right, iadd_zero]
    _ = _ := by
      rw [square, show (3:Int) = 1+1+1 from rfl, show (2:Int) = 1+1 from rfl,
        show (4:Int) = 1+1+1+1 from rfl]
      simp only [isub_eq, imul_add, iadd_mul, ineg_add, ineg_mul, imul_neg,
        ineg_neg, ione_mul, imul_one]
      conv => lhs; simp only [iadd_assoc, iadd_comm, addSwap]
      conv => rhs; simp only [iadd_assoc, iadd_comm, addSwap]

theorem sideSquares (u v : Int) :
    v*(u-1)^2 + u*(v-1)^2 = u*v*(u+v-4) + (u+v) := by
  rw [square, square, show (4:Int) = 1+1+1+1 from rfl]
  conv => lhs; simp only [isub_eq, imul_add, iadd_mul, ineg_add, ineg_mul, imul_neg, ineg_neg, ione_mul, imul_one]
  conv => rhs; simp only [isub_eq, imul_add, iadd_mul, ineg_add, ineg_mul, imul_neg, ineg_neg, ione_mul, imul_one]
  conv => lhs; simp only [imul_comm, productSwap, iadd_assoc, iadd_comm, addSwap]
  conv => rhs; simp only [imul_comm, productSwap, iadd_assoc, iadd_comm, addSwap]

theorem factorM (x y : Int) : motzkin x y = x^2*y^2*(x^2+y^2-3)+1 := by
  unfold motzkin
  rw [fourth, fourth, imul_sub, imul_add]
  conv => lhs; simp only [imul_assoc, imul_comm, productSwap]
  conv => rhs; simp only [imul_assoc, imul_comm, productSwap]

theorem productSquare (x y : Int) : (x*y)^2 = x^2*y^2 := by
  rw [square, square, square, imul_four_swap]

theorem reznick (x y : Int) :
    (x^2+y^2) * motzkin x y =
    (x*y*(x^2+y^2-2))^2 + (y*(x^2-1))^2 + (x*(y^2-1))^2 := by
  rw [factorM, imul_add, imul_one, productSwap, quadratic, imul_add,
    productSquare, productSquare x y, productSquare y, productSquare x,
    iadd_assoc, iadd_assoc, sideSquares]

theorem nnAdd {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x+y :=
  iadd_le_iadd_af hx hy

theorem nnSquare (x : Int) : 0 ≤ x^2 := by
  rw [square]
  exact isq_nonneg_af x

theorem zeroParts {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y = 0) :
    x = 0 ∧ y = 0 := by
  obtain ⟨m, hm⟩ := (izdiff_le_iff_nonneg _ _).1 hx
  obtain ⟨n, hn⟩ := (izdiff_le_iff_nonneg _ _).1 hy
  rw [izero_add] at hm hn
  rw [hm, hn] at h ⊢
  have e : m+n = 0 := Int.ofNat.inj h
  rw [Nat.eq_zero_of_add_eq_zero_left e, Nat.eq_zero_of_add_eq_zero_right e]
  exact ⟨rfl,rfl⟩

theorem squareZero (x : Int) (h : x^2 = 0) : x = 0 := by
  rw [square] at h
  cases x with
  | ofNat n =>
    have e : n*n = 0 := Int.ofNat.inj h
    exact congrArg Int.ofNat ((Nat.mul_eq_zero.mp e).elim id id)
  | negSucc n =>
    have e : (n+1)*(n+1) = 0 := Int.ofNat.inj h
    exact False.elim (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) e)

theorem cancelPositive {x y : Int} (hx : 0 ≤ x) (hne : x ≠ 0) (h : 0 ≤ x*y) :
    0 ≤ y := by
  obtain ⟨m, hm⟩ := (izdiff_le_iff_nonneg _ _).1 hx
  rw [izero_add] at hm
  cases y with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n =>
    have e : Int.negSucc n = -Int.ofNat (n+1) := rfl
    rw [e, imul_neg] at h
    have z := (zeroParts (imul_nonneg_af hx (Int.natCast_nonneg (n+1))) h
      (iadd_neg_right _)).1
    rw [hm] at z
    have t : m*(n+1) = 0 := Int.ofNat.inj z
    cases Nat.mul_eq_zero.mp t with
    | inl u => rw [u] at hm; exact False.elim (hne hm)
    | inr u => cases u

theorem motzkinNonnegative (x y : Int) : 0 ≤ motzkin x y := by
  have hx := nnSquare x
  have hy := nnSquare y
  by_cases h : x^2+y^2 = 0
  · obtain ⟨u,v⟩ := zeroParts hx hy h
    rw [squareZero x u, squareZero y v]
    exact Int.natCast_nonneg 1
  · apply cancelPositive (nnAdd hx hy) h
    rw [reznick]
    exact nnAdd (nnAdd (nnSquare _) (nnSquare _)) (nnSquare _)

/- Coefficients of an arbitrary cubic, in increasing total degree. -/
structure Deg3Poly where
  c00 : Int
  c10 : Int
  c01 : Int
  c20 : Int
  c11 : Int
  c02 : Int
  c30 : Int
  c21 : Int
  c12 : Int
  c03 : Int

/-- Convolution of the ten coefficients, collecting symmetric terms. -/
def squareCoeff (p : Deg3Poly) : Nat → Nat → Int
  | 0, 0 => p.c00^2
  | 1, 0 => 2*p.c00*p.c10
  | 0, 1 => 2*p.c00*p.c01
  | 2, 0 => 2*p.c00*p.c20 + p.c10^2
  | 1, 1 => 2*p.c00*p.c11 + 2*p.c01*p.c10
  | 0, 2 => 2*p.c00*p.c02 + p.c01^2
  | 3, 0 => 2*p.c00*p.c30 + 2*p.c10*p.c20
  | 2, 1 => 2*p.c00*p.c21 + 2*p.c10*p.c11 + 2*p.c01*p.c20
  | 1, 2 => 2*p.c00*p.c12 + 2*p.c01*p.c11 + 2*p.c02*p.c10
  | 0, 3 => 2*p.c00*p.c03 + 2*p.c01*p.c02
  | 4, 0 => 2*p.c10*p.c30 + p.c20^2
  | 3, 1 => 2*p.c10*p.c21 + 2*p.c01*p.c30 + 2*p.c11*p.c20
  | 2, 2 => 2*p.c10*p.c12 + 2*p.c01*p.c21 + p.c11^2 + 2*p.c02*p.c20
  | 1, 3 => 2*p.c01*p.c12 + 2*p.c02*p.c11 + 2*p.c03*p.c10
  | 0, 4 => 2*p.c01*p.c03 + p.c02^2
  | 5, 0 => 2*p.c20*p.c30
  | 4, 1 => 2*p.c20*p.c21 + 2*p.c11*p.c30
  | 3, 2 => 2*p.c11*p.c21 + 2*p.c02*p.c30 + 2*p.c12*p.c20
  | 2, 3 => 2*p.c11*p.c12 + 2*p.c02*p.c21 + 2*p.c03*p.c20
  | 1, 4 => 2*p.c02*p.c12 + 2*p.c03*p.c11
  | 0, 5 => 2*p.c02*p.c03
  | 6, 0 => p.c30^2
  | 5, 1 => 2*p.c21*p.c30
  | 4, 2 => p.c21^2 + 2*p.c12*p.c30
  | 3, 3 => 2*p.c12*p.c21 + 2*p.c03*p.c30
  | 2, 4 => p.c12^2 + 2*p.c03*p.c21
  | 1, 5 => 2*p.c03*p.c12
  | 0, 6 => p.c03^2
  | _, _ => 0

def motzkinCoeff : Nat → Nat → Int
  | 0, 0 | 4, 2 | 2, 4 => 1
  | 2, 2 => -3
  | _, _ => 0

def sosCoeff : List Deg3Poly → Nat → Nat → Int
  | [], _, _ => 0
  | p::ps, i, j => squareCoeff p i j + sosCoeff ps i j

def IsSquareColumn (ps : List Deg3Poly) (i j : Nat) (c : Deg3Poly → Int) :=
  ∀ p, p ∈ ps → squareCoeff p i j = (c p)^2

theorem columnNN {ps i j c} (h : IsSquareColumn ps i j c) : 0 ≤ sosCoeff ps i j := by
  induction ps with
  | nil => exact ile_refl_af 0
  | cons p ps ih =>
    rw [sosCoeff, h p (.head _)]
    exact nnAdd (nnSquare _) (ih fun q hq => h q (.tail _ hq))

theorem eliminate {ps i j} (c : Deg3Poly → Int) (hz : sosCoeff ps i j = 0)
    (h : IsSquareColumn ps i j c) : ∀ p, p ∈ ps → c p = 0 := by
  induction ps with
  | nil => intro p hp; cases hp
  | cons p ps ih =>
    have ht : IsSquareColumn ps i j c := fun q hq => h q (.tail _ hq)
    rw [sosCoeff, h p (.head _)] at hz
    obtain ⟨u,v⟩ := zeroParts (nnSquare _) (columnNN ht) hz
    intro q hq
    cases hq with
    | head => exact squareZero _ u
    | tail _ hq => exact ih v ht q hq

theorem notSOS (ps : List Deg3Poly)
    (matchAll : ∀ i j, i+j ≤ 6 → sosCoeff ps i j = motzkinCoeff i j) : False := by
  have x3 := eliminate Deg3Poly.c30 (matchAll 6 0 (by decide)) (fun _ _ => rfl)
  have y3 := eliminate Deg3Poly.c03 (matchAll 0 6 (by decide)) (fun _ _ => rfl)
  have x2 := eliminate Deg3Poly.c20 (matchAll 4 0 (by decide)) (by
    intro p hp
    rw [squareCoeff, x3 p hp, imul_zero, izero_add])
  have y2 := eliminate Deg3Poly.c02 (matchAll 0 4 (by decide)) (by
    intro p hp
    rw [squareCoeff, y3 p hp, imul_zero, izero_add])
  have x1 := eliminate Deg3Poly.c10 (matchAll 2 0 (by decide)) (by
    intro p hp
    rw [squareCoeff, x2 p hp, imul_zero, izero_add])
  have y1 := eliminate Deg3Poly.c01 (matchAll 0 2 (by decide)) (by
    intro p hp
    rw [squareCoeff, y2 p hp, imul_zero, izero_add])
  have h : IsSquareColumn ps 2 2 Deg3Poly.c11 := by
    intro p hp
    rw [squareCoeff, x1 p hp, y1 p hp, x2 p hp, imul_zero, izero_mul, izero_mul,
      imul_zero, izero_add, izero_add, iadd_zero]
  have bad := columnNN h
  rw [matchAll 2 2 (by decide)] at bad
  exact (by decide : ¬ (0:Int) ≤ -3) bad

/- Moments on the Newton cage (1, xy, x²y, xy²). -/
def moment : Nat → Nat → Int
  | 0, 0 | 4, 2 | 2, 4 => 1
  | 2, 2 => 2
  | _, _ => 0

def L (f : Nat → Nat → Int) := f 0 0 + 2*f 2 2 + f 4 2 + f 2 4

def cage (a b c d : Int) : Deg3Poly := ⟨a,0,0,0,b,0,0,c,d,0⟩

def basis : List (Nat × Nat) := [(0,0),(1,1),(2,1),(1,2)]
def momentMatrix := basis.map fun u =>
  basis.map fun v => moment (u.1+v.1) (u.2+v.2)

/-- For a diagonal matrix each leading minor is the corresponding prefix product. -/
def diagonalMinor (mat : List (List Int)) (n : Nat) : Int := aux n mat
where
  aux : Nat → List (List Int) → Int
    | 0, _ => 1
    | _+1, [] => 0
    | _+1, []::_ => 0
    | k+1, (x::_)::rest => x * aux k (rest.map List.tail)

theorem sylvester :
    momentMatrix = [[1,0,0,0],[0,2,0,0],[0,0,1,0],[0,0,0,1]] ∧
    [1,2,3,4].map (diagonalMinor momentMatrix) = [1,2,2,2] ∧
    (0:Int) < 1 ∧ (0:Int) < 2 := by decide

theorem cagePositive (a b c d : Int) :
    L (squareCoeff (cage a b c d)) = a^2 + 2*b^2 + c^2 + d^2 ∧
    0 ≤ L (squareCoeff (cage a b c d)) := by
  have h : L (squareCoeff (cage a b c d)) = a^2 + 2*b^2 + c^2 + d^2 := by
    change a^2 + 2*(2*0*d + 2*0*c + b^2 + 2*0*0) + (c^2 + 2*d*0) +
      (d^2 + 2*0*c) = _
    rw [imul_zero, izero_mul, izero_mul, izero_mul, izero_add, izero_add,
      iadd_zero, imul_zero, iadd_zero, iadd_zero]
  rw [h, itwo_mul]
  exact ⟨rfl, nnAdd (nnAdd (nnAdd (nnSquare a) (nnAdd (nnSquare b) (nnSquare b)))
    (nnSquare c)) (nnSquare d)⟩

theorem separates : L motzkinCoeff = -3 ∧ L motzkinCoeff < 0 := by decide

/-- Horner sums with coefficients (1,...,1) and (r,r-1,...,1). -/
def geometric (s : Int) : Nat → Int
  | 0 => 1
  | r+1 => 1 + s * geometric s r

def triangle (s : Int) : Nat → Int
  | 0 => 0
  | r+1 => Int.ofNat (r+1) + s * triangle s r

theorem boundedMultiplier (r : Nat) (s : Int) :
    geometric s r + (1-s)*triangle s r = Int.ofNat (r+1) := by
  induction r with
  | zero => rw [triangle, imul_zero, iadd_zero]; rfl
  | succ r ih =>
    rw [geometric, triangle, imul_add (1-s), productSwap (1-s) s,
      iadd_four_swap, ← imul_add, ih, isub_mul, ione_mul, iadd_assoc, isub_eq,
      iadd_assoc, iadd_neg_left, iadd_zero, iadd_comm]
    rfl

end KCollar
