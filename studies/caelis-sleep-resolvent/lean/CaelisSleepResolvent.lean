/-
  SPDX-License-Identifier: Apache-2.0
  Cleared integer operators for sleep filtering, finite quadrature and frame lock.
  The constructive arithmetic and finite sums are adapted from CaelisContinuumInversion.
  Matrix equality below is entrywise on the indicated rectangle. Values outside it
  are irrelevant. Rational identities use common denominators throughout.
  The ridge parameter is an integer (`l : Int`) and `S` is an integer matrix, so the
  Families 1-3 theorems cover lambda in Z>=0 (a = 1/lambda in {1, 1/2, 1/3, ...}).
  A rational ridge a = a_n/a_d is handled only through the cleared `ridge`/`pencil`
  form (`ridge_resolvent_decode`, `ridge_normal`).
-/
prelude
import Init.NotationExtra
import Init.TacticsExtra
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.RCases

namespace CaelisSleepResolvent

def ZDiff (p n : Nat) : Int := Int.subNatNat p n

private theorem nat_add_mul_af (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem nat_mul_assoc_af (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction a with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ a ih =>
    rw [nat_add_mul_af a 1 b, Nat.one_mul, nat_add_mul_af (a * b) b c, ih]
    rw [nat_add_mul_af a 1 (b * c), Nat.one_mul]

private theorem nat_beq_true_eq_af {a b : Nat} (h : Nat.beq a b = true) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b' => exact False.elim (Bool.noConfusion h)
  | succ a' ih =>
    cases b with
    | zero => exact False.elim (Bool.noConfusion h)
    | succ b' => exact congrArg Nat.succ (ih h)

private theorem nat_beq_self_af (a : Nat) : Nat.beq a a = true := by
  induction a with
  | zero => rfl
  | succ a' ih => exact ih

private theorem nat_beq_false_of_ne_af {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (h (nat_beq_true_eq_af hb))

private theorem zdiff_pos (p : Nat) : ZDiff p 0 = Int.ofNat p := by
  unfold ZDiff Int.subNatNat
  rw [Nat.zero_sub, Nat.sub_zero]

private theorem zdiff_succ_succ (p n : Nat) : ZDiff (p + 1) (n + 1) = ZDiff p n := by
  unfold ZDiff Int.subNatNat
  have h1 : (n + 1) - (p + 1) = n - p := Nat.succ_sub_succ_eq_sub n p
  have h2 : (p + 1) - (n + 1) = p - n := Nat.succ_sub_succ_eq_sub p n
  rw [h1]
  cases hsub : n - p with
  | zero => exact congrArg Int.ofNat h2
  | succ k => rfl

private theorem zdiff_add_add (p n k : Nat) : ZDiff (p + k) (n + k) = ZDiff p n := by
  induction k with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, Nat.add_succ, zdiff_succ_succ]
    exact ih

private theorem zdiff_pos_shift (k n : Nat) : ZDiff (n + k) n = Int.ofNat k := by
  rw [Nat.add_comm n k]
  have h := zdiff_add_add k 0 n
  rw [Nat.zero_add] at h
  rw [h]
  exact zdiff_pos k

private theorem zdiff_neg_shift (p k : Nat) : ZDiff p (p + (k + 1)) = Int.negSucc k := by
  rw [Nat.add_comm p (k + 1)]
  have h := zdiff_add_add 0 (k + 1) p
  rw [Nat.zero_add] at h
  rw [h]
  rfl

private theorem zdiff_self_zero (p : Nat) : ZDiff p p = 0 := by
  have h := zdiff_pos_shift 0 p
  rw [Nat.add_zero] at h
  exact h

private theorem nat_exists_add_of_le {a b : Nat} (h : a ≤ b) : ∃ k : Nat, a + k = b := by
  induction h with
  | refl => exact ⟨0, Nat.add_zero a⟩
  | step _ ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [← Nat.add_assoc, hk]

private theorem zdiff_decomp (p n : Nat) :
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

private theorem zdiff_eq_of_cross {a b c d : Nat} (h : a + d = c + b) : ZDiff a b = ZDiff c d := by
  have h1 : ZDiff a b = ZDiff (a + d) (b + d) := (zdiff_add_add a b d).symm
  have h2 : ZDiff c d = ZDiff (c + b) (d + b) := (zdiff_add_add c d b).symm
  rw [h1, h2, h, Nat.add_comm b d]

private theorem int_as_zdiff (x : Int) : ∃ p n : Nat, x = ZDiff p n := by
  cases x with
  | ofNat p => exact ⟨p, 0, (zdiff_pos p).symm⟩
  | negSucc n => exact ⟨0, n + 1, rfl⟩

private theorem nat_four_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), Nat.add_comm b (c + d)]
  rw [Nat.add_assoc c d b, Nat.add_comm d b, ← Nat.add_assoc a c (b + d)]

private theorem zdiff_add (a b c d : Nat) : ZDiff a b + ZDiff c d = ZDiff (a + c) (b + d) := by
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

private theorem zdiff_neg (a b : Nat) : -(ZDiff a b) = ZDiff b a := by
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

private theorem zdiff_mul (a b c d : Nat) : ZDiff a b * ZDiff c d = ZDiff (a * c + b * d) (a * d + b * c) := by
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

private theorem iadd_comm (x y : Int) : x + y = y + x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_add, zdiff_add, Nat.add_comm a c, Nat.add_comm b d]

private theorem iadd_assoc (x y z : Int) : (x + y) + z = x + (y + z) := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rcases int_as_zdiff z with ⟨e, f, rfl⟩
  rw [zdiff_add, zdiff_add, zdiff_add, zdiff_add, Nat.add_assoc, Nat.add_assoc]

private theorem iadd_four_swap (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [iadd_assoc a b (c + d), iadd_comm b (c + d)]
  rw [iadd_assoc c d b, iadd_comm d b, ← iadd_assoc a c (b + d)]

private theorem iadd_zero (x : Int) : x + 0 = x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  have h0 : (0 : Int) = ZDiff 0 0 := rfl
  rw [h0, zdiff_add, Nat.add_zero, Nat.add_zero]

private theorem izero_add (x : Int) : 0 + x = x := by
  rw [iadd_comm, iadd_zero]

private theorem iadd_neg_right (x : Int) : x + -x = 0 := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rw [zdiff_neg, zdiff_add, Nat.add_comm b a]
  exact zdiff_self_zero (a + b)

private theorem iadd_neg_left (x : Int) : -x + x = 0 := by
  rw [iadd_comm, iadd_neg_right]

private theorem ineg_neg (x : Int) : -(-x) = x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rw [zdiff_neg, zdiff_neg]

private theorem ineg_add (x y : Int) : -(x + y) = -x + -y := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_add, zdiff_neg, zdiff_neg, zdiff_neg, zdiff_add]

private theorem isub_eq (x y : Int) : x - y = x + -y := rfl

private theorem isub_self (x : Int) : x - x = 0 := iadd_neg_right x

private theorem imul_comm (x y : Int) : x * y = y * x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_mul, zdiff_mul, Nat.mul_comm a c, Nat.mul_comm b d, Nat.mul_comm a d, Nat.mul_comm b c]
  rw [Nat.add_comm (d * a) (c * b)]

private theorem imul_assoc (x y z : Int) : (x * y) * z = x * (y * z) := by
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

private theorem imul_four_swap (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [imul_assoc a b (c * d), imul_comm b (c * d)]
  rw [imul_assoc c d b, imul_comm d b, ← imul_assoc a c (b * d)]

private theorem imul_add (x y z : Int) : x * (y + z) = x * y + x * z := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rcases int_as_zdiff z with ⟨e, f, rfl⟩
  rw [zdiff_add, zdiff_mul, zdiff_mul, zdiff_mul, zdiff_add]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_four_swap (a * c) (a * e) (b * d) (b * f)]
  rw [nat_four_swap (a * d) (a * f) (b * c) (b * e)]

private theorem iadd_mul (x y z : Int) : (x + y) * z = x * z + y * z := by
  rw [imul_comm, imul_add, imul_comm z x, imul_comm z y]

private theorem imul_zero (x : Int) : x * 0 = 0 := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  have h0 : (0 : Int) = ZDiff 0 0 := rfl
  rw [h0, zdiff_mul, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]

private theorem izero_mul (x : Int) : 0 * x = 0 := by
  rw [imul_comm, imul_zero]

private theorem imul_one (x : Int) : x * 1 = x := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  have h1 : (1 : Int) = ZDiff 1 0 := rfl
  rw [h1, zdiff_mul, Nat.mul_one, Nat.mul_zero, Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add]

private theorem ione_mul (x : Int) : 1 * x = x := by
  rw [imul_comm, imul_one]

private theorem ineg_mul (x y : Int) : (-x) * y = -(x * y) := by
  rcases int_as_zdiff x with ⟨a, b, rfl⟩
  rcases int_as_zdiff y with ⟨c, d, rfl⟩
  rw [zdiff_neg, zdiff_mul, zdiff_mul, zdiff_neg]
  rw [Nat.add_comm (b * c) (a * d), Nat.add_comm (b * d) (a * c)]

private theorem imul_neg (x y : Int) : x * (-y) = -(x * y) := by
  rw [imul_comm, ineg_mul, imul_comm]

private theorem imul_sub (x y z : Int) : x * (y - z) = x * y - x * z := by
  rw [isub_eq, isub_eq, imul_add, imul_neg]

private theorem isub_mul (x y z : Int) : (x - y) * z = x * z - y * z := by
  rw [isub_eq, isub_eq, iadd_mul, ineg_mul]

private theorem isub_eq_zero_iff {x y : Int} : x - y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 : (x - y) + y = 0 + y := congrArg (fun t => t + y) h
    rw [isub_eq, iadd_assoc, iadd_neg_left, iadd_zero, izero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact isub_self y

private theorem itwo_mul (x : Int) : 2 * x = x + x := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, iadd_mul, ione_mul]

private theorem izdiff_le_iff_nonneg (x y : Int) : (x ≤ y) ↔ (∃ k : Nat, y = x + Int.ofNat k) := by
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

private theorem ile_refl_af (x : Int) : x ≤ x := by
  apply (izdiff_le_iff_nonneg x x).2
  exists 0
  exact (iadd_zero x).symm

private theorem ile_trans_af {x y z : Int} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  rcases (izdiff_le_iff_nonneg x y).1 hxy with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg y z).1 hyz with ⟨k2, hk2⟩
  apply (izdiff_le_iff_nonneg x z).2
  exists (k1 + k2)
  rw [hk2, hk1, iadd_assoc]
  rfl

private theorem iadd_le_iadd_af {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  rcases (izdiff_le_iff_nonneg a b).1 h1 with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg c d).1 h2 with ⟨k2, hk2⟩
  apply (izdiff_le_iff_nonneg (a + c) (b + d)).2
  exists (k1 + k2)
  rw [hk1, hk2]
  have hnat : Int.ofNat (k1 + k2) = Int.ofNat k1 + Int.ofNat k2 := rfl
  rw [hnat, iadd_four_swap]

private theorem imul_nonneg_af {x y : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rcases (izdiff_le_iff_nonneg 0 x).1 hx with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 0 y).1 hy with ⟨k2, hk2⟩
  rw [izero_add] at hk1
  rw [izero_add] at hk2
  apply (izdiff_le_iff_nonneg 0 (x * y)).2
  exists (k1 * k2)
  rw [izero_add, hk1, hk2]
  rfl

private theorem isq_nonneg_af (x : Int) : 0 ≤ x * x := by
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

private theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n (fun _ => 0) + 0 = 0
    rw [ih, iadd_zero]

private theorem finSum_ext (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n f + f n = finSum n g + g n
    have hlt : n < n + 1 := Nat.lt_succ_self n
    rw [ih (fun i hi => h i (Nat.lt_trans hi hlt)), h n hlt]

private theorem finSum_add (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n (fun i => f i + g i) + (f n + g n) = (finSum n f + f n) + (finSum n g + g n)
    rw [ih, iadd_four_swap]

private theorem finSum_scale (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => exact (imul_zero c).symm
  | succ n ih =>
    show finSum n (fun i => c * f i) + c * f n = c * (finSum n f + f n)
    rw [ih, imul_add]

private theorem finSum_scale_right (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  have h1 : finSum n (fun i => f i * c) = finSum n (fun i => c * f i) :=
    finSum_ext n _ _ (fun i _ => imul_comm (f i) c)
  rw [h1, finSum_scale, imul_comm]

private theorem finSum_neg (n : Nat) (f : Nat → Int) :
    finSum n (fun i => -(f i)) = -(finSum n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show finSum n (fun i => -(f i)) + -(f n) = -(finSum n f + f n)
    rw [ih, ineg_add]

private theorem finSum_sub (n : Nat) (f g : Nat → Int) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  rw [isub_eq]
  have h1 : finSum n (fun i => f i - g i) = finSum n (fun i => f i + -(g i)) := rfl
  rw [h1, finSum_add, finSum_neg]

private theorem finSum_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact ile_refl_af 0
  | succ n ih =>
    show 0 ≤ finSum n f + f n
    have hlt : n < n + 1 := Nat.lt_succ_self n
    have h3 := iadd_le_iadd_af (ih (fun i hi => h i (Nat.lt_trans hi hlt))) (h n hlt)
    rw [iadd_zero] at h3
    exact h3

private theorem finSum_swap (m n : Nat) (f : Nat → Nat → Int) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => exact (finSum_zero n).symm
  | succ m ih =>
    show finSum m (fun i => finSum n (fun j => f i j)) + finSum n (fun j => f m j) =
         finSum n (fun j => finSum m (fun i => f i j) + f m j)
    rw [ih, finSum_add]

private theorem finSum_delta (n k : Nat) (hk : k < n) (v : Int) :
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
private theorem dot_comm (d : Nat) (x y : Vec) : dot d x y = dot d y x := by
  unfold dot
  exact finSum_ext d _ _ (fun i _ => imul_comm (x i) (y i))

private theorem dot_add_left (d : Nat) (x y z : Vec) :
    dot d (vecAdd x y) z = dot d x z + dot d y z := by
  unfold dot vecAdd
  have h1 : finSum d (fun i => (x i + y i) * z i) = finSum d (fun i => x i * z i + y i * z i) :=
    finSum_ext d _ _ (fun i _ => iadd_mul (x i) (y i) (z i))
  rw [h1, finSum_add]

private theorem dot_add_right (d : Nat) (x y z : Vec) :
    dot d x (vecAdd y z) = dot d x y + dot d x z := by
  rw [dot_comm, dot_add_left, dot_comm d y x, dot_comm d z x]

private theorem dot_sub_left (d : Nat) (x y z : Vec) :
    dot d (vecSub x y) z = dot d x z - dot d y z := by
  unfold dot vecSub
  have h1 : finSum d (fun i => (x i - y i) * z i) = finSum d (fun i => x i * z i - y i * z i) :=
    finSum_ext d _ _ (fun i _ => isub_mul (x i) (y i) (z i))
  rw [h1, finSum_sub]

private theorem dot_scale_left (d : Nat) (c : Int) (x y : Vec) :
    dot d (vecScale c x) y = c * dot d x y := by
  unfold dot vecScale
  have h1 : finSum d (fun i => (c * x i) * y i) = finSum d (fun i => c * (x i * y i)) :=
    finSum_ext d _ _ (fun i _ => imul_assoc c (x i) (y i))
  rw [h1, finSum_scale]

private theorem dot_scale_right (d : Nat) (c : Int) (x y : Vec) :
    dot d x (vecScale c y) = c * dot d x y := by
  rw [dot_comm, dot_scale_left, dot_comm]

private theorem normSq_nonneg (d : Nat) (x : Vec) : 0 ≤ normSq d x := by
  unfold normSq dot
  exact finSum_nonneg d (fun i => x i * x i) (fun i _ => isq_nonneg_af (x i))

private theorem dot_matVec_transpose (d : Nat) (M : Mat) (x y : Vec) :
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

private theorem matVec_mul_assoc (d : Nat) (A B : Mat) (x : Vec) (i : Nat) :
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

def eyeMat : Mat := fun i j => if Nat.beq i j then 1 else 0
private theorem ile_of_sub_nonneg {a b : Int} (h : 0 ≤ b - a) : a ≤ b := by
  rcases (izdiff_le_iff_nonneg 0 (b - a)).1 h with ⟨k, hk⟩
  rw [izero_add] at hk
  apply (izdiff_le_iff_nonneg a b).2
  exists k
  have h1 : a + (b - a) = a + Int.ofNat k := congrArg (fun t => a + t) hk
  rw [isub_eq, iadd_comm b (-a), ← iadd_assoc, iadd_neg_right, izero_add] at h1
  exact h1

private theorem int_zero_or_pos_of_nonneg {a : Int} (h : 0 ≤ a) : a = 0 ∨ 1 ≤ a := by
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

private theorem int_mul_pos_of_pos {a b : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  rcases (izdiff_le_iff_nonneg 1 a).1 ha with ⟨k1, hk1⟩
  rcases (izdiff_le_iff_nonneg 1 b).1 hb with ⟨k2, hk2⟩
  apply (izdiff_le_iff_nonneg 1 (a * b)).2
  exists (k1 + k2 + k1 * k2)
  rw [hk1, hk2, imul_add, iadd_mul, iadd_mul, imul_one, ione_mul, imul_one]
  rw [iadd_assoc (1 : Int) (Int.ofNat k1) (Int.ofNat k2 + Int.ofNat k1 * Int.ofNat k2)]
  rw [← iadd_assoc (Int.ofNat k1) (Int.ofNat k2) (Int.ofNat k1 * Int.ofNat k2)]
  rfl

private theorem int_nonneg_of_mul_pos_left {c x : Int} (hc : 1 ≤ c) (h : 0 ≤ c * x) : 0 ≤ x := by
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

private theorem int_eq_zero_of_add_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 0) :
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

private theorem int_eq_zero_of_sq_zero {a : Int} (h : a * a = 0) : a = 0 := by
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

private theorem normSq_zero_entry (d : Nat) (v : Vec) (h : normSq d v = 0) :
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

private theorem dot_zero_of_normSq_zero (d : Nat) (u v : Vec) (h : normSq d v = 0) :
    dot d u v = 0 := by
  unfold dot
  have h0 : finSum d (fun i => u i * v i) = finSum d (fun _ => 0) := by
    apply finSum_ext
    intro i hi
    rw [normSq_zero_entry d v h i hi, imul_zero]
  rw [h0, finSum_zero]
def matTrace (d : Nat) (A : Mat) : Int :=
  finSum d (fun i => A i i)

def matAdd (A B : Mat) : Mat := fun i j => A i j + B i j
def matSub (A B : Mat) : Mat := fun i j => A i j - B i j
def matScale (c : Int) (A : Mat) : Mat := fun i j => c * A i j
def covOp (N : Nat) (w : Nat → Int) (U : Nat → Vec) : Mat :=
  fun a b => finSum N (fun j => w j * (U j a * U j b))

theorem covOp_symm (N : Nat) (w : Nat → Int) (U : Nat → Vec) (a b : Nat) :
    covOp N w U a b = covOp N w U b a := by
  unfold covOp
  exact finSum_ext N _ _ (fun j _ => by rw [imul_comm (U j a) (U j b)])

private theorem matT_covOp_eq (N : Nat) (w : Nat → Int) (U : Nat → Vec) (a b : Nat) :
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

private theorem dot_eyeMat_right (d : Nat) (x y : Vec) :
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

private theorem dot_matAdd_right (d : Nat) (A B : Mat) (x y : Vec) :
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

private theorem dot_matScale_right (d : Nat) (c : Int) (A : Mat) (x y : Vec) :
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

/- Sparse polynomial certificates. Monomials are sorted variable lists.
   Only equality of lists permits coefficients to combine. -/
namespace Poly
abbrev Mon := List Nat
abbrev Terms := List (Mon × Int)

def ins (i : Nat) : Mon → Mon
  | [] => [i]
  | j :: js => if Nat.blt i j then i :: j :: js else j :: ins i js

def times : Mon → Mon → Mon
  | [], m => m
  | i :: is', m => ins i (times is' m)

def ev (x : Vec) : Mon → Int
  | [] => 1
  | i :: is' => x i * ev x is'

private theorem ev_ins (x : Vec) (i : Nat) (m : Mon) :
    ev x (ins i m) = x i * ev x m := by
  induction m with
  | nil => rfl
  | cons j js ih =>
    unfold ins
    cases Nat.blt i j
    · change x j * ev x (ins i js) = x i * (x j * ev x js)
      rw [ih, ← imul_assoc, imul_comm (x j), imul_assoc]
    · rfl

private theorem ev_times (x : Vec) (m n : Mon) :
    ev x (times m n) = ev x m * ev x n := by
  induction m with
  | nil => exact (ione_mul _).symm
  | cons i is' ih =>
    change ev x (ins i (times is' n)) = (x i * ev x is') * ev x n
    rw [ev_ins, ih, imul_assoc]

def value (x : Vec) : Terms → Int
  | [] => 0
  | (m,c) :: ts => c * ev x m + value x ts

def same : Mon → Mon → Bool
  | [], [] => true
  | i::is', j::js => Nat.beq i j && same is' js
  | [], _::_ => false
  | _::_, [] => false

private theorem same_eq {m n : Mon} (h : same m n = true) : m = n := by
  induction m generalizing n with
  | nil => cases n with
    | nil => rfl
    | cons => exact Bool.noConfusion h
  | cons i is' ih =>
    cases n with
    | nil => exact Bool.noConfusion h
    | cons j js =>
      change (Nat.beq i j && same is' js) = true at h
      cases e : Nat.beq i j with
      | false => rw [e] at h; exact Bool.noConfusion h
      | true => rw [e] at h; rw [nat_beq_true_eq_af e, ih (n := js) h]

def pack (m : Mon) (c : Int) (ts : Terms) : Terms :=
  match c with
  | .ofNat 0 => ts
  | .ofNat (.succ _) => (m,c) :: ts
  | .negSucc _ => (m,c) :: ts

private theorem value_pack (x : Vec) (m : Mon) (c : Int) (ts : Terms) :
    value x (pack m c ts) = c * ev x m + value x ts := by
  cases c with
  | negSucc => rfl
  | ofNat n =>
    cases n with
    | zero => change value x ts = 0 * ev x m + value x ts; rw [izero_mul, izero_add]
    | succ => rfl

def put (m : Mon) (c : Int) : Terms → Terms
  | [] => pack m c []
  | (n,b)::ts => if same m n then pack m (c+b) ts else (n,b)::put m c ts

private theorem value_put (x : Vec) (m : Mon) (c : Int) (ts : Terms) :
    value x (put m c ts) = c * ev x m + value x ts := by
  induction ts with
  | nil => exact value_pack ..
  | cons t ts ih =>
    rcases t with ⟨n,b⟩
    unfold put
    cases h : same m n with
    | false =>
      change b * ev x n + value x (put m c ts) = c * ev x m + (b * ev x n + value x ts)
      rw [ih, ← iadd_assoc, iadd_comm (b * _), iadd_assoc]
    | true =>
      change value x (pack m (c+b) ts) = c * ev x m + (b * ev x n + value x ts)
      rw [value_pack, same_eq h, iadd_mul, iadd_assoc]

def plus : Terms → Terms → Terms
  | [], q => q
  | (m,c)::ts, q => put m c (plus ts q)

/-- Multiplying a variable by a polynomial already gives a single scaled list. -/
def merge (p : Terms) : Terms → Terms
  | [] => p
  | t::ts => plus p (t::ts)

def scale (m : Mon) (c : Int) : Terms → Terms
  | [] => []
  | (n,b)::ts => (times m n,c*b)::scale m c ts

def prod : Terms → Terms → Terms
  | [], _ => []
  | (m,c)::ts, q => merge (scale m c q) (prod ts q)

private theorem value_plus (x : Vec) (p q : Terms) :
    value x (plus p q) = value x p + value x q := by
  induction p with
  | nil => exact (izero_add _).symm
  | cons t ts ih =>
    rcases t with ⟨m,c⟩
    rw [plus, value_put, ih, value, iadd_assoc]

private theorem value_merge (x : Vec) (p q : Terms) :
    value x (merge p q) = value x p + value x q := by
  cases q with
  | nil => exact (iadd_zero _).symm
  | cons => exact value_plus ..

private theorem value_scale (x : Vec) (m : Mon) (c : Int) (p : Terms) :
    value x (scale m c p) = c * ev x m * value x p := by
  induction p with
  | nil => exact (imul_zero _).symm
  | cons t ts ih =>
    rcases t with ⟨n,b⟩
    rw [scale, value, value, ev_times, ih, imul_add, imul_four_swap c b]

private theorem value_prod (x : Vec) (p q : Terms) :
    value x (prod p q) = value x p * value x q := by
  induction p with
  | nil => exact (izero_mul _).symm
  | cons t ts ih =>
    rcases t with ⟨m,c⟩
    rw [prod, value_merge, ih, value_scale, value, iadd_mul]

set_option genInjectivity false in
inductive PExpr where
  | lit (c : Int)
  | var (i : Nat)
  | add (a b : PExpr)
  | sub (a b : PExpr)
  | mul (a b : PExpr)

instance : Add PExpr := ⟨.add⟩
instance : Sub PExpr := ⟨.sub⟩
instance : Mul PExpr := ⟨.mul⟩
instance (n : Nat) : OfNat PExpr n := ⟨.lit (.ofNat n)⟩

def eval (x : Vec) : PExpr → Int
  | .lit c => c
  | .var i => x i
  | .add a b => eval x a + eval x b
  | .sub a b => eval x a - eval x b
  | .mul a b => eval x a * eval x b

def norm : PExpr → Terms
  | .lit c => pack [] c []
  | .var i => [([i],1)]
  | .add a b => merge (norm a) (norm b)
  | .sub a b => merge (norm a) (scale [] (-1) (norm b))
  | .mul a b => prod (norm a) (norm b)

private theorem sound (x : Vec) (p : PExpr) : value x (norm p) = eval x p := by
  induction p with
  | lit c => rw [norm, value_pack]; exact (iadd_zero _).trans (imul_one c)
  | var i => exact (iadd_zero _).trans ((ione_mul _).trans (imul_one _))
  | add a b ha hb => rw [norm, value_merge, ha, hb]; rfl
  | mul a b ha hb => rw [norm, value_prod, ha, hb]; rfl
  | sub a b ha hb =>
    rw [norm, value_merge, value_scale, ha, hb]
    change eval x a + (-1 : Int) * eval x b = eval x a - eval x b
    rw [ineg_mul, ione_mul]; rfl

private theorem cert (x : Vec) (a b : PExpr) (h : (norm (a - b)).isEmpty = true) :
    eval x a = eval x b := by
  have he := sound x (a - b)
  have hn : norm (a - b) = [] := by
    cases h0 : norm (a - b) with
    | nil => rfl
    | cons => rw [h0] at h; exact Bool.noConfusion h
  rw [hn] at he
  exact isub_eq_zero_iff.mp he.symm

def env : List Int → Vec
  | [], _ => 0
  | x::_, 0 => x
  | _::xs, n+1 => env xs n

end Poly
open Poly PExpr

/- The same formulas instantiate at integers and at polynomial expressions.
   All determinants are Laplace expansions along the first row. -/
abbrev Grid (α : Type) := Nat → Nat → α
section Formulas
variable {α : Type} [Add α] [Sub α] [Mul α] [OfNat α 0] [OfNat α 1]

def total : Nat → (Nat → α) → α
  | 0, _ => 0
  | n+1, f => total n f + f n

def ident : Grid α := fun i j => if Nat.beq i j then 1 else 0
def mm (d : Nat) (A B : Grid α) : Grid α :=
  fun i j => total d (fun k => A i k * B k j)
def tr (d : Nat) (A : Grid α) := total d (fun i => A i i)
def shift (l : α) (S : Grid α) : Grid α := fun i j => ident i j + l * S i j
def minor2 (S : Grid α) (i j : Nat) := S i i * S j j - S i j * S j i
def det3 (A : Grid α) :=
  A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
  A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
  A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0)
def skipAt (k i : Nat) := if Nat.blt i k then i else i+1
def coMinor (A : Grid α) (i j : Nat) :=
  det3 (fun a b => A (skipAt i a) (skipAt j b))
def det4 (A : Grid α) :=
  A 0 0 * coMinor A 0 0 - A 0 1 * coMinor A 0 1 +
  A 0 2 * coMinor A 0 2 - A 0 3 * coMinor A 0 3

def e1_3 (S : Grid α) := tr 3 S
def e2_3 (S : Grid α) := minor2 S 0 1 + minor2 S 0 2 + minor2 S 1 2
def e3_3 (S : Grid α) := det3 S
def e1_4 (S : Grid α) := tr 4 S
def e2_4 (S : Grid α) := e2_3 S + minor2 S 0 3 + minor2 S 1 3 + minor2 S 2 3
def e3_4 (S : Grid α) := total 4 (fun k => coMinor S k k)
def e4_4 (S : Grid α) := det4 S

def nextB (d : Nat) (e : α) (S B : Grid α) : Grid α :=
  fun i j => e * ident i j - mm d S B i j
def B0_3 : Grid α := ident
def B1_3 (S : Grid α) : Grid α := fun i j => e1_3 S * ident i j - S i j
def B2_3 (S : Grid α) := nextB 3 (e2_3 S) S (B1_3 S)
def B0_4 : Grid α := ident
def B1_4 (S : Grid α) : Grid α := fun i j => e1_4 S * ident i j - S i j
def B2_4 (S : Grid α) := nextB 4 (e2_4 S) S (B1_4 S)
def B3_4 (S : Grid α) := nextB 4 (e3_4 S) S (B2_4 S)
def D3 (l : α) (S : Grid α) := det3 (shift l S)
def D4 (l : α) (S : Grid α) := det4 (shift l S)

end Formulas

def EqM (m d : Nat) (A B : Mat) := ∀ i, i < m → ∀ j, j < d → A i j = B i j
def scalar (c : Int) := matScale c eyeMat
def resolvent (l : Int) (S : Mat) := matAdd eyeMat (matScale l S)
def Solves (d : Nat) (A R : Mat) (D : Int) := EqM d d (matMul d A R) (scalar D)
def SolvesPos (d : Nat) (A R : Mat) (D : Int) : Prop := 0 < D ∧ Solves d A R D
def Sym (d : Nat) (S : Mat) := EqM d d (matT S) S
def quad (d : Nat) (S : Mat) (x : Vec) := dot d x (matVec d S x)
def PSD (d : Nat) (S : Mat) := ∀ x, 0 ≤ quad d S x
def Nonzero (d : Nat) (u : Vec) := ∃ i, i < d ∧ u i ≠ 0

private def X : Grid PExpr := fun i j => var (4*i+j)
private def entries (S : Mat) (l : Int) : Vec :=
  env [S 0 0,S 0 1,S 0 2,S 0 3,S 1 0,S 1 1,S 1 2,S 1 3,
       S 2 0,S 2 1,S 2 2,S 2 3,S 3 0,S 3 1,S 3 2,S 3 3,l]

set_option maxHeartbeats 800000 in
theorem characteristic4 (S : Mat) (l : Int) :
    D4 l S = 1 + l*e1_4 S + l*l*e2_4 S + l*l*l*e3_4 S + l*l*l*l*e4_4 S := by
  let t := var 16
  exact cert (entries S l) (D4 t X)
    (1 + t*e1_4 X + t*t*e2_4 X + t*t*t*e3_4 X + t*t*t*t*e4_4 X) (by decide +kernel)

theorem characteristic3 (S : Mat) (l : Int) :
    D3 l S = 1 + l*e1_3 S + l*l*e2_3 S + l*l*l*e3_3 S := by
  let t := var 16
  exact cert (entries S l) (D3 t X)
    (1 + t*e1_3 X + t*t*e2_3 X + t*t*t*e3_3 X) (by decide +kernel)

private theorem splitLast {n : Nat} {p : Nat → Prop}
    (first : ∀ i, i < n → p i) (last : p n) : ∀ i, i < n+1 → p i := by
  intro i hi
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
  | inl e => rw [e]; exact last
  | inr h => exact first i h

private theorem emptyRange {p : Nat → Prop} : ∀ i, i < 0 → p i :=
  fun i h => False.elim (Nat.not_lt_zero i h)

private theorem on2 {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) :
    ∀ i, i < 2 → P i :=
  (splitLast (splitLast emptyRange h0) h1)

private theorem on3 {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, i < 3 → P i :=
  (splitLast (splitLast (splitLast emptyRange h0) h1) h2)

private theorem on4 {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, i < 4 → P i :=
  (splitLast (splitLast (splitLast (splitLast emptyRange h0) h1) h2) h3)

private theorem on6 {P : Nat → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ i, i < 6 → P i :=
  (splitLast (splitLast (splitLast (splitLast (splitLast (splitLast emptyRange h0) h1) h2) h3) h4) h5)

section Certificates
set_option maxHeartbeats 800000

private theorem ch3_00 (S : Mat) :
    matMul 3 S (B2_3 S) 0 0 = scalar (e3_3 S) 0 0 := by
  exact cert (entries S 0) (mm 3 X (B2_3 X) 0 0) (e3_3 X * ident 0 0) (by decide +kernel)

private theorem ch3_01 (S : Mat) :
    matMul 3 S (B2_3 S) 0 1 = scalar (e3_3 S) 0 1 := by
  exact cert (entries S 0) (mm 3 X (B2_3 X) 0 1) (e3_3 X * ident 0 1) (by decide +kernel)

private theorem ch3_02 (S : Mat) :
    matMul 3 S (B2_3 S) 0 2 = scalar (e3_3 S) 0 2 := by
  exact cert (entries S 0) (mm 3 X (B2_3 X) 0 2) (e3_3 X * ident 0 2) (by decide +kernel)

private theorem ch3_10 (S : Mat) :
    matMul 3 S (B2_3 S) 1 0 = scalar (e3_3 S) 1 0 := by
  exact cert (entries S 0) (mm 3 X (B2_3 X) 1 0) (e3_3 X * ident 1 0) (by decide +kernel)

private theorem ch3_11 (S : Mat) :
    matMul 3 S (B2_3 S) 1 1 = scalar (e3_3 S) 1 1 := by
  exact cert (entries S 0) (mm 3 X (B2_3 X) 1 1) (e3_3 X * ident 1 1) (by decide +kernel)

private theorem ch3_12 (S : Mat) :
    matMul 3 S (B2_3 S) 1 2 = scalar (e3_3 S) 1 2 := by
  exact cert (entries S 0) (mm 3 X (B2_3 X) 1 2) (e3_3 X * ident 1 2) (by decide +kernel)

private theorem ch3_20 (S : Mat) :
    matMul 3 S (B2_3 S) 2 0 = scalar (e3_3 S) 2 0 := by
  exact cert (entries S 0) (mm 3 X (B2_3 X) 2 0) (e3_3 X * ident 2 0) (by decide +kernel)

private theorem ch3_21 (S : Mat) :
    matMul 3 S (B2_3 S) 2 1 = scalar (e3_3 S) 2 1 := by
  exact cert (entries S 0) (mm 3 X (B2_3 X) 2 1) (e3_3 X * ident 2 1) (by decide +kernel)

private theorem ch3_22 (S : Mat) :
    matMul 3 S (B2_3 S) 2 2 = scalar (e3_3 S) 2 2 := by
  exact cert (entries S 0) (mm 3 X (B2_3 X) 2 2) (e3_3 X * ident 2 2) (by decide +kernel)

theorem cayleyHamilton3 (S : Mat) : Solves 3 S (B2_3 S) (e3_3 S) := by
  exact on3
    (on3 (ch3_00 S) (ch3_01 S) (ch3_02 S))
    (on3 (ch3_10 S) (ch3_11 S) (ch3_12 S))
    (on3 (ch3_20 S) (ch3_21 S) (ch3_22 S))

theorem newton3_1 (S : Mat) :
    matTrace 3 (matMul 3 S B0_3) = e1_3 S := by
  exact cert (entries S 0) (tr 3 (mm 3 X B0_3)) (e1_3 X) (by decide +kernel)

theorem newton3_2 (S : Mat) :
    matTrace 3 (matMul 3 S (B1_3 S)) = 2 * e2_3 S := by
  exact cert (entries S 0) (tr 3 (mm 3 X (B1_3 X))) (2 * e2_3 X) (by decide +kernel)

private theorem ch4_00 (S : Mat) :
    matMul 4 S (B3_4 S) 0 0 = scalar (e4_4 S) 0 0 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 0 0) (e4_4 X * ident 0 0) (by decide +kernel)

private theorem ch4_01 (S : Mat) :
    matMul 4 S (B3_4 S) 0 1 = scalar (e4_4 S) 0 1 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 0 1) (e4_4 X * ident 0 1) (by decide +kernel)

private theorem ch4_02 (S : Mat) :
    matMul 4 S (B3_4 S) 0 2 = scalar (e4_4 S) 0 2 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 0 2) (e4_4 X * ident 0 2) (by decide +kernel)

private theorem ch4_03 (S : Mat) :
    matMul 4 S (B3_4 S) 0 3 = scalar (e4_4 S) 0 3 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 0 3) (e4_4 X * ident 0 3) (by decide +kernel)

private theorem ch4_10 (S : Mat) :
    matMul 4 S (B3_4 S) 1 0 = scalar (e4_4 S) 1 0 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 1 0) (e4_4 X * ident 1 0) (by decide +kernel)

private theorem ch4_11 (S : Mat) :
    matMul 4 S (B3_4 S) 1 1 = scalar (e4_4 S) 1 1 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 1 1) (e4_4 X * ident 1 1) (by decide +kernel)

private theorem ch4_12 (S : Mat) :
    matMul 4 S (B3_4 S) 1 2 = scalar (e4_4 S) 1 2 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 1 2) (e4_4 X * ident 1 2) (by decide +kernel)

private theorem ch4_13 (S : Mat) :
    matMul 4 S (B3_4 S) 1 3 = scalar (e4_4 S) 1 3 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 1 3) (e4_4 X * ident 1 3) (by decide +kernel)

private theorem ch4_20 (S : Mat) :
    matMul 4 S (B3_4 S) 2 0 = scalar (e4_4 S) 2 0 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 2 0) (e4_4 X * ident 2 0) (by decide +kernel)

private theorem ch4_21 (S : Mat) :
    matMul 4 S (B3_4 S) 2 1 = scalar (e4_4 S) 2 1 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 2 1) (e4_4 X * ident 2 1) (by decide +kernel)

private theorem ch4_22 (S : Mat) :
    matMul 4 S (B3_4 S) 2 2 = scalar (e4_4 S) 2 2 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 2 2) (e4_4 X * ident 2 2) (by decide +kernel)

private theorem ch4_23 (S : Mat) :
    matMul 4 S (B3_4 S) 2 3 = scalar (e4_4 S) 2 3 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 2 3) (e4_4 X * ident 2 3) (by decide +kernel)

private theorem ch4_30 (S : Mat) :
    matMul 4 S (B3_4 S) 3 0 = scalar (e4_4 S) 3 0 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 3 0) (e4_4 X * ident 3 0) (by decide +kernel)

private theorem ch4_31 (S : Mat) :
    matMul 4 S (B3_4 S) 3 1 = scalar (e4_4 S) 3 1 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 3 1) (e4_4 X * ident 3 1) (by decide +kernel)

private theorem ch4_32 (S : Mat) :
    matMul 4 S (B3_4 S) 3 2 = scalar (e4_4 S) 3 2 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 3 2) (e4_4 X * ident 3 2) (by decide +kernel)

private theorem ch4_33 (S : Mat) :
    matMul 4 S (B3_4 S) 3 3 = scalar (e4_4 S) 3 3 := by
  exact cert (entries S 0) (mm 4 X (B3_4 X) 3 3) (e4_4 X * ident 3 3) (by decide +kernel)

theorem cayleyHamilton4 (S : Mat) : Solves 4 S (B3_4 S) (e4_4 S) := by
  exact on4
    (on4 (ch4_00 S) (ch4_01 S) (ch4_02 S) (ch4_03 S))
    (on4 (ch4_10 S) (ch4_11 S) (ch4_12 S) (ch4_13 S))
    (on4 (ch4_20 S) (ch4_21 S) (ch4_22 S) (ch4_23 S))
    (on4 (ch4_30 S) (ch4_31 S) (ch4_32 S) (ch4_33 S))

theorem newton4_1 (S : Mat) :
    matTrace 4 (matMul 4 S B0_4) = e1_4 S := by
  exact cert (entries S 0) (tr 4 (mm 4 X B0_4)) (e1_4 X) (by decide +kernel)

theorem newton4_2 (S : Mat) :
    matTrace 4 (matMul 4 S (B1_4 S)) = 2 * e2_4 S := by
  exact cert (entries S 0) (tr 4 (mm 4 X (B1_4 X))) (2 * e2_4 X) (by decide +kernel)

theorem newton4_3 (S : Mat) :
    matTrace 4 (matMul 4 S (B2_4 S)) = 3 * e3_4 S := by
  exact cert (entries S 0) (tr 4 (mm 4 X (B2_4 X))) (3 * e3_4 X) (by decide +kernel)

end Certificates

/- Strict order via the additive definition of integer comparison. -/
private theorem nn {a : Int} (h : 0 < a) : 0 ≤ a := ile_trans_af (by decide : (0:Int) ≤ 1) h
private theorem mp {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a*b :=
  int_mul_pos_of_pos ha hb
private theorem mn {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a*b :=
  imul_nonneg_af ha hb
private theorem an {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a+b :=
  iadd_le_iadd_af ha hb
private theorem ap {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a+b :=
  iadd_le_iadd_af (a := 1) (c := 0) ha hb
private theorem pa {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a+b :=
  iadd_le_iadd_af (a := 0) (c := 1) ha hb
private theorem nz {a : Int} (h : 0 < a) : a ≠ 0 := by
  intro e
  rw [e] at h
  exact (by decide : ¬ (0:Int) < 0) h
private theorem pos {a : Int} (h : 0 ≤ a) (e : a ≠ 0) : 0 < a := by
  cases int_zero_or_pos_of_nonneg h with
  | inl z => exact False.elim (e z)
  | inr p => exact p
private theorem sqp {a : Int} (h : a ≠ 0) : 0 < a*a :=
  pos (isq_nonneg_af a) (fun e => h (int_eq_zero_of_sq_zero e))
private theorem cancelPos {c a : Int} (hc : 0 < c) (h : 0 < c*a) : 0 < a :=
  pos (int_nonneg_of_mul_pos_left hc (nn h)) (fun e => nz h (by rw [e, imul_zero]))
private theorem diff {a b : Int} (h : a ≤ b) : 0 ≤ b-a := by
  have e := iadd_le_iadd_af h (ile_refl_af (-a))
  rw [iadd_neg_right] at e
  exact e
private theorem gap {a b : Int} (h : a < b) : 0 < b-a := by
  have e := iadd_le_iadd_af (show a+1 ≤ b from h) (ile_refl_af (-a))
  rw [iadd_comm a 1, iadd_assoc, iadd_neg_right, iadd_zero] at e
  exact e
private theorem ltGap {a b : Int} (h : 0 < b-a) : a < b := by
  have e := iadd_le_iadd_af (ile_refl_af a) (show 1 ≤ b-a from h)
  rw [isub_eq, iadd_comm b, ← iadd_assoc, iadd_neg_right, izero_add] at e
  exact e
private theorem weak {a b : Int} (h : a < b) : a ≤ b := ile_of_sub_nonneg (nn (gap h))
private theorem toNatLE {i n : Nat} (h : i ≤ n) : Int.ofNat i ≤ Int.ofNat n := by
  rcases nat_exists_add_of_le h with ⟨k,hk⟩
  exact (izdiff_le_iff_nonneg ..).mpr ⟨k, congrArg Int.ofNat hk.symm⟩

theorem sum_const (n : Nat) (a : Int) : finSum n (fun _ => a) = Int.ofNat n * a := by
  induction n with
  | zero => exact (izero_mul _).symm
  | succ n ih =>
    change finSum n (fun _ => a) + a = (Int.ofNat n + 1)*a
    rw [ih, iadd_mul, ione_mul]

theorem sum_dominates {n i : Nat} {f : Vec} (h : ∀ j, j < n → 0 ≤ f j)
    (hi : i < n) : f i ≤ finSum n f := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    have p := fun j (hj : j < n) => h j (Nat.lt_trans hj (Nat.lt_succ_self n))
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl e =>
      rw [e]
      have g := iadd_le_iadd_af (finSum_nonneg _ _ p) (ile_refl_af (f n))
      rw [izero_add] at g
      exact g
    | inr lt =>
      have g := iadd_le_iadd_af (ih p lt) (h n (Nat.lt_succ_self n))
      rw [iadd_zero] at g
      exact g

theorem sum_positive {n i : Nat} {f : Vec} (h : ∀ j, j < n → 0 ≤ f j)
    (hi : i < n) (p : 0 < f i) : 0 < finSum n f :=
  ile_trans_af p (sum_dominates h hi)

theorem norm_positive {d : Nat} {x : Vec} (h : Nonzero d x) : 0 < normSq d x := by
  rcases h with ⟨i,hi,ne⟩
  exact sum_positive (f := fun j => x j*x j) (fun j _ => isq_nonneg_af _) hi (sqp ne)

section Matrix
variable {m n d : Nat} {A B C S R : Mat} {D l : Int}

private theorem eye_sym (i j : Nat) : eyeMat i j = eyeMat j i := by
  unfold eyeMat
  cases h : Nat.beq i j with
  | true => rw [nat_beq_true_eq_af h, nat_beq_self_af]
  | false =>
    have ne : j ≠ i := fun e => by rw [e, nat_beq_self_af] at h; exact Bool.noConfusion h
    rw [nat_beq_false_of_ne_af ne]

private theorem eyeVec (x : Vec) {i : Nat} (hi : i < d) : matVec d eyeMat x i = x i := by
  refine Eq.trans ?_ (finSum_delta d i hi (x i))
  apply finSum_ext
  intro j _
  rw [eye_sym]
  unfold eyeMat
  cases h : Nat.beq j i with
  | false => exact izero_mul _
  | true => rw [nat_beq_true_eq_af h]; exact ione_mul _

private theorem leftI (A : Mat) {i : Nat} (hi : i < d) (j : Nat) :
    matMul d eyeMat A i j = A i j := eyeVec (fun k => A k j) hi

private theorem rightI (A : Mat) (i : Nat) {j : Nat} (hj : j < d) :
    matMul d A eyeMat i j = A i j := by
  refine Eq.trans ?_ (eyeVec (A i) hj)
  apply finSum_ext
  intro k _
  rw [eye_sym, imul_comm]

theorem mul_assoc (n d : Nat) (A B C : Mat) (i j : Nat) :
    matMul d (matMul n A B) C i j = matMul n A (matMul d B C) i j := by
  unfold matMul
  refine Eq.trans (finSum_ext _ _ _ (fun k _ => (finSum_scale_right n (C k j)
    (fun a => A i a * B a k)).symm)) ?_
  rw [finSum_swap]
  apply finSum_ext
  intro a _
  refine Eq.trans ?_ (finSum_scale d (A i a) (fun k => B a k * C k j))
  exact finSum_ext _ _ _ (fun _ _ => imul_assoc ..)

private theorem leftEq (h : EqM m d A B) (C : Mat) {i : Nat} (hi : i < m) (j : Nat) :
    matMul d A C i j = matMul d B C i j :=
  finSum_ext _ _ _ (fun k hk => congrArg (· * C k j) (h i hi k hk))
private theorem rightEq (h : EqM d n A B) (C : Mat) (i : Nat) {j : Nat} (hj : j < n) :
    matMul d C A i j = matMul d C B i j :=
  finSum_ext _ _ _ (fun k hk => congrArg (C i k * ·) (h k hk j hj))

private theorem addL (d : Nat) (A B C : Mat) (i j : Nat) :
    matMul d (matAdd A B) C i j = matMul d A C i j + matMul d B C i j :=
  (finSum_ext d _ _ (fun k _ => iadd_mul (A i k) (B i k) (C k j))).trans (finSum_add ..)
private theorem subL (d : Nat) (A B C : Mat) (i j : Nat) :
    matMul d (matSub A B) C i j = matMul d A C i j - matMul d B C i j :=
  (finSum_ext d _ _ (fun k _ => isub_mul (A i k) (B i k) (C k j))).trans (finSum_sub ..)
private theorem scaleL (d : Nat) (c : Int) (A B : Mat) (i j : Nat) :
    matMul d (matScale c A) B i j = c * matMul d A B i j :=
  (finSum_ext d _ _ (fun k _ => imul_assoc c (A i k) (B k j))).trans (finSum_scale ..)
private theorem addR (d : Nat) (A B C : Mat) (i j : Nat) :
    matMul d A (matAdd B C) i j = matMul d A B i j + matMul d A C i j :=
  (finSum_ext d _ _ (fun k _ => imul_add (A i k) (B k j) (C k j))).trans (finSum_add ..)
private theorem subR (d : Nat) (A B C : Mat) (i j : Nat) :
    matMul d A (matSub B C) i j = matMul d A B i j - matMul d A C i j :=
  (finSum_ext d _ _ (fun k _ => imul_sub (A i k) (B k j) (C k j))).trans (finSum_sub ..)
private theorem scaleR (d : Nat) (c : Int) (A B : Mat) (i j : Nat) :
    matMul d A (matScale c B) i j = c * matMul d A B i j := by
  refine Eq.trans ?_ (finSum_scale d c (fun k => A i k * B k j))
  apply finSum_ext
  intro k _
  unfold matScale
  rw [← imul_assoc, imul_comm (A i k), imul_assoc]

theorem transpose_mul (d : Nat) (A B : Mat) (i j : Nat) :
    matMul d A B j i = matMul d (matT B) (matT A) i j :=
  finSum_ext _ _ _ (fun _ _ => imul_comm ..)

private theorem trace_eq (h : EqM d d A B) : matTrace d A = matTrace d B :=
  finSum_ext _ _ _ (fun i hi => h i hi i hi)
theorem trace_scalar (d : Nat) (c : Int) : matTrace d (scalar c) = Int.ofNat d * c := by
  refine Eq.trans ?_ (sum_const d c)
  apply finSum_ext
  intro i _
  unfold scalar matScale eyeMat
  rw [nat_beq_self_af]
  exact imul_one _

theorem trace_identity (d : Nat) : matTrace d eyeMat = Int.ofNat d := by
  refine Eq.trans ?_ (imul_one _)
  refine Eq.trans ?_ (sum_const d 1)
  exact finSum_ext _ _ _ (fun i _ => by unfold eyeMat; rw [nat_beq_self_af]; rfl)

private theorem trAdd (d : Nat) (A B : Mat) :
    matTrace d (matAdd A B) = matTrace d A + matTrace d B := finSum_add ..
private theorem trSub (d : Nat) (A B : Mat) :
    matTrace d (matSub A B) = matTrace d A - matTrace d B := finSum_sub ..
private theorem trScale (d : Nat) (c : Int) (A : Mat) :
    matTrace d (matScale c A) = c * matTrace d A := finSum_scale ..

def Comm (d : Nat) (S B : Mat) := EqM d d (matMul d S B) (matMul d B S)
private theorem commI (d : Nat) (S : Mat) : Comm d S eyeMat :=
  fun i hi j hj => (rightI _ i hj).trans (leftI _ hi j).symm

private theorem commScale (c : Int) (h : Comm d S A) : Comm d S (matScale c A) := by
  intro i hi j hj
  rw [scaleL, scaleR, h i hi j hj]
private theorem commAdd (ha : Comm d S A) (hb : Comm d S B) : Comm d S (matAdd A B) := by
  intro i hi j hj
  rw [addL, addR, ha i hi j hj, hb i hi j hj]
private theorem commDiff (c : Int) (h : Comm d S A) : Comm d S (matSub (scalar c) A) := by
  intro i hi j hj
  unfold scalar
  rw [subL, subR, h i hi j hj, commScale c (commI d S) i hi j hj]
private theorem commProd (h : Comm d S A) : Comm d S (matMul d S A) := by
  intro i hi j hj
  rw [mul_assoc, rightEq h S i hj]

private theorem symDiff (c : Int) (h : Sym d A) : Sym d (matSub (scalar c) A) := by
  intro i hi j hj
  change c * eyeMat j i - matT A i j = c * eyeMat i j - A i j
  rw [eye_sym, h i hi j hj]
private theorem symProd (hs : Sym d S) (ha : Sym d A) (h : Comm d S A) :
    Sym d (matMul d S A) := by
  intro i hi j hj
  change matMul d S A j i = _
  rw [transpose_mul, leftEq ha _ hi j, rightEq hs _ i hj, h i hi j hj]
private theorem symPlus (c : Int) (ha : Sym d A) (hb : Sym d B) :
    Sym d (matAdd A (matScale c B)) := by
  intro i hi j hj
  change matT A i j + c * matT B i j = A i j + c * B i j
  rw [ha i hi j hj, hb i hi j hj]

theorem resolvent_sym (hs : Sym d S) (l : Int) : Sym d (resolvent l S) :=
  symPlus l (fun _ _ _ _ => eye_sym ..) hs

private theorem flipSolution (h : Comm d S R) (p : Solves d S R D) : Solves d R S D :=
  fun i hi j hj => (h i hi j hj).symm.trans (p i hi j hj)

private theorem commute_shift (l : Int) (h : Comm d S A) : Comm d (resolvent l S) A := by
  intro i hi j hj
  unfold resolvent
  rw [addL, addR, leftI _ hi, rightI _ _ hj, scaleL, scaleR, h i hi j hj]
end Matrix

/- Division-free recurrence in dimension 3. -/
def R3 (l : Int) (S : Mat) := matAdd (matAdd eyeMat (matScale l (B1_3 S))) (matScale (l*l) (B2_3 S))

theorem commuteB1_3 (S : Mat) : Comm 3 S (B1_3 S) :=
  commDiff (e1_3 S) (fun _ _ _ _ => rfl)

theorem commuteB2_3 (S : Mat) : Comm 3 S (B2_3 S) :=
  commDiff (e2_3 S) (commProd (commuteB1_3 S))

theorem cayleyHamilton3_right (S : Mat) : Solves 3 (B2_3 S) S (e3_3 S) :=
  flipSolution (commuteB2_3 S) (cayleyHamilton3 S)

theorem newton3_3 (S : Mat) :
    matTrace 3 (matMul 3 S (B2_3 S)) = 3 * e3_3 S :=
  (trace_eq (cayleyHamilton3 S)).trans (trace_scalar ..)

theorem generating3 (S : Mat) (l : Int) : Solves 3 (resolvent l S) (R3 l S) (D3 l S) := by
  intro i hi j hj
  unfold resolvent R3
  rw [addL, leftI _ hi, scaleL, addR, scaleR, addR, scaleR, rightI _ _ hj,
      cayleyHamilton3 S i hi j hj, characteristic3]
  have combine (l t a1 a2 a3 p1 p2 : Int) :
      ((t + l*(a1*t-p1)) + l*l*(a2*t-p2)) +
      l*((p1 + l*p2) + l*l*(a3*t)) =
      (((1 + l*a1) + l*l*a2) + l*l*l*a3)*t := by
    exact cert (env [l, t, a1, a2, a3, p1, p2])
      (((var 1 + var 0*(var 2*var 1-var 5)) + var 0*var 0*(var 3*var 1-var 6)) + var 0*((var 5 +
        var 0*var 6) + var 0*var 0*(var 4*var 1)))
      ((((1 + var 0*var 2) + var 0*var 0*var 3) + var 0*var 0*var 0*var 4)*var 1) (by decide +kernel)
  exact combine l (eyeMat i j) (e1_3 S) (e2_3 S) (e3_3 S) (S i j)
    (matMul 3 S (B1_3 S) i j)

theorem generating3_right (S : Mat) (l : Int) :
    Solves 3 (R3 l S) (resolvent l S) (D3 l S) :=
  flipSolution (commute_shift l
    (commAdd (commAdd (commI 3 S) (commScale l (commuteB1_3 S))) (commScale (l*l) (commuteB2_3 S)))) (generating3 S l)

theorem symmetry3 {S : Mat} (l : Int) (h : Sym 3 S) :
    Sym 3 (B1_3 S) ∧ Sym 3 (B2_3 S) ∧ Sym 3 (R3 l S) := by
  have h1 : Sym 3 (B1_3 S) := symDiff (e1_3 S) h
  have h2 : Sym 3 (B2_3 S) := symDiff (e2_3 S) (symProd h h1 (commuteB1_3 S))
  exact ⟨h1, h2,
    (symPlus (l*l) (symPlus l (show Sym 3 eyeMat from fun _ _ _ _ => eye_sym ..) h1) h2)⟩

theorem quadratic3 (S : Mat) (l : Int) (u : Vec) :
    quad 3 (R3 l S) u = ((normSq 3 u + l*quad 3 (B1_3 S) u) + l*l*quad 3 (B2_3 S) u) := by
  unfold quad R3
  rw [dot_matAdd_right, dot_matScale_right, dot_matAdd_right, dot_matScale_right, dot_eyeMat_right]
  rfl

theorem traceR3 (S : Mat) (l : Int) :
    matTrace 3 (R3 l S) = ((3 + 2*l*e1_3 S) + l*l*e2_3 S) := by
  have h1 : matTrace 3 (B1_3 S) = 3*e1_3 S - e1_3 S := by
    change matTrace 3 (matSub (scalar (e1_3 S)) S) = _
    rw [trSub, trace_scalar]
    rfl
  have h2 : matTrace 3 (B2_3 S) = 3*e2_3 S - 2*e2_3 S := by
    change matTrace 3 (matSub (scalar (e2_3 S)) (matMul 3 S (B1_3 S))) = _
    rw [trSub, trace_scalar, newton3_2]
    rfl
  unfold R3
  rw [trAdd, trScale, h2, trAdd, trScale, h1, trace_identity]
  let a1 := e1_3 S
  let a2 := e2_3 S
  exact cert (env [l, a1, a2])
    (((3 + var 0*(3*var 1-var 1)) + var 0*var 0*(3*var 2-2*var 2)))
    (((3 + 2*var 0*var 1) + var 0*var 0*var 2)) (by decide +kernel)

theorem effective3 (S : Mat) (l : Int) :
    3 * D3 l S - matTrace 3 (R3 l S) = ((l*e1_3 S) + 2*l*l*e2_3 S) + 3*l*l*l*e3_3 S := by
  rw [characteristic3, traceR3]
  let a1 := e1_3 S
  let a2 := e2_3 S
  let a3 := e3_3 S
  exact cert (env [l, a1, a2, a3])
    (3*(((1 + var 0*var 1) + var 0*var 0*var 2) + var 0*var 0*var 0*var 3) - ((3 + 2*var 0*var 1) + var 0*var 0*var 2))
    (((var 0*var 1) + 2*var 0*var 0*var 2) + 3*var 0*var 0*var 0*var 3) (by decide +kernel)

/- Division-free recurrence in dimension 4. -/
def R4 (l : Int) (S : Mat) := matAdd (matAdd (matAdd eyeMat (matScale l (B1_4 S))) (matScale (l*l) (B2_4 S))) (matScale (l*l*l) (B3_4 S))

theorem commuteB1_4 (S : Mat) : Comm 4 S (B1_4 S) :=
  commDiff (e1_4 S) (fun _ _ _ _ => rfl)

theorem commuteB2_4 (S : Mat) : Comm 4 S (B2_4 S) :=
  commDiff (e2_4 S) (commProd (commuteB1_4 S))

theorem commuteB3_4 (S : Mat) : Comm 4 S (B3_4 S) :=
  commDiff (e3_4 S) (commProd (commuteB2_4 S))

theorem cayleyHamilton4_right (S : Mat) : Solves 4 (B3_4 S) S (e4_4 S) :=
  flipSolution (commuteB3_4 S) (cayleyHamilton4 S)

theorem newton4_4 (S : Mat) :
    matTrace 4 (matMul 4 S (B3_4 S)) = 4 * e4_4 S :=
  (trace_eq (cayleyHamilton4 S)).trans (trace_scalar ..)

theorem generating4 (S : Mat) (l : Int) : Solves 4 (resolvent l S) (R4 l S) (D4 l S) := by
  intro i hi j hj
  unfold resolvent R4
  rw [addL, leftI _ hi, scaleL, addR, scaleR, addR, scaleR, addR, scaleR, rightI _ _ hj,
      cayleyHamilton4 S i hi j hj, characteristic4]
  have combine (l t a1 a2 a3 a4 p1 p2 p3 : Int) :
      (((t + l*(a1*t-p1)) + l*l*(a2*t-p2)) + l*l*l*(a3*t-p3)) +
      l*(((p1 + l*p2) + l*l*p3) + l*l*l*(a4*t)) =
      ((((1 + l*a1) + l*l*a2) + l*l*l*a3) + l*l*l*l*a4)*t := by
    exact cert (env [l, t, a1, a2, a3, a4, p1, p2, p3])
      ((((var 1 + var 0*(var 2*var 1-var 6)) + var 0*var 0*(var 3*var 1-var 7)) +
        var 0*var 0*var 0*(var 4*var 1-var 8)) + var 0*(((var 6 + var 0*var 7) + var 0*var 0*var 8) +
        var 0*var 0*var 0*(var 5*var 1)))
      (((((1 + var 0*var 2) + var 0*var 0*var 3) + var 0*var 0*var 0*var 4) +
        var 0*var 0*var 0*var 0*var 5)*var 1) (by decide +kernel)
  exact combine l (eyeMat i j) (e1_4 S) (e2_4 S) (e3_4 S) (e4_4 S) (S i j)
    (matMul 4 S (B1_4 S) i j) (matMul 4 S (B2_4 S) i j)

theorem generating4_right (S : Mat) (l : Int) :
    Solves 4 (R4 l S) (resolvent l S) (D4 l S) :=
  flipSolution (commute_shift l
    (commAdd (commAdd (commAdd (commI 4 S) (commScale l (commuteB1_4 S)))
      (commScale (l*l) (commuteB2_4 S))) (commScale (l*l*l) (commuteB3_4 S))))
    (generating4 S l)

theorem symmetry4 {S : Mat} (l : Int) (h : Sym 4 S) :
    Sym 4 (B1_4 S) ∧ Sym 4 (B2_4 S) ∧ Sym 4 (B3_4 S) ∧ Sym 4 (R4 l S) := by
  have h1 : Sym 4 (B1_4 S) := symDiff (e1_4 S) h
  have h2 : Sym 4 (B2_4 S) := symDiff (e2_4 S) (symProd h h1 (commuteB1_4 S))
  have h3 : Sym 4 (B3_4 S) := symDiff (e3_4 S) (symProd h h2 (commuteB2_4 S))
  exact ⟨h1, h2, h3,
    (symPlus (l*l*l) (symPlus (l*l) (symPlus l (show Sym 4 eyeMat from fun _ _ _ _ => eye_sym ..) h1) h2) h3)⟩

theorem quadratic4 (S : Mat) (l : Int) (u : Vec) :
    quad 4 (R4 l S) u = (((normSq 4 u + l*quad 4 (B1_4 S) u) + l*l*quad 4 (B2_4 S) u) + l*l*l*quad 4 (B3_4 S) u) := by
  unfold quad R4
  rw [dot_matAdd_right, dot_matScale_right, dot_matAdd_right, dot_matScale_right, dot_matAdd_right, dot_matScale_right, dot_eyeMat_right]
  rfl

theorem traceR4 (S : Mat) (l : Int) :
    matTrace 4 (R4 l S) = (((4 + 3*l*e1_4 S) + 2*l*l*e2_4 S) + l*l*l*e3_4 S) := by
  have h1 : matTrace 4 (B1_4 S) = 4*e1_4 S - e1_4 S := by
    change matTrace 4 (matSub (scalar (e1_4 S)) S) = _
    rw [trSub, trace_scalar]
    rfl
  have h2 : matTrace 4 (B2_4 S) = 4*e2_4 S - 2*e2_4 S := by
    change matTrace 4 (matSub (scalar (e2_4 S)) (matMul 4 S (B1_4 S))) = _
    rw [trSub, trace_scalar, newton4_2]
    rfl
  have h3 : matTrace 4 (B3_4 S) = 4*e3_4 S - 3*e3_4 S := by
    change matTrace 4 (matSub (scalar (e3_4 S)) (matMul 4 S (B2_4 S))) = _
    rw [trSub, trace_scalar, newton4_3]
    rfl
  unfold R4
  rw [trAdd, trScale, h3, trAdd, trScale, h2, trAdd, trScale, h1, trace_identity]
  let a1 := e1_4 S
  let a2 := e2_4 S
  let a3 := e3_4 S
  exact cert (env [l, a1, a2, a3])
    ((((4 + var 0*(4*var 1-var 1)) + var 0*var 0*(4*var 2-2*var 2)) + var 0*var 0*var 0*(4*var 3-3*var 3)))
    ((((4 + 3*var 0*var 1) + 2*var 0*var 0*var 2) + var 0*var 0*var 0*var 3)) (by decide +kernel)

theorem effective4 (S : Mat) (l : Int) :
    4 * D4 l S - matTrace 4 (R4 l S) = (((l*e1_4 S) + 2*l*l*e2_4 S) + 3*l*l*l*e3_4 S) + 4*l*l*l*l*e4_4 S := by
  rw [characteristic4, traceR4]
  let a1 := e1_4 S
  let a2 := e2_4 S
  let a3 := e3_4 S
  let a4 := e4_4 S
  exact cert (env [l, a1, a2, a3, a4])
    (4*((((1 + var 0*var 1) + var 0*var 0*var 2) + var 0*var 0*var 0*var 3) + var 0*var 0*var 0*var 0*var 4) -
      (((4 + 3*var 0*var 1) + 2*var 0*var 0*var 2) + var 0*var 0*var 0*var 3))
    ((((var 0*var 1) + 2*var 0*var 0*var 2) + 3*var 0*var 0*var 0*var 3) +
      4*var 0*var 0*var 0*var 0*var 4) (by decide +kernel)

/- Resolvent calculus. Strict positivity gives cancellation even when D is zero. -/
section Resolvents
variable {d m n : Nat} {A R S W : Mat} {D l a b : Int}

def PD (d : Nat) (A : Mat) := ∀ x, Nonzero d x → 0 < quad d A x
def ridge (ad an : Int) (S : Mat) := matAdd (matScale ad S) (scalar an)
def pencil (b a : Int) (S : Mat) := matAdd (scalar b) (matScale a S)

theorem ridge_scaling (b a : Int) (S : Mat) (i j : Nat) :
    ridge a b S i j = pencil b a S i j := iadd_comm ..

theorem ridge_equivalence :
    Solves d (ridge a b S) R D ↔ Solves d (pencil b a S) R D := by
  have h : EqM d d (ridge a b S) (pencil b a S) := fun i _ j _ => ridge_scaling ..
  exact ⟨fun p i hi j hj => (leftEq h R hi j).symm.trans (p i hi j hj),
    fun p i hi j hj => (leftEq h R hi j).trans (p i hi j hj)⟩

theorem shifted_energy (d : Nat) (S : Mat) (l : Int) (x : Vec) :
    quad d (resolvent l S) x = normSq d x + l * quad d S x := by
  unfold quad resolvent
  rw [dot_matAdd_right, dot_eyeMat_right, dot_matScale_right]
  rfl

theorem shifted_pd (p : PSD d S) (hl : 0 ≤ l) : PD d (resolvent l S) := by
  intro x hx
  rw [shifted_energy]
  exact ap (norm_positive hx) (mn hl (p x))

theorem ridge_pd (p : PSD d S) (hb : 0 < b) (ha : 0 ≤ a) : PD d (ridge a b S) := by
  intro x hx
  unfold quad ridge scalar
  rw [dot_matAdd_right, dot_matScale_right, dot_matScale_right, dot_eyeMat_right]
  exact pa (mn ha (p x)) (mp hb (norm_positive hx))

theorem pd_cancel (h : PD d A) {x : Vec} (z : ∀ i, i < d → matVec d A x i = 0) :
    ∀ i, i < d → x i = 0 := by
  intro i hi
  cases decEq (x i) 0 with
  | isTrue e => exact e
  | isFalse e =>
    apply False.elim (nz (h x ⟨i, hi, e⟩) _)
    exact (finSum_ext d _ (fun _ => 0) (fun j hj => by rw [z j hj, imul_zero])).trans (finSum_zero d)

theorem reverse_solution (p : PD d A) (h : Solves d A R D) : Solves d R A D := by
  intro i hi j hj
  apply isub_eq_zero_iff.mp
  apply pd_cancel p (x := fun k => matSub (matMul d R A) (scalar D) k j) _ i hi
  intro k hk
  change matMul d A (matSub (matMul d R A) (scalar D)) k j = 0
  rw [subR, ← mul_assoc, leftEq h A hk j]
  unfold scalar
  rw [scaleL, scaleR, leftI _ hk, rightI _ _ hj, isub_self]

private theorem mul_ne {a b : Int} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro z
  exact nz (mp (sqp ha) (sqp hb)) (by rw [imul_four_swap, z, imul_zero])

private theorem cancel_mul {c x y : Int} (hc : c ≠ 0) (h : c*x = c*y) : x = y := by
  cases decEq x y with
  | isTrue e => exact e
  | isFalse ne =>
    exact False.elim (mul_ne hc (fun e => ne (isub_eq_zero_iff.mp e))
      (by rw [imul_sub, h, isub_self]))

/- Drop coordinate k by moving the last entry into its place. -/
private def omitCoord (n k : Nat) (x : Vec) : Vec :=
  fun i => if Nat.beq i k then x n else x i

private theorem dot_drop {n k : Nat} (hk : k < n+1) {x : Vec} (z : x k = 0) (y : Vec) :
    dot n (omitCoord n k x) (omitCoord n k y) = dot (n+1) x y := by
  change _ = dot n x y + x n*y n
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
  | inl e =>
    subst k
    rw [z, izero_mul, iadd_zero]
    exact finSum_ext _ _ _ (fun i hi => by
      unfold omitCoord
      rw [nat_beq_false_of_ne_af (Nat.ne_of_lt hi)]
      rfl)
  | inr lt =>
    rw [← finSum_delta n k lt (x n*y n)]
    unfold dot
    rw [← finSum_add]
    apply finSum_ext
    intro i _
    unfold omitCoord
    cases e : Nat.beq i k with
    | false => exact (iadd_zero _).symm
    | true =>
      rw [nat_beq_true_eq_af e, z, izero_mul, izero_add]
      rfl

/- Fraction-free elimination. A scaled right inverse forces a trivial
   kernel even when the coefficient matrix has no symmetry. -/
private theorem solve_cancel {x : Vec} (hd : D ≠ 0) (h : Solves d A R D)
    (z : ∀ i, i < d → matVec d A x i = 0) : ∀ i, i < d → x i = 0 := by
  induction d generalizing x A R D with
  | zero => exact emptyRange
  | succ n ih =>
    intro i hi
    cases decEq (x i) 0 with
    | isTrue e => exact e
    | isFalse ne =>
      have hn := Nat.lt_succ_self n
      have hrow (k : Nat) (hk : k < n+1) : A n k = 0 := by
        cases decEq (A n k) 0 with
        | isTrue e => exact e
        | isFalse hp =>
          let elim := fun v => vecSub (vecScale (A n k) v) (vecScale (v k) (A n))
          have drop (v y : Vec) :
              dot n (omitCoord n k (elim v)) (omitCoord n k y) =
                A n k * dot (n+1) v y - v k * dot (n+1) (A n) y := by
            have ek : elim v k = 0 := isub_eq_zero_iff.mpr (imul_comm ..)
            rw [dot_drop hk ek]
            unfold elim
            rw [dot_sub_left, dot_scale_left, dot_scale_left]
          let B : Mat := fun j => omitCoord n k (elim (A j))
          let C : Mat := fun a b => omitCoord n k (fun t => R t b) a
          have sol : Solves n B C (A n k * D) := by
            intro a ha b hb
            have t := drop (A a) (fun j => R j b)
            change _ = A n k * matMul (n+1) A R a b - A a k * matMul (n+1) A R n b at t
            rw [h a (Nat.lt_succ_of_lt ha) b (Nat.lt_succ_of_lt hb),
                h n hn b (Nat.lt_succ_of_lt hb)] at t
            unfold scalar matScale eyeMat at t
            rw [nat_beq_false_of_ne_af (Nat.ne_of_gt hb)] at t
            refine t.trans ?_
            change _ - A a k * (D*0) = A n k*D*eyeMat a b
            rw [imul_zero, imul_zero, imul_assoc, isub_eq]
            exact iadd_zero _
          have kernel (a : Nat) (ha : a < n) : matVec n B (omitCoord n k x) a = 0 := by
            refine (drop (A a) x).trans ?_
            change A n k * matVec (n+1) A x a - A a k * matVec (n+1) A x n = 0
            rw [z a (Nat.lt_succ_of_lt ha), z n hn, imul_zero, imul_zero, isub_self]
          have zero := ih (mul_ne hp hd) sol kernel
          have e : dot n (omitCoord n k (elim x)) (omitCoord n k x) = 0 :=
            (finSum_ext _ _ (fun _ => 0) (fun a ha => by rw [zero a ha, imul_zero])).trans
              (finSum_zero n)
          rw [drop] at e
          change A n k * normSq (n+1) x - x k * matVec (n+1) A x n = 0 at e
          rw [z n hn, imul_zero, isub_eq] at e
          exact False.elim (mul_ne hp (nz (norm_positive ⟨i,hi,ne⟩)) ((iadd_zero _).symm.trans e))
      have bad := (h n hn n hn).symm.trans
        ((finSum_ext _ _ (fun _ => 0) (fun k hk => by rw [hrow k hk, izero_mul])).trans (finSum_zero _))
      unfold scalar matScale eyeMat at bad
      rw [nat_beq_self_af] at bad
      exact False.elim (hd ((imul_one D).symm.trans bad))

private theorem reverse_pos (h : SolvesPos d A R D) : Solves d R A D := by
  intro i hi j hj
  apply isub_eq_zero_iff.mp
  apply solve_cancel (x := fun k => matSub (matMul d R A) (scalar D) k j) (nz h.1) h.2 _ i hi
  intro k hk
  change matMul d A (matSub (matMul d R A) (scalar D)) k j = 0
  rw [subR, ← mul_assoc, leftEq h.2 A hk j]
  unfold scalar
  rw [scaleL, scaleR, leftI _ hk, rightI _ _ hj, isub_self]

theorem solves_unique {R₁ R₂ : Mat} {D₁ D₂ : Int} (p : PD d A)
    (h₁ : SolvesPos d A R₁ D₁) (h₂ : SolvesPos d A R₂ D₂) :
    EqM d d (matScale D₂ R₁) (matScale D₁ R₂) := by
  intro i hi j hj
  have e := leftEq (reverse_solution p h₁.2) R₂ hi j
  rw [mul_assoc, rightEq h₂.2 R₁ i hj] at e
  unfold scalar at e
  rw [scaleR, rightI _ _ hj, scaleL, leftI _ hi] at e
  exact e

theorem solve_vector (h : Solves d A R D) (x : Vec) {i : Nat} (hi : i < d) :
    matVec d A (matVec d R x) i = D*x i := by
  rw [← matVec_mul_assoc]
  refine Eq.trans ?_ (congrArg (D * ·) (eyeVec x hi))
  refine Eq.trans ?_ (finSum_scale d D (fun j => eyeMat i j * x j))
  apply finSum_ext
  intro j hj
  rw [h i hi j hj]
  exact imul_assoc ..

theorem solve_bilinear (h : Solves d A R D) (x y : Vec) :
    dot d x (matVec d A (matVec d R y)) = D * dot d x y := by
  refine Eq.trans ?_ (dot_scale_right d D x y)
  exact finSum_ext _ _ _ (fun i hi => congrArg (x i * ·) (solve_vector h y hi))

theorem symmetric_pair (h : Sym d A) (x y : Vec) :
    dot d x (matVec d A y) = dot d y (matVec d A x) := by
  rw [dot_comm, dot_matVec_transpose]
  apply finSum_ext
  intro i hi
  apply congrArg (y i * ·)
  exact finSum_ext _ _ _ (fun k hk => congrArg (· * x k) (h i hi k hk))

/- With ridge b/a, the reciprocal is a/b. The inverse numerator is bR. -/
def wtNum (d : Nat) (W R : Mat) (D gn gd : Int) :=
  matMul d W (matSub (scalar (gd*D)) (matScale (gd-gn) R))

def normalRHS (d : Nat) (W S : Mat) (D gn gd l : Int) :=
  matMul d (matScale D W) (pencil gn (gd*l) S)

theorem filter_equivalence (h : Solves d (resolvent l S) R D)
    (W : Mat) (gn gd : Int) :
    EqM m d (wtNum d W R D gn gd)
      (matMul d W (matAdd (scalar (gn*D)) (matScale ((gd-gn)*l) (matMul d S R)))) := by
  have eq : EqM d d (matSub (scalar (gd*D)) (matScale (gd-gn) R))
      (matAdd (scalar (gn*D)) (matScale ((gd-gn)*l) (matMul d S R))) := by
    intro i hi j hj
    have e := h i hi j hj
    unfold resolvent scalar matScale at e
    change matMul d (matAdd eyeMat (matScale l S)) R i j = D*eyeMat i j at e
    rw [addL, leftI _ hi, scaleL] at e
    have r : R i j = D*eyeMat i j - l*matMul d S R i j := by
      rw [← e, isub_eq, iadd_assoc, iadd_neg_right, iadd_zero]
    unfold matSub matAdd scalar matScale
    rw [r]
    let t := eyeMat i j
    let z := matMul d S R i j
    exact cert (env [gd, gn, D, l, t, z])
      (var 0*var 2*var 4 - (var 0-var 1)*(var 2*var 4-var 3*var 5))
      (var 1*var 2*var 4 + (var 0-var 1)*var 3*var 5) (by decide +kernel)
  exact fun i _ _ hj => rightEq eq W i hj

private theorem normal_core (h : Solves d R A D)
    (form : ∀ i j, A i j = b*eyeMat i j + a*S i j) (W : Mat) (gn gd : Int) :
    EqM m d (matMul d (wtNum d W (matScale b R) D gn gd) A)
      (matMul d (matScale D W) (pencil (gn*b) (gd*a) S)) := by
  have eq : EqM d d
      (matMul d (matSub (scalar (gd*D)) (matScale (gd-gn) (matScale b R))) A)
      (matScale D (pencil (gn*b) (gd*a) S)) := by
    intro i hi j hj
    unfold scalar
    rw [subL, scaleL, leftI _ hi, scaleL, scaleL, h i hi j hj, form]
    let t := eyeMat i j
    let z := S i j
    exact cert (env [gd, D, b, t, a, z, gn])
      (var 0*var 1*(var 2*var 3+var 4*var 5) - (var 0-var 6)*(var 2*(var 1*var 3)))
      (var 1*(var 6*var 2*var 3+var 0*var 4*var 5)) (by decide +kernel)
  intro i _ j hj
  unfold wtNum
  rw [mul_assoc, rightEq eq W i hj, scaleR, scaleL]

theorem ridge_normal (p : PSD d S) (hb : 0 < b) (ha : 0 < a)
    (h : Solves d (ridge a b S) R D) (W : Mat) (gn gd : Int) :
    EqM m d (matMul d (wtNum d W (matScale b R) D gn gd) (ridge a b S))
      (matMul d (matScale D W) (pencil (gn*b) (gd*a) S)) :=
  normal_core (reverse_solution (ridge_pd p hb (nn ha)) h) (ridge_scaling b a S) W gn gd

/- For a = an/ad the reciprocal shift is ad/an. The two inverse
   numerators are ad R and an R over D. The filter uses denominator D gd,
   hence clearing the normal equation multiplies its right side by D. -/
theorem ridge_resolvent_decode {an ad gd : Int} (hn : 0 < an) (ha : 0 < ad)
    (h : SolvesPos d (ridge ad an S) R D) (W : Mat) (gn : Int) (hg : 0 < gd) :
    Solves d (matAdd (scalar an) (matScale ad S)) R D ∧
    SolvesPos d (matAdd (matScale ad S) (scalar an)) (matScale an R) (an*D) ∧
    0 < ad*an ∧ 0 < D*gd ∧
    EqM m d (matMul d (wtNum d W (matScale an R) D gn gd) (pencil an ad S))
      (matMul d (matScale D W) (pencil (gn*an) (gd*ad) S)) := by
  have sol : Solves d (pencil an ad S) R D := ridge_equivalence.mp h.2
  refine ⟨sol, ⟨mp hn h.1, ?_⟩, mp ha hn, mp h.1 hg, ?_⟩
  · intro i hi j hj
    change matMul d (ridge ad an S) (matScale an R) i j = _
    rw [scaleR, h.2 i hi j hj]
    exact (imul_assoc ..).symm
  · exact normal_core (reverse_pos ⟨h.1,sol⟩) (fun _ _ => rfl) W gn gd

theorem normal_of_right (h : Solves d R (resolvent l S) D) (W : Mat) (gn gd : Int) :
    EqM m d (matMul d (wtNum d W R D gn gd) (resolvent l S)) (normalRHS d W S D gn gd l) := by
  have f : ∀ i j, resolvent l S i j = 1*eyeMat i j + l*S i j :=
    fun i j => by rw [ione_mul]; rfl
  have g := normal_core (m := m) h f W gn gd
  rw [imul_one] at g
  have eq : EqM d d (matSub (scalar (gd*D)) (matScale (gd-gn) R))
      (matSub (scalar (gd*D)) (matScale (gd-gn) (matScale 1 R))) := by
    intro i _ j _
    unfold matSub matScale
    rw [ione_mul]
  exact fun i hi j hj =>
    (leftEq (m := m) (fun k _ _ ht => rightEq eq W k ht) (resolvent l S) hi j).trans (g i hi j hj)

theorem wt_normal (p : PSD d S) (hl : 0 < l) (h : Solves d (resolvent l S) R D)
    (W : Mat) (gn gd : Int) :
    EqM m d (matMul d (wtNum d W R D gn gd) (resolvent l S)) (normalRHS d W S D gn gd l) :=
  normal_of_right (reverse_solution (shifted_pd p (nn hl)) h) W gn gd

def W_FL3 (W S : Mat) (l gn gd : Int) := wtNum 3 W (R3 l S) (D3 l S) gn gd
def W_FL4 (W S : Mat) (l gn gd : Int) := wtNum 4 W (R4 l S) (D4 l S) gn gd

theorem zeroCholesky3 (W S : Mat) (l gn gd : Int) :
    EqM m 3 (matMul 3 (W_FL3 W S l gn gd) (resolvent l S)) (normalRHS 3 W S (D3 l S) gn gd l) :=
  normal_of_right (generating3_right S l) W gn gd
theorem zeroCholesky4 (W S : Mat) (l gn gd : Int) :
    EqM m 4 (matMul 4 (W_FL4 W S l gn gd) (resolvent l S)) (normalRHS 4 W S (D4 l S) gn gd l) :=
  normal_of_right (generating4_right S l) W gn gd

/- Dreaming-Hopfield push-through, following arXiv:2612.07754. -/
theorem gram_psd (n d : Nat) (U : Mat) : PSD n (matMul d U (matT U)) := by
  intro x
  have e : EqM n n (matMul d U (matT U)) (covOp d (fun _ => 1) (matT U)) :=
    fun i _ j _ => finSum_ext _ _ _ (fun k _ => (ione_mul (U i k * U j k)).symm)
  have q : quad n (matMul d U (matT U)) x = quad n (covOp d (fun _ => 1) (matT U)) x := by
    apply finSum_ext
    intro i hi
    apply congrArg (x i * ·)
    exact finSum_ext _ _ _ (fun j hj => congrArg (· * x j) (e i hi j hj))
  rw [q]
  exact quad_covOp_nonneg _ _ _ _ (fun _ _ => by decide) _

theorem push_through (n d : Nat) (U : Mat) (l : Int) :
    EqM n d (matMul n (resolvent l (matMul d U (matT U))) U)
      (matMul d U (resolvent l (matMul n (matT U) U))) := by
  intro i hi j hj
  unfold resolvent
  rw [addL, addR, leftI _ hi, rightI _ _ hj, scaleL, scaleR, mul_assoc]

theorem transpose_solution (s : Sym d A) (h : Solves d A R D) :
    Solves d (matT R) A D := by
  intro i hi j hj
  rw [← rightEq s (matT R) i hj, ← transpose_mul, h j hj i hi]
  unfold scalar matScale
  rw [eye_sym]

theorem solution_symmetry (s : Sym d A) (h : Solves d A R D) (hd : D ≠ 0) : Sym d R := by
  intro i hi j hj
  have e := leftEq (transpose_solution s h) R hi j
  rw [mul_assoc, rightEq h _ i hj] at e
  unfold scalar at e
  rw [scaleR, rightI _ _ hj, scaleL, leftI _ hi] at e
  cases decEq (matT R i j) (R i j) with
  | isTrue eq => exact eq
  | isFalse ne =>
    have z := isub_eq_zero_iff.mpr e
    rw [← imul_sub] at z
    have f : matT R i j - R i j ≠ 0 := fun x => ne (isub_eq_zero_iff.mp x)
    exact False.elim (nz (mp (sqp hd) (sqp f)) (by rw [imul_four_swap, z, imul_zero]))

/-- The intertwiner also works for signed shifts and singular certificates. -/
theorem intertwining {U G : Mat} {E : Int}
    (hg : Solves n (resolvent l (matMul d U (matT U))) G E)
    (hs : Solves d (resolvent l (matMul n (matT U) U)) R D) :
    EqM n d (matScale D (matMul n G U)) (matScale E (matMul d U R)) := by
  let A := resolvent l (matMul d U (matT U))
  have s : Sym n A := resolvent_sym (fun i _ j _ => transpose_mul d U (matT U) i j) l
  have e : EqM n d (matMul n A (matMul d U R)) (matScale D U) := by
    intro i hi j hj
    rw [← mul_assoc, leftEq (push_through n d U l) R hi, mul_assoc, rightEq hs U i hj]
    unfold scalar
    rw [scaleR, rightI _ _ hj]
    rfl
  have z : EqM n d (matScale D (matMul n (matT G) U)) (matScale E (matMul d U R)) := by
    intro i hi j hj
    have eq := rightEq e (matT G) i hj
    rw [← mul_assoc, leftEq (transpose_solution s hg) _ hi] at eq
    unfold scalar at eq
    rw [scaleL, leftI _ hi, scaleR] at eq
    exact eq.symm
  cases decEq E 0 with
  | isFalse ne =>
    intro i hi j hj
    exact (congrArg (D * ·) (leftEq (solution_symmetry s hg ne) U hi j).symm).trans (z i hi j hj)
  | isTrue zero =>
    -- D Uᵀ G vanishes by transposing z. The Gram equation now gives D G = 0.
    have ortho (i : Nat) (hi : i < d) (j : Nat) (hj : j < n) :
        D*matMul n (matT U) G i j = 0 := by
      have f := z j hj i hi
      unfold matScale at f
      rw [transpose_mul, zero, izero_mul] at f
      exact f
    have vanishes (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) : D*G i j = 0 := by
      have f := hg i hi j hj
      unfold resolvent scalar at f
      rw [addL, leftI _ hi, scaleL, mul_assoc, zero] at f
      have g : D*matMul d U (matMul n (matT U) G) i j = 0 := by
        rw [← scaleR]
        refine Eq.trans ?_ (finSum_zero d)
        apply finSum_ext
        intro k hk
        unfold matScale
        rw [ortho k hk j hj, imul_zero]
      have eq := congrArg (D * ·) f
      change D*(G i j + l*matMul d U (matMul n (matT U) G) i j) = D*(0*eyeMat i j) at eq
      rw [imul_add, ← imul_assoc D l, imul_comm D l, imul_assoc, g, imul_zero,
          iadd_zero, izero_mul, imul_zero] at eq
      exact eq
    intro i hi j _
    unfold matScale
    rw [zero, izero_mul, ← scaleL]
    refine Eq.trans ?_ (finSum_zero n)
    apply finSum_ext
    intro k hk
    unfold matScale
    rw [vanishes i hi k hk, izero_mul]

/- Bilinear expansions reused for variational optimality and ridge monotonicity. -/
theorem quad_add (h : Sym d A) (x y : Vec) :
    quad d A (vecAdd x y) = quad d A x + quad d A y + 2*dot d x (matVec d A y) := by
  unfold quad
  rw [dot_add_left, symmetric_pair h x, symmetric_pair h y, dot_add_left, dot_add_left,
      symmetric_pair h y x, iadd_four_swap, itwo_mul]
  rw [iadd_comm (dot d x (matVec d A y)) (dot d y (matVec d A y))]
  rw [iadd_four_swap]

theorem quad_sub (h : Sym d A) (x y : Vec) :
    quad d A (vecSub x y) = quad d A x + quad d A y - 2*dot d x (matVec d A y) := by
  unfold quad
  rw [dot_sub_left, symmetric_pair h x, symmetric_pair h y, dot_sub_left, dot_sub_left,
      symmetric_pair h y x]
  let a := dot d x (matVec d A x)
  let b := dot d y (matVec d A y)
  let c := dot d x (matVec d A y)
  exact cert (env [a, b, c])
    ((var 0-var 2)-(var 2-var 1))
    (var 0+var 1-2*var 2) (by decide +kernel)

theorem quad_scale (h : Sym d A) (a : Int) (u : Vec) :
    quad d A (vecScale a u) = a*a*quad d A u := by
  unfold quad
  rw [dot_scale_left, symmetric_pair h, dot_scale_left, imul_assoc]

private theorem mixed_scale (h : Sym d A) (a b : Int) (x y : Vec) :
    dot d (vecScale a x) (matVec d A (vecScale b y)) = a*b*dot d x (matVec d A y) := by
  rw [dot_scale_left, symmetric_pair h, dot_scale_left, symmetric_pair h y x, imul_assoc]

/- The row coordinates are multiplied by gd*D, so the objective is
   multiplied by (gd*D)². The perturbation uses the same coordinates. -/
def rowLoss (d : Nat) (S : Mat) (l c b : Int) (w x : Vec) :=
  l * quad d S (vecSub x (vecScale c w)) + normSq d (vecSub x (vecScale b w))
def loss (m d : Nat) (S : Mat) (l D gn gd : Int) (W V : Mat) :=
  finSum m (fun i => rowLoss d S l (D*gd) (D*gn) (W i) (V i))
def energy (m d : Nat) (S V : Mat) := finSum m (fun i => quad d S (V i))
def frobSq (m d : Nat) (V : Mat) := finSum m (fun i => normSq d (V i))

theorem energy_trace (m d : Nat) (S V : Mat) :
    energy m d S V = matTrace m (matMul d (matMul d V S) (matT V)) := by
  apply finSum_ext
  intro i _
  rw [mul_assoc]
  rfl

theorem energy_shift (m d : Nat) (S V : Mat) (l : Int) :
    energy m d (resolvent l S) V = frobSq m d V + l * energy m d S V := by
  unfold energy frobSq
  rw [← finSum_scale, ← finSum_add]
  exact finSum_ext _ _ _ (fun _ _ => shifted_energy ..)

private theorem norm_add (d : Nat) (x y : Vec) :
    normSq d (vecAdd x y) = normSq d x + normSq d y + 2*dot d x y := by
  unfold normSq
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm d y x]
  let a := dot d x x
  let b := dot d y y
  let c := dot d x y
  exact cert (env [a, b, c])
    ((var 0+var 2)+(var 2+var 1))
    (var 0+var 1+2*var 2) (by decide +kernel)

private theorem row_complete (hs : Sym d S) (l c b : Int) (w x z : Vec)
    (h : dot d x z + l*dot d x (matVec d S z) =
      b*dot d w z + c*l*dot d w (matVec d S z)) :
    rowLoss d S l c b w (vecAdd x z) - rowLoss d S l c b w x = quad d (resolvent l S) z := by
  have dis (k : Int) : ∀ i, vecSub (vecAdd x z) (vecScale k w) i =
      vecAdd (vecSub x (vecScale k w)) z i := by
    intro i
    change (x i + z i) - k*w i = (x i - k*w i) + z i
    rw [isub_eq, isub_eq, iadd_assoc, iadd_comm (z i), iadd_assoc]
  have ext (M : Mat) (k : Int) : quad d M (vecSub (vecAdd x z) (vecScale k w)) =
      quad d M (vecAdd (vecSub x (vecScale k w)) z) := by
    apply finSum_ext
    intro i _
    rw [dis k]
    apply congrArg (vecAdd (vecSub x (vecScale k w)) z i * ·)
    exact finSum_ext _ _ _ (fun j _ => congrArg (M i j * ·) (dis k j))
  have en : normSq d (vecSub (vecAdd x z) (vecScale b w)) =
      normSq d (vecAdd (vecSub x (vecScale b w)) z) := by
    exact finSum_ext _ _ _ (fun i _ => congrArg (fun t => t*t) (dis b i))
  unfold rowLoss
  rw [ext, en, quad_add hs, norm_add, dot_sub_left, dot_sub_left, dot_scale_left, dot_scale_left,
      shifted_energy]
  have hz := isub_eq_zero_iff.mpr h
  let a := quad d S (vecSub x (vecScale c w))
  let f := normSq d (vecSub x (vecScale b w))
  let u := quad d S z
  let v := normSq d z
  let j := dot d x (matVec d S z)
  let k := dot d w (matVec d S z)
  let r := dot d x z
  let s := dot d w z
  refine Eq.trans ?_ (show v+l*u+2*((r+l*j)-(b*s+c*l*k)) = v+l*u by rw [hz, imul_zero, iadd_zero])
  exact cert (env [a, f, u, v, j, k, r, s, l, c, b])
    (var 8*(var 0+var 2+2*(var 4-var 9*var 5))+(var 1+var 3+2*(var 6-var 10*var 7))-(var 8*var 0+var 1))
    (var 3+var 8*var 2+2*((var 6+var 8*var 4)-(var 10*var 7+var 9*var 8*var 5))) (by decide +kernel)

theorem square_completion {V : Mat} {gn gd : Int} (hs : Sym d S)
    (h : EqM m d (matMul d V (resolvent l S)) (normalRHS d W S D gn gd l)) (Z : Mat) :
    loss m d S l D gn gd W (matAdd V Z) - loss m d S l D gn gd W V =
    energy m d (resolvent l S) Z := by
  unfold loss energy
  rw [← finSum_sub]
  apply finSum_ext
  intro i hi
  apply row_complete hs
  have e := leftEq h (matT Z) hi i
  unfold normalRHS pencil scalar resolvent at e
  rw [mul_assoc, mul_assoc, scaleL] at e
  change dot d (V i) (matVec d (matAdd eyeMat (matScale l S)) (Z i)) =
    D * dot d (W i) (matVec d (matAdd (matScale gn eyeMat) (matScale (gd*l) S)) (Z i)) at e
  rw [dot_matAdd_right, dot_matAdd_right, dot_matScale_right, dot_matScale_right,
      dot_matScale_right, dot_eyeMat_right, dot_eyeMat_right, imul_add,
      ← imul_assoc D gn, ← imul_assoc D (gd*l), ← imul_assoc D gd] at e
  exact e

theorem energy_lower (p : PSD d S) (hl : 0 ≤ l) (m : Nat) (Z : Mat) :
    frobSq m d Z ≤ energy m d (resolvent l S) Z := by
  rw [energy_shift]
  have h := iadd_le_iadd_af (ile_refl_af (frobSq m d Z))
    (mn hl (finSum_nonneg m _ (fun i _ => p (Z i))))
  rw [iadd_zero] at h
  exact h

theorem wt_unique_minimum (hs : Sym d S) (p : PSD d S) (hl : 0 < l)
    (h : Solves d (resolvent l S) R D) (gn gd : Int) (W Z : Mat)
    (hne : ∃ i, i < m ∧ Nonzero d (Z i)) :
    let V := wtNum d W R D gn gd
    loss m d S l D gn gd W V < loss m d S l D gn gd W (matAdd V Z) := by
  apply ltGap
  rw [square_completion hs (wt_normal p hl h W gn gd)]
  rcases hne with ⟨i, hi, hn⟩
  exact ile_trans_af (sum_positive (f := fun k => normSq d (Z k))
    (fun _ _ => normSq_nonneg ..) hi (norm_positive hn)) (energy_lower p (nn hl) m Z)

private theorem loss_congr {X Y : Mat} (e : EqM m d X Y)
    (S W : Mat) (l D gn gd : Int) :
    loss m d S l D gn gd W X = loss m d S l D gn gd W Y := by
  apply finSum_ext
  intro i hi
  have g (c : Int) (j : Nat) (hj : j < d) :
      vecSub (X i) (vecScale c (W i)) j = vecSub (Y i) (vecScale c (W i)) j :=
    congrArg (· - c*W i j) (e i hi j hj)
  unfold rowLoss
  apply congr
  · apply congrArg (fun a : Int => (a + ·))
    apply congrArg (l * ·)
    apply finSum_ext
    intro j hj
    apply congr (congrArg (fun a : Int => (a * ·)) (g _ j hj))
    exact finSum_ext _ _ _ (fun k hk => congrArg (S j k * ·) (g _ k hk))
  · exact finSum_ext _ _ _ (fun j hj => congrArg (fun a => a*a) (g _ j hj))

/-- Every competitor has excess at least its squared distance from the filter.
    Equality of objective values characterizes the filter on the whole rectangle. -/
theorem wt_global_optimum (hs : Sym d S) (p : PSD d S) (hl : 0 < l)
    (h : Solves d (resolvent l S) R D) (gn gd : Int) (W X : Mat) :
    let V := wtNum d W R D gn gd
    let cost := loss m d S l D gn gd W
    frobSq m d (matSub X V) ≤ cost X - cost V ∧
    cost V ≤ cost X ∧ (cost X = cost V ↔ EqM m d X V) := by
  let V := wtNum d W R D gn gd
  let cost := loss m d S l D gn gd W
  let Z := matSub X V
  have e : EqM m d X (matAdd V Z) := by
    intro i _ j _
    change X i j = V i j + (X i j - V i j)
    rw [isub_eq, iadd_comm (X i j), ← iadd_assoc, iadd_neg_right, izero_add]
  have c : cost X = cost (matAdd V Z) := loss_congr e S W l D gn gd
  have lb : frobSq m d Z ≤ cost X - cost V := by
    rw [c]
    exact Eq.mpr (congrArg (fun t => frobSq m d Z ≤ t)
      (square_completion hs (wt_normal (m := m) p hl h W gn gd) Z)) (energy_lower p (nn hl) m Z)
  have nonneg := finSum_nonneg m (fun i => normSq d (Z i)) (fun _ _ => normSq_nonneg ..)
  refine ⟨lb, ile_of_sub_nonneg (ile_trans_af nonneg lb), ?_, fun e => loss_congr e S W l D gn gd⟩
  intro eq i hi j hj
  cases decEq (X i j) (V i j) with
  | isTrue same => exact same
  | isFalse ne =>
    have neq : Z i j ≠ 0 := fun z => ne (isub_eq_zero_iff.mp z)
    have strict : cost V < cost (matAdd V Z) :=
      wt_unique_minimum hs p hl h gn gd W Z ⟨i,hi,j,hj,neq⟩
    have zero : cost (matAdd V Z) - cost V = 0 := isub_eq_zero_iff.mpr (c.symm.trans eq)
    exact False.elim (nz (gap strict) zero)


theorem wt_unique_minimum_pos (hs : Sym d S) (p : PSD d S) (hl : 0 < l)
    (h : SolvesPos d (resolvent l S) R D) {gd : Int} (hg : 0 < gd) (gn : Int) (W Z : Mat)
    (hne : ∃ i, i < m ∧ Nonzero d (Z i)) :
    let V := wtNum d W R D gn gd
    0 < D*gd ∧ loss m d S l D gn gd W V < loss m d S l D gn gd W (matAdd V Z) :=
  ⟨mp h.1 hg, wt_unique_minimum hs p hl h.2 gn gd W Z hne⟩

theorem wt_global_optimum_pos (hs : Sym d S) (p : PSD d S) (hl : 0 < l)
    (h : SolvesPos d (resolvent l S) R D) {gd : Int} (hg : 0 < gd) (gn : Int) (W X : Mat) :
    let V := wtNum d W R D gn gd
    let cost := loss m d S l D gn gd W
    0 < D*gd ∧ frobSq m d (matSub X V) ≤ cost X - cost V ∧
    cost V ≤ cost X ∧ (cost X = cost V ↔ EqM m d X V) :=
  ⟨mp h.1 hg, wt_global_optimum hs p hl h.2 gn gd W X⟩
end Resolvents

/- Restricting a quadratic form to any list of vectors preserves positivity. -/
section Minors
variable {d n : Nat} {S : Mat}

private theorem basis_pair {i j : Nat} (hi : i < d) (hj : j < d) (S : Mat) :
    dot d (eyeMat i) (matVec d S (eyeMat j)) = S i j := by
  rw [show dot d (eyeMat i) (matVec d S (eyeMat j)) = matVec d S (eyeMat j) i from
    eyeVec _ hi]
  exact (dot_comm d (S i) (eyeMat j)).trans (eyeVec (S i) hj)

private theorem diag_nn (p : PSD d S) {i : Nat} (hi : i < d) : 0 ≤ S i i := by
  rw [← basis_pair hi hi S]
  exact p _

private theorem pull_psd (p : PSD d S) (U : Mat) {B : Mat}
    (e : ∀ i, i < n → ∀ j, j < n → B i j = dot d (U i) (matVec d S (U j))) :
    PSD n B := by
  intro x
  let y := matVec n (matT U) x
  have f (v : Vec) : dot d v y = dot n (matVec d U v) x := by
    change matMul d (fun _ => v) (matMul n (matT U) (fun j _ => x j)) 0 0 = _
    rw [← mul_assoc]
    exact finSum_ext _ _ _ (fun j _ => congrArg (· * x j) (dot_comm d v (U j)))
  have g (i : Nat) (hi : i < n) : matVec n B x i = matVec d U (matVec d S y) i := by
    rw [← matVec_mul_assoc]
    refine Eq.trans ?_ (f (matMul d U S i)).symm
    apply finSum_ext
    intro j hj
    exact congrArg (· * x j) ((e i hi j hj).trans
      ((matVec_mul_assoc d U S (U j) i).symm.trans (dot_comm d (matMul d U S i) (U j))))
  have t : quad n B x = quad d S y := by
    unfold quad
    rw [dot_comm d y, f, dot_comm n]
    exact finSum_ext _ _ _ (fun i hi => congrArg (· * x i) (g i hi))
  rw [t]
  exact p _

private theorem restrict_psd (s : Sym d S) (p : PSD d S) (f : Nat → Nat)
    (hf : ∀ i, i < n → f i < d) :
    Sym n (fun i j => S (f i) (f j)) ∧ PSD n (fun i j => S (f i) (f j)) :=
  ⟨fun i hi j hj => s _ (hf i hi) _ (hf j hj),
   pull_psd p (fun i => eyeMat (f i)) (fun i hi j hj => (basis_pair (hf i hi) (hf j hj) S).symm)⟩

/- A null diagonal forces the corresponding row to vanish. Test against
   Sᵢⱼ eⱼ − (1 + Sⱼⱼ) eᵢ, avoiding any choice of real scalars. -/
private theorem null_row (s : Sym d S) (p : PSD d S) {i j : Nat}
    (hi : i < d) (hj : j < d) (z : S i i = 0) : S i j = 0 := by
  let b := S i j
  let c := S j j
  have t := p (vecSub (vecScale b (eyeMat j)) (vecScale (1+c) (eyeMat i)))
  rw [quad_sub s, quad_scale s, quad_scale s, mixed_scale s, symmetric_pair s (eyeMat j),
      basis_pair hi hj] at t
  unfold quad at t
  rw [basis_pair hj hj, basis_pair hi hi, z, imul_zero, iadd_zero] at t
  have alg : b*b*c - 2*(b*(1+c)*b) + (2+c)*(b*b) = 0 :=
    cert (env [b,c]) (var 0*var 0*var 1-2*(var 0*(1+var 1)*var 0)+(2+var 1)*(var 0*var 0))
      0 (by decide +kernel)
  cases decEq b 0 with
  | isTrue e => exact e
  | isFalse ne =>
    exact False.elim (nz (pa t (mp (ap (by decide : (0:Int) < 2) (diag_nn p hj)) (sqp ne))) alg)

def schur {α : Type} [Mul α] [Sub α] (S : Grid α) : Grid α :=
  fun i j => S 0 0 * S (i+1) (j+1) - S (i+1) 0 * S 0 (j+1)

private theorem schur_psd (s : Sym (n+1) S) (p : PSD (n+1) S) (hp : 0 < S 0 0) :
    Sym n (schur S) ∧ PSD n (schur S) := by
  have h0 := Nat.zero_lt_succ n
  have symm {i j : Nat} (hi : i < n+1) (hj : j < n+1) : S j i = S i j := s i hi j hj
  constructor
  · intro i hi j hj
    unfold matT schur
    rw [symm (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj),
        symm h0 (Nat.succ_lt_succ hj), symm h0 (Nat.succ_lt_succ hi), imul_comm (S 0 (j+1))]
  let a := S 0 0
  let U : Mat := fun i => vecSub (vecScale a (eyeMat (i+1))) (vecScale (S (i+1) 0) (eyeMat 0))
  have h : PSD n (matScale a (schur S)) := by
    apply pull_psd p U
    intro i hi j hj
    have u := Nat.succ_lt_succ hi
    have v := Nat.succ_lt_succ hj
    unfold U
    rw [dot_sub_left, symmetric_pair s, dot_sub_left, symmetric_pair s (vecScale (S (i+1) 0) _),
        dot_sub_left, mixed_scale s, mixed_scale s, mixed_scale s, mixed_scale s,
        basis_pair v u, basis_pair h0 u, basis_pair v h0, basis_pair h0 h0]
    unfold matScale schur
    rw [symm u v, symm u h0, symm h0 v]
    exact cert (env [a,S (i+1) 0,S 0 (j+1),S (i+1) (j+1)])
      (var 0*(var 0*var 3-var 1*var 2))
      ((var 0*var 0*var 3-var 2*var 0*var 1)-(var 0*var 1*var 2-var 2*var 1*var 0))
      (by decide +kernel)
  intro x
  apply int_nonneg_of_mul_pos_left hp
  unfold quad
  rw [← dot_matScale_right]
  exact h x

theorem psd_det2_nonneg (s : Sym 2 S) (p : PSD 2 S) : 0 ≤ minor2 S 0 1 := by
  cases int_zero_or_pos_of_nonneg (diag_nn p (by decide : 0 < 2)) with
  | inl z =>
    unfold minor2
    rw [z, null_row s p (by decide) (by decide) z (j := 1), izero_mul, izero_mul, isub_self]
    exact ile_refl_af _
  | inr h =>
    unfold minor2
    rw [imul_comm (S 0 1)]
    exact diag_nn (schur_psd (n := 1) s p h).2 (by decide : 0 < 1)

theorem psd_det3_nonneg (s : Sym 3 S) (p : PSD 3 S) : 0 ≤ det3 S := by
  cases int_zero_or_pos_of_nonneg (diag_nn p (by decide : 0 < 3)) with
  | inl z =>
    have row := fun j hj => null_row s p (by decide) (j := j) hj z
    unfold det3
    rw [z, row 1 (by decide), row 2 (by decide), izero_mul, izero_mul, izero_mul]
    exact (by decide : (0:Int) ≤ 0-0+0)
  | inr h =>
    have e : S 0 0 * det3 S = minor2 (schur S) 0 1 :=
      cert (entries S 0) (X 0 0 * det3 X) (minor2 (schur X) 0 1) (by decide +kernel)
    apply int_nonneg_of_mul_pos_left h
    rw [e]
    have r := schur_psd (n := 2) s p h
    exact psd_det2_nonneg r.1 r.2

set_option maxHeartbeats 1600000 in
theorem psd_det4_nonneg (s : Sym 4 S) (p : PSD 4 S) : 0 ≤ det4 S := by
  cases int_zero_or_pos_of_nonneg (diag_nn p (by decide : 0 < 4)) with
  | inl z =>
    have row := fun j hj => null_row s p (by decide) (j := j) hj z
    unfold det4
    rw [z, row 1 (by decide), row 2 (by decide), row 3 (by decide),
      izero_mul, izero_mul, izero_mul, izero_mul]
    exact (by decide : (0:Int) ≤ 0-0+0-0)
  | inr h =>
    have e : S 0 0 * S 0 0 * det4 S = det3 (schur S) :=
      cert (entries S 0) (X 0 0 * X 0 0 * det4 X) (det3 (schur X)) (by decide +kernel)
    apply int_nonneg_of_mul_pos_left (mp h h)
    rw [e]
    have r := schur_psd (n := 3) s p h
    exact psd_det3_nonneg r.1 r.2

private theorem principal2 (s : Sym d S) (p : PSD d S) {i j : Nat}
    (hi : i < d) (hj : j < d) : 0 ≤ minor2 S i j := by
  let f := fun k => if Nat.beq k 0 then i else j
  have h := restrict_psd (n := 2) s p f (on2 hi hj)
  exact psd_det2_nonneg h.1 h.2

private theorem principal3 (s : Sym 4 S) (p : PSD 4 S) {k : Nat} (hk : k < 4) :
    0 ≤ coMinor S k k := by
  have ht : ∀ t, t < 4 → ∀ i, i < 3 → skipAt t i < 4 :=
    on4 (on3 (by decide) (by decide) (by decide)) (on3 (by decide) (by decide) (by decide))
        (on3 (by decide) (by decide) (by decide)) (on3 (by decide) (by decide) (by decide))
  have h := restrict_psd s p (skipAt k) (ht k hk)
  exact psd_det3_nonneg h.1 h.2

theorem coefficients3_nonneg (s : Sym 3 S) (p : PSD 3 S) :
    0 ≤ e1_3 S ∧ 0 ≤ e2_3 S ∧ 0 ≤ e3_3 S :=
  ⟨finSum_nonneg 3 (fun i => S i i) (fun _ hi => diag_nn p hi),
   an (an (principal2 s p (by decide) (by decide)) (principal2 s p (by decide) (by decide)))
     (principal2 s p (by decide) (by decide)), psd_det3_nonneg s p⟩

theorem coefficients4_nonneg (s : Sym 4 S) (p : PSD 4 S) :
    0 ≤ e1_4 S ∧ 0 ≤ e2_4 S ∧ 0 ≤ e3_4 S ∧ 0 ≤ e4_4 S := by
  have h := restrict_psd (n := 3) s p (fun i => i) (fun _ hi => Nat.lt_succ_of_lt hi)
  exact ⟨finSum_nonneg 4 (fun i => S i i) (fun _ hi => diag_nn p hi),
    an (an (an (coefficients3_nonneg h.1 h.2).2.1 (principal2 s p (by decide) (by decide)))
      (principal2 s p (by decide) (by decide))) (principal2 s p (by decide) (by decide)),
    finSum_nonneg 4 (fun i => coMinor S i i) (fun _ hi => principal3 s p hi), psd_det4_nonneg s p⟩

variable {l : Int}

theorem D3_ge_one (s : Sym 3 S) (p : PSD 3 S) (hl : 0 ≤ l) : 1 ≤ D3 l S := by
  rcases coefficients3_nonneg s p with ⟨u,v,w⟩
  rw [characteristic3]
  exact ap (ap (ap (by decide) (mn hl u)) (mn (mn hl hl) v)) (mn (mn (mn hl hl) hl) w)

theorem D4_ge_one (s : Sym 4 S) (p : PSD 4 S) (hl : 0 ≤ l) : 1 ≤ D4 l S := by
  rcases coefficients4_nonneg s p with ⟨u,v,w,z⟩
  rw [characteristic4]
  have h := mn hl hl
  exact ap (ap (ap (ap (by decide) (mn hl u)) (mn h v)) (mn (mn h hl) w)) (mn (mn (mn h hl) hl) z)

theorem D3_pos (s : Sym 3 S) (p : PSD 3 S) (hl : 0 ≤ l) : 0 < D3 l S := D3_ge_one s p hl

theorem D4_pos (s : Sym 4 S) (p : PSD 4 S) (hl : 0 ≤ l) : 0 < D4 l S := D4_ge_one s p hl

theorem solvesPos3 (s : Sym 3 S) (p : PSD 3 S) (hl : 0 ≤ l) :
    SolvesPos 3 (resolvent l S) (R3 l S) (D3 l S) := ⟨D3_pos s p hl, generating3 S l⟩

theorem solvesPos4 (s : Sym 4 S) (p : PSD 4 S) (hl : 0 ≤ l) :
    SolvesPos 4 (resolvent l S) (R4 l S) (D4 l S) := ⟨D4_pos s p hl, generating4 S l⟩
end Minors

/- The transfer factor has numerator modeNum and denominator gd*(1+x),
   where x is the product of the eigenvalue and the ridge reciprocal. -/
def modeNum (gn gd x : Int) := gn + gd*x
def modeDen (gd x : Int) := gd*(1+x)
theorem transfer_residual (gn gd x : Int) :
    modeDen gd x - modeNum gn gd x = gd-gn := by
  exact cert (env [gn, gd, x])
    (var 1*(1+var 2)-(var 0+var 1*var 2))
    (var 1-var 0) (by decide +kernel)

theorem null_transfer (gn gd : Int) :
    modeNum gn gd 0 = gn ∧ modeDen gd 0 = gd := by
  unfold modeNum modeDen
  rw [imul_zero, iadd_zero, iadd_zero, imul_one]
  exact ⟨rfl,rfl⟩

theorem mode_increasing {gn gd x y : Int} (hg : gn < gd) (h : x < y) :
    modeNum gn gd x * (1+y) < modeNum gn gd y * (1+x) := by
  apply ltGap
  have e : modeNum gn gd y * (1+x) - modeNum gn gd x * (1+y) = (gd-gn)*(y-x) := by
    exact cert (env [gn, gd, x, y])
      ((var 0+var 1*var 3)*(1+var 2)-(var 0+var 1*var 2)*(1+var 3))
      ((var 1-var 0)*(var 3-var 2)) (by decide +kernel)
  rw [e]
  exact mp (gap hg) (gap h)

theorem modeDen_pos {gd x : Int} (hgd : 0 < gd) (hx : 0 ≤ x) : 0 < modeDen gd x :=
  mp hgd (ap (by decide) hx)

theorem mode_rational_increasing {gn gd x y : Int} (hgd : 0 < gd) (hg : gn < gd)
    (hx : 0 ≤ x) (hxy : x < y) :
    0 < modeDen gd x ∧ 0 < modeDen gd y ∧
    modeNum gn gd x * modeDen gd y < modeNum gn gd y * modeDen gd x := by
  refine ⟨modeDen_pos hgd hx, modeDen_pos hgd (ile_trans_af hx (weak hxy)), ltGap ?_⟩
  unfold modeDen
  rw [← imul_assoc, imul_comm (modeNum gn gd y), imul_assoc,
      ← imul_assoc (modeNum gn gd x), imul_comm (modeNum gn gd x), imul_assoc gd,
      ← imul_sub]
  exact mp hgd (gap (mode_increasing hg hxy))

theorem mode_mu_strict {gn gd l x y : Int} (hg : gn < gd) (hl : 0 < l) (h : x < y) :
    modeNum gn gd (l*x) * (1+l*y) < modeNum gn gd (l*y) * (1+l*x) :=
  mode_increasing hg (ltGap (by rw [← imul_sub]; exact mp hl (gap h)))

theorem mode_lambda_strict {gn gd a b u : Int} (hg : gn < gd) (hu : 0 < u) (h : a < b) :
    modeNum gn gd (a*u) * (1+b*u) < modeNum gn gd (b*u) * (1+a*u) :=
  mode_increasing hg (ltGap (by rw [← isub_mul]; exact mp (gap h) hu))

theorem mode_lambda_weak {gn gd a b u : Int} (hg : gn < gd) (hu : 0 ≤ u) (h : a < b) :
    modeNum gn gd (a*u) * (1+b*u) ≤ modeNum gn gd (b*u) * (1+a*u) := by
  cases int_zero_or_pos_of_nonneg hu with
  | inl e => rw [e, imul_zero, imul_zero]; exact ile_refl_af _
  | inr p => exact weak (mode_lambda_strict hg p h)

theorem signal_preservation {gn gd l u : Int} (hg : gn < gd) (hl : 0 < l) (hu : 0 < u) :
    gn*(1+l*u) < modeNum gn gd (l*u) ∧ modeNum gn gd (l*u) < modeDen gd (l*u) := by
  have h := mode_increasing hg (mp hl hu)
  rw [(null_transfer gn gd).1, iadd_zero, imul_one] at h
  exact ⟨h,ltGap (by rw [transfer_residual]; exact gap hg)⟩

theorem distortion_residual (gn gd x : Int) :
    (gd-gn)*(gd-gn)*((1+x)*(1+x)) - 4*x*((gd-gn)*(gd-gn)) =
      (gd-gn)*(gd-gn)*((1-x)*(1-x)) := by
  exact cert (env [gn, gd, x])
    ((var 1-var 0)*(var 1-var 0)*((1+var 2)*(1+var 2))-4*var 2*((var 1-var 0)*(var 1-var 0)))
    ((var 1-var 0)*(var 1-var 0)*((1-var 2)*(1-var 2))) (by decide +kernel)

theorem distortion_ceiling (gn gd x : Int) :
    4*x*((gd-gn)*(gd-gn)) ≤ (gd-gn)*(gd-gn)*((1+x)*(1+x)) := by
  apply ile_of_sub_nonneg
  rw [distortion_residual]
  exact mn (isq_nonneg_af _) (isq_nonneg_af _)

theorem distortion_sharp (gn gd x : Int) :
    (gd-gn)*(gd-gn)*((1+x)*(1+x)) = 4*x*((gd-gn)*(gd-gn)) ↔ gd = gn ∨ x = 1 := by
  constructor
  · intro h
    have hz := isub_eq_zero_iff.mpr h
    rw [distortion_residual] at hz
    cases decEq gd gn with
    | isTrue e => exact Or.inl e
    | isFalse e =>
      cases decEq x 1 with
      | isTrue z => exact Or.inr z
      | isFalse z =>
        exact False.elim (nz (mp (sqp (fun k => e (isub_eq_zero_iff.mp k)))
          (sqp (fun k => z (isub_eq_zero_iff.mp k).symm))) hz)
  · intro h
    apply isub_eq_zero_iff.mp
    rw [distortion_residual]
    cases h with
    | inl e => rw [e, isub_self, izero_mul, izero_mul]
    | inr e => rw [e, isub_self, izero_mul, imul_zero]

private theorem apply_eigen {d : Nat} {S : Mat} {u : Vec} {a : Int}
    (h : ∀ i, i < d → matVec d S u i = a*u i) (x : Vec) :
    dot d x (matVec d S u) = a*dot d x u := by
  refine Eq.trans ?_ (dot_scale_right d a x u)
  exact finSum_ext _ _ _ (fun i hi => congrArg (x i * ·) (h i hi))

theorem eigen_transfer {m d : Nat} {S W V : Mat} {u : Vec} {D l gn gd a : Int}
    (h : EqM m d (matMul d V (resolvent l S)) (normalRHS d W S D gn gd l))
    (e : ∀ i, i < d → matVec d S u i = a*u i) {i : Nat} (hi : i < m) :
    (1+l*a)*matVec d V u i = D*modeNum gn gd (l*a)*matVec d W u i := by
  have z := leftEq h (fun j _ => u j) hi 0
  unfold normalRHS at z
  rw [mul_assoc, mul_assoc, scaleL] at z
  change dot d (V i) (matVec d (resolvent l S) u) =
    D*dot d (W i) (matVec d (pencil gn (gd*l) S) u) at z
  unfold resolvent pencil scalar at z
  rw [dot_matAdd_right, dot_matAdd_right, dot_matScale_right, dot_matScale_right,
    dot_matScale_right, dot_eyeMat_right, dot_eyeMat_right, apply_eigen e, apply_eigen e] at z
  change (1+l*a)*dot d (V i) u = D*(gn+gd*(l*a))*dot d (W i) u
  rw [iadd_mul, ione_mul, imul_assoc l, z, imul_assoc D, iadd_mul, imul_assoc gd,
      imul_assoc gd, imul_assoc l]

/- Ridge leverage and Foster conservation. The physical bond Laplacian
   and conservation law are motivated by Elmeligy, Pashine & Schwarz,
   arXiv:2611.22070. The ridge adds a positive grounding term. -/
def Weights (N : Nat) (w : Vec) := ∀ i, i < N → 0 ≤ w i
def leverage (d : Nat) (l : Int) (R : Mat) (w : Vec) (U : Mat) : Vec :=
  fun i => l*w i * quad d R (U i)
def effective (d : Nat) (D : Int) (R : Mat) := Int.ofNat d * D - matTrace d R
def without (w : Vec) (i : Nat) : Vec := fun j => if Nat.beq j i then 0 else w j

section Foster
variable {d N r : Nat} {S R U : Mat} {w : Vec} {D l : Int}

theorem resolvent_energy (h : Solves d (resolvent l S) R D) (u : Vec) :
    D * quad d R u = normSq d (matVec d R u) + l*quad d S (matVec d R u) := by
  rw [← shifted_energy]
  unfold quad
  rw [solve_bilinear h, dot_comm d (matVec d R u)]

theorem resistance_lower (h : Solves d (resolvent l S) R D) (p : PSD d S)
    (hl : 0 ≤ l) (u : Vec) : normSq d (matVec d R u) ≤ D*quad d R u := by
  rw [resolvent_energy h]
  have g := iadd_le_iadd_af (ile_refl_af (normSq d (matVec d R u))) (mn hl (p (matVec d R u)))
  rw [iadd_zero] at g
  exact g

theorem resistance_nonneg (h : Solves d (resolvent l S) R D) (p : PSD d S)
    (hl : 0 ≤ l) (hd : 0 < D) (u : Vec) : 0 ≤ quad d R u :=
  int_nonneg_of_mul_pos_left hd (ile_trans_af (normSq_nonneg ..) (resistance_lower h p hl u))

theorem solve_norm_positive {A : Mat} (h : Solves d A R D) (hd : 0 < D)
    {u : Vec} (hu : Nonzero d u) : 0 < normSq d (matVec d R u) := by
  apply pos (normSq_nonneg ..)
  intro z
  have e := solve_bilinear h u u
  have zero : dot d u (matVec d A (matVec d R u)) = 0 := by
    rw [dot_comm, dot_matVec_transpose, dot_comm]
    exact dot_zero_of_normSq_zero _ _ _ z
  exact nz (mp hd (norm_positive hu)) (e.symm.trans zero)

theorem resistance_positive (h : Solves d (resolvent l S) R D) (p : PSD d S)
    (hl : 0 ≤ l) (hd : 0 < D) {u : Vec} (hu : Nonzero d u) : 0 < quad d R u :=
  cancelPos hd (ile_trans_af (solve_norm_positive h hd hu) (resistance_lower h p hl u))

theorem covariance_energy (d N : Nat) (w : Vec) (U : Mat) (y : Vec) :
    quad d (covOp N w U) y = finSum N (fun j => w j*(dot d (U j) y * dot d (U j) y)) := by
  unfold quad
  rw [dot_covOp_eq_weighted_gram]
  exact finSum_ext _ _ _ (fun j _ => by rw [dot_comm d y])

theorem covariance_delete {i : Nat} (hi : i < N) (d : Nat) (w : Vec) (U : Mat) (y : Vec) :
    quad d (covOp N w U) y =
    w i*(dot d (U i) y * dot d (U i) y) + quad d (covOp N (without w i) U) y := by
  rw [covariance_energy, covariance_energy]
  let f := fun j => dot d (U j) y * dot d (U j) y
  refine Eq.trans ?_ (congrArg (· + finSum N (fun j => without w i j*f j))
    (finSum_delta N i hi (w i*f i)))
  rw [← finSum_add]
  apply finSum_ext
  intro j _
  unfold without
  cases h : Nat.beq j i with
  | false => exact (izero_add _).symm
  | true =>
    change w j*f j = w i*f i + 0*f j
    rw [nat_beq_true_eq_af h, izero_mul, iadd_zero]

theorem leverage_split (h : Solves d (resolvent l (covOp N w U)) R D)
    {i : Nat} (hi : i < N) :
    let y := matVec d R (U i)
    let q := quad d R (U i)
    D*q = normSq d y + l*w i*(q*q) + l*quad d (covOp N (without w i) U) y := by
  dsimp only
  rw [resolvent_energy h, covariance_delete hi, imul_add, ← imul_assoc, ← iadd_assoc]
  rfl

theorem leverage_nonneg (h : Solves d (resolvent l (covOp N w U)) R D)
    (hw : Weights N w) (hl : 0 ≤ l) (hd : 0 < D) {i : Nat} (hi : i < N) :
    0 ≤ leverage d l R w U i :=
  mn (mn hl (hw i hi)) (resistance_nonneg h (quad_covOp_nonneg _ _ _ _ hw) hl hd _)

theorem leverage_positive (h : Solves d (resolvent l (covOp N w U)) R D)
    (hw : Weights N w) (hl : 0 < l) (hd : 0 < D) {i : Nat}
    (wi : 0 < w i) (ui : Nonzero d (U i)) : 0 < leverage d l R w U i :=
  mp (mp hl wi) (resistance_positive h (quad_covOp_nonneg _ _ _ _ hw) (nn hl) hd ui)

/- Each summand in a cleared factorization costs strictly less than cD.
   The residual always contains c times the squared solution norm. -/
private theorem scaled_upper {c : Int} (hc : 0 < c)
    (h : SolvesPos d (resolvent l S) R D) (hl : 0 ≤ l)
    (hw : Weights N w) (factor : EqM d d (matScale c S) (covOp N w U))
    {i : Nat} (hi : i < N) : leverage d l R w U i < c*D := by
  let y := matVec d R (U i)
  let q := quad d R (U i)
  have e : c*D*q = c*normSq d y + l*quad d (covOp N w U) y := by
    have f : c*quad d S y = quad d (covOp N w U) y := by
      unfold quad
      rw [← dot_matScale_right]
      apply finSum_ext
      intro a ha
      apply congrArg (y a * ·)
      exact finSum_ext _ _ _ (fun b hb => congrArg (· * y b) (factor a ha b hb))
    unfold q
    rw [imul_assoc, resolvent_energy h.2, imul_add, ← f, ← imul_assoc c l, imul_comm c l, imul_assoc l]
  have hq : 0 ≤ q := int_nonneg_of_mul_pos_left (mp hc h.1) (by
    rw [e]
    exact an (mn (nn hc) (normSq_nonneg ..)) (mn hl (quad_covOp_nonneg _ _ _ _ hw y)))
  cases int_zero_or_pos_of_nonneg hq with
  | inl z =>
    change l*w i*q < _
    rw [z, imul_zero]
    exact mp hc h.1
  | inr qp =>
    have hy : 0 < normSq d y :=
      pos (normSq_nonneg ..) (fun t => nz qp (dot_zero_of_normSq_zero d (U i) y t))
    have hw' : Weights N (without w i) := by
      intro j hj
      unfold without
      cases Nat.beq j i
      · exact hw j hj
      · exact ile_refl_af _
    apply ltGap
    apply cancelPos (a := c*D - leverage d l R w U i) qp
    change 0 < q * (c*D - l*w i*q)
    rw [imul_sub, imul_comm q (c*D), imul_comm q (l*w i*q), imul_assoc (l*w i), e,
        covariance_delete hi, imul_add, ← imul_assoc l]
    have alg (a b t : Int) : a+(b+t)-b = a+t := by
      rw [iadd_comm b t, isub_eq, iadd_assoc, iadd_assoc, iadd_neg_right, iadd_zero]
    change 0 < c*normSq d y + (l*w i*(q*q) + l*quad d (covOp N (without w i) U) y) - l*w i*(q*q)
    rw [alg]
    exact ap (mp hc hy) (mn hl (quad_covOp_nonneg _ _ _ _ hw' y))

theorem leverage_strict_upper (h : Solves d (resolvent l (covOp N w U)) R D)
    (hw : Weights N w) (hl : 0 ≤ l) (hd : 0 < D) {i : Nat} (hi : i < N) :
    leverage d l R w U i < D := by
  have e : EqM d d (matScale 1 (covOp N w U)) (covOp N w U) := fun _ _ _ _ => ione_mul _
  have g := scaled_upper (by decide : (0:Int) < 1) ⟨hd,h⟩ hl hw e hi
  rw [ione_mul] at g
  exact g

theorem trace_covariance (d N : Nat) (w : Vec) (U R : Mat) :
    matTrace d (matMul d (covOp N w U) R) = finSum N (fun i => w i * quad d R (U i)) := by
  unfold matTrace matMul covOp
  have e (j : Nat) : finSum d (fun k => finSum N (fun i => w i*(U i j*U i k))*R k j) =
      finSum N (fun i => w i*(U i j*matVec d (matT R) (U i) j)) := by
    refine Eq.trans (finSum_ext _ _ _ (fun k _ => (finSum_scale_right N (R k j)
      (fun i => w i*(U i j*U i k))).symm)) ?_
    rw [finSum_swap]
    apply finSum_ext
    intro i _
    unfold matVec matT
    rw [← finSum_scale, ← finSum_scale]
    apply finSum_ext
    intro k _
    rw [imul_assoc, imul_assoc, imul_comm (U i k)]
  refine Eq.trans (finSum_ext d _ _ (fun j _ => e j)) ?_
  rw [finSum_swap]
  apply finSum_ext
  intro i _
  rw [finSum_scale]
  apply congrArg (w i * ·)
  change dot d (U i) (matVec d (matT R) (U i)) = _
  rw [← dot_matVec_transpose, dot_comm]
  rfl

theorem leverage_trace (d N : Nat) (l : Int) (R : Mat) (w : Vec) (U : Mat) :
    finSum N (leverage d l R w U) = matTrace d (matScale l (matMul d (covOp N w U) R)) := by
  rw [trScale, trace_covariance, ← finSum_scale]
  exact finSum_ext _ _ _ (fun _ _ => imul_assoc ..)

theorem resolvent_trace (h : Solves d (resolvent l S) R D) :
    matTrace d (matScale l (matMul d S R)) = effective d D R := by
  have e : EqM d d (matAdd R (matScale l (matMul d S R))) (scalar D) := by
    intro i hi j hj
    have z := h i hi j hj
    unfold resolvent at z
    rw [addL, leftI _ hi, scaleL] at z
    exact z
  have g := trace_eq e
  rw [trAdd, trace_scalar] at g
  unfold effective
  rw [← g, isub_eq, iadd_comm (matTrace d R), iadd_assoc, iadd_neg_right, iadd_zero]

theorem foster (h : Solves d (resolvent l (covOp N w U)) R D) :
    finSum N (leverage d l R w U) = effective d D R :=
  (leverage_trace ..).trans (resolvent_trace h)

theorem dim_ceiling (_s : Sym d S) (p : PSD d S) (hl : 0 ≤ l)
    (h : SolvesPos d (resolvent l S) R D) :
    effective d D R ≤ Int.ofNat d * D ∧ (0 < d → effective d D R < Int.ofNat d * D) := by
  have diag (i : Nat) (hi : i < d) : 0 < R i i := by
    rw [← basis_pair hi hi R]
    have ne : Nonzero d (eyeMat i) := by
      refine ⟨i, hi, ?_⟩
      unfold eyeMat
      rw [nat_beq_self_af]
      exact (by decide : (1:Int) ≠ 0)
    exact resistance_positive h.2 p hl h.1 ne
  have g : ∀ i, i < d → 0 ≤ R i i := fun i hi => nn (diag i hi)
  have e : Int.ofNat d*D - effective d D R = matTrace d R := by
    unfold effective
    rw [isub_eq, isub_eq, ineg_add, ineg_neg, ← iadd_assoc, iadd_neg_right, izero_add]
  constructor
  · apply ile_of_sub_nonneg
    rw [e]
    exact finSum_nonneg _ _ g
  · intro hd
    apply ltGap
    rw [e]
    exact sum_positive g hd (diag 0 hd)

theorem rank_ceiling_weighted {c : Int} {α : Vec} {V : Mat} (hc : 0 < c)
    (hw : Weights r α) (factor : EqM d d (matScale c (covOp N w U)) (covOp r α V))
    (hl : 0 ≤ l) (h : SolvesPos d (resolvent l (covOp N w U)) R D) :
    finSum N (leverage d l R w U) ≤ Int.ofNat r*D ∧
    (0 < r → finSum N (leverage d l R w U) < Int.ofNat r*D) := by
  have tr : matTrace d (matMul d (covOp r α V) R) =
      c * matTrace d (matMul d (covOp N w U) R) := by
    rw [← trScale]
    exact trace_eq (fun i hi j _ => (leftEq factor R hi j).symm.trans (scaleL ..))
  have e : c * finSum N (leverage d l R w U) = finSum r (leverage d l R α V) := by
    rw [leverage_trace, leverage_trace, trScale, trScale, tr, ← imul_assoc, imul_comm c l, imul_assoc]
  have diffSum : c * (Int.ofNat r*D - finSum N (leverage d l R w U)) =
      finSum r (fun i => c*D - leverage d l R α V i) := by
    rw [imul_sub, e, ← sum_const, ← finSum_scale, finSum_sub]
  have t := fun i hi => gap (scaled_upper hc h hl hw factor (i := i) hi)
  have g := fun i hi => nn (t i hi)
  constructor
  · apply ile_of_sub_nonneg
    apply int_nonneg_of_mul_pos_left hc
    rw [diffSum]
    exact finSum_nonneg _ _ g
  · intro hr
    apply ltGap
    apply cancelPos hc
    rw [diffSum]
    exact sum_positive g hr (t 0 hr)

theorem rank_ceiling (h : Solves d (resolvent l (covOp N w U)) R D)
    (hl : 0 ≤ l) (hd : 0 < D) {V : Mat}
    (factor : EqM d d (covOp N w U) (covOp r (fun _ => 1) V)) :
    finSum N (leverage d l R w U) ≤ Int.ofNat r*D ∧
    (0 < r → finSum N (leverage d l R w U) < Int.ofNat r*D) := by
  have e : EqM d d (matScale 1 (covOp N w U)) (covOp r (fun _ => 1) V) :=
    fun i hi j hj => (ione_mul _).trans (factor i hi j hj)
  exact rank_ceiling_weighted (by decide : (0:Int) < 1) (fun _ _ => by decide) e hl ⟨hd,h⟩
end Foster

/- General algebraic matrix rank over cleared integers (identical to rational
   and real rank for integer matrices) and constructive PSD rank factorisation. -/
def HasRankLe (d : Nat) (S : Mat) (r : Nat) : Prop :=
  ∃ (c : Int) (A B : Mat), 0 < c ∧ EqM d d (matScale c S) (matMul r A B)

def MatrixRank (d : Nat) (S : Mat) (r : Nat) : Prop :=
  HasRankLe d S r ∧ ∀ k, k < r → ¬ HasRankLe d S k

def pivotSchur (S : Mat) (j0 : Nat) : Mat :=
  fun i j => S j0 j0 * S i j - S i j0 * S j0 j

section RankCeiling
variable {d N r : Nat} {S R U : Mat} {w : Vec} {D l : Int}

private theorem int_eq_zero_of_mul_pos_left {c x : Int} (hc : 0 < c) (h : c * x = 0) : x = 0 := by
  cases decEq x 0 with
  | isTrue e => exact e
  | isFalse ne =>
    have hsq : c * (x * x) = 0 := by rw [← imul_assoc, h, izero_mul]
    exact False.elim (nz (mp hc (sqp ne)) hsq)

private theorem fin_exists_or_forall (n : Nat) (f : Nat → Int) :
    (∃ k, k < n ∧ f k ≠ 0) ∨ (∀ k, k < n → f k = 0) := by
  induction n with
  | zero => exact Or.inr (fun _ h => False.elim (Nat.not_lt_zero _ h))
  | succ n ih =>
    cases decEq (f n) 0 with
    | isFalse ne => exact Or.inl ⟨n, Nat.lt_succ_self n, ne⟩
    | isTrue z =>
      cases ih with
      | inl ex =>
        rcases ex with ⟨k, hk, ne⟩
        exact Or.inl ⟨k, Nat.lt_trans hk (Nat.lt_succ_self n), ne⟩
      | inr all =>
        exact Or.inr (fun k hk =>
          match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
          | Or.inl e => e ▸ z
          | Or.inr lt => all k lt)

private theorem finSum_nonzero_exists {n : Nat} {f : Nat → Int} (h : finSum n f ≠ 0) :
    ∃ k, k < n ∧ f k ≠ 0 := by
  cases fin_exists_or_forall n f with
  | inl ex => exact ex
  | inr all =>
    have z : finSum n f = 0 := (finSum_ext n f (fun _ => 0) all).trans (finSum_zero n)
    exact False.elim (h z)

private theorem finSum_extract {r k0 : Nat} (hk0 : k0 < r + 1) (f : Nat → Int) :
    finSum (r + 1) f = finSum r (fun k => if Nat.beq k k0 then f r else f k) + f k0 := by
  cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk0) with
  | inl e =>
    rw [e]
    change finSum r f + f r = finSum r (fun k => if Nat.beq k r then f r else f k) + f r
    apply congrArg (· + f r)
    apply finSum_ext
    intro k hk
    rw [nat_beq_false_of_ne_af (Nat.ne_of_lt hk)]
    rfl
  | inr lt =>
    have split : finSum r (fun k => (if Nat.beq k k0 then f r else f k) - f k) = f r - f k0 := by
      have e1 : finSum r (fun k => (if Nat.beq k k0 then f r else f k) - f k) =
          finSum r (fun k => if Nat.beq k k0 then f r - f k0 else 0) := by
        apply finSum_ext
        intro k _
        cases h : Nat.beq k k0 with
        | false => exact isub_self (f k)
        | true => rw [nat_beq_true_eq_af h]; rfl
      rw [e1]
      exact finSum_delta r k0 lt (f r - f k0)
    rw [finSum_sub] at split
    change finSum r f + f r = finSum r (fun k => if Nat.beq k k0 then f r else f k) + f k0
    have eq1 : finSum r (fun k => if Nat.beq k k0 then f r else f k) =
        finSum r f + (f r - f k0) := by
      rw [← split, isub_eq, iadd_comm (finSum r f), iadd_assoc, iadd_neg_left, iadd_zero]
    rw [eq1, isub_eq, iadd_assoc, iadd_assoc, iadd_neg_left, iadd_zero]

private theorem pivotSchur_psd (s : Sym d S) (p : PSD d S) {j0 : Nat}
    (hj0 : j0 < d) (hp : 0 < S j0 j0) :
    Sym d (pivotSchur S j0) ∧ PSD d (pivotSchur S j0) := by
  have symm {i j : Nat} (hi : i < d) (hj : j < d) : S j i = S i j := s i hi j hj
  constructor
  · intro i hi j hj
    unfold matT pivotSchur
    rw [symm hi hj, symm hj0 hj, symm hj0 hi, imul_comm (S j0 j)]
  let a := S j0 j0
  let U : Mat := fun i => vecSub (vecScale a (eyeMat i)) (vecScale (S i j0) (eyeMat j0))
  have h : PSD d (matScale a (pivotSchur S j0)) := by
    apply pull_psd p U
    intro i hi j hj
    unfold U
    rw [dot_sub_left, symmetric_pair s, dot_sub_left, symmetric_pair s (vecScale (S i j0) _),
        dot_sub_left, mixed_scale s, mixed_scale s, mixed_scale s, mixed_scale s,
        basis_pair hj hi, basis_pair hj0 hi, basis_pair hj hj0, basis_pair hj0 hj0]
    unfold matScale pivotSchur
    rw [symm hi hj, symm hi hj0, symm hj0 hj]
    exact cert (env [a, S i j0, S j0 j, S i j])
      (var 0 * (var 0 * var 3 - var 1 * var 2))
      ((var 0 * var 0 * var 3 - var 2 * var 0 * var 1) -
       (var 0 * var 1 * var 2 - var 2 * var 1 * var 0))
      (by decide +kernel)
  intro x
  apply int_nonneg_of_mul_pos_left hp
  unfold quad
  rw [← dot_matScale_right]
  exact h x

private theorem pivotSchur_rank_drop {j0 : Nat} (hj0 : j0 < d) (hp : 0 < S j0 j0)
    (hr : HasRankLe d S (r + 1)) : HasRankLe d (pivotSchur S j0) r := by
  rcases hr with ⟨c0, A, B, hc0, hAB⟩
  have hpos : 0 < c0 * S j0 j0 := mp hc0 hp
  have hneSum : finSum (r + 1) (fun k => A j0 k * B k j0) ≠ 0 := by
    have heq := hAB j0 hj0 j0 hj0
    unfold matScale matMul at heq
    rw [← heq]
    exact nz hpos
  rcases finSum_nonzero_exists hneSum with ⟨k0, hk0, hprod⟩
  have hα : A j0 k0 ≠ 0 := fun z => hprod (by rw [z, izero_mul])
  let α := A j0 k0
  let A1 : Mat := fun i k => if Nat.beq k k0 then A i r else A i k
  let B1 : Mat := fun k j => if Nat.beq k k0 then B r j else B k j
  have hsplit {i j : Nat} (hi : i < d) (hj : j < d) :
      finSum r (fun k => A1 i k * B1 k j) = c0 * S i j - A i k0 * B k0 j := by
    have h1 := (hAB i hi j hj).trans (finSum_extract hk0 (fun k => A i k * B k j))
    have h2 : finSum r (fun k => if Nat.beq k k0 then A i r * B r j else A i k * B k j) =
        finSum r (fun k => A1 i k * B1 k j) := by
      apply finSum_ext
      intro k _
      unfold A1 B1
      cases Nat.beq k k0 <;> rfl
    rw [h2] at h1
    unfold matScale at h1
    rw [h1, isub_eq, iadd_assoc, iadd_neg_right, iadd_zero]
  let At : Mat := fun i k => α * A1 i k - A1 j0 k * A i k0
  let Bt : Mat := fun k j => α * (S j0 j0 * B1 k j - B1 k j0 * S j0 j)
  have hM {i j : Nat} (hi : i < d) (hj : j < d) :
      finSum r (fun k => At i k * B1 k j) = α * c0 * S i j - c0 * A i k0 * S j0 j := by
    have hstep : finSum r (fun k => At i k * B1 k j) =
        α * finSum r (fun k => A1 i k * B1 k j) -
        A i k0 * finSum r (fun k => A1 j0 k * B1 k j) := by
      rw [← finSum_scale, ← finSum_scale, ← finSum_sub]
      apply finSum_ext
      intro k _
      exact cert (env [α, A1 i k, A1 j0 k, A i k0, B1 k j])
        ((var 0 * var 1 - var 2 * var 3) * var 4)
        (var 0 * (var 1 * var 4) - var 3 * (var 2 * var 4)) (by decide +kernel)
    rw [hstep, hsplit hi hj, hsplit hj0 hj]
    exact cert (env [α, c0, S i j, A i k0, B k0 j, S j0 j])
      (var 0 * (var 1 * var 2 - var 3 * var 4) - var 3 * (var 1 * var 5 - var 0 * var 4))
      (var 0 * var 1 * var 2 - var 1 * var 3 * var 5) (by decide +kernel)
  refine ⟨α * α * c0, At, Bt, mp (sqp hα) hc0, fun i hi j hj => ?_⟩
  have hprod2 : matMul r At Bt i j =
      α * (S j0 j0 * finSum r (fun k => At i k * B1 k j) -
           S j0 j * finSum r (fun k => At i k * B1 k j0)) := by
    unfold matMul
    rw [← finSum_scale, ← finSum_scale, ← finSum_sub, ← finSum_scale]
    apply finSum_ext
    intro k _
    exact cert (env [α, S j0 j0, S j0 j, At i k, B1 k j, B1 k j0])
      (var 3 * (var 0 * (var 1 * var 4 - var 5 * var 2)))
      (var 0 * (var 1 * (var 3 * var 4) - var 2 * (var 3 * var 5))) (by decide +kernel)
  rw [hprod2, hM hi hj, hM hi hj0]
  unfold matScale pivotSchur
  exact cert (env [α, c0, S j0 j0, S i j, S i j0, S j0 j, A i k0])
    ((var 0 * var 0 * var 1) * (var 2 * var 3 - var 4 * var 5))
    (var 0 * (var 2 * (var 0 * var 1 * var 3 - var 1 * var 6 * var 5) -
              var 5 * (var 0 * var 1 * var 4 - var 1 * var 6 * var 2))) (by decide +kernel)

theorem psd_rank_factor {d r : Nat} {S : Mat} (s : Sym d S) (p : PSD d S)
    (hr : HasRankLe d S r) :
    ∃ (c : Int) (α : Vec) (V : Mat), 0 < c ∧ Weights r α ∧
      EqM d d (matScale c S) (covOp r α V) := by
  induction r generalizing S with
  | zero =>
    rcases hr with ⟨c0, A, B, hc0, hAB⟩
    refine ⟨1, fun _ => 0, fun _ _ => 0, by decide,
      fun _ h => False.elim (Nat.not_lt_zero _ h), fun i hi j hj => ?_⟩
    have hzero : S i j = 0 := int_eq_zero_of_mul_pos_left hc0 (hAB i hi j hj)
    unfold matScale covOp
    rw [hzero, imul_zero]
    rfl
  | succ r ih =>
    cases fin_exists_or_forall d (fun j => S j j) with
    | inr allZero =>
      refine ⟨1, fun _ => 0, fun _ _ => 0, by decide, fun _ _ => ile_refl_af 0, fun i hi j hj => ?_⟩
      have hzero : S i j = 0 := null_row s p hi hj (allZero i hi)
      unfold matScale covOp
      rw [hzero, imul_zero]
      have hz : finSum (r + 1) (fun _ => (0 : Int) * (0 * 0)) = 0 :=
        (finSum_ext _ _ (fun _ => 0) (fun _ _ => rfl)).trans (finSum_zero _)
      exact hz.symm
    | inl ex =>
      rcases ex with ⟨j0, hj0, hne⟩
      have hp : 0 < S j0 j0 := pos (diag_nn p hj0) hne
      have hsp := pivotSchur_psd s p hj0 hp
      have hdrop := pivotSchur_rank_drop hj0 hp hr
      rcases ih hsp.1 hsp.2 hdrop with ⟨c1, α1, V1, hc1, hw1, hfac1⟩
      let α : Vec := fun k => if Nat.beq k r then c1 else α1 k
      let V : Mat := fun k => if Nat.beq k r then S j0 else V1 k
      have hw : Weights (r + 1) α := by
        intro k hk
        unfold α
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
        | inl e => rw [e, nat_beq_self_af]; exact nn hc1
        | inr lt => rw [nat_beq_false_of_ne_af (Nat.ne_of_lt lt)]; exact hw1 k lt
      refine ⟨c1 * S j0 j0, α, V, mp hc1 hp, hw, fun i hi j hj => ?_⟩
      have hprefix : finSum r (fun k => α k * (V k i * V k j)) = covOp r α1 V1 i j := by
        unfold covOp
        apply finSum_ext
        intro k hk
        unfold α V
        rw [nat_beq_false_of_ne_af (Nat.ne_of_lt hk)]
        rfl
      have hlast : α r * (V r i * V r j) = c1 * (S i j0 * S j0 j) := by
        unfold α V
        rw [nat_beq_self_af]
        change c1 * (S j0 i * S j0 j) = c1 * (S i j0 * S j0 j)
        have hsij : S j0 i = S i j0 := s i hi j0 hj0
        rw [hsij]
      change (c1 * S j0 j0) * S i j = finSum r (fun k => α k * (V k i * V k j)) + α r * (V r i * V r j)
      rw [hprefix, hlast, ← hfac1 i hi j hj]
      unfold matScale pivotSchur
      exact cert (env [c1, S j0 j0, S i j, S i j0, S j0 j])
        ((var 0 * var 1) * var 2)
        (var 0 * (var 1 * var 2 - var 3 * var 4) + var 0 * (var 3 * var 4)) (by decide +kernel)

theorem effective_rank_ceiling (s : Sym d S) (p : PSD d S)
    (hr : HasRankLe d S r) (hl : 0 ≤ l) (h : SolvesPos d (resolvent l S) R D) :
    effective d D R ≤ Int.ofNat r * D ∧ (0 < r → effective d D R < Int.ofNat r * D) := by
  rcases psd_rank_factor s p hr with ⟨c, α, V, hc, hw, factor⟩
  have tr : matTrace d (matMul d (covOp r α V) R) = c * matTrace d (matMul d S R) := by
    rw [← trScale]
    exact trace_eq (fun i hi j _ => (leftEq factor R hi j).symm.trans (scaleL ..))
  have e : c * effective d D R = finSum r (leverage d l R α V) := by
    rw [← resolvent_trace h.2, leverage_trace, trScale, trScale, tr,
        ← imul_assoc, imul_comm c l, imul_assoc]
  have diffSum : c * (Int.ofNat r * D - effective d D R) =
      finSum r (fun i => c * D - leverage d l R α V i) := by
    rw [imul_sub, e, ← sum_const, ← finSum_scale, finSum_sub]
  have t := fun i hi => gap (scaled_upper hc h hl hw factor (i := i) hi)
  have g := fun i hi => nn (t i hi)
  constructor
  · apply ile_of_sub_nonneg
    apply int_nonneg_of_mul_pos_left hc
    rw [diffSum]
    exact finSum_nonneg _ _ g
  · intro hrPos
    apply ltGap
    apply cancelPos hc
    rw [diffSum]
    exact sum_positive g hrPos (t 0 hrPos)

theorem foster_rank_ceiling (hw : Weights N w) (hr : HasRankLe d (covOp N w U) r)
    (hl : 0 ≤ l) (h : SolvesPos d (resolvent l (covOp N w U)) R D) :
    finSum N (leverage d l R w U) ≤ Int.ofNat r * D ∧
    (0 < r → finSum N (leverage d l R w U) < Int.ofNat r * D) := by
  rw [foster h.2]
  exact effective_rank_ceiling (fun i _ j _ => covOp_symm N w U j i)
    (quad_covOp_nonneg d N w U hw) hr hl h

theorem effective_exact_rank_ceiling (s : Sym d S) (p : PSD d S)
    (hr : MatrixRank d S r) (hl : 0 ≤ l) (h : SolvesPos d (resolvent l S) R D) :
    effective d D R ≤ Int.ofNat r * D ∧ (0 < r → effective d D R < Int.ofNat r * D) :=
  effective_rank_ceiling s p hr.1 hl h

theorem foster_exact_rank_ceiling (hw : Weights N w) (hr : MatrixRank d (covOp N w U) r)
    (hl : 0 ≤ l) (h : SolvesPos d (resolvent l (covOp N w U)) R D) :
    finSum N (leverage d l R w U) ≤ Int.ofNat r * D ∧
    (0 < r → finSum N (leverage d l R w U) < Int.ofNat r * D) :=
  foster_rank_ceiling hw hr.1 hl h

theorem hasRankLe_zero_entry {d i j : Nat} {S : Mat}
    (hi : i < d) (hj : j < d) (hr : HasRankLe d S 0) : S i j = 0 := by
  rcases hr with ⟨c, _, _, hc, hAB⟩
  exact int_eq_zero_of_mul_pos_left hc (hAB i hi j hj)

theorem hasRankLe_one_minor2_zero {d i j : Nat} {S : Mat}
    (hi : i < d) (hj : j < d) (hr : HasRankLe d S 1) : minor2 S i j = 0 := by
  rcases hr with ⟨c, A, B, hc, hAB⟩
  have h00 : c * S i i = A i 0 * B 0 i := (hAB i hi i hi).trans (izero_add _)
  have h11 : c * S j j = A j 0 * B 0 j := (hAB j hj j hj).trans (izero_add _)
  have h01 : c * S i j = A i 0 * B 0 j := (hAB i hi j hj).trans (izero_add _)
  have h10 : c * S j i = A j 0 * B 0 i := (hAB j hj i hi).trans (izero_add _)
  have e : (c * c) * minor2 S i j = 0 := by
    unfold minor2
    have eq1 : (c * c) * (S i i * S j j - S i j * S j i) =
        (c * S i i) * (c * S j j) - (c * S i j) * (c * S j i) :=
      cert (env [c, S i i, S j j, S i j, S j i])
        ((var 0 * var 0) * (var 1 * var 2 - var 3 * var 4))
        ((var 0 * var 1) * (var 0 * var 2) - (var 0 * var 3) * (var 0 * var 4))
        (by decide +kernel)
    rw [eq1, h00, h11, h01, h10]
    exact cert (env [A i 0, B 0 i, A j 0, B 0 j])
      ((var 0 * var 1) * (var 2 * var 3) - (var 0 * var 3) * (var 2 * var 1))
      0 (by decide +kernel)
  exact int_eq_zero_of_mul_pos_left (mp hc hc) e
end RankCeiling

section Comparison
variable {d N : Nat} {S A B U : Mat} {a b D E : Int} {w : Vec}

def velocity (d : Nat) (a b D E : Int) (A B : Mat) (u : Vec) :=
  vecSub (vecScale (b*D) (matVec d B u)) (vecScale (a*E) (matVec d A u))

private theorem comparison_expansion (s : Sym d S)
    (hb : Solves d (resolvent b S) B E) (x u : Vec) (c k : Int) :
    quad d (resolvent b S) (vecSub (vecScale c (matVec d B u)) (vecScale k x)) =
    c*c*(E*quad d B u) + k*k*(normSq d x + b*quad d S x) - 2*(c*k*(E*dot d u x)) := by
  have h := resolvent_sym s b
  rw [quad_sub h, quad_scale h, quad_scale h, mixed_scale h,
      symmetric_pair h (matVec d B u), solve_bilinear hb, dot_comm d x u,
      shifted_energy, ← resolvent_energy hb, shifted_energy]

theorem leverage_squares (s : Sym d S) (ha : Solves d (resolvent a S) A D)
    (hb : Solves d (resolvent b S) B E) (u : Vec) :
    a*b*D*E*(b*D*quad d B u - a*E*quad d A u) =
    a*quad d (resolvent b S) (velocity d a b D E A B u) +
      a*a*E*E*(b-a)*normSq d (matVec d A u) := by
  unfold velocity
  rw [comparison_expansion s hb]
  let x := normSq d (matVec d A u)
  let y := quad d S (matVec d A u)
  let q := quad d A u
  let r := quad d B u
  have z : D*q-(x+a*y) = 0 := isub_eq_zero_iff.mpr (resolvent_energy ha u)
  refine Eq.trans (show a*b*D*E*(b*D*r-a*E*q) =
      a*b*D*E*(b*D*r-a*E*q)-a*a*b*E*E*(D*q-(x+a*y)) by rw [z, imul_zero]; exact (iadd_zero _).symm) ?_
  exact cert (env [a, b, D, E, q, r, x, y])
    (var 0*var 1*var 2*var 3*(var 1*var 2*var 5-var 0*var 3*var 4)-var 0*var 0*var 1*var 3*var 3*(var 2*var 4-
      (var 6+var 0*var 7)))
    (var 0*((var 1*var 2)*(var 1*var 2)*(var 3*var 5)+(var 0*var 3)*(var 0*var 3)*(var 6+var 1*var 7)-
      2*((var 1*var 2)*(var 0*var 3)*(var 3*var 4)))+var 0*var 0*var 3*var 3*(var 1-var 0)*var 6) (by decide +kernel)

theorem shifted_nonneg (p : PSD d S) (hl : 0 ≤ a) (x : Vec) :
    0 ≤ quad d (resolvent a S) x := by
  rw [shifted_energy]
  exact an (normSq_nonneg ..) (mn hl (p x))

theorem leverage_comparison (s : Sym d S) (p : PSD d S)
    (ha : Solves d (resolvent a S) A D) (hb : Solves d (resolvent b S) B E)
    (hd : 0 < D) (he : 0 < E) (hl : 0 < a) (hab : a < b) (u : Vec) :
    a*E*quad d A u ≤ b*D*quad d B u ∧
    (Nonzero d u → a*E*quad d A u < b*D*quad d B u) := by
  have h2 : 0 < b := ile_trans_af hl (weak hab)
  have c := mp (mp (mp hl h2) hd) he
  have v := mn (nn hl) (shifted_nonneg p (nn h2) (velocity d a b D E A B u))
  have k := mp (mp (mp (mp hl hl) he) he) (gap hab)
  constructor
  · apply ile_of_sub_nonneg
    apply int_nonneg_of_mul_pos_left c
    rw [leverage_squares s ha hb]
    exact an v (mn (nn k) (normSq_nonneg ..))
  · intro h
    apply ltGap
    apply cancelPos c
    rw [leverage_squares s ha hb]
    exact pa v (mp k (solve_norm_positive ha hd h))

theorem resistance_squares (s : Sym d S) (ha : Solves d (resolvent a S) A D)
    (hb : Solves d (resolvent b S) B E) (u : Vec) :
    D*E*(E*quad d A u - D*quad d B u) =
    quad d (resolvent a S) (vecSub (vecScale E (matVec d A u)) (vecScale D (matVec d B u))) +
      D*D*(b-a)*quad d S (matVec d B u) := by
  rw [comparison_expansion s ha]
  let x := normSq d (matVec d B u)
  let y := quad d S (matVec d B u)
  let q := quad d A u
  let r := quad d B u
  have z : E*r-(x+b*y) = 0 := isub_eq_zero_iff.mpr (resolvent_energy hb u)
  refine Eq.trans (show D*E*(E*q-D*r) = D*E*(E*q-D*r)-D*D*(E*r-(x+b*y))
    by rw [z, imul_zero]; exact (iadd_zero _).symm) ?_
  exact cert (env [a, b, D, E, q, r, x, y])
    (var 2*var 3*(var 3*var 4-var 2*var 5)-var 2*var 2*(var 3*var 5-(var 6+var 1*var 7)))
    (var 3*var 3*(var 2*var 4)+var 2*var 2*(var 6+var 0*var 7)-2*(var 3*var 2*(var 2*var 5))+
      var 2*var 2*(var 1-var 0)*var 7) (by decide +kernel)

theorem resistance_decreases (s : Sym d S) (p : PSD d S)
    (ha : Solves d (resolvent a S) A D) (hb : Solves d (resolvent b S) B E)
    (hd : 0 < D) (he : 0 < E) (hl : 0 ≤ a) (hab : a ≤ b) (u : Vec) :
    D*quad d B u ≤ E*quad d A u := by
  apply ile_of_sub_nonneg
  apply int_nonneg_of_mul_pos_left (mp hd he)
  rw [resistance_squares s ha hb]
  exact an (shifted_nonneg p hl _) (mn (mn (isq_nonneg_af _) (diff hab)) (p _))

theorem node_comparison (hw : Weights N w)
    (ha : Solves d (resolvent a (covOp N w U)) A D) (hb : Solves d (resolvent b (covOp N w U)) B E)
    (hd : 0 < D) (he : 0 < E) (hl : 0 < a) (hab : a < b) {i : Nat} (hi : i < N) :
    E*leverage d a A w U i ≤ D*leverage d b B w U i ∧
    (0 < w i → Nonzero d (U i) → E*leverage d a A w U i < D*leverage d b B w U i) := by
  have s : Sym d (covOp N w U) := fun _ _ _ _ => matT_covOp_eq ..
  have g := leverage_comparison s (quad_covOp_nonneg _ _ _ _ hw) ha hb hd he hl hab (U i)
  have alg (D b w y : Int) : D*(b*w*y) = w*(b*D*y) := by
    exact cert (env [D, b, w, y])
      (var 0*(var 1*var 2*var 3))
      (var 2*(var 1*var 0*var 3)) (by decide +kernel)
  unfold leverage
  rw [alg E, alg D]
  constructor
  · apply ile_of_sub_nonneg
    rw [← imul_sub]
    exact mn (hw i hi) (diff g.1)
  · intro wi ui
    apply ltGap
    rw [← imul_sub]
    exact mp wi (gap (g.2 ui))

theorem effective_increases (hw : Weights N w)
    (ha : Solves d (resolvent a (covOp N w U)) A D) (hb : Solves d (resolvent b (covOp N w U)) B E)
    (hd : 0 < D) (he : 0 < E) (hl : 0 < a) (hab : a < b)
    (live : ∃ i, i < N ∧ 0 < w i ∧ Nonzero d (U i)) :
    E * effective d D A < D * effective d E B := by
  apply ltGap
  rw [← foster hb, ← foster ha, ← finSum_scale, ← finSum_scale, ← finSum_sub]
  rcases live with ⟨i, hi, wi, ui⟩
  have g := fun j hj => node_comparison hw ha hb hd he hl hab (i := j) hj
  exact sum_positive (fun j hj => diff (g j hj).1) hi (gap ((g i hi).2 wi ui))

theorem node_comparison_strict (s : Sym d S) (p : PSD d S)
    (ha : SolvesPos d (resolvent a S) A D) (hb : SolvesPos d (resolvent b S) B E)
    (hl : 0 < a) (hab : a < b) {i : Nat} (wi : 0 < w i) (ui : Nonzero d (U i)) :
    E*leverage d a A w U i < D*leverage d b B w U i := by
  have g := (leverage_comparison s p ha.2 hb.2 ha.1 hb.1 hl hab (U i)).2 ui
  have alg (c t v y : Int) : c*(t*v*y) = v*(t*c*y) := by
    rw [← imul_assoc, ← imul_assoc v, ← imul_assoc c t, imul_comm (c*t) v, imul_comm c t]
  unfold leverage
  rw [alg E, alg D]
  apply ltGap
  rw [← imul_sub]
  exact mp wi (gap g)

theorem effective_increases_weak (hw : Weights N w)
    (ha : SolvesPos d (resolvent a (covOp N w U)) A D)
    (hb : SolvesPos d (resolvent b (covOp N w U)) B E) (hl : 0 < a) (hab : a < b) :
    E * effective d D A ≤ D * effective d E B := by
  apply ile_of_sub_nonneg
  rw [← foster hb.2, ← foster ha.2, ← finSum_scale, ← finSum_scale, ← finSum_sub]
  exact finSum_nonneg _ _ (fun _ hi => diff (node_comparison hw ha.2 hb.2 ha.1 hb.1 hl hab hi).1)

theorem effective_increases_strict (hw : Weights N w)
    (ha : SolvesPos d (resolvent a (covOp N w U)) A D)
    (hb : SolvesPos d (resolvent b (covOp N w U)) B E) (hl : 0 < a) (hab : a < b)
    (live : ∃ i, i < N ∧ 0 < w i ∧ Nonzero d (U i)) :
    E * effective d D A < D * effective d E B :=
  effective_increases hw ha.2 hb.2 ha.1 hb.1 hl hab live
end Comparison

def sq (a : Int) := a*a
def pairEnergy (n : Nat) (K : Mat) (x : Vec) :=
  finSum n (fun i => finSum n (fun j => K i j * sq (x i - x j)))
def crossSum (n : Nat) (K : Mat) (x : Vec) :=
  finSum n (fun i => finSum n (fun j => K i j * (x i*x j)))
def offDiagonal (n : Nat) (K : Mat) (x : Vec) :=
  finSum n (fun i => finSum n (fun j => if Nat.beq j i then 0 else K i j * (x i*x j)))

theorem pair_nonneg {n : Nat} {K : Mat} (h : ∀ i, i < n → ∀ j, j < n → 0 ≤ K i j)
    (x : Vec) : 0 ≤ pairEnergy n K x :=
  finSum_nonneg _ _ (fun i hi => finSum_nonneg _ _ (fun j hj => mn (h i hi j hj) (isq_nonneg_af _)))

theorem pair_expansion {n : Nat} {K : Mat} (s : Sym n K) (x : Vec) :
    pairEnergy n K x =
    2*(finSum n (fun i => finSum n (K i)*sq (x i)) - crossSum n K x) := by
  let f := fun i j => K i j * sq (x i) - K i j * (x i*x j)
  have row (i : Nat) : finSum n (f i) =
      finSum n (K i)*sq (x i) - finSum n (fun j => K i j * (x i*x j)) := by
    unfold f
    rw [finSum_sub, finSum_scale_right]
  have e : pairEnergy n K x = finSum n (fun i => finSum n (f i) + finSum n (fun j => f j i)) := by
    apply finSum_ext
    intro i hi
    rw [← finSum_add]
    apply finSum_ext
    intro j hj
    have h : K j i = K i j := s i hi j hj
    unfold f
    rw [h]
    let a := x i
    let b := x j
    let k := K i j
    exact cert (env [k, a, b])
      (var 0*((var 1-var 2)*(var 1-var 2)))
      ((var 0*(var 1*var 1)-var 0*(var 1*var 2))+(var 0*(var 2*var 2)-var 0*(var 2*var 1))) (by decide +kernel)
  rw [e, finSum_add, finSum_swap n n (fun i j => f j i), ← itwo_mul]
  apply congrArg (2 * ·)
  unfold crossSum
  rw [← finSum_sub]
  exact finSum_ext _ _ _ (fun i _ => row i)

theorem diagonal_split (n : Nat) (K : Mat) (x : Vec) :
    crossSum n K x = finSum n (fun i => K i i * sq (x i)) + offDiagonal n K x := by
  unfold offDiagonal
  rw [← finSum_add]
  apply finSum_ext
  intro i hi
  have e := finSum_delta n i hi (K i i * sq (x i))
  refine Eq.trans ?_ (congrArg (· + finSum n (fun j => if Nat.beq j i then 0 else K i j*(x i*x j))) e)
  rw [← finSum_add]
  apply finSum_ext
  intro j _
  cases h : Nat.beq j i with
  | false => exact (izero_add _).symm
  | true => rw [nat_beq_true_eq_af h]; exact (iadd_zero _).symm

def bond (d : Nat) (l : Int) (R : Mat) (w : Vec) (U : Mat) : Mat :=
  fun i j => (l*w i)*(l*w j)*sq (dot d (U i) (matVec d R (U j)))
def ground (d : Nat) (l : Int) (R : Mat) (w : Vec) (U : Mat) : Vec :=
  fun i => l*w i * normSq d (matVec d R (U i))
def bondForm (n : Nat) (D : Int) (L : Vec) (K : Mat) (x : Vec) :=
  2*(finSum n (fun i => sq (x i)*(D*L i - sq (L i))) - offDiagonal n K x)

section Bonds
variable {d N : Nat} {R U : Mat} {w : Vec} {D l : Int}
theorem bond_symmetric (s : Sym d R) (w : Vec) (U : Mat) (N : Nat) (l : Int) :
    Sym N (bond d l R w U) := by
  intro i _ j _
  unfold matT bond
  rw [symmetric_pair s (U j), imul_comm (l*w j)]

theorem bond_diagonal (d : Nat) (l : Int) (R : Mat) (w : Vec) (U : Mat) (i : Nat) :
    bond d l R w U i i = sq (leverage d l R w U i) := imul_four_swap ..

theorem ridge_defect (h : Solves d (resolvent l (covOp N w U)) R D)
    (s : Sym d R) (i : Nat) :
    D*leverage d l R w U i - finSum N (bond d l R w U i) = ground d l R w U i := by
  have e : finSum N (bond d l R w U i) =
      l*w i*(l*quad d (covOp N w U) (matVec d R (U i))) := by
    rw [covariance_energy, ← finSum_scale, ← finSum_scale]
    apply finSum_ext
    intro j _
    unfold bond sq
    rw [symmetric_pair s (U i), imul_assoc, imul_assoc l (w j)]
  rw [e]
  unfold leverage ground
  rw [← imul_assoc, imul_comm D, imul_assoc, resolvent_energy h, imul_add,
      isub_eq, iadd_assoc, iadd_neg_right, iadd_zero]

theorem ground_nonnegative (hw : Weights N w) (hl : 0 ≤ l) {i : Nat} (hi : i < N)
    (d : Nat) (R U : Mat) : 0 ≤ ground d l R w U i := mn (mn hl (hw i hi)) (normSq_nonneg ..)

def groundTerm (d : Nat) (l : Int) (R : Mat) (w : Vec) (U : Mat) (x : Vec) : Vec :=
  fun i => ground d l R w U i * sq (x i)

theorem ground_positive (h : SolvesPos d (resolvent l (covOp N w U)) R D)
    (hl : 0 < l) {i : Nat} {x : Vec} (wi : 0 < w i) (ui : Nonzero d (U i)) (xi : x i ≠ 0) :
    0 < groundTerm d l R w U x i :=
  mp (mp (mp hl wi) (solve_norm_positive h.2 h.1 ui)) (sqp xi)

theorem grounded_decomposition (h : Solves d (resolvent l (covOp N w U)) R D)
    (s : Sym d R) (x : Vec) :
    bondForm N D (leverage d l R w U) (bond d l R w U) x =
    pairEnergy N (bond d l R w U) x + 2*finSum N (fun i => ground d l R w U i * sq (x i)) := by
  let K := bond d l R w U
  let L := leverage d l R w U
  let G := ground d l R w U
  let a := finSum N (fun i => finSum N (K i)*sq (x i))
  let b := finSum N (fun i => K i i * sq (x i))
  let c := finSum N (fun i => G i * sq (x i))
  let z := offDiagonal N K x
  have e : finSum N (fun i => sq (x i)*(D*L i - sq (L i))) = a-b+c := by
    unfold a b c
    rw [← finSum_sub, ← finSum_add]
    apply finSum_ext
    intro i _
    have g : G i = D*L i - finSum N (K i) := (ridge_defect h s i).symm
    have k : K i i = sq (L i) := bond_diagonal ..
    rw [g,k]
    let u := sq (x i)
    let v := D*L i
    let r := sq (L i)
    let t := finSum N (K i)
    exact cert (env [u, v, r, t])
      (var 0*(var 1-var 2))
      (var 3*var 0-var 2*var 0+(var 1-var 3)*var 0) (by decide +kernel)
  unfold bondForm
  rw [pair_expansion (bond_symmetric s w U N l), diagonal_split, e]
  exact cert (env [a, b, c, z])
    (2*(var 0-var 1+var 2-var 3))
    (2*(var 0-(var 1+var 3))+2*var 2) (by decide +kernel)

theorem grounded_psd (h : Solves d (resolvent l (covOp N w U)) R D)
    (s : Sym d R) (hw : Weights N w) (hl : 0 ≤ l) (x : Vec) :
    0 ≤ bondForm N D (leverage d l R w U) (bond d l R w U) x := by
  rw [grounded_decomposition h s]
  exact an (pair_nonneg (fun i hi j hj =>
    mn (mn (mn hl (hw i hi)) (mn hl (hw j hj))) (isq_nonneg_af _)) _)
    (mn (by decide : (0:Int) ≤ 2) (finSum_nonneg _ _
      (fun i hi => mn (ground_nonnegative hw hl hi d R U) (isq_nonneg_af _))))
end Bonds

/- Importance sampling. Common multiples avoid rational division even
   when some of the leverage scores vanish. -/
def productWeights (p : Vec) : Mat := fun i j => p i*p j
def varianceGap (n : Nat) (p q L : Vec) (M : Int) :=
  2*M*finSum n p * finSum n (fun i => q i*sq (L i)) - 2*M*M*sq (finSum n L)
def uniformGap (n : Nat) (L : Vec) :=
  2*Int.ofNat n * finSum n (fun i => sq (L i)) - 2*sq (finSum n L)

def lagrangeGap (n : Nat) (p a b : Vec) :=
  2*finSum n (fun i => p i * sq (a i)) * finSum n (fun i => p i * sq (b i)) -
  2*sq (finSum n (fun i => p i*a i*b i))

theorem weighted_lagrange (n : Nat) (p a b : Vec) :
    lagrangeGap n p a b =
      finSum n (fun i => finSum n (fun j => p i*p j*sq (a i*b j - a j*b i))) := by
  let f := fun i => p i * sq (a i)
  let g := fun i => p i * sq (b i)
  let h := fun i => p i*a i*b i
  have row (i : Nat) :
      finSum n (fun j => p i*p j*sq (a i*b j - a j*b i)) =
      f i*finSum n g + g i*finSum n f - 2*(h i*finSum n h) := by
    rw [← finSum_scale n (f i), ← finSum_scale n (g i), ← finSum_scale n (h i),
      ← finSum_scale n 2, ← finSum_add, ← finSum_sub]
    apply finSum_ext
    intro j _
    let u := p i
    let v := p j
    let x := a i
    let y := b i
    let z := a j
    let w := b j
    exact cert (env [u, v, x, y, z, w])
      (var 0*var 1*((var 2*var 5-var 4*var 3)*(var 2*var 5-var 4*var 3)))
      (var 0*(var 2*var 2)*(var 1*(var 5*var 5))+var 0*(var 3*var 3)*(var 1*(var 4*var 4))-
        2*(var 0*var 2*var 3*(var 1*var 4*var 5))) (by decide +kernel)
  refine Eq.trans ?_ (finSum_ext n _ _ (fun i _ => row i)).symm
  rw [finSum_sub, finSum_add, finSum_scale, finSum_scale_right, finSum_scale_right,
    finSum_scale_right, imul_comm (finSum n g), ← itwo_mul, ← imul_assoc 2]
  rfl

theorem weighted_cauchy {n : Nat} {p : Vec} (hp : Weights n p) (a b : Vec) :
    0 ≤ lagrangeGap n p a b := by
  rw [weighted_lagrange]
  exact finSum_nonneg _ _ (fun i hi => finSum_nonneg _ _
    (fun j hj => mn (mn (hp i hi) (hp j hj)) (isq_nonneg_af _)))

theorem weighted_variance (n : Nat) (p x : Vec) :
    pairEnergy n (productWeights p) x =
      2*finSum n p * finSum n (fun i => p i*sq (x i)) - 2*sq (finSum n (fun i => p i*x i)) := by
  have s : Sym n (productWeights p) := fun _ _ _ _ => imul_comm ..
  have c : crossSum n (productWeights p) x = sq (finSum n (fun i => p i*x i)) := by
    unfold sq
    rw [← finSum_scale_right]
    apply finSum_ext
    intro i _
    rw [← finSum_scale]
    exact finSum_ext _ _ _ (fun _ _ => imul_four_swap ..)
  rw [pair_expansion s, c, imul_sub, imul_assoc 2]
  apply congrArg (fun t => 2*t - 2*sq (finSum n (fun i => p i*x i)))
  rw [← finSum_scale]
  apply finSum_ext
  intro i _
  unfold productWeights
  rw [finSum_scale, imul_comm (p i), imul_assoc]

theorem importance_identity {n : Nat} {p q : Vec} {M : Int}
    (h : ∀ i, i < n → p i*q i = M) (L : Vec) :
    varianceGap n p q L M = pairEnergy n (productWeights p) (fun i => L i*q i) := by
  have e : finSum n (fun i => p i*sq (L i*q i)) = M*finSum n (fun i => q i*sq (L i)) := by
    rw [← finSum_scale]
    apply finSum_ext
    intro i hi
    rw [← h i hi]
    let a := p i
    let b := q i
    let c := L i
    exact cert (env [a, b, c])
      (var 0*((var 2*var 1)*(var 2*var 1)))
      (var 0*var 1*(var 1*(var 2*var 2))) (by decide +kernel)
  have f : finSum n (fun i => p i*(L i*q i)) = M*finSum n L := by
    rw [← finSum_scale]
    apply finSum_ext
    intro i hi
    rw [← h i hi, imul_comm (L i), imul_assoc]
  rw [weighted_variance, e, f]
  let a := finSum n p
  let b := finSum n (fun i => q i*sq (L i))
  let c := finSum n L
  exact cert (env [M, a, b, c])
    (2*var 0*var 1*var 2-2*var 0*var 0*(var 3*var 3))
    (2*var 1*(var 0*var 2)-2*((var 0*var 3)*(var 0*var 3))) (by decide +kernel)

theorem importance_optimal {n : Nat} {p q : Vec} {M : Int}
    (hp : ∀ i, i < n → 0 < p i) (h : ∀ i, i < n → p i*q i = M) (L : Vec) :
    0 ≤ varianceGap n p q L M := by
  rw [importance_identity h]
  exact pair_nonneg (fun i hi j hj => nn (mp (hp i hi) (hp j hj))) _

theorem importance_zero {n : Nat} {p q : Vec} {M : Int}
    (h : ∀ i, i < n → p i*q i = M) : varianceGap n p q p M = 0 := by
  rw [importance_identity h]
  refine Eq.trans ?_ (finSum_zero n)
  apply finSum_ext
  intro i hi
  refine Eq.trans ?_ (finSum_zero n)
  apply finSum_ext
  intro j hj
  unfold sq
  dsimp only
  rw [h i hi, h j hj, isub_self, imul_zero, imul_zero]

private theorem product_energy_zero {n : Nat} {p : Vec} (hp : ∀ i, i < n → 0 < p i) (a : Vec) :
    pairEnergy n (productWeights p) a = 0 ↔ ∀ i, i < n → ∀ j, j < n → a i = a j := by
  constructor
  · intro z i hi j hj
    cases decEq (a i) (a j) with
    | isTrue e => exact e
    | isFalse ne =>
      have g (k : Nat) (hk : k < n) (t : Nat) (ht : t < n) :
          0 ≤ productWeights p k t * sq (a k - a t) :=
        mn (nn (mp (hp k hk) (hp t ht))) (isq_nonneg_af _)
      have u := mp (mp (hp i hi) (hp j hj)) (sqp (fun e => ne (isub_eq_zero_iff.mp e)))
      exact False.elim (nz (sum_positive (fun k hk => finSum_nonneg _ _ (g k hk)) hi
        (sum_positive (g i hi) hj u)) z)
  · intro h
    refine Eq.trans ?_ (finSum_zero n)
    apply finSum_ext
    intro i hi
    refine Eq.trans ?_ (finSum_zero n)
    apply finSum_ext
    intro j hj
    unfold sq
    rw [h i hi j hj, isub_self, imul_zero, imul_zero]

theorem weighted_cauchy_eq_iff {n : Nat} {p : Vec} (hp : ∀ i, i < n → 0 < p i) (a : Vec) :
    finSum n p * finSum n (fun i => p i * sq (a i)) - sq (finSum n (fun i => p i * a i)) = 0 ↔
      ∀ i, i < n → ∀ j, j < n → a i = a j := by
  have e := weighted_variance n p a
  rw [imul_assoc, ← imul_sub] at e
  constructor
  · intro z
    apply (product_energy_zero hp a).mp
    rw [e, z, imul_zero]
  · intro h
    apply cancel_mul (by decide : (2:Int) ≠ 0)
    rw [← e, (product_energy_zero hp a).mpr h, imul_zero]

/- qᵢ = M/pᵢ clears every ratio. The common multiple must be nonzero
   so equality of the cleared ratios recovers proportionality. -/
theorem importance_unique {n : Nat} {p q L : Vec} {M : Int}
    (hp : ∀ i, i < n → 0 < p i) (hm : 0 < M)
    (h : ∀ i, i < n → p i*q i = M) :
    varianceGap n p q L M = 0 ↔ ∀ i, i < n → p i * finSum n L = finSum n p * L i := by
  have e := product_energy_zero hp (fun i => L i*q i)
  rw [importance_identity h]
  constructor
  · intro z i hi
    have g := e.mp z
    apply cancel_mul (nz hm)
    rw [imul_comm M (p i * _), imul_assoc, ← finSum_scale_right,
        imul_comm M (finSum n p * _), imul_assoc (finSum n p), ← finSum_scale_right,
        ← finSum_scale]
    apply finSum_ext
    intro j hj
    have f (k : Nat) (hk : k < n) : L k*M = p k*(L k*q k) := by
      rw [← h k hk, ← imul_assoc, imul_comm (L k), imul_assoc]
    rw [f j hj, f i hi, g j hj i hi, ← imul_assoc, imul_comm (p i), imul_assoc]
  · intro prop
    apply e.mpr
    intro i hi j hj
    have g (k : Nat) (hk : k < n) : finSum n p * (L k*q k) = M * finSum n L := by
      rw [← imul_assoc, ← prop k hk, imul_comm (p k), imul_assoc, h k hk, imul_comm]
    exact cancel_mul (nz (sum_positive (fun k hk => nn (hp k hk)) hi (hp i hi)))
      ((g i hi).trans (g j hj).symm)

theorem uniform_identity (n : Nat) (L : Vec) :
    uniformGap n L = finSum n (fun i => finSum n (fun j => sq (L i-L j))) := by
  have one (x : Vec) : finSum n (fun i => 1*x i) = finSum n x :=
    finSum_ext _ _ _ (fun _ _ => ione_mul _)
  have h := weighted_variance n (fun _ => 1) L
  rw [sum_const, imul_one, one (fun i => sq (L i)), one L] at h
  refine Eq.trans h.symm ?_
  exact finSum_ext _ _ _ (fun i _ => one (fun j => sq (L i - L j)))

theorem uniform_nonnegative (n : Nat) (L : Vec) : 0 ≤ uniformGap n L := by
  rw [uniform_identity]
  exact finSum_nonneg _ _ (fun _ _ => finSum_nonneg _ _ (fun _ _ => isq_nonneg_af _))

theorem uniform_strict {n i j : Nat} {L : Vec} (hi : i < n) (hj : j < n)
    (ne : L i ≠ L j) : 0 < uniformGap n L := by
  rw [uniform_identity]
  apply sum_positive (fun _ _ => finSum_nonneg _ _ (fun _ _ => isq_nonneg_af _)) hi
  exact sum_positive (fun _ _ => isq_nonneg_af _) hj (sqp (fun e => ne (isub_eq_zero_iff.mp e)))

theorem uniform_zero {n : Nat} {L : Vec} (h : ∀ i, i < n → ∀ j, j < n → L i = L j) :
    uniformGap n L = 0 := by
  rw [uniform_identity]
  refine Eq.trans ?_ (finSum_zero n)
  apply finSum_ext
  intro i hi
  refine Eq.trans ?_ (finSum_zero n)
  exact finSum_ext _ _ _ (fun j hj => by unfold sq; rw [h i hi j hj, isub_self, imul_zero])

theorem spike_identity (n : Nat) (M : Int) (L : Vec) :
    Int.ofNat n*M-finSum n L = finSum n (fun i => M-L i) := by rw [finSum_sub, sum_const]

theorem spike_bound {n : Nat} {M : Int} {L : Vec} (h : ∀ i, i < n → L i ≤ M) :
    0 ≤ Int.ofNat n*M-finSum n L ∧
    ((∃ j, j < n ∧ L j < M) → 0 < Int.ofNat n*M-finSum n L) := by
  rw [spike_identity]
  have p := fun i hi => diff (h i hi)
  constructor
  · exact finSum_nonneg _ _ p
  · intro e
    rcases e with ⟨j,hj,g⟩
    exact sum_positive p hj (gap g)

/- Quaternion motion on the rational three-sphere. -/
set_option genInjectivity false in
structure Quat where
  w : Int
  x : Int
  y : Int
  z : Int

def qOne : Quat := ⟨1,0,0,0⟩
def qNormSq (q : Quat) := sq q.w + sq q.x + sq q.y + sq q.z
def qMul (p q : Quat) : Quat :=
  ⟨p.w*q.w-p.x*q.x-p.y*q.y-p.z*q.z,
   p.w*q.x+p.x*q.w+p.y*q.z-p.z*q.y,
   p.w*q.y-p.x*q.z+p.y*q.w+p.z*q.x,
   p.w*q.z+p.x*q.y-p.y*q.x+p.z*q.w⟩

theorem four_squares (p q : Quat) : qNormSq (qMul p q) = qNormSq p * qNormSq q := by
  rcases p with ⟨a,b,c,d⟩
  rcases q with ⟨e,f,g,h⟩
  exact cert (env [a, b, c, d, e, f, g, h])
    ((var 0*var 4-var 1*var 5-var 2*var 6-var 3*var 7)*(var 0*var 4-var 1*var 5-var 2*var 6-var 3*var 7)+
      (var 0*var 5+var 1*var 4+var 2*var 7-var 3*var 6)*(var 0*var 5+var 1*var 4+var 2*var 7-var 3*var 6)+
      (var 0*var 6-var 1*var 7+var 2*var 4+var 3*var 5)*(var 0*var 6-var 1*var 7+var 2*var 4+var 3*var 5)+
      (var 0*var 7+var 1*var 6-var 2*var 5+var 3*var 4)*(var 0*var 7+var 1*var 6-var 2*var 5+var 3*var 4))
    ((var 0*var 0+var 1*var 1+var 2*var 2+var 3*var 3)*(var 4*var 4+var 5*var 5+var 6*var 6+
      var 7*var 7)) (by decide +kernel)

theorem quaternion_right_one (q : Quat) : qMul q qOne = q := by
  rcases q with ⟨a,b,c,d⟩
  change Quat.mk (a*1-b*0-c*0-d*0) (a*0+b*1+c*0-d*0)
    (a*0-b*0+c*1+d*0) (a*0+b*0-c*0+d*1) = _
  rw [imul_zero, imul_zero, imul_zero, imul_zero, imul_one, imul_one, imul_one, imul_one,
    isub_self, izero_add, izero_add, izero_add, iadd_zero, iadd_zero]
  repeat rw [isub_eq, show -(0:Int) = 0 from rfl, iadd_zero]
  rw [izero_add]

def cayleyNum (h x y z : Int) : Quat :=
  ⟨h*h-(x*x+y*y+z*z), 2*h*x, 2*h*y, 2*h*z⟩
def cayleyDen (h x y z : Int) := h*h+(x*x+y*y+z*z)

theorem cayley_sphere (h x y z : Int) : qNormSq (cayleyNum h x y z) = sq (cayleyDen h x y z) := by
  exact cert (env [h, x, y, z])
    ((var 0*var 0-(var 1*var 1+var 2*var 2+var 3*var 3))*(var 0*var 0-(var 1*var 1+var 2*var 2+var 3*var 3))+
      (2*var 0*var 1)*(2*var 0*var 1)+(2*var 0*var 2)*(2*var 0*var 2)+(2*var 0*var 3)*(2*var 0*var 3))
    ((var 0*var 0+(var 1*var 1+var 2*var 2+var 3*var 3))*(var 0*var 0+(var 1*var 1+var 2*var 2+
      var 3*var 3))) (by decide +kernel)

theorem cayley_positive {h : Int} (hh : h ≠ 0) (x y z : Int) : 0 < cayleyDen h x y z :=
  ap (sqp hh) (an (an (isq_nonneg_af x) (isq_nonneg_af y)) (isq_nonneg_af z))

theorem cayley_stationary (h : Int) : cayleyNum h 0 0 0 = ⟨h*h,0,0,0⟩ := by
  unfold cayleyNum
  rw [imul_zero (2*h)]
  exact congrArg (fun t => Quat.mk t 0 0 0) (iadd_zero (h*h))

theorem cayley_conservation (q : Quat) (h x y z : Int) :
    qNormSq (qMul q (cayleyNum h x y z)) = qNormSq q * sq (cayleyDen h x y z) := by
  rw [four_squares, cayley_sphere]

/- Column vectors represent quaternions in scalar-first order. -/
private def skewGrid {α : Type} [OfNat α 0] [Sub α] (x y z : α) : Grid α
  | 0, 1 => 0-x
  | 0, 2 => 0-y
  | 0, 3 => 0-z
  | 1, 0 => x
  | 1, 2 => z
  | 1, 3 => 0-y
  | 2, 0 => y
  | 2, 1 => 0-z
  | 2, 3 => x
  | 3, 0 => z
  | 3, 1 => y
  | 3, 2 => 0-x
  | _, _ => 0

def cayleySkew (x y z : Int) : Mat := skewGrid x y z

def cayleyMatNum (h x y z : Int) : Mat :=
  let B := matAdd (scalar h) (cayleySkew x y z)
  matMul 4 B B

def quatVec (q : Quat) : Vec := env [q.w,q.x,q.y,q.z]

theorem cayley_skew_antisym (x y z : Int) : ∀ i, i < 4 → ∀ j, j < 4 →
    cayleySkew x y z i j = -cayleySkew x y z j i := by
  have a (v : Int) : 0-v = -v := izero_add _
  have b (v : Int) : v = -(0-v) := by rw [a, ineg_neg]
  exact on4 (on4 rfl (a x) (a y) (a z)) (on4 (b x) rfl (b z) (a y))
    (on4 (b y) (a z) rfl (b x)) (on4 (b z) (b y) (a x) rfl)

private def skewX := skewGrid (var 1) (var 2) (var 3)
private def plusX : Grid PExpr := fun i j => var 0 * ident i j + skewX i j

theorem cayley_matrix_factor (h x y z : Int) :
    Solves 4 (matSub (scalar h) (cayleySkew x y z)) (matAdd (scalar h) (cayleySkew x y z))
      (cayleyDen h x y z) := by
  let minusX : Grid PExpr := fun i j => var 0 * ident i j - skewX i j
  let den := var 0*var 0+(var 1*var 1+var 2*var 2+var 3*var 3)
  let e := fun i j => cert (env [h,x,y,z]) (mm 4 minusX plusX i j) (den * ident i j)
  refine on4 (on4 (e 0 0 ?_) (e 0 1 ?_) (e 0 2 ?_) (e 0 3 ?_))
    (on4 (e 1 0 ?_) (e 1 1 ?_) (e 1 2 ?_) (e 1 3 ?_))
    (on4 (e 2 0 ?_) (e 2 1 ?_) (e 2 2 ?_) (e 2 3 ?_))
    (on4 (e 3 0 ?_) (e 3 1 ?_) (e 3 2 ?_) (e 3 3 ?_))
  all_goals decide +kernel

theorem cayley_matrix_factor_right (h x y z : Int) :
    Solves 4 (matAdd (scalar h) (cayleySkew x y z)) (matSub (scalar h) (cayleySkew x y z))
      (cayleyDen h x y z) := by
  let K := cayleySkew x y z
  have c : Comm 4 K (matSub (scalar h) K) := commDiff h (fun _ _ _ _ => rfl)
  exact flipSolution (commAdd (commScale h (commI 4 _)) (fun i hi j hj => (c i hi j hj).symm))
    (cayley_matrix_factor h x y z)

private theorem square_factor {A B : Mat} {D : Int} (e : Solves 4 A B D) :
    Solves 4 (matMul 4 A A) (matMul 4 B B) (sq D) := by
  intro i hi j hj
  have eq : EqM 4 4 (matMul 4 A (matMul 4 B B)) (matScale D B) := by
    intro k hk t _
    rw [← mul_assoc, leftEq e B hk t]
    unfold scalar
    rw [scaleL, leftI _ hk]
    rfl
  rw [mul_assoc, rightEq eq A i hj, scaleR, e i hi j hj]
  exact (imul_assoc ..).symm

private theorem cayley_transpose (h x y z : Int) :
    let A := matSub (scalar h) (cayleySkew x y z)
    EqM 4 4 (matT (cayleyMatNum h x y z)) (matMul 4 A A) := by
  have e : EqM 4 4 (matT (matAdd (scalar h) (cayleySkew x y z)))
      (matSub (scalar h) (cayleySkew x y z)) := by
    intro i hi j hj
    unfold matT matAdd matSub scalar matScale
    rw [eye_sym, cayley_skew_antisym x y z j hj i hi, isub_eq]
  intro A i hi j hj
  unfold matT cayleyMatNum
  rw [transpose_mul, leftEq e _ hi j, rightEq e _ i hj]

theorem cayley_matrix_orthogonal (h x y z : Int) :
    EqM 4 4 (matMul 4 (matT (cayleyMatNum h x y z)) (cayleyMatNum h x y z))
      (scalar (sq (cayleyDen h x y z))) :=
  fun i hi j hj => (leftEq (cayley_transpose h x y z) _ hi j).trans
    (square_factor (cayley_matrix_factor h x y z) i hi j hj)

theorem cayley_matrix_orthogonal_right (h x y z : Int) :
    EqM 4 4 (matMul 4 (cayleyMatNum h x y z) (matT (cayleyMatNum h x y z)))
      (scalar (sq (cayleyDen h x y z))) :=
  fun i hi j hj => (rightEq (cayley_transpose h x y z) _ i hj).trans
    (square_factor (cayley_matrix_factor_right h x y z) i hi j hj)

theorem cayley_matrix_equiv_quat (q : Quat) (h x y z : Int) : ∀ i, i < 4 →
    matVec 4 (cayleyMatNum h x y z) (quatVec q) i = quatVec (qMul q (cayleyNum h x y z)) i := by
  let w' := var 0*var 0-(var 1*var 1+var 2*var 2+var 3*var 3)
  let x' := 2*var 0*var 1
  let y' := 2*var 0*var 2
  let z' := 2*var 0*var 3
  let col : Grid PExpr := fun i _ => var (4+i)
  let e := fun i => cert (env [h,x,y,z,q.w,q.x,q.y,q.z]) (mm 4 (mm 4 plusX plusX) col i 0)
  refine on4 (e 0 (var 4*w'-var 5*x'-var 6*y'-var 7*z') ?_)
    (e 1 (var 4*x'+var 5*w'+var 6*z'-var 7*y') ?_)
    (e 2 (var 4*y'-var 5*z'+var 6*w'+var 7*x') ?_)
    (e 3 (var 4*z'+var 5*y'-var 6*x'+var 7*w') ?_)
  all_goals decide +kernel

/- Schmitt gating. Biological motivation comes from Pimentel et al.,
   Nature (2016), and Raccuglia et al., Current Biology (2019).
   The run consumes samples 0 through n-1, including the first transition. -/
def schmittStep (lo hi : Int) (active : Bool) (s : Int) : Bool :=
  if active then decide (lo < s) else decide (hi ≤ s)
def singleGateStep (t s : Int) := decide (t ≤ s)
def tailSig (s : Vec) : Vec := fun i => s (i+1)
def flipCost (a b : Bool) : Nat := if a == b then 0 else 1
def schmittRun (lo hi : Int) : Nat → Bool → Vec → Bool
  | 0, a, _ => a
  | n+1, a, s => schmittRun lo hi n (schmittStep lo hi a (s 0)) (tailSig s)
def schmittFlips (lo hi : Int) : Nat → Bool → Vec → Nat
  | 0, _, _ => 0
  | n+1, a, s =>
    let b := schmittStep lo hi a (s 0)
    flipCost a b + schmittFlips lo hi n b (tailSig s)
def schmittActives (lo hi : Int) : Nat → Bool → Vec → Nat
  | 0, _, _ => 0
  | n+1, a, s =>
    let b := schmittStep lo hi a (s 0)
    (if b then 1 else 0) + schmittActives lo hi n b (tailSig s)
def singleGateFlips (t : Int) : Nat → Bool → Vec → Nat
  | 0, _, _ => 0
  | n+1, a, s =>
    let b := singleGateStep t (s 0)
    flipCost a b + singleGateFlips t n b (tailSig s)

private theorem noReverse {a b : Int} (h : a < b) : ¬ b ≤ a := by
  intro g
  have p := gap (show a < a from ile_trans_af h g)
  exact nz p (isub_self a)

private theorem totalInt (a b : Int) : a < b ∨ b ≤ a := by
  cases h : a-b with
  | ofNat n =>
    exact Or.inr (ile_of_sub_nonneg (by rw [h]; exact (izdiff_le_iff_nonneg ..).mpr ⟨n,(izero_add _).symm⟩))
  | negSucc n =>
    apply Or.inl
    apply ltGap
    have e : b-a = -(a-b) := by
      rw [isub_eq, isub_eq, ineg_add, ineg_neg, iadd_comm]
    rw [e,h]
    change (1:Int) ≤ Int.ofNat (n+1)
    exact toNatLE (Nat.zero_lt_succ _)

section Gates
variable {lo hi t a b δ : Int} {s : Vec} {n : Nat}

theorem clean_lock (h : ∀ i, i < n → s i < hi) :
    schmittRun lo hi n false s = false ∧ schmittFlips lo hi n false s = 0 := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have e : schmittStep lo hi false (s 0) = false := decide_eq_false (noReverse (h 0 (Nat.zero_lt_succ _)))
    have g := ih (s := tailSig s) (fun i hi => h _ (Nat.succ_lt_succ hi))
    rw [schmittRun, schmittFlips, e]
    exact ⟨g.1, (Nat.zero_add _).trans g.2⟩

theorem active_latch (h : ∀ i, i < n → lo < s i) :
    schmittRun lo hi n true s = true ∧ schmittFlips lo hi n true s = 0 := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have e : schmittStep lo hi true (s 0) = true := decide_eq_true (h 0 (Nat.zero_lt_succ _))
    have g := ih (s := tailSig s) (fun i hi => h _ (Nat.succ_lt_succ hi))
    rw [schmittRun, schmittFlips, e]
    exact ⟨g.1, (Nat.zero_add _).trans g.2⟩

/-- Two signed inequalities express the absolute change bound. -/
def Slew (s : Vec) (δ : Int) := ∀ i, s i ≤ s (i+1)+δ ∧ s (i+1) ≤ s i+δ

theorem travel_bound (h : Slew s δ) (n : Nat) :
    s 0 ≤ s n + Int.ofNat n*δ ∧ s n ≤ s 0 + Int.ofNat n*δ := by
  induction n with
  | zero =>
    change s 0 ≤ s 0 + 0*δ ∧ s 0 ≤ s 0 + 0*δ
    rw [izero_mul, iadd_zero]
    exact ⟨ile_refl_af _,ile_refl_af _⟩
  | succ n ih =>
    have e : Int.ofNat (n+1)*δ = Int.ofNat n*δ+δ := by
      change (Int.ofNat n + 1)*δ = _
      rw [iadd_mul, ione_mul]
    rw [e]
    have g := ile_trans_af ih.1 (iadd_le_iadd_af (h n).1 (ile_refl_af _))
    have f := ile_trans_af (h n).2 (iadd_le_iadd_af ih.2 (ile_refl_af δ))
    rw [iadd_assoc, iadd_comm δ] at g
    rw [iadd_assoc] at f
    exact ⟨g,f⟩

private theorem early (hd : 0 < δ) (h : Int.ofNat n*δ < hi-lo) {i : Nat} (hi' : i ≤ n) :
    lo + Int.ofNat i*δ < hi := by
  have g := mn (diff (toNatLE hi')) (nn hd)
  rw [isub_mul] at g
  have t : Int.ofNat i*δ < hi-lo :=
    ile_trans_af (iadd_le_iadd_af (ile_of_sub_nonneg g) (ile_refl_af 1)) h
  apply ltGap
  have e : hi-(lo+Int.ofNat i*δ) = hi-lo-Int.ofNat i*δ := by
    rw [isub_eq, ineg_add, ← iadd_assoc]
    rfl
  rw [e]
  exact gap t

theorem dwell_active (hd : 0 < δ) (h : Slew s δ) (start : hi ≤ s 0)
    (time : Int.ofNat n*δ < hi-lo) :
    schmittRun lo hi (n+1) true s = true ∧ schmittFlips lo hi (n+1) true s = 0 := by
  apply active_latch
  intro i hi'
  have p := early hd time (Nat.le_of_lt_succ hi')
  have q := ile_trans_af p (ile_trans_af start (travel_bound h i).1)
  apply ltGap
  have g := gap (show lo + Int.ofNat i*δ < s i + Int.ofNat i*δ from q)
  have e (x y z : Int) : x+z-(y+z) = x-y := by
    exact cert (env [x, y, z])
      (var 0+var 2-(var 1+var 2))
      (var 0-var 1) (by decide +kernel)
  rw [e] at g
  exact g

theorem dwell_locked (hd : 0 < δ) (h : Slew s δ) (start : s 0 ≤ lo)
    (time : Int.ofNat n*δ < hi-lo) :
    schmittRun lo hi (n+1) false s = false ∧ schmittFlips lo hi (n+1) false s = 0 := by
  apply clean_lock
  intro i hi'
  have p := early hd time (Nat.le_of_lt_succ hi')
  have q := ile_trans_af (travel_bound h i).2 (iadd_le_iadd_af start (ile_refl_af _))
  exact ile_trans_af (iadd_le_iadd_af q (ile_refl_af 1)) p

theorem exit_active (hd : 0 < δ) (h : Slew s δ) (start : hi ≤ s 0)
    (exit : schmittRun lo hi (n+1) true s = false) : hi-lo ≤ Int.ofNat n*δ := by
  cases totalInt (Int.ofNat n*δ) (hi-lo) with
  | inl e => exact Bool.noConfusion ((dwell_active hd h start e).1.symm.trans exit)
  | inr e => exact e

theorem exit_locked (hd : 0 < δ) (h : Slew s δ) (start : s 0 ≤ lo)
    (exit : schmittRun lo hi (n+1) false s = true) : hi-lo ≤ Int.ofNat n*δ := by
  cases totalInt (Int.ofNat n*δ) (hi-lo) with
  | inl e => exact Bool.noConfusion ((dwell_locked hd h start e).1.symm.trans exit)
  | inr e => exact e

def alt (a b : Int) : Vec
  | 0 => a
  | n+1 => alt b a n

theorem alternating_values (a b : Int) (n : Nat) : alt a b n = a ∨ alt a b n = b := by
  induction n generalizing a b with
  | zero => exact Or.inl rfl
  | succ n ih =>
    cases ih b a with
    | inl h => exact Or.inr h
    | inr h => exact Or.inl h

theorem single_chatter (ha : a < t) (hb : t ≤ b) (n : Nat) :
    singleGateFlips t n true (alt a b) = n ∧ singleGateFlips t n false (alt b a) = n := by
  have f : singleGateStep t (alt a b 0) = false := decide_eq_false (noReverse ha)
  have g : singleGateStep t (alt b a 0) = true := decide_eq_true hb
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    constructor
    · rw [singleGateFlips, f]
      change 1 + singleGateFlips t n false (alt b a) = n+1
      rw [ih.2, Nat.add_comm]
    · rw [singleGateFlips, g]
      change 1 + singleGateFlips t n true (alt a b) = n+1
      rw [ih.1, Nat.add_comm]

theorem schmitt_quiet (ha : lo < a) (hab : a < b) (hb : b < hi) (n : Nat) (state : Bool) :
    schmittFlips lo hi n state (alt a b) = 0 := by
  cases state with
  | false =>
    apply (clean_lock (lo := lo) (hi := hi) (n := n) (s := alt a b) ?_).2
    intro i _
    cases alternating_values a b i with
    | inl e => rw [e]; exact ile_trans_af hab (weak hb)
    | inr e => rw [e]; exact hb
  | true =>
    apply (active_latch (lo := lo) (hi := hi) (n := n) (s := alt a b) ?_).2
    intro i _
    cases alternating_values a b i with
    | inl e => rw [e]; exact ha
    | inr e => rw [e]; exact ile_trans_af ha (weak hab)

def spike (v : Int) (s : Vec) : Vec
  | 0 => v
  | n+1 => s n

theorem one_spike {v : Int} (hv : hi ≤ v) (ha : lo < a) (hab : a < b) (hb : b < hi) (n : Nat) :
    schmittFlips lo hi (n+1) false (spike v (alt a b)) = 1 := by
  have e : schmittStep lo hi false (spike v (alt a b) 0) = true := decide_eq_true hv
  rw [schmittFlips,e]
  change 1 + schmittFlips lo hi n true (alt a b) = 1
  rw [schmitt_quiet ha hab hb]
end Gates

def gatedStep (active : Bool) (q : Quat) (h x y z : Int) : Quat × Int :=
  if active then (qMul q (cayleyNum h x y z), cayleyDen h x y z) else (q,1)

theorem locked_step (q : Quat) (h x y z : Int) :
    gatedStep false q h x y z = (q,1) := rfl

theorem gated_conservation (active : Bool) (q : Quat) {h : Int} (hh : h ≠ 0) (x y z : Int) :
    let p := gatedStep active q h x y z
    qNormSq p.1 = qNormSq q * sq p.2 ∧ 0 < p.2 := by
  cases active with
  | false => exact ⟨(imul_one _).symm, (by decide : (0:Int) < 1)⟩
  | true => exact ⟨cayley_conservation .., cayley_positive hh ..⟩

def trajectory (lo hi h : Int) : Nat → Bool → Quat → Vec → Vec → Vec → Vec → Quat × Int
  | 0, _, q, _, _, _, _ => (q,1)
  | n+1, a, q, s, x, y, z =>
    let b := schmittStep lo hi a (s 0)
    let p := gatedStep b q h (x 0) (y 0) (z 0)
    let r := trajectory lo hi h n b p.1 (tailSig s) (tailSig x) (tailSig y) (tailSig z)
    (r.1,p.2*r.2)

theorem trajectory_invariant (lo hi : Int) {h : Int} (hh : h ≠ 0) (n : Nat)
    (a : Bool) (q : Quat) (s x y z : Vec) :
    let p := trajectory lo hi h n a q s x y z
    qNormSq p.1 = qNormSq q * sq p.2 ∧ 0 < p.2 := by
  induction n generalizing a q s x y z with
  | zero => exact ⟨(imul_one _).symm, (by decide : (0:Int) < 1)⟩
  | succ n ih =>
    let b := schmittStep lo hi a (s 0)
    let p := gatedStep b q h (x 0) (y 0) (z 0)
    let r := trajectory lo hi h n b p.1 (tailSig s) (tailSig x) (tailSig y) (tailSig z)
    have e := gated_conservation b q hh (x 0) (y 0) (z 0)
    have g := ih b p.1 (tailSig s) (tailSig x) (tailSig y) (tailSig z)
    change qNormSq r.1 = qNormSq q * sq (p.2*r.2) ∧ 0 < p.2*r.2
    refine ⟨g.1.trans ?_, mp e.2 g.2⟩
    have f : qNormSq p.1 = qNormSq q * sq p.2 := e.1
    rw [f, imul_assoc]
    exact congrArg (qNormSq q * ·) (imul_four_swap ..)

theorem clean_trajectory {n : Nat} {hi : Int} {s : Vec} (quiet : ∀ i, i < n → s i < hi)
    (lo h : Int) (q : Quat) (x y z : Vec) :
    trajectory lo hi h n false q s x y z = (q,1) := by
  induction n generalizing s x y z with
  | zero => rfl
  | succ n ih =>
    have e : schmittStep lo hi false (s 0) = false :=
      decide_eq_false (noReverse (quiet 0 (Nat.zero_lt_succ _)))
    have g := ih (s := tailSig s) (fun i hi => quiet _ (Nat.succ_lt_succ hi))
      (tailSig x) (tailSig y) (tailSig z)
    rw [trajectory, e]
    dsimp only [locked_step]
    rw [g]
    rfl

/- Integer certificates for the anisotropic filter and rectangular intertwiner. -/
def rowsOf : List Vec → Mat
  | [], _ => fun _ => 0
  | x::_, 0 => x
  | _::xs, n+1 => rowsOf xs n

def sample2 : Mat := rowsOf [env [5,2],env [2,2]]
def weights2 : Mat := rowsOf [env [3,-1],env [2,4]]
def change2 : Mat := rowsOf [env [1,-2],env [0,1]]
def inverse2 : Mat := rowsOf [env [5,-4],env [-4,11]]
def result2 := wtNum 2 weights2 inverse2 39 1 3

theorem sample2_pd : PD 2 sample2 := by
  intro u hu
  have e : quad 2 sample2 u = normSq 2 u + sq (2*u 0 + u 1) := by
    let x := u 0
    let y := u 1
    exact cert (env [x, y])
      (0+var 0*(0+5*var 0+2*var 1)+var 1*(0+2*var 0+2*var 1))
      (0+var 0*var 0+var 1*var 1+(2*var 0+var 1)*(2*var 0+var 1)) (by decide +kernel)
  rw [e]
  exact ap (norm_positive hu) (isq_nonneg_af _)

theorem sample2_symmetric : Sym 2 sample2 :=
  (on2 (on2 rfl rfl) (on2 rfl rfl))

theorem sample2_solve : Solves 2 (resolvent 2 sample2) inverse2 39 :=
  (on2 (on2 rfl rfl) (on2 rfl rfl))

theorem sample2_filter : EqM 2 2 result2 (rowsOf [env [313,-71],env [246,396]]) :=
  (on2 (on2 rfl rfl) (on2 rfl rfl))

theorem sample2_normal : EqM 2 2 (matMul 2 result2 (resolvent 2 sample2))
    (normalRHS 2 weights2 sample2 39 1 3 2) :=
  (on2 (on2 rfl rfl) (on2 rfl rfl))

theorem sample2_excess :
    loss 2 2 sample2 2 39 1 3 weights2 (matAdd result2 change2) -
    loss 2 2 sample2 2 39 1 3 weights2 result2 = 20 ∧
    loss 2 2 sample2 2 39 1 3 weights2 result2 <
    loss 2 2 sample2 2 39 1 3 weights2 (matAdd result2 change2) := by decide +kernel

theorem sample2_unscaled_change :
    loss 2 2 sample2 2 39 1 3 weights2 (matAdd result2 (matScale 117 change2)) -
    loss 2 2 sample2 2 39 1 3 weights2 result2 = 117*117*20 := by
  rw [square_completion sample2_symmetric sample2_normal]
  rfl

theorem sample2_objective_values :
    loss 2 2 sample2 2 39 1 3 weights2 result2 = 149448 ∧
    loss 2 2 sample2 2 39 1 3 weights2 (matAdd result2 (matScale 117 change2)) = 423228 ∧
    351 * loss 2 2 sample2 2 39 1 3 weights2 result2 = 3832 * sq (39*3) ∧
    351 * loss 2 2 sample2 2 39 1 3 weights2 (matAdd result2 (matScale 117 change2)) =
      10852 * sq (39*3) := by decide +kernel

def rectangular : Mat := rowsOf [env [2,1],env [-1,2],env [1,-1]]
def smallGram := matMul 3 (matT rectangular) rectangular
def largeGram := matMul 2 rectangular (matT rectangular)
def smallInverse : Mat := rowsOf [env [13,2],env [2,13]]
def largeInverse : Mat := rowsOf [env [19,-12,-22],env [-12,51,66],env [-22,66,121]]

theorem rectangular_solve :
    Solves 2 (resolvent 2 smallGram) smallInverse 165 ∧
    Solves 3 (resolvent 2 largeGram) largeInverse 165 :=
  ⟨(on2 (on2 rfl rfl) (on2 rfl rfl)),
   (on3 (on3 rfl rfl rfl) (on3 rfl rfl rfl) (on3 rfl rfl rfl))⟩

theorem rectangular_push :
    EqM 3 2 (matMul 3 (resolvent 2 largeGram) rectangular)
      (matMul 2 rectangular (resolvent 2 smallGram)) ∧
    EqM 3 2 (matScale 165 (matMul 3 largeInverse rectangular))
      (matScale 165 (matMul 2 rectangular smallInverse)) :=
  ⟨push_through 3 2 rectangular 2, intertwining (U := rectangular)
    rectangular_solve.2 rectangular_solve.1⟩

theorem family1_determinants :
    minor2 (resolvent 2 sample2) 0 1 = 39 ∧
    minor2 (resolvent 2 smallGram) 0 1 = 165 ∧
    det3 (resolvent 2 largeGram) = 165 ∧
    D3 2 largeGram = 165 := by decide +kernel

def distortionGap (l num den gn gd : Int) :=
  sq (gd-gn)*sq (den+l*num) - 4*l*num*den*sq (gd-gn)

theorem rational_distortion (l num den gn gd : Int) :
    distortionGap l num den gn gd = sq (gd-gn)*sq (den-l*num) := by
  exact cert (env [l, num, den, gn, gd])
    ((var 4-var 3)*(var 4-var 3)*((var 2+var 0*var 1)*(var 2+var 0*var 1))-4*var 0*var 1*var 2*((var 4-
      var 3)*(var 4-var 3)))
    ((var 4-var 3)*(var 4-var 3)*((var 2-var 0*var 1)*(var 2-var 0*var 1))) (by decide +kernel)

theorem sharp_distortion_example :
    distortionGap 2 1 2 1 3 = 0 ∧ distortionGap 2 2 1 1 3 = 36 ∧
    0 < distortionGap 2 2 1 1 3 ∧ distortionGap 2 1 8 1 3 = 144 ∧
    0 < distortionGap 2 1 8 1 3 := by decide +kernel

theorem amgm_numerical_witness :
    let gn : Int := 1
    let gd : Int := 3
    let l : Int := 2
    18 * sq (gd - gn) = 1 * (4 * sq gd * l) ∧
    18 * (1 * 2 * sq (gd - gn)) = 1 * (sq gd * sq (2 + l * 1)) ∧
    225 * (2 * 1 * sq (gd - gn)) = 8 * (sq gd * sq (1 + l * 2)) := by decide +kernel

def sample3 : Mat := rowsOf [env [6,2,3],env [2,11,3],env [3,3,7]]
def weights3 : Mat := rowsOf [env [1,2,-1],env [3,0,2],env [-1,1,4]]

theorem sample3_pd : PD 3 sample3 := by
  intro u hu
  let x := u 0
  let y := u 1
  let z := u 2
  have e : 230 * quad 3 sample3 u =
      230*normSq 3 u + (46*sq (5*x+2*y+3*z) + sq (46*y+9*z) + 885*sq z) := by
    exact cert (env [x, y, z])
      (230*(0+var 0*(0+6*var 0+2*var 1+3*var 2)+var 1*(0+2*var 0+11*var 1+3*var 2)+var 2*(0+3*var 0+3*var 1+7*var 2)))
      (230*(0+var 0*var 0+var 1*var 1+var 2*var 2)+(46*((5*var 0+2*var 1+3*var 2)*(5*var 0+2*var 1+3*var 2))+
        (46*var 1+9*var 2)*(46*var 1+9*var 2)+885*(var 2*var 2))) (by decide +kernel)
  apply cancelPos (by decide : (0:Int) < 230)
  rw [e]
  exact ap (mp (by decide) (norm_positive hu)) (an (an (mn (by decide) (isq_nonneg_af _))
    (isq_nonneg_af _)) (mn (by decide) (isq_nonneg_af _)))

theorem sample3_symmetric : Sym 3 sample3 :=
  (on3 (on3 rfl rfl rfl) (on3 rfl rfl rfl) (on3 rfl rfl rfl))

theorem sample3_coefficients :
    e1_3 sample3 = 24 ∧ e2_3 sample3 = 163 ∧ e3_3 sample3 = 317 ∧
    D3 2 sample3 = 3237 ∧ 0 < D3 2 sample3 := by decide +kernel

theorem sample3_effective_witness :
    effective 3 (D3 2 sample3) (R3 2 sample3) = 8960 ∧
    D3 2 sample3 = 3237 ∧
    effective 3 (D3 2 sample3) (R3 2 sample3) < 3 * D3 2 sample3 := by decide +kernel

theorem sample3_normal :
    EqM 3 3 (matMul 3 (W_FL3 weights3 sample3 2 1 3) (resolvent 2 sample3))
      (normalRHS 3 weights3 sample3 3237 1 3 2) ∧
    EqM 3 3 (W_FL3 weights3 sample3 2 1 3)
      (rowsOf [env [8961,18726,-8701],env [27735,360,18974],env [-8133,9777,36460]]) :=
  ⟨zeroCholesky3 weights3 sample3 2 1 3, on3 (on3 rfl rfl rfl) (on3 rfl rfl rfl) (on3 rfl rfl rfl)⟩

/- Six points on the radius-three sphere. -/
def points : Mat := rowsOf [env [3,0,0,0],env [2,2,1,0],env [2,-2,1,0],
  env [2,1,-2,0],env [1,2,0,2],env [0,0,0,3]]
def masses := env [2,2,1,1,1,1]
def sample4 := covOp 6 masses points
def weights4 : Mat := rowsOf [env [2,-1,1,0],env [0,3,-2,1],env [1,1,2,-1],env [-1,0,1,3]]
def scores (l : Int) := leverage 4 l (R4 l sample4) masses points

theorem points_spherical : ∀ i, i < 6 → normSq 4 (points i) = 9 :=
  (on6 rfl rfl rfl rfl rfl rfl)

theorem sample4_entries :
    EqM 4 4 sample4 (rowsOf [env [35,8,2,2],env [8,17,0,4],env [2,0,7,0],env [2,4,0,13]]) :=
  (on4 (on4 rfl rfl rfl rfl) (on4 rfl rfl rfl rfl) (on4 rfl rfl rfl rfl) (on4 rfl rfl rfl rfl))

theorem sample4_coefficients :
    e1_4 sample4 = 72 ∧ e2_4 sample4 = 1638 ∧ e3_4 sample4 = 14592 ∧ e4_4 sample4 = 44001 ∧
    0 < e1_4 sample4 ∧ 0 < e2_4 sample4 ∧ 0 < e3_4 sample4 ∧ 0 < e4_4 sample4 := by decide +kernel

theorem sample4_denominators :
    D4 1 sample4 = 60304 ∧ D4 2 sample4 = 827449 ∧ D4 3 sample4 = 3973024 ∧
    0 < D4 1 sample4 ∧ 0 < D4 2 sample4 ∧ 0 < D4 3 sample4 := by decide +kernel

theorem sample4_normal (l : Int) :
    EqM 4 4 (matMul 4 (W_FL4 weights4 sample4 l 1 4) (resolvent l sample4))
      (normalRHS 4 weights4 sample4 (D4 l sample4) 1 4 l) :=
  zeroCholesky4 weights4 sample4 l 1 4

theorem sample4_filters :
    EqM 4 4 (W_FL4 weights4 sample4 2 1 4)
      (rowsOf [env [6532874,-3194347,3167431,-21360],env [33396,9708537,-6297518,3278347],
               env [3308755,3211651,6288890,-3188623],env [-3257959,44088,3130483,9632829]]) :=
  on4 (on4 rfl rfl rfl rfl) (on4 rfl rfl rfl rfl) (on4 rfl rfl rfl rfl) (on4 rfl rfl rfl rfl)

def rankTwoPoints : Mat := rowsOf [env [2,1,0,1],env [0,1,2,-1]]
def rankTwo := covOp 2 (fun _ => 1) rankTwoPoints

theorem rank_two_orthogonal :
    normSq 4 (rankTwoPoints 0) = 6 ∧ normSq 4 (rankTwoPoints 1) = 6 ∧
    dot 4 (rankTwoPoints 0) (rankTwoPoints 1) = 0 ∧ minor2 rankTwo 0 1 = 4 := by decide +kernel

theorem rank_two_ceiling :
    e3_4 rankTwo = 0 ∧ e4_4 rankTwo = 0 ∧ D4 2 rankTwo = 169 ∧ 0 < D4 2 rankTwo ∧
    effective 4 (D4 2 rankTwo) (R4 2 rankTwo) = 312 ∧
    4*D4 2 rankTwo - matTrace 4 (R4 2 rankTwo) < 2*D4 2 rankTwo := by decide +kernel

theorem rankTwo_exact_rank : MatrixRank 4 rankTwo 2 := by
  constructor
  · refine ⟨1, fun i k => rankTwoPoints k i, fun k j => rankTwoPoints k j, by decide, ?_⟩
    exact on4 (on4 rfl rfl rfl rfl) (on4 rfl rfl rfl rfl)
      (on4 rfl rfl rfl rfl) (on4 rfl rfl rfl rfl)
  · intro k hk hle
    cases k with
    | zero =>
      have h00 := hasRankLe_zero_entry (by decide : 0 < 4) (by decide : 0 < 4) hle
      exact (by decide : rankTwo 0 0 ≠ 0) h00
    | succ k =>
      cases k with
      | zero =>
        have hm := hasRankLe_one_minor2_zero (by decide : 0 < 4) (by decide : 1 < 4) hle
        exact (by decide : minor2 rankTwo 0 1 ≠ 0) hm
      | succ k =>
        exact Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk))

theorem rankTwo_exact_ceiling {l : Int} (hl : 0 ≤ l) :
    effective 4 (D4 l rankTwo) (R4 l rankTwo) < 2 * D4 l rankTwo := by
  have hs : Sym 4 rankTwo := fun i _ j _ => covOp_symm 2 (fun _ => 1) rankTwoPoints j i
  have hp : PSD 4 rankTwo := quad_covOp_nonneg 4 2 (fun _ => 1) rankTwoPoints (fun _ _ => by decide)
  exact (effective_exact_rank_ceiling hs hp rankTwo_exact_rank hl (solvesPos4 hs hp hl)).2 (by decide)

theorem sample4_effective_and_trace :
    effective 4 (D4 2 sample4) (R4 2 sample4) = 3179520 ∧
    D4 2 sample4 = 827449 ∧
    matTrace 4 (W_FL4 weights4 sample4 2 1 4) = 32163130 ∧
    1654898 * matTrace 4 (W_FL4 weights4 sample4 2 1 4) = 16081565 * (4 * D4 2 sample4) ∧
    13 * effective 4 (D4 2 rankTwo) (R4 2 rankTwo) = 24 * D4 2 rankTwo := by decide +kernel

theorem score_values : ∀ i, i < 6 →
    scores 1 i = env [33984,46544,34920,41736,24544,41400] i ∧
    scores 3 i = env [2299968,3221280,2420496,2969784,1675008,2881440] i :=
  (on6 ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)

theorem score_bounds : ∀ i, i < 6 →
    0 < scores 1 i ∧ scores 1 i < D4 1 sample4 ∧
    0 < scores 3 i ∧ scores 3 i < D4 3 sample4 ∧
    D4 3 sample4 * scores 1 i < D4 1 sample4 * scores 3 i :=
  (on6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem sample_foster :
    finSum 6 (scores 1) = 223128 ∧ finSum 6 (scores 3) = 15467976 ∧
    finSum 6 (scores 1) = effective 4 (D4 1 sample4) (R4 1 sample4) ∧
    finSum 6 (scores 3) = effective 4 (D4 3 sample4) (R4 3 sample4) ∧
    D4 3 sample4 * finSum 6 (scores 1) < D4 1 sample4 * finSum 6 (scores 3) := by decide +kernel

theorem sample_variance :
    uniformGap 6 (scores 1) = 3614881920 ∧ uniformGap 6 (scores 3) = 18922602595968 ∧
    sq (finSum 6 (scores 1)) < 6*finSum 6 (fun i => sq (scores 1 i)) ∧
    sq (finSum 6 (scores 3)) < 6*finSum 6 (fun i => sq (scores 3 i)) := by decide +kernel

theorem score_reduced_parity :
    3769 * scores 1 0 = 2124 * D4 1 sample4 ∧
    3769 * scores 1 1 = 2909 * D4 1 sample4 ∧
    7538 * scores 1 2 = 4365 * D4 1 sample4 ∧
    7538 * scores 1 3 = 5217 * D4 1 sample4 ∧
    3769 * scores 1 4 = 1534 * D4 1 sample4 ∧
    7538 * scores 1 5 = 5175 * D4 1 sample4 ∧
    11287 * scores 3 0 = 6534 * D4 3 sample4 ∧
    124157 * scores 3 1 = 100665 * D4 3 sample4 ∧
    248314 * scores 3 2 = 151281 * D4 3 sample4 ∧
    496628 * scores 3 3 = 371223 * D4 3 sample4 ∧
    124157 * scores 3 4 = 52344 * D4 3 sample4 ∧
    124157 * scores 3 5 = 90045 * D4 3 sample4 := by decide +kernel

def bondProbe : Vec := env [2,-1,3,-2,1,-3]
def skewProb : Vec := env [5,1,1,1,1,1]
def skewInv : Vec := env [2,10,10,10,10,10]

theorem sample_bond_energy :
    14205361 * bondForm 6 (D4 1 sample4) (scores 1) (bond 4 1 (R4 1 sample4) masses points) bondProbe =
      194139677 * sq (D4 1 sample4) ∧
    0 < bondForm 6 (D4 1 sample4) (scores 1) (bond 4 1 (R4 1 sample4) masses points) bondProbe ∧
    7538 * finSum 6 (scores 1) = 27891 * D4 1 sample4 ∧
    496628 * finSum 6 (scores 3) = 1933497 * D4 3 sample4 := by decide +kernel

theorem sample_quadrature_moments :
    finSum 6 skewProb = 10 ∧
    (∀ i, i < 6 → skewProb i * skewInv i = 10) ∧
    28410722 * (6 * finSum 6 (fun i => sq (scores 1 i))) = 403074573 * sq (D4 1 sample4) ∧
    56821444 * sq (finSum 6 (scores 1)) = 777907881 * sq (D4 1 sample4) ∧
    28410722 * finSum 6 (fun i => skewInv i * sq (scores 1 i)) = 599608939 * sq (D4 1 sample4) ∧
    0 < varianceGap 6 skewProb skewInv (scores 1) 10 ∧
    56821444 * uniformGap 6 (scores 1) = 28241265 * (2 * sq (D4 1 sample4)) ∧
    246639370384 * uniformGap 6 (scores 3) = 147832832781 * (2 * sq (D4 3 sample4)) :=
  ⟨rfl, on6 rfl rfl rfl rfl rfl rfl, by decide +kernel⟩

theorem sample_uniform_max_spike :
    (∀ i, i < 6 → scores 1 i ≤ scores 1 1) ∧
    3769 * (6 * scores 1 1) = 17454 * D4 1 sample4 ∧
    finSum 6 (scores 1) < 6 * scores 1 1 :=
  ⟨on6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
       (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩

def axes := matScale 3 eyeMat
def isotropic := covOp 4 (fun _ => 1) axes
def controlScores (l : Int) := leverage 4 l (R4 l isotropic) (fun _ => 1) axes

theorem isotropic_control :
    EqM 4 4 isotropic (scalar 9) ∧ (∀ i, i < 4 → normSq 4 (axes i) = 9) ∧
    uniformGap 4 (controlScores 1) = 0 ∧ uniformGap 4 (controlScores 3) = 0 :=
  ⟨(on4 (on4 rfl rfl rfl rfl) (on4 rfl rfl rfl rfl) (on4 rfl rfl rfl rfl) (on4 rfl rfl rfl rfl)),
   (on4 rfl rfl rfl rfl), by decide +kernel⟩

/- The initial quaternion represents (3,4,0,0)/5. The trajectory stores
   only the additional denominator from the gated Cayley steps. -/
def initial : Quat := ⟨3,4,0,0⟩
def angularX : Vec := fun t => env [1,-1,2,0] (t % 4)
def angularY : Vec := fun t => env [2,1,-1,2] (t % 4)
def angularZ : Vec := fun t => env [0,2,1,-1] (t % 4)

def frame (s : Vec) (n : Nat) :=
  trajectory 3 8 5 n false initial s angularX angularY angularZ

def quietSignal : Vec := env [1,3,5,7,4,2,6,7,5,3,2,4]
def boundarySignal := spike 9 (alt 4 6)
def dwellSignal := spike 8 (spike 6 (spike 4 (spike 2 (spike 4 (spike 6 (fun _ => 8))))))

theorem initial_norm : qNormSq initial = 25 := rfl

theorem clean_twelve :
    schmittFlips 3 8 12 false quietSignal = 0 ∧
    schmittRun 3 8 12 false quietSignal = false ∧ frame quietSignal 12 = (initial,1) :=
  ⟨rfl,rfl,rfl⟩

theorem boundary_sixteen :
    singleGateFlips 5 16 false boundarySignal = 16 ∧
    schmittFlips 3 8 16 false boundarySignal = 1 ∧
    schmittRun 3 8 16 false boundarySignal = true := ⟨rfl,rfl,rfl⟩

theorem dwell_slew : Slew dwellSignal 2 := by
  intro i
  cases i with
  | zero => decide
  | succ i =>
    cases i with
    | zero => decide
    | succ i =>
      cases i with
      | zero => decide
      | succ i =>
        cases i with
        | zero => decide
        | succ i =>
          cases i with
          | zero => decide
          | succ i =>
            cases i with
            | zero => decide
            | succ i =>
              change (8:Int) ≤ 8+2 ∧ (8:Int) ≤ 8+2
              decide

theorem sharp_dwell_three :
    (2:Int)*2 < 8-3 ∧ (8:Int)-3 ≤ 3*2 ∧
    schmittRun 3 8 1 false dwellSignal = true ∧
    schmittRun 3 8 3 false dwellSignal = true ∧
    schmittRun 3 8 4 false dwellSignal = false ∧
    schmittRun 3 8 6 false dwellSignal = false ∧
    schmittRun 3 8 7 false dwellSignal = true ∧
    schmittFlips 3 8 7 false dwellSignal = 3 := by decide +kernel

theorem dwell_unit_norm (n : Nat) :
    qNormSq (frame dwellSignal n).1 = sq (5*(frame dwellSignal n).2) ∧
    0 < (frame dwellSignal n).2 := by
  have g := trajectory_invariant 3 8 (by decide : (5:Int) ≠ 0) n false initial dwellSignal
    angularX angularY angularZ
  exact ⟨g.1.trans (imul_four_swap 5 5 _ _),g.2⟩

theorem dwell_motion :
    (frame dwellSignal 7).2 = 893730 ∧
    (frame dwellSignal 3).1 = (frame dwellSignal 6).1 ∧
    (frame dwellSignal 3).2 = (frame dwellSignal 6).2 ∧
    (frame dwellSignal 7).1.w ≠ initial.w ∧
    (let (q,den) := frame dwellSignal 7
     446865*q.w = -357472*(5*den) ∧ 148955*q.x = -11657*(5*den) ∧
     446865*q.y = 255134*(5*den) ∧ 446865*q.z = -74738*(5*den)) := by
  have last : frame dwellSignal 7 = (⟨-3574720,-349710,2551340,-747380⟩,893730) := rfl
  rw [last]
  exact ⟨rfl,rfl,rfl,by decide +kernel,by decide +kernel⟩

theorem trajectory_active_counts :
    schmittActives 3 8 12 false quietSignal = 0 ∧
    schmittActives 3 8 16 false boundarySignal = 16 ∧
    schmittActives 3 8 7 false dwellSignal = 4 ∧
    16 * (singleGateFlips 5 16 false boundarySignal - schmittFlips 3 8 16 false boundarySignal) =
      15 * singleGateFlips 5 16 false boundarySignal := by decide +kernel

end CaelisSleepResolvent

