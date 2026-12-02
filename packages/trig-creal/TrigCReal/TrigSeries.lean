/-
SPDX-License-Identifier: Apache-2.0
TrigCReal/TrigSeries.lean

Pure-Init constructive cosine and sine (`cosCReal`, `sinCReal`) defined globally on
all rationals and lifted uniformly to all constructive reals `CReal`, together with:
  - exact exponential-term binomial identity and geometric tail bounds
  - Cauchy product proof of `cosCReal_add` and `sinCReal_add`
  - exact Pythagorean identity `cosCReal_sq_add_sinCReal_sq`
  - global 3-Lipschitz continuity and uniform lifting `RatQ -> CReal`
  - alternating Maclaurin series brackets on `[0, 2]`

Axioms used: propext and Quot.sound only (zero Classical.choice, zero sorryAx).
-/

import TrigCReal.ConstructiveReal

namespace TrigCReal

private theorem div_ofNat_one (x : RatQ) : x / RatQ.ofNat 1 = x := RatQ.div_one x

private theorem two_pos_rat : (0 : RatQ) < 2 := RatQ.ofNat_pos (n := 2) (by decide)
private theorem two_ne_zero_rat : (2 : RatQ) ≠ 0 := RatQ.ofNat_ne_zero (n := 2) (by decide)
private theorem three_nonneg_rat : (0 : RatQ) ≤ 3 := RatQ.ofNat_nonneg 3

private theorem sub_sub_sub_comm (a b c d : RatQ) :
    (a - b) - (c - d) = (a - c) - (b - d) := by
  rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
      RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
      RatQ.neg_add, RatQ.neg_add, RatQ.neg_neg]
  simp only [RatQ.add_assoc, RatQ.add_left_comm]

private theorem add_sub_add_comm (a b c d : RatQ) :
    (a + b) - (c + d) = (a - c) + (b - d) := by
  rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
  simp only [RatQ.add_assoc, RatQ.add_left_comm]

/-! ### Part 1: Finite sums, factorials, and the exponential term identity -/

def sumN (f : Nat → RatQ) : Nat → RatQ
  | 0 => 0
  | n + 1 => sumN f n + f n

theorem sumN_zero (f : Nat → RatQ) : sumN f 0 = 0 := rfl
theorem sumN_succ (f : Nat → RatQ) (n : Nat) : sumN f (n + 1) = sumN f n + f n := rfl

theorem sumN_congr {f g : Nat → RatQ} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumN f n = sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN_succ, sumN_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumN_add (f g : Nat → RatQ) (n : Nat) :
    sumN (fun i => f i + g i) n = sumN f n + sumN g n := by
  induction n with
  | zero => simp [sumN_zero, RatQ.add_zero]
  | succ n ih =>
    rw [sumN_succ, sumN_succ, sumN_succ, ih]
    simp only [RatQ.add_assoc, RatQ.add_left_comm]

theorem sumN_sub (f g : Nat → RatQ) (n : Nat) :
    sumN (fun i => f i - g i) n = sumN f n - sumN g n := by
  induction n with
  | zero => simp [sumN_zero, RatQ.sub_zero]
  | succ n ih =>
    rw [sumN_succ, sumN_succ, sumN_succ, ih]
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
    simp only [RatQ.add_assoc, RatQ.add_left_comm]

theorem sumN_mul_left (c : RatQ) (f : Nat → RatQ) (n : Nat) :
    sumN (fun i => c * f i) n = c * sumN f n := by
  induction n with
  | zero => rw [sumN_zero, sumN_zero, RatQ.mul_zero]
  | succ n ih => rw [sumN_succ, sumN_succ, ih, RatQ.mul_add]

theorem sumN_mul_right (f : Nat → RatQ) (c : RatQ) (n : Nat) :
    sumN (fun i => f i * c) n = sumN f n * c := by
  induction n with
  | zero => rw [sumN_zero, sumN_zero, RatQ.zero_mul]
  | succ n ih => rw [sumN_succ, sumN_succ, ih, RatQ.add_mul]

theorem sumN_eq_zero {f : Nat → RatQ} {n : Nat} (h : ∀ i, i < n → f i = 0) :
    sumN f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumN_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), RatQ.add_zero]

theorem sumN_nonneg {f : Nat → RatQ} {n : Nat} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumN f n := by
  induction n with
  | zero => exact RatQ.le_refl 0
  | succ n ih =>
    rw [sumN_succ]
    have h1 := RatQ.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))
    rwa [RatQ.add_zero] at h1

theorem sumN_le {f g : Nat → RatQ} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumN f n ≤ sumN g n := by
  induction n with
  | zero => exact RatQ.le_refl 0
  | succ n ih =>
    rw [sumN_succ, sumN_succ]
    exact RatQ.add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem abs_sumN_le (f : Nat → RatQ) (n : Nat) :
    RatQ.abs (sumN f n) ≤ sumN (fun i => RatQ.abs (f i)) n := by
  induction n with
  | zero => rw [sumN_zero, sumN_zero, RatQ.abs_zero]; exact RatQ.le_refl 0
  | succ n ih =>
    rw [sumN_succ, sumN_succ]
    exact RatQ.le_trans (RatQ.abs_add_le _ _) (RatQ.add_le_add_right ih _)

theorem sumN_add_split (f : Nat → RatQ) (m k : Nat) :
    sumN f (m + k) = sumN f m + sumN (fun i => f (m + i)) k := by
  induction k with
  | zero => rw [Nat.add_zero, sumN_zero, RatQ.add_zero]
  | succ k ih => rw [Nat.add_succ, sumN_succ, sumN_succ, ih, RatQ.add_assoc]

theorem sumN_shift_zero (f : Nat → RatQ) (n : Nat) :
    sumN f (n + 1) = f 0 + sumN (fun i => f (i + 1)) n := by
  induction n with
  | zero => rw [sumN_succ, sumN_zero, sumN_zero, RatQ.zero_add, RatQ.add_zero]
  | succ n ih =>
    rw [sumN_succ f (n + 1), ih, sumN_succ (fun i => f (i + 1)) n, RatQ.add_assoc]

theorem sumN_le_of_le {f : Nat → RatQ} {m n : Nat} (hmn : m ≤ n)
    (hf : ∀ i, i < n → 0 ≤ f i) : sumN f m ≤ sumN f n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [sumN_add_split]
  have htail : 0 ≤ sumN (fun i => f (m + i)) k :=
    sumN_nonneg (fun i hi => hf (m + i) (by omega))
  have h1 := RatQ.add_le_add_left htail (sumN f m)
  rwa [RatQ.add_zero] at h1

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

theorem succ_le_two_pow : ∀ n : Nat, n + 1 ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := succ_le_two_pow n
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    omega

theorem two_pow_le_fact_succ : ∀ n : Nat, 2 ^ n ≤ fact (n + 1)
  | 0 => by decide
  | n + 1 => by
    have ih := two_pow_le_fact_succ n
    have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : fact (n + 2) = (n + 2) * fact (n + 1) := rfl
    rw [h1, h2]
    exact Nat.mul_le_mul (by omega) ih

def expTerm (x : RatQ) (n : Nat) : RatQ :=
  x ^ n / RatQ.ofNat (fact n)

theorem expTerm_zero (x : RatQ) : expTerm x 0 = 1 := by
  unfold expTerm fact
  rw [RatQ.pow_zero, div_ofNat_one]

theorem expTerm_succ (x : RatQ) (n : Nat) :
    expTerm x (n + 1) = expTerm x n * x / RatQ.ofNat (n + 1) := by
  change x ^ (n + 1) / RatQ.ofNat ((n + 1) * fact n) =
    (x ^ n / RatQ.ofNat (fact n)) * x / RatQ.ofNat (n + 1)
  rw [RatQ.pow_succ, RatQ.ofNat_mul]
  have h1 : RatQ.ofNat (n + 1) ≠ 0 := RatQ.ofNat_ne_zero (by omega)
  have h2 : RatQ.ofNat (fact n) ≠ 0 := RatQ.ofNat_ne_zero (Nat.ne_of_gt (fact_pos n))
  calc (x ^ n * x) / (RatQ.ofNat (n + 1) * RatQ.ofNat (fact n))
      = (x ^ n * x) / (RatQ.ofNat (fact n) * RatQ.ofNat (n + 1)) := by
          rw [RatQ.mul_comm (RatQ.ofNat (n + 1))]
    _ = (x ^ n / RatQ.ofNat (fact n)) * (x / RatQ.ofNat (n + 1)) := (RatQ.div_mul_div _ _ _ _ h2 h1).symm
    _ = ((x ^ n / RatQ.ofNat (fact n)) * x) / RatQ.ofNat (n + 1) := (RatQ.mul_div_assoc _ _ _).symm

theorem ofNat_succ_mul_expTerm_succ (x : RatQ) (n : Nat) :
    RatQ.ofNat (n + 1) * expTerm x (n + 1) = x * expTerm x n := by
  rw [expTerm_succ, RatQ.mul_comm (RatQ.ofNat (n + 1)),
      RatQ.div_mul_cancel _ (RatQ.ofNat_ne_zero (by omega)), RatQ.mul_comm]

theorem abs_expTerm (x : RatQ) (n : Nat) :
    RatQ.abs (expTerm x n) = expTerm (RatQ.abs x) n := by
  unfold expTerm
  rw [RatQ.abs_div _ _ (RatQ.ofNat_pos (fact_pos n)), RatQ.abs_pow]

theorem expTerm_nonneg {x : RatQ} (hx : 0 ≤ x) (n : Nat) : 0 ≤ expTerm x n := by
  induction n with
  | zero => rw [expTerm_zero]; exact RatQ.ofNat_nonneg 1
  | succ n ih =>
    rw [expTerm_succ]
    exact RatQ.div_nonneg (RatQ.mul_nonneg ih hx) (RatQ.ofNat_pos (Nat.succ_pos n))

theorem expTerm_mono {x y : RatQ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    expTerm x n ≤ expTerm y n := by
  induction n with
  | zero => rw [expTerm_zero, expTerm_zero]; exact RatQ.le_refl 1
  | succ n ih =>
    rw [expTerm_succ, expTerm_succ]
    exact RatQ.div_le_div_of_nonneg_right
      (RatQ.mul_le_mul_of_nonneg (expTerm_nonneg hx n) ih hx hxy)
      (RatQ.ofNat_pos (Nat.succ_pos n))

theorem expTerm_binomial (x y : RatQ) : ∀ n : Nat,
    expTerm (x + y) n = sumN (fun i => expTerm x i * expTerm y (n - i)) (n + 1)
  | 0 => by
    rw [expTerm_zero, sumN_succ, sumN_zero, RatQ.zero_add, expTerm_zero, expTerm_zero, RatQ.one_mul]
  | n + 1 => by
    have ih := expTerm_binomial x y n
    have hmul : RatQ.ofNat (n + 1) * expTerm (x + y) (n + 1) =
        RatQ.ofNat (n + 1) * sumN (fun i => expTerm x i * expTerm y (n + 1 - i)) (n + 2) := by
      have hlhs : RatQ.ofNat (n + 1) * expTerm (x + y) (n + 1) =
          x * sumN (fun i => expTerm x i * expTerm y (n - i)) (n + 1) +
          y * sumN (fun i => expTerm x i * expTerm y (n - i)) (n + 1) := by
        rw [ofNat_succ_mul_expTerm_succ, ih, RatQ.add_mul]
      have h1 : x * sumN (fun i => expTerm x i * expTerm y (n - i)) (n + 1) =
          sumN (fun i => RatQ.ofNat (i + 1) * (expTerm x (i + 1) * expTerm y (n - i))) (n + 1) := by
        rw [← sumN_mul_left]
        apply sumN_congr
        intro i _
        rw [← RatQ.mul_assoc, ← ofNat_succ_mul_expTerm_succ, RatQ.mul_assoc]
      have h2 : y * sumN (fun i => expTerm x i * expTerm y (n - i)) (n + 1) =
          sumN (fun i => RatQ.ofNat (n + 1 - i) * (expTerm x i * expTerm y (n + 1 - i))) (n + 1) := by
        rw [← sumN_mul_left]
        apply sumN_congr
        intro i hi
        have hsub : n + 1 - i = (n - i) + 1 := by omega
        rw [hsub, RatQ.mul_left_comm, ← ofNat_succ_mul_expTerm_succ, RatQ.mul_left_comm]
      have hR : RatQ.ofNat (n + 1) * sumN (fun i => expTerm x i * expTerm y (n + 1 - i)) (n + 2) =
          RatQ.ofNat (n + 1) * (expTerm x 0 * expTerm y (n + 1)) +
          sumN (fun i => RatQ.ofNat (n + 1) * (expTerm x (i + 1) * expTerm y (n - i))) n +
          RatQ.ofNat (n + 1) * (expTerm x (n + 1) * expTerm y 0) := by
        rw [← sumN_mul_left, sumN_succ, sumN_shift_zero]
        have heq0 : n + 1 - 0 = n + 1 := by omega
        have heqn : n + 1 - (n + 1) = 0 := by omega
        rw [heq0, heqn]
        congr 1
        congr 1
        apply sumN_congr
        intro i _
        have hsi : n + 1 - (i + 1) = n - i := by omega
        rw [hsi]
      have h1_split : sumN (fun i => RatQ.ofNat (i + 1) * (expTerm x (i + 1) * expTerm y (n - i))) (n + 1) =
          sumN (fun i => RatQ.ofNat (i + 1) * (expTerm x (i + 1) * expTerm y (n - i))) n +
          RatQ.ofNat (n + 1) * (expTerm x (n + 1) * expTerm y 0) := by
        rw [sumN_succ, Nat.sub_self]
      have h2_split : sumN (fun i => RatQ.ofNat (n + 1 - i) * (expTerm x i * expTerm y (n + 1 - i))) (n + 1) =
          RatQ.ofNat (n + 1) * (expTerm x 0 * expTerm y (n + 1)) +
          sumN (fun i => RatQ.ofNat (n - i) * (expTerm x (i + 1) * expTerm y (n - i))) n := by
        rw [sumN_shift_zero]
        have h0 : n + 1 - 0 = n + 1 := by omega
        rw [h0]
        congr 1
        apply sumN_congr
        intro i _
        have hsi : n + 1 - (i + 1) = n - i := by omega
        rw [hsi]
      have hmid : sumN (fun i => RatQ.ofNat (i + 1) * (expTerm x (i + 1) * expTerm y (n - i))) n +
          sumN (fun i => RatQ.ofNat (n - i) * (expTerm x (i + 1) * expTerm y (n - i))) n =
          sumN (fun i => RatQ.ofNat (n + 1) * (expTerm x (i + 1) * expTerm y (n - i))) n := by
        rw [← sumN_add]
        apply sumN_congr
        intro i hi
        rw [← RatQ.add_mul, ← RatQ.ofNat_add]
        have hsum : i + 1 + (n - i) = n + 1 := by omega
        rw [hsum]
      rw [hlhs, h1, h2, h1_split, h2_split, hR]
      calc (sumN (fun i => RatQ.ofNat (i + 1) * (expTerm x (i + 1) * expTerm y (n - i))) n +
              RatQ.ofNat (n + 1) * (expTerm x (n + 1) * expTerm y 0)) +
            (RatQ.ofNat (n + 1) * (expTerm x 0 * expTerm y (n + 1)) +
              sumN (fun i => RatQ.ofNat (n - i) * (expTerm x (i + 1) * expTerm y (n - i))) n)
          = RatQ.ofNat (n + 1) * (expTerm x 0 * expTerm y (n + 1)) +
            (sumN (fun i => RatQ.ofNat (i + 1) * (expTerm x (i + 1) * expTerm y (n - i))) n +
              sumN (fun i => RatQ.ofNat (n - i) * (expTerm x (i + 1) * expTerm y (n - i))) n) +
            RatQ.ofNat (n + 1) * (expTerm x (n + 1) * expTerm y 0) := by
              simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
        _ = RatQ.ofNat (n + 1) * (expTerm x 0 * expTerm y (n + 1)) +
            sumN (fun i => RatQ.ofNat (n + 1) * (expTerm x (i + 1) * expTerm y (n - i))) n +
            RatQ.ofNat (n + 1) * (expTerm x (n + 1) * expTerm y 0) := by rw [hmid]
    have hne : RatQ.ofNat (n + 1) ≠ 0 := RatQ.ofNat_ne_zero (by omega)
    calc expTerm (x + y) (n + 1)
        = (RatQ.ofNat (n + 1) * expTerm (x + y) (n + 1)) / RatQ.ofNat (n + 1) := by
            rw [RatQ.mul_comm, RatQ.mul_div_cancel _ hne]
      _ = (RatQ.ofNat (n + 1) * sumN (fun i => expTerm x i * expTerm y (n + 1 - i)) (n + 2)) / RatQ.ofNat (n + 1) := by
            rw [hmul]
      _ = sumN (fun i => expTerm x i * expTerm y (n + 1 - i)) (n + 2) := by
            rw [RatQ.mul_comm, RatQ.mul_div_cancel _ hne]

/-! ### Part 2: Geometric tail bound and explicit convergence modulus -/

theorem expTerm_half_step {r : RatQ} (hr : 0 ≤ r) {n : Nat}
    (hn : 2 * RatQ.ceilNat r ≤ n) :
    expTerm r (n + 1) ≤ expTerm r n / 2 := by
  rw [expTerm_succ]
  have h1 : expTerm r n * r / RatQ.ofNat (n + 1) ≤
      expTerm r n * RatQ.ofNat (RatQ.ceilNat r) / RatQ.ofNat (n + 1) :=
    RatQ.div_le_div_of_nonneg_right
      (RatQ.mul_le_mul_of_nonneg_left (RatQ.le_ceilNat r) (expTerm_nonneg hr n))
      (RatQ.ofNat_pos (Nat.succ_pos n))
  have h2 : expTerm r n * RatQ.ofNat (RatQ.ceilNat r) / RatQ.ofNat (n + 1) ≤ expTerm r n / 2 := by
    rw [RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos n)), RatQ.div_mul_eq_mul_div,
        RatQ.le_div_iff two_pos_rat, RatQ.mul_assoc]
    have hle : RatQ.ofNat (RatQ.ceilNat r) * 2 ≤ RatQ.ofNat (n + 1) := by
      have h2eq : RatQ.ofNat (RatQ.ceilNat r) * 2 = RatQ.ofNat (2 * RatQ.ceilNat r) := by
        rw [RatQ.ofNat_mul, RatQ.mul_comm]; rfl
      rw [h2eq]
      exact RatQ.ofNat_le_ofNat (by omega)
    exact RatQ.mul_le_mul_of_nonneg_left hle (expTerm_nonneg hr n)
  exact RatQ.le_trans h1 h2

theorem expTerm_tail_decay {r : RatQ} (hr : 0 ≤ r) {n : Nat}
    (hn : 2 * RatQ.ceilNat r ≤ n) :
    ∀ t : Nat, expTerm r (n + t) ≤ expTerm r n / RatQ.ofNat (2 ^ t)
  | 0 => by
    rw [Nat.add_zero, Nat.pow_zero, div_ofNat_one]; exact RatQ.le_refl _
  | t + 1 => by
    have ih := expTerm_tail_decay hr hn t
    rw [Nat.add_succ]
    have hstep := expTerm_half_step hr (n := n + t) (by omega)
    have h1 : expTerm r (n + t + 1) ≤ (expTerm r n / RatQ.ofNat (2 ^ t)) / 2 :=
      RatQ.le_trans hstep (RatQ.div_le_div_of_nonneg_right ih two_pos_rat)
    have hdiv : (expTerm r n / RatQ.ofNat (2 ^ t)) / 2 = expTerm r n / RatQ.ofNat (2 ^ (t + 1)) := by
      have h2t : RatQ.ofNat (2 ^ t) ≠ 0 := RatQ.ofNat_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by omega)))
      calc (expTerm r n / RatQ.ofNat (2 ^ t)) / 2
          = (expTerm r n / RatQ.ofNat (2 ^ t)) * (1 / 2) := by
              change (expTerm r n / RatQ.ofNat (2 ^ t)) * RatQ.inv 2 =
                (expTerm r n / RatQ.ofNat (2 ^ t)) * (1 * RatQ.inv 2)
              rw [RatQ.one_mul]
        _ = (expTerm r n * 1) / (RatQ.ofNat (2 ^ t) * 2) := RatQ.div_mul_div _ _ _ _ h2t two_ne_zero_rat
        _ = expTerm r n / RatQ.ofNat (2 ^ (t + 1)) := by
              rw [RatQ.mul_one, Nat.pow_succ, RatQ.ofNat_mul]; rfl
    rwa [hdiv] at h1

theorem sumN_expTerm_tail_le {r : RatQ} (hr : 0 ≤ r) {n : Nat}
    (hn : 2 * RatQ.ceilNat r ≤ n) (d : Nat) :
    sumN (fun i => expTerm r (n + i)) d ≤ 2 * expTerm r n := by
  let E := expTerm r n
  have hE : 0 ≤ E := expTerm_nonneg hr n
  have hgeom : ∀ k : Nat, sumN (fun i => expTerm r (n + i)) k ≤
      2 * E - (2 * E) / RatQ.ofNat (2 ^ k) := by
    intro k
    induction k with
    | zero =>
      rw [sumN_zero, Nat.pow_zero, div_ofNat_one, RatQ.sub_self]
      exact RatQ.le_refl 0
    | succ k ih =>
      rw [sumN_succ]
      have hterm : expTerm r (n + k) ≤ E / RatQ.ofNat (2 ^ k) := expTerm_tail_decay hr hn k
      have hadd := RatQ.add_le_add ih hterm
      have h2k : RatQ.ofNat (2 ^ k) ≠ 0 := RatQ.ofNat_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by omega)))
      have h2ne : RatQ.ofNat 2 ≠ 0 := two_ne_zero_rat
      have hhalf : (2 * E) / RatQ.ofNat (2 ^ (k + 1)) = E / RatQ.ofNat (2 ^ k) := by
        rw [Nat.pow_succ, RatQ.ofNat_mul]
        have h1 : (2 * E) / (RatQ.ofNat (2 ^ k) * RatQ.ofNat 2) =
            (E / RatQ.ofNat (2 ^ k)) * (RatQ.ofNat 2 / RatQ.ofNat 2) := by
          rw [RatQ.div_mul_div _ _ _ _ h2k h2ne, RatQ.mul_comm E (RatQ.ofNat 2)]; rfl
        rw [h1, RatQ.div_self h2ne, RatQ.mul_one]
      have htwo : (2 * E) / RatQ.ofNat (2 ^ k) =
          E / RatQ.ofNat (2 ^ k) + E / RatQ.ofNat (2 ^ k) := by
        have h2 : (2 : RatQ) = 1 + 1 := by decide
        rw [h2, RatQ.add_mul, RatQ.one_mul, ← RatQ.div_add_div_same]
      have hrhs : (2 * E - (2 * E) / RatQ.ofNat (2 ^ k)) + E / RatQ.ofNat (2 ^ k) =
          2 * E - (2 * E) / RatQ.ofNat (2 ^ (k + 1)) := by
        rw [hhalf, htwo, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add,
            RatQ.add_assoc, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
      rwa [hrhs] at hadd
  have hnonneg : 0 ≤ (2 * E) / RatQ.ofNat (2 ^ d) :=
    RatQ.div_nonneg (RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) hE)
      (RatQ.ofNat_pos (Nat.pow_pos (by omega)))
  have hdrop : 2 * E - (2 * E) / RatQ.ofNat (2 ^ d) ≤ 2 * E := by
    have h1 := RatQ.sub_le_sub (RatQ.le_refl (2 * E)) hnonneg
    rwa [RatQ.sub_zero] at h1
  exact RatQ.le_trans (hgeom d) hdrop

def trigSteps (r : RatQ) (k : Nat) : Nat :=
  2 * RatQ.ceilNat r + 2 * (RatQ.ceilNat (expTerm r (2 * RatQ.ceilNat r)) + 1) * (k + 1)

theorem trigSteps_mono (r : RatQ) {m n : Nat} (h : m ≤ n) :
    trigSteps r m ≤ trigSteps r n := by
  unfold trigSteps
  have hmul : 2 * (RatQ.ceilNat (expTerm r (2 * RatQ.ceilNat r)) + 1) * (m + 1) ≤
      2 * (RatQ.ceilNat (expTerm r (2 * RatQ.ceilNat r)) + 1) * (n + 1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ h)
  omega

theorem sumN_expTerm_from_trigSteps_le {r : RatQ} (hr : 0 ≤ r) (k : Nat)
    {N : Nat} (hN : trigSteps r k ≤ N) (d : Nat) :
    sumN (fun i => expTerm r (N + i)) d ≤ RatQ.invNat (k + 1) := by
  dsimp only [trigSteps] at hN
  let m0 := 2 * RatQ.ceilNat r
  let B := RatQ.ceilNat (expTerm r m0) + 1
  have hN_ge_m0 : m0 ≤ N := Nat.le_trans (Nat.le_add_right m0 _) hN
  have htail := sumN_expTerm_tail_le hr hN_ge_m0 d
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hN_ge_m0
  have ht_ge : 2 * B * (k + 1) ≤ t := by
    change m0 + 2 * B * (k + 1) ≤ N at hN
    omega
  have hdec : expTerm r N ≤ expTerm r m0 / RatQ.ofNat (2 ^ t) := by
    rw [ht]; exact expTerm_tail_decay hr (Nat.le_refl m0) t
  have hEB : expTerm r m0 ≤ RatQ.ofNat B := by
    have h1 := RatQ.le_ceilNat (expTerm r m0)
    have h2 : RatQ.ofNat (RatQ.ceilNat (expTerm r m0)) ≤ RatQ.ofNat B :=
      RatQ.ofNat_le_ofNat (by omega)
    exact RatQ.le_trans h1 h2
  have h2t_ge : 2 * B * (k + 1) ≤ 2 ^ t :=
    Nat.le_trans ht_ge (Nat.le_trans (Nat.le_succ t) (succ_le_two_pow t))
  have h2t_pos : (0 : RatQ) < RatQ.ofNat (2 ^ t) := RatQ.ofNat_pos (Nat.pow_pos (by omega))
  have hk_pos : (0 : RatQ) < RatQ.ofNat (k + 1) := RatQ.ofNat_pos (Nat.succ_pos k)
  have hfin : 2 * expTerm r N ≤ RatQ.invNat (k + 1) := by
    rw [RatQ.invNat_eq_one_div (k + 1) (Nat.succ_pos k)]
    have h1 : 2 * expTerm r N ≤ 2 * (RatQ.ofNat B / RatQ.ofNat (2 ^ t)) :=
      RatQ.mul_le_mul_of_nonneg_left
        (RatQ.le_trans hdec (RatQ.div_le_div_of_nonneg_right hEB h2t_pos))
        (RatQ.ofNat_nonneg 2)
    have h2 : 2 * (RatQ.ofNat B / RatQ.ofNat (2 ^ t)) ≤ 1 / RatQ.ofNat (k + 1) := by
      rw [← RatQ.mul_div_assoc, RatQ.div_le_iff h2t_pos, RatQ.div_mul_eq_mul_div, RatQ.one_mul,
          RatQ.le_div_iff hk_pos]
      have hlhs : (2 : RatQ) * RatQ.ofNat B * RatQ.ofNat (k + 1) = RatQ.ofNat (2 * B * (k + 1)) := by
        rw [RatQ.ofNat_mul, RatQ.ofNat_mul]; rfl
      rw [hlhs]
      exact RatQ.ofNat_le_ofNat h2t_ge
    exact RatQ.le_trans h1 h2
  exact RatQ.le_trans htail hfin

/-! ### Part 3: Periodic trig coefficients and Cauchy product -/

def trigCoefCos (n : Nat) : Int :=
  match n % 4 with
  | 0 => 1
  | 1 => 0
  | 2 => -1
  | _ => 0

def trigCoefSin (n : Nat) : Int :=
  match n % 4 with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | _ => -1

private theorem mod4_cases (n : Nat) : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega

theorem trigCoef_cos_add (i j : Nat) :
    trigCoefCos i * trigCoefCos j - trigCoefSin i * trigCoefSin j = trigCoefCos (i + j) := by
  unfold trigCoefCos trigCoefSin
  have hadd : (i + j) % 4 = (i % 4 + j % 4) % 4 := Nat.add_mod i j 4
  rw [hadd]
  rcases mod4_cases i with hi | hi | hi | hi <;>
    rcases mod4_cases j with hj | hj | hj | hj <;>
    simp [hi, hj]

theorem trigCoef_sin_add (i j : Nat) :
    trigCoefSin i * trigCoefCos j + trigCoefCos i * trigCoefSin j = trigCoefSin (i + j) := by
  unfold trigCoefCos trigCoefSin
  have hadd : (i + j) % 4 = (i % 4 + j % 4) % 4 := Nat.add_mod i j 4
  rw [hadd]
  rcases mod4_cases i with hi | hi | hi | hi <;>
    rcases mod4_cases j with hj | hj | hj | hj <;>
    simp [hi, hj]

theorem abs_ofInt_trigCoefCos_le_one (n : Nat) :
    RatQ.abs (RatQ.ofInt (trigCoefCos n)) ≤ 1 := by
  unfold trigCoefCos
  rcases mod4_cases n with h | h | h | h <;> rw [h] <;> decide

theorem abs_ofInt_trigCoefSin_le_one (n : Nat) :
    RatQ.abs (RatQ.ofInt (trigCoefSin n)) ≤ 1 := by
  unfold trigCoefSin
  rcases mod4_cases n with h | h | h | h <;> rw [h] <;> decide

def cosTermQ (x : RatQ) (k : Nat) : RatQ :=
  RatQ.ofInt (trigCoefCos k) * expTerm x k

def sinTermQ (x : RatQ) (k : Nat) : RatQ :=
  RatQ.ofInt (trigCoefSin k) * expTerm x k

def cosPartialQ (x : RatQ) (N : Nat) : RatQ := sumN (cosTermQ x) N
def sinPartialQ (x : RatQ) (N : Nat) : RatQ := sumN (sinTermQ x) N

theorem abs_cosTermQ_le (x : RatQ) (k : Nat) :
    RatQ.abs (cosTermQ x k) ≤ expTerm (RatQ.abs x) k := by
  unfold cosTermQ
  rw [RatQ.abs_mul, abs_expTerm]
  have h1 := RatQ.mul_le_mul_of_nonneg_right (abs_ofInt_trigCoefCos_le_one k)
    (expTerm_nonneg (RatQ.abs_nonneg x) k)
  rwa [RatQ.one_mul] at h1

theorem abs_sinTermQ_le (x : RatQ) (k : Nat) :
    RatQ.abs (sinTermQ x k) ≤ expTerm (RatQ.abs x) k := by
  unfold sinTermQ
  rw [RatQ.abs_mul, abs_expTerm]
  have h1 := RatQ.mul_le_mul_of_nonneg_right (abs_ofInt_trigCoefSin_le_one k)
    (expTerm_nonneg (RatQ.abs_nonneg x) k)
  rwa [RatQ.one_mul] at h1

theorem cosPartialQ_cauchy (x : RatQ) (k : Nat) {N : Nat}
    (hN : trigSteps (RatQ.abs x) k ≤ N) (d : Nat) :
    RatQ.abs (cosPartialQ x (N + d) - cosPartialQ x N) ≤ RatQ.invNat (k + 1) := by
  unfold cosPartialQ
  rw [sumN_add_split, RatQ.add_comm (sumN (cosTermQ x) N), RatQ.add_sub_cancel]
  have h1 := abs_sumN_le (fun i => cosTermQ x (N + i)) d
  have h2 := sumN_le (n := d) (fun i _ => abs_cosTermQ_le x (N + i))
  exact RatQ.le_trans (RatQ.le_trans h1 h2)
    (sumN_expTerm_from_trigSteps_le (RatQ.abs_nonneg x) k hN d)

theorem sinPartialQ_cauchy (x : RatQ) (k : Nat) {N : Nat}
    (hN : trigSteps (RatQ.abs x) k ≤ N) (d : Nat) :
    RatQ.abs (sinPartialQ x (N + d) - sinPartialQ x N) ≤ RatQ.invNat (k + 1) := by
  unfold sinPartialQ
  rw [sumN_add_split, RatQ.add_comm (sumN (sinTermQ x) N), RatQ.add_sub_cancel]
  have h1 := abs_sumN_le (fun i => sinTermQ x (N + i)) d
  have h2 := sumN_le (n := d) (fun i _ => abs_sinTermQ_le x (N + i))
  exact RatQ.le_trans (RatQ.le_trans h1 h2)
    (sumN_expTerm_from_trigSteps_le (RatQ.abs_nonneg x) k hN d)

def cosRegQ (x : RatQ) : RegReal where
  approx k := cosPartialQ x (trigSteps (RatQ.abs x) k)
  regular m n := by
    rcases Nat.le_total m n with h | h
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (trigSteps_mono (RatQ.abs x) h)
      rw [RatQ.abs_sub_comm, hd]
      have hc := cosPartialQ_cauchy x m (Nat.le_refl _) d
      have hadd := RatQ.add_le_add_left (RatQ.invNat_nonneg (Nat.succ_pos n)) (RatQ.invNat (m + 1))
      rw [RatQ.add_zero] at hadd
      exact RatQ.le_trans hc hadd
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (trigSteps_mono (RatQ.abs x) h)
      rw [hd]
      have hc := cosPartialQ_cauchy x n (Nat.le_refl _) d
      have hadd := RatQ.add_le_add_right (RatQ.invNat_nonneg (Nat.succ_pos m)) (RatQ.invNat (n + 1))
      rw [RatQ.zero_add] at hadd
      exact RatQ.le_trans hc hadd

def sinRegQ (x : RatQ) : RegReal where
  approx k := sinPartialQ x (trigSteps (RatQ.abs x) k)
  regular m n := by
    rcases Nat.le_total m n with h | h
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (trigSteps_mono (RatQ.abs x) h)
      rw [RatQ.abs_sub_comm, hd]
      have hc := sinPartialQ_cauchy x m (Nat.le_refl _) d
      have hadd := RatQ.add_le_add_left (RatQ.invNat_nonneg (Nat.succ_pos n)) (RatQ.invNat (m + 1))
      rw [RatQ.add_zero] at hadd
      exact RatQ.le_trans hc hadd
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (trigSteps_mono (RatQ.abs x) h)
      rw [hd]
      have hc := sinPartialQ_cauchy x n (Nat.le_refl _) d
      have hadd := RatQ.add_le_add_right (RatQ.invNat_nonneg (Nat.succ_pos m)) (RatQ.invNat (n + 1))
      rw [RatQ.zero_add] at hadd
      exact RatQ.le_trans hc hadd

def cosQ (x : RatQ) : CReal := CReal.mk (cosRegQ x)
def sinQ (x : RatQ) : CReal := CReal.mk (sinRegQ x)

/-! ### Part 4: Cauchy product identity & angle-addition theorems on `RatQ` -/

def cauchyTerm (a b : Nat → RatQ) (n : Nat) : RatQ :=
  sumN (fun i => a i * b (n - i)) (n + 1)

theorem sumN_lower_triangle (a b : Nat → RatQ) : ∀ N : Nat,
    sumN (fun i => sumN (fun j => a i * b j) (N - i)) N = sumN (cauchyTerm a b) N
  | 0 => rfl
  | N + 1 => by
    have ih := sumN_lower_triangle a b N
    rw [sumN_succ (cauchyTerm a b) N, ← ih, sumN_succ]
    have hsplit : sumN (fun i => sumN (fun j => a i * b j) (N + 1 - i)) N =
        sumN (fun i => sumN (fun j => a i * b j) (N - i)) N +
        sumN (fun i => a i * b (N - i)) N := by
      rw [← sumN_add]
      apply sumN_congr
      intro i hi
      have hsub : N + 1 - i = (N - i) + 1 := by omega
      rw [hsub, sumN_succ]
    have hlast : sumN (fun j => a N * b j) (N + 1 - N) = a N * b 0 := by
      have h1 : N + 1 - N = 1 := by omega
      rw [h1, sumN_succ, sumN_zero, RatQ.zero_add]
    rw [hsplit, hlast, RatQ.add_assoc]
    congr 1
    unfold cauchyTerm
    rw [sumN_succ, Nat.sub_self]

theorem sumN_mul_eq_cauchy_add_rem (a b : Nat → RatQ) (N : Nat) :
    sumN a N * sumN b N =
      sumN (cauchyTerm a b) N +
      sumN (fun i => sumN (fun k => a i * b (N - i + k)) i) N := by
  have hprod : sumN a N * sumN b N = sumN (fun i => sumN (fun j => a i * b j) N) N := by
    rw [← sumN_mul_right]
    apply sumN_congr
    intro i _
    rw [← sumN_mul_left]
  rw [hprod, ← sumN_lower_triangle a b N, ← sumN_add]
  apply sumN_congr
  intro i hi
  have hN : N = (N - i) + i := by omega
  conv => lhs; rw [hN]
  exact sumN_add_split (fun j => a i * b j) (N - i) i

theorem sumN_mul_le_cauchy_double {u v : Nat → RatQ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (N : Nat) : sumN u N * sumN v N ≤ sumN (cauchyTerm u v) (2 * N) := by
  rw [← sumN_lower_triangle u v (2 * N)]
  have hprod : sumN u N * sumN v N = sumN (fun i => sumN (fun j => u i * v j) N) N := by
    rw [← sumN_mul_right]
    apply sumN_congr
    intro i _
    rw [← sumN_mul_left]
  rw [hprod]
  have hstep1 : sumN (fun i => sumN (fun j => u i * v j) N) N ≤
      sumN (fun i => sumN (fun j => u i * v j) (2 * N - i)) N := by
    apply sumN_le
    intro i hi
    exact sumN_le_of_le (by omega) (fun j _ => RatQ.mul_nonneg (hu i) (hv j))
  have hstep2 : sumN (fun i => sumN (fun j => u i * v j) (2 * N - i)) N ≤
      sumN (fun i => sumN (fun j => u i * v j) (2 * N - i)) (2 * N) :=
    sumN_le_of_le (by omega) (fun i _ => sumN_nonneg (fun j _ => RatQ.mul_nonneg (hu i) (hv j)))
  exact RatQ.le_trans hstep1 hstep2

theorem abs_mul_sub_cauchy_le (a b : Nat → RatQ) (N : Nat) :
    RatQ.abs (sumN a N * sumN b N - sumN (cauchyTerm a b) N) ≤
      sumN (fun k => cauchyTerm (fun i => RatQ.abs (a i)) (fun j => RatQ.abs (b j)) (N + k)) N := by
  rw [sumN_mul_eq_cauchy_add_rem a b N, RatQ.add_comm (sumN (cauchyTerm a b) N), RatQ.add_sub_cancel]
  let ua := fun i => RatQ.abs (a i)
  let vb := fun j => RatQ.abs (b j)
  have h1 : RatQ.abs (sumN (fun i => sumN (fun k => a i * b (N - i + k)) i) N) ≤
      sumN (fun i => sumN (fun k => ua i * vb (N - i + k)) i) N := by
    refine RatQ.le_trans (abs_sumN_le _ N) (sumN_le fun i _ => ?_)
    refine RatQ.le_trans (abs_sumN_le _ i) (sumN_le fun k _ => ?_)
    rw [RatQ.abs_mul]; exact RatQ.le_refl _
  have hrem_eq : sumN (fun i => sumN (fun k => ua i * vb (N - i + k)) i) N =
      sumN ua N * sumN vb N - sumN (cauchyTerm ua vb) N := by
    rw [sumN_mul_eq_cauchy_add_rem ua vb N, RatQ.add_comm (sumN (cauchyTerm ua vb) N),
        RatQ.add_sub_cancel]
  have h2 := sumN_mul_le_cauchy_double (fun i => RatQ.abs_nonneg (a i))
    (fun j => RatQ.abs_nonneg (b j)) N
  have h2N : 2 * N = N + N := by omega
  rw [h2N, sumN_add_split] at h2
  have h3 := RatQ.add_le_add_right h2 (-sumN (cauchyTerm ua vb) N)
  rw [RatQ.add_comm (sumN (cauchyTerm ua vb) N)] at h3
  change sumN ua N * sumN vb N - sumN (cauchyTerm ua vb) N ≤
      (sumN (fun k => cauchyTerm ua vb (N + k)) N + sumN (cauchyTerm ua vb) N) -
        sumN (cauchyTerm ua vb) N at h3
  rw [RatQ.add_sub_cancel] at h3
  exact RatQ.le_trans h1 (by rw [hrem_eq]; exact h3)

theorem cosTermQ_cauchy (x y : RatQ) (n : Nat) :
    cauchyTerm (cosTermQ x) (cosTermQ y) n - cauchyTerm (sinTermQ x) (sinTermQ y) n =
      cosTermQ (x + y) n := by
  unfold cauchyTerm cosTermQ sinTermQ
  rw [← sumN_sub, expTerm_binomial, ← sumN_mul_left]
  apply sumN_congr
  intro i hi
  have hsub : i + (n - i) = n := by omega
  calc (RatQ.ofInt (trigCoefCos i) * expTerm x i) * (RatQ.ofInt (trigCoefCos (n - i)) * expTerm y (n - i)) -
        (RatQ.ofInt (trigCoefSin i) * expTerm x i) * (RatQ.ofInt (trigCoefSin (n - i)) * expTerm y (n - i))
      = (RatQ.ofInt (trigCoefCos i) * RatQ.ofInt (trigCoefCos (n - i)) -
          RatQ.ofInt (trigCoefSin i) * RatQ.ofInt (trigCoefSin (n - i))) *
        (expTerm x i * expTerm y (n - i)) := by
          rw [RatQ.sub_mul]
          congr 1 <;> simp only [RatQ.mul_assoc, RatQ.mul_left_comm]
    _ = RatQ.ofInt (trigCoefCos i * trigCoefCos (n - i) - trigCoefSin i * trigCoefSin (n - i)) *
        (expTerm x i * expTerm y (n - i)) := by
          rw [RatQ.ofInt_sub, RatQ.ofInt_mul, RatQ.ofInt_mul]
    _ = RatQ.ofInt (trigCoefCos n) * (expTerm x i * expTerm y (n - i)) := by
          rw [trigCoef_cos_add, hsub]

theorem sinTermQ_cauchy (x y : RatQ) (n : Nat) :
    cauchyTerm (sinTermQ x) (cosTermQ y) n + cauchyTerm (cosTermQ x) (sinTermQ y) n =
      sinTermQ (x + y) n := by
  unfold cauchyTerm cosTermQ sinTermQ
  rw [← sumN_add, expTerm_binomial, ← sumN_mul_left]
  apply sumN_congr
  intro i hi
  have hsub : i + (n - i) = n := by omega
  calc (RatQ.ofInt (trigCoefSin i) * expTerm x i) * (RatQ.ofInt (trigCoefCos (n - i)) * expTerm y (n - i)) +
        (RatQ.ofInt (trigCoefCos i) * expTerm x i) * (RatQ.ofInt (trigCoefSin (n - i)) * expTerm y (n - i))
      = (RatQ.ofInt (trigCoefSin i) * RatQ.ofInt (trigCoefCos (n - i)) +
          RatQ.ofInt (trigCoefCos i) * RatQ.ofInt (trigCoefSin (n - i))) *
        (expTerm x i * expTerm y (n - i)) := by
          rw [RatQ.add_mul]
          congr 1 <;> simp only [RatQ.mul_assoc, RatQ.mul_left_comm]
    _ = RatQ.ofInt (trigCoefSin i * trigCoefCos (n - i) + trigCoefCos i * trigCoefSin (n - i)) *
        (expTerm x i * expTerm y (n - i)) := by
          rw [RatQ.ofInt_add, RatQ.ofInt_mul, RatQ.ofInt_mul]
    _ = RatQ.ofInt (trigCoefSin n) * (expTerm x i * expTerm y (n - i)) := by
          rw [trigCoef_sin_add, hsub]

private theorem abs_cosPartialQ_sub_cosRegQ (x : RatQ) (m : Nat) {N : Nat}
    (hN : trigSteps (RatQ.abs x) m ≤ N) :
    RatQ.abs (cosPartialQ x N - (cosRegQ x).approx m) ≤ RatQ.invNat (m + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  exact cosPartialQ_cauchy x m (Nat.le_refl _) d

private theorem abs_sinPartialQ_sub_sinRegQ (x : RatQ) (m : Nat) {N : Nat}
    (hN : trigSteps (RatQ.abs x) m ≤ N) :
    RatQ.abs (sinPartialQ x N - (sinRegQ x).approx m) ≤ RatQ.invNat (m + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  exact sinPartialQ_cauchy x m (Nat.le_refl _) d

theorem cosQ_add (x y : RatQ) : cosQ (x + y) = cosQ x * cosQ y - sinQ x * sinQ y := by
  apply CReal.sound
  apply RegReal.equiv_of_forall_eps
  intro eps heps
  let r := RatQ.abs x + RatQ.abs y
  have hr : 0 ≤ r := by
    have := RatQ.add_le_add (RatQ.abs_nonneg x) (RatQ.abs_nonneg y)
    rwa [RatQ.add_zero] at this
  let Bcx := RegReal.boundNat (cosRegQ x)
  let Bcy := RegReal.boundNat (cosRegQ y)
  let Bsx := RegReal.boundNat (sinRegQ x)
  let Bsy := RegReal.boundNat (sinRegQ y)
  let K1 := Nat.max Bcx Bcy
  let K2 := Nat.max Bsx Bsy
  let C := 3 + 4 * K1 + 4 * K2 + 2 * (Bcy + Bcx + Bsy + Bsx) + 8
  let M := RatQ.ceilNat (RatQ.ofNat C / eps)
  refine ⟨M, ?_⟩
  intro m hm
  let N := Nat.max (Nat.max (trigSteps (RatQ.abs (x + y)) m) (trigSteps r m))
    (Nat.max (trigSteps (RatQ.abs x) m) (trigSteps (RatQ.abs y) m))
  have hN_xy : trigSteps (RatQ.abs (x + y)) m ≤ N :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hN_r : trigSteps r m ≤ N :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hN_x : trigSteps (RatQ.abs x) m ≤ N :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hN_y : trigSteps (RatQ.abs y) m ≤ N :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  -- Compare cosPartialQ (x + y) N with cosPartialQ x N * cosPartialQ y N - sinPartialQ x N * sinPartialQ y N
  have hcauchy_diff : RatQ.abs ((cosPartialQ x N * cosPartialQ y N - sinPartialQ x N * sinPartialQ y N) -
      cosPartialQ (x + y) N) ≤ RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
    have hsum_eq : cosPartialQ (x + y) N =
        sumN (cauchyTerm (cosTermQ x) (cosTermQ y)) N -
        sumN (cauchyTerm (sinTermQ x) (sinTermQ y)) N := by
      unfold cosPartialQ
      rw [← sumN_sub]
      exact sumN_congr (fun n _ => (cosTermQ_cauchy x y n).symm)
    rw [hsum_eq]
    rw [sub_sub_sub_comm]
    have htri : RatQ.abs ((cosPartialQ x N * cosPartialQ y N - sumN (cauchyTerm (cosTermQ x) (cosTermQ y)) N) -
        (sinPartialQ x N * sinPartialQ y N - sumN (cauchyTerm (sinTermQ x) (sinTermQ y)) N)) ≤
        RatQ.abs (cosPartialQ x N * cosPartialQ y N - sumN (cauchyTerm (cosTermQ x) (cosTermQ y)) N) +
        RatQ.abs (sinPartialQ x N * sinPartialQ y N - sumN (cauchyTerm (sinTermQ x) (sinTermQ y)) N) := by
      rw [RatQ.sub_eq_add_neg]
      have h := RatQ.abs_add_le
        (cosPartialQ x N * cosPartialQ y N - sumN (cauchyTerm (cosTermQ x) (cosTermQ y)) N)
        (-(sinPartialQ x N * sinPartialQ y N - sumN (cauchyTerm (sinTermQ x) (sinTermQ y)) N))
      rwa [RatQ.abs_neg] at h
    have hbound_c : RatQ.abs (cosPartialQ x N * cosPartialQ y N - sumN (cauchyTerm (cosTermQ x) (cosTermQ y)) N) ≤
        RatQ.invNat (m + 1) := by
      refine RatQ.le_trans (abs_mul_sub_cauchy_le (cosTermQ x) (cosTermQ y) N) ?_
      have hle : sumN (fun k => cauchyTerm (fun i => RatQ.abs (cosTermQ x i))
          (fun j => RatQ.abs (cosTermQ y j)) (N + k)) N ≤
          sumN (fun k => expTerm r (N + k)) N := by
        apply sumN_le; intro k _
        rw [expTerm_binomial]
        apply sumN_le; intro i _
        exact RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) (abs_cosTermQ_le x i)
          (RatQ.abs_nonneg _) (abs_cosTermQ_le y (N + k - i))
      exact RatQ.le_trans hle (sumN_expTerm_from_trigSteps_le hr m hN_r N)
    have hbound_s : RatQ.abs (sinPartialQ x N * sinPartialQ y N - sumN (cauchyTerm (sinTermQ x) (sinTermQ y)) N) ≤
        RatQ.invNat (m + 1) := by
      refine RatQ.le_trans (abs_mul_sub_cauchy_le (sinTermQ x) (sinTermQ y) N) ?_
      have hle : sumN (fun k => cauchyTerm (fun i => RatQ.abs (sinTermQ x i))
          (fun j => RatQ.abs (sinTermQ y j)) (N + k)) N ≤
          sumN (fun k => expTerm r (N + k)) N := by
        apply sumN_le; intro k _
        rw [expTerm_binomial]
        apply sumN_le; intro i _
        exact RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) (abs_sinTermQ_le x i)
          (RatQ.abs_nonneg _) (abs_sinTermQ_le y (N + k - i))
      exact RatQ.le_trans hle (sumN_expTerm_from_trigSteps_le hr m hN_r N)
    have h2 : RatQ.invNat (m + 1) + RatQ.invNat (m + 1) = RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
      have h2eq : RatQ.ofNat 2 = 1 + 1 := by decide
      rw [h2eq, RatQ.add_mul, RatQ.one_mul]
    exact RatQ.le_trans htri (by rw [← h2]; exact RatQ.add_le_add hbound_c hbound_s)
  -- Bound difference between partial-N products and RegReal.approx m products
  have hcx_err := abs_cosPartialQ_sub_cosRegQ x m hN_x
  have hcy_err := abs_cosPartialQ_sub_cosRegQ y m hN_y
  have hsx_err := abs_sinPartialQ_sub_sinRegQ x m hN_x
  have hsy_err := abs_sinPartialQ_sub_sinRegQ y m hN_y
  have hcxy_err := abs_cosPartialQ_sub_cosRegQ (x + y) m hN_xy
  have hinv_le1 : RatQ.invNat (m + 1) ≤ 1 := by
    have h1 := RatQ.invNat_le_invNat (m := 1) (n := m + 1) (by omega) (by omega)
    have h1eq : RatQ.invNat 1 = 1 := by rw [RatQ.invNat_eq_one_div 1 (by omega)]; exact div_ofNat_one 1
    rwa [h1eq] at h1
  have hcxN_bd : RatQ.abs (cosPartialQ x N) ≤ RatQ.ofNat (Bcx + 1) := by
    have h1 : RatQ.abs (cosPartialQ x N) ≤
        RatQ.abs (cosPartialQ x N - (cosRegQ x).approx m) + RatQ.abs ((cosRegQ x).approx m) := by
      conv => lhs; rw [← RatQ.sub_add_cancel (cosPartialQ x N) ((cosRegQ x).approx m)]
      exact RatQ.abs_add_le _ _
    rw [RatQ.ofNat_add, RatQ.add_comm]
    exact RatQ.le_trans h1 (RatQ.add_le_add (RatQ.le_trans hcx_err hinv_le1) (RegReal.abs_approx_le_boundNat (cosRegQ x) m))
  have hsxN_bd : RatQ.abs (sinPartialQ x N) ≤ RatQ.ofNat (Bsx + 1) := by
    have h1 : RatQ.abs (sinPartialQ x N) ≤
        RatQ.abs (sinPartialQ x N - (sinRegQ x).approx m) + RatQ.abs ((sinRegQ x).approx m) := by
      conv => lhs; rw [← RatQ.sub_add_cancel (sinPartialQ x N) ((sinRegQ x).approx m)]
      exact RatQ.abs_add_le _ _
    rw [RatQ.ofNat_add, RatQ.add_comm]
    exact RatQ.le_trans h1 (RatQ.add_le_add (RatQ.le_trans hsx_err hinv_le1) (RegReal.abs_approx_le_boundNat (sinRegQ x) m))
  have hprod_c : RatQ.abs (cosPartialQ x N * cosPartialQ y N - (cosRegQ x).approx m * (cosRegQ y).approx m) ≤
      RatQ.ofNat (Bcy + Bcx + 1) * RatQ.invNat (m + 1) := by
    have hsplit : cosPartialQ x N * cosPartialQ y N - (cosRegQ x).approx m * (cosRegQ y).approx m =
        cosPartialQ x N * (cosPartialQ y N - (cosRegQ y).approx m) +
        (cosPartialQ x N - (cosRegQ x).approx m) * (cosRegQ y).approx m := by
      rw [RatQ.mul_sub, RatQ.sub_mul, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
          RatQ.add_assoc, ← RatQ.add_assoc (-(cosPartialQ x N * (cosRegQ y).approx m)),
          RatQ.neg_add_cancel, RatQ.zero_add]
    rw [hsplit]
    have htri := RatQ.abs_add_le
      (cosPartialQ x N * (cosPartialQ y N - (cosRegQ y).approx m))
      ((cosPartialQ x N - (cosRegQ x).approx m) * (cosRegQ y).approx m)
    rw [RatQ.abs_mul, RatQ.abs_mul] at htri
    have ht1 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hcxN_bd (RatQ.abs_nonneg _) hcy_err
    have ht2 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hcx_err (RatQ.abs_nonneg _)
      (RegReal.abs_approx_le_boundNat (cosRegQ y) m)
    have hsum : RatQ.ofNat (Bcx + 1) * RatQ.invNat (m + 1) + RatQ.invNat (m + 1) * RatQ.ofNat Bcy =
        RatQ.ofNat (Bcy + Bcx + 1) * RatQ.invNat (m + 1) := by
      rw [RatQ.mul_comm (RatQ.invNat (m + 1)) (RatQ.ofNat Bcy), ← RatQ.add_mul, ← RatQ.ofNat_add]
      have he : Bcx + 1 + Bcy = Bcy + Bcx + 1 := by omega
      rw [he]
    exact RatQ.le_trans (RatQ.le_trans htri (RatQ.add_le_add ht1 ht2)) (RatQ.le_of_eq hsum)
  have hprod_s : RatQ.abs (sinPartialQ x N * sinPartialQ y N - (sinRegQ x).approx m * (sinRegQ y).approx m) ≤
      RatQ.ofNat (Bsy + Bsx + 1) * RatQ.invNat (m + 1) := by
    have hsplit : sinPartialQ x N * sinPartialQ y N - (sinRegQ x).approx m * (sinRegQ y).approx m =
        sinPartialQ x N * (sinPartialQ y N - (sinRegQ y).approx m) +
        (sinPartialQ x N - (sinRegQ x).approx m) * (sinRegQ y).approx m := by
      rw [RatQ.mul_sub, RatQ.sub_mul, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
          RatQ.add_assoc, ← RatQ.add_assoc (-(sinPartialQ x N * (sinRegQ y).approx m)),
          RatQ.neg_add_cancel, RatQ.zero_add]
    rw [hsplit]
    have htri := RatQ.abs_add_le
      (sinPartialQ x N * (sinPartialQ y N - (sinRegQ y).approx m))
      ((sinPartialQ x N - (sinRegQ x).approx m) * (sinRegQ y).approx m)
    rw [RatQ.abs_mul, RatQ.abs_mul] at htri
    have ht1 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hsxN_bd (RatQ.abs_nonneg _) hsy_err
    have ht2 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hsx_err (RatQ.abs_nonneg _)
      (RegReal.abs_approx_le_boundNat (sinRegQ y) m)
    have hsum : RatQ.ofNat (Bsx + 1) * RatQ.invNat (m + 1) + RatQ.invNat (m + 1) * RatQ.ofNat Bsy =
        RatQ.ofNat (Bsy + Bsx + 1) * RatQ.invNat (m + 1) := by
      rw [RatQ.mul_comm (RatQ.invNat (m + 1)) (RatQ.ofNat Bsy), ← RatQ.add_mul, ← RatQ.ofNat_add]
      have he : Bsx + 1 + Bsy = Bsy + Bsx + 1 := by omega
      rw [he]
    exact RatQ.le_trans (RatQ.le_trans htri (RatQ.add_le_add ht1 ht2)) (RatQ.le_of_eq hsum)
  -- Connect RHS RegReal.sub (mul (cosRegQ x) (cosRegQ y)) (mul (sinRegQ x) (sinRegQ y))
  have hrhs_app : RatQ.abs ((RegReal.sub (RegReal.mul (cosRegQ x) (cosRegQ y))
        (RegReal.mul (sinRegQ x) (sinRegQ y))).approx m -
      ((cosRegQ x).approx m * (cosRegQ y).approx m - (sinRegQ x).approx m * (sinRegQ y).approx m)) ≤
      RatQ.ofNat (3 + 4 * K1 + 4 * K2) * RatQ.invNat (m + 1) := by
    have hsub_app := RegReal.approx_add_sub_le (RegReal.mul (cosRegQ x) (cosRegQ y))
      (RegReal.neg (RegReal.mul (sinRegQ x) (sinRegQ y))) m
    have hm1 := RegReal.approx_mul_sub_le (cosRegQ x) (cosRegQ y) m
    have hm2 := RegReal.approx_mul_sub_le (sinRegQ x) (sinRegQ y) m
    have htri := RatQ.abs_sub_le
      ((RegReal.sub (RegReal.mul (cosRegQ x) (cosRegQ y)) (RegReal.mul (sinRegQ x) (sinRegQ y))).approx m)
      ((RegReal.mul (cosRegQ x) (cosRegQ y)).approx m + -(RegReal.mul (sinRegQ x) (sinRegQ y)).approx m)
      ((cosRegQ x).approx m * (cosRegQ y).approx m - (sinRegQ x).approx m * (sinRegQ y).approx m)
    have hmid_eq : ((RegReal.mul (cosRegQ x) (cosRegQ y)).approx m + -(RegReal.mul (sinRegQ x) (sinRegQ y)).approx m) -
        ((cosRegQ x).approx m * (cosRegQ y).approx m - (sinRegQ x).approx m * (sinRegQ y).approx m) =
        ((RegReal.mul (cosRegQ x) (cosRegQ y)).approx m - (cosRegQ x).approx m * (cosRegQ y).approx m) -
        ((RegReal.mul (sinRegQ x) (sinRegQ y)).approx m - (sinRegQ x).approx m * (sinRegQ y).approx m) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
          RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_add, RatQ.neg_neg]
      simp only [RatQ.add_assoc, RatQ.add_left_comm]
    rw [hmid_eq] at htri
    have hmid_bd : RatQ.abs (((RegReal.mul (cosRegQ x) (cosRegQ y)).approx m - (cosRegQ x).approx m * (cosRegQ y).approx m) -
        ((RegReal.mul (sinRegQ x) (sinRegQ y)).approx m - (sinRegQ x).approx m * (sinRegQ y).approx m)) ≤
        RatQ.ofNat (4 * K1 + 4 * K2) * RatQ.invNat (m + 1) := by
      rw [RatQ.sub_eq_add_neg]
      have h1 := RatQ.abs_add_le
        ((RegReal.mul (cosRegQ x) (cosRegQ y)).approx m - (cosRegQ x).approx m * (cosRegQ y).approx m)
        (-((RegReal.mul (sinRegQ x) (sinRegQ y)).approx m - (sinRegQ x).approx m * (sinRegQ y).approx m))
      rw [RatQ.abs_neg] at h1
      have h2 := RatQ.add_le_add hm1 hm2
      rw [← RatQ.add_mul, ← RatQ.ofNat_add] at h2
      exact RatQ.le_trans h1 h2
    have htot := RatQ.add_le_add hsub_app hmid_bd
    rw [← RatQ.add_mul, ← RatQ.ofNat_add] at htot
    have he : 3 + (4 * K1 + 4 * K2) = 3 + 4 * K1 + 4 * K2 := by omega
    rw [he] at htot
    exact RatQ.le_trans htri htot
  -- Combine all four pieces by triangle inequality
  have hstep_a : RatQ.abs ((cosRegQ (x + y)).approx m -
      ((cosRegQ x).approx m * (cosRegQ y).approx m - (sinRegQ x).approx m * (sinRegQ y).approx m)) ≤
      RatQ.ofNat (2 * (Bcy + Bcx + Bsy + Bsx) + 8) * RatQ.invNat (m + 1) := by
    have htri1 := RatQ.abs_sub_le ((cosRegQ (x + y)).approx m) (cosPartialQ (x + y) N)
      ((cosRegQ x).approx m * (cosRegQ y).approx m - (sinRegQ x).approx m * (sinRegQ y).approx m)
    have htri2 := RatQ.abs_sub_le (cosPartialQ (x + y) N)
      (cosPartialQ x N * cosPartialQ y N - sinPartialQ x N * sinPartialQ y N)
      ((cosRegQ x).approx m * (cosRegQ y).approx m - (sinRegQ x).approx m * (sinRegQ y).approx m)
    have hdiff_prod : RatQ.abs ((cosPartialQ x N * cosPartialQ y N - sinPartialQ x N * sinPartialQ y N) -
        ((cosRegQ x).approx m * (cosRegQ y).approx m - (sinRegQ x).approx m * (sinRegQ y).approx m)) ≤
        RatQ.ofNat (Bcy + Bcx + 1 + (Bsy + Bsx + 1)) * RatQ.invNat (m + 1) := by
      rw [sub_sub_sub_comm, RatQ.sub_eq_add_neg]
      have h1 := RatQ.abs_add_le
        (cosPartialQ x N * cosPartialQ y N - (cosRegQ x).approx m * (cosRegQ y).approx m)
        (-(sinPartialQ x N * sinPartialQ y N - (sinRegQ x).approx m * (sinRegQ y).approx m))
      rw [RatQ.abs_neg] at h1
      have h2 := RatQ.add_le_add hprod_c hprod_s
      rw [← RatQ.add_mul, ← RatQ.ofNat_add] at h2
      exact RatQ.le_trans h1 h2
    have hxy_1 : RatQ.abs ((cosRegQ (x + y)).approx m - cosPartialQ (x + y) N) ≤
        RatQ.ofNat 1 * RatQ.invNat (m + 1) := by
      rw [RatQ.abs_sub_comm]
      change RatQ.abs (cosPartialQ (x + y) N - (cosRegQ (x + y)).approx m) ≤ 1 * RatQ.invNat (m + 1)
      rw [RatQ.one_mul]
      exact hcxy_err
    have hcauchy_flip : RatQ.abs (cosPartialQ (x + y) N -
        (cosPartialQ x N * cosPartialQ y N - sinPartialQ x N * sinPartialQ y N)) ≤
        RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
      rw [RatQ.abs_sub_comm]
      exact hcauchy_diff
    have hsum1 : RatQ.abs (cosPartialQ (x + y) N -
        ((cosRegQ x).approx m * (cosRegQ y).approx m - (sinRegQ x).approx m * (sinRegQ y).approx m)) ≤
        RatQ.ofNat (2 + (Bcy + Bcx + 1 + (Bsy + Bsx + 1))) * RatQ.invNat (m + 1) := by
      have ha := RatQ.add_le_add hcauchy_flip hdiff_prod
      rw [← RatQ.add_mul, ← RatQ.ofNat_add] at ha
      exact RatQ.le_trans htri2 ha
    have hsum2 : RatQ.abs ((cosRegQ (x + y)).approx m -
        ((cosRegQ x).approx m * (cosRegQ y).approx m - (sinRegQ x).approx m * (sinRegQ y).approx m)) ≤
        RatQ.ofNat (1 + (2 + (Bcy + Bcx + 1 + (Bsy + Bsx + 1)))) * RatQ.invNat (m + 1) := by
      have ha := RatQ.add_le_add hxy_1 hsum1
      rw [← RatQ.add_mul, ← RatQ.ofNat_add] at ha
      exact RatQ.le_trans htri1 ha
    have hleC : 1 + (2 + (Bcy + Bcx + 1 + (Bsy + Bsx + 1))) ≤ 2 * (Bcy + Bcx + Bsy + Bsx) + 8 := by omega
    exact RatQ.le_trans hsum2
      (RatQ.mul_le_mul_of_nonneg_right (RatQ.ofNat_le_ofNat hleC) (RatQ.invNat_nonneg (Nat.succ_pos m)))
  have htri_fin := RatQ.abs_sub_le ((cosRegQ (x + y)).approx m)
    ((cosRegQ x).approx m * (cosRegQ y).approx m - (sinRegQ x).approx m * (sinRegQ y).approx m)
    ((RegReal.sub (RegReal.mul (cosRegQ x) (cosRegQ y)) (RegReal.mul (sinRegQ x) (sinRegQ y))).approx m)
  rw [RatQ.abs_sub_comm ((cosRegQ x).approx m * (cosRegQ y).approx m - (sinRegQ x).approx m * (sinRegQ y).approx m)] at htri_fin
  have hsum_fin := RatQ.add_le_add hstep_a hrhs_app
  rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hsum_fin
  have hCeq : 2 * (Bcy + Bcx + Bsy + Bsx) + 8 + (3 + 4 * K1 + 4 * K2) = C := by omega
  rw [hCeq] at hsum_fin
  have hbound : RatQ.ofNat C * RatQ.invNat (m + 1) ≤ eps := by
    rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
        RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
    have hM : RatQ.ofNat C / eps ≤ RatQ.ofNat (m + 1) :=
      RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
    have := (RatQ.div_le_iff heps).mp hM
    rwa [RatQ.mul_comm] at this
  exact RatQ.le_trans (RatQ.le_trans htri_fin hsum_fin) hbound

private theorem sinQ_add_cauchy_diff (x y : RatQ) (m N : Nat)
    (hN_r : trigSteps (RatQ.abs x + RatQ.abs y) m ≤ N) :
    RatQ.abs ((sinPartialQ x N * cosPartialQ y N + cosPartialQ x N * sinPartialQ y N) -
      sinPartialQ (x + y) N) ≤ RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
  have hr : 0 ≤ RatQ.abs x + RatQ.abs y := by
    have := RatQ.add_le_add (RatQ.abs_nonneg x) (RatQ.abs_nonneg y)
    rwa [RatQ.add_zero] at this
  have hsum_eq : sinPartialQ (x + y) N =
      sumN (cauchyTerm (sinTermQ x) (cosTermQ y)) N +
      sumN (cauchyTerm (cosTermQ x) (sinTermQ y)) N := by
    unfold sinPartialQ
    rw [← sumN_add]
    exact sumN_congr (fun n _ => (sinTermQ_cauchy x y n).symm)
  rw [hsum_eq, add_sub_add_comm]
  have htri := RatQ.abs_add_le
    (sinPartialQ x N * cosPartialQ y N - sumN (cauchyTerm (sinTermQ x) (cosTermQ y)) N)
    (cosPartialQ x N * sinPartialQ y N - sumN (cauchyTerm (cosTermQ x) (sinTermQ y)) N)
  have hbound1 : RatQ.abs (sinPartialQ x N * cosPartialQ y N - sumN (cauchyTerm (sinTermQ x) (cosTermQ y)) N) ≤
      RatQ.invNat (m + 1) := by
    refine RatQ.le_trans (abs_mul_sub_cauchy_le (sinTermQ x) (cosTermQ y) N) ?_
    have hle : sumN (fun k => cauchyTerm (fun i => RatQ.abs (sinTermQ x i))
        (fun j => RatQ.abs (cosTermQ y j)) (N + k)) N ≤
        sumN (fun k => expTerm (RatQ.abs x + RatQ.abs y) (N + k)) N := by
      apply sumN_le; intro k _
      rw [expTerm_binomial]
      apply sumN_le; intro i _
      exact RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) (abs_sinTermQ_le x i)
        (RatQ.abs_nonneg _) (abs_cosTermQ_le y (N + k - i))
    exact RatQ.le_trans hle (sumN_expTerm_from_trigSteps_le hr m hN_r N)
  have hbound2 : RatQ.abs (cosPartialQ x N * sinPartialQ y N - sumN (cauchyTerm (cosTermQ x) (sinTermQ y)) N) ≤
      RatQ.invNat (m + 1) := by
    refine RatQ.le_trans (abs_mul_sub_cauchy_le (cosTermQ x) (sinTermQ y) N) ?_
    have hle : sumN (fun k => cauchyTerm (fun i => RatQ.abs (cosTermQ x i))
        (fun j => RatQ.abs (sinTermQ y j)) (N + k)) N ≤
        sumN (fun k => expTerm (RatQ.abs x + RatQ.abs y) (N + k)) N := by
      apply sumN_le; intro k _
      rw [expTerm_binomial]
      apply sumN_le; intro i _
      exact RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) (abs_cosTermQ_le x i)
        (RatQ.abs_nonneg _) (abs_sinTermQ_le y (N + k - i))
    exact RatQ.le_trans hle (sumN_expTerm_from_trigSteps_le hr m hN_r N)
  have h2 : RatQ.invNat (m + 1) + RatQ.invNat (m + 1) = RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
    have h2eq : RatQ.ofNat 2 = 1 + 1 := by decide
    rw [h2eq, RatQ.add_mul, RatQ.one_mul]
  exact RatQ.le_trans htri (by rw [← h2]; exact RatQ.add_le_add hbound1 hbound2)

theorem sinQ_add (x y : RatQ) : sinQ (x + y) = sinQ x * cosQ y + cosQ x * sinQ y := by
  apply CReal.sound
  apply RegReal.equiv_of_forall_eps
  intro eps heps
  let r := RatQ.abs x + RatQ.abs y
  let Bcx := RegReal.boundNat (cosRegQ x)
  let Bcy := RegReal.boundNat (cosRegQ y)
  let Bsx := RegReal.boundNat (sinRegQ x)
  let Bsy := RegReal.boundNat (sinRegQ y)
  let K1 := Nat.max Bsx Bcy
  let K2 := Nat.max Bcx Bsy
  let C := 3 + 4 * K1 + 4 * K2 + 2 * (Bcy + Bcx + Bsy + Bsx) + 8
  let M := RatQ.ceilNat (RatQ.ofNat C / eps)
  refine ⟨M, ?_⟩
  intro m hm
  let N := Nat.max (Nat.max (trigSteps (RatQ.abs (x + y)) m) (trigSteps r m))
    (Nat.max (trigSteps (RatQ.abs x) m) (trigSteps (RatQ.abs y) m))
  have hN_xy : trigSteps (RatQ.abs (x + y)) m ≤ N :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hN_r : trigSteps r m ≤ N :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hN_x : trigSteps (RatQ.abs x) m ≤ N :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hN_y : trigSteps (RatQ.abs y) m ≤ N :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hcauchy_diff := sinQ_add_cauchy_diff x y m N hN_r
  have hcx_err := abs_cosPartialQ_sub_cosRegQ x m hN_x
  have hcy_err := abs_cosPartialQ_sub_cosRegQ y m hN_y
  have hsx_err := abs_sinPartialQ_sub_sinRegQ x m hN_x
  have hsy_err := abs_sinPartialQ_sub_sinRegQ y m hN_y
  have hsxy_err := abs_sinPartialQ_sub_sinRegQ (x + y) m hN_xy
  have hinv_le1 : RatQ.invNat (m + 1) ≤ 1 := by
    have h1 := RatQ.invNat_le_invNat (m := 1) (n := m + 1) (by omega) (by omega)
    have h1eq : RatQ.invNat 1 = 1 := by rw [RatQ.invNat_eq_one_div 1 (by omega)]; exact div_ofNat_one 1
    rwa [h1eq] at h1
  have hcxN_bd : RatQ.abs (cosPartialQ x N) ≤ RatQ.ofNat (Bcx + 1) := by
    have h1 : RatQ.abs (cosPartialQ x N) ≤
        RatQ.abs (cosPartialQ x N - (cosRegQ x).approx m) + RatQ.abs ((cosRegQ x).approx m) := by
      conv => lhs; rw [← RatQ.sub_add_cancel (cosPartialQ x N) ((cosRegQ x).approx m)]
      exact RatQ.abs_add_le _ _
    rw [RatQ.ofNat_add, RatQ.add_comm]
    exact RatQ.le_trans h1 (RatQ.add_le_add (RatQ.le_trans hcx_err hinv_le1) (RegReal.abs_approx_le_boundNat (cosRegQ x) m))
  have hsxN_bd : RatQ.abs (sinPartialQ x N) ≤ RatQ.ofNat (Bsx + 1) := by
    have h1 : RatQ.abs (sinPartialQ x N) ≤
        RatQ.abs (sinPartialQ x N - (sinRegQ x).approx m) + RatQ.abs ((sinRegQ x).approx m) := by
      conv => lhs; rw [← RatQ.sub_add_cancel (sinPartialQ x N) ((sinRegQ x).approx m)]
      exact RatQ.abs_add_le _ _
    rw [RatQ.ofNat_add, RatQ.add_comm]
    exact RatQ.le_trans h1 (RatQ.add_le_add (RatQ.le_trans hsx_err hinv_le1) (RegReal.abs_approx_le_boundNat (sinRegQ x) m))
  have hprod1 : RatQ.abs (sinPartialQ x N * cosPartialQ y N - (sinRegQ x).approx m * (cosRegQ y).approx m) ≤
      RatQ.ofNat (Bcy + Bsx + 1) * RatQ.invNat (m + 1) := by
    have hsplit : sinPartialQ x N * cosPartialQ y N - (sinRegQ x).approx m * (cosRegQ y).approx m =
        sinPartialQ x N * (cosPartialQ y N - (cosRegQ y).approx m) +
        (sinPartialQ x N - (sinRegQ x).approx m) * (cosRegQ y).approx m := by
      rw [RatQ.mul_sub, RatQ.sub_mul, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
          RatQ.add_assoc, ← RatQ.add_assoc (-(sinPartialQ x N * (cosRegQ y).approx m)),
          RatQ.neg_add_cancel, RatQ.zero_add]
    rw [hsplit]
    have htri := RatQ.abs_add_le
      (sinPartialQ x N * (cosPartialQ y N - (cosRegQ y).approx m))
      ((sinPartialQ x N - (sinRegQ x).approx m) * (cosRegQ y).approx m)
    rw [RatQ.abs_mul, RatQ.abs_mul] at htri
    have ht1 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hsxN_bd (RatQ.abs_nonneg _) hcy_err
    have ht2 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hsx_err (RatQ.abs_nonneg _)
      (RegReal.abs_approx_le_boundNat (cosRegQ y) m)
    have hsum : RatQ.ofNat (Bsx + 1) * RatQ.invNat (m + 1) + RatQ.invNat (m + 1) * RatQ.ofNat Bcy =
        RatQ.ofNat (Bcy + Bsx + 1) * RatQ.invNat (m + 1) := by
      rw [RatQ.mul_comm (RatQ.invNat (m + 1)) (RatQ.ofNat Bcy), ← RatQ.add_mul, ← RatQ.ofNat_add]
      have he : Bsx + 1 + Bcy = Bcy + Bsx + 1 := by omega
      rw [he]
    exact RatQ.le_trans (RatQ.le_trans htri (RatQ.add_le_add ht1 ht2)) (RatQ.le_of_eq hsum)
  have hprod2 : RatQ.abs (cosPartialQ x N * sinPartialQ y N - (cosRegQ x).approx m * (sinRegQ y).approx m) ≤
      RatQ.ofNat (Bsy + Bcx + 1) * RatQ.invNat (m + 1) := by
    have hsplit : cosPartialQ x N * sinPartialQ y N - (cosRegQ x).approx m * (sinRegQ y).approx m =
        cosPartialQ x N * (sinPartialQ y N - (sinRegQ y).approx m) +
        (cosPartialQ x N - (cosRegQ x).approx m) * (sinRegQ y).approx m := by
      rw [RatQ.mul_sub, RatQ.sub_mul, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
          RatQ.add_assoc, ← RatQ.add_assoc (-(cosPartialQ x N * (sinRegQ y).approx m)),
          RatQ.neg_add_cancel, RatQ.zero_add]
    rw [hsplit]
    have htri := RatQ.abs_add_le
      (cosPartialQ x N * (sinPartialQ y N - (sinRegQ y).approx m))
      ((cosPartialQ x N - (cosRegQ x).approx m) * (sinRegQ y).approx m)
    rw [RatQ.abs_mul, RatQ.abs_mul] at htri
    have ht1 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hcxN_bd (RatQ.abs_nonneg _) hsy_err
    have ht2 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hcx_err (RatQ.abs_nonneg _)
      (RegReal.abs_approx_le_boundNat (sinRegQ y) m)
    have hsum : RatQ.ofNat (Bcx + 1) * RatQ.invNat (m + 1) + RatQ.invNat (m + 1) * RatQ.ofNat Bsy =
        RatQ.ofNat (Bsy + Bcx + 1) * RatQ.invNat (m + 1) := by
      rw [RatQ.mul_comm (RatQ.invNat (m + 1)) (RatQ.ofNat Bsy), ← RatQ.add_mul, ← RatQ.ofNat_add]
      have he : Bcx + 1 + Bsy = Bsy + Bcx + 1 := by omega
      rw [he]
    exact RatQ.le_trans (RatQ.le_trans htri (RatQ.add_le_add ht1 ht2)) (RatQ.le_of_eq hsum)
  have hrhs_app : RatQ.abs ((RegReal.add (RegReal.mul (sinRegQ x) (cosRegQ y))
        (RegReal.mul (cosRegQ x) (sinRegQ y))).approx m -
      ((sinRegQ x).approx m * (cosRegQ y).approx m + (cosRegQ x).approx m * (sinRegQ y).approx m)) ≤
      RatQ.ofNat (3 + 4 * K1 + 4 * K2) * RatQ.invNat (m + 1) := by
    have hadd_app := RegReal.approx_add_sub_le (RegReal.mul (sinRegQ x) (cosRegQ y))
      (RegReal.mul (cosRegQ x) (sinRegQ y)) m
    have hm1 := RegReal.approx_mul_sub_le (sinRegQ x) (cosRegQ y) m
    have hm2 := RegReal.approx_mul_sub_le (cosRegQ x) (sinRegQ y) m
    have htri := RatQ.abs_sub_le
      ((RegReal.add (RegReal.mul (sinRegQ x) (cosRegQ y)) (RegReal.mul (cosRegQ x) (sinRegQ y))).approx m)
      ((RegReal.mul (sinRegQ x) (cosRegQ y)).approx m + (RegReal.mul (cosRegQ x) (sinRegQ y)).approx m)
      ((sinRegQ x).approx m * (cosRegQ y).approx m + (cosRegQ x).approx m * (sinRegQ y).approx m)
    have hmid_eq : ((RegReal.mul (sinRegQ x) (cosRegQ y)).approx m + (RegReal.mul (cosRegQ x) (sinRegQ y)).approx m) -
        ((sinRegQ x).approx m * (cosRegQ y).approx m + (cosRegQ x).approx m * (sinRegQ y).approx m) =
        ((RegReal.mul (sinRegQ x) (cosRegQ y)).approx m - (sinRegQ x).approx m * (cosRegQ y).approx m) +
        ((RegReal.mul (cosRegQ x) (sinRegQ y)).approx m - (cosRegQ x).approx m * (sinRegQ y).approx m) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
      simp only [RatQ.add_assoc, RatQ.add_left_comm]
    rw [hmid_eq] at htri
    have hmid_bd : RatQ.abs (((RegReal.mul (sinRegQ x) (cosRegQ y)).approx m - (sinRegQ x).approx m * (cosRegQ y).approx m) +
        ((RegReal.mul (cosRegQ x) (sinRegQ y)).approx m - (cosRegQ x).approx m * (sinRegQ y).approx m)) ≤
        RatQ.ofNat (4 * K1 + 4 * K2) * RatQ.invNat (m + 1) := by
      have h1 := RatQ.abs_add_le
        ((RegReal.mul (sinRegQ x) (cosRegQ y)).approx m - (sinRegQ x).approx m * (cosRegQ y).approx m)
        ((RegReal.mul (cosRegQ x) (sinRegQ y)).approx m - (cosRegQ x).approx m * (sinRegQ y).approx m)
      have h2 := RatQ.add_le_add hm1 hm2
      rw [← RatQ.add_mul, ← RatQ.ofNat_add] at h2
      exact RatQ.le_trans h1 h2
    have htot := RatQ.add_le_add hadd_app hmid_bd
    rw [← RatQ.add_mul, ← RatQ.ofNat_add] at htot
    have he : 3 + (4 * K1 + 4 * K2) = 3 + 4 * K1 + 4 * K2 := by omega
    rw [he] at htot
    exact RatQ.le_trans htri htot
  have hstep_a : RatQ.abs ((sinRegQ (x + y)).approx m -
      ((sinRegQ x).approx m * (cosRegQ y).approx m + (cosRegQ x).approx m * (sinRegQ y).approx m)) ≤
      RatQ.ofNat (2 * (Bcy + Bcx + Bsy + Bsx) + 8) * RatQ.invNat (m + 1) := by
    have htri1 := RatQ.abs_sub_le ((sinRegQ (x + y)).approx m) (sinPartialQ (x + y) N)
      ((sinRegQ x).approx m * (cosRegQ y).approx m + (cosRegQ x).approx m * (sinRegQ y).approx m)
    have htri2 := RatQ.abs_sub_le (sinPartialQ (x + y) N)
      (sinPartialQ x N * cosPartialQ y N + cosPartialQ x N * sinPartialQ y N)
      ((sinRegQ x).approx m * (cosRegQ y).approx m + (cosRegQ x).approx m * (sinRegQ y).approx m)
    have hdiff_prod : RatQ.abs ((sinPartialQ x N * cosPartialQ y N + cosPartialQ x N * sinPartialQ y N) -
        ((sinRegQ x).approx m * (cosRegQ y).approx m + (cosRegQ x).approx m * (sinRegQ y).approx m)) ≤
        RatQ.ofNat (Bcy + Bsx + 1 + (Bsy + Bcx + 1)) * RatQ.invNat (m + 1) := by
      rw [add_sub_add_comm]
      have h1 := RatQ.abs_add_le
        (sinPartialQ x N * cosPartialQ y N - (sinRegQ x).approx m * (cosRegQ y).approx m)
        (cosPartialQ x N * sinPartialQ y N - (cosRegQ x).approx m * (sinRegQ y).approx m)
      have h2 := RatQ.add_le_add hprod1 hprod2
      rw [← RatQ.add_mul, ← RatQ.ofNat_add] at h2
      exact RatQ.le_trans h1 h2
    have hsxy_1 : RatQ.abs ((sinRegQ (x + y)).approx m - sinPartialQ (x + y) N) ≤
        RatQ.ofNat 1 * RatQ.invNat (m + 1) := by
      rw [RatQ.abs_sub_comm]
      change RatQ.abs (sinPartialQ (x + y) N - (sinRegQ (x + y)).approx m) ≤ 1 * RatQ.invNat (m + 1)
      rw [RatQ.one_mul]
      exact hsxy_err
    have hcauchy_flip : RatQ.abs (sinPartialQ (x + y) N -
        (sinPartialQ x N * cosPartialQ y N + cosPartialQ x N * sinPartialQ y N)) ≤
        RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
      rw [RatQ.abs_sub_comm]
      exact hcauchy_diff
    have hsum1 : RatQ.abs (sinPartialQ (x + y) N -
        ((sinRegQ x).approx m * (cosRegQ y).approx m + (cosRegQ x).approx m * (sinRegQ y).approx m)) ≤
        RatQ.ofNat (2 + (Bcy + Bsx + 1 + (Bsy + Bcx + 1))) * RatQ.invNat (m + 1) := by
      have ha := RatQ.add_le_add hcauchy_flip hdiff_prod
      rw [← RatQ.add_mul, ← RatQ.ofNat_add] at ha
      exact RatQ.le_trans htri2 ha
    have hsum2 : RatQ.abs ((sinRegQ (x + y)).approx m -
        ((sinRegQ x).approx m * (cosRegQ y).approx m + (cosRegQ x).approx m * (sinRegQ y).approx m)) ≤
        RatQ.ofNat (1 + (2 + (Bcy + Bsx + 1 + (Bsy + Bcx + 1)))) * RatQ.invNat (m + 1) := by
      have ha := RatQ.add_le_add hsxy_1 hsum1
      rw [← RatQ.add_mul, ← RatQ.ofNat_add] at ha
      exact RatQ.le_trans htri1 ha
    have hleC : 1 + (2 + (Bcy + Bsx + 1 + (Bsy + Bcx + 1))) ≤ 2 * (Bcy + Bcx + Bsy + Bsx) + 8 := by omega
    exact RatQ.le_trans hsum2
      (RatQ.mul_le_mul_of_nonneg_right (RatQ.ofNat_le_ofNat hleC) (RatQ.invNat_nonneg (Nat.succ_pos m)))
  have htri_fin := RatQ.abs_sub_le ((sinRegQ (x + y)).approx m)
    ((sinRegQ x).approx m * (cosRegQ y).approx m + (cosRegQ x).approx m * (sinRegQ y).approx m)
    ((RegReal.add (RegReal.mul (sinRegQ x) (cosRegQ y)) (RegReal.mul (cosRegQ x) (sinRegQ y))).approx m)
  rw [RatQ.abs_sub_comm ((sinRegQ x).approx m * (cosRegQ y).approx m + (cosRegQ x).approx m * (sinRegQ y).approx m)] at htri_fin
  have hsum_fin := RatQ.add_le_add hstep_a hrhs_app
  rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hsum_fin
  have hCeq : 2 * (Bcy + Bcx + Bsy + Bsx) + 8 + (3 + 4 * K1 + 4 * K2) = C := by omega
  rw [hCeq] at hsum_fin
  have hbound : RatQ.ofNat C * RatQ.invNat (m + 1) ≤ eps := by
    rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
        RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
    have hM : RatQ.ofNat C / eps ≤ RatQ.ofNat (m + 1) :=
      RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
    have := (RatQ.div_le_iff heps).mp hM
    rwa [RatQ.mul_comm] at this
  exact RatQ.le_trans (RatQ.le_trans htri_fin hsum_fin) hbound

/-! ### Part 5: Zero, parity, Pythagorean identity, and global 3-Lipschitz bound -/

theorem cosTermQ_zero_succ (k : Nat) : cosTermQ 0 (k + 1) = 0 := by
  unfold cosTermQ expTerm
  rw [RatQ.pow_succ, RatQ.mul_zero, RatQ.zero_div, RatQ.mul_zero]

theorem sinTermQ_zero (k : Nat) : sinTermQ 0 k = 0 := by
  cases k with
  | zero =>
    unfold sinTermQ trigCoefSin
    change (0 : RatQ) * expTerm 0 0 = 0
    exact RatQ.zero_mul _
  | succ k => unfold sinTermQ expTerm; rw [RatQ.pow_succ, RatQ.mul_zero, RatQ.zero_div, RatQ.mul_zero]

theorem cosQ_zero : cosQ 0 = 1 := by
  apply CReal.sound
  intro n
  have hpos : 0 < trigSteps (RatQ.abs 0) n := by
    unfold trigSteps
    have h1 : 0 < 2 * (RatQ.ceilNat (expTerm (RatQ.abs 0) (2 * RatQ.ceilNat (RatQ.abs 0))) + 1) * (n + 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) (Nat.succ_pos n)
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hpos)
  change RatQ.abs (cosPartialQ 0 (trigSteps (RatQ.abs 0) n) - 1) ≤ _
  have hval : cosPartialQ 0 (trigSteps (RatQ.abs 0) n) = 1 := by
    unfold cosPartialQ
    have h1 : trigSteps (RatQ.abs 0) n = k + 1 := by omega
    rw [h1, sumN_shift_zero, sumN_eq_zero (fun i _ => cosTermQ_zero_succ i), RatQ.add_zero]
    unfold cosTermQ trigCoefCos; rw [expTerm_zero]; decide
  rw [hval, RatQ.sub_self, RatQ.abs_zero]
  exact RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) (RatQ.invNat_nonneg (Nat.succ_pos n))

theorem sinQ_zero : sinQ 0 = 0 := by
  apply CReal.sound
  intro n
  change RatQ.abs (sinPartialQ 0 (trigSteps (RatQ.abs 0) n) - 0) ≤ _
  have hval : sinPartialQ 0 (trigSteps (RatQ.abs 0) n) = 0 :=
    sumN_eq_zero (fun i _ => sinTermQ_zero i)
  rw [hval, RatQ.sub_self, RatQ.abs_zero]
  exact RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) (RatQ.invNat_nonneg (Nat.succ_pos n))

private theorem neg_pow_even (x : RatQ) : ∀ k : Nat, (-x) ^ (2 * k) = x ^ (2 * k)
  | 0 => rfl
  | k + 1 => by
    have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h1, RatQ.pow_succ, RatQ.pow_succ, RatQ.pow_succ, RatQ.pow_succ, neg_pow_even x k,
        RatQ.mul_neg, RatQ.mul_neg, RatQ.neg_mul, RatQ.neg_neg]

private theorem neg_pow_odd (x : RatQ) (k : Nat) : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := by
  rw [RatQ.pow_succ, RatQ.pow_succ, neg_pow_even x k, RatQ.mul_neg]

theorem cosTermQ_neg (x : RatQ) (k : Nat) : cosTermQ (-x) k = cosTermQ x k := by
  unfold cosTermQ trigCoefCos expTerm
  rcases mod4_cases k with h | h | h | h
  · have hev : k = 2 * (k / 2) := by omega
    conv => lhs; rw [hev, neg_pow_even]; rw [← hev]
  · rw [h]
    change (0 : RatQ) * _ = (0 : RatQ) * _
    rw [RatQ.zero_mul, RatQ.zero_mul]
  · have hev : k = 2 * (k / 2) := by omega
    conv => lhs; rw [hev, neg_pow_even]; rw [← hev]
  · rw [h]
    change (0 : RatQ) * _ = (0 : RatQ) * _
    rw [RatQ.zero_mul, RatQ.zero_mul]

theorem sinTermQ_neg (x : RatQ) (k : Nat) : sinTermQ (-x) k = -sinTermQ x k := by
  unfold sinTermQ trigCoefSin expTerm
  rcases mod4_cases k with h | h | h | h
  · rw [h]
    change (0 : RatQ) * _ = -((0 : RatQ) * _)
    rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.neg_zero]
  · have hodd : k = 2 * (k / 2) + 1 := by omega
    rw [h]
    conv => lhs; rw [hodd, neg_pow_odd]; rw [← hodd]
    change RatQ.ofInt 1 * (-(x ^ k) * RatQ.inv (RatQ.ofNat (fact k))) =
      -(RatQ.ofInt 1 * (x ^ k * RatQ.inv (RatQ.ofNat (fact k))))
    rw [RatQ.neg_mul, RatQ.mul_neg]
  · rw [h]
    change (0 : RatQ) * _ = -((0 : RatQ) * _)
    rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.neg_zero]
  · have hodd : k = 2 * (k / 2) + 1 := by omega
    rw [h]
    conv => lhs; rw [hodd, neg_pow_odd]; rw [← hodd]
    change RatQ.ofInt (-1) * (-(x ^ k) * RatQ.inv (RatQ.ofNat (fact k))) =
      -(RatQ.ofInt (-1) * (x ^ k * RatQ.inv (RatQ.ofNat (fact k))))
    rw [RatQ.neg_mul, RatQ.mul_neg]

theorem cosQ_neg (x : RatQ) : cosQ (-x) = cosQ x := by
  apply CReal.sound
  intro n
  change RatQ.abs (cosPartialQ (-x) (trigSteps (RatQ.abs (-x)) n) -
      cosPartialQ x (trigSteps (RatQ.abs x) n)) ≤ _
  rw [RatQ.abs_neg]
  have heq : cosPartialQ (-x) (trigSteps (RatQ.abs x) n) =
      cosPartialQ x (trigSteps (RatQ.abs x) n) :=
    sumN_congr (fun k _ => cosTermQ_neg x k)
  rw [heq, RatQ.sub_self, RatQ.abs_zero]
  exact RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) (RatQ.invNat_nonneg (Nat.succ_pos n))

theorem sinQ_neg (x : RatQ) : sinQ (-x) = -sinQ x := by
  apply CReal.sound
  intro n
  change RatQ.abs (sinPartialQ (-x) (trigSteps (RatQ.abs (-x)) n) -
      -sinPartialQ x (trigSteps (RatQ.abs x) n)) ≤ _
  rw [RatQ.abs_neg]
  have heq : sinPartialQ (-x) (trigSteps (RatQ.abs x) n) =
      -sinPartialQ x (trigSteps (RatQ.abs x) n) := by
    unfold sinPartialQ
    induction (trigSteps (RatQ.abs x) n) with
    | zero => rw [sumN_zero, sumN_zero, RatQ.neg_zero]
    | succ k ih => rw [sumN_succ, sumN_succ, ih, sinTermQ_neg, RatQ.neg_add]
  rw [heq, RatQ.sub_self, RatQ.abs_zero]
  exact RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) (RatQ.invNat_nonneg (Nat.succ_pos n))

theorem cosQ_sq_add_sinQ_sq (x : RatQ) : cosQ x * cosQ x + sinQ x * sinQ x = 1 := by
  have h := cosQ_add x (-x)
  rw [RatQ.add_neg_cancel, cosQ_zero, cosQ_neg, sinQ_neg, CReal.mul_neg,
      CReal.sub_eq_add_neg, CReal.neg_neg] at h
  exact h.symm

/-! ### Part 6: Bound `|cosQ x| ≤ 1`, `|sinQ x| ≤ 1`, and global 3-Lipschitz continuity -/

theorem regReal_abs_le_one_of_sq_add_sq_eq_one {u v : RegReal}
    (h : RegReal.equiv (RegReal.add (RegReal.mul u u) (RegReal.mul v v)) (RegReal.ofRat 1)) :
    ∀ k : Nat, RatQ.abs (u.approx k) ≤ 1 + RatQ.invNat (k + 1) := by
  intro k
  -- If |u.approx k| > 1 + 1/(k+1), then for all large m, |u.approx m| >= 1 + delta -> u^2 + v^2 > 1
  rcases RatQ.le_total (RatQ.abs (u.approx k)) (1 + RatQ.invNat (k + 1)) with hle | hgt
  · exact hle
  · by_cases heq : RatQ.abs (u.approx k) = 1 + RatQ.invNat (k + 1)
    · rw [heq]; exact RatQ.le_refl _
    · exfalso
      have hlt : 1 + RatQ.invNat (k + 1) < RatQ.abs (u.approx k) := by
        rw [RatQ.lt_iff_le_not_le]
        exact ⟨hgt, fun h1 => heq (RatQ.le_antisymm h1 hgt)⟩
      let δ := RatQ.abs (u.approx k) - (1 + RatQ.invNat (k + 1))
      have hδ : 0 < δ := by
        rw [RatQ.lt_iff_le_not_le] at hlt ⊢
        refine ⟨RatQ.sub_nonneg_iff.mpr hlt.1, fun h0 => hlt.2 ?_⟩
        have := RatQ.add_le_add_right h0 (1 + RatQ.invNat (k + 1))
        rwa [RatQ.zero_add, RatQ.sub_add_cancel] at this
      -- Pick m large enough that 1/(m+1) <= δ/2 and the RegReal error <= δ/2
      let B := 3 + 4 * RegReal.boundNat u + 4 * RegReal.boundNat v + 4
      let m := Nat.max (RatQ.ceilNat (RatQ.ofNat 2 / δ)) (RatQ.ceilNat (RatQ.ofNat B / δ))
      have hm_inv : RatQ.invNat (m + 1) ≤ δ / 2 := by
        rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m),
            RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m)), RatQ.div_mul_eq_mul_div,
            RatQ.le_div_iff two_pos_rat, RatQ.one_mul]
        have hM : RatQ.ofNat 2 / δ ≤ RatQ.ofNat (m + 1) :=
          RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by
            have hml := Nat.le_max_left (RatQ.ceilNat (RatQ.ofNat 2 / δ)) (RatQ.ceilNat (RatQ.ofNat B / δ))
            exact Nat.le_trans hml (Nat.le_succ m)))
        have := (RatQ.div_le_iff hδ).mp hM
        rwa [RatQ.mul_comm] at this
      have hm_B : RatQ.ofNat B * RatQ.invNat (m + 1) ≤ δ := by
        rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
            RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
        have hM : RatQ.ofNat B / δ ≤ RatQ.ofNat (m + 1) :=
          RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by
            have hmr := Nat.le_max_right (RatQ.ceilNat (RatQ.ofNat 2 / δ)) (RatQ.ceilNat (RatQ.ofNat B / δ))
            exact Nat.le_trans hmr (Nat.le_succ m)))
        have := (RatQ.div_le_iff hδ).mp hM
        rwa [RatQ.mul_comm] at this
      -- Show |u.approx m| >= 1 + δ/2
      have h2δ_eq : δ / 2 + δ / 2 = δ := by
        rw [RatQ.div_add_div_same]
        have h2 : (2 : RatQ) = 1 + 1 := by decide
        have h1 : δ + δ = δ * 2 := by rw [h2, RatQ.mul_add, RatQ.mul_one]
        rw [h1, RatQ.mul_div_cancel _ two_ne_zero_rat]
      have hum : 1 + δ / 2 ≤ RatQ.abs (u.approx m) := by
        have hdiff : RatQ.abs (u.approx k) - RatQ.abs (u.approx m) ≤
            RatQ.invNat (k + 1) + RatQ.invNat (m + 1) :=
          RatQ.le_trans (RatQ.abs_sub_abs_le (u.approx k) (u.approx m)) (u.regular k m)
        have hsub : RatQ.abs (u.approx k) - (RatQ.invNat (k + 1) + δ / 2) ≤ RatQ.abs (u.approx m) := by
          have h1 := RatQ.le_trans hdiff (RatQ.add_le_add_left hm_inv _)
          have h2 := RatQ.add_le_add_right h1 (RatQ.abs (u.approx m) - (RatQ.invNat (k + 1) + δ / 2))
          have hL : (RatQ.abs (u.approx k) - RatQ.abs (u.approx m)) +
              (RatQ.abs (u.approx m) - (RatQ.invNat (k + 1) + δ / 2)) =
              RatQ.abs (u.approx k) - (RatQ.invNat (k + 1) + δ / 2) := by
            rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
                RatQ.add_assoc, ← RatQ.add_assoc (-RatQ.abs (u.approx m)),
                RatQ.neg_add_cancel, RatQ.zero_add]
          have hR : (RatQ.invNat (k + 1) + δ / 2) +
              (RatQ.abs (u.approx m) - (RatQ.invNat (k + 1) + δ / 2)) = RatQ.abs (u.approx m) := by
            rw [RatQ.add_comm, RatQ.sub_add_cancel]
          rwa [hL, hR] at h2
        have hlhs_eq : RatQ.abs (u.approx k) - (RatQ.invNat (k + 1) + δ / 2) = 1 + δ / 2 := by
          have huk : RatQ.abs (u.approx k) = 1 + RatQ.invNat (k + 1) + δ := by
            change RatQ.abs (u.approx k) = 1 + RatQ.invNat (k + 1) + (RatQ.abs (u.approx k) - (1 + RatQ.invNat (k + 1)))
            rw [RatQ.add_comm, RatQ.sub_add_cancel]
          calc RatQ.abs (u.approx k) - (RatQ.invNat (k + 1) + δ / 2)
              = (1 + RatQ.invNat (k + 1) + (δ / 2 + δ / 2)) - (RatQ.invNat (k + 1) + δ / 2) := by
                  rw [huk, h2δ_eq]
            _ = ((1 + δ / 2) + (RatQ.invNat (k + 1) + δ / 2)) - (RatQ.invNat (k + 1) + δ / 2) := by
                  congr 1; simp only [RatQ.add_assoc, RatQ.add_left_comm]
            _ = 1 + δ / 2 := RatQ.add_sub_cancel _ _
        rwa [hlhs_eq] at hsub
      -- Hence u.approx m * u.approx m + v.approx m * v.approx m >= (1 + δ/2)^2 > 1 + δ
      have hsq_u : 1 + δ < u.approx m * u.approx m := by
        have h0 : (0 : RatQ) ≤ 1 + δ / 2 := by
          have h1 := RatQ.add_le_add (RatQ.ofNat_nonneg 1) (RatQ.div_nonneg (RatQ.le_of_lt hδ) two_pos_rat)
          rwa [RatQ.add_zero] at h1
        have hmul := RatQ.mul_le_mul_of_nonneg h0 hum h0 hum
        rw [← RatQ.abs_mul, RatQ.abs_of_nonneg (RatQ.sq_nonneg _)] at hmul
        have hexp : (1 + δ / 2) * (1 + δ / 2) = (1 + δ) + (δ / 2) * (δ / 2) := by
          rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.one_mul, RatQ.mul_one, RatQ.one_mul,
              ← RatQ.add_assoc, RatQ.add_assoc 1, h2δ_eq]
        have hpos_sq : (0 : RatQ) < (δ / 2) * (δ / 2) :=
          RatQ.mul_pos (RatQ.div_pos hδ two_pos_rat) (RatQ.div_pos hδ two_pos_rat)
        have hlt1 : 1 + δ < (1 + δ) + (δ / 2) * (δ / 2) := by
          rw [RatQ.lt_iff_le_not_le]
          constructor
          · have := RatQ.add_le_add_left (RatQ.le_of_lt hpos_sq) (1 + δ); rwa [RatQ.add_zero] at this
          · intro hle
            have h1 := RatQ.add_le_add_right hle (-(1 + δ))
            rw [RatQ.add_comm (1 + δ), RatQ.add_neg_cancel] at h1
            change ((δ / 2) * (δ / 2) + (1 + δ)) - (1 + δ) ≤ 0 at h1
            rw [RatQ.add_sub_cancel] at h1
            exact RatQ.not_le_of_lt hpos_sq h1
        exact RatQ.lt_of_lt_of_le (by rwa [← hexp] at hlt1) hmul
      have hsum_gt : 1 + δ < u.approx m * u.approx m + v.approx m * v.approx m := by
        have h1 := RatQ.add_le_add_left (RatQ.sq_nonneg (v.approx m)) (u.approx m * u.approx m)
        rw [RatQ.add_zero] at h1
        exact RatQ.lt_of_lt_of_le hsq_u h1
      have hadd_app := RegReal.approx_add_sub_le (RegReal.mul u u) (RegReal.mul v v) m
      have hmu : RatQ.abs ((RegReal.mul u u).approx m - u.approx m * u.approx m) ≤
          RatQ.ofNat (4 * RegReal.boundNat u) * RatQ.invNat (m + 1) := by
        have h1 := RegReal.approx_mul_sub_le u u m
        have hmax : Nat.max (RegReal.boundNat u) (RegReal.boundNat u) = RegReal.boundNat u := Nat.max_self _
        rwa [hmax] at h1
      have hmv : RatQ.abs ((RegReal.mul v v).approx m - v.approx m * v.approx m) ≤
          RatQ.ofNat (4 * RegReal.boundNat v) * RatQ.invNat (m + 1) := by
        have h1 := RegReal.approx_mul_sub_le v v m
        have hmax : Nat.max (RegReal.boundNat v) (RegReal.boundNat v) = RegReal.boundNat v := Nat.max_self _
        rwa [hmax] at h1
      have heq_m := h m
      have htot : RatQ.abs ((u.approx m * u.approx m + v.approx m * v.approx m) - 1) ≤
          RatQ.ofNat B * RatQ.invNat (m + 1) := by
        have htri1 := RatQ.abs_sub_le (u.approx m * u.approx m + v.approx m * v.approx m)
          ((RegReal.add (RegReal.mul u u) (RegReal.mul v v)).approx m) 1
        have htri2 := RatQ.abs_sub_le ((RegReal.add (RegReal.mul u u) (RegReal.mul v v)).approx m)
          ((RegReal.mul u u).approx m + (RegReal.mul v v).approx m)
          (u.approx m * u.approx m + v.approx m * v.approx m)
        rw [add_sub_add_comm] at htri2
        have hmid := RatQ.le_trans (RatQ.abs_add_le
            ((RegReal.mul u u).approx m - u.approx m * u.approx m)
            ((RegReal.mul v v).approx m - v.approx m * v.approx m)) (RatQ.add_le_add hmu hmv)
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hmid
        have hleft := RatQ.le_trans htri2 (RatQ.add_le_add hadd_app hmid)
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hleft
        rw [RatQ.abs_sub_comm] at hleft
        have hall := RatQ.le_trans htri1 (RatQ.add_le_add hleft heq_m)
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hall
        have hleB : 3 + (4 * RegReal.boundNat u + 4 * RegReal.boundNat v) + 2 ≤ B := by omega
        exact RatQ.le_trans hall (RatQ.mul_le_mul_of_nonneg_right (RatQ.ofNat_le_ofNat hleB)
          (RatQ.invNat_nonneg (Nat.succ_pos m)))
      have hupper : u.approx m * u.approx m + v.approx m * v.approx m ≤ 1 + δ := by
        have h1 := (RatQ.abs_le_iff.mp (RatQ.le_trans htot hm_B)).2
        have h2 := RatQ.add_le_add_right h1 1
        rw [RatQ.sub_add_cancel, RatQ.add_comm δ 1] at h2
        exact h2
      exact RatQ.not_le_of_lt hsum_gt hupper

private theorem sumN_half_pow_le_one : ∀ n : Nat,
    sumN (fun i => 1 / RatQ.ofNat (2 ^ (i + 1))) n ≤ 1 := by
  intro n
  have h : ∀ k : Nat, sumN (fun i => 1 / RatQ.ofNat (2 ^ (i + 1))) k =
      1 - 1 / RatQ.ofNat (2 ^ k) := by
    intro k
    induction k with
    | zero => rw [sumN_zero, Nat.pow_zero, div_ofNat_one, RatQ.sub_self]
    | succ k ih =>
      rw [sumN_succ, ih]
      have h2k : RatQ.ofNat (2 ^ k) ≠ 0 := RatQ.ofNat_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by omega)))
      have h2ne : RatQ.ofNat 2 ≠ 0 := two_ne_zero_rat
      have hhalf : 1 / RatQ.ofNat (2 ^ k) =
          1 / RatQ.ofNat (2 ^ (k + 1)) + 1 / RatQ.ofNat (2 ^ (k + 1)) := by
        rw [RatQ.div_add_div_same, Nat.pow_succ, RatQ.ofNat_mul]
        have h2 : (1 : RatQ) + 1 = RatQ.ofNat 2 := by decide
        rw [h2]
        have h1 : (1 : RatQ) / RatQ.ofNat (2 ^ k) =
            (1 / RatQ.ofNat (2 ^ k)) * (RatQ.ofNat 2 / RatQ.ofNat 2) := by
          rw [RatQ.div_self h2ne, RatQ.mul_one]
        rw [h1, RatQ.div_mul_div _ _ _ _ h2k h2ne, RatQ.one_mul]
      rw [hhalf, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add,
          RatQ.add_assoc, RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
  rw [h n]
  have hnonneg : (0 : RatQ) ≤ 1 / RatQ.ofNat (2 ^ n) :=
    RatQ.div_nonneg (RatQ.ofNat_nonneg 1) (RatQ.ofNat_pos (Nat.pow_pos (by omega)))
  have h1 := RatQ.sub_le_sub (RatQ.le_refl 1) hnonneg
  rwa [RatQ.sub_zero] at h1

private theorem abs_pow_le_self_of_le_one {h : RatQ} (hh : RatQ.abs h ≤ 1) :
    ∀ k : Nat, RatQ.abs h ^ (k + 1) ≤ RatQ.abs h
  | 0 => by rw [RatQ.pow_one]; exact RatQ.le_refl _
  | k + 1 => by
    have ih := abs_pow_le_self_of_le_one hh k
    rw [RatQ.pow_succ]
    have hnn : 0 ≤ RatQ.abs h ^ (k + 1) := by
      rw [← RatQ.abs_pow]; exact RatQ.abs_nonneg _
    have hm := RatQ.mul_le_mul_of_nonneg hnn (RatQ.le_trans ih hh)
      (RatQ.abs_nonneg _) (RatQ.le_refl (RatQ.abs h))
    rwa [RatQ.one_mul] at hm

private theorem expTerm_le_abs_div_two_pow {h : RatQ} (hh : RatQ.abs h ≤ 1) (j : Nat) :
    expTerm (RatQ.abs h) (j + 2) ≤ RatQ.abs h * (1 / RatQ.ofNat (2 ^ (j + 1))) := by
  unfold expTerm
  have hpow := abs_pow_le_self_of_le_one hh (j + 1)
  have hfact_le : RatQ.ofNat (2 ^ (j + 1)) ≤ RatQ.ofNat (fact (j + 2)) :=
    RatQ.ofNat_le_ofNat (two_pow_le_fact_succ (j + 1))
  have h2pos : (0 : RatQ) < RatQ.ofNat (2 ^ (j + 1)) := RatQ.ofNat_pos (Nat.pow_pos (by omega))
  have hfpos : (0 : RatQ) < RatQ.ofNat (fact (j + 2)) := RatQ.ofNat_pos (fact_pos (j + 2))
  rw [← RatQ.mul_div_assoc, RatQ.mul_one, RatQ.div_le_iff hfpos, RatQ.div_mul_eq_mul_div,
      RatQ.le_div_iff h2pos]
  have h1 := RatQ.mul_le_mul_of_nonneg_right hpow (RatQ.le_of_lt h2pos)
  have h2 := RatQ.mul_le_mul_of_nonneg_left hfact_le (RatQ.abs_nonneg h)
  exact RatQ.le_trans h1 h2

theorem abs_cosPartialQ_sub_one_le {h : RatQ} (hh : RatQ.abs h ≤ 1) (N : Nat) (hN : 2 ≤ N) :
    RatQ.abs (cosPartialQ h N - 1) ≤ RatQ.abs h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hN2 : 2 + m = (m + 1) + 1 := by omega
  unfold cosPartialQ
  rw [hN2, sumN_shift_zero, sumN_shift_zero]
  have h0 : cosTermQ h 0 = 1 := by unfold cosTermQ trigCoefCos; rw [expTerm_zero]; decide
  have h1 : cosTermQ h 1 = 0 := by
    unfold cosTermQ trigCoefCos; change (0 : RatQ) * _ = 0; exact RatQ.zero_mul _
  rw [h0, h1, RatQ.zero_add, RatQ.add_comm 1, RatQ.add_sub_cancel]
  have habs := abs_sumN_le (fun i => cosTermQ h (i + 2)) m
  have hle : sumN (fun i => RatQ.abs (cosTermQ h (i + 2))) m ≤
      sumN (fun i => RatQ.abs h * (1 / RatQ.ofNat (2 ^ (i + 1)))) m :=
    sumN_le (fun i _ => RatQ.le_trans (abs_cosTermQ_le h (i + 2)) (expTerm_le_abs_div_two_pow hh i))
  rw [sumN_mul_left] at hle
  have hfin := RatQ.mul_le_mul_of_nonneg_left (sumN_half_pow_le_one m) (RatQ.abs_nonneg h)
  rw [RatQ.mul_one] at hfin
  exact RatQ.le_trans (RatQ.le_trans habs hle) hfin

theorem abs_sinPartialQ_le {h : RatQ} (hh : RatQ.abs h ≤ 1) (N : Nat) (hN : 2 ≤ N) :
    RatQ.abs (sinPartialQ h N) ≤ 2 * RatQ.abs h := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hN2 : 2 + m = (m + 1) + 1 := by omega
  unfold sinPartialQ
  rw [hN2, sumN_shift_zero, sumN_shift_zero]
  have h0 : sinTermQ h 0 = 0 := by
    unfold sinTermQ trigCoefSin; change (0 : RatQ) * _ = 0; exact RatQ.zero_mul _
  have h1 : sinTermQ h 1 = h := by
    unfold sinTermQ trigCoefSin expTerm fact
    have hf : (0 + 1) * 1 = 1 := rfl
    change RatQ.ofInt 1 * (h ^ 1 / RatQ.ofNat ((0 + 1) * 1)) = h
    rw [hf, RatQ.pow_one, div_ofNat_one]
    change (1 : RatQ) * h = h
    exact RatQ.one_mul h
  rw [h0, h1, RatQ.zero_add]
  have htri := RatQ.abs_add_le h (sumN (fun i => sinTermQ h (i + 2)) m)
  have habs := abs_sumN_le (fun i => sinTermQ h (i + 2)) m
  have hle : sumN (fun i => RatQ.abs (sinTermQ h (i + 2))) m ≤
      sumN (fun i => RatQ.abs h * (1 / RatQ.ofNat (2 ^ (i + 1)))) m :=
    sumN_le (fun i _ => RatQ.le_trans (abs_sinTermQ_le h (i + 2)) (expTerm_le_abs_div_two_pow hh i))
  rw [sumN_mul_left] at hle
  have hfin := RatQ.mul_le_mul_of_nonneg_left (sumN_half_pow_le_one m) (RatQ.abs_nonneg h)
  rw [RatQ.mul_one] at hfin
  have h2 : RatQ.abs h + RatQ.abs h = 2 * RatQ.abs h := by
    have h2eq : (2 : RatQ) = 1 + 1 := by decide
    rw [h2eq, RatQ.add_mul, RatQ.one_mul]
  rw [← h2]
  exact RatQ.le_trans htri (RatQ.add_le_add_left (RatQ.le_trans (RatQ.le_trans habs hle) hfin) _)

theorem abs_cosRegQ_approx_le (x : RatQ) (k : Nat) :
    RatQ.abs ((cosRegQ x).approx k) ≤ 1 + RatQ.invNat (k + 1) := by
  have heq : RegReal.equiv (RegReal.add (RegReal.mul (cosRegQ x) (cosRegQ x))
      (RegReal.mul (sinRegQ x) (sinRegQ x))) (RegReal.ofRat 1) :=
    (CReal.mk_eq_mk_iff _ _).mp (cosQ_sq_add_sinQ_sq x)
  exact regReal_abs_le_one_of_sq_add_sq_eq_one heq k

theorem abs_sinRegQ_approx_le (x : RatQ) (k : Nat) :
    RatQ.abs ((sinRegQ x).approx k) ≤ 1 + RatQ.invNat (k + 1) := by
  have hcomm : sinQ x * sinQ x + cosQ x * cosQ x = 1 := by
    rw [CReal.add_comm]; exact cosQ_sq_add_sinQ_sq x
  have heq : RegReal.equiv (RegReal.add (RegReal.mul (sinRegQ x) (sinRegQ x))
      (RegReal.mul (cosRegQ x) (cosRegQ x))) (RegReal.ofRat 1) :=
    (CReal.mk_eq_mk_iff _ _).mp hcomm
  exact regReal_abs_le_one_of_sq_add_sq_eq_one heq k

private theorem regReal_abs_sub_le_of_lim {u v : RegReal} {L : RatQ}
    (hlim : ∀ eps : RatQ, 0 < eps → ∃ N0 : Nat, ∀ m : Nat, N0 ≤ m →
      RatQ.abs (u.approx m - v.approx m) ≤ L + eps) (k : Nat) :
    RatQ.abs (u.approx k - v.approx k) ≤ L + RatQ.ofNat 2 * RatQ.invNat (k + 1) := by
  apply RatQ.le_of_forall_add_invNat (c := RatQ.ofNat 3) (RatQ.ofNat_nonneg 3)
  intro j
  obtain ⟨N0, hN0⟩ := hlim (RatQ.invNat (j + 1)) (RatQ.invNat_pos (Nat.succ_pos j))
  let m := Nat.max N0 j
  have hmN : N0 ≤ m := Nat.le_max_left N0 j
  have hmj : j ≤ m := Nat.le_max_right N0 j
  have hinv_le : RatQ.invNat (m + 1) ≤ RatQ.invNat (j + 1) :=
    RatQ.invNat_le_invNat (Nat.succ_pos j) (Nat.succ_le_succ hmj)
  have htri : RatQ.abs (u.approx k - v.approx k) ≤
      RatQ.abs (u.approx k - u.approx m) + RatQ.abs (u.approx m - v.approx m) +
      RatQ.abs (v.approx m - v.approx k) := by
    have h1 := RatQ.abs_sub_le (u.approx k) (u.approx m) (v.approx k)
    have h2 := RatQ.abs_sub_le (u.approx m) (v.approx m) (v.approx k)
    have h12 := RatQ.le_trans h1 (RatQ.add_le_add_left h2 _)
    simpa only [RatQ.add_assoc] using h12
  have hu := RatQ.le_trans (u.regular k m) (RatQ.add_le_add_left hinv_le _)
  have hm := hN0 m hmN
  have hv := RatQ.le_trans (v.regular m k) (RatQ.add_le_add_right hinv_le _)
  have hsum := RatQ.add_le_add (RatQ.add_le_add hu hm) hv
  have hrhs : (RatQ.invNat (k + 1) + RatQ.invNat (j + 1)) + (L + RatQ.invNat (j + 1)) +
      (RatQ.invNat (j + 1) + RatQ.invNat (k + 1)) =
      L + RatQ.ofNat 2 * RatQ.invNat (k + 1) + RatQ.ofNat 3 * RatQ.invNat (j + 1) := by
    let a := RatQ.invNat (k + 1)
    let b := RatQ.invNat (j + 1)
    have h2 : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
    have h3 : RatQ.ofNat 3 = (1 : RatQ) + 1 + 1 := by decide
    change (a + b) + (L + b) + (b + a) = L + RatQ.ofNat 2 * a + RatQ.ofNat 3 * b
    rw [h2, h3]
    simp only [RatQ.add_mul, RatQ.one_mul, RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
  rw [← hrhs]
  exact RatQ.le_trans htri hsum

theorem cosRegQ_lipschitz (x y : RatQ) (k : Nat) :
    RatQ.abs ((cosRegQ x).approx k - (cosRegQ y).approx k) ≤
      3 * RatQ.abs (x - y) + RatQ.ofNat 2 * RatQ.invNat (k + 1) := by
  apply regReal_abs_sub_le_of_lim
  intro eps heps
  let h := x - y
  have hxy : x = y + h := by rw [RatQ.add_comm, RatQ.sub_add_cancel]
  rcases RatQ.le_total (RatQ.abs h) 1 with hh | hh
  · -- |h| <= 1: use cos(y + h) - cos(y) = cos(y)(cos(h) - 1) - sin(y) sin(h)
    have hadd_eq : RegReal.equiv (cosRegQ x)
        (RegReal.sub (RegReal.mul (cosRegQ y) (cosRegQ h)) (RegReal.mul (sinRegQ y) (sinRegQ h))) := by
      have hc := cosQ_add y h
      rw [← hxy] at hc
      exact (CReal.mk_eq_mk_iff _ _).mp hc
    let K1 := Nat.max (RegReal.boundNat (cosRegQ y)) (RegReal.boundNat (cosRegQ h))
    let K2 := Nat.max (RegReal.boundNat (sinRegQ y)) (RegReal.boundNat (sinRegQ h))
    let C := 2 + 3 + 4 * K1 + 4 * K2 + 3
    let M := RatQ.ceilNat (RatQ.ofNat C / eps)
    refine ⟨M, ?_⟩
    intro m hm
    -- Approximate cos(x) by cos(y)*cos(h) - sin(y)*sin(h) at index m
    have htri := RatQ.abs_sub_le ((cosRegQ x).approx m)
      ((cosRegQ y).approx m * (cosRegQ h).approx m - (sinRegQ y).approx m * (sinRegQ h).approx m)
      ((cosRegQ y).approx m)
    -- Bound part 1: |(cosRegQ x).approx m - (cy*ch - sy*sh)| <= (2+3+4K1+4K2)/(m+1)
    have hp1 : RatQ.abs ((cosRegQ x).approx m -
        ((cosRegQ y).approx m * (cosRegQ h).approx m - (sinRegQ y).approx m * (sinRegQ h).approx m)) ≤
        RatQ.ofNat (2 + 3 + 4 * K1 + 4 * K2) * RatQ.invNat (m + 1) := by
      have ht1 := RatQ.abs_sub_le ((cosRegQ x).approx m)
        ((RegReal.sub (RegReal.mul (cosRegQ y) (cosRegQ h)) (RegReal.mul (sinRegQ y) (sinRegQ h))).approx m)
        ((cosRegQ y).approx m * (cosRegQ h).approx m - (sinRegQ y).approx m * (sinRegQ h).approx m)
      have he1 := hadd_eq m
      have hsub_app := RegReal.approx_add_sub_le (RegReal.mul (cosRegQ y) (cosRegQ h))
        (RegReal.neg (RegReal.mul (sinRegQ y) (sinRegQ h))) m
      have hm1 := RegReal.approx_mul_sub_le (cosRegQ y) (cosRegQ h) m
      have hm2 := RegReal.approx_mul_sub_le (sinRegQ y) (sinRegQ h) m
      have ht2 := RatQ.abs_sub_le
        ((RegReal.sub (RegReal.mul (cosRegQ y) (cosRegQ h)) (RegReal.mul (sinRegQ y) (sinRegQ h))).approx m)
        ((RegReal.mul (cosRegQ y) (cosRegQ h)).approx m + -(RegReal.mul (sinRegQ y) (sinRegQ h)).approx m)
        ((cosRegQ y).approx m * (cosRegQ h).approx m - (sinRegQ y).approx m * (sinRegQ h).approx m)
      have hsp : ((RegReal.mul (cosRegQ y) (cosRegQ h)).approx m + -(RegReal.mul (sinRegQ y) (sinRegQ h)).approx m) -
          ((cosRegQ y).approx m * (cosRegQ h).approx m - (sinRegQ y).approx m * (sinRegQ h).approx m) =
          ((RegReal.mul (cosRegQ y) (cosRegQ h)).approx m - (cosRegQ y).approx m * (cosRegQ h).approx m) -
          ((RegReal.mul (sinRegQ y) (sinRegQ h)).approx m - (sinRegQ y).approx m * (sinRegQ h).approx m) := by
        rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
            RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_add, RatQ.neg_neg]
        simp only [RatQ.add_assoc, RatQ.add_left_comm]
      rw [hsp] at ht2
      have hmid : RatQ.abs (((RegReal.mul (cosRegQ y) (cosRegQ h)).approx m - (cosRegQ y).approx m * (cosRegQ h).approx m) -
          ((RegReal.mul (sinRegQ y) (sinRegQ h)).approx m - (sinRegQ y).approx m * (sinRegQ h).approx m)) ≤
          RatQ.ofNat (4 * K1 + 4 * K2) * RatQ.invNat (m + 1) := by
        rw [RatQ.sub_eq_add_neg]
        have ha := RatQ.abs_add_le
          ((RegReal.mul (cosRegQ y) (cosRegQ h)).approx m - (cosRegQ y).approx m * (cosRegQ h).approx m)
          (-((RegReal.mul (sinRegQ y) (sinRegQ h)).approx m - (sinRegQ y).approx m * (sinRegQ h).approx m))
        rw [RatQ.abs_neg] at ha
        have hb := RatQ.add_le_add hm1 hm2
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hb
        exact RatQ.le_trans ha hb
      have hright := RatQ.le_trans ht2 (RatQ.add_le_add hsub_app hmid)
      rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hright
      have htot := RatQ.le_trans ht1 (RatQ.add_le_add he1 hright)
      rw [← RatQ.add_mul, ← RatQ.ofNat_add] at htot
      have hC1 : 2 + (3 + (4 * K1 + 4 * K2)) = 2 + 3 + 4 * K1 + 4 * K2 := by omega
      rwa [hC1] at htot
    -- Bound part 2: |cy*(ch - 1) - sy*sh| <= (1 + 1/(m+1))*|h| + (1 + 1/(m+1))*(2*|h|) <= 3*|h| + 3/(m+1)
    have hsteps2 : 2 ≤ trigSteps (RatQ.abs h) m := by
      unfold trigSteps
      have hpos : 1 ≤ (RatQ.ceilNat (expTerm (RatQ.abs h) (2 * RatQ.ceilNat (RatQ.abs h))) + 1) * (m + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos m)
      have hmul2 : 2 ≤ 2 * (RatQ.ceilNat (expTerm (RatQ.abs h) (2 * RatQ.ceilNat (RatQ.abs h))) + 1) * (m + 1) := by
        rw [Nat.mul_assoc]; omega
      omega
    have hch : RatQ.abs ((cosRegQ h).approx m - 1) ≤ RatQ.abs h :=
      abs_cosPartialQ_sub_one_le hh _ hsteps2
    have hsh : RatQ.abs ((sinRegQ h).approx m) ≤ 2 * RatQ.abs h :=
      abs_sinPartialQ_le hh _ hsteps2
    have hcy := abs_cosRegQ_approx_le y m
    have hsy := abs_sinRegQ_approx_le y m
    have hp2 : RatQ.abs (((cosRegQ y).approx m * (cosRegQ h).approx m -
        (sinRegQ y).approx m * (sinRegQ h).approx m) - (cosRegQ y).approx m) ≤
        3 * RatQ.abs h + RatQ.ofNat 3 * RatQ.invNat (m + 1) := by
      have hsp : ((cosRegQ y).approx m * (cosRegQ h).approx m -
          (sinRegQ y).approx m * (sinRegQ h).approx m) - (cosRegQ y).approx m =
          (cosRegQ y).approx m * ((cosRegQ h).approx m - 1) +
          (-((sinRegQ y).approx m * (sinRegQ h).approx m)) := by
        rw [RatQ.mul_sub, RatQ.mul_one, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
            RatQ.add_assoc, RatQ.add_comm (-((sinRegQ y).approx m * (sinRegQ h).approx m)), ← RatQ.add_assoc]
      rw [hsp]
      have ha := RatQ.abs_add_le ((cosRegQ y).approx m * ((cosRegQ h).approx m - 1))
        (-((sinRegQ y).approx m * (sinRegQ h).approx m))
      rw [RatQ.abs_neg, RatQ.abs_mul, RatQ.abs_mul] at ha
      have ht1 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hcy (RatQ.abs_nonneg _) hch
      have ht2 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hsy (RatQ.abs_nonneg _) hsh
      have hsum : (1 + RatQ.invNat (m + 1)) * RatQ.abs h + (1 + RatQ.invNat (m + 1)) * (2 * RatQ.abs h) ≤
          3 * RatQ.abs h + RatQ.ofNat 3 * RatQ.invNat (m + 1) := by
        have hfac : (1 + RatQ.invNat (m + 1)) * RatQ.abs h + (1 + RatQ.invNat (m + 1)) * (2 * RatQ.abs h) =
            3 * RatQ.abs h + (RatQ.ofNat 3 * RatQ.invNat (m + 1)) * RatQ.abs h := by
          have h3 : (3 : RatQ) = 1 + 2 := by decide
          rw [RatQ.add_mul, RatQ.add_mul, RatQ.one_mul, RatQ.one_mul,
              ← RatQ.mul_assoc (RatQ.invNat (m + 1)), RatQ.mul_comm (RatQ.invNat (m + 1)) 2]
          calc RatQ.abs h + RatQ.invNat (m + 1) * RatQ.abs h + (2 * RatQ.abs h + 2 * RatQ.invNat (m + 1) * RatQ.abs h)
              = (RatQ.abs h + 2 * RatQ.abs h) + (RatQ.invNat (m + 1) * RatQ.abs h + 2 * RatQ.invNat (m + 1) * RatQ.abs h) := by
                  simp only [RatQ.add_assoc, RatQ.add_left_comm]
            _ = (1 + 2) * RatQ.abs h + ((1 + 2) * RatQ.invNat (m + 1)) * RatQ.abs h := by
                  rw [RatQ.add_mul, RatQ.one_mul, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul]
            _ = 3 * RatQ.abs h + (RatQ.ofNat 3 * RatQ.invNat (m + 1)) * RatQ.abs h := by rw [← h3]; rfl
        rw [hfac]
        have hle := RatQ.mul_le_mul_of_nonneg_left hh
          (RatQ.mul_nonneg (RatQ.ofNat_nonneg 3) (RatQ.invNat_nonneg (Nat.succ_pos m)))
        rw [RatQ.mul_one] at hle
        exact RatQ.add_le_add_left hle _
      exact RatQ.le_trans (RatQ.le_trans ha (RatQ.add_le_add ht1 ht2)) hsum
    have hsum_all : RatQ.ofNat (2 + 3 + 4 * K1 + 4 * K2) * RatQ.invNat (m + 1) +
        (3 * RatQ.abs h + RatQ.ofNat 3 * RatQ.invNat (m + 1)) =
        3 * RatQ.abs h + RatQ.ofNat C * RatQ.invNat (m + 1) := by
      rw [RatQ.add_left_comm, ← RatQ.add_mul, ← RatQ.ofNat_add]
    have hbound : RatQ.ofNat C * RatQ.invNat (m + 1) ≤ eps := by
      rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
          RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
      have hM : RatQ.ofNat C / eps ≤ RatQ.ofNat (m + 1) :=
        RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
      have := (RatQ.div_le_iff heps).mp hM
      rwa [RatQ.mul_comm] at this
    exact RatQ.le_trans (RatQ.le_trans htri (RatQ.add_le_add hp1 hp2))
      (by rw [hsum_all]; exact RatQ.add_le_add_left hbound _)
  · -- |h| >= 1: |cos x - cos y| <= |cos x| + |cos y| <= 2 + 2/(m+1) <= 3*|h| + eps
    let M := RatQ.ceilNat (RatQ.ofNat 2 / eps)
    refine ⟨M, ?_⟩
    intro m hm
    have h1 := RatQ.abs_add_le ((cosRegQ x).approx m) (-((cosRegQ y).approx m))
    rw [RatQ.abs_neg] at h1
    have h2 := RatQ.add_le_add (abs_cosRegQ_approx_le x m) (abs_cosRegQ_approx_le y m)
    have h23 : (1 + RatQ.invNat (m + 1)) + (1 + RatQ.invNat (m + 1)) =
        2 + RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
      have h2eq : (2 : RatQ) = 1 + 1 := by decide
      have h2eq' : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
      rw [h2eq, h2eq']
      simp only [RatQ.add_mul, RatQ.one_mul, RatQ.add_assoc, RatQ.add_left_comm]
    have h2le3 : (2 : RatQ) ≤ 3 * RatQ.abs h := by
      have h23' : (2 : RatQ) ≤ 3 := by decide
      have h3h := RatQ.mul_le_mul_of_nonneg_left hh three_nonneg_rat
      rw [RatQ.mul_one] at h3h
      exact RatQ.le_trans h23' h3h
    have hbound : RatQ.ofNat 2 * RatQ.invNat (m + 1) ≤ eps := by
      rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
          RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
      have hM : RatQ.ofNat 2 / eps ≤ RatQ.ofNat (m + 1) :=
        RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
      have := (RatQ.div_le_iff heps).mp hM
      rwa [RatQ.mul_comm] at this
    exact RatQ.le_trans (RatQ.le_trans h1 h2) (by rw [h23]; exact RatQ.add_le_add h2le3 hbound)

theorem sinRegQ_lipschitz (x y : RatQ) (k : Nat) :
    RatQ.abs ((sinRegQ x).approx k - (sinRegQ y).approx k) ≤
      3 * RatQ.abs (x - y) + RatQ.ofNat 2 * RatQ.invNat (k + 1) := by
  apply regReal_abs_sub_le_of_lim
  intro eps heps
  let h := x - y
  have hxy : x = y + h := by rw [RatQ.add_comm, RatQ.sub_add_cancel]
  rcases RatQ.le_total (RatQ.abs h) 1 with hh | hh
  · have hadd_eq : RegReal.equiv (sinRegQ x)
        (RegReal.add (RegReal.mul (sinRegQ y) (cosRegQ h)) (RegReal.mul (cosRegQ y) (sinRegQ h))) := by
      have hs := sinQ_add y h
      rw [← hxy] at hs
      exact (CReal.mk_eq_mk_iff _ _).mp hs
    let K1 := Nat.max (RegReal.boundNat (sinRegQ y)) (RegReal.boundNat (cosRegQ h))
    let K2 := Nat.max (RegReal.boundNat (cosRegQ y)) (RegReal.boundNat (sinRegQ h))
    let C := 2 + 3 + 4 * K1 + 4 * K2 + 3
    let M := RatQ.ceilNat (RatQ.ofNat C / eps)
    refine ⟨M, ?_⟩
    intro m hm
    have htri := RatQ.abs_sub_le ((sinRegQ x).approx m)
      ((sinRegQ y).approx m * (cosRegQ h).approx m + (cosRegQ y).approx m * (sinRegQ h).approx m)
      ((sinRegQ y).approx m)
    have hp1 : RatQ.abs ((sinRegQ x).approx m -
        ((sinRegQ y).approx m * (cosRegQ h).approx m + (cosRegQ y).approx m * (sinRegQ h).approx m)) ≤
        RatQ.ofNat (2 + 3 + 4 * K1 + 4 * K2) * RatQ.invNat (m + 1) := by
      have ht1 := RatQ.abs_sub_le ((sinRegQ x).approx m)
        ((RegReal.add (RegReal.mul (sinRegQ y) (cosRegQ h)) (RegReal.mul (cosRegQ y) (sinRegQ h))).approx m)
        ((sinRegQ y).approx m * (cosRegQ h).approx m + (cosRegQ y).approx m * (sinRegQ h).approx m)
      have he1 := hadd_eq m
      have hadd_app := RegReal.approx_add_sub_le (RegReal.mul (sinRegQ y) (cosRegQ h))
        (RegReal.mul (cosRegQ y) (sinRegQ h)) m
      have hm1 := RegReal.approx_mul_sub_le (sinRegQ y) (cosRegQ h) m
      have hm2 := RegReal.approx_mul_sub_le (cosRegQ y) (sinRegQ h) m
      have ht2 := RatQ.abs_sub_le
        ((RegReal.add (RegReal.mul (sinRegQ y) (cosRegQ h)) (RegReal.mul (cosRegQ y) (sinRegQ h))).approx m)
        ((RegReal.mul (sinRegQ y) (cosRegQ h)).approx m + (RegReal.mul (cosRegQ y) (sinRegQ h)).approx m)
        ((sinRegQ y).approx m * (cosRegQ h).approx m + (cosRegQ y).approx m * (sinRegQ h).approx m)
      have hsp : ((RegReal.mul (sinRegQ y) (cosRegQ h)).approx m + (RegReal.mul (cosRegQ y) (sinRegQ h)).approx m) -
          ((sinRegQ y).approx m * (cosRegQ h).approx m + (cosRegQ y).approx m * (sinRegQ h).approx m) =
          ((RegReal.mul (sinRegQ y) (cosRegQ h)).approx m - (sinRegQ y).approx m * (cosRegQ h).approx m) +
          ((RegReal.mul (cosRegQ y) (sinRegQ h)).approx m - (cosRegQ y).approx m * (sinRegQ h).approx m) := by
        rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
        simp only [RatQ.add_assoc, RatQ.add_left_comm]
      rw [hsp] at ht2
      have hmid := RatQ.le_trans (RatQ.abs_add_le _ _) (RatQ.add_le_add hm1 hm2)
      rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hmid
      have hright := RatQ.le_trans ht2 (RatQ.add_le_add hadd_app hmid)
      rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hright
      have htot := RatQ.le_trans ht1 (RatQ.add_le_add he1 hright)
      rw [← RatQ.add_mul, ← RatQ.ofNat_add] at htot
      have hC1 : 2 + (3 + (4 * K1 + 4 * K2)) = 2 + 3 + 4 * K1 + 4 * K2 := by omega
      rwa [hC1] at htot
    have hsteps2 : 2 ≤ trigSteps (RatQ.abs h) m := by
      unfold trigSteps
      have hpos : 1 ≤ (RatQ.ceilNat (expTerm (RatQ.abs h) (2 * RatQ.ceilNat (RatQ.abs h))) + 1) * (m + 1) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos m)
      have hmul2 : 2 ≤ 2 * (RatQ.ceilNat (expTerm (RatQ.abs h) (2 * RatQ.ceilNat (RatQ.abs h))) + 1) * (m + 1) := by
        rw [Nat.mul_assoc]; omega
      omega
    have hch : RatQ.abs ((cosRegQ h).approx m - 1) ≤ RatQ.abs h :=
      abs_cosPartialQ_sub_one_le hh _ hsteps2
    have hsh : RatQ.abs ((sinRegQ h).approx m) ≤ 2 * RatQ.abs h :=
      abs_sinPartialQ_le hh _ hsteps2
    have hcy := abs_cosRegQ_approx_le y m
    have hsy := abs_sinRegQ_approx_le y m
    have hp2 : RatQ.abs (((sinRegQ y).approx m * (cosRegQ h).approx m +
        (cosRegQ y).approx m * (sinRegQ h).approx m) - (sinRegQ y).approx m) ≤
        3 * RatQ.abs h + RatQ.ofNat 3 * RatQ.invNat (m + 1) := by
      have hsp : ((sinRegQ y).approx m * (cosRegQ h).approx m +
          (cosRegQ y).approx m * (sinRegQ h).approx m) - (sinRegQ y).approx m =
          (sinRegQ y).approx m * ((cosRegQ h).approx m - 1) +
          (cosRegQ y).approx m * (sinRegQ h).approx m := by
        rw [RatQ.mul_sub, RatQ.mul_one, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
            RatQ.add_assoc, RatQ.add_comm ((cosRegQ y).approx m * (sinRegQ h).approx m), ← RatQ.add_assoc]
      rw [hsp]
      have ha := RatQ.abs_add_le ((sinRegQ y).approx m * ((cosRegQ h).approx m - 1))
        ((cosRegQ y).approx m * (sinRegQ h).approx m)
      rw [RatQ.abs_mul, RatQ.abs_mul] at ha
      have ht1 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hsy (RatQ.abs_nonneg _) hch
      have ht2 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hcy (RatQ.abs_nonneg _) hsh
      have hsum : (1 + RatQ.invNat (m + 1)) * RatQ.abs h + (1 + RatQ.invNat (m + 1)) * (2 * RatQ.abs h) ≤
          3 * RatQ.abs h + RatQ.ofNat 3 * RatQ.invNat (m + 1) := by
        have hfac : (1 + RatQ.invNat (m + 1)) * RatQ.abs h + (1 + RatQ.invNat (m + 1)) * (2 * RatQ.abs h) =
            3 * RatQ.abs h + (RatQ.ofNat 3 * RatQ.invNat (m + 1)) * RatQ.abs h := by
          have h3 : (3 : RatQ) = 1 + 2 := by decide
          rw [RatQ.add_mul, RatQ.add_mul, RatQ.one_mul, RatQ.one_mul,
              ← RatQ.mul_assoc (RatQ.invNat (m + 1)), RatQ.mul_comm (RatQ.invNat (m + 1)) 2]
          calc RatQ.abs h + RatQ.invNat (m + 1) * RatQ.abs h + (2 * RatQ.abs h + 2 * RatQ.invNat (m + 1) * RatQ.abs h)
              = (RatQ.abs h + 2 * RatQ.abs h) + (RatQ.invNat (m + 1) * RatQ.abs h + 2 * RatQ.invNat (m + 1) * RatQ.abs h) := by
                  simp only [RatQ.add_assoc, RatQ.add_left_comm]
            _ = (1 + 2) * RatQ.abs h + ((1 + 2) * RatQ.invNat (m + 1)) * RatQ.abs h := by
                  rw [RatQ.add_mul, RatQ.one_mul, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul]
            _ = 3 * RatQ.abs h + (RatQ.ofNat 3 * RatQ.invNat (m + 1)) * RatQ.abs h := by rw [← h3]; rfl
        rw [hfac]
        have hle := RatQ.mul_le_mul_of_nonneg_left hh
          (RatQ.mul_nonneg (RatQ.ofNat_nonneg 3) (RatQ.invNat_nonneg (Nat.succ_pos m)))
        rw [RatQ.mul_one] at hle
        exact RatQ.add_le_add_left hle _
      exact RatQ.le_trans (RatQ.le_trans ha (RatQ.add_le_add ht1 ht2)) hsum
    have hsum_all : RatQ.ofNat (2 + 3 + 4 * K1 + 4 * K2) * RatQ.invNat (m + 1) +
        (3 * RatQ.abs h + RatQ.ofNat 3 * RatQ.invNat (m + 1)) =
        3 * RatQ.abs h + RatQ.ofNat C * RatQ.invNat (m + 1) := by
      rw [RatQ.add_left_comm, ← RatQ.add_mul, ← RatQ.ofNat_add]
    have hbound : RatQ.ofNat C * RatQ.invNat (m + 1) ≤ eps := by
      rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
          RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
      have hM : RatQ.ofNat C / eps ≤ RatQ.ofNat (m + 1) :=
        RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
      have := (RatQ.div_le_iff heps).mp hM
      rwa [RatQ.mul_comm] at this
    exact RatQ.le_trans (RatQ.le_trans htri (RatQ.add_le_add hp1 hp2))
      (by rw [hsum_all]; exact RatQ.add_le_add_left hbound _)
  · let M := RatQ.ceilNat (RatQ.ofNat 2 / eps)
    refine ⟨M, ?_⟩
    intro m hm
    have h1 := RatQ.abs_add_le ((sinRegQ x).approx m) (-((sinRegQ y).approx m))
    rw [RatQ.abs_neg] at h1
    have h2 := RatQ.add_le_add (abs_sinRegQ_approx_le x m) (abs_sinRegQ_approx_le y m)
    have h23 : (1 + RatQ.invNat (m + 1)) + (1 + RatQ.invNat (m + 1)) =
        2 + RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
      have h2eq : (2 : RatQ) = 1 + 1 := by decide
      have h2eq' : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
      rw [h2eq, h2eq']
      simp only [RatQ.add_mul, RatQ.one_mul, RatQ.add_assoc, RatQ.add_left_comm]
    have h2le3 : (2 : RatQ) ≤ 3 * RatQ.abs h := by
      have h23' : (2 : RatQ) ≤ 3 := by decide
      have h3h := RatQ.mul_le_mul_of_nonneg_left hh three_nonneg_rat
      rw [RatQ.mul_one] at h3h
      exact RatQ.le_trans h23' h3h
    have hbound : RatQ.ofNat 2 * RatQ.invNat (m + 1) ≤ eps := by
      rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
          RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
      have hM : RatQ.ofNat 2 / eps ≤ RatQ.ofNat (m + 1) :=
        RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
      have := (RatQ.div_le_iff heps).mp hM
      rwa [RatQ.mul_comm] at this
    exact RatQ.le_trans (RatQ.le_trans h1 h2) (by rw [h23]; exact RatQ.add_le_add h2le3 hbound)

/-! ### Part 7: Uniform continuous extension `cosCReal`, `sinCReal : CReal → CReal` -/

private theorem three_mul_invNat_six (k : Nat) :
    3 * RatQ.invNat (6 * (k + 1)) = RatQ.invNat (2 * (k + 1)) := by
  have h6 : 0 < 6 * (k + 1) := by omega
  have h2 : 0 < 2 * (k + 1) := by omega
  rw [RatQ.invNat_eq_one_div _ h6, RatQ.invNat_eq_one_div _ h2, ← RatQ.mul_div_assoc, RatQ.mul_one]
  have h6eq : 6 * (k + 1) = 3 * (2 * (k + 1)) := by omega
  rw [h6eq, RatQ.ofNat_mul]
  have h3ne : RatQ.ofNat 3 ≠ 0 := RatQ.ofNat_ne_zero (n := 3) (by decide)
  have h2ne : RatQ.ofNat (2 * (k + 1)) ≠ 0 := RatQ.ofNat_ne_zero (by omega)
  have h1 : (3 : RatQ) / (RatQ.ofNat 3 * RatQ.ofNat (2 * (k + 1))) =
      (RatQ.ofNat 3 / RatQ.ofNat 3) * (1 / RatQ.ofNat (2 * (k + 1))) := by
    rw [RatQ.div_mul_div _ _ _ _ h3ne h2ne, RatQ.mul_one]; rfl
  rw [h1, RatQ.div_self h3ne, RatQ.one_mul]

private theorem invNat_six_add_invNat_six_eq_invNat_three (k : Nat) :
    RatQ.invNat (2 * (k + 1)) + RatQ.invNat (2 * (k + 1)) = RatQ.invNat (k + 1) := by
  have h2 : 0 < 2 * (k + 1) := by omega
  have hk : 0 < k + 1 := Nat.succ_pos k
  rw [RatQ.invNat_eq_one_div _ h2, RatQ.invNat_eq_one_div _ hk, RatQ.div_add_div_same]
  have h2eq : (1 : RatQ) + 1 = RatQ.ofNat 2 := by decide
  rw [h2eq, RatQ.ofNat_mul]
  have h2ne : RatQ.ofNat 2 ≠ 0 := two_ne_zero_rat
  have hkne : RatQ.ofNat (k + 1) ≠ 0 := RatQ.ofNat_ne_zero (by omega)
  have h1 : RatQ.ofNat 2 / (RatQ.ofNat 2 * RatQ.ofNat (k + 1)) =
      (RatQ.ofNat 2 / RatQ.ofNat 2) * (1 / RatQ.ofNat (k + 1)) := by
    rw [RatQ.div_mul_div _ _ _ _ h2ne hkne, RatQ.mul_one]
  rw [h1, RatQ.div_self h2ne, RatQ.one_mul]

private theorem two_mul_invNat_six_le (m n : Nat) :
    RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (n + 1)) +
      RatQ.ofNat 2 * RatQ.invNat (6 * (Nat.max m n + 1)) ≤
    RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1)) := by
  have hle_m : RatQ.invNat (6 * (Nat.max m n + 1)) ≤ RatQ.invNat (6 * (m + 1)) :=
    RatQ.invNat_le_invNat (by omega) (Nat.mul_le_mul_left 6 (Nat.succ_le_succ (Nat.le_max_left m n)))
  have hle_n : RatQ.invNat (6 * (Nat.max m n + 1)) ≤ RatQ.invNat (6 * (n + 1)) :=
    RatQ.invNat_le_invNat (by omega) (Nat.mul_le_mul_left 6 (Nat.succ_le_succ (Nat.le_max_right m n)))
  have h2split : RatQ.ofNat 2 * RatQ.invNat (6 * (Nat.max m n + 1)) =
      RatQ.invNat (6 * (Nat.max m n + 1)) + RatQ.invNat (6 * (Nat.max m n + 1)) := by
    have h2 : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
    rw [h2, RatQ.add_mul, RatQ.one_mul]
  have hstep : RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (n + 1)) +
      (RatQ.invNat (6 * (Nat.max m n + 1)) + RatQ.invNat (6 * (Nat.max m n + 1))) ≤
      RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (n + 1)) +
      (RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (n + 1))) :=
    RatQ.add_le_add_left (RatQ.add_le_add hle_m hle_n) _
  have hle2 : ∀ k : Nat, RatQ.invNat (6 * (k + 1)) + RatQ.invNat (6 * (k + 1)) ≤
      RatQ.invNat (2 * (k + 1)) := by
    intro k
    have h1 : RatQ.invNat (6 * (k + 1)) + RatQ.invNat (6 * (k + 1)) ≤
        3 * RatQ.invNat (6 * (k + 1)) := by
      have h3 : (3 : RatQ) = 1 + 1 + 1 := by decide
      rw [h3, RatQ.add_mul, RatQ.add_mul, RatQ.one_mul]
      have := RatQ.add_le_add_left (RatQ.invNat_nonneg (by omega : 0 < 6 * (k + 1)))
        (RatQ.invNat (6 * (k + 1)) + RatQ.invNat (6 * (k + 1)))
      rwa [RatQ.add_zero] at this
    rwa [three_mul_invNat_six k] at h1
  have hre : RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (n + 1)) +
      (RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (n + 1))) =
      (RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (m + 1))) +
      (RatQ.invNat (6 * (n + 1)) + RatQ.invNat (6 * (n + 1))) := by
    simp only [RatQ.add_assoc, RatQ.add_left_comm]
  rw [h2split]
  exact RatQ.le_trans hstep (by rw [hre]; exact RatQ.add_le_add (hle2 m) (hle2 n))

def cosRegC (x : RegReal) : RegReal where
  approx k := (cosRegQ (x.approx (6 * k + 5))).approx (6 * k + 5)
  regular m n := by
    let p := Nat.max m n
    let idxm := 6 * m + 5
    let idxn := 6 * n + 5
    let idxp := 6 * p + 5
    have hidxm : idxm + 1 = 6 * (m + 1) := by omega
    have hidxn : idxn + 1 = 6 * (n + 1) := by omega
    have hidxp : idxp + 1 = 6 * (p + 1) := by omega
    have htri1 := RatQ.abs_sub_le ((cosRegQ (x.approx idxm)).approx idxm)
      ((cosRegQ (x.approx idxm)).approx idxp) ((cosRegQ (x.approx idxn)).approx idxn)
    have htri2 := RatQ.abs_sub_le ((cosRegQ (x.approx idxm)).approx idxp)
      ((cosRegQ (x.approx idxn)).approx idxp) ((cosRegQ (x.approx idxn)).approx idxn)
    have hr1 := (cosRegQ (x.approx idxm)).regular idxm idxp
    have hr2 := cosRegQ_lipschitz (x.approx idxm) (x.approx idxn) idxp
    have hr3 := (cosRegQ (x.approx idxn)).regular idxp idxn
    rw [hidxm, hidxp] at hr1
    rw [hidxp] at hr2
    rw [hidxp, hidxn] at hr3
    have hrx := x.regular idxm idxn
    rw [hidxm, hidxn] at hrx
    have h3x : 3 * RatQ.abs (x.approx idxm - x.approx idxn) ≤
        RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1)) := by
      have h1 := RatQ.mul_le_mul_of_nonneg_left hrx three_nonneg_rat
      rw [RatQ.mul_add, three_mul_invNat_six m, three_mul_invNat_six n] at h1
      exact h1
    have h4p : RatQ.invNat (6 * (p + 1)) + RatQ.ofNat 2 * RatQ.invNat (6 * (p + 1)) +
        RatQ.invNat (6 * (p + 1)) ≤ RatQ.ofNat 2 * RatQ.invNat (6 * (p + 1)) +
        RatQ.ofNat 2 * RatQ.invNat (6 * (p + 1)) := by
      have h2 : RatQ.ofNat 2 * RatQ.invNat (6 * (p + 1)) =
          RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (p + 1)) := by
        have : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
        rw [this, RatQ.add_mul, RatQ.one_mul]
      rw [h2]; simp only [RatQ.add_assoc, RatQ.add_left_comm]; exact RatQ.le_refl _
    -- Actually simplify directly: inv(6(m+1)) + inv(6(p+1)) + 3|x_m-x_n| + 2*inv(6(p+1)) + inv(6(p+1)) + inv(6(n+1))
    -- = (inv(6(m+1)) + 2*inv(6(p+1))) + (inv(6(n+1)) + 2*inv(6(p+1))) + 3|x_m - x_n|
    -- <= 3*inv(6(m+1)) + 3*inv(6(n+1)) + ... = inv(2(m+1)) + inv(2(n+1)) + inv(2(m+1)) + inv(2(n+1))
    -- = inv(m+1) + inv(n+1) !!
    have hle_m : RatQ.invNat (6 * (p + 1)) ≤ RatQ.invNat (6 * (m + 1)) :=
      RatQ.invNat_le_invNat (by omega) (Nat.mul_le_mul_left 6 (Nat.succ_le_succ (Nat.le_max_left m n)))
    have hle_n : RatQ.invNat (6 * (p + 1)) ≤ RatQ.invNat (6 * (n + 1)) :=
      RatQ.invNat_le_invNat (by omega) (Nat.mul_le_mul_left 6 (Nat.succ_le_succ (Nat.le_max_right m n)))
    have hrem : (RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (p + 1))) +
        (RatQ.ofNat 2 * RatQ.invNat (6 * (p + 1)) +
        (RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (n + 1)))) ≤
        RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1)) := by
      have h2split : RatQ.ofNat 2 * RatQ.invNat (6 * (p + 1)) =
          RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (p + 1)) := by
        have : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
        rw [this, RatQ.add_mul, RatQ.one_mul]
      have hre : (RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (p + 1))) +
          ((RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (p + 1))) +
          (RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (n + 1)))) =
          (RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (p + 1))) +
          (RatQ.invNat (6 * (n + 1)) + RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (p + 1))) := by
        simp only [RatQ.add_left_comm, RatQ.add_comm]
      have hm3 : RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (p + 1)) ≤
          RatQ.invNat (2 * (m + 1)) := by
        have h3 : RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (m + 1)) =
            3 * RatQ.invNat (6 * (m + 1)) := by
          have : (3 : RatQ) = 1 + 1 + 1 := by decide
          rw [this, RatQ.add_mul, RatQ.add_mul, RatQ.one_mul]
        rw [← three_mul_invNat_six m, ← h3]
        exact RatQ.add_le_add (RatQ.add_le_add_left hle_m _) hle_m
      have hn3 : RatQ.invNat (6 * (n + 1)) + RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (p + 1)) ≤
          RatQ.invNat (2 * (n + 1)) := by
        have h3 : RatQ.invNat (6 * (n + 1)) + RatQ.invNat (6 * (n + 1)) + RatQ.invNat (6 * (n + 1)) =
            3 * RatQ.invNat (6 * (n + 1)) := by
          have : (3 : RatQ) = 1 + 1 + 1 := by decide
          rw [this, RatQ.add_mul, RatQ.add_mul, RatQ.one_mul]
        rw [← three_mul_invNat_six n, ← h3]
        exact RatQ.add_le_add (RatQ.add_le_add_left hle_n _) hle_n
      rw [h2split, hre]
      exact RatQ.add_le_add hm3 hn3
    have hcomb : RatQ.abs ((cosRegQ (x.approx idxm)).approx idxm - (cosRegQ (x.approx idxn)).approx idxn) ≤
        3 * RatQ.abs (x.approx idxm - x.approx idxn) +
        ((RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (p + 1))) +
        (RatQ.ofNat 2 * RatQ.invNat (6 * (p + 1)) +
        (RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (n + 1))))) := by
      have h12 := RatQ.le_trans htri1 (RatQ.add_le_add_left htri2 _)
      have hsum := RatQ.add_le_add hr1 (RatQ.add_le_add hr2 hr3)
      have hre : (RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (p + 1))) +
          ((3 * RatQ.abs (x.approx idxm - x.approx idxn) + RatQ.ofNat 2 * RatQ.invNat (6 * (p + 1))) +
          (RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (n + 1)))) =
          3 * RatQ.abs (x.approx idxm - x.approx idxn) +
          ((RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (p + 1))) +
          (RatQ.ofNat 2 * RatQ.invNat (6 * (p + 1)) +
          (RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (n + 1))))) := by
        rw [RatQ.add_assoc (3 * RatQ.abs (x.approx idxm - x.approx idxn)), RatQ.add_left_comm]
      exact RatQ.le_trans (RatQ.le_trans h12 hsum) (RatQ.le_of_eq hre)
    have hfin := RatQ.le_trans hcomb (RatQ.add_le_add h3x hrem)
    have hfin_eq : (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) +
        (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) =
        RatQ.invNat (m + 1) + RatQ.invNat (n + 1) := by
      have hre : (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) +
          (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) =
          (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (m + 1))) +
          (RatQ.invNat (2 * (n + 1)) + RatQ.invNat (2 * (n + 1))) := by
        simp only [RatQ.add_assoc, RatQ.add_left_comm]
      rw [hre, invNat_six_add_invNat_six_eq_invNat_three m, invNat_six_add_invNat_six_eq_invNat_three n]
    rwa [hfin_eq] at hfin

def sinRegC (x : RegReal) : RegReal where
  approx k := (sinRegQ (x.approx (6 * k + 5))).approx (6 * k + 5)
  regular m n := by
    let p := Nat.max m n
    let idxm := 6 * m + 5
    let idxn := 6 * n + 5
    let idxp := 6 * p + 5
    have hidxm : idxm + 1 = 6 * (m + 1) := by omega
    have hidxn : idxn + 1 = 6 * (n + 1) := by omega
    have hidxp : idxp + 1 = 6 * (p + 1) := by omega
    have htri1 := RatQ.abs_sub_le ((sinRegQ (x.approx idxm)).approx idxm)
      ((sinRegQ (x.approx idxm)).approx idxp) ((sinRegQ (x.approx idxn)).approx idxn)
    have htri2 := RatQ.abs_sub_le ((sinRegQ (x.approx idxm)).approx idxp)
      ((sinRegQ (x.approx idxn)).approx idxp) ((sinRegQ (x.approx idxn)).approx idxn)
    have hr1 := (sinRegQ (x.approx idxm)).regular idxm idxp
    have hr2 := sinRegQ_lipschitz (x.approx idxm) (x.approx idxn) idxp
    have hr3 := (sinRegQ (x.approx idxn)).regular idxp idxn
    rw [hidxm, hidxp] at hr1
    rw [hidxp] at hr2
    rw [hidxp, hidxn] at hr3
    have hrx := x.regular idxm idxn
    rw [hidxm, hidxn] at hrx
    have h3x : 3 * RatQ.abs (x.approx idxm - x.approx idxn) ≤
        RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1)) := by
      have h1 := RatQ.mul_le_mul_of_nonneg_left hrx three_nonneg_rat
      rw [RatQ.mul_add, three_mul_invNat_six m, three_mul_invNat_six n] at h1
      exact h1
    have hle_m : RatQ.invNat (6 * (p + 1)) ≤ RatQ.invNat (6 * (m + 1)) :=
      RatQ.invNat_le_invNat (by omega) (Nat.mul_le_mul_left 6 (Nat.succ_le_succ (Nat.le_max_left m n)))
    have hle_n : RatQ.invNat (6 * (p + 1)) ≤ RatQ.invNat (6 * (n + 1)) :=
      RatQ.invNat_le_invNat (by omega) (Nat.mul_le_mul_left 6 (Nat.succ_le_succ (Nat.le_max_right m n)))
    have hrem : (RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (p + 1))) +
        (RatQ.ofNat 2 * RatQ.invNat (6 * (p + 1)) +
        (RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (n + 1)))) ≤
        RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1)) := by
      have h2split : RatQ.ofNat 2 * RatQ.invNat (6 * (p + 1)) =
          RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (p + 1)) := by
        have : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
        rw [this, RatQ.add_mul, RatQ.one_mul]
      have hre : (RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (p + 1))) +
          ((RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (p + 1))) +
          (RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (n + 1)))) =
          (RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (p + 1))) +
          (RatQ.invNat (6 * (n + 1)) + RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (p + 1))) := by
        simp only [RatQ.add_left_comm, RatQ.add_comm]
      have hm3 : RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (p + 1)) ≤
          RatQ.invNat (2 * (m + 1)) := by
        have h3 : RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (m + 1)) =
            3 * RatQ.invNat (6 * (m + 1)) := by
          have : (3 : RatQ) = 1 + 1 + 1 := by decide
          rw [this, RatQ.add_mul, RatQ.add_mul, RatQ.one_mul]
        rw [← three_mul_invNat_six m, ← h3]
        exact RatQ.add_le_add (RatQ.add_le_add_left hle_m _) hle_m
      have hn3 : RatQ.invNat (6 * (n + 1)) + RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (p + 1)) ≤
          RatQ.invNat (2 * (n + 1)) := by
        have h3 : RatQ.invNat (6 * (n + 1)) + RatQ.invNat (6 * (n + 1)) + RatQ.invNat (6 * (n + 1)) =
            3 * RatQ.invNat (6 * (n + 1)) := by
          have : (3 : RatQ) = 1 + 1 + 1 := by decide
          rw [this, RatQ.add_mul, RatQ.add_mul, RatQ.one_mul]
        rw [← three_mul_invNat_six n, ← h3]
        exact RatQ.add_le_add (RatQ.add_le_add_left hle_n _) hle_n
      rw [h2split, hre]
      exact RatQ.add_le_add hm3 hn3
    have hcomb : RatQ.abs ((sinRegQ (x.approx idxm)).approx idxm - (sinRegQ (x.approx idxn)).approx idxn) ≤
        3 * RatQ.abs (x.approx idxm - x.approx idxn) +
        ((RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (p + 1))) +
        (RatQ.ofNat 2 * RatQ.invNat (6 * (p + 1)) +
        (RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (n + 1))))) := by
      have h12 := RatQ.le_trans htri1 (RatQ.add_le_add_left htri2 _)
      have hsum := RatQ.add_le_add hr1 (RatQ.add_le_add hr2 hr3)
      have hre : (RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (p + 1))) +
          ((3 * RatQ.abs (x.approx idxm - x.approx idxn) + RatQ.ofNat 2 * RatQ.invNat (6 * (p + 1))) +
          (RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (n + 1)))) =
          3 * RatQ.abs (x.approx idxm - x.approx idxn) +
          ((RatQ.invNat (6 * (m + 1)) + RatQ.invNat (6 * (p + 1))) +
          (RatQ.ofNat 2 * RatQ.invNat (6 * (p + 1)) +
          (RatQ.invNat (6 * (p + 1)) + RatQ.invNat (6 * (n + 1))))) := by
        rw [RatQ.add_assoc (3 * RatQ.abs (x.approx idxm - x.approx idxn)), RatQ.add_left_comm]
      exact RatQ.le_trans (RatQ.le_trans h12 hsum) (RatQ.le_of_eq hre)
    have hfin := RatQ.le_trans hcomb (RatQ.add_le_add h3x hrem)
    have hfin_eq : (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) +
        (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) =
        RatQ.invNat (m + 1) + RatQ.invNat (n + 1) := by
      have hre : (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) +
          (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) =
          (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (m + 1))) +
          (RatQ.invNat (2 * (n + 1)) + RatQ.invNat (2 * (n + 1))) := by
        simp only [RatQ.add_assoc, RatQ.add_left_comm]
      rw [hre, invNat_six_add_invNat_six_eq_invNat_three m, invNat_six_add_invNat_six_eq_invNat_three n]
    rwa [hfin_eq] at hfin

theorem cosRegC_resp_equiv {x y : RegReal} (h : RegReal.equiv x y) :
    RegReal.equiv (cosRegC x) (cosRegC y) := by
  intro k
  let idx := 6 * k + 5
  have hidx : idx + 1 = 6 * (k + 1) := by omega
  change RatQ.abs ((cosRegQ (x.approx idx)).approx idx - (cosRegQ (y.approx idx)).approx idx) ≤
    RatQ.ofNat 2 * RatQ.invNat (k + 1)
  have hlip := cosRegQ_lipschitz (x.approx idx) (y.approx idx) idx
  have hxy := h idx
  rw [hidx] at hlip hxy
  have h3 := RatQ.mul_le_mul_of_nonneg_left hxy three_nonneg_rat
  have h32 : 3 * (RatQ.ofNat 2 * RatQ.invNat (6 * (k + 1))) = RatQ.invNat (k + 1) := by
    rw [RatQ.mul_left_comm, three_mul_invNat_six k]
    have h2 : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
    rw [h2, RatQ.add_mul, RatQ.one_mul, invNat_six_add_invNat_six_eq_invNat_three k]
  rw [h32] at h3
  have h2le : RatQ.ofNat 2 * RatQ.invNat (6 * (k + 1)) ≤ RatQ.invNat (k + 1) := by
    have h1 := RatQ.invNat_le_invNat (m := 2 * (k + 1)) (n := 6 * (k + 1)) (by omega) (by omega)
    have h2m := RatQ.mul_le_mul_of_nonneg_left h1 (RatQ.ofNat_nonneg 2)
    have h2eq : RatQ.ofNat 2 * RatQ.invNat (2 * (k + 1)) = RatQ.invNat (k + 1) := by
      have h2 : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
      rw [h2, RatQ.add_mul, RatQ.one_mul, invNat_six_add_invNat_six_eq_invNat_three k]
    rwa [h2eq] at h2m
  have hsum := RatQ.le_trans hlip (RatQ.add_le_add h3 h2le)
  have h2eq : RatQ.invNat (k + 1) + RatQ.invNat (k + 1) = RatQ.ofNat 2 * RatQ.invNat (k + 1) := by
    have h2 : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
    rw [h2, RatQ.add_mul, RatQ.one_mul]
  rwa [h2eq] at hsum

theorem sinRegC_resp_equiv {x y : RegReal} (h : RegReal.equiv x y) :
    RegReal.equiv (sinRegC x) (sinRegC y) := by
  intro k
  let idx := 6 * k + 5
  have hidx : idx + 1 = 6 * (k + 1) := by omega
  change RatQ.abs ((sinRegQ (x.approx idx)).approx idx - (sinRegQ (y.approx idx)).approx idx) ≤
    RatQ.ofNat 2 * RatQ.invNat (k + 1)
  have hlip := sinRegQ_lipschitz (x.approx idx) (y.approx idx) idx
  have hxy := h idx
  rw [hidx] at hlip hxy
  have h3 := RatQ.mul_le_mul_of_nonneg_left hxy three_nonneg_rat
  have h32 : 3 * (RatQ.ofNat 2 * RatQ.invNat (6 * (k + 1))) = RatQ.invNat (k + 1) := by
    rw [RatQ.mul_left_comm, three_mul_invNat_six k]
    have h2 : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
    rw [h2, RatQ.add_mul, RatQ.one_mul, invNat_six_add_invNat_six_eq_invNat_three k]
  rw [h32] at h3
  have h2le : RatQ.ofNat 2 * RatQ.invNat (6 * (k + 1)) ≤ RatQ.invNat (k + 1) := by
    have h1 := RatQ.invNat_le_invNat (m := 2 * (k + 1)) (n := 6 * (k + 1)) (by omega) (by omega)
    have h2m := RatQ.mul_le_mul_of_nonneg_left h1 (RatQ.ofNat_nonneg 2)
    have h2eq : RatQ.ofNat 2 * RatQ.invNat (2 * (k + 1)) = RatQ.invNat (k + 1) := by
      have h2 : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
      rw [h2, RatQ.add_mul, RatQ.one_mul, invNat_six_add_invNat_six_eq_invNat_three k]
    rwa [h2eq] at h2m
  have hsum := RatQ.le_trans hlip (RatQ.add_le_add h3 h2le)
  have h2eq : RatQ.invNat (k + 1) + RatQ.invNat (k + 1) = RatQ.ofNat 2 * RatQ.invNat (k + 1) := by
    have h2 : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
    rw [h2, RatQ.add_mul, RatQ.one_mul]
  rwa [h2eq] at hsum

def cosCReal : CReal → CReal :=
  Quot.lift (fun x => CReal.mk (cosRegC x)) (fun _ _ h => CReal.sound (cosRegC_resp_equiv h))

def sinCReal : CReal → CReal :=
  Quot.lift (fun x => CReal.mk (sinRegC x)) (fun _ _ h => CReal.sound (sinRegC_resp_equiv h))

theorem cosCReal_ofRat (q : RatQ) : cosCReal (CReal.ofRat q) = cosQ q := by
  apply CReal.sound
  intro k
  change RatQ.abs ((cosRegQ q).approx (6 * k + 5) - (cosRegQ q).approx k) ≤
    RatQ.ofNat 2 * RatQ.invNat (k + 1)
  have h := (cosRegQ q).regular (6 * k + 5) k
  have hle : RatQ.invNat (6 * k + 5 + 1) ≤ RatQ.invNat (k + 1) :=
    RatQ.invNat_le_invNat (Nat.succ_pos k) (by omega)
  have h2 : RatQ.invNat (k + 1) + RatQ.invNat (k + 1) = RatQ.ofNat 2 * RatQ.invNat (k + 1) := by
    have : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
    rw [this, RatQ.add_mul, RatQ.one_mul]
  exact RatQ.le_trans h (by rw [← h2]; exact RatQ.add_le_add_right hle _)

theorem sinCReal_ofRat (q : RatQ) : sinCReal (CReal.ofRat q) = sinQ q := by
  apply CReal.sound
  intro k
  change RatQ.abs ((sinRegQ q).approx (6 * k + 5) - (sinRegQ q).approx k) ≤
    RatQ.ofNat 2 * RatQ.invNat (k + 1)
  have h := (sinRegQ q).regular (6 * k + 5) k
  have hle : RatQ.invNat (6 * k + 5 + 1) ≤ RatQ.invNat (k + 1) :=
    RatQ.invNat_le_invNat (Nat.succ_pos k) (by omega)
  have h2 : RatQ.invNat (k + 1) + RatQ.invNat (k + 1) = RatQ.ofNat 2 * RatQ.invNat (k + 1) := by
    have : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
    rw [this, RatQ.add_mul, RatQ.one_mul]
  exact RatQ.le_trans h (by rw [← h2]; exact RatQ.add_le_add_right hle _)

theorem cosCReal_zero : cosCReal 0 = 1 := by
  change cosCReal (CReal.ofRat 0) = 1
  rw [cosCReal_ofRat, cosQ_zero]

theorem sinCReal_zero : sinCReal 0 = 0 := by
  change sinCReal (CReal.ofRat 0) = 0
  rw [sinCReal_ofRat, sinQ_zero]

theorem cosCReal_neg (x : CReal) : cosCReal (-x) = cosCReal x := by
  induction x using Quot.ind with
  | _ a =>
    apply CReal.sound
    intro k
    let idx := 6 * k + 5
    change RatQ.abs ((cosRegQ (-a.approx idx)).approx idx - (cosRegQ (a.approx idx)).approx idx) ≤ _
    have heq : RegReal.equiv (cosRegQ (-a.approx idx)) (cosRegQ (a.approx idx)) :=
      (CReal.mk_eq_mk_iff _ _).mp (cosQ_neg (a.approx idx))
    have hle : RatQ.invNat (idx + 1) ≤ RatQ.invNat (k + 1) :=
      RatQ.invNat_le_invNat (Nat.succ_pos k) (by omega)
    exact RatQ.le_trans (heq idx) (RatQ.mul_le_mul_of_nonneg_left hle (RatQ.ofNat_nonneg 2))

theorem sinCReal_neg (x : CReal) : sinCReal (-x) = -sinCReal x := by
  induction x using Quot.ind with
  | _ a =>
    apply CReal.sound
    intro k
    let idx := 6 * k + 5
    change RatQ.abs ((sinRegQ (-a.approx idx)).approx idx - -(sinRegQ (a.approx idx)).approx idx) ≤ _
    have heq : RegReal.equiv (sinRegQ (-a.approx idx)) (RegReal.neg (sinRegQ (a.approx idx))) :=
      (CReal.mk_eq_mk_iff _ _).mp (sinQ_neg (a.approx idx))
    have hle : RatQ.invNat (idx + 1) ≤ RatQ.invNat (k + 1) :=
      RatQ.invNat_le_invNat (Nat.succ_pos k) (by omega)
    exact RatQ.le_trans (heq idx) (RatQ.mul_le_mul_of_nonneg_left hle (RatQ.ofNat_nonneg 2))

private theorem boundNat_cosRegQ_le (q : RatQ) : RegReal.boundNat (cosRegQ q) ≤ 4 := by
  unfold RegReal.boundNat
  have hab := abs_cosRegQ_approx_le q 0
  have h11 : (1 : RatQ) + RatQ.invNat 1 = RatQ.ofNat 2 := by
    rw [RatQ.invNat_eq_one_div 1 (by omega), div_ofNat_one]; decide
  rw [h11] at hab
  have hceil := RatQ.ceilNat_le_of_le hab
  omega

private theorem boundNat_sinRegQ_le (q : RatQ) : RegReal.boundNat (sinRegQ q) ≤ 4 := by
  unfold RegReal.boundNat
  have hab := abs_sinRegQ_approx_le q 0
  have h11 : (1 : RatQ) + RatQ.invNat 1 = RatQ.ofNat 2 := by
    rw [RatQ.invNat_eq_one_div 1 (by omega), div_ofNat_one]; decide
  rw [h11] at hab
  have hceil := RatQ.ceilNat_le_of_le hab
  omega

theorem cosCReal_add (x y : CReal) :
    cosCReal (x + y) = cosCReal x * cosCReal y - sinCReal x * sinCReal y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      apply CReal.sound
      apply RegReal.equiv_of_forall_eps
      intro eps heps
      let K1 := Nat.max (RegReal.boundNat (cosRegC a)) (RegReal.boundNat (cosRegC b))
      let K2 := Nat.max (RegReal.boundNat (sinRegC a)) (RegReal.boundNat (sinRegC b))
      let C := 55 + 4 * K1 + 4 * K2
      let M := RatQ.ceilNat (RatQ.ofNat C / eps)
      refine ⟨M, ?_⟩
      intro m hm
      let idx := 6 * m + 5
      have hidx : idx + 1 = 6 * (m + 1) := by omega
      have hinv_le : RatQ.invNat (idx + 1) ≤ RatQ.invNat (m + 1) :=
        RatQ.invNat_le_invNat (Nat.succ_pos m) (by omega)
      let qx := a.approx idx
      let qy := b.approx idx
      let qxy := (RegReal.add a b).approx idx
      have hqxy_diff : RatQ.abs (qxy - (qx + qy)) ≤ RatQ.ofNat 3 * RatQ.invNat (idx + 1) :=
        RegReal.approx_add_sub_le a b idx
      have hlip := cosRegQ_lipschitz qxy (qx + qy) idx
      have hstep1 : RatQ.abs ((cosRegC (RegReal.add a b)).approx m - (cosRegQ (qx + qy)).approx idx) ≤
          RatQ.ofNat 11 * RatQ.invNat (idx + 1) := by
        have h1 : 3 * RatQ.abs (qxy - (qx + qy)) ≤ RatQ.ofNat 9 * RatQ.invNat (idx + 1) := by
          have h := RatQ.mul_le_mul_of_nonneg_left hqxy_diff three_nonneg_rat
          rw [← RatQ.mul_assoc] at h
          have h33 : (3 : RatQ) * RatQ.ofNat 3 = RatQ.ofNat 9 := by decide
          rwa [h33] at h
        have h2 := RatQ.le_trans hlip (RatQ.add_le_add_right h1 _)
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at h2
        exact h2
      have hstep2 : RatQ.abs ((cosRegQ (qx + qy)).approx idx -
          ((cosRegQ qx).approx idx * (cosRegQ qy).approx idx -
           (sinRegQ qx).approx idx * (sinRegQ qy).approx idx)) ≤
          RatQ.ofNat 37 * RatQ.invNat (idx + 1) := by
        have heq : RegReal.equiv (cosRegQ (qx + qy))
            (RegReal.sub (RegReal.mul (cosRegQ qx) (cosRegQ qy)) (RegReal.mul (sinRegQ qx) (sinRegQ qy))) :=
          (CReal.mk_eq_mk_iff _ _).mp (cosQ_add qx qy)
        have he1 := heq idx
        have hsub_app := RegReal.approx_add_sub_le (RegReal.mul (cosRegQ qx) (cosRegQ qy))
          (RegReal.neg (RegReal.mul (sinRegQ qx) (sinRegQ qy))) idx
        have hm1 := RegReal.approx_mul_sub_le (cosRegQ qx) (cosRegQ qy) idx
        have hm2 := RegReal.approx_mul_sub_le (sinRegQ qx) (sinRegQ qy) idx
        have hK1 : 4 * Nat.max (RegReal.boundNat (cosRegQ qx)) (RegReal.boundNat (cosRegQ qy)) ≤ 16 := by
          have hm : Nat.max (RegReal.boundNat (cosRegQ qx)) (RegReal.boundNat (cosRegQ qy)) ≤ 4 :=
            Nat.max_le.mpr ⟨boundNat_cosRegQ_le qx, boundNat_cosRegQ_le qy⟩
          omega
        have hK2 : 4 * Nat.max (RegReal.boundNat (sinRegQ qx)) (RegReal.boundNat (sinRegQ qy)) ≤ 16 := by
          have hm : Nat.max (RegReal.boundNat (sinRegQ qx)) (RegReal.boundNat (sinRegQ qy)) ≤ 4 :=
            Nat.max_le.mpr ⟨boundNat_sinRegQ_le qx, boundNat_sinRegQ_le qy⟩
          omega
        have hm1' : RatQ.abs ((RegReal.mul (cosRegQ qx) (cosRegQ qy)).approx idx -
            (cosRegQ qx).approx idx * (cosRegQ qy).approx idx) ≤
            RatQ.ofNat 16 * RatQ.invNat (idx + 1) :=
          RatQ.le_trans hm1 (RatQ.mul_le_mul_of_nonneg_right (RatQ.ofNat_le_ofNat hK1)
            (RatQ.invNat_nonneg (Nat.succ_pos idx)))
        have hm2' : RatQ.abs ((RegReal.mul (sinRegQ qx) (sinRegQ qy)).approx idx -
            (sinRegQ qx).approx idx * (sinRegQ qy).approx idx) ≤
            RatQ.ofNat 16 * RatQ.invNat (idx + 1) :=
          RatQ.le_trans hm2 (RatQ.mul_le_mul_of_nonneg_right (RatQ.ofNat_le_ofNat hK2)
            (RatQ.invNat_nonneg (Nat.succ_pos idx)))
        have ht1 := RatQ.abs_sub_le ((cosRegQ (qx + qy)).approx idx)
          ((RegReal.sub (RegReal.mul (cosRegQ qx) (cosRegQ qy)) (RegReal.mul (sinRegQ qx) (sinRegQ qy))).approx idx)
          ((cosRegQ qx).approx idx * (cosRegQ qy).approx idx - (sinRegQ qx).approx idx * (sinRegQ qy).approx idx)
        have ht2 := RatQ.abs_sub_le
          ((RegReal.sub (RegReal.mul (cosRegQ qx) (cosRegQ qy)) (RegReal.mul (sinRegQ qx) (sinRegQ qy))).approx idx)
          ((RegReal.mul (cosRegQ qx) (cosRegQ qy)).approx idx + -(RegReal.mul (sinRegQ qx) (sinRegQ qy)).approx idx)
          ((cosRegQ qx).approx idx * (cosRegQ qy).approx idx - (sinRegQ qx).approx idx * (sinRegQ qy).approx idx)
        have hsp : ((RegReal.mul (cosRegQ qx) (cosRegQ qy)).approx idx + -(RegReal.mul (sinRegQ qx) (sinRegQ qy)).approx idx) -
            ((cosRegQ qx).approx idx * (cosRegQ qy).approx idx - (sinRegQ qx).approx idx * (sinRegQ qy).approx idx) =
            ((RegReal.mul (cosRegQ qx) (cosRegQ qy)).approx idx - (cosRegQ qx).approx idx * (cosRegQ qy).approx idx) -
            ((RegReal.mul (sinRegQ qx) (sinRegQ qy)).approx idx - (sinRegQ qx).approx idx * (sinRegQ qy).approx idx) := by
          rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
              RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_add, RatQ.neg_neg]
          simp only [RatQ.add_assoc, RatQ.add_left_comm]
        rw [hsp] at ht2
        have hmid : RatQ.abs (((RegReal.mul (cosRegQ qx) (cosRegQ qy)).approx idx - (cosRegQ qx).approx idx * (cosRegQ qy).approx idx) -
            ((RegReal.mul (sinRegQ qx) (sinRegQ qy)).approx idx - (sinRegQ qx).approx idx * (sinRegQ qy).approx idx)) ≤
            RatQ.ofNat 32 * RatQ.invNat (idx + 1) := by
          rw [RatQ.sub_eq_add_neg]
          have ha := RatQ.abs_add_le
            ((RegReal.mul (cosRegQ qx) (cosRegQ qy)).approx idx - (cosRegQ qx).approx idx * (cosRegQ qy).approx idx)
            (-((RegReal.mul (sinRegQ qx) (sinRegQ qy)).approx idx - (sinRegQ qx).approx idx * (sinRegQ qy).approx idx))
          rw [RatQ.abs_neg] at ha
          have hb := RatQ.add_le_add hm1' hm2'
          rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hb
          exact RatQ.le_trans ha hb
        have hright := RatQ.le_trans ht2 (RatQ.add_le_add hsub_app hmid)
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hright
        have htot := RatQ.le_trans ht1 (RatQ.add_le_add he1 hright)
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at htot
        exact htot
      have hstep3 : RatQ.abs ((RegReal.sub (RegReal.mul (cosRegC a) (cosRegC b))
            (RegReal.mul (sinRegC a) (sinRegC b))).approx m -
          ((cosRegQ qx).approx idx * (cosRegQ qy).approx idx -
           (sinRegQ qx).approx idx * (sinRegQ qy).approx idx)) ≤
          RatQ.ofNat (3 + 4 * K1 + 4 * K2) * RatQ.invNat (m + 1) := by
        have hsub_app := RegReal.approx_add_sub_le (RegReal.mul (cosRegC a) (cosRegC b))
          (RegReal.neg (RegReal.mul (sinRegC a) (sinRegC b))) m
        have hm1 := RegReal.approx_mul_sub_le (cosRegC a) (cosRegC b) m
        have hm2 := RegReal.approx_mul_sub_le (sinRegC a) (sinRegC b) m
        have ht := RatQ.abs_sub_le
          ((RegReal.sub (RegReal.mul (cosRegC a) (cosRegC b)) (RegReal.mul (sinRegC a) (sinRegC b))).approx m)
          ((RegReal.mul (cosRegC a) (cosRegC b)).approx m + -(RegReal.mul (sinRegC a) (sinRegC b)).approx m)
          ((cosRegC a).approx m * (cosRegC b).approx m - (sinRegC a).approx m * (sinRegC b).approx m)
        have hsp : ((RegReal.mul (cosRegC a) (cosRegC b)).approx m + -(RegReal.mul (sinRegC a) (sinRegC b)).approx m) -
            ((cosRegC a).approx m * (cosRegC b).approx m - (sinRegC a).approx m * (sinRegC b).approx m) =
            ((RegReal.mul (cosRegC a) (cosRegC b)).approx m - (cosRegC a).approx m * (cosRegC b).approx m) -
            ((RegReal.mul (sinRegC a) (sinRegC b)).approx m - (sinRegC a).approx m * (sinRegC b).approx m) := by
          rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
              RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_add, RatQ.neg_neg]
          simp only [RatQ.add_assoc, RatQ.add_left_comm]
        rw [hsp] at ht
        have hmid : RatQ.abs (((RegReal.mul (cosRegC a) (cosRegC b)).approx m - (cosRegC a).approx m * (cosRegC b).approx m) -
            ((RegReal.mul (sinRegC a) (sinRegC b)).approx m - (sinRegC a).approx m * (sinRegC b).approx m)) ≤
            RatQ.ofNat (4 * K1 + 4 * K2) * RatQ.invNat (m + 1) := by
          rw [RatQ.sub_eq_add_neg]
          have ha := RatQ.abs_add_le
            ((RegReal.mul (cosRegC a) (cosRegC b)).approx m - (cosRegC a).approx m * (cosRegC b).approx m)
            (-((RegReal.mul (sinRegC a) (sinRegC b)).approx m - (sinRegC a).approx m * (sinRegC b).approx m))
          rw [RatQ.abs_neg] at ha
          have hb := RatQ.add_le_add hm1 hm2
          rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hb
          exact RatQ.le_trans ha hb
        have htot := RatQ.le_trans ht (RatQ.add_le_add hsub_app hmid)
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at htot
        have he : 3 + (4 * K1 + 4 * K2) = 3 + 4 * K1 + 4 * K2 := by omega
        rw [he] at htot
        exact htot
      have h12 : RatQ.abs ((cosRegC (RegReal.add a b)).approx m -
          ((cosRegQ qx).approx idx * (cosRegQ qy).approx idx -
           (sinRegQ qx).approx idx * (sinRegQ qy).approx idx)) ≤
          RatQ.ofNat 48 * RatQ.invNat (m + 1) := by
        have ht := RatQ.abs_sub_le ((cosRegC (RegReal.add a b)).approx m) ((cosRegQ (qx + qy)).approx idx)
          ((cosRegQ qx).approx idx * (cosRegQ qy).approx idx - (sinRegQ qx).approx idx * (sinRegQ qy).approx idx)
        have hs := RatQ.add_le_add hstep1 hstep2
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hs
        exact RatQ.le_trans (RatQ.le_trans ht hs)
          (RatQ.mul_le_mul_of_nonneg_left hinv_le (RatQ.ofNat_nonneg 48))
      have htfin := RatQ.abs_sub_le ((cosRegC (RegReal.add a b)).approx m)
        ((cosRegQ qx).approx idx * (cosRegQ qy).approx idx - (sinRegQ qx).approx idx * (sinRegQ qy).approx idx)
        ((RegReal.sub (RegReal.mul (cosRegC a) (cosRegC b)) (RegReal.mul (sinRegC a) (sinRegC b))).approx m)
      rw [RatQ.abs_sub_comm ((cosRegQ qx).approx idx * (cosRegQ qy).approx idx -
          (sinRegQ qx).approx idx * (sinRegQ qy).approx idx)] at htfin
      have hsfin := RatQ.add_le_add h12 hstep3
      rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hsfin
      have hleC : 48 + (3 + 4 * K1 + 4 * K2) ≤ C := by omega
      have hCbound : RatQ.ofNat C * RatQ.invNat (m + 1) ≤ eps := by
        rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
            RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
        have hM : RatQ.ofNat C / eps ≤ RatQ.ofNat (m + 1) :=
          RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
        have := (RatQ.div_le_iff heps).mp hM
        rwa [RatQ.mul_comm] at this
      exact RatQ.le_trans (RatQ.le_trans htfin hsfin)
        (RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right (RatQ.ofNat_le_ofNat hleC)
          (RatQ.invNat_nonneg (Nat.succ_pos m))) hCbound)

theorem sinCReal_add (x y : CReal) :
    sinCReal (x + y) = sinCReal x * cosCReal y + cosCReal x * sinCReal y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      apply CReal.sound
      apply RegReal.equiv_of_forall_eps
      intro eps heps
      let K1 := Nat.max (RegReal.boundNat (sinRegC a)) (RegReal.boundNat (cosRegC b))
      let K2 := Nat.max (RegReal.boundNat (cosRegC a)) (RegReal.boundNat (sinRegC b))
      let C := 55 + 4 * K1 + 4 * K2
      let M := RatQ.ceilNat (RatQ.ofNat C / eps)
      refine ⟨M, ?_⟩
      intro m hm
      let idx := 6 * m + 5
      have hinv_le : RatQ.invNat (idx + 1) ≤ RatQ.invNat (m + 1) :=
        RatQ.invNat_le_invNat (Nat.succ_pos m) (by omega)
      let qx := a.approx idx
      let qy := b.approx idx
      let qxy := (RegReal.add a b).approx idx
      have hqxy_diff : RatQ.abs (qxy - (qx + qy)) ≤ RatQ.ofNat 3 * RatQ.invNat (idx + 1) :=
        RegReal.approx_add_sub_le a b idx
      have hlip := sinRegQ_lipschitz qxy (qx + qy) idx
      have hstep1 : RatQ.abs ((sinRegC (RegReal.add a b)).approx m - (sinRegQ (qx + qy)).approx idx) ≤
          RatQ.ofNat 11 * RatQ.invNat (idx + 1) := by
        have h1 : 3 * RatQ.abs (qxy - (qx + qy)) ≤ RatQ.ofNat 9 * RatQ.invNat (idx + 1) := by
          have h := RatQ.mul_le_mul_of_nonneg_left hqxy_diff three_nonneg_rat
          rw [← RatQ.mul_assoc] at h
          have h33 : (3 : RatQ) * RatQ.ofNat 3 = RatQ.ofNat 9 := by decide
          rwa [h33] at h
        have h2 := RatQ.le_trans hlip (RatQ.add_le_add_right h1 _)
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at h2
        exact h2
      have hstep2 : RatQ.abs ((sinRegQ (qx + qy)).approx idx -
          ((sinRegQ qx).approx idx * (cosRegQ qy).approx idx +
           (cosRegQ qx).approx idx * (sinRegQ qy).approx idx)) ≤
          RatQ.ofNat 37 * RatQ.invNat (idx + 1) := by
        have heq : RegReal.equiv (sinRegQ (qx + qy))
            (RegReal.add (RegReal.mul (sinRegQ qx) (cosRegQ qy)) (RegReal.mul (cosRegQ qx) (sinRegQ qy))) :=
          (CReal.mk_eq_mk_iff _ _).mp (sinQ_add qx qy)
        have he1 := heq idx
        have hadd_app := RegReal.approx_add_sub_le (RegReal.mul (sinRegQ qx) (cosRegQ qy))
          (RegReal.mul (cosRegQ qx) (sinRegQ qy)) idx
        have hm1 := RegReal.approx_mul_sub_le (sinRegQ qx) (cosRegQ qy) idx
        have hm2 := RegReal.approx_mul_sub_le (cosRegQ qx) (sinRegQ qy) idx
        have hK1 : 4 * Nat.max (RegReal.boundNat (sinRegQ qx)) (RegReal.boundNat (cosRegQ qy)) ≤ 16 := by
          have hm : Nat.max (RegReal.boundNat (sinRegQ qx)) (RegReal.boundNat (cosRegQ qy)) ≤ 4 :=
            Nat.max_le.mpr ⟨boundNat_sinRegQ_le qx, boundNat_cosRegQ_le qy⟩
          omega
        have hK2 : 4 * Nat.max (RegReal.boundNat (cosRegQ qx)) (RegReal.boundNat (sinRegQ qy)) ≤ 16 := by
          have hm : Nat.max (RegReal.boundNat (cosRegQ qx)) (RegReal.boundNat (sinRegQ qy)) ≤ 4 :=
            Nat.max_le.mpr ⟨boundNat_cosRegQ_le qx, boundNat_sinRegQ_le qy⟩
          omega
        have hm1' : RatQ.abs ((RegReal.mul (sinRegQ qx) (cosRegQ qy)).approx idx -
            (sinRegQ qx).approx idx * (cosRegQ qy).approx idx) ≤
            RatQ.ofNat 16 * RatQ.invNat (idx + 1) :=
          RatQ.le_trans hm1 (RatQ.mul_le_mul_of_nonneg_right (RatQ.ofNat_le_ofNat hK1)
            (RatQ.invNat_nonneg (Nat.succ_pos idx)))
        have hm2' : RatQ.abs ((RegReal.mul (cosRegQ qx) (sinRegQ qy)).approx idx -
            (cosRegQ qx).approx idx * (sinRegQ qy).approx idx) ≤
            RatQ.ofNat 16 * RatQ.invNat (idx + 1) :=
          RatQ.le_trans hm2 (RatQ.mul_le_mul_of_nonneg_right (RatQ.ofNat_le_ofNat hK2)
            (RatQ.invNat_nonneg (Nat.succ_pos idx)))
        have ht1 := RatQ.abs_sub_le ((sinRegQ (qx + qy)).approx idx)
          ((RegReal.add (RegReal.mul (sinRegQ qx) (cosRegQ qy)) (RegReal.mul (cosRegQ qx) (sinRegQ qy))).approx idx)
          ((sinRegQ qx).approx idx * (cosRegQ qy).approx idx + (cosRegQ qx).approx idx * (sinRegQ qy).approx idx)
        have ht2 := RatQ.abs_sub_le
          ((RegReal.add (RegReal.mul (sinRegQ qx) (cosRegQ qy)) (RegReal.mul (cosRegQ qx) (sinRegQ qy))).approx idx)
          ((RegReal.mul (sinRegQ qx) (cosRegQ qy)).approx idx + (RegReal.mul (cosRegQ qx) (sinRegQ qy)).approx idx)
          ((sinRegQ qx).approx idx * (cosRegQ qy).approx idx + (cosRegQ qx).approx idx * (sinRegQ qy).approx idx)
        have hsp : ((RegReal.mul (sinRegQ qx) (cosRegQ qy)).approx idx + (RegReal.mul (cosRegQ qx) (sinRegQ qy)).approx idx) -
            ((sinRegQ qx).approx idx * (cosRegQ qy).approx idx + (cosRegQ qx).approx idx * (sinRegQ qy).approx idx) =
            ((RegReal.mul (sinRegQ qx) (cosRegQ qy)).approx idx - (sinRegQ qx).approx idx * (cosRegQ qy).approx idx) +
            ((RegReal.mul (cosRegQ qx) (sinRegQ qy)).approx idx - (cosRegQ qx).approx idx * (sinRegQ qy).approx idx) := by
          rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
          simp only [RatQ.add_assoc, RatQ.add_left_comm]
        rw [hsp] at ht2
        have hmid := RatQ.le_trans (RatQ.abs_add_le _ _) (RatQ.add_le_add hm1' hm2')
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hmid
        have hright := RatQ.le_trans ht2 (RatQ.add_le_add hadd_app hmid)
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hright
        have htot := RatQ.le_trans ht1 (RatQ.add_le_add he1 hright)
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at htot
        exact htot
      have hstep3 : RatQ.abs ((RegReal.add (RegReal.mul (sinRegC a) (cosRegC b))
            (RegReal.mul (cosRegC a) (sinRegC b))).approx m -
          ((sinRegQ qx).approx idx * (cosRegQ qy).approx idx +
           (cosRegQ qx).approx idx * (sinRegQ qy).approx idx)) ≤
          RatQ.ofNat (3 + 4 * K1 + 4 * K2) * RatQ.invNat (m + 1) := by
        have hadd_app := RegReal.approx_add_sub_le (RegReal.mul (sinRegC a) (cosRegC b))
          (RegReal.mul (cosRegC a) (sinRegC b)) m
        have hm1 := RegReal.approx_mul_sub_le (sinRegC a) (cosRegC b) m
        have hm2 := RegReal.approx_mul_sub_le (cosRegC a) (sinRegC b) m
        have ht := RatQ.abs_sub_le
          ((RegReal.add (RegReal.mul (sinRegC a) (cosRegC b)) (RegReal.mul (cosRegC a) (sinRegC b))).approx m)
          ((RegReal.mul (sinRegC a) (cosRegC b)).approx m + (RegReal.mul (cosRegC a) (sinRegC b)).approx m)
          ((sinRegC a).approx m * (cosRegC b).approx m + (cosRegC a).approx m * (sinRegC b).approx m)
        have hsp : ((RegReal.mul (sinRegC a) (cosRegC b)).approx m + (RegReal.mul (cosRegC a) (sinRegC b)).approx m) -
            ((sinRegC a).approx m * (cosRegC b).approx m + (cosRegC a).approx m * (sinRegC b).approx m) =
            ((RegReal.mul (sinRegC a) (cosRegC b)).approx m - (sinRegC a).approx m * (cosRegC b).approx m) +
            ((RegReal.mul (cosRegC a) (sinRegC b)).approx m - (cosRegC a).approx m * (sinRegC b).approx m) := by
          rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
          simp only [RatQ.add_assoc, RatQ.add_left_comm]
        rw [hsp] at ht
        have hmid := RatQ.le_trans (RatQ.abs_add_le _ _) (RatQ.add_le_add hm1 hm2)
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hmid
        have htot := RatQ.le_trans ht (RatQ.add_le_add hadd_app hmid)
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at htot
        have he : 3 + (4 * K1 + 4 * K2) = 3 + 4 * K1 + 4 * K2 := by omega
        rw [he] at htot
        exact htot
      have h12 : RatQ.abs ((sinRegC (RegReal.add a b)).approx m -
          ((sinRegQ qx).approx idx * (cosRegQ qy).approx idx +
           (cosRegQ qx).approx idx * (sinRegQ qy).approx idx)) ≤
          RatQ.ofNat 48 * RatQ.invNat (m + 1) := by
        have ht := RatQ.abs_sub_le ((sinRegC (RegReal.add a b)).approx m) ((sinRegQ (qx + qy)).approx idx)
          ((sinRegQ qx).approx idx * (cosRegQ qy).approx idx + (cosRegQ qx).approx idx * (sinRegQ qy).approx idx)
        have hs := RatQ.add_le_add hstep1 hstep2
        rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hs
        exact RatQ.le_trans (RatQ.le_trans ht hs)
          (RatQ.mul_le_mul_of_nonneg_left hinv_le (RatQ.ofNat_nonneg 48))
      have htfin := RatQ.abs_sub_le ((sinRegC (RegReal.add a b)).approx m)
        ((sinRegQ qx).approx idx * (cosRegQ qy).approx idx + (cosRegQ qx).approx idx * (sinRegQ qy).approx idx)
        ((RegReal.add (RegReal.mul (sinRegC a) (cosRegC b)) (RegReal.mul (cosRegC a) (sinRegC b))).approx m)
      rw [RatQ.abs_sub_comm ((sinRegQ qx).approx idx * (cosRegQ qy).approx idx +
          (cosRegQ qx).approx idx * (sinRegQ qy).approx idx)] at htfin
      have hsfin := RatQ.add_le_add h12 hstep3
      rw [← RatQ.add_mul, ← RatQ.ofNat_add] at hsfin
      have hleC : 48 + (3 + 4 * K1 + 4 * K2) ≤ C := by omega
      have hCbound : RatQ.ofNat C * RatQ.invNat (m + 1) ≤ eps := by
        rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
            RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
        have hM : RatQ.ofNat C / eps ≤ RatQ.ofNat (m + 1) :=
          RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
        have := (RatQ.div_le_iff heps).mp hM
        rwa [RatQ.mul_comm] at this
      exact RatQ.le_trans (RatQ.le_trans htfin hsfin)
        (RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right (RatQ.ofNat_le_ofNat hleC)
          (RatQ.invNat_nonneg (Nat.succ_pos m))) hCbound)

theorem cosCReal_sq_add_sinCReal_sq (x : CReal) :
    cosCReal x * cosCReal x + sinCReal x * sinCReal x = 1 := by
  have h := cosCReal_add x (-x)
  rw [CReal.add_neg_cancel, cosCReal_zero, cosCReal_neg, sinCReal_neg,
      CReal.mul_neg, CReal.sub_eq_add_neg, CReal.neg_neg] at h
  exact h.symm

theorem cosCReal_sub (x y : CReal) :
    cosCReal (x - y) = cosCReal x * cosCReal y + sinCReal x * sinCReal y := by
  rw [CReal.sub_eq_add_neg, cosCReal_add, cosCReal_neg, sinCReal_neg,
      CReal.mul_neg, CReal.sub_eq_add_neg, CReal.neg_neg]

theorem cosCReal_add_add_sub (x y : CReal) :
    cosCReal (x + y) + cosCReal (x - y) = 2 * cosCReal x * cosCReal y := by
  rw [cosCReal_add, cosCReal_sub, CReal.sub_eq_add_neg, CReal.add_assoc,
      CReal.add_left_comm (-(sinCReal x * sinCReal y)), CReal.neg_add_cancel, CReal.add_zero]
  have h2 : (2 : CReal) = 1 + 1 := by
    change CReal.ofRat (RatQ.ofNat 2) = CReal.ofRat (RatQ.ofNat 1) + CReal.ofRat (RatQ.ofNat 1)
    rw [← CReal.ofRat_add]
    have : RatQ.ofNat 2 = RatQ.ofNat 1 + RatQ.ofNat 1 := by decide
    rw [this]
  rw [h2, CReal.add_mul, CReal.one_mul, CReal.add_mul]

theorem cosCReal_double (x : CReal) :
    cosCReal (x + x) = 2 * cosCReal x * cosCReal x - 1 := by
  have h := cosCReal_add_add_sub x x
  rw [CReal.sub_self, cosCReal_zero] at h
  calc cosCReal (x + x) = (cosCReal (x + x) + 1) - 1 := (CReal.add_sub_cancel _ _).symm
    _ = 2 * cosCReal x * cosCReal x - 1 := by rw [h]

/-! ### Part 8: Alternating Maclaurin brackets on `[0, 2]` for constructive IVT -/

private theorem expTerm_pair_step_cos {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (j : Nat) (hj : 1 ≤ j) :
    expTerm x (2 * j + 2) ≤ expTerm x (2 * j) := by
  rw [expTerm_succ, expTerm_succ]
  have hmul : expTerm x (2 * j) * x / RatQ.ofNat (2 * j + 1) * x / RatQ.ofNat (2 * j + 2) =
      expTerm x (2 * j) * (x * x) / RatQ.ofNat ((2 * j + 1) * (2 * j + 2)) := by
    have h1 : RatQ.ofNat (2 * j + 1) ≠ 0 := RatQ.ofNat_ne_zero (by omega)
    have h2 : RatQ.ofNat (2 * j + 2) ≠ 0 := RatQ.ofNat_ne_zero (by omega)
    rw [RatQ.div_mul_eq_mul_div, RatQ.mul_assoc, RatQ.ofNat_mul]
    change (expTerm x (2 * j) * (x * x) / RatQ.ofNat (2 * j + 1)) * RatQ.inv (RatQ.ofNat (2 * j + 2)) = _
    have hinv : RatQ.inv (RatQ.ofNat (2 * j + 2)) = 1 / RatQ.ofNat (2 * j + 2) := by
      change RatQ.inv (RatQ.ofNat (2 * j + 2)) = 1 * RatQ.inv (RatQ.ofNat (2 * j + 2))
      rw [RatQ.one_mul]
    rw [hinv, RatQ.div_mul_div _ _ _ _ h1 h2, RatQ.mul_one]
  rw [hmul, RatQ.div_le_iff (RatQ.ofNat_pos (Nat.mul_pos (by omega) (by omega)))]
  have hxsq : x * x ≤ RatQ.ofNat ((2 * j + 1) * (2 * j + 2)) := by
    have h4 : x * x ≤ 4 := by
      have h22 : (2 : RatQ) * 2 = 4 := by decide
      rw [← h22]; exact RatQ.mul_le_mul_of_nonneg hx0 hx2 hx0 hx2
    have hden : (4 : Nat) ≤ (2 * j + 1) * (2 * j + 2) := by
      have h1 : 3 ≤ 2 * j + 1 := by omega
      have h2 : 4 ≤ 2 * j + 2 := by omega
      have hm := Nat.mul_le_mul h1 h2
      omega
    exact RatQ.le_trans h4 (RatQ.ofNat_le_ofNat hden)
  exact RatQ.mul_le_mul_of_nonneg_left hxsq (expTerm_nonneg hx0 (2 * j))

private theorem expTerm_pair_step_sin {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (j : Nat) :
    expTerm x (2 * j + 3) ≤ expTerm x (2 * j + 1) := by
  rw [expTerm_succ, expTerm_succ]
  have hmul : expTerm x (2 * j + 1) * x / RatQ.ofNat (2 * j + 2) * x / RatQ.ofNat (2 * j + 3) =
      expTerm x (2 * j + 1) * (x * x) / RatQ.ofNat ((2 * j + 2) * (2 * j + 3)) := by
    have h1 : RatQ.ofNat (2 * j + 2) ≠ 0 := RatQ.ofNat_ne_zero (by omega)
    have h2 : RatQ.ofNat (2 * j + 3) ≠ 0 := RatQ.ofNat_ne_zero (by omega)
    rw [RatQ.div_mul_eq_mul_div, RatQ.mul_assoc, RatQ.ofNat_mul]
    change (expTerm x (2 * j + 1) * (x * x) / RatQ.ofNat (2 * j + 2)) * RatQ.inv (RatQ.ofNat (2 * j + 3)) = _
    have hinv : RatQ.inv (RatQ.ofNat (2 * j + 3)) = 1 / RatQ.ofNat (2 * j + 3) := by
      change RatQ.inv (RatQ.ofNat (2 * j + 3)) = 1 * RatQ.inv (RatQ.ofNat (2 * j + 3))
      rw [RatQ.one_mul]
    rw [hinv, RatQ.div_mul_div _ _ _ _ h1 h2, RatQ.mul_one]
  rw [hmul, RatQ.div_le_iff (RatQ.ofNat_pos (Nat.mul_pos (by omega) (by omega)))]
  have hxsq : x * x ≤ RatQ.ofNat ((2 * j + 2) * (2 * j + 3)) := by
    have h4 : x * x ≤ 4 := by
      have h22 : (2 : RatQ) * 2 = 4 := by decide
      rw [← h22]; exact RatQ.mul_le_mul_of_nonneg hx0 hx2 hx0 hx2
    have hden : (4 : Nat) ≤ (2 * j + 2) * (2 * j + 3) := by
      have h1 : 2 ≤ 2 * j + 2 := by omega
      have h2 : 3 ≤ 2 * j + 3 := by omega
      have hm := Nat.mul_le_mul h1 h2
      omega
    exact RatQ.le_trans h4 (RatQ.ofNat_le_ofNat hden)
  exact RatQ.mul_le_mul_of_nonneg_left hxsq (expTerm_nonneg hx0 (2 * j + 1))

private theorem cosTermQ_even_four (x : RatQ) (j : Nat) :
    cosTermQ x (4 * j) = expTerm x (4 * j) ∧
    cosTermQ x (4 * j + 1) = 0 ∧
    cosTermQ x (4 * j + 2) = -expTerm x (4 * j + 2) ∧
    cosTermQ x (4 * j + 3) = 0 := by
  unfold cosTermQ trigCoefCos
  have h0 : (4 * j) % 4 = 0 := by omega
  have h1 : (4 * j + 1) % 4 = 1 := by omega
  have h2 : (4 * j + 2) % 4 = 2 := by omega
  have h3 : (4 * j + 3) % 4 = 3 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; change RatQ.ofNat 1 * expTerm x (4 * j) = _; exact RatQ.one_mul _
  · rw [h1]; change (0 : RatQ) * _ = 0; exact RatQ.zero_mul _
  · rw [h2]; change (-(1 : RatQ)) * expTerm x (4 * j + 2) = _; rw [RatQ.neg_mul, RatQ.one_mul]
  · rw [h3]; change (0 : RatQ) * _ = 0; exact RatQ.zero_mul _

private theorem sinTermQ_even_four (x : RatQ) (j : Nat) :
    sinTermQ x (4 * j) = 0 ∧
    sinTermQ x (4 * j + 1) = expTerm x (4 * j + 1) ∧
    sinTermQ x (4 * j + 2) = 0 ∧
    sinTermQ x (4 * j + 3) = -expTerm x (4 * j + 3) := by
  unfold sinTermQ trigCoefSin
  have h0 : (4 * j) % 4 = 0 := by omega
  have h1 : (4 * j + 1) % 4 = 1 := by omega
  have h2 : (4 * j + 2) % 4 = 2 := by omega
  have h3 : (4 * j + 3) % 4 = 3 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; change (0 : RatQ) * _ = 0; exact RatQ.zero_mul _
  · rw [h1]; change RatQ.ofNat 1 * expTerm x (4 * j + 1) = _; exact RatQ.one_mul _
  · rw [h2]; change (0 : RatQ) * _ = 0; exact RatQ.zero_mul _
  · rw [h3]; change (-(1 : RatQ)) * expTerm x (4 * j + 3) = _; rw [RatQ.neg_mul, RatQ.one_mul]

private theorem cos_block4_nonneg {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (j : Nat) (hj : 1 ≤ j) :
    0 ≤ sumN (fun i => cosTermQ x (4 * j + i)) 4 := by
  have h := cosTermQ_even_four x j
  rw [sumN_succ, sumN_succ, sumN_succ, sumN_succ, sumN_zero, RatQ.zero_add, Nat.add_zero]
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2, RatQ.add_zero, RatQ.add_zero]
  have hstep := expTerm_pair_step_cos hx0 hx2 (2 * j) (by omega)
  have he1 : 2 * (2 * j) + 2 = 4 * j + 2 := by omega
  have he2 : 2 * (2 * j) = 4 * j := by omega
  rw [he1, he2] at hstep
  exact RatQ.sub_nonneg_iff.mpr hstep

private theorem cos_block4_shift2_nonpos {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (j : Nat) (hj : 1 ≤ j) :
    sumN (fun i => cosTermQ x (4 * j + 2 + i)) 4 ≤ 0 := by
  have ha := cosTermQ_even_four x j
  have hb := cosTermQ_even_four x (j + 1)
  rw [sumN_succ, sumN_succ, sumN_succ, sumN_succ, sumN_zero, RatQ.zero_add]
  have e2 : 4 * j + 2 + 2 = 4 * (j + 1) := by omega
  have e3 : 4 * j + 2 + 3 = 4 * (j + 1) + 1 := by omega
  have e1 : 4 * j + 2 + 1 = 4 * j + 3 := by omega
  rw [Nat.add_zero, e1, e2, e3, ha.2.2.1, ha.2.2.2, hb.1, hb.2.1, RatQ.add_zero, RatQ.add_zero]
  have hstep := expTerm_pair_step_cos hx0 hx2 (2 * j + 1) (by omega)
  have he1 : 2 * (2 * j + 1) + 2 = 4 * (j + 1) := by omega
  have he2 : 2 * (2 * j + 1) = 4 * j + 2 := by omega
  rw [he1, he2] at hstep
  rw [RatQ.add_comm]
  have h1 := RatQ.sub_nonneg_iff.mpr hstep
  have h2 := RatQ.neg_le_neg h1
  rw [RatQ.neg_zero, RatQ.neg_sub] at h2
  exact h2

private theorem sin_block4_nonneg {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (j : Nat) :
    0 ≤ sumN (fun i => sinTermQ x (4 * j + i)) 4 := by
  have h := sinTermQ_even_four x j
  rw [sumN_succ, sumN_succ, sumN_succ, sumN_succ, sumN_zero, RatQ.zero_add, Nat.add_zero]
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2, RatQ.zero_add, RatQ.add_zero]
  have hstep := expTerm_pair_step_sin hx0 hx2 (2 * j)
  have he1 : 2 * (2 * j) + 3 = 4 * j + 3 := by omega
  have he2 : 2 * (2 * j) + 1 = 4 * j + 1 := by omega
  rw [he1, he2] at hstep
  exact RatQ.sub_nonneg_iff.mpr hstep

theorem cosPartialQ_ge_of_four_mul {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (k : Nat) (hk : 1 ≤ k) :
    ∀ t : Nat, cosPartialQ x (4 * k) ≤ cosPartialQ x (4 * (k + t))
  | 0 => by rw [Nat.add_zero]; exact RatQ.le_refl _
  | t + 1 => by
    have ih := cosPartialQ_ge_of_four_mul hx0 hx2 k hk t
    unfold cosPartialQ at ih ⊢
    have he : 4 * (k + (t + 1)) = 4 * (k + t) + 4 := by omega
    rw [he, sumN_add_split]
    have hblk := cos_block4_nonneg hx0 hx2 (k + t) (by omega)
    have h1 := RatQ.add_le_add_left hblk (sumN (cosTermQ x) (4 * (k + t)))
    rw [RatQ.add_zero] at h1
    exact RatQ.le_trans ih h1

theorem cosPartialQ_le_of_four_mul_add_two {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (k : Nat) (hk : 1 ≤ k) :
    ∀ t : Nat, cosPartialQ x (4 * (k + t) + 2) ≤ cosPartialQ x (4 * k + 2)
  | 0 => by rw [Nat.add_zero]; exact RatQ.le_refl _
  | t + 1 => by
    have ih := cosPartialQ_le_of_four_mul_add_two hx0 hx2 k hk t
    unfold cosPartialQ at ih ⊢
    have he : 4 * (k + (t + 1)) + 2 = (4 * (k + t) + 2) + 4 := by omega
    rw [he, sumN_add_split]
    have hblk := cos_block4_shift2_nonpos hx0 hx2 (k + t) (by omega)
    have h1 := RatQ.add_le_add_left hblk (sumN (cosTermQ x) (4 * (k + t) + 2))
    rw [RatQ.add_zero] at h1
    exact RatQ.le_trans h1 ih

theorem sinPartialQ_ge_of_four_mul {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (k : Nat) :
    ∀ t : Nat, sinPartialQ x (4 * k) ≤ sinPartialQ x (4 * (k + t))
  | 0 => by rw [Nat.add_zero]; exact RatQ.le_refl _
  | t + 1 => by
    have ih := sinPartialQ_ge_of_four_mul hx0 hx2 k t
    unfold sinPartialQ at ih ⊢
    have he : 4 * (k + (t + 1)) = 4 * (k + t) + 4 := by omega
    rw [he, sumN_add_split]
    have hblk := sin_block4_nonneg hx0 hx2 (k + t)
    have h1 := RatQ.add_le_add_left hblk (sumN (sinTermQ x) (4 * (k + t)))
    rw [RatQ.add_zero] at h1
    exact RatQ.le_trans ih h1

theorem cosQ_ge_partial_four_mul {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (k : Nat) (hk : 1 ≤ k) :
    CReal.ofRat (cosPartialQ x (4 * k)) ≤ cosQ x := by
  refine ⟨?_⟩
  change RegReal.le (RegReal.ofRat (cosPartialQ x (4 * k))) (cosRegQ x)
  apply RegReal.le_of_forall_eps
  intro eps heps
  let M := RatQ.ceilNat (1 / eps)
  refine ⟨M, ?_⟩
  intro m hm
  let N := trigSteps (RatQ.abs x) m
  let t := N + 1
  have hleN : N ≤ 4 * (k + t) := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hleN
  have hmono := cosPartialQ_ge_of_four_mul hx0 hx2 k hk t
  have hcauchy : RatQ.abs (cosPartialQ x (4 * (k + t)) - (cosRegQ x).approx m) ≤ RatQ.invNat (m + 1) := by
    change RatQ.abs (cosPartialQ x (4 * (k + t)) - cosPartialQ x N) ≤ _
    rw [hd]; exact cosPartialQ_cauchy x m (Nat.le_refl _) d
  have h1 : cosPartialQ x (4 * (k + t)) ≤ (cosRegQ x).approx m + RatQ.invNat (m + 1) := by
    have ha := (RatQ.abs_le_iff.mp hcauchy).2
    have hb := RatQ.add_le_add_right ha ((cosRegQ x).approx m)
    rwa [RatQ.sub_add_cancel, RatQ.add_comm] at hb
  have hinv : RatQ.invNat (m + 1) ≤ eps := by
    rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m),
        RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
    have hM : 1 / eps ≤ RatQ.ofNat (m + 1) :=
      RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
    have := (RatQ.div_le_iff heps).mp hM
    rwa [RatQ.mul_comm] at this
  exact RatQ.le_trans hmono (RatQ.le_trans h1 (RatQ.add_le_add_left hinv _))

theorem cosQ_le_partial_four_mul_add_two {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (k : Nat) (hk : 1 ≤ k) :
    cosQ x ≤ CReal.ofRat (cosPartialQ x (4 * k + 2)) := by
  refine ⟨?_⟩
  change RegReal.le (cosRegQ x) (RegReal.ofRat (cosPartialQ x (4 * k + 2)))
  apply RegReal.le_of_forall_eps
  intro eps heps
  let M := RatQ.ceilNat (1 / eps)
  refine ⟨M, ?_⟩
  intro m hm
  let N := trigSteps (RatQ.abs x) m
  let t := N + 1
  have hleN : N ≤ 4 * (k + t) + 2 := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hleN
  have hmono := cosPartialQ_le_of_four_mul_add_two hx0 hx2 k hk t
  have hcauchy : RatQ.abs ((cosRegQ x).approx m - cosPartialQ x (4 * (k + t) + 2)) ≤ RatQ.invNat (m + 1) := by
    rw [RatQ.abs_sub_comm]
    change RatQ.abs (cosPartialQ x (4 * (k + t) + 2) - cosPartialQ x N) ≤ _
    rw [hd]; exact cosPartialQ_cauchy x m (Nat.le_refl _) d
  have h1 : (cosRegQ x).approx m ≤ cosPartialQ x (4 * (k + t) + 2) + RatQ.invNat (m + 1) := by
    have ha := (RatQ.abs_le_iff.mp hcauchy).2
    have hb := RatQ.add_le_add_right ha (cosPartialQ x (4 * (k + t) + 2))
    rwa [RatQ.sub_add_cancel, RatQ.add_comm] at hb
  have hinv : RatQ.invNat (m + 1) ≤ eps := by
    rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m),
        RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
    have hM : 1 / eps ≤ RatQ.ofNat (m + 1) :=
      RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
    have := (RatQ.div_le_iff heps).mp hM
    rwa [RatQ.mul_comm] at this
  exact RatQ.le_trans h1 (RatQ.add_le_add hmono hinv)

theorem sinQ_ge_partial_four_mul {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (k : Nat) :
    CReal.ofRat (sinPartialQ x (4 * k)) ≤ sinQ x := by
  refine ⟨?_⟩
  change RegReal.le (RegReal.ofRat (sinPartialQ x (4 * k))) (sinRegQ x)
  apply RegReal.le_of_forall_eps
  intro eps heps
  let M := RatQ.ceilNat (1 / eps)
  refine ⟨M, ?_⟩
  intro m hm
  let N := trigSteps (RatQ.abs x) m
  let t := N + 1
  have hleN : N ≤ 4 * (k + t) := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hleN
  have hmono := sinPartialQ_ge_of_four_mul hx0 hx2 k t
  have hcauchy : RatQ.abs (sinPartialQ x (4 * (k + t)) - (sinRegQ x).approx m) ≤ RatQ.invNat (m + 1) := by
    change RatQ.abs (sinPartialQ x (4 * (k + t)) - sinPartialQ x N) ≤ _
    rw [hd]; exact sinPartialQ_cauchy x m (Nat.le_refl _) d
  have h1 : sinPartialQ x (4 * (k + t)) ≤ (sinRegQ x).approx m + RatQ.invNat (m + 1) := by
    have ha := (RatQ.abs_le_iff.mp hcauchy).2
    have hb := RatQ.add_le_add_right ha ((sinRegQ x).approx m)
    rwa [RatQ.sub_add_cancel, RatQ.add_comm] at hb
  have hinv : RatQ.invNat (m + 1) ≤ eps := by
    rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m),
        RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
    have hM : 1 / eps ≤ RatQ.ofNat (m + 1) :=
      RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
    have := (RatQ.div_le_iff heps).mp hM
    rwa [RatQ.mul_comm] at this
  exact RatQ.le_trans hmono (RatQ.le_trans h1 (RatQ.add_le_add_left hinv _))

end TrigCReal


