-- SPDX-License-Identifier: Apache-2.0
-- Part A2: Exact machine-checked global injectivity of transverse crossing slope
-- S_d = (1 / (d - 1)) * ln(d^d / (4 * (d - 1)^(d - 1))) over ALL integers d >= 2.
-- Pure Init Lean 4.36.0 (0 Mathlib, 0 Classical.choice, 0 sorry).

namespace WallBreakerA

/-- Numerator `d^d` of `A_d = d^d / (4 * (d - 1)^(d - 1))`, where `S_d = ln(A_d) / (d - 1)`. -/
def slopeNum (d : Nat) : Nat :=
  d ^ d

/-- Denominator `4 * (d - 1)^(d - 1)` of `A_d`. -/
def slopeDen (d : Nat) : Nat :=
  4 * (d - 1) ^ (d - 1)

/-- Exact cleared-denominator order relation `S_m < S_n`, equivalent to
    `A_m^(n - 1) < A_n^(m - 1)` for `m, n ≥ 2` by strict monotonicity of `ln`. -/
def slopeLt (m n : Nat) : Prop :=
  slopeNum m ^ (n - 1) * slopeDen n ^ (m - 1) <
    slopeNum n ^ (m - 1) * slopeDen m ^ (n - 1)

/-- Positivity of `slopeNum d` for `d ≥ 2`. -/
theorem slopeNum_pos (d : Nat) (hd : 2 ≤ d) : 0 < slopeNum d := by
  unfold slopeNum
  exact Nat.pow_pos (by omega)

/-- Positivity of `slopeDen d` for `d ≥ 2`. -/
theorem slopeDen_pos (d : Nat) (hd : 2 ≤ d) : 0 < slopeDen d := by
  unfold slopeDen
  have hp : 0 < (d - 1) ^ (d - 1) := Nat.pow_pos (by omega)
  omega

/-- Helper: `x^k = x^(k - 1) * x` for `k ≥ 1`. -/
theorem pow_eq_pred_mul (x k : Nat) (hk : 1 ≤ k) : x ^ k = x ^ (k - 1) * x := by
  cases k with
  | zero => omega
  | succ m =>
    rw [Nat.add_sub_cancel, Nat.pow_succ]

/-- Elementary `Nat` Bernoulli inequality: `a^(n-1) * (a + n) ≤ (a + 1)^n` for `n ≥ 1`. -/
theorem nat_bernoulli (a n : Nat) (hn : 1 ≤ n) :
    a ^ (n - 1) * (a + n) ≤ (a + 1) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.pow_one]
      exact Nat.le_refl (a + 1)
    | succ j =>
      have hprev := ih (by omega)
      have hsub1 : j + 1 - 1 = j := by omega
      have hsub2 : j + 1 + 1 - 1 = j + 1 := by omega
      rw [hsub1] at hprev
      rw [hsub2]
      have hpow : (a + 1) ^ (j + 1 + 1) = (a + 1) ^ (j + 1) * (a + 1) := Nat.pow_succ (a + 1) (j + 1)
      rw [hpow]
      have hmul : a ^ j * (a + (j + 1)) * (a + 1) ≤ (a + 1) ^ (j + 1) * (a + 1) :=
        Nat.mul_le_mul_right (a + 1) hprev
      have hexp : a ^ (j + 1) * (a + (j + 1 + 1)) ≤ a ^ j * (a + (j + 1)) * (a + 1) := by
        have hp1 : a ^ (j + 1) = a ^ j * a := Nat.pow_succ a j
        rw [hp1, Nat.mul_assoc (a ^ j) a _, Nat.mul_assoc (a ^ j) (a + (j + 1)) (a + 1)]
        apply Nat.mul_le_mul_left (a ^ j)
        have hlin : a * (a + (j + 1 + 1)) + (j + 1) = (a + (j + 1)) * (a + 1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul]
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one, Nat.one_mul, Nat.mul_comm j a]
          omega
        omega
      exact Nat.le_trans hexp hmul

/-- Strict power cancellation in `Nat`: `x^k < y^k → x < y` for `k ≥ 1`. -/
theorem lt_of_pow_lt_pow (x y k : Nat) (h : x ^ k < y ^ k) : x < y := by
  have hcases : x < y ∨ y ≤ x := by omega
  cases hcases with
  | inl hlt => exact hlt
  | inr hle =>
    have hpow : y ^ k ≤ x ^ k := Nat.pow_le_pow_left hle k
    omega

/-- Transitivity of `slopeLt` over all `a, b, c ≥ 2`. -/
theorem slopeLt_trans (a b c : Nat) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hab : slopeLt a b) (hbc : slopeLt b c) : slopeLt a c := by
  unfold slopeLt at hab hbc ⊢
  have h1 : (slopeNum a ^ (b - 1) * slopeDen b ^ (a - 1)) ^ (c - 1) <
      (slopeNum b ^ (a - 1) * slopeDen a ^ (b - 1)) ^ (c - 1) :=
    Nat.pow_lt_pow_left hab (by omega)
  have h2 : (slopeNum b ^ (c - 1) * slopeDen c ^ (b - 1)) ^ (a - 1) <
      (slopeNum c ^ (b - 1) * slopeDen b ^ (c - 1)) ^ (a - 1) :=
    Nat.pow_lt_pow_left hbc (by omega)
  have hposL : 0 < (slopeNum b ^ (c - 1) * slopeDen c ^ (b - 1)) ^ (a - 1) := by
    have hp1 : 0 < slopeNum b ^ (c - 1) := Nat.pow_pos (slopeNum_pos b hb)
    have hp2 : 0 < slopeDen c ^ (b - 1) := Nat.pow_pos (slopeDen_pos c hc)
    exact Nat.pow_pos (Nat.mul_pos hp1 hp2)
  have hposR : 0 < (slopeNum b ^ (a - 1) * slopeDen a ^ (b - 1)) ^ (c - 1) := by
    have hp1 : 0 < slopeNum b ^ (a - 1) := Nat.pow_pos (slopeNum_pos b hb)
    have hp2 : 0 < slopeDen a ^ (b - 1) := Nat.pow_pos (slopeDen_pos a ha)
    exact Nat.pow_pos (Nat.mul_pos hp1 hp2)
  have hprod :
      (slopeNum a ^ (b - 1) * slopeDen b ^ (a - 1)) ^ (c - 1) *
        (slopeNum b ^ (c - 1) * slopeDen c ^ (b - 1)) ^ (a - 1) <
      (slopeNum b ^ (a - 1) * slopeDen a ^ (b - 1)) ^ (c - 1) *
        (slopeNum c ^ (b - 1) * slopeDen b ^ (c - 1)) ^ (a - 1) :=
    Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h1 hposL) (Nat.mul_lt_mul_of_pos_left h2 hposR)
  have hcommon_pos : 0 < slopeNum b ^ ((a - 1) * (c - 1)) * slopeDen b ^ ((a - 1) * (c - 1)) :=
    Nat.mul_pos (Nat.pow_pos (slopeNum_pos b hb)) (Nat.pow_pos (slopeDen_pos b hb))
  have hlhs :
      (slopeNum a ^ (b - 1) * slopeDen b ^ (a - 1)) ^ (c - 1) *
        (slopeNum b ^ (c - 1) * slopeDen c ^ (b - 1)) ^ (a - 1) =
      (slopeNum b ^ ((a - 1) * (c - 1)) * slopeDen b ^ ((a - 1) * (c - 1))) *
        (slopeNum a ^ (c - 1) * slopeDen c ^ (a - 1)) ^ (b - 1) := by
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    have hc1 : (c - 1) * (a - 1) = (a - 1) * (c - 1) := Nat.mul_comm _ _
    have hc2 : (b - 1) * (c - 1) = (c - 1) * (b - 1) := Nat.mul_comm _ _
    have hc3 : (b - 1) * (a - 1) = (a - 1) * (b - 1) := Nat.mul_comm _ _
    rw [hc1, hc2, hc3]
    rw [Nat.mul_assoc, Nat.mul_left_comm (slopeDen b ^ ((a - 1) * (c - 1))),
        ← Nat.mul_assoc, Nat.mul_comm (slopeNum a ^ ((c - 1) * (b - 1))) (slopeNum b ^ ((a - 1) * (c - 1))),
        Nat.mul_assoc, Nat.mul_left_comm (slopeNum a ^ ((c - 1) * (b - 1))) (slopeDen b ^ ((a - 1) * (c - 1))),
        ← Nat.mul_assoc (slopeNum b ^ ((a - 1) * (c - 1))) (slopeDen b ^ ((a - 1) * (c - 1)))]
  have hrhs :
      (slopeNum b ^ (a - 1) * slopeDen a ^ (b - 1)) ^ (c - 1) *
        (slopeNum c ^ (b - 1) * slopeDen b ^ (c - 1)) ^ (a - 1) =
      (slopeNum b ^ ((a - 1) * (c - 1)) * slopeDen b ^ ((a - 1) * (c - 1))) *
        (slopeNum c ^ (a - 1) * slopeDen a ^ (c - 1)) ^ (b - 1) := by
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
    rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    have hc1 : (c - 1) * (a - 1) = (a - 1) * (c - 1) := Nat.mul_comm _ _
    have hc2 : (b - 1) * (c - 1) = (c - 1) * (b - 1) := Nat.mul_comm _ _
    have hc3 : (b - 1) * (a - 1) = (a - 1) * (b - 1) := Nat.mul_comm _ _
    rw [hc1, hc2, hc3]
    rw [Nat.mul_assoc,
        Nat.mul_left_comm (slopeDen a ^ ((c - 1) * (b - 1))) (slopeNum c ^ ((a - 1) * (b - 1))) _,
        Nat.mul_comm (slopeDen a ^ ((c - 1) * (b - 1))) (slopeDen b ^ ((a - 1) * (c - 1))),
        Nat.mul_left_comm (slopeNum c ^ ((a - 1) * (b - 1))) (slopeDen b ^ ((a - 1) * (c - 1))) _,
        ← Nat.mul_assoc (slopeNum b ^ ((a - 1) * (c - 1))) (slopeDen b ^ ((a - 1) * (c - 1)))]
  rw [hlhs, hrhs] at hprod
  have hcancel : (slopeNum a ^ (c - 1) * slopeDen c ^ (a - 1)) ^ (b - 1) <
      (slopeNum c ^ (a - 1) * slopeDen a ^ (c - 1)) ^ (b - 1) := by
    have hord := Nat.lt_or_ge
      ((slopeNum a ^ (c - 1) * slopeDen c ^ (a - 1)) ^ (b - 1))
      ((slopeNum c ^ (a - 1) * slopeDen a ^ (c - 1)) ^ (b - 1))
    cases hord with
    | inl hlt => exact hlt
    | inr hge =>
      have hmul := Nat.mul_le_mul_left
        (slopeNum b ^ ((a - 1) * (c - 1)) * slopeDen b ^ ((a - 1) * (c - 1))) hge
      exact False.elim (Nat.not_lt_of_ge hmul hprod)
  exact lt_of_pow_lt_pow _ _ (b - 1) hcancel

/-- At `d = 2` (series resistor R5 control), `A_2 = 1`, so `S_2 = 0`. -/
theorem w1c_slope_d2_zero : slopeNum 2 = slopeDen 2 := by
  decide

/-- Strictly positive crossing slope `S_d > 0 = S_2` for EVERY integer `d ≥ 3`
    (via `nat_bernoulli`: `d^d = d * ((d-1)+1)^(d-1) ≥ 2*d*(d-1)^(d-1) ≥ 6*(d-1)^(d-1) > 4*(d-1)^(d-1)`). -/
theorem w1c_slope_pos_all_ge3 (d : Nat) (hd : 3 ≤ d) : slopeLt 2 d := by
  unfold slopeLt slopeNum slopeDen
  have h2num : 2 ^ 2 = 4 := rfl
  have h2den : 4 * (2 - 1) ^ (2 - 1) = 4 := rfl
  have h2sub : 2 - 1 = 1 := rfl
  rw [h2num, h2den, h2sub, Nat.pow_one, Nat.pow_one]
  have hbern := nat_bernoulli (d - 1) (d - 1) (by omega)
  have hd_eq : d - 1 + 1 = d := by omega
  rw [hd_eq] at hbern
  have h2pow : 2 * (d - 1) ^ (d - 1) ≤ d ^ (d - 1) := by
    have hp : (d - 1) ^ (d - 1) = (d - 1) ^ (d - 1 - 1) * (d - 1) :=
      pow_eq_pred_mul (d - 1) (d - 1) (by omega)
    have hsplit : 2 * (d - 1) ^ (d - 1) = (d - 1) ^ (d - 1 - 1) * ((d - 1) + (d - 1)) := by
      rw [hp, Nat.mul_add, Nat.two_mul]
    rw [hsplit]
    exact hbern
  have hdd : d ^ d = d * d ^ (d - 1) := by
    rw [pow_eq_pred_mul d d (by omega), Nat.mul_comm]
  have hbound : 6 * (d - 1) ^ (d - 1) ≤ d ^ d := by
    rw [hdd]
    have h1 : 3 * (2 * (d - 1) ^ (d - 1)) ≤ d * d ^ (d - 1) := Nat.mul_le_mul hd h2pow
    omega
  have hppos : 0 < (d - 1) ^ (d - 1) := Nat.pow_pos (by omega)
  have hstrict : 4 * (d - 1) ^ (d - 1) < d ^ d := by omega
  have h4pos : 0 < 4 ^ (d - 1) := Nat.pow_pos (by omega)
  rw [Nat.mul_comm (d ^ d) (4 ^ (d - 1))]
  exact Nat.mul_lt_mul_of_pos_left hstrict h4pos

/-- Core Bernoulli step: `(d^2 - 1)^d * (d + 1) < d^(2*d + 1)` for EVERY `d ≥ 2`. -/
theorem slope_bernoulli_core (d : Nat) (hd : 2 ≤ d) :
    (d * d - 1) ^ d * (d + 1) < d ^ (2 * d + 1) := by
  have hbern := nat_bernoulli (d * d - 1) d (by omega)
  have hd2_ge : 4 ≤ d * d := Nat.mul_le_mul hd hd
  have hplus1 : d * d - 1 + 1 = d * d := by omega
  rw [hplus1] at hbern
  have hstrict_lin : (d * d - 1) * (d + 1) < (d * d - 1 + d) * d := by
    have h1 : (d * d - 1) * (d + 1) + 1 = d * d * d + d * d - d := by
      rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
      have hge1 : d ≤ d * d * d := by
        have h1a : 1 * d ≤ (d * d) * d := Nat.mul_le_mul_right d (by omega)
        omega
      omega
    have h2 : (d * d - 1 + d) * d = d * d * d + d * d - d := by
      rw [Nat.add_mul, Nat.sub_mul, Nat.one_mul]
      have hge1 : d ≤ d * d * d := by
        have h1a : 1 * d ≤ (d * d) * d := Nat.mul_le_mul_right d (by omega)
        omega
      omega
    omega
  have hpow_pos : 0 < (d * d - 1) ^ (d - 1) := Nat.pow_pos (by omega)
  have hstep1 : (d * d - 1) ^ d * (d + 1) < (d * d - 1) ^ (d - 1) * (d * d - 1 + d) * d := by
    have hd_pow : (d * d - 1) ^ d = (d * d - 1) ^ (d - 1) * (d * d - 1) :=
      pow_eq_pred_mul (d * d - 1) d (by omega)
    rw [hd_pow, Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hstrict_lin hpow_pos
  have hstep2 : (d * d - 1) ^ (d - 1) * (d * d - 1 + d) * d ≤ (d * d) ^ d * d :=
    Nat.mul_le_mul_right d hbern
  have hpow_rhs : (d * d) ^ d * d = d ^ (2 * d + 1) := by
    have hsq : d * d = d ^ 2 := by rw [Nat.pow_two]
    rw [hsq, ← Nat.pow_mul, Nat.pow_succ]
  rw [hpow_rhs] at hstep2
  exact Nat.lt_of_lt_of_le hstep1 hstep2

/-- Exact discrete monotonicity: `S_{d+1} < S_d` for EVERY integer `d ≥ 4`. -/
theorem w1c_slope_step_decrease (d : Nat) (hd : 4 ≤ d) : slopeLt (d + 1) d := by
  unfold slopeLt slopeNum slopeDen
  have hsub1 : d + 1 - 1 = d := by omega
  rw [hsub1]
  have hcore := slope_bernoulli_core d (by omega)
  have hpow := Nat.pow_lt_pow_left hcore (by omega : d - 1 ≠ 0)
  have hmul4 : 4 * ((d * d - 1) ^ d * (d + 1)) ^ (d - 1) < 4 * (d ^ (2 * d + 1)) ^ (d - 1) :=
    Nat.mul_lt_mul_of_pos_left hpow (by omega)
  have h4le : 4 * (d ^ (2 * d + 1)) ^ (d - 1) ≤ d * (d ^ (2 * d + 1)) ^ (d - 1) :=
    Nat.mul_le_mul_right _ hd
  have hmain : 4 * ((d * d - 1) ^ d * (d + 1)) ^ (d - 1) < d * (d ^ (2 * d + 1)) ^ (d - 1) :=
    Nat.lt_of_lt_of_le hmul4 h4le
  have hdiff_sq : d * d - 1 = (d + 1) * (d - 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hge : d ≤ d * d := by
      have h1 : d * 1 ≤ d * d := Nat.mul_le_mul_left d (by omega)
      omega
    omega
  have hlhs_eq :
      4 * ((d * d - 1) ^ d * (d + 1)) ^ (d - 1) =
        4 * ((d + 1) ^ ((d + 1) * (d - 1)) * (d - 1) ^ (d * (d - 1))) := by
    rw [hdiff_sq, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    rw [Nat.mul_right_comm ((d + 1) ^ (d * (d - 1))) ((d - 1) ^ (d * (d - 1))) ((d + 1) ^ (d - 1))]
    rw [← Nat.pow_add]
    have hexp : d * (d - 1) + (d - 1) = (d + 1) * (d - 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hexp]
  have hrhs_eq :
      d * (d ^ (2 * d + 1)) ^ (d - 1) = d ^ (d * d) * d ^ (d * (d - 1)) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
    have h1 : d * d ^ ((2 * d + 1) * (d - 1)) = d ^ (1 + (2 * d + 1) * (d - 1)) := by
      rw [Nat.pow_add, Nat.pow_one]
    rw [h1]
    have hexp : 1 + (2 * d + 1) * (d - 1) = d * d + d * (d - 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      have h2d : 2 * (d * (d - 1)) = d * (d - 1) + d * (d - 1) := by omega
      have hdd : d * (d - 1) + d = d * d := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have hge : d ≤ d * d := by
          have h1a : d * 1 ≤ d * d := Nat.mul_le_mul_left d (by omega)
          omega
        omega
      omega
    rw [hexp]
  rw [hlhs_eq, hrhs_eq] at hmain
  have hscale_pos : 0 < 4 ^ (d - 1) := Nat.pow_pos (by omega)
  have hscaled := Nat.mul_lt_mul_of_pos_left hmain hscale_pos
  have hgoal_lhs :
      ((d + 1) ^ (d + 1)) ^ (d - 1) * (4 * (d - 1) ^ (d - 1)) ^ d =
        4 ^ (d - 1) * (4 * ((d + 1) ^ ((d + 1) * (d - 1)) * (d - 1) ^ (d * (d - 1)))) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    have h4d : 4 ^ d = 4 ^ (d - 1) * 4 := by
      have hidx : d = (d - 1) + 1 := by omega
      conv => lhs; rw [hidx, Nat.pow_succ]
    have hcomm : (d - 1) * d = d * (d - 1) := Nat.mul_comm _ _
    rw [h4d, hcomm]
    rw [Nat.mul_left_comm ((d + 1) ^ ((d + 1) * (d - 1))) (4 ^ (d - 1) * 4) ((d - 1) ^ (d * (d - 1)))]
    rw [Nat.mul_assoc (4 ^ (d - 1)) 4 _]
  have hgoal_rhs :
      (d ^ d) ^ d * (4 * d ^ d) ^ (d - 1) =
        4 ^ (d - 1) * (d ^ (d * d) * d ^ (d * (d - 1))) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    rw [Nat.mul_left_comm (d ^ (d * d)) (4 ^ (d - 1)) (d ^ (d * (d - 1)))]
  rw [hgoal_lhs, hgoal_rhs]
  exact hscaled

/-- Strict decrease of `S_d` for ALL `4 ≤ a < b`: `S_b < S_a`. -/
theorem w1c_slope_strict_anti_ge4 (a b : Nat) (ha : 4 ≤ a) (hab : a < b) : slopeLt b a := by
  induction b with
  | zero => exact False.elim (Nat.not_lt_zero a hab)
  | succ k ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with
    | inl hlt =>
      have hk4 : 4 ≤ k := Nat.le_of_lt (Nat.lt_of_le_of_lt ha hlt)
      exact slopeLt_trans (k + 1) k a (by omega) (by omega) (by omega)
        (w1c_slope_step_decrease k hk4) (ih hlt)
    | inr heq =>
      rw [heq]
      exact w1c_slope_step_decrease k (by omega)

/-- Exact finite separation chain for `d ∈ {3, 4, 5, 6, 7}`: `S_7 < S_3 < S_6 < S_5 < S_4`. -/
theorem w1c_slope_finite_chain :
    slopeLt 7 3 ∧ slopeLt 3 6 ∧ slopeLt 6 5 ∧ slopeLt 5 4 := by
  unfold slopeLt slopeNum slopeDen
  decide

/-- Global Injectivity Theorem: `S_d` is STRICTLY INJECTIVE over ALL integers `d ≥ 2`
    (for every `m ≠ n` with `m, n ≥ 2`, either `S_m < S_n` or `S_n < S_m`). -/
theorem w1c_slope_global_injective (m n : Nat) (hm : 2 ≤ m) (hn : 2 ≤ n) (hne : m ≠ n) :
    slopeLt m n ∨ slopeLt n m := by
  have hchain := w1c_slope_finite_chain
  have h73 : slopeLt 7 3 := hchain.1
  have h36 : slopeLt 3 6 := hchain.2.1
  have h65 : slopeLt 6 5 := hchain.2.2.1
  have h54 : slopeLt 5 4 := hchain.2.2.2
  have h35 : slopeLt 3 5 := slopeLt_trans 3 6 5 (by omega) (by omega) (by omega) h36 h65
  have h34 : slopeLt 3 4 := slopeLt_trans 3 5 4 (by omega) (by omega) (by omega) h35 h54
  if hm2 : m = 2 then
    rw [hm2]
    exact Or.inl (w1c_slope_pos_all_ge3 n (by omega))
  else if hn2 : n = 2 then
    rw [hn2]
    exact Or.inr (w1c_slope_pos_all_ge3 m (by omega))
  else if hm3 : m = 3 then
    rw [hm3]
    if hn4 : n = 4 then
      rw [hn4]; exact Or.inl h34
    else if hn5 : n = 5 then
      rw [hn5]; exact Or.inl h35
    else if hn6 : n = 6 then
      rw [hn6]; exact Or.inl h36
    else if hn7 : n = 7 then
      rw [hn7]; exact Or.inr h73
    else
      have hn_gt7 : 7 < n := by omega
      have hn7_lt : slopeLt n 7 := w1c_slope_strict_anti_ge4 7 n (by omega) hn_gt7
      exact Or.inr (slopeLt_trans n 7 3 (by omega) (by omega) (by omega) hn7_lt h73)
  else if hn3 : n = 3 then
    rw [hn3]
    if hm4 : m = 4 then
      rw [hm4]; exact Or.inr h34
    else if hm5 : m = 5 then
      rw [hm5]; exact Or.inr h35
    else if hm6 : m = 6 then
      rw [hm6]; exact Or.inr h36
    else if hm7 : m = 7 then
      rw [hm7]; exact Or.inl h73
    else
      have hm_gt7 : 7 < m := by omega
      have hm7_lt : slopeLt m 7 := w1c_slope_strict_anti_ge4 7 m (by omega) hm_gt7
      exact Or.inl (slopeLt_trans m 7 3 (by omega) (by omega) (by omega) hm7_lt h73)
  else
    have hm4 : 4 ≤ m := by omega
    have hn4 : 4 ≤ n := by omega
    cases Nat.lt_or_gt_of_ne hne with
    | inl hlt => exact Or.inr (w1c_slope_strict_anti_ge4 m n hm4 hlt)
    | inr hgt => exact Or.inl (w1c_slope_strict_anti_ge4 n m hn4 hgt)

/-- Unique global integer maximum of `S_d` at `d = 4` (`S_4 = ln(4/3)`):
    for EVERY `d ≥ 2` with `d ≠ 4`, `S_d < S_4`. -/
theorem w1c_slope_unique_max_at_4 (d : Nat) (hd : 2 ≤ d) (hne : d ≠ 4) : slopeLt d 4 := by
  have hchain := w1c_slope_finite_chain
  have h36 : slopeLt 3 6 := hchain.2.1
  have h65 : slopeLt 6 5 := hchain.2.2.1
  have h54 : slopeLt 5 4 := hchain.2.2.2
  if hd2 : d = 2 then
    rw [hd2]
    exact w1c_slope_pos_all_ge3 4 (by omega)
  else if hd3 : d = 3 then
    rw [hd3]
    have h35 := slopeLt_trans 3 6 5 (by omega) (by omega) (by omega) h36 h65
    exact slopeLt_trans 3 5 4 (by omega) (by omega) (by omega) h35 h54
  else
    exact w1c_slope_strict_anti_ge4 4 d (by omega) (by omega)

end WallBreakerA
