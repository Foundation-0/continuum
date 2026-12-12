-- SPDX-License-Identifier: MIT
/-
PiDichotomy/RootSystems.lean
Pure-Init Lean 4.36.0 (permitted axioms: [], [propext], [Quot.sound], [propext, Quot.sound]).

Packing-vs-covering classification of irreducible simply-laced root shells:
  - Packing: `theta_pack = pi/3` (`t_pack = 1`) for every simply-laced root system.
  - Covering (alcove formula): `t_cov^2 = min_{1 <= k <= n} 2 m_k^2 / (A^{-1})_{kk}`,
    with `A` the Cartan matrix and `m_k` the highest-root marks.
  Results:
    1. A_n (n >= 2): Class I iff n in {2, 3, 7}, Class II otherwise; the closed form is
       shown to be the minimum over all nodes (`A_n_min_tcov_sq_le_node`).
    2. D_n (n >= 3): Class I iff n in {3, 4, 8}, Class II otherwise; the spinor value is
       shown to be the minimum over all nodes (`D_n_min_tcov_sq_le_node`).
    3. E_6: t_cov^2 = 3/2, Class II.   4. E_7: t_cov^2 = 4/3, Class II.
    5. E_8: deep hole (node 1) t_cov^2 = 2, Class I, the unique node minimum;
       shallow hole (node 2) t^2 = 9/4, t = 3/2, not pi-rational.
  For E_6/E_7/E_8 the values are read off Cartan inverses and marks that are checked by
  kernel computation (`checkScaledInverse`, `checkMarksHighestRoot`).
  Summary: among these root shells exactly A_2, A_3 (= D_3), D_4, A_7, D_8, E_8 are Class I.
-/

import PiDichotomy.Polytopes

namespace PiDichotomy.RootSystems

open PiDichotomy.Chebyshev
open PiDichotomy.Polytopes

/-- Simply-laced root-shell packing rationality: `x_pack = 1/2 => t_pack = 1 (pi/3)`. -/
theorem simply_laced_pack_rational : IsPiRationalRat 1 1 :=
  ⟨by omega, 3, by omega, Or.inr rfl⟩

/-! ### Part 1: All-n `A_n` Root Shells (`n >= 2`) -/

/-- For `A_n`, `(A_n^{-1})_{kk} = k(n + 1 - k)/(n + 1)` and all marks `m_k = 1`,
    so node `k` gives `t_k^2 = 2(n + 1) / (k(n + 1 - k))`.
    First prove the exact global maximum of `k(n + 1 - k)` over `1 <= k <= n`. -/
private theorem int_sq_nonneg (x : Int) : x * x ≥ 0 := by
  by_cases hx : x ≥ 0
  · exact Int.mul_nonneg hx hx
  · have := Int.mul_nonneg (by omega : -x ≥ 0) (by omega : -x ≥ 0)
    rw [Int.neg_mul_neg] at this; exact this

theorem A_n_denom_le_mid (n k : Nat) (_hk1 : 1 ≤ k) (hkn : k ≤ n) :
    k * (n + 1 - k) ≤ ((n + 1) / 2) * (n + 1 - (n + 1) / 2) := by
  have h1 : 4 * (k * (n + 1 - k)) ≤ (n + 1) * (n + 1) - ((n + 1) % 2) := by
    have hrem : (n + 1) % 2 = 0 ∨ (n + 1) % 2 = 1 := by omega
    have hdiff : (2 * (k : Int) - ((n + 1 : Nat) : Int)) * (2 * (k : Int) - ((n + 1 : Nat) : Int)) ≥
                 (((n + 1) % 2 : Nat) : Int) := by
      rcases hrem with hr | hr
      · rw [hr]; have := int_sq_nonneg (2 * (k : Int) - ((n + 1 : Nat) : Int)); omega
      · rw [hr]
        have hne : 2 * (k : Int) - ((n + 1 : Nat) : Int) ≠ 0 := by omega
        by_cases hpos : 2 * (k : Int) - ((n + 1 : Nat) : Int) > 0
        · have := Int.mul_pos hpos hpos; omega
        · have hneg : -(2 * (k : Int) - ((n + 1 : Nat) : Int)) > 0 := by omega
          have := Int.mul_pos hneg hneg
          rw [Int.neg_mul_neg] at this; omega
    have halg : (2 * (k : Int) - ((n + 1 : Nat) : Int)) * (2 * (k : Int) - ((n + 1 : Nat) : Int)) +
                4 * ((k : Int) * (((n + 1 : Nat) : Int) - (k : Int))) =
                ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) := by
      simp only [Int.sub_mul, Int.mul_sub]
      have e1 : 2 * (k : Int) * (2 * (k : Int)) = 4 * ((k : Int) * (k : Int)) := by
        have : 2 * (k : Int) * (2 * (k : Int)) = (2 * 2) * ((k : Int) * (k : Int)) := by ac_rfl
        omega
      have e2 : 2 * (k : Int) * ((n + 1 : Nat) : Int) = ((n + 1 : Nat) : Int) * (2 * (k : Int)) := by ac_rfl
      have e3 : 4 * ((k : Int) * ((n + 1 : Nat) : Int)) = 2 * (((n + 1 : Nat) : Int) * (2 * (k : Int))) := by
        have : 2 * (((n + 1 : Nat) : Int) * (2 * (k : Int))) = (2 * 2) * ((k : Int) * ((n + 1 : Nat) : Int)) := by ac_rfl
        omega
      omega
    have hsub : ((n + 1 - k : Nat) : Int) = ((n + 1 : Nat) : Int) - (k : Int) := by omega
    have hmul_cast : ((k * (n + 1 - k) : Nat) : Int) = (k : Int) * (((n + 1 : Nat) : Int) - (k : Int)) := by
      rw [Int.natCast_mul, hsub]
    have hsq_cast : (((n + 1) * (n + 1) : Nat) : Int) = ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) :=
      Int.natCast_mul _ _
    have hge_rem : (n + 1) * (n + 1) ≥ (n + 1) % 2 := by
      have : (n + 1) * (n + 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
      omega
    have hsub_rem : (((n + 1) * (n + 1) - (n + 1) % 2 : Nat) : Int) =
                    (((n + 1) * (n + 1) : Nat) : Int) - (((n + 1) % 2 : Nat) : Int) := by omega
    omega
  have h2 : 4 * (((n + 1) / 2) * (n + 1 - (n + 1) / 2)) = (n + 1) * (n + 1) - ((n + 1) % 2) := by
    let h := (n + 1) / 2
    have hrem : (n + 1) % 2 = 0 ∨ (n + 1) % 2 = 1 := by omega
    rcases hrem with hr | hr
    · have hs : n + 1 = 2 * h := by omega
      have hsh : n + 1 - h = h := by omega
      change 4 * (h * (n + 1 - h)) = (n + 1) * (n + 1) - (n + 1) % 2
      rw [hsh, hr, Nat.sub_zero, hs]
      have : 2 * h * (2 * h) = (2 * 2) * (h * h) := by ac_rfl
      omega
    · have hs : n + 1 = 2 * h + 1 := by omega
      have hsh : n + 1 - h = h + 1 := by omega
      change 4 * (h * (n + 1 - h)) = (n + 1) * (n + 1) - (n + 1) % 2
      rw [hsh, hr, hs]
      have e1 : (2 * h + 1) * (2 * h + 1) = 4 * (h * h) + 4 * h + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have : 2 * h * (2 * h) = (2 * 2) * (h * h) := by ac_rfl
        omega
      have e2 : 4 * (h * (h + 1)) = 4 * (h * h) + 4 * h := by
        rw [Nat.mul_add, Nat.mul_add]; omega
      omega
  omega

/-- Exact numerator and denominator of `t_cov(A_n)^2 = 2(n + 1) / (h * (n + 1 - h))`
    where `h = (n + 1) / 2`. -/
def A_n_tcov_num (n : Nat) : Int := 2 * ((n : Int) + 1)
def A_n_tcov_den (n : Nat) : Int := (((n + 1) / 2 : Nat) : Int) * (((n + 1 - (n + 1) / 2 : Nat) : Int))

theorem A_n_tcov_den_pos (n : Nat) (hn : n ≥ 2) : A_n_tcov_den n > 0 := by
  simp only [A_n_tcov_den]
  have h1 : ((n + 1) / 2 : Nat) ≥ 1 := by omega
  have h2 : (n + 1 - (n + 1) / 2 : Nat) ≥ 1 := by omega
  exact Int.mul_pos (by omega) (by omega)

/-- The `A_n` value is the minimum over all nodes: for every `1 <= k <= n`,
    `A_n_tcov_num n / A_n_tcov_den n <= 2(n + 1) / (k(n + 1 - k))`, i.e. the node-`k`
    alcove value (`m_k = 1`, `(A^{-1})_{kk} = k(n + 1 - k)/(n + 1)`) is never smaller. -/
theorem A_n_min_tcov_sq_le_node (n k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    A_n_tcov_num n * ((k * (n + 1 - k) : Nat) : Int) ≤ 2 * ((n : Int) + 1) * A_n_tcov_den n := by
  have hle := A_n_denom_le_mid n k hk1 hkn
  have hcast : ((k * (n + 1 - k) : Nat) : Int) ≤
      ((((n + 1) / 2) * (n + 1 - (n + 1) / 2) : Nat) : Int) := Int.ofNat_le.mpr hle
  have hden : A_n_tcov_den n = ((((n + 1) / 2) * (n + 1 - (n + 1) / 2) : Nat) : Int) := by
    simp only [A_n_tcov_den, Int.natCast_mul]
  rw [hden]
  simp only [A_n_tcov_num]
  exact Int.mul_le_mul_of_nonneg_left hcast (by omega)

/-- The minimum is attained at node `h = (n + 1) / 2`. -/
theorem A_n_min_attained (n : Nat) (hn : n ≥ 2) :
    1 ≤ (n + 1) / 2 ∧ (n + 1) / 2 ≤ n ∧
    A_n_tcov_num n * ((((n + 1) / 2) * (n + 1 - (n + 1) / 2) : Nat) : Int) =
      2 * ((n : Int) + 1) * A_n_tcov_den n := by
  refine ⟨by omega, by omega, ?_⟩
  simp only [A_n_tcov_num, A_n_tcov_den, Int.natCast_mul]

/-- Exact algebraic divisibility criterion for `A_n`:
    `A_n_tcov_den n ∣ A_n_tcov_num n ↔ n = 2 ∨ n = 3 ∨ n = 7`. -/
theorem A_n_div_iff (n : Nat) (hn : n ≥ 2) :
    (A_n_tcov_den n ∣ A_n_tcov_num n) ↔ (n = 2 ∨ n = 3 ∨ n = 7) := by
  constructor
  · rintro ⟨k, hk⟩
    simp only [A_n_tcov_den, A_n_tcov_num] at hk
    have hden_pos : (((n + 1) / 2 : Nat) : Int) * ((n + 1 - (n + 1) / 2 : Nat) : Int) > 0 :=
      A_n_tcov_den_pos n hn
    have hk_pos : k ≥ 1 := by
      by_cases hle : k ≤ 0
      · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : (((n + 1) / 2 : Nat) : Int) * ((n + 1 - (n + 1) / 2 : Nat) : Int) ≥ 0) hle
        omega
      · omega
    by_cases hpar : n % 2 = 0
    · -- Even n = 2m (m >= 1): num = 2(2m+1), den = m(m+1)
      let m := n / 2
      have hm : m ≥ 1 := by omega
      have hn_eq : n = 2 * m := by omega
      have hhalf : (n + 1) / 2 = m := by omega
      have hrem : n + 1 - m = m + 1 := by omega
      rw [hhalf, hrem] at hk
      have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
      rw [hcast] at hk
      have hge1 : ((m : Int) * ((m : Int) + 1)) * k ≥ (m : Int) * ((m : Int) + 1) := by
        have := Int.mul_le_mul_of_nonneg_left hk_pos (Int.mul_nonneg (by omega : (m : Int) ≥ 0) (by omega : (m : Int) + 1 ≥ 0))
        simpa using this
      have hm_lt4 : m < 4 := by
        by_cases hm4 : m ≥ 4
        · have : (m : Int) * ((m : Int) + 1) ≥ 4 * ((m : Int) + 1) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          omega
        · omega
      by_cases hm1 : m = 1
      · left; omega
      · by_cases hm2 : m = 2
        · rw [hm2] at hk; omega
        · have hm3 : m = 3 := by omega
          rw [hm3] at hk; omega
    · -- Odd n = 2m - 1 (m >= 2): num = 4m, den = m*m, so 4m = m*m*k => 4 = m*k => m ∈ {2, 4} => n ∈ {3, 7}.
      let m := (n + 1) / 2
      have hm : m ≥ 2 := by omega
      have hrem : n + 1 - (n + 1) / 2 = m := by omega
      have hn_eq : (n : Int) + 1 = 2 * (m : Int) := by omega
      change 2 * ((n : Int) + 1) = (m : Int) * ((n + 1 - (n + 1) / 2 : Nat) : Int) * k at hk
      rw [hrem, hn_eq] at hk
      have hcancel : (m : Int) * 4 = (m : Int) * ((m : Int) * k) := by
        have e1 : 2 * (2 * (m : Int)) = (m : Int) * 4 := by omega
        have e2 : (m : Int) * (m : Int) * k = (m : Int) * ((m : Int) * k) := Int.mul_assoc _ _ _
        omega
      have hmk : 4 = (m : Int) * k := Int.eq_of_mul_eq_mul_left (by omega) hcancel
      have hm24 := (four_dvd_iff_d m hm).mp ⟨k, hmk⟩
      rcases hm24 with hm2 | hm4
      · right; left; omega
      · right; right; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨3, rfl⟩   -- A_2: 6 / 2 = 3
    · exact ⟨2, rfl⟩   -- A_3: 8 / 4 = 2
    · exact ⟨1, rfl⟩   -- A_7: 16 / 16 = 1

/-- all-n `A_n` ROOT-SHELL DICHOTOMY theorem (`n >= 2`):
    `A_n` is Class I (Dual pi-Rational) if and only if `n ∈ {2, 3, 7}`;
    for every other `n >= 2`, `A_n` is Class II (Packing-Rational / Covering-Defect). -/
theorem A_n_cov_pi_rational_iff (n : Nat) (hn : n ≥ 2) :
    IsPiRationalSqRat (A_n_tcov_num n) (A_n_tcov_den n) ↔ (n = 2 ∨ n = 3 ∨ n = 7) := by
  constructor
  · intro h
    by_cases hdiv : A_n_tcov_den n ∣ A_n_tcov_num n
    · exact (A_n_div_iff n hn).mp hdiv
    · exact False.elim (not_piRationalSq_of_not_dvd (A_n_tcov_den_pos n hn) hdiv h)
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, 6, by omega, rfl⟩   -- A_2: t^2 = 6/2 = 3 (pi/6)
    · exact ⟨by decide, 4, by omega, rfl⟩   -- A_3: t^2 = 8/4 = 2 (pi/4)
    · exact ⟨by decide, 3, by omega, rfl⟩   -- A_7: t^2 = 16/16 = 1 (pi/3)

theorem A_n_dichotomy (n : Nat) (hn : n ≥ 2) :
    ((n = 2 ∨ n = 3 ∨ n = 7) →
      HasDichotomyClass (IsPiRationalRat 1 1)
        (IsPiRationalSqRat (A_n_tcov_num n) (A_n_tcov_den n)) .classI_dualRational) ∧
    ((n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 7) →
      HasDichotomyClass (IsPiRationalRat 1 1)
        (IsPiRationalSqRat (A_n_tcov_num n) (A_n_tcov_den n)) .classII_packRational_covDefect) := by
  constructor
  · intro h; exact ⟨simply_laced_pack_rational, (A_n_cov_pi_rational_iff n hn).mpr h⟩
  · intro h; refine ⟨simply_laced_pack_rational, fun hc => ?_⟩
    have := (A_n_cov_pi_rational_iff n hn).mp hc; omega

/-! ### Part 2: All-n `D_n` Root Shells (`n >= 3`) -/

/-- Exact covering parameter of `D_n` (`n >= 3`):
    - At `n = 3` (`D_3 = A_3`): `omega_1` gives `t^2 = 2` while spinor weights give `8/3 > 2`, so `t_cov^2 = 2`.
    - For `n >= 4`: `omega_1` gives `2`, `omega_k` (`2 <= k <= n-2`) gives `8/k`, spinor weights
      `omega_{n-1}, omega_n` give `8/n`, and `8/n <= min(2, 8/k)` for all `n >= 4`. -/
def D_n_tcov_num (n : Nat) : Int := if n = 3 then 2 else 8
def D_n_tcov_den (n : Nat) : Int := if n = 3 then 1 else (n : Int)

theorem D_n_spinor_is_min (n k : Nat) (hn : n ≥ 4) (_hk2 : 2 ≤ k) (hkn : k ≤ n - 2) :
    8 * (k : Int) ≤ 8 * (n : Int) ∧ (8 : Int) ≤ 2 * (n : Int) := by
  constructor <;> omega

/-- Node-`k` alcove value `t_k^2 = 2 m_k^2 / (A^{-1})_{kk}` of `D_n` (Bourbaki numbering,
    `1 <= k <= n`): node 1 gives `2/1`; nodes `2 <= k <= n - 2` (mark 2, `(A^{-1})_{kk} = k`)
    give `8/k`; the spinor nodes `n - 1, n` (mark 1, `(A^{-1})_{kk} = n/4`) give `8/n`.
    These closed forms are the standard Cartan-inverse tables; `verify_pi_dichotomy.py`
    re-derives them by exact Cartan inversion for `n <= 20`. -/
def D_n_node_tcov_num (_n k : Nat) : Int := if k = 1 then 2 else 8
def D_n_node_tcov_den (n k : Nat) : Int :=
  if k = 1 then 1 else if k + 1 ≥ n then (n : Int) else (k : Int)

/-- Spinor minimality over every node: for `n >= 4`, `8/n <= t_k^2` for all `1 <= k <= n`;
    for `n = 3` (`D_3 = A_3`), node 1 gives `2 <= 8/3`, the spinor value. -/
theorem D_n_spinor_is_min_all_nodes :
    (∀ n k : Nat, n ≥ 4 → 1 ≤ k → k ≤ n →
      8 * D_n_node_tcov_den n k ≤ D_n_node_tcov_num n k * (n : Int)) ∧
    (D_n_node_tcov_num 3 1 * D_n_node_tcov_den 3 2 ≤ D_n_node_tcov_num 3 2 * D_n_node_tcov_den 3 1 ∧
     D_n_node_tcov_num 3 1 = 2 ∧ D_n_node_tcov_den 3 1 = 1 ∧
     D_n_node_tcov_num 3 2 = 8 ∧ D_n_node_tcov_den 3 2 = 3) := by
  refine ⟨fun n k hn hk1 hkn => ?_, by decide, rfl, rfl, rfl, rfl⟩
  simp only [D_n_node_tcov_num, D_n_node_tcov_den]
  by_cases h1 : k = 1
  · simp only [h1, ↓reduceIte]; omega
  · by_cases h2 : k + 1 ≥ n
    · simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]; omega

/-- `D_n_tcov_num n / D_n_tcov_den n` is the minimum over all nodes `1 <= k <= n` (`n >= 3`),
    and it is attained (spinor node `k = n` for `n >= 4`, node `1` for `n = 3`). -/
theorem D_n_min_tcov_sq_le_node (n k : Nat) (hn : n ≥ 3) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    D_n_tcov_num n * D_n_node_tcov_den n k ≤ D_n_node_tcov_num n k * D_n_tcov_den n := by
  simp only [D_n_tcov_num, D_n_tcov_den, D_n_node_tcov_num, D_n_node_tcov_den]
  by_cases h3 : n = 3
  · subst h3
    by_cases h1 : k = 1
    · simp only [h1, ↓reduceIte]; omega
    · have h2 : k + 1 ≥ 3 := by omega
      simp only [h1, h2, ↓reduceIte]; omega
  · by_cases h1 : k = 1
    · simp only [h1, h3, ↓reduceIte]; omega
    · by_cases h2 : k + 1 ≥ n
      · simp only [h1, h2, h3, ↓reduceIte]; omega
      · simp only [h1, h2, h3, ↓reduceIte]; omega

theorem D_n_min_attained (n : Nat) (hn : n ≥ 3) :
    (n = 3 → D_n_tcov_num n = D_n_node_tcov_num n 1 ∧ D_n_tcov_den n = D_n_node_tcov_den n 1) ∧
    (n ≥ 4 → D_n_tcov_num n = D_n_node_tcov_num n n ∧ D_n_tcov_den n = D_n_node_tcov_den n n) := by
  constructor
  · intro h3; subst h3; exact ⟨rfl, rfl⟩
  · intro h4
    have h3 : n ≠ 3 := by omega
    have hn1 : n ≠ 1 := by omega
    have hge : n + 1 ≥ n := by omega
    refine ⟨?_, ?_⟩
    · simp only [D_n_tcov_num, D_n_node_tcov_num, h3, hn1, ↓reduceIte]
    · simp only [D_n_tcov_den, D_n_node_tcov_den, h3, hn1, hge, ↓reduceIte]

theorem eight_dvd_iff_n (n : Nat) (hn : n ≥ 4) :
    ((n : Int) ∣ 8) ↔ (n = 4 ∨ n = 8) := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hk0 : k ≤ 0
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : (n : Int) ≥ 0) hk0; omega
    · by_cases hk1 : k = 1
      · rw [hk1] at hk; right; omega
      · by_cases hk2 : k = 2
        · rw [hk2] at hk; left; omega
        · have hk3 : k ≥ 3 := by omega
          have : (n : Int) * k ≥ 4 * 3 := Int.mul_le_mul (by omega) hk3 (by omega) (by omega)
          omega
  · rintro (rfl | rfl)
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩

/-- all-n `D_n` ROOT-SHELL DICHOTOMY theorem (`n >= 3`):
    `D_n` is Class I (Dual pi-Rational) if and only if `n ∈ {3, 4, 8}`;
    for every other `n >= 3`, `D_n` is Class II (Packing-Rational / Covering-Defect). -/
theorem D_n_cov_pi_rational_iff (n : Nat) (hn : n ≥ 3) :
    IsPiRationalSqRat (D_n_tcov_num n) (D_n_tcov_den n) ↔ (n = 3 ∨ n = 4 ∨ n = 8) := by
  by_cases h3 : n = 3
  · subst h3
    constructor
    · intro _; exact Or.inl rfl
    · intro _
      simp only [D_n_tcov_num, D_n_tcov_den, ↓reduceIte]
      exact ⟨by omega, 4, by omega, rfl⟩
  · have hn4 : n ≥ 4 := by omega
    simp only [D_n_tcov_num, D_n_tcov_den, h3, ↓reduceIte]
    constructor
    · intro h
      by_cases hdiv : (n : Int) ∣ 8
      · have h48 := (eight_dvd_iff_n n hn4).mp hdiv
        rcases h48 with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact False.elim (not_piRationalSq_of_not_dvd (by omega) hdiv h)
    · rintro (h | rfl | rfl)
      · exact False.elim h
      · exact ⟨by omega, 4, by omega, rfl⟩  -- D_4: t^2 = 8/4 = 2 (pi/4)
      · exact ⟨by omega, 3, by omega, rfl⟩  -- D_8: t^2 = 8/8 = 1 (pi/3)

theorem D_n_dichotomy (n : Nat) (hn : n ≥ 3) :
    ((n = 3 ∨ n = 4 ∨ n = 8) →
      HasDichotomyClass (IsPiRationalRat 1 1)
        (IsPiRationalSqRat (D_n_tcov_num n) (D_n_tcov_den n)) .classI_dualRational) ∧
    ((n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 8) →
      HasDichotomyClass (IsPiRationalRat 1 1)
        (IsPiRationalSqRat (D_n_tcov_num n) (D_n_tcov_den n)) .classII_packRational_covDefect) := by
  constructor
  · intro h; exact ⟨simply_laced_pack_rational, (D_n_cov_pi_rational_iff n hn).mpr h⟩
  · intro h; refine ⟨simply_laced_pack_rational, fun hc => ?_⟩
    have := (D_n_cov_pi_rational_iff n hn).mp hc; omega

/-! ### Part 3: Exceptional Root Shells `E_6`, `E_7`, `E_8` (certified Cartan inverses) -/

/-- Exact integer matrix multiplication check: `(A * B)[i][j] = scale * delta_{ij}`. -/
def matEntry (M : List (List Int)) (i j : Nat) : Int :=
  match M[i]? with
  | some row => match row[j]? with | some v => v | none => 0
  | none => 0

def matMulEntry (A B : List (List Int)) (n i j : Nat) : Int :=
  (List.range n).foldl (fun acc k => acc + matEntry A i k * matEntry B k j) 0

def checkScaledInverse (A B : List (List Int)) (n : Nat) (scale : Int) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      decide (matMulEntry A B n i j = (if i = j then scale else 0))

def checkMarksHighestRoot (A : List (List Int)) (marks : List Int) (n : Nat) : Bool :=
  -- Check <theta, alpha_j> >= 0 for all j and <theta, theta> = 2.
  let ip := (List.range n).map fun j =>
    (List.range n).foldl (fun acc i => acc + (marks[i]?.getD 0) * matEntry A i j) 0
  let norm2 := (List.range n).foldl (fun acc j => acc + (marks[j]?.getD 0) * (ip[j]?.getD 0)) 0
  (ip.all fun v => decide (v ≥ 0)) && decide (norm2 = 2)

/-- Exact `E_6` Cartan matrix (Bourbaki numbering), scaled inverse `3 * A(E_6)^{-1}`, and marks. -/
def cartanE6 : List (List Int) :=
  [[ 2,  0, -1,  0,  0,  0],
   [ 0,  2,  0, -1,  0,  0],
   [-1,  0,  2, -1,  0,  0],
   [ 0, -1, -1,  2, -1,  0],
   [ 0,  0,  0, -1,  2, -1],
   [ 0,  0,  0,  0, -1,  2]]

def invE6Scaled3 : List (List Int) :=
  [[4, 3, 5, 6, 4, 2],
   [3, 6, 6, 9, 6, 3],
   [5, 6, 10, 12, 8, 4],
   [6, 9, 12, 18, 12, 6],
   [4, 6, 8, 12, 10, 5],
   [2, 3, 4, 6, 5, 4]]

def marksE6 : List Int := [1, 2, 2, 3, 2, 1]

theorem E6_cartan_inverse_certified : checkScaledInverse cartanE6 invE6Scaled3 6 3 = true := rfl
theorem E6_highest_root_certified : checkMarksHighestRoot cartanE6 marksE6 6 = true := rfl

/-- Check that `t_cov(E_6)^2 = 3/2` is the exact global minimum over all 6 nodes `k = 1..6`:
    `2 * m_k^2 / (invE6Scaled3[k,k] / 3) = 6 * m_k^2 / invE6Scaled3[k,k] >= 3/2`
    iff `12 * m_k^2 >= 3 * invE6Scaled3[k,k]`, with equality at nodes 1 & 6 (`12*1 = 3*4`). -/
theorem E6_min_tcov_sq_certified :
    ((List.range 6).all fun k =>
      let m := marksE6[k]?.getD 0
      let w := matEntry invE6Scaled3 k k
      12 * m * m ≥ 3 * w) = true ∧
    (6 * (marksE6[0]?.getD (0 : Int)) * (marksE6[0]?.getD (0 : Int)) = (6 : Int) ∧
     matEntry invE6Scaled3 0 0 = 4) := ⟨rfl, rfl, rfl⟩

/-- `t_cov(E_6)^2` read off the certified data at node 1: `6 m_1^2 / (3 A^{-1})_{11}`. -/
def E6_tcov_num : Int := 6 * (marksE6[0]?.getD 0) * (marksE6[0]?.getD 0)
def E6_tcov_den : Int := matEntry invE6Scaled3 0 0

/-- Combines the certified Cartan inverse, the certified highest-root marks and the node
    minimum: node 1 attains the minimum over all six nodes, and its value is `6/4 = 3/2`. -/
theorem E6_tcov_sq_from_certificates :
    checkScaledInverse cartanE6 invE6Scaled3 6 3 = true ∧
    checkMarksHighestRoot cartanE6 marksE6 6 = true ∧
    ((List.range 6).all fun k =>
      decide (E6_tcov_num * matEntry invE6Scaled3 k k ≤
        6 * (marksE6[k]?.getD 0) * (marksE6[k]?.getD 0) * E6_tcov_den)) = true ∧
    E6_tcov_num * 2 = 3 * E6_tcov_den ∧ E6_tcov_den > 0 := by
  have hmin := E6_min_tcov_sq_certified
  exact ⟨E6_cartan_inverse_certified, E6_highest_root_certified, rfl,
         by rw [E6_tcov_num, E6_tcov_den, hmin.2.2]; rfl, by rw [E6_tcov_den, hmin.2.2]; decide⟩

/-- `E_6` root shell (72 roots on `S^5`): `t_pack = 1` (`pi/3`) and, from the certified data,
    `t_cov^2 = 6/4 = 3/2`, which is not pi-rational: Class II. -/
theorem E6_classII :
    E6_tcov_num * 2 = 3 * E6_tcov_den ∧
    HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat E6_tcov_num E6_tcov_den)
      .classII_packRational_covDefect ∧
    HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat 3 2) .classII_packRational_covDefect := by
  have ⟨_, _, _, heq, hpos⟩ := E6_tcov_sq_from_certificates
  have hn : E6_tcov_num = 6 := rfl
  have hd : E6_tcov_den = 4 := rfl
  refine ⟨heq, ⟨simply_laced_pack_rational, ?_⟩,
          ⟨simply_laced_pack_rational, not_piRationalSq_of_not_dvd (by omega) (by decide)⟩⟩
  rw [hn, hd]
  exact not_piRationalSq_of_not_dvd (by omega) (by decide)

/-- Exact `E_7` Cartan matrix, scaled inverse `2 * A(E_7)^{-1}`, and marks. -/
def cartanE7 : List (List Int) :=
  [[ 2,  0, -1,  0,  0,  0,  0],
   [ 0,  2,  0, -1,  0,  0,  0],
   [-1,  0,  2, -1,  0,  0,  0],
   [ 0, -1, -1,  2, -1,  0,  0],
   [ 0,  0,  0, -1,  2, -1,  0],
   [ 0,  0,  0,  0, -1,  2, -1],
   [ 0,  0,  0,  0,  0, -1,  2]]

def invE7Scaled2 : List (List Int) :=
  [[4, 4, 6, 8, 6, 4, 2],
   [4, 7, 8, 12, 9, 6, 3],
   [6, 8, 12, 16, 12, 8, 4],
   [8, 12, 16, 24, 18, 12, 6],
   [6, 9, 12, 18, 15, 10, 5],
   [4, 6, 8, 12, 10, 8, 4],
   [2, 3, 4, 6, 5, 4, 3]]

def marksE7 : List Int := [2, 2, 3, 4, 3, 2, 1]

theorem E7_cartan_inverse_certified : checkScaledInverse cartanE7 invE7Scaled2 7 2 = true := rfl
theorem E7_highest_root_certified : checkMarksHighestRoot cartanE7 marksE7 7 = true := rfl

/-- Check `t_cov(E_7)^2 = 4/3` is the exact global minimum over all 7 nodes `k = 1..7`:
    `2 * m_k^2 / (invE7Scaled2[k,k] / 2) = 4 * m_k^2 / invE7Scaled2[k,k] >= 4/3`
    iff `12 * m_k^2 >= 4 * invE7Scaled2[k,k]`, with equality at node 7 (`12*1 = 4*3`). -/
theorem E7_min_tcov_sq_certified :
    ((List.range 7).all fun k =>
      let m := marksE7[k]?.getD 0
      let w := matEntry invE7Scaled2 k k
      12 * m * m ≥ 4 * w) = true ∧
    (4 * (marksE7[6]?.getD (0 : Int)) * (marksE7[6]?.getD (0 : Int)) = (4 : Int) ∧
     matEntry invE7Scaled2 6 6 = 3) := ⟨rfl, rfl, rfl⟩

/-- `t_cov(E_7)^2` read off the certified data at node 7: `4 m_7^2 / (2 A^{-1})_{77}`. -/
def E7_tcov_num : Int := 4 * (marksE7[6]?.getD 0) * (marksE7[6]?.getD 0)
def E7_tcov_den : Int := matEntry invE7Scaled2 6 6

theorem E7_tcov_sq_from_certificates :
    checkScaledInverse cartanE7 invE7Scaled2 7 2 = true ∧
    checkMarksHighestRoot cartanE7 marksE7 7 = true ∧
    ((List.range 7).all fun k =>
      decide (E7_tcov_num * matEntry invE7Scaled2 k k ≤
        4 * (marksE7[k]?.getD 0) * (marksE7[k]?.getD 0) * E7_tcov_den)) = true ∧
    E7_tcov_num * 3 = 4 * E7_tcov_den ∧ E7_tcov_den > 0 := by
  have hmin := E7_min_tcov_sq_certified
  exact ⟨E7_cartan_inverse_certified, E7_highest_root_certified, rfl,
         by rw [E7_tcov_num, E7_tcov_den, hmin.2.2]; rfl, by rw [E7_tcov_den, hmin.2.2]; decide⟩

/-- `E_7` root shell (126 roots on `S^6`): `t_pack = 1` (`pi/3`) and, from the certified data,
    `t_cov^2 = 4/3`, which is not pi-rational: Class II. -/
theorem E7_classII :
    E7_tcov_num * 3 = 4 * E7_tcov_den ∧
    HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat E7_tcov_num E7_tcov_den)
      .classII_packRational_covDefect ∧
    HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat 4 3) .classII_packRational_covDefect := by
  have ⟨_, _, _, heq, _⟩ := E7_tcov_sq_from_certificates
  have hn : E7_tcov_num = 4 := rfl
  have hd : E7_tcov_den = 3 := rfl
  refine ⟨heq, ⟨simply_laced_pack_rational, ?_⟩,
          ⟨simply_laced_pack_rational, not_piRationalSq_of_not_dvd (by omega) (by decide)⟩⟩
  rw [hn, hd]
  exact not_piRationalSq_of_not_dvd (by omega) (by decide)

/-- Exact `E_8` Cartan matrix, unscaled integer inverse `A(E_8)^{-1}` (`det = 1`), and marks. -/
def cartanE8 : List (List Int) :=
  [[ 2,  0, -1,  0,  0,  0,  0,  0],
   [ 0,  2,  0, -1,  0,  0,  0,  0],
   [-1,  0,  2, -1,  0,  0,  0,  0],
   [ 0, -1, -1,  2, -1,  0,  0,  0],
   [ 0,  0,  0, -1,  2, -1,  0,  0],
   [ 0,  0,  0,  0, -1,  2, -1,  0],
   [ 0,  0,  0,  0,  0, -1,  2, -1],
   [ 0,  0,  0,  0,  0,  0, -1,  2]]

def invE8 : List (List Int) :=
  [[4, 5, 7, 10, 8, 6, 4, 2],
   [5, 8, 10, 15, 12, 9, 6, 3],
   [7, 10, 14, 20, 16, 12, 8, 4],
   [10, 15, 20, 30, 24, 18, 12, 6],
   [8, 12, 16, 24, 20, 15, 10, 5],
   [6, 9, 12, 18, 15, 12, 8, 4],
   [4, 6, 8, 12, 10, 8, 6, 3],
   [2, 3, 4, 6, 5, 4, 3, 2]]

def marksE8 : List Int := [2, 3, 4, 6, 5, 4, 3, 2]

theorem E8_cartan_inverse_certified : checkScaledInverse cartanE8 invE8 8 1 = true := rfl
theorem E8_highest_root_certified : checkMarksHighestRoot cartanE8 marksE8 8 = true := rfl

/-- Check `t_cov(E_8)^2 = 2` is the exact global minimum over all 8 nodes `k = 1..8`,
    achieved uniquely at node 1 (`D_8` deep hole: `m_1 = 2, ||omega_1||^2 = 4 => t^2 = 2`),
    while node 2 (`A_8` shallow hole: `m_2 = 3, ||omega_2||^2 = 8 => t^2 = 18/8 = 9/4, t = 3/2`). -/
theorem E8_deep_and_shallow_holes_certified :
    ((List.range 8).all fun k =>
      let m := marksE8[k]?.getD 0
      let w := matEntry invE8 k k
      2 * m * m ≥ 2 * w) = true ∧
    -- strict inequality at every node `k ≠ 1` (indices `1..7`): node 1 is the unique minimum
    ((List.range 7).all fun j =>
      let m := marksE8[j + 1]?.getD 0
      let w := matEntry invE8 (j + 1) (j + 1)
      2 * m * m > 2 * w) = true ∧
    (2 * (marksE8[0]?.getD (0 : Int)) * (marksE8[0]?.getD (0 : Int)) = (8 : Int) ∧ matEntry invE8 0 0 = 4) ∧
    (2 * (marksE8[1]?.getD (0 : Int)) * (marksE8[1]?.getD (0 : Int)) = (18 : Int) ∧ matEntry invE8 1 1 = 8) :=
  ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- `t_cov(E_8)^2` (deep hole, node 1) and the shallow-hole value (node 2) read off the data. -/
def E8_tcov_num : Int := 2 * (marksE8[0]?.getD 0) * (marksE8[0]?.getD 0)
def E8_tcov_den : Int := matEntry invE8 0 0
def E8_shallow_num : Int := 2 * (marksE8[1]?.getD 0) * (marksE8[1]?.getD 0)
def E8_shallow_den : Int := matEntry invE8 1 1

theorem E8_tcov_sq_from_certificates :
    checkScaledInverse cartanE8 invE8 8 1 = true ∧
    checkMarksHighestRoot cartanE8 marksE8 8 = true ∧
    ((List.range 7).all fun j =>
      decide (E8_tcov_num * matEntry invE8 (j + 1) (j + 1) <
        2 * (marksE8[j + 1]?.getD 0) * (marksE8[j + 1]?.getD 0) * E8_tcov_den)) = true ∧
    E8_tcov_num = 2 * E8_tcov_den ∧ E8_tcov_den > 0 ∧
    E8_shallow_num * 4 = 9 * E8_shallow_den := by
  have hc := E8_deep_and_shallow_holes_certified
  exact ⟨E8_cartan_inverse_certified, E8_highest_root_certified, rfl,
         by rw [E8_tcov_num, E8_tcov_den, hc.2.2.1.2]; rfl,
         by rw [E8_tcov_den, hc.2.2.1.2]; decide,
         by rw [E8_shallow_num, E8_shallow_den, hc.2.2.2.2]; rfl⟩

/-- `E_8` root shell (240 roots on `S^7`):
    - Packing (`pi/3`) + Deep-hole / Spherical covering (`D_8` hole, `pi/4`): Class I.
    - Shallow-hole (`A_8` hole, `cos = 3/4`, `t = 3/2`): provably pi-defect. -/
theorem E8_classI_with_shallow_hole_split :
    HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat 2 1) .classI_dualRational ∧
    ¬ IsPiRationalRat 3 2 ∧
    ¬ IsPiRationalSqRat 9 4 ∧
    E8_tcov_num = 2 * E8_tcov_den ∧
    HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat E8_tcov_num E8_tcov_den)
      .classI_dualRational ∧
    E8_shallow_num * 4 = 9 * E8_shallow_den ∧
    ¬ IsPiRationalSqRat E8_shallow_num E8_shallow_den := by
  have ⟨_, _, _, heq, _, hsh⟩ := E8_tcov_sq_from_certificates
  have hn : E8_tcov_num = 8 := rfl
  have hd : E8_tcov_den = 4 := rfl
  have hsn : E8_shallow_num = 18 := rfl
  have hsd : E8_shallow_den = 8 := rfl
  refine ⟨⟨simply_laced_pack_rational, ⟨by omega, 4, by omega, rfl⟩⟩,
         not_piRationalRat_of_not_dvd (by omega) (by decide),
         not_piRationalSq_of_not_dvd (by omega) (by decide), heq,
         ⟨simply_laced_pack_rational, ?_⟩, hsh, ?_⟩
  · rw [hn, hd]; exact ⟨by omega, 4, by omega, rfl⟩
  · rw [hsn, hsd]; exact not_piRationalSq_of_not_dvd (by omega) (by decide)

/-! ### Part 4: Master ADE Simply-Laced Root-Shell Classification Theorem -/

/-- COMPLETE ADE DICHOTOMY theorem:
    Across all infinitely many irreducible simply-laced root shells (`A_n` for `n >= 2`,
    `D_n` for `n >= 3`, `E_6`, `E_7`, `E_8`), packing is universally pi-rational (`pi/3`),
    and spherical (= Euclidean deep-hole) covering is pi-rational if and only if
    the root system belongs to the exact six-ELEMENT SET `{A_2, A_3 (= D_3), D_4, A_7, D_8, E_8}`. -/
theorem ADE_complete_dichotomy :
    (∀ n : Nat, n ≥ 2 →
      (IsPiRationalSqRat (A_n_tcov_num n) (A_n_tcov_den n) ↔ (n = 2 ∨ n = 3 ∨ n = 7))) ∧
    (∀ n : Nat, n ≥ 3 →
      (IsPiRationalSqRat (D_n_tcov_num n) (D_n_tcov_den n) ↔ (n = 3 ∨ n = 4 ∨ n = 8))) ∧
    ¬ IsPiRationalSqRat 3 2 ∧
    ¬ IsPiRationalSqRat 4 3 ∧
    IsPiRationalSqRat 2 1 := by
  refine ⟨fun n hn => A_n_cov_pi_rational_iff n hn,
          fun n hn => D_n_cov_pi_rational_iff n hn,
          E6_classII.2.2.2, E7_classII.2.2.2, E8_classI_with_shallow_hole_split.1.2⟩

end PiDichotomy.RootSystems
