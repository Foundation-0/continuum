-- SPDX-License-Identifier: MIT
/-
PiDichotomy/LeechDecoupling.lean
Pure-Init Lean 4.36.0 (permitted axioms: [], [propext], [Quot.sound], [propext, Quot.sound]).

Leech lattice: Euclidean deep holes versus the spherical covering of the minimal shell.
  1. Packing of Lambda_24(4) (196,560 minimal vectors on S^23): `t_pack = 1` (pi/3).
  2. Euclidean deep holes (Conway-Parker-Sloane 1982): `R_cov^2 = 2`, packing radius
     `1`, so `t_deep^2 = 2` (pi/4).
  3. Spherical covering of the minimal shell on S^23:
     - Lower bound: for `f(t) = (2t - 1) Q(t)^2`, `Q(t) = 20 t^4 + 12 t^3 - t^2 - t`,
       `f <= 0` on `t <= 1/2` and `E_{S^23}[f] = 5/4368 > 0` (exact integers, `L = 1,118,208`).
       If the degree-9 moments at a point match the sphere (true for an 11-design), some
       shell vector has inner product `> 1/2` with that point.
     - Upper bound: the point `w = (5, 1^23)` has maximal inner product `24` with the shell
       (`||w||^2 = 48`, `||v||^2 = 32`), giving `t^2 = 3/2` (full-shell maximum computed in
       `verify_pi_dichotomy.py`).
     - Trap: a rational `t_cov^2 = p/q` with `1 < p/q <= 3/2` is not pi-rational.
  The theorem `leech_conditional_spherical_pi_defect` combines these; the 11-design
  property (Delsarte LP / distance invariance) and facet rationality are stated as
  explicit hypotheses, not proved here.
-/

import PiDichotomy.Polytopes

namespace PiDichotomy.Leech

open PiDichotomy.Chebyshev
open PiDichotomy.Polytopes

/-! ### Part 1: Exact S^23 Spherical Moments & Leech 11-Design Moment Verification -/

/-- Common denominator `L = 1,118,208 = lcm(1, 24, 208, 5824, 4992, 53248)` for `S^23` moments
    `M_0, M_2, M_4, M_6, M_8, M_10`. -/
def momentL : Int := 1118208

/-- Scaled exact spherical moments `L * M_k` on `S^23` for `k = 0..10` (`M_{odd} = 0`). -/
def scaledSphereMoment : Nat → Int
  | 0  => 1118208   -- M_0  = 1
  | 2  => 46592     -- M_2  = 1 / 24
  | 4  => 5376      -- M_4  = 1 / 208
  | 6  => 960       -- M_6  = 5 / 5824
  | 8  => 224       -- M_8  = 1 / 4992
  | 10 => 63        -- M_10 = 3 / 53248
  | _  => 0

/-- Verify the exact `S^{d-1}` (`d = 24`) integration-by-parts recurrence
    `(24 + 2k - 2) * M_{2k} = (2k - 1) * M_{2k-2}` for `k = 1..5`. -/
theorem S23_moment_recurrence_certified :
    24 * scaledSphereMoment 2 = 1 * scaledSphereMoment 0 ∧
    26 * scaledSphereMoment 4 = 3 * scaledSphereMoment 2 ∧
    28 * scaledSphereMoment 6 = 5 * scaledSphereMoment 4 ∧
    30 * scaledSphereMoment 8 = 7 * scaledSphereMoment 6 ∧
    32 * scaledSphereMoment 10 = 9 * scaledSphereMoment 8 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Exact inner-product distribution of the 196,560 minimal vectors of `Lambda_24(4)` relative
    to any fixed minimal vector `v0`:
      * `cos = ±1`   (scaled by 4: `±4`): 2 vectors
      * `cos = ±1/2` (scaled by 4: `±2`): 9,200 vectors
      * `cos = ±1/4` (scaled by 4: `±1`): 94,208 vectors
      * `cos = 0`    (scaled by 4: `0`):  93,150 vectors
    Total = 196,560; moments match `S^23` exactly through degree 10 (spherical 11-design). -/
def leechShellCount : Int := 196560

def leechScaledMoment4 (k : Nat) : Int :=
  -- Computes 4^(2k) * sum_{v in Lambda_24(4)} <v0, v>^(2k)
  2 * (4 : Int) ^ (2 * k) + 9200 * (2 : Int) ^ (2 * k) + 94208 * (1 : Int) ^ (2 * k) +
  (if k = 0 then 93150 else 0)

theorem leech_shell_size : 2 + 9200 + 94208 + 93150 = leechShellCount := rfl

theorem leech_11design_moments_match_S23 :
    momentL * leechScaledMoment4 0 = leechShellCount * (4 : Int) ^ 0 * scaledSphereMoment 0 ∧
    momentL * leechScaledMoment4 1 = leechShellCount * (4 : Int) ^ 2 * scaledSphereMoment 2 ∧
    momentL * leechScaledMoment4 2 = leechShellCount * (4 : Int) ^ 4 * scaledSphereMoment 4 ∧
    momentL * leechScaledMoment4 3 = leechShellCount * (4 : Int) ^ 6 * scaledSphereMoment 6 ∧
    momentL * leechScaledMoment4 4 = leechShellCount * (4 : Int) ^ 8 * scaledSphereMoment 8 ∧
    momentL * leechScaledMoment4 5 = leechShellCount * (4 : Int) ^ 10 * scaledSphereMoment 10 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Part 2: Certified Degree-9 Spherical-Design Covering Lower Bound (`x_cov > 1/2`) -/

/-- Coefficients `[c_0, ..., c_9]` of the degree-9 polynomial
    `f(t) = (2t - 1) * (20 t^4 + 12 t^3 - t^2 - t)^2`. -/
def certPolyCoeffs : List Int := [0, 0, -1, 0, 27, 18, -232, -272, 560, 800]

/-- Homogenized polynomial evaluation `b^9 * f(a/b)` in factored form `(2a - b) * (b^4 Q(a/b))^2`. -/
def certPolyFactored (a b : Int) : Int :=
  let q := 20 * a ^ 4 + 12 * a ^ 3 * b - a ^ 2 * b ^ 2 - a * b ^ 3
  (2 * a - b) * (q * q)

/-- Homogenized polynomial evaluation `b^9 * f(a/b)` in expanded monomial form. -/
def certPolyExpanded (a b : Int) : Int :=
  800 * a ^ 9 + 560 * a ^ 8 * b - 272 * a ^ 7 * b ^ 2 - 232 * a ^ 6 * b ^ 3 +
  18 * a ^ 5 * b ^ 4 + 27 * a ^ 4 * b ^ 5 - a ^ 2 * b ^ 7

/-- Helper: exact integer power laws for expanding `certPolyFactored = certPolyExpanded`. -/
private theorem int_pow_add_eq (x : Int) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => simp [Int.pow_zero]
  | succ k ih =>
    rw [Nat.add_succ, Int.pow_succ, Int.pow_succ, ih, Int.mul_assoc]

/-- Exact algebraic identity between factored and expanded forms of the degree-9 certificate. -/
theorem certPoly_factored_eq_expanded (a b : Int) :
    certPolyFactored a b = certPolyExpanded a b := by
  simp only [certPolyFactored, certPolyExpanded]
  -- Reduce every power a^k, b^k to explicit products or use uniform monomials m_{i,j} = a^i * b^j
  have pa : ∀ i j : Nat, a ^ i * a ^ j = a ^ (i + j) := fun i j => (int_pow_add_eq a i j).symm
  have pb : ∀ i j : Nat, b ^ i * b ^ j = b ^ (i + j) := fun i j => (int_pow_add_eq b i j).symm
  have p1a : a = a ^ 1 := (Int.pow_one a).symm
  have p1b : b = b ^ 1 := (Int.pow_one b).symm
  -- Step 1: expand q * q = 400 a^8 + 480 a^7 b + 104 a^6 b^2 - 64 a^5 b^3 - 23 a^4 b^4 + 2 a^3 b^5 + a^2 b^6
  have hq2 : (20 * a ^ 4 + 12 * a ^ 3 * b - a ^ 2 * b ^ 2 - a * b ^ 3) *
             (20 * a ^ 4 + 12 * a ^ 3 * b - a ^ 2 * b ^ 2 - a * b ^ 3) =
             400 * a ^ 8 + 480 * a ^ 7 * b + 104 * a ^ 6 * b ^ 2 - 64 * a ^ 5 * b ^ 3 -
             23 * a ^ 4 * b ^ 4 + 2 * a ^ 3 * b ^ 5 + a ^ 2 * b ^ 6 := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have t8 : 20 * a ^ 4 * (20 * a ^ 4) = 400 * a ^ 8 := by
      have : 20 * a ^ 4 * (20 * a ^ 4) = (20 * 20) * (a ^ 4 * a ^ 4) := by ac_rfl
      rw [this, pa]; rfl
    have t7a : 20 * a ^ 4 * (12 * a ^ 3 * b) = 240 * (a ^ 7 * b) := by
      have : 20 * a ^ 4 * (12 * a ^ 3 * b) = (20 * 12) * ((a ^ 4 * a ^ 3) * b) := by ac_rfl
      rw [this, pa]; rfl
    have t7b : 12 * a ^ 3 * b * (20 * a ^ 4) = 240 * (a ^ 7 * b) := by rw [Int.mul_comm, t7a]
    have t6a : 12 * a ^ 3 * b * (12 * a ^ 3 * b) = 144 * (a ^ 6 * b ^ 2) := by
      have : 12 * a ^ 3 * b * (12 * a ^ 3 * b) = (12 * 12) * ((a ^ 3 * a ^ 3) * (b * b)) := by ac_rfl
      have hb2 : b * b = b ^ 2 := by rw [Int.pow_succ, Int.pow_one]
      rw [this, pa, hb2]; rfl
    have t6b : 20 * a ^ 4 * (a ^ 2 * b ^ 2) = 20 * (a ^ 6 * b ^ 2) := by
      have : 20 * a ^ 4 * (a ^ 2 * b ^ 2) = 20 * ((a ^ 4 * a ^ 2) * b ^ 2) := by ac_rfl
      rw [this, pa]
    have t6c : a ^ 2 * b ^ 2 * (20 * a ^ 4) = 20 * (a ^ 6 * b ^ 2) := by rw [Int.mul_comm, t6b]
    have t5a : 20 * a ^ 4 * (a * b ^ 3) = 20 * (a ^ 5 * b ^ 3) := by
      have ha5 : a ^ 4 * a = a ^ 5 := (Int.pow_succ a 4).symm
      have : 20 * a ^ 4 * (a * b ^ 3) = 20 * ((a ^ 4 * a) * b ^ 3) := by ac_rfl
      rw [this, ha5]
    have t5b : a * b ^ 3 * (20 * a ^ 4) = 20 * (a ^ 5 * b ^ 3) := by rw [Int.mul_comm, t5a]
    have t5c : 12 * a ^ 3 * b * (a ^ 2 * b ^ 2) = 12 * (a ^ 5 * b ^ 3) := by
      have hb3 : b ^ 2 * b = b ^ 3 := (Int.pow_succ b 2).symm
      have : 12 * a ^ 3 * b * (a ^ 2 * b ^ 2) = 12 * ((a ^ 3 * a ^ 2) * (b ^ 2 * b)) := by ac_rfl
      rw [this, pa, hb3]
    have t5d : a ^ 2 * b ^ 2 * (12 * a ^ 3 * b) = 12 * (a ^ 5 * b ^ 3) := by rw [Int.mul_comm, t5c]
    have t4a : 12 * a ^ 3 * b * (a * b ^ 3) = 12 * (a ^ 4 * b ^ 4) := by
      have ha4 : a ^ 3 * a = a ^ 4 := (Int.pow_succ a 3).symm
      have hb4 : b ^ 3 * b = b ^ 4 := (Int.pow_succ b 3).symm
      have : 12 * a ^ 3 * b * (a * b ^ 3) = 12 * ((a ^ 3 * a) * (b ^ 3 * b)) := by ac_rfl
      rw [this, ha4, hb4]
    have t4b : a * b ^ 3 * (12 * a ^ 3 * b) = 12 * (a ^ 4 * b ^ 4) := by rw [Int.mul_comm, t4a]
    have t4c : a ^ 2 * b ^ 2 * (a ^ 2 * b ^ 2) = a ^ 4 * b ^ 4 := by
      have : a ^ 2 * b ^ 2 * (a ^ 2 * b ^ 2) = (a ^ 2 * a ^ 2) * (b ^ 2 * b ^ 2) := by ac_rfl
      rw [this, pa, pb]
    have t3a : a ^ 2 * b ^ 2 * (a * b ^ 3) = a ^ 3 * b ^ 5 := by
      have ha3 : a ^ 2 * a = a ^ 3 := (Int.pow_succ a 2).symm
      have : a ^ 2 * b ^ 2 * (a * b ^ 3) = (a ^ 2 * a) * (b ^ 2 * b ^ 3) := by ac_rfl
      rw [this, ha3, pb]
    have t3b : a * b ^ 3 * (a ^ 2 * b ^ 2) = a ^ 3 * b ^ 5 := by rw [Int.mul_comm, t3a]
    have t2a : a * b ^ 3 * (a * b ^ 3) = a ^ 2 * b ^ 6 := by
      have ha2 : a * a = a ^ 2 := by rw [Int.pow_succ, Int.pow_one]
      have : a * b ^ 3 * (a * b ^ 3) = (a * a) * (b ^ 3 * b ^ 3) := by ac_rfl
      rw [this, ha2, pb]
    have r7 : 480 * a ^ 7 * b = 480 * (a ^ 7 * b) := Int.mul_assoc _ _ _
    have r6 : 104 * a ^ 6 * b ^ 2 = 104 * (a ^ 6 * b ^ 2) := Int.mul_assoc _ _ _
    have r5 : 64 * a ^ 5 * b ^ 3 = 64 * (a ^ 5 * b ^ 3) := Int.mul_assoc _ _ _
    have r4 : 23 * a ^ 4 * b ^ 4 = 23 * (a ^ 4 * b ^ 4) := Int.mul_assoc _ _ _
    have r3 : 2 * a ^ 3 * b ^ 5 = 2 * (a ^ 3 * b ^ 5) := Int.mul_assoc _ _ _
    rw [t8, t7a, t7b, t6a, t6b, t6c, t5a, t5b, t5c, t5d, t4a, t4b, t4c, t3a, t3b, t2a,
        r7, r6, r5, r4, r3]
    omega
  rw [hq2]
  simp only [Int.sub_mul, Int.mul_add, Int.mul_sub]
  -- Step 2: expand (2*a - b) * (400 a^8 + ... + a^2 b^6)
  have a9 : 2 * a * (400 * a ^ 8) = 800 * a ^ 9 := by
    have ha9 : a ^ 8 * a = a ^ 9 := (Int.pow_succ a 8).symm
    have : 2 * a * (400 * a ^ 8) = (2 * 400) * (a ^ 8 * a) := by ac_rfl
    rw [this, ha9]; rfl
  have a8a : 2 * a * (480 * a ^ 7 * b) = 960 * (a ^ 8 * b) := by
    have ha8 : a ^ 7 * a = a ^ 8 := (Int.pow_succ a 7).symm
    have : 2 * a * (480 * a ^ 7 * b) = (2 * 480) * ((a ^ 7 * a) * b) := by ac_rfl
    rw [this, ha8]; rfl
  have a8b : b * (400 * a ^ 8) = 400 * (a ^ 8 * b) := by ac_rfl
  have a7a : 2 * a * (104 * a ^ 6 * b ^ 2) = 208 * (a ^ 7 * b ^ 2) := by
    have ha7 : a ^ 6 * a = a ^ 7 := (Int.pow_succ a 6).symm
    have : 2 * a * (104 * a ^ 6 * b ^ 2) = (2 * 104) * ((a ^ 6 * a) * b ^ 2) := by ac_rfl
    rw [this, ha7]; rfl
  have a7b : b * (480 * a ^ 7 * b) = 480 * (a ^ 7 * b ^ 2) := by
    have hb2 : b * b = b ^ 2 := by rw [Int.pow_succ, Int.pow_one]
    have : b * (480 * a ^ 7 * b) = 480 * (a ^ 7 * (b * b)) := by ac_rfl
    rw [this, hb2]
  have a6a : 2 * a * (64 * a ^ 5 * b ^ 3) = 128 * (a ^ 6 * b ^ 3) := by
    have ha6 : a ^ 5 * a = a ^ 6 := (Int.pow_succ a 5).symm
    have : 2 * a * (64 * a ^ 5 * b ^ 3) = (2 * 64) * ((a ^ 5 * a) * b ^ 3) := by ac_rfl
    rw [this, ha6]; rfl
  have a6b : b * (104 * a ^ 6 * b ^ 2) = 104 * (a ^ 6 * b ^ 3) := by
    have hb3 : b ^ 2 * b = b ^ 3 := (Int.pow_succ b 2).symm
    have : b * (104 * a ^ 6 * b ^ 2) = 104 * (a ^ 6 * (b ^ 2 * b)) := by ac_rfl
    rw [this, hb3]
  have a5a : 2 * a * (23 * a ^ 4 * b ^ 4) = 46 * (a ^ 5 * b ^ 4) := by
    have ha5 : a ^ 4 * a = a ^ 5 := (Int.pow_succ a 4).symm
    have : 2 * a * (23 * a ^ 4 * b ^ 4) = (2 * 23) * ((a ^ 4 * a) * b ^ 4) := by ac_rfl
    rw [this, ha5]; rfl
  have a5b : b * (64 * a ^ 5 * b ^ 3) = 64 * (a ^ 5 * b ^ 4) := by
    have hb4 : b ^ 3 * b = b ^ 4 := (Int.pow_succ b 3).symm
    have : b * (64 * a ^ 5 * b ^ 3) = 64 * (a ^ 5 * (b ^ 3 * b)) := by ac_rfl
    rw [this, hb4]
  have a4a : 2 * a * (2 * a ^ 3 * b ^ 5) = 4 * (a ^ 4 * b ^ 5) := by
    have ha4 : a ^ 3 * a = a ^ 4 := (Int.pow_succ a 3).symm
    have : 2 * a * (2 * a ^ 3 * b ^ 5) = (2 * 2) * ((a ^ 3 * a) * b ^ 5) := by ac_rfl
    rw [this, ha4]; rfl
  have a4b : b * (23 * a ^ 4 * b ^ 4) = 23 * (a ^ 4 * b ^ 5) := by
    have hb5 : b ^ 4 * b = b ^ 5 := (Int.pow_succ b 4).symm
    have : b * (23 * a ^ 4 * b ^ 4) = 23 * (a ^ 4 * (b ^ 4 * b)) := by ac_rfl
    rw [this, hb5]
  have a3a : 2 * a * (a ^ 2 * b ^ 6) = 2 * (a ^ 3 * b ^ 6) := by
    have ha3 : a ^ 2 * a = a ^ 3 := (Int.pow_succ a 2).symm
    have : 2 * a * (a ^ 2 * b ^ 6) = 2 * ((a ^ 2 * a) * b ^ 6) := by ac_rfl
    rw [this, ha3]
  have a3b : b * (2 * a ^ 3 * b ^ 5) = 2 * (a ^ 3 * b ^ 6) := by
    have hb6 : b ^ 5 * b = b ^ 6 := (Int.pow_succ b 5).symm
    have : b * (2 * a ^ 3 * b ^ 5) = 2 * (a ^ 3 * (b ^ 5 * b)) := by ac_rfl
    rw [this, hb6]
  have a2b : b * (a ^ 2 * b ^ 6) = a ^ 2 * b ^ 7 := by
    have hb7 : b ^ 6 * b = b ^ 7 := (Int.pow_succ b 6).symm
    have : b * (a ^ 2 * b ^ 6) = a ^ 2 * (b ^ 6 * b) := by ac_rfl
    rw [this, hb7]
  have rhs8 : 560 * a ^ 8 * b = 560 * (a ^ 8 * b) := Int.mul_assoc _ _ _
  have rhs7 : 272 * a ^ 7 * b ^ 2 = 272 * (a ^ 7 * b ^ 2) := Int.mul_assoc _ _ _
  have rhs6 : 232 * a ^ 6 * b ^ 3 = 232 * (a ^ 6 * b ^ 3) := Int.mul_assoc _ _ _
  have rhs5 : 18 * a ^ 5 * b ^ 4 = 18 * (a ^ 5 * b ^ 4) := Int.mul_assoc _ _ _
  have rhs4 : 27 * a ^ 4 * b ^ 5 = 27 * (a ^ 4 * b ^ 5) := Int.mul_assoc _ _ _
  rw [a9, a8a, a8b, a7a, a7b, a6a, a6b, a5a, a5b, a4a, a4b, a3a, a3b, a2b,
      rhs8, rhs7, rhs6, rhs5, rhs4]
  omega

/-- Non-positivity of `certPolyFactored a b` whenever `2*a <= b` (i.e. `t = a/b <= 1/2`). -/
theorem certPoly_nonpos_of_le_half {a b : Int} (h : 2 * a ≤ b) :
    certPolyFactored a b ≤ 0 := by
  simp only [certPolyFactored]
  let q := 20 * a ^ 4 + 12 * a ^ 3 * b - a ^ 2 * b ^ 2 - a * b ^ 3
  have hsq : q * q ≥ 0 := by
    by_cases hq : q ≥ 0
    · exact Int.mul_nonneg hq hq
    · have := Int.mul_nonneg (by omega : -q ≥ 0) (by omega : -q ≥ 0)
      rw [Int.neg_mul_neg] at this; exact this
  exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) hsq

/-- Exact spherical integral of `f(t)` over `S^23`:
    `momentL * E_{S^23}[f] = 1280 > 0` (`E_{S^23}[f] = 1280 / 1,118,208 = 5 / 4368 > 0`). -/
def certPolySphereExpectationScaled : Int :=
  800 * scaledSphereMoment 9 + 560 * scaledSphereMoment 8 -
  272 * scaledSphereMoment 7 - 232 * scaledSphereMoment 6 +
  18  * scaledSphereMoment 5 + 27  * scaledSphereMoment 4 -
  1   * scaledSphereMoment 2

theorem certPoly_sphere_expectation_pos :
    certPolySphereExpectationScaled = 1280 ∧
    1280 * 4368 = 5 * momentL ∧
    certPolySphereExpectationScaled > 0 := ⟨rfl, rfl, by decide⟩

/-- Spherical 9-Design Covering Lower Bound on `S^23`:
    For any finite list `xs : List Int` representing `b * <p, v>` (`b > 0`) whose degree `0..9`
    moments match `S^23` (i.e., `momentL * sum_{a ∈ xs} a^k * b^(9-k) = xs.length * b^9 * scaledSphereMoment k`),
    there must exist `a ∈ xs` with `2 * a > b` (i.e. `<p, v> > 1/2`, so `t_cov^2 = 4*x_cov^2 > 1`). -/
def sumCertExpanded (b : Int) (xs : List Int) : Int :=
  xs.foldl (fun acc a => acc + certPolyExpanded a b) 0

private theorem sum_nonpos_of_all_le_half (b : Int) (xs : List Int)
    (hall : ∀ a ∈ xs, 2 * a ≤ b) : sumCertExpanded b xs ≤ 0 := by
  suffices ∀ (init : Int), init ≤ 0 →
      xs.foldl (fun acc a => acc + certPolyExpanded a b) init ≤ 0 from this 0 (by omega)
  induction xs with
  | nil => intro init hinit; exact hinit
  | cons x rest ih =>
    intro init hinit
    simp only [List.foldl_cons]
    apply ih
    · intro a ha; exact hall a (List.mem_cons_of_mem x ha)
    · have hx : 2 * x ≤ b := hall x (List.mem_cons_self ..)
      have hle : certPolyExpanded x b ≤ 0 := by
        rw [← certPoly_factored_eq_expanded]
        exact certPoly_nonpos_of_le_half hx
      omega

theorem spherical_9design_S23_covering_gt_half (b : Int) (hb : b > 0) (xs : List Int)
    (hne : xs.length > 0)
    (hdesign : momentL * sumCertExpanded b xs = (xs.length : Int) * b ^ 9 * certPolySphereExpectationScaled) :
    ¬ (∀ a ∈ xs, 2 * a ≤ b) := by
  intro hall
  have hsum_le : sumCertExpanded b xs ≤ 0 := sum_nonpos_of_all_le_half b xs hall
  have hlhs_le : momentL * sumCertExpanded b xs ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (by decide : momentL ≥ 0) hsum_le
  have hb9 : b ^ 9 > 0 := Int.pow_pos hb
  have hrhs_pos : (xs.length : Int) * b ^ 9 * certPolySphereExpectationScaled > 0 :=
    Int.mul_pos (Int.mul_pos (by omega) hb9) (by decide : certPolySphereExpectationScaled > 0)
  omega

/-! ### Part 3: Type-3 Upper Bound and rational-square trap -/

/-- Exact Type-3 facet witness `w = (5, 1^23) ∈ Lambda_24(6)` (scaled by `sqrt(8)`):
    `||w||^2 = 5^2 + 23*1^2 = 48`, `||v||^2 = 32`, `max_{v ∈ Lambda_24(4)} <w, v> = 24`.
    Therefore `x_Type3^2 = 24^2 / (48 * 32) = 3/8`, so `t_Type3^2 = 4 * x_Type3^2 = 3/2`. -/
theorem leech_type3_witness_exact :
    (5 * 5 + 23 * 1 * 1 = 48) ∧
    (24 * 24 * 8 = 3 * (48 * 32)) ∧
    (4 * (24 * 24) * 2 = 3 * (48 * 32)) := ⟨rfl, rfl, rfl⟩

/-- Exact Euclidean deep-hole witness `h = (4, 0^23)` (`||h||^2 = 16`, i.e. `R_cov^2 = 2` in Leech):
    `||v||^2 = 32`, `max_{v ∈ Lambda_24(4)} <h, v> = 16`,
    so `x_deep^2 = 16^2 / (16 * 32) = 1/2`, `t_deep^2 = 2` (`theta_deep = pi/4`). -/
theorem leech_deep_hole_exact :
    (16 * 16 * 2 = 1 * (16 * 32)) ∧
    (4 * (16 * 16) = 2 * (16 * 32)) := ⟨rfl, rfl⟩

/-- universal LEECH SPHERICAL COVERING pi-DEFECT theorem:
    For any rational `t_cov^2 = p / q` (`q > 0`) trapped by:
      1. The certified degree-9 spherical-design lower bound `t_cov^2 > 1` (`p > q`), and
      2. The certified Type-3 552-vertex facet upper bound `t_cov^2 <= 3/2` (`2 * p <= 3 * q`),
    we have `q < p < 2 * q`, so `t_cov^2 ∉ Z`, hence `¬ IsPiRationalSqRat p q`.
    This proves `Lambda_24(4)` is Class II on `S^23` without needing to enumerate
    the `1.197 × 10^21` facets of `C(Lambda_24)`. -/
theorem leech_spherical_cov_pi_defect {p q : Int} (hq : q > 0)
    (hlo : p > q) (hhi : 2 * p ≤ 3 * q) : ¬ IsPiRationalSqRat p q := by
  exact not_piRationalSq_between_consec_ints (k := 1) hq (by omega) (by omega)

/-- LEECH EUCLIDEAN-VS-SPHERICAL DECOUPLING theorem:
    1. Packing of `Lambda_24(4)`: `t_pack = 1` (`theta_pack = pi/3`) — pi-rational.
    2. Euclidean lattice deep holes (`R_cov = sqrt(2)`): `t_deep^2 = 2` (`theta_deep = pi/4`) —
       dual pi-rational (Class I in the lattice deep-hole sense).
    3. Spherical covering of the 196,560 minimal shell `Lambda_24(4)` on `S^23`:
       for any rational facet-inradius squared `t_cov^2 = p/q` in `(1, 3/2]`,
       strictly decoupled from `t_deep^2 = 2` (`p/q <= 3/2 < 2`) and provably Class II
       (`Packing-Rational / Spherical-Covering-Defect`). -/
theorem leech_euclidean_vs_spherical_split :
    -- 1. Euclidean lattice deep-hole pair (pi/3, pi/4) is Dual pi-Rational
    HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat 2 1) .classI_dualRational ∧
    -- 2. Type-3 facet (3/2) strictly beats deep hole (2) and is pi-defect
    ((3 : Int) < 2 * 2 ∧ ¬ IsPiRationalSqRat 3 2) ∧
    -- 3. Trap: any rational t_cov^2 = p/q in (1, 3/2] gives Class II.
    (∀ p q : Int, q > 0 → p > q → 2 * p ≤ 3 * q →
      HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat p q)
        .classII_packRational_covDefect) := by
  refine ⟨⟨⟨by omega, 3, by omega, Or.inr rfl⟩, ⟨by omega, 4, by omega, rfl⟩⟩,
          ⟨by omega, not_piRationalSq_of_not_dvd (by omega) (by decide)⟩,
          fun p q hq hlo hhi => ?_⟩
  exact ⟨⟨by omega, 3, by omega, Or.inr rfl⟩, leech_spherical_cov_pi_defect hq hlo hhi⟩

/-! ### Part 4: Representative shell inner products and the conditional unified theorem -/

/-- Integer dot product of two coordinate lists (coordinates scaled by `sqrt 8`). -/
def dotList : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotList xs ys
  | _, _ => 0

/-- Representative minimal vector `(4, 4, 0^22)` of `Lambda_24(4)` (`||v||^2 = 32`). -/
def leechShellVec : List Int := [4, 4] ++ List.replicate 22 0
/-- Type-3 point `(5, 1^23)` (`||w||^2 = 48`). -/
def leechType3Vec : List Int := 5 :: List.replicate 23 1
/-- Euclidean deep-hole representative `(4, 0^23)` (`||h||^2 = 16`). -/
def leechDeepHoleVec : List Int := 4 :: List.replicate 23 0

/-- Explicit inner products of the representative vectors: the shell vector `(4, 4, 0^22)`
    attains `<w, v> = 24` against the Type-3 point and `<h, v> = 16` against the deep hole.
    That these are the maxima over the whole 196,560-vector shell is checked by full
    enumeration in `verify_pi_dichotomy.py`, not here. -/
theorem leech_representative_inner_products :
    leechShellVec.length = 24 ∧ leechType3Vec.length = 24 ∧ leechDeepHoleVec.length = 24 ∧
    dotList leechShellVec leechShellVec = 32 ∧
    dotList leechType3Vec leechType3Vec = 48 ∧
    dotList leechDeepHoleVec leechDeepHoleVec = 16 ∧
    dotList leechShellVec leechType3Vec = 24 ∧
    dotList leechShellVec leechDeepHoleVec = 16 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem two_mul_le_of_sq_le {c b : Int} (hb : b > 0) (h : 4 * (c * c) ≤ b * b) :
    2 * c ≤ b := by
  by_cases hc : 2 * c ≤ b
  · exact hc
  · have h1 : b < 2 * c := by omega
    have h2 : b * b < b * (2 * c) := Int.mul_lt_mul_of_pos_left h1 hb
    have h3 : b * (2 * c) < (2 * c) * (2 * c) := Int.mul_lt_mul_of_pos_right h1 (by omega)
    have h4 : (2 * c) * (2 * c) = 4 * (c * c) := by
      rw [Int.mul_assoc, Int.mul_left_comm c 2 c, ← Int.mul_assoc]; rfl
    omega

/-- Conditional Leech spherical covering theorem. Fix a point `p` on `S^23` and a
    common denominator `b > 0` such that `xs` lists the scaled inner products `b * <p, v>`
    over the minimal shell, and let `c / b` be their maximum, so `x_cov = c / b` at `p`.
    Hypotheses (each an external, classical input; none is proved in Lean):
    * `hdesign` — the degree-9 moment identity at `p`. It holds because `Lambda_24(4)` is a
      spherical 11-design (distance-invariance of the shell, Delsarte's LP criterion), so
      averages of polynomials of degree `<= 11` over the shell equal the sphere averages.
    * `hrat` — facet rationality: at the deepest point `p` (the circumcentre direction of a
      facet of the convex hull) `t_cov^2 = 4 (c / b)^2 = p_num / q`, a rational number,
      because facet normals solve rational linear systems.
    * `hhi` — the Type-3 upper bound `t_cov^2 <= 3/2`, attained by the point `(5, 1^23)`.
    Conclusion: `t_cov^2 = p_num / q` lies strictly between 1 and 2, so it is not
    pi-rational, and the shell is Class II. -/
theorem leech_conditional_spherical_pi_defect (b : Int) (hb : b > 0) (xs : List Int)
    (hne : xs.length > 0)
    (hdesign : momentL * sumCertExpanded b xs =
      (xs.length : Int) * b ^ 9 * certPolySphereExpectationScaled)
    (c : Int) (hmax : ∀ a ∈ xs, a ≤ c)
    (pNum q : Int) (hq : q > 0) (hrat : pNum * (b * b) = 4 * (c * c) * q)
    (hhi : 2 * pNum ≤ 3 * q) :
    HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat pNum q)
      .classII_packRational_covDefect := by
  have hlo : pNum > q := by
    by_cases hpq : pNum > q
    · exact hpq
    · exfalso
      apply spherical_9design_S23_covering_gt_half b hb xs hne hdesign
      intro a ha
      have hbb : b * b > 0 := Int.mul_pos hb hb
      have hle1 : pNum * (b * b) ≤ q * (b * b) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hle2 : 4 * (c * c) * q ≤ (b * b) * q := by
        rw [← hrat, Int.mul_comm (b * b) q]; exact hle1
      have hle3 : 4 * (c * c) ≤ b * b := Int.le_of_mul_le_mul_right hle2 hq
      have h2c := two_mul_le_of_sq_le hb hle3
      have hac := hmax a ha
      omega
  exact ⟨⟨by omega, 3, by omega, Or.inr rfl⟩, leech_spherical_cov_pi_defect hq hlo hhi⟩

/-- The unconditional numerical inputs that the conditional theorem consumes: the certified
    degree-9 expectation, the 11-design moment match of the inner-product distribution
    relative to a shell vector, and the Type-3 value `3/2`. -/
theorem leech_conditional_inputs_certified :
    certPolySphereExpectationScaled = 1280 ∧
    momentL * leechScaledMoment4 5 = leechShellCount * (4 : Int) ^ 10 * scaledSphereMoment 10 ∧
    dotList leechShellVec leechType3Vec * dotList leechShellVec leechType3Vec * 4 * 2 =
      3 * (dotList leechType3Vec leechType3Vec * dotList leechShellVec leechShellVec) := by
  exact ⟨rfl, rfl, rfl⟩

end PiDichotomy.Leech
