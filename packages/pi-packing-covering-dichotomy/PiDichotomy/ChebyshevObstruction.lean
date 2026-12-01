-- SPDX-License-Identifier: MIT
/-
PiDichotomy/ChebyshevObstruction.lean
Pure-Init Lean 4.36.0 (permitted axioms: [], [propext], [Quot.sound], [propext, Quot.sound]).

Algebraic obstruction theory for `t = 2 cos(theta)` with `theta / pi` rational:
  1. Homogenised integer Chebyshev polynomials `chebHom n p q = q^n C_n(p/q)`, their
     addition and doubling identities, and the Niven classification for rational
     `t = p/q` and rational squares `t^2 = p/q` (the algebraic, Chebyshev-integrality
     form of Niven's theorem; the passage from `cos(theta)` to `C_n` is classical).
  2. Rational-square trap: `p/q` strictly between consecutive integers
     (`k*q < p < (k+1)*q`) is not pi-rational.
  3. Norm obstructions in `Z[phi]` (degree-2 and degree-4 non-monic cases) and in
     `Z[phi, sqrt 2]` (reciprocal non-unit obstruction used for `V_720`).
  4. Galois-conjugate `|sigma(t)| > 2` escape obstruction in ordered `Z[sqrt 2]`,
     with explicit degree-2 and degree-4 monic witnesses.
-/

namespace PiDichotomy.Chebyshev

/-! ### Part 1: Elementary integer coprimality & power divisibility -/

theorem gcd_nat_mul_right_eq_one {a b c : Nat}
    (hab : Nat.gcd a b = 1) (hac : Nat.gcd a c = 1) :
    Nat.gcd a (b * c) = 1 := by
  have h1 : Nat.Coprime a b := hab
  have h2 : Nat.Coprime a c := hac
  exact h1.mul_right h2

theorem gcd_nat_pow_right_eq_one {a b : Nat} (n : Nat)
    (hab : Nat.gcd a b = 1) : Nat.gcd a (b ^ n) = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    exact gcd_nat_mul_right_eq_one ih hab

theorem nat_dvd_one_of_dvd_pow_coprime {d a n : Nat}
    (hcop : Nat.gcd d a = 1) (hdvd : d ∣ a ^ n) : d = 1 := by
  have h1 : Nat.gcd d (a ^ n) = 1 := gcd_nat_pow_right_eq_one n hcop
  have h2 : d ∣ Nat.gcd d (a ^ n) := Nat.dvd_gcd (Nat.dvd_refl d) hdvd
  rw [h1] at h2
  exact Nat.eq_one_of_dvd_one h2

theorem int_natAbs_pow (x : Int) (n : Nat) : (x ^ n).natAbs = x.natAbs ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, ih]

theorem int_dvd_of_natAbs_dvd {a b : Int} (h : a ∣ b) : a.natAbs ∣ b.natAbs := by
  rcases h with ⟨k, hk⟩
  refine ⟨k.natAbs, ?_⟩
  rw [hk, Int.natAbs_mul]

theorem int_not_dvd_pow_of_coprime {d a : Int} {n : Nat}
    (hd : d > 1) (hcop : Nat.gcd d.natAbs a.natAbs = 1) (hdvd : d ∣ a ^ n) : False := by
  have hna : d.natAbs ∣ a.natAbs ^ n := by
    have := int_dvd_of_natAbs_dvd hdvd
    rwa [int_natAbs_pow] at this
  have h1 : d.natAbs = 1 := nat_dvd_one_of_dvd_pow_coprime hcop hna
  omega

private theorem neg_one_pow_cases (n : Nat) : (-1 : Int) ^ n = 1 ∨ (-1 : Int) ^ n = -1 := by
  induction n with
  | zero => left; rfl
  | succ k ih =>
    rw [Int.pow_succ]
    rcases ih with h | h <;> rw [h]
    · right; rfl
    · left; rfl

private theorem int_pow_sq_mul (q : Int) (n : Nat) : (q ^ n) * (q ^ n) = (q * q) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    have : q ^ k * q * (q ^ k * q) = (q ^ k * q ^ k) * (q * q) := by ac_rfl
    rw [this, ih]

private theorem two_mul_sq_pos {x : Int} (hx : x > 0) : 2 * x * x > 0 := by
  have h1 : x * x > 0 := Int.mul_pos hx hx
  have h2 : 2 * x * x = 2 * (x * x) := Int.mul_assoc 2 x x
  omega

/-! ### Part 2: Homogenized Chebyshev polynomials `chebHom n p q = q^n C_n(p/q)` -/

def chebHom : Nat → Int → Int → Int
  | 0, _, _ => 2
  | 1, p, _ => p
  | n + 2, p, q => p * chebHom (n + 1) p q - q * q * chebHom n p q

theorem chebHom_zero (p q : Int) : chebHom 0 p q = 2 := rfl
theorem chebHom_one (p q : Int) : chebHom 1 p q = p := rfl
theorem chebHom_two (p q : Int) : chebHom 2 p q = p * p - 2 * (q * q) := by
  change p * p - q * q * 2 = p * p - 2 * (q * q)
  have : q * q * 2 = 2 * (q * q) := Int.mul_comm _ _
  omega

theorem chebHom_recur (n : Nat) (p q : Int) :
    chebHom (n + 2) p q = p * chebHom (n + 1) p q - q * q * chebHom n p q := rfl

theorem chebHom_scale (n : Nat) (g p q : Int) :
    chebHom n (g * p) (g * q) = g ^ n * chebHom n p q := by
  match n with
  | 0 => simp [chebHom]
  | 1 => simp [chebHom, Int.pow_one]
  | k + 2 =>
    have ih1 := chebHom_scale (k + 1) g p q
    have ih0 := chebHom_scale k g p q
    simp only [chebHom, ih1, ih0]
    have hp2 : g ^ (k + 2) = g * g ^ (k + 1) := by rw [Int.pow_succ]; ac_rfl
    have hp2' : g ^ (k + 2) = g * g * g ^ k := by rw [hp2, Int.pow_succ]; ac_rfl
    rw [Int.mul_sub]
    have t1 : g * p * (g ^ (k + 1) * chebHom (k + 1) p q) =
              g ^ (k + 2) * (p * chebHom (k + 1) p q) := by rw [hp2]; ac_rfl
    have t2 : g * q * (g * q) * (g ^ k * chebHom k p q) =
              g ^ (k + 2) * (q * q * chebHom k p q) := by rw [hp2']; ac_rfl
    rw [t1, t2]

theorem chebHom_neg_q (n : Nat) (p q : Int) : chebHom n p (-q) = chebHom n p q := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | m + 2 =>
    have a1 := chebHom_neg_q (m + 1) p q
    have a0 := chebHom_neg_q m p q
    simp only [chebHom, a1, a0]
    have hqq : (-q) * (-q) = q * q := Int.neg_mul_neg q q
    rw [hqq]

theorem chebHom_neg (n : Nat) (p q : Int) :
    chebHom n (-p) q = (-1) ^ n * chebHom n p q := by
  have h := chebHom_scale n (-1) p q
  have h1 : (-1 : Int) * p = -p := by omega
  have h3 : (-1 : Int) * q = -q := by omega
  rw [h1, h3, chebHom_neg_q] at h
  exact h

/-- Fundamental Chebyshev product-to-sum identity in homogenized form:
    `C_{a+k} * C_k = C_{a+2k} + q^{2k} * C_a`. -/
theorem chebHom_mul_add (k : Nat) (p q : Int) :
    ∀ a : Nat, chebHom (a + k) p q * chebHom k p q =
      chebHom (a + 2 * k) p q + (q * q) ^ k * chebHom a p q := by
  match k with
  | 0 =>
    intro a
    simp only [Nat.add_zero, Nat.mul_zero, Int.pow_zero, Int.one_mul, chebHom]
    omega
  | 1 =>
    intro a
    simp only [Int.pow_one, chebHom]
    have hc : chebHom (a + 1) p q * p = p * chebHom (a + 1) p q := Int.mul_comm _ _
    omega
  | m + 2 =>
    intro a
    have ihm1 := chebHom_mul_add (m + 1) p q
    have ihm0 := chebHom_mul_add m p q
    have b1 := ihm1 (a + 2)
    have b2 := ihm1 a
    have b3 := ihm0 (a + 2)
    have hrec_k : chebHom (m + 2) p q = p * chebHom (m + 1) p q - q * q * chebHom m p q := rfl
    have hrec_a : p * chebHom (a + m + 2) p q =
        chebHom (a + m + 3) p q + q * q * chebHom (a + m + 1) p q := by
      have hr := chebHom_recur (a + m + 1) p q
      have e1 : a + m + 1 + 2 = a + m + 3 := by omega
      have e2 : a + m + 1 + 1 = a + m + 2 := by omega
      rw [e1, e2] at hr; omega
    have hpow1 : (q * q) ^ (m + 1) = q * q * (q * q) ^ m := by rw [Int.pow_succ]; ac_rfl
    have hpow2 : (q * q) ^ (m + 2) = q * q * (q * q) ^ (m + 1) := by rw [Int.pow_succ]; ac_rfl
    have e1 : a + (m + 2) = a + m + 2 := by omega
    have e2 : a + 2 + (m + 1) = a + m + 3 := by omega
    have e3 : a + 2 + 2 * (m + 1) = a + 2 * (m + 2) := by omega
    have e4 : a + (m + 1) = a + m + 1 := by omega
    have e5 : a + 2 + m = a + m + 2 := by omega
    have e6 : a + 2 + 2 * m = a + 2 * (m + 1) := by omega
    rw [e2, e3] at b1
    rw [e4] at b2
    rw [e5, e6] at b3
    rw [e1, hrec_k, Int.mul_sub]
    have tA : chebHom (a + m + 2) p q * (p * chebHom (m + 1) p q) =
              (p * chebHom (a + m + 2) p q) * chebHom (m + 1) p q := by ac_rfl
    rw [tA, hrec_a, Int.add_mul, b1]
    have tB : q * q * chebHom (a + m + 1) p q * chebHom (m + 1) p q =
              q * q * (chebHom (a + m + 1) p q * chebHom (m + 1) p q) := by ac_rfl
    have tC : chebHom (a + m + 2) p q * (q * q * chebHom m p q) =
              q * q * (chebHom (a + m + 2) p q * chebHom m p q) := by ac_rfl
    rw [tB, b2, tC, b3, hpow2, Int.mul_add, Int.mul_add]
    have tD : q * q * ((q * q) ^ m * chebHom (a + 2) p q) =
              (q * q) ^ (m + 1) * chebHom (a + 2) p q := by rw [hpow1]; ac_rfl
    have tE : q * q * ((q * q) ^ (m + 1) * chebHom a p q) =
              q * q * (q * q) ^ (m + 1) * chebHom a p q := by ac_rfl
    rw [tD, tE]
    omega

/-- Exact Chebyshev doubling identity: `C_{2n}(p/q) = C_n(p/q)^2 - 2`. -/
theorem chebHom_double (n : Nat) (p q : Int) :
    chebHom (2 * n) p q = chebHom n p q * chebHom n p q - 2 * (q * q) ^ n := by
  have h := chebHom_mul_add n p q 0
  simp only [Nat.zero_add, chebHom] at h
  have hc : (q * q) ^ n * 2 = 2 * (q * q) ^ n := Int.mul_comm _ _
  omega

/-- Exact even-index reduction: `C_{2n}(p/q) = C_n((p^2 - 2q^2) / q^2)`. -/
theorem chebHom_even_eq (n : Nat) (p q : Int) :
    chebHom (2 * n) p q = chebHom n (p * p - 2 * (q * q)) (q * q) := by
  match n with
  | 0 => rfl
  | 1 => simp only [Nat.mul_one, chebHom_two, chebHom_one]
  | k + 2 =>
    have ih1 := chebHom_even_eq (k + 1) p q
    have ih0 := chebHom_even_eq k p q
    have hadd := chebHom_mul_add 2 p q (2 * k)
    have h2 : chebHom 2 p q = p * p - 2 * (q * q) := chebHom_two p q
    have e1 : 2 * k + 2 = 2 * (k + 1) := by omega
    have e2 : 2 * k + 2 * 2 = 2 * (k + 2) := by omega
    have e3 : (q * q) ^ 2 = (q * q) * (q * q) := by
      rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [e1, e2, h2, e3] at hadd
    have hc : chebHom (2 * (k + 1)) p q * (p * p - 2 * (q * q)) =
              (p * p - 2 * (q * q)) * chebHom (2 * (k + 1)) p q := Int.mul_comm _ _
    simp only [chebHom, ← ih1, ← ih0]
    omega

/-- Homogenized congruence: `q ∣ (chebHom n p q - p^n)` for all `n ≥ 1`. -/
theorem chebHom_sub_pow_dvd (n : Nat) (hn : n ≥ 1) (p q : Int) :
    q ∣ (chebHom n p q - p ^ n) := by
  match n with
  | 0 => omega
  | 1 =>
    refine ⟨0, ?_⟩
    simp [chebHom, Int.pow_one]
  | 2 =>
    refine ⟨-2 * q, ?_⟩
    simp only [chebHom_two]
    have hp : p ^ 2 = p * p := by rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [hp]
    have hmul : q * (-2 * q) = -(2 * (q * q)) := by
      have : q * ((-2 : Int) * q) = (-2 : Int) * (q * q) := by ac_rfl
      rw [this]; omega
    omega
  | k + 3 =>
    have ih := chebHom_sub_pow_dvd (k + 2) (by omega) p q
    rcases ih with ⟨r, hr⟩
    refine ⟨p * r - q * chebHom (k + 1) p q, ?_⟩
    have hrec : chebHom (k + 3) p q =
        p * chebHom (k + 2) p q - q * q * chebHom (k + 1) p q := rfl
    have hp : p ^ (k + 3) = p * p ^ (k + 2) := by rw [Int.pow_succ]; ac_rfl
    rw [hrec, hp]
    have step : p * chebHom (k + 2) p q - p * p ^ (k + 2) = q * (p * r) := by
      rw [← Int.mul_sub, hr]; ac_rfl
    have step2 : q * (p * r - q * chebHom (k + 1) p q) =
        q * (p * r) - q * q * chebHom (k + 1) p q := by
      rw [Int.mul_sub]; congr 1; ac_rfl
    rw [step2, ← step]
    omega

/-! ### Part 3: Escape outside `[-2, 2]` and complete Niven classification -/

theorem chebHom_escape_pos (p q : Int) (hq : q > 0) (hp : p > 2 * q) :
    ∀ n : Nat, chebHom (n + 1) p q > q * chebHom n p q ∧ chebHom n p q ≥ 2 * q ^ n := by
  intro n
  induction n with
  | zero =>
    simp only [chebHom, Int.pow_zero, Int.mul_one]
    constructor <;> omega
  | succ k ih =>
    rcases ih with ⟨hgt, hge⟩
    have hge1 : chebHom (k + 1) p q ≥ 2 * q ^ (k + 1) := by
      have h1 : q * chebHom k p q ≥ q * (2 * q ^ k) := Int.mul_le_mul_of_nonneg_left hge (by omega)
      have h2 : q * (2 * q ^ k) = 2 * q ^ (k + 1) := by rw [Int.pow_succ]; ac_rfl
      omega
    have hpos1 : chebHom (k + 1) p q > 0 := by
      have hqp : q ^ (k + 1) > 0 := Int.pow_pos hq
      omega
    constructor
    · have hrec : chebHom (k + 2) p q = p * chebHom (k + 1) p q - q * q * chebHom k p q := rfl
      have ht1 : (p - 2 * q) * chebHom (k + 1) p q > 0 := Int.mul_pos (by omega) hpos1
      have ht2 : q * (chebHom (k + 1) p q - q * chebHom k p q) > 0 := Int.mul_pos hq (by omega)
      have hexp : p * chebHom (k + 1) p q - q * q * chebHom k p q - q * chebHom (k + 1) p q =
          (p - 2 * q) * chebHom (k + 1) p q + q * (chebHom (k + 1) p q - q * chebHom k p q) := by
        rw [Int.sub_mul, Int.mul_sub, ← Int.mul_assoc]
        have h2q : 2 * q * chebHom (k + 1) p q = q * chebHom (k + 1) p q + q * chebHom (k + 1) p q := by
          rw [Int.mul_assoc]; omega
        omega
      rw [hrec]; omega
    · exact hge1

theorem chebHom_gt_two_pow {n : Nat} (hn : n ≥ 1) {p q : Int} (hq : q > 0) (hp : p > 2 * q) :
    chebHom n p q > 2 * q ^ n := by
  match n with
  | 0 => omega
  | k + 1 =>
    have ⟨hgt, hge⟩ := chebHom_escape_pos p q hq hp k
    have h1 : q * chebHom k p q ≥ q * (2 * q ^ k) := Int.mul_le_mul_of_nonneg_left hge (by omega)
    have h2 : q * (2 * q ^ k) = 2 * q ^ (k + 1) := by rw [Int.pow_succ]; ac_rfl
    omega

/-- Exact algebraic predicate for a rational `t = 2 cos(theta) = p/q` to have `theta / pi in Q`. -/
def IsPiRationalRat (p q : Int) : Prop :=
  q > 0 ∧ ∃ n : Nat, n ≥ 1 ∧ (chebHom n p q = 2 * q ^ n ∨ chebHom n p q = -(2 * q ^ n))

/-- Exact algebraic predicate for a rational square `t^2 = 4 cos^2(theta) = p/q` to have `theta / pi in Q`. -/
def IsPiRationalSqRat (p q : Int) : Prop :=
  q > 0 ∧ ∃ n : Nat, n ≥ 1 ∧ chebHom n (p - 2 * q) q = 2 * q ^ n

theorem isPiRationalRat_implies_sq {p q : Int} (h : IsPiRationalRat p q) :
    IsPiRationalSqRat (p * p) (q * q) := by
  rcases h with ⟨hq, n, hn, hcheb⟩
  refine ⟨Int.mul_pos hq hq, n, hn, ?_⟩
  rw [← chebHom_even_eq n p q, chebHom_double n p q]
  have hsq : (q ^ n) * (q ^ n) = (q * q) ^ n := int_pow_sq_mul q n
  have h4 : 2 * q ^ n * (2 * q ^ n) = 4 * (q * q) ^ n := by
    have : 2 * q ^ n * (2 * q ^ n) = (2 * 2) * (q ^ n * q ^ n) := by ac_rfl
    rw [this, hsq]; omega
  rcases hcheb with hpos | hneg
  · rw [hpos, h4]; omega
  · rw [hneg, Int.neg_mul_neg, h4]; omega

/-- Monicity obstruction for rational `t = p/q`: any coprime `p/q` with `q > 1` is a pi-defect. -/
theorem not_piRationalRat_of_denom_gt_one {p q : Int}
    (hq : q > 1) (hcop : Nat.gcd q.natAbs p.natAbs = 1) : ¬ IsPiRationalRat p q := by
  intro ⟨_, n, hn, hcheb⟩
  have hmod := chebHom_sub_pow_dvd n hn p q
  have hqn : q ∣ q ^ n := by
    match n with
    | 0 => omega
    | k + 1 => exact ⟨q ^ k, by rw [Int.pow_succ]; ac_rfl⟩
  have hcheb_dvd : q ∣ chebHom n p q := by
    rcases hcheb with hpos | hneg
    · rw [hpos]; exact Int.dvd_mul_of_dvd_right hqn
    · rw [hneg]; exact Int.dvd_neg.mpr (Int.dvd_mul_of_dvd_right hqn)
  have hpn : q ∣ p ^ n := by
    have hsub := Int.dvd_sub hcheb_dvd hmod
    have heq : chebHom n p q - (chebHom n p q - p ^ n) = p ^ n := by omega
    rwa [heq] at hsub
  exact int_not_dvd_pow_of_coprime hq hcop hpn

/-- Complete Degree-1 Niven Theorem over Q (pure-Init, zero real analysis). -/
theorem niven_rat_iff {p q : Int} (hq : q > 0) (hcop : Nat.gcd q.natAbs p.natAbs = 1) :
    IsPiRationalRat p q ↔ (q = 1 ∧ (p = -2 ∨ p = -1 ∨ p = 0 ∨ p = 1 ∨ p = 2)) := by
  constructor
  · intro h
    have hq1 : q = 1 := by
      by_cases hgt : q > 1
      · exact False.elim (not_piRationalRat_of_denom_gt_one hgt hcop h)
      · omega
    refine ⟨hq1, ?_⟩
    rcases h with ⟨_, n, hn, hcheb⟩
    rw [hq1] at hcheb
    have h1n : (1 : Int) ^ n = 1 := Int.one_pow
    rw [h1n] at hcheb
    by_cases hgt2 : p > 2
    · have hlt := chebHom_gt_two_pow hn (by omega : (1 : Int) > 0) (by omega : p > 2 * 1)
      rw [h1n] at hlt; omega
    · by_cases hlt2 : p < -2
      · have hgt_neg := chebHom_gt_two_pow hn (by omega : (1 : Int) > 0) (by omega : -p > 2 * 1)
        rw [h1n] at hgt_neg
        have hneg := chebHom_neg n p 1
        rcases neg_one_pow_cases n with hs | hs
        · rw [hs, Int.one_mul] at hneg; omega
        · rw [hs] at hneg; omega
      · omega
  · rintro ⟨hq1, hp⟩
    rw [hq1]
    refine ⟨by omega, ?_⟩
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by omega, Or.inr rfl⟩
    · exact ⟨3, by omega, Or.inl rfl⟩
    · exact ⟨2, by omega, Or.inr rfl⟩
    · exact ⟨3, by omega, Or.inr rfl⟩
    · exact ⟨1, by omega, Or.inl rfl⟩

/-- Complete Degree-2 Pure-Square-Root Niven Theorem: `t^2 = p/q` is pi-rational iff
    (in lowest terms) `q = 1` and `p ∈ {0, 1, 2, 3, 4}`. -/
theorem niven_sq_rat_iff {p q : Int} (hq : q > 0) (hcop : Nat.gcd q.natAbs p.natAbs = 1) :
    IsPiRationalSqRat p q ↔ (q = 1 ∧ (p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4)) := by
  have hcop2 : Nat.gcd q.natAbs (p - 2 * q).natAbs = 1 := by
    have hd : ∀ d : Nat, d ∣ q.natAbs → d ∣ (p - 2 * q).natAbs → d ∣ p.natAbs := by
      intro d hdq hdpq
      have h1 : (d : Int) ∣ q := Int.ofNat_dvd_left.mpr hdq
      have h2 : (d : Int) ∣ (p - 2 * q) := Int.ofNat_dvd_left.mpr hdpq
      have h2q : (d : Int) ∣ 2 * q := Int.dvd_mul_of_dvd_right h1
      have h3 : (d : Int) ∣ p := by
        have hsum := Int.dvd_add h2 h2q
        have heq : p - 2 * q + 2 * q = p := by omega
        rwa [heq] at hsum
      exact Int.ofNat_dvd_left.mp h3
    have hd1 : Nat.gcd q.natAbs (p - 2 * q).natAbs ∣ q.natAbs := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd q.natAbs (p - 2 * q).natAbs ∣ (p - 2 * q).natAbs := Nat.gcd_dvd_right _ _
    have hd4 : Nat.gcd q.natAbs (p - 2 * q).natAbs ∣ Nat.gcd q.natAbs p.natAbs :=
      Nat.dvd_gcd hd1 (hd _ hd1 hd2)
    rw [hcop] at hd4
    exact Nat.eq_one_of_dvd_one hd4
  constructor
  · intro ⟨_, n, hn, hcheb⟩
    have hrat : IsPiRationalRat (p - 2 * q) q := ⟨hq, n, hn, Or.inl hcheb⟩
    have ⟨hq1, hp2⟩ := (niven_rat_iff hq hcop2).mp hrat
    refine ⟨hq1, ?_⟩
    rw [hq1] at hp2; omega
  · rintro ⟨hq1, hp⟩
    rw [hq1]
    refine ⟨by omega, ?_⟩
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨6, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩

/-- Helper reducing an unreduced fraction `(p, q)` (`q > 0`) to coprime `(p', q')` with `g > 0`. -/
private theorem reduce_fraction (p q : Int) (hq : q > 0) :
    ∃ g : Nat, ∃ p' q' : Int, g > 0 ∧ q' > 0 ∧
      q = (g : Int) * q' ∧ p = (g : Int) * p' ∧ Nat.gcd q'.natAbs p'.natAbs = 1 := by
  let g := Nat.gcd q.natAbs p.natAbs
  have hgpos : g > 0 := Nat.gcd_pos_of_pos_left p.natAbs (by omega)
  have hgq : (g : Int) ∣ q := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hgp : (g : Int) ∣ p := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  rcases hgq with ⟨q', hq'⟩
  rcases hgp with ⟨p', hp'⟩
  have hq'_pos : q' > 0 := by
    by_cases hle : q' ≤ 0
    · have : (g : Int) * q' ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hle
      omega
    · omega
  have hcop' : Nat.gcd q'.natAbs p'.natAbs = 1 := by
    have h1 : q.natAbs = g * q'.natAbs := by
      have := congrArg Int.natAbs hq'
      simpa [Int.natAbs_mul] using this
    have h2 : p.natAbs = g * p'.natAbs := by
      have := congrArg Int.natAbs hp'
      simpa [Int.natAbs_mul] using this
    have h3 : g = Nat.gcd (g * q'.natAbs) (g * p'.natAbs) := by
      change Nat.gcd q.natAbs p.natAbs = Nat.gcd (g * q'.natAbs) (g * p'.natAbs)
      rw [h1, h2]
    rw [Nat.gcd_mul_left] at h3
    have h4 : g * 1 = g * Nat.gcd q'.natAbs p'.natAbs := by omega
    exact (Nat.eq_of_mul_eq_mul_left hgpos h4).symm
  exact ⟨g, p', q', hgpos, hq'_pos, hq', hp', hcop'⟩

/-- Non-integer square obstruction without assuming coprimality:
    if `q > 0` and `¬ (q ∣ p)`, then `IsPiRationalSqRat p q` is FALSE. -/
theorem not_piRationalSq_of_not_dvd {p q : Int} (hq : q > 0) (hndvd : ¬ (q ∣ p)) :
    ¬ IsPiRationalSqRat p q := by
  intro ⟨_, n, hn, hcheb⟩
  rcases reduce_fraction p q hq with ⟨g, p', q', hgpos, hq'_pos, hq', hp', hcop'⟩
  have hq'_gt1 : q' > 1 := by
    by_cases h1 : q' = 1
    · exfalso; apply hndvd; refine ⟨p', ?_⟩; rw [hq', h1, Int.mul_one, hp']
    · omega
  have hsub_eq : p - 2 * q = (g : Int) * (p' - 2 * q') := by
    rw [hp', hq', Int.mul_sub]
    have : 2 * ((g : Int) * q') = (g : Int) * (2 * q') := by ac_rfl
    omega
  rw [hsub_eq, hq', chebHom_scale] at hcheb
  have hpow_mul : ((g : Int) * q') ^ n = (g : Int) ^ n * q' ^ n := Int.mul_pow
  have hgn_pos : (g : Int) ^ n > 0 := Int.pow_pos (by omega)
  rw [hpow_mul] at hcheb
  have hcomm : 2 * ((g : Int) ^ n * q' ^ n) = (g : Int) ^ n * (2 * q' ^ n) := by ac_rfl
  rw [hcomm] at hcheb
  have hreduced : chebHom n (p' - 2 * q') q' = 2 * q' ^ n :=
    Int.eq_of_mul_eq_mul_left (by omega) hcheb
  have ⟨hq'1, _⟩ := (niven_sq_rat_iff hq'_pos hcop').mp ⟨hq'_pos, n, hn, hreduced⟩
  omega

/-- Rational-square trap (for Leech minimal shell `Lambda_24(4)`):
    if `k * q < p < (k + 1) * q` (no coprimality needed), then `¬ IsPiRationalSqRat p q`. -/
theorem not_piRationalSq_between_consec_ints {k p q : Int}
    (hq : q > 0) (hlo : k * q < p) (hhi : p < (k + 1) * q) :
    ¬ IsPiRationalSqRat p q := by
  apply not_piRationalSq_of_not_dvd hq
  rintro ⟨m, hm⟩
  by_cases hle : m ≤ k
  · have : m * q ≤ k * q := Int.mul_le_mul_of_nonneg_right hle (by omega)
    rw [Int.mul_comm] at hm; omega
  · have : m * q ≥ (k + 1) * q := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.mul_comm] at hm; omega

/-- Non-integer rational obstruction without coprimality (`q > 0`, `¬ (q ∣ p)`). -/
theorem not_piRationalRat_of_not_dvd {p q : Int} (hq : q > 0) (hndvd : ¬ (q ∣ p)) :
    ¬ IsPiRationalRat p q := by
  intro ⟨_, n, hn, hcheb⟩
  rcases reduce_fraction p q hq with ⟨g, p', q', hgpos, hq'_pos, hq', hp', hcop'⟩
  have hq'_gt1 : q' > 1 := by
    by_cases h1 : q' = 1
    · exfalso; apply hndvd; refine ⟨p', ?_⟩; rw [hq', h1, Int.mul_one, hp']
    · omega
  rw [hp', hq', chebHom_scale] at hcheb
  have hpow_mul : ((g : Int) * q') ^ n = (g : Int) ^ n * q' ^ n := Int.mul_pow
  have hgn_pos : (g : Int) ^ n > 0 := Int.pow_pos (by omega)
  have hred : IsPiRationalRat p' q' := by
    refine ⟨hq'_pos, n, hn, ?_⟩
    rcases hcheb with hpos | hneg
    · left
      rw [hpow_mul] at hpos
      have hc : 2 * ((g : Int) ^ n * q' ^ n) = (g : Int) ^ n * (2 * q' ^ n) := by ac_rfl
      rw [hc] at hpos
      exact Int.eq_of_mul_eq_mul_left (by omega) hpos
    · right
      rw [hpow_mul] at hneg
      have hc : -(2 * ((g : Int) ^ n * q' ^ n)) = (g : Int) ^ n * (-(2 * q' ^ n)) := by
        rw [Int.mul_neg]; congr 1; ac_rfl
      rw [hc] at hneg
      exact Int.eq_of_mul_eq_mul_left (by omega) hneg
  exact not_piRationalRat_of_denom_gt_one hq'_gt1 hcop' hred

/-! ### Part 4: Exact Ring `Z[phi]` and Degree-2 / Degree-4 Non-Monic Norm Obstruction -/

structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one : ZPhi := ⟨1, 0⟩
def phi : ZPhi := ⟨0, 1⟩
def ofInt (m : Int) : ZPhi := ⟨m, 0⟩
def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.a, -x.b⟩
def mul (x y : ZPhi) : ZPhi := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def conj (x : ZPhi) : ZPhi := ⟨x.a + x.b, -x.b⟩
def norm (x : ZPhi) : Int := x.a * x.a + x.a * x.b - x.b * x.b

instance : Add ZPhi := ⟨add⟩
instance : Sub ZPhi := ⟨sub⟩
instance : Neg ZPhi := ⟨neg⟩
instance : Mul ZPhi := ⟨mul⟩
instance : OfNat ZPhi n := ⟨ofInt n⟩

def pow : ZPhi → Nat → ZPhi
  | _, 0 => one
  | x, n + 1 => mul (pow x n) x

instance : HPow ZPhi Nat ZPhi := ⟨pow⟩

@[simp] theorem add_a (x y : ZPhi) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : ZPhi) : (x + y).b = x.b + y.b := rfl
@[simp] theorem sub_a (x y : ZPhi) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : ZPhi) : (x - y).b = x.b - y.b := rfl
@[simp] theorem neg_a (x : ZPhi) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : ZPhi) : (-x).b = -x.b := rfl
@[simp] theorem mul_a (x y : ZPhi) : (x * y).a = x.a * y.a + x.b * y.b := rfl
@[simp] theorem mul_b (x y : ZPhi) : (x * y).b = x.a * y.b + x.b * y.a + x.b * y.b := rfl
@[simp] theorem ofInt_a (m : Int) : (ofInt m).a = m := rfl
@[simp] theorem ofInt_b (m : Int) : (ofInt m).b = 0 := rfl
@[simp] theorem zero_a : zero.a = 0 := rfl
@[simp] theorem zero_b : zero.b = 0 := rfl
@[simp] theorem one_a : one.a = 1 := rfl
@[simp] theorem one_b : one.b = 0 := rfl

theorem ext {x y : ZPhi} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only [ZPhi.mk.injEq]; exact ⟨ha, hb⟩

theorem add_comm (x y : ZPhi) : x + y = y + x := by apply ext <;> simp <;> omega
theorem add_assoc (x y z : ZPhi) : (x + y) + z = x + (y + z) := by apply ext <;> simp <;> omega

theorem mul_comm (x y : ZPhi) : x * y = y * x := by
  apply ext <;> simp
  · rw [Int.mul_comm x.a y.a, Int.mul_comm x.b y.b]
  · rw [Int.mul_comm x.a y.b, Int.mul_comm x.b y.a, Int.mul_comm x.b y.b]; omega

theorem mul_assoc (x y z : ZPhi) : (x * y) * z = x * (y * z) := by
  apply ext <;> simp only [mul_a, mul_b, Int.add_mul, Int.mul_add, Int.mul_assoc] <;> omega

theorem mul_add (x y z : ZPhi) : x * (y + z) = x * y + x * z := by
  apply ext <;> simp only [mul_a, mul_b, add_a, add_b, Int.mul_add] <;> omega

theorem mul_sub (x y z : ZPhi) : x * (y - z) = x * y - x * z := by
  apply ext <;> simp only [mul_a, mul_b, sub_a, sub_b, Int.mul_sub] <;> omega

theorem add_mul (x y z : ZPhi) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem sub_mul (x y z : ZPhi) : (x - y) * z = x * z - y * z := by
  rw [mul_comm, mul_sub, mul_comm z x, mul_comm z y]

theorem one_mul (x : ZPhi) : one * x = x := by apply ext <;> simp
theorem mul_one (x : ZPhi) : x * one = x := by rw [mul_comm, one_mul]
theorem ofInt_mul (m n : Int) : ofInt (m * n) = ofInt m * ofInt n := by apply ext <;> simp
theorem phi_sq : phi * phi = phi + one := rfl
theorem norm_ofInt (m : Int) : (ofInt m).norm = m * m := by simp [norm]

theorem norm_mul (x y : ZPhi) : (x * y).norm = x.norm * y.norm := by
  cases x with | mk a b =>
  cases y with | mk c d =>
  simp only [norm, mul_a, mul_b]
  have expand_lhs :
      (a * c + b * d) * (a * c + b * d) +
      (a * c + b * d) * (a * d + b * c + b * d) -
      (a * d + b * c + b * d) * (a * d + b * c + b * d) =
      a * a * c * c + a * a * c * d - a * a * d * d +
      a * b * c * c + a * b * c * d - a * b * d * d -
      b * b * c * c - b * b * c * d + b * b * d * d := by
    simp only [Int.add_mul, Int.mul_add]
    have h1 : a * c * (b * d) = a * b * c * d := by ac_rfl
    have h2 : b * d * (a * c) = a * b * c * d := by ac_rfl
    have h3 : a * c * (a * c) = a * a * c * c := by ac_rfl
    have h4 : b * d * (b * d) = b * b * d * d := by ac_rfl
    have h5 : a * c * (a * d) = a * a * c * d := by ac_rfl
    have h6 : a * c * (b * c) = a * b * c * c := by ac_rfl
    have h7 : b * d * (a * d) = a * b * d * d := by ac_rfl
    have h8 : b * d * (b * c) = b * b * c * d := by ac_rfl
    have h9 : a * d * (a * d) = a * a * d * d := by ac_rfl
    have h10 : a * d * (b * c) = a * b * c * d := by ac_rfl
    have h11 : a * d * (b * d) = a * b * d * d := by ac_rfl
    have h12 : b * c * (a * d) = a * b * c * d := by ac_rfl
    have h13 : b * c * (b * c) = b * b * c * c := by ac_rfl
    have h14 : b * c * (b * d) = b * b * c * d := by ac_rfl
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
    omega
  have expand_rhs :
      (a * a + a * b - b * b) * (c * c + c * d - d * d) =
      a * a * c * c + a * a * c * d - a * a * d * d +
      a * b * c * c + a * b * c * d - a * b * d * d -
      b * b * c * c - b * b * c * d + b * b * d * d := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    omega
  rw [expand_lhs, expand_rhs]

theorem norm_pow (x : ZPhi) (n : Nat) : (x ^ n).norm = x.norm ^ n := by
  induction n with
  | zero =>
    rw [Int.pow_zero]
    rfl
  | succ k ih =>
    rw [Int.pow_succ]
    change (x ^ k * x).norm = x.norm ^ k * x.norm
    rw [norm_mul, ih]

/-- Homogenized Chebyshev polynomial over `Z[phi]`: represents `q^n C_n(alpha / q)`. -/
def chebZPhi : Nat → ZPhi → Int → ZPhi
  | 0, _, _ => ofInt 2
  | 1, α, _ => α
  | n + 2, α, q => α * chebZPhi (n + 1) α q - ofInt (q * q) * chebZPhi n α q

def IsPiRationalZPhi (α : ZPhi) (q : Int) : Prop :=
  q > 0 ∧ ∃ n : Nat, n ≥ 1 ∧
    (chebZPhi n α q = ofInt (2 * q ^ n) ∨ chebZPhi n α q = ofInt (-(2 * q ^ n)))

def IsPiRationalSqZPhi (α : ZPhi) (q : Int) : Prop :=
  q > 0 ∧ ∃ n : Nat, n ≥ 1 ∧
    chebZPhi n (α - ofInt (2 * q)) q = ofInt (2 * q ^ n)

private theorem chebZPhi_sub_pow_dvd_aux (m : Nat) (α : ZPhi) (q : Int) :
    ∃ r : ZPhi, chebZPhi (m + 1) α q - α ^ (m + 1) = ofInt q * r := by
  induction m with
  | zero =>
    refine ⟨zero, ?_⟩
    change α - one * α = ofInt q * zero
    rw [one_mul]; apply ext <;> simp
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨ofInt (-2 * q), ?_⟩
      change (α * α - ofInt (q * q) * ofInt 2) - (one * α) * α = ofInt q * ofInt (-2 * q)
      rw [one_mul]
      apply ext <;> simp
      have h1 : -(q * q * 2) = q * (-2 * q) := by
        have : q * ((-2 : Int) * q) = (-2 : Int) * (q * q) := by ac_rfl
        rw [this]; omega
      omega
    | succ j =>
      rcases ih with ⟨r, hr⟩
      refine ⟨α * r - ofInt q * chebZPhi (j + 1) α q, ?_⟩
      have hrec : chebZPhi (j + 3) α q = α * chebZPhi (j + 2) α q - ofInt (q * q) * chebZPhi (j + 1) α q := rfl
      have hp : α ^ (j + 3) = α * α ^ (j + 2) := by
        change (α ^ (j + 2)) * α = α * (α ^ (j + 2)); exact mul_comm _ _
      rw [hrec, hp, mul_sub]
      have h1 : α * chebZPhi (j + 2) α q - α * α ^ (j + 2) = ofInt q * (α * r) := by
        rw [← mul_sub, hr, ← mul_assoc, mul_comm α (ofInt q), mul_assoc]
      have h2 : ofInt (q * q) * chebZPhi (j + 1) α q = ofInt q * (ofInt q * chebZPhi (j + 1) α q) := by
        rw [ofInt_mul, mul_assoc]
      rw [h2, ← h1]
      apply ext <;> simp <;> omega

theorem chebZPhi_sub_pow_dvd (n : Nat) (hn : n ≥ 1) (α : ZPhi) (q : Int) :
    ∃ r : ZPhi, chebZPhi n α q - α ^ n = ofInt q * r := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ m => exact chebZPhi_sub_pow_dvd_aux m α q

/-- General Norm Obstruction in `Z[phi]` (handles degree-2 non-monic `t = α/q`). -/
theorem not_piRationalZPhi_of_norm_coprime {α : ZPhi} {q d : Int}
    (hd : d > 1) (hdq : d ∣ q) (hcop : Nat.gcd d.natAbs α.norm.natAbs = 1) :
    ¬ IsPiRationalZPhi α q := by
  intro ⟨_, n, hn, hcheb⟩
  have ⟨r, hr⟩ := chebZPhi_sub_pow_dvd n hn α q
  have hqn : ∃ m : Int, q ^ n = q * m := by
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
    | succ k => exact ⟨q ^ k, by rw [Int.pow_succ]; ac_rfl⟩
  rcases hqn with ⟨m, hm⟩
  have hcheb_mul : ∃ s : ZPhi, chebZPhi n α q = ofInt q * s := by
    rcases hcheb with hpos | hneg
    · refine ⟨ofInt (2 * m), ?_⟩
      rw [hpos, hm, ← ofInt_mul]; congr 1; ac_rfl
    · refine ⟨ofInt (-(2 * m)), ?_⟩
      rw [hneg, hm, ← ofInt_mul]; congr 1
      have : q * -(2 * m) = -(2 * (q * m)) := by rw [Int.mul_neg]; congr 1; ac_rfl
      exact this.symm
  rcases hcheb_mul with ⟨s, hs⟩
  have hdiv : α ^ n = ofInt q * (s - r) := by
    rw [mul_sub, ← hs, ← hr]
    apply ext <;> simp <;> omega
  have hnorm : α.norm ^ n = q * q * (s - r).norm := by
    rw [← norm_pow, hdiv, norm_mul, norm_ofInt]
  have hdvd_norm : d ∣ α.norm ^ n := by
    rcases hdq with ⟨k, hk⟩
    refine ⟨k * q * (s - r).norm, ?_⟩
    rw [hnorm, hk]; ac_rfl
  exact int_not_dvd_pow_of_coprime hd hcop hdvd_norm

/-- General Norm Obstruction for squared cosines `t^2 = α/q` in `Z[phi]`
    (handles degree-4 biquadratic non-monic minimal polynomials). -/
theorem not_piRationalSqZPhi_of_norm_coprime {α : ZPhi} {q d : Int}
    (hd : d > 1) (hdq : d ∣ q) (hcop : Nat.gcd d.natAbs α.norm.natAbs = 1) :
    ¬ IsPiRationalSqZPhi α q := by
  intro ⟨hq, n, hn, hcheb⟩
  have hβ_norm : d ∣ ((α - ofInt (2 * q)).norm - α.norm) := by
    rcases hdq with ⟨k, hk⟩
    cases α with | mk a b =>
    simp only [norm, sub_a, sub_b, ofInt_a, ofInt_b, Int.sub_zero]
    refine ⟨k * (4 * q - 4 * a - 2 * b), ?_⟩
    have hexp : (a - 2 * q) * (a - 2 * q) + (a - 2 * q) * b - b * b - (a * a + a * b - b * b) =
        q * (4 * q - 4 * a - 2 * b) := by
      simp only [Int.sub_mul, Int.mul_sub]
      have h1 : 2 * q * a = a * (2 * q) := by ac_rfl
      have h2 : q * (4 * q) = 2 * q * (2 * q) := by
        have : 2 * q * (2 * q) = (2 * 2) * (q * q) := by ac_rfl
        have : q * (4 * q) = 4 * (q * q) := by ac_rfl
        omega
      have h3 : q * (4 * a) = 2 * (a * (2 * q)) := by
        have : 2 * (a * (2 * q)) = (2 * 2) * (a * q) := by ac_rfl
        have : q * (4 * a) = 4 * (a * q) := by ac_rfl
        omega
      have h4 : q * (2 * b) = 2 * q * b := by ac_rfl
      omega
    rw [hexp, hk]; ac_rfl
  have hcop_β : Nat.gcd d.natAbs (α - ofInt (2 * q)).norm.natAbs = 1 := by
    have hd_all : ∀ g : Nat, g ∣ d.natAbs → g ∣ (α - ofInt (2 * q)).norm.natAbs → g ∣ α.norm.natAbs := by
      intro g hgd hgβ
      have h1 : (g : Int) ∣ d := Int.ofNat_dvd_left.mpr hgd
      have h2 : (g : Int) ∣ (α - ofInt (2 * q)).norm := Int.ofNat_dvd_left.mpr hgβ
      have h3 : (g : Int) ∣ ((α - ofInt (2 * q)).norm - α.norm) := Int.dvd_trans h1 hβ_norm
      have h4 := Int.dvd_sub h2 h3
      have heq : (α - ofInt (2 * q)).norm - ((α - ofInt (2 * q)).norm - α.norm) = α.norm := by omega
      rw [heq] at h4
      exact Int.ofNat_dvd_left.mp h4
    have g1 : Nat.gcd d.natAbs (α - ofInt (2 * q)).norm.natAbs ∣ d.natAbs := Nat.gcd_dvd_left _ _
    have g2 : Nat.gcd d.natAbs (α - ofInt (2 * q)).norm.natAbs ∣ (α - ofInt (2 * q)).norm.natAbs := Nat.gcd_dvd_right _ _
    have g4 := Nat.dvd_gcd g1 (hd_all _ g1 g2)
    rw [hcop] at g4
    exact Nat.eq_one_of_dvd_one g4
  exact not_piRationalZPhi_of_norm_coprime hd hdq hcop_β ⟨hq, n, hn, Or.inl hcheb⟩

end ZPhi

/-! ### Part 5: Exact Ring `Z[phi, sqrt(2)]` and Reciprocal Norm Obstruction (for `V_720`) -/

structure ZPhiSqrt2 where
  x : ZPhi
  y : ZPhi
  deriving DecidableEq, Repr

namespace ZPhiSqrt2

def zero : ZPhiSqrt2 := ⟨ZPhi.zero, ZPhi.zero⟩
def one : ZPhiSqrt2 := ⟨ZPhi.one, ZPhi.zero⟩
def ofInt (m : Int) : ZPhiSqrt2 := ⟨ZPhi.ofInt m, ZPhi.zero⟩
def add (u v : ZPhiSqrt2) : ZPhiSqrt2 := ⟨u.x + v.x, u.y + v.y⟩
def sub (u v : ZPhiSqrt2) : ZPhiSqrt2 := ⟨u.x - v.x, u.y - v.y⟩
def mul (u v : ZPhiSqrt2) : ZPhiSqrt2 :=
  ⟨u.x * v.x + ZPhi.ofInt 2 * (u.y * v.y), u.x * v.y + u.y * v.x⟩
def relNorm (u : ZPhiSqrt2) : ZPhi := u.x * u.x - ZPhi.ofInt 2 * (u.y * u.y)
def norm (u : ZPhiSqrt2) : Int := u.relNorm.norm

instance : Add ZPhiSqrt2 := ⟨add⟩
instance : Sub ZPhiSqrt2 := ⟨sub⟩
instance : Mul ZPhiSqrt2 := ⟨mul⟩
instance : OfNat ZPhiSqrt2 n := ⟨ofInt n⟩

def pow : ZPhiSqrt2 → Nat → ZPhiSqrt2
  | _, 0 => one
  | u, n + 1 => mul (pow u n) u

instance : HPow ZPhiSqrt2 Nat ZPhiSqrt2 := ⟨pow⟩

@[simp] theorem add_x (u v : ZPhiSqrt2) : (u + v).x = u.x + v.x := rfl
@[simp] theorem add_y (u v : ZPhiSqrt2) : (u + v).y = u.y + v.y := rfl
@[simp] theorem sub_x (u v : ZPhiSqrt2) : (u - v).x = u.x - v.x := rfl
@[simp] theorem sub_y (u v : ZPhiSqrt2) : (u - v).y = u.y - v.y := rfl
@[simp] theorem mul_x (u v : ZPhiSqrt2) : (u * v).x = u.x * v.x + ZPhi.ofInt 2 * (u.y * v.y) := rfl
@[simp] theorem mul_y (u v : ZPhiSqrt2) : (u * v).y = u.x * v.y + u.y * v.x := rfl
@[simp] theorem one_x : one.x = ZPhi.one := rfl
@[simp] theorem one_y : one.y = ZPhi.zero := rfl
@[simp] theorem ofInt_x (m : Int) : (ofInt m).x = ZPhi.ofInt m := rfl
@[simp] theorem ofInt_y (m : Int) : (ofInt m).y = ZPhi.zero := rfl

theorem ext {u v : ZPhiSqrt2} (hx : u.x = v.x) (hy : u.y = v.y) : u = v := by
  cases u; cases v; simp only [ZPhiSqrt2.mk.injEq]; exact ⟨hx, hy⟩

theorem mul_comm (u v : ZPhiSqrt2) : u * v = v * u := by
  apply ext <;> simp only [mul_x, mul_y]
  · rw [ZPhi.mul_comm u.x v.x, ZPhi.mul_comm u.y v.y]
  · rw [ZPhi.mul_comm u.x v.y, ZPhi.mul_comm u.y v.x, ZPhi.add_comm]

theorem mul_assoc (u v w : ZPhiSqrt2) : (u * v) * w = u * (v * w) := by
  cases u with | mk ux uy =>
  cases v with | mk vx vy =>
  cases w with | mk wx wy =>
  apply ext <;> simp only [mul_x, mul_y]
  · rw [ZPhi.add_mul, ZPhi.mul_add, ZPhi.add_mul, ZPhi.mul_add, ZPhi.mul_add, ZPhi.mul_add]
    simp only [ZPhi.mul_assoc]
    have c2 : ZPhi.ofInt 2 * (ux * (vy * wy)) = ux * (ZPhi.ofInt 2 * (vy * wy)) := by
      rw [← ZPhi.mul_assoc, ZPhi.mul_comm (ZPhi.ofInt 2) ux, ZPhi.mul_assoc]
    rw [c2]
    apply ZPhi.ext <;> simp <;> omega
  · rw [ZPhi.add_mul, ZPhi.mul_add, ZPhi.add_mul, ZPhi.mul_add]
    simp only [ZPhi.mul_assoc]
    have c1 : ZPhi.ofInt 2 * (uy * (vy * wy)) = uy * (ZPhi.ofInt 2 * (vy * wy)) := by
      rw [← ZPhi.mul_assoc, ZPhi.mul_comm (ZPhi.ofInt 2) uy, ZPhi.mul_assoc]
    rw [c1]
    apply ZPhi.ext <;> simp <;> omega

theorem mul_sub (u v w : ZPhiSqrt2) : u * (v - w) = u * v - u * w := by
  apply ext <;> simp only [mul_x, mul_y, sub_x, sub_y, ZPhi.mul_sub] <;>
    (apply ZPhi.ext <;> simp <;> omega)

private theorem zphi_swap4 (p q r s : ZPhi) : (p * q) * (r * s) = (p * r) * (q * s) := by
  rw [ZPhi.mul_assoc, ← ZPhi.mul_assoc q r s, ZPhi.mul_comm q r, ZPhi.mul_assoc r q s, ← ZPhi.mul_assoc]

theorem relNorm_mul (u v : ZPhiSqrt2) : (u * v).relNorm = u.relNorm * v.relNorm := by
  cases u with | mk ux uy =>
  cases v with | mk vx vy =>
  simp only [relNorm, mul_x, mul_y]
  rw [ZPhi.add_mul, ZPhi.mul_add, ZPhi.mul_add, ZPhi.add_mul, ZPhi.mul_add, ZPhi.mul_add,
      ZPhi.mul_add, ZPhi.mul_add, ZPhi.mul_add,
      ZPhi.sub_mul, ZPhi.mul_sub, ZPhi.mul_sub]
  have t_ac2 : ux * vx * (ux * vx) = ux * ux * (vx * vx) := zphi_swap4 ux vx ux vx
  have s1 : ux * vx * (ZPhi.ofInt 2 * (uy * vy)) = ZPhi.ofInt 2 * (ux * vy * (uy * vx)) := by
    rw [ZPhi.mul_comm (ZPhi.ofInt 2), ← ZPhi.mul_assoc, ZPhi.mul_comm _ (ZPhi.ofInt 2)]
    congr 1
    rw [zphi_swap4 ux vx uy vy, zphi_swap4 ux vy uy vx, ZPhi.mul_comm vx vy]
  have s2 : ZPhi.ofInt 2 * (uy * vy) * (ux * vx) = ZPhi.ofInt 2 * (ux * vy * (uy * vx)) := by
    rw [ZPhi.mul_comm, s1]
  have s3 : uy * vx * (ux * vy) = ux * vy * (uy * vx) := ZPhi.mul_comm _ _
  have s4 : ZPhi.ofInt 2 * (ux * vy * (ux * vy)) = ux * ux * (ZPhi.ofInt 2 * (vy * vy)) := by
    rw [zphi_swap4 ux vy ux vy, ZPhi.mul_comm (ZPhi.ofInt 2), ZPhi.mul_assoc, ZPhi.mul_comm (vy * vy)]
  have s5 : ZPhi.ofInt 2 * (uy * vx * (uy * vx)) = ZPhi.ofInt 2 * (uy * uy) * (vx * vx) := by
    rw [zphi_swap4 uy vx uy vx, ← ZPhi.mul_assoc]
  have s6 : ZPhi.ofInt 2 * (uy * vy) * (ZPhi.ofInt 2 * (uy * vy)) =
      ZPhi.ofInt 2 * (uy * uy) * (ZPhi.ofInt 2 * (vy * vy)) := by
    rw [zphi_swap4 (ZPhi.ofInt 2) (uy * vy) (ZPhi.ofInt 2) (uy * vy),
        zphi_swap4 uy vy uy vy, zphi_swap4 (ZPhi.ofInt 2) (ZPhi.ofInt 2) (uy * uy) (vy * vy)]
  rw [t_ac2, s1, s2, s3, s4, s5, s6]
  apply ZPhi.ext <;> simp <;> omega

theorem norm_mul (u v : ZPhiSqrt2) : (u * v).norm = u.norm * v.norm := by
  simp only [norm, relNorm_mul, ZPhi.norm_mul]

theorem norm_one : one.norm = 1 := rfl

theorem one_mul (z : ZPhiSqrt2) : one * z = z := by
  apply ext <;> (apply ZPhi.ext <;> simp)

/-- Reciprocal homogenized Chebyshev polynomial `w^n * C_n(w^{-1} - 2)` in `Z[phi, sqrt(2)]`. -/
def chebRecip : Nat → ZPhiSqrt2 → ZPhiSqrt2
  | 0, _ => ofInt 2
  | 1, w => one - ofInt 2 * w
  | n + 2, w => (one - ofInt 2 * w) * chebRecip (n + 1) w - (w * w) * chebRecip n w

def IsPiRationalSqRecip (w : ZPhiSqrt2) : Prop :=
  ∃ n : Nat, n ≥ 1 ∧ chebRecip n w = ofInt 2 * w ^ n

private theorem chebRecip_sub_one_dvd_aux (m : Nat) (w : ZPhiSqrt2) :
    ∃ r : ZPhiSqrt2, chebRecip (m + 1) w - one = w * r := by
  induction m with
  | zero =>
    refine ⟨ofInt (-2), ?_⟩
    change (one - ofInt 2 * w) - one = w * ofInt (-2)
    apply ext <;> (apply ZPhi.ext <;> simp <;> omega)
  | succ k ih =>
    rcases ih with ⟨r, hr⟩
    refine ⟨r - ofInt 2 * chebRecip (k + 1) w - w * chebRecip k w, ?_⟩
    have hrec : chebRecip (k + 2) w =
        (one - ofInt 2 * w) * chebRecip (k + 1) w - (w * w) * chebRecip k w := rfl
    have hsub_mul : ∀ a b c : ZPhiSqrt2, (a - b) * c = a * c - b * c := by
      intro a b c; rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]
    have h2comm : ofInt 2 * w * chebRecip (k + 1) w = w * (ofInt 2 * chebRecip (k + 1) w) := by
      rw [mul_comm (ofInt 2) w, mul_assoc]
    have hw2 : w * w * chebRecip k w = w * (w * chebRecip k w) := mul_assoc w w _
    rw [hrec, hsub_mul, one_mul, h2comm, hw2, mul_sub, mul_sub, ← hr]
    apply ext <;> (apply ZPhi.ext <;> simp <;> omega)

theorem chebRecip_sub_one_dvd (n : Nat) (hn : n ≥ 1) (w : ZPhiSqrt2) :
    ∃ r : ZPhiSqrt2, chebRecip n w - one = w * r := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ m => exact chebRecip_sub_one_dvd_aux m w

/-- General Reciprocal Norm Obstruction in `Z[phi, sqrt(2)]`:
    if `w` is not a unit (`norm(w) ≠ ±1`), then `u = w^{-1}` cannot be pi-rational. -/
theorem not_piRationalSqRecip_of_nonunit {w : ZPhiSqrt2}
    (h1 : w.norm ≠ 1) (hm1 : w.norm ≠ -1) : ¬ IsPiRationalSqRecip w := by
  intro ⟨n, hn, hcheb⟩
  have ⟨r, hr⟩ := chebRecip_sub_one_dvd n hn w
  match n with
  | 0 => omega
  | k + 1 =>
    have hwk : ofInt 2 * w ^ (k + 1) = w * (ofInt 2 * w ^ k) := by
      change ofInt 2 * (w ^ k * w) = w * (ofInt 2 * w ^ k)
      rw [mul_comm (w ^ k) w, ← mul_assoc, mul_comm (ofInt 2) w, mul_assoc]
    have hunit : one = w * (ofInt 2 * w ^ k - r) := by
      rw [mul_sub, ← hwk, ← hcheb, ← hr]
      apply ext <;> (apply ZPhi.ext <;> simp <;> omega)
    have hnorm : (1 : Int) = w.norm * (ofInt 2 * w ^ k - r).norm := by
      have := congrArg norm hunit
      rw [norm_one, norm_mul] at this
      exact this
    have hdvd : w.norm ∣ 1 := ⟨(ofInt 2 * w ^ k - r).norm, hnorm⟩
    have hna : w.norm.natAbs ∣ 1 := int_dvd_of_natAbs_dvd hdvd
    have hna1 : w.norm.natAbs = 1 := Nat.eq_one_of_dvd_one hna
    omega

end ZPhiSqrt2

/-! ### Part 6: Ordered `Z[sqrt(2)]` & Galois-Conjugate `|sigma(t)| > 2` Escape Obstruction -/

structure ZSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZSqrt2

def zero : ZSqrt2 := ⟨0, 0⟩
def one : ZSqrt2 := ⟨1, 0⟩
def sqrt2 : ZSqrt2 := ⟨0, 1⟩
def ofInt (m : Int) : ZSqrt2 := ⟨m, 0⟩
def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : ZSqrt2) : ZSqrt2 := ⟨-x.a, -x.b⟩
def mul (x y : ZSqrt2) : ZSqrt2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def conj (x : ZSqrt2) : ZSqrt2 := ⟨x.a, -x.b⟩

instance : Add ZSqrt2 := ⟨add⟩
instance : Sub ZSqrt2 := ⟨sub⟩
instance : Neg ZSqrt2 := ⟨neg⟩
instance : Mul ZSqrt2 := ⟨mul⟩
instance : OfNat ZSqrt2 n := ⟨ofInt n⟩

@[simp] theorem add_a (x y : ZSqrt2) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : ZSqrt2) : (x + y).b = x.b + y.b := rfl
@[simp] theorem sub_a (x y : ZSqrt2) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : ZSqrt2) : (x - y).b = x.b - y.b := rfl
@[simp] theorem neg_a (x : ZSqrt2) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : ZSqrt2) : (-x).b = -x.b := rfl
@[simp] theorem mul_a (x y : ZSqrt2) : (x * y).a = x.a * y.a + 2 * x.b * y.b := rfl
@[simp] theorem mul_b (x y : ZSqrt2) : (x * y).b = x.a * y.b + x.b * y.a := rfl
@[simp] theorem conj_a (x : ZSqrt2) : x.conj.a = x.a := rfl
@[simp] theorem conj_b (x : ZSqrt2) : x.conj.b = -x.b := rfl
@[simp] theorem ofInt_a (m : Int) : (ofInt m).a = m := rfl
@[simp] theorem ofInt_b (m : Int) : (ofInt m).b = 0 := rfl
@[simp] theorem zero_a : zero.a = 0 := rfl
@[simp] theorem zero_b : zero.b = 0 := rfl
@[simp] theorem sqrt2_a : sqrt2.a = 0 := rfl
@[simp] theorem sqrt2_b : sqrt2.b = 1 := rfl

theorem ext {x y : ZSqrt2} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp only [ZSqrt2.mk.injEq]; exact ⟨ha, hb⟩

/-- Exact real positivity `a + b * sqrt(2) > 0` using only integer arithmetic. -/
def Pos (x : ZSqrt2) : Prop :=
  (x.a ≥ 0 ∧ x.b ≥ 0 ∧ (x.a > 0 ∨ x.b > 0)) ∨
  (x.a > 0 ∧ x.b < 0 ∧ x.a * x.a > 2 * x.b * x.b) ∨
  (x.a < 0 ∧ x.b > 0 ∧ 2 * x.b * x.b > x.a * x.a)

theorem pos_ne_zero {x : ZSqrt2} (hx : Pos x) : x ≠ zero := by
  intro h; rw [h] at hx
  rcases hx with ⟨_, _, h1 | h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> simp at *

private theorem int_sq_strict {u v : Int} (hu : u ≥ 0) (hv : v > 0) (h : u < v) :
    u * u < v * v := by
  have h1 : (v - u) * (v + u) > 0 := Int.mul_pos (by omega) (by omega)
  have h2 : (v - u) * (v + u) = v * v - u * u := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm u v]; omega
  omega

private theorem int_neg_sq2 (x : Int) : 2 * (-x) * (-x) = 2 * x * x := by
  have h1 : 2 * (-x) * (-x) = 2 * ((-x) * (-x)) := Int.mul_assoc _ _ _
  rw [h1, Int.neg_mul_neg, ← Int.mul_assoc]

private theorem two_mul_add_sq (u v : Int) :
    2 * (u + v) * (u + v) = 2 * u * u + 2 * v * v + 2 * (2 * u * v) := by
  have h1 : 2 * (u + v) = 2 * u + 2 * v := Int.mul_add 2 u v
  rw [h1, Int.add_mul, Int.mul_add, Int.mul_add]
  have e : 2 * v * u = 2 * u * v := by ac_rfl
  omega

private theorem add_sq (u v : Int) : (u + v) * (u + v) = u * u + v * v + 2 * (u * v) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm v u]; omega

private theorem two_mul_pos_prod {u v : Int} (hu : u > 0) (hv : v > 0) : 2 * u * v > 0 := by
  have h1 : u * v > 0 := Int.mul_pos hu hv
  have h2 : 2 * u * v = 2 * (u * v) := Int.mul_assoc 2 u v
  omega

private theorem int_cross_gt {a1 b1 a2 b2 : Int}
    (ha1 : a1 > 0) (hb1 : b1 > 0) (ha2 : a2 > 0) (hb2 : b2 > 0)
    (h1 : a1 * a1 > 2 * b1 * b1) (h2 : a2 * a2 > 2 * b2 * b2) :
    (a1 + a2) * (a1 + a2) > 2 * (b1 + b2) * (b1 + b2) := by
  have hprod : (a1 * a2) * (a1 * a2) > (2 * b1 * b2) * (2 * b1 * b2) := by
    have p1 : a1 * a1 * (a2 * a2) > (2 * b1 * b1) * (a2 * a2) :=
      Int.mul_lt_mul_of_pos_right h1 (Int.mul_pos ha2 ha2)
    have p2 : (2 * b1 * b1) * (a2 * a2) > (2 * b1 * b1) * (2 * b2 * b2) :=
      Int.mul_lt_mul_of_pos_left h2 (two_mul_sq_pos hb1)
    have e1 : (a1 * a2) * (a1 * a2) = a1 * a1 * (a2 * a2) := by ac_rfl
    have e2 : (2 * b1 * b2) * (2 * b1 * b2) = (2 * b1 * b1) * (2 * b2 * b2) := by ac_rfl
    omega
  have hlin : a1 * a2 > 2 * b1 * b2 := by
    by_cases hle : a1 * a2 ≤ 2 * b1 * b2
    · have ha12 : a1 * a2 > 0 := Int.mul_pos ha1 ha2
      have hb12 : 2 * b1 * b2 > 0 := two_mul_pos_prod hb1 hb2
      have hsq := Int.mul_le_mul hle hle (by omega) (by omega)
      omega
    · omega
  rw [add_sq, two_mul_add_sq]; omega

private theorem int_cross_gt2 {a1 b1 a2 b2 : Int}
    (ha1 : a1 > 0) (hb1 : b1 > 0) (ha2 : a2 > 0) (hb2 : b2 > 0)
    (h1 : 2 * b1 * b1 > a1 * a1) (h2 : 2 * b2 * b2 > a2 * a2) :
    2 * (b1 + b2) * (b1 + b2) > (a1 + a2) * (a1 + a2) := by
  have hprod : (2 * b1 * b2) * (2 * b1 * b2) > (a1 * a2) * (a1 * a2) := by
    have p1 : (2 * b1 * b1) * (2 * b2 * b2) > (a1 * a1) * (2 * b2 * b2) :=
      Int.mul_lt_mul_of_pos_right h1 (two_mul_sq_pos hb2)
    have p2 : (a1 * a1) * (2 * b2 * b2) > (a1 * a1) * (a2 * a2) :=
      Int.mul_lt_mul_of_pos_left h2 (Int.mul_pos ha1 ha1)
    have e1 : (a1 * a2) * (a1 * a2) = a1 * a1 * (a2 * a2) := by ac_rfl
    have e2 : (2 * b1 * b2) * (2 * b1 * b2) = (2 * b1 * b1) * (2 * b2 * b2) := by ac_rfl
    omega
  have hlin : 2 * b1 * b2 > a1 * a2 := by
    by_cases hle : 2 * b1 * b2 ≤ a1 * a2
    · have ha12 : a1 * a2 > 0 := Int.mul_pos ha1 ha2
      have hb12 : 2 * b1 * b2 > 0 := two_mul_pos_prod hb1 hb2
      have hsq := Int.mul_le_mul hle hle (by omega) (by omega)
      omega
    · omega
  rw [add_sq, two_mul_add_sq]; omega

/-- Non-recursive helper for the mixed-sign sum `(+,-) + (-,+)` in `Z[sqrt(2)]`. -/
private theorem pos_add_pm_mp {a1 b1 a2 b2 : Int}
    (ha1 : a1 > 0) (hb1 : b1 < 0) (h1 : a1 * a1 > 2 * b1 * b1)
    (ha2 : a2 < 0) (hb2 : b2 > 0) (h2 : 2 * b2 * b2 > a2 * a2) :
    Pos ⟨a1 + a2, b1 + b2⟩ := by
  simp only [Pos]
  by_cases ha : a1 + a2 ≥ 0
  · by_cases hb : b1 + b2 ≥ 0
    · by_cases hz : a1 + a2 > 0 ∨ b1 + b2 > 0
      · left; exact ⟨ha, hb, hz⟩
      · have heqa : a2 = -a1 := by omega
        have heqb : b2 = -b1 := by omega
        rw [heqa, heqb, Int.neg_mul_neg, int_neg_sq2] at h2
        omega
    · have hgt : (a1 + a2) * (a1 + a2) > 2 * (b1 + b2) * (b1 + b2) := by
        by_cases hle : (a1 + a2) * (a1 + a2) ≤ 2 * (b1 + b2) * (b1 + b2)
        · by_cases ha0 : a1 + a2 = 0
          · have heqa : a2 = -a1 := by omega
            have hblt : b2 * b2 < (-b1) * (-b1) := int_sq_strict (by omega) (by omega) (by omega)
            rw [Int.neg_mul_neg] at hblt
            rw [heqa, Int.neg_mul_neg] at h2
            have h2b : 2 * b2 * b2 < 2 * b1 * b1 := by
              rw [Int.mul_assoc 2 b2 b2, Int.mul_assoc 2 b1 b1]; omega
            omega
          · have ha12 : a1 + a2 > 0 := by omega
            have hb12 : -(b1 + b2) > 0 := by omega
            have h1' : 2 * (-(b1 + b2)) * (-(b1 + b2)) ≥ (a1 + a2) * (a1 + a2) := by
              rw [int_neg_sq2]; omega
            have h2' : 2 * b2 * b2 > (-a2) * (-a2) := by rw [Int.neg_mul_neg]; exact h2
            have hprod : (2 * (-(b1 + b2)) * b2) * (2 * (-(b1 + b2)) * b2) >
                         ((a1 + a2) * (-a2)) * ((a1 + a2) * (-a2)) := by
              have p1 : (2 * (-(b1 + b2)) * (-(b1 + b2))) * (2 * b2 * b2) ≥
                        ((a1 + a2) * (a1 + a2)) * (2 * b2 * b2) :=
                Int.mul_le_mul_of_nonneg_right h1' (by have := two_mul_sq_pos hb2; omega)
              have p2 : ((a1 + a2) * (a1 + a2)) * (2 * b2 * b2) >
                        ((a1 + a2) * (a1 + a2)) * ((-a2) * (-a2)) :=
                Int.mul_lt_mul_of_pos_left h2' (Int.mul_pos ha12 ha12)
              have e1 : ((a1 + a2) * (-a2)) * ((a1 + a2) * (-a2)) =
                        ((a1 + a2) * (a1 + a2)) * ((-a2) * (-a2)) := by ac_rfl
              have e2 : (2 * (-(b1 + b2)) * b2) * (2 * (-(b1 + b2)) * b2) =
                        (2 * (-(b1 + b2)) * (-(b1 + b2))) * (2 * b2 * b2) := by ac_rfl
              omega
            have hlin : 2 * (-(b1 + b2)) * b2 > (a1 + a2) * (-a2) := by
              by_cases hle2 : 2 * (-(b1 + b2)) * b2 ≤ (a1 + a2) * (-a2)
              · have := Int.mul_le_mul hle2 hle2 (by have := two_mul_pos_prod hb12 hb2; omega)
                  (by have := Int.mul_pos ha12 (by omega : -a2 > 0); omega)
                omega
              · omega
            have heqa : a1 * a1 = (a1 + a2) * (a1 + a2) + (-a2) * (-a2) + 2 * ((a1 + a2) * (-a2)) := by
              have hsq := add_sq (a1 + a2) (-a2)
              have hs : (a1 + a2) + (-a2) = a1 := by omega
              rw [hs] at hsq; exact hsq
            have heqb : 2 * b1 * b1 = 2 * (-(b1 + b2)) * (-(b1 + b2)) + 2 * b2 * b2 +
                                      2 * (2 * (-(b1 + b2)) * b2) := by
              have hsq := two_mul_add_sq (-(b1 + b2)) b2
              have hs : -(b1 + b2) + b2 = -b1 := by omega
              rw [hs, int_neg_sq2] at hsq; exact hsq
            omega
        · omega
      right; left
      have hap : a1 + a2 > 0 := by
        by_cases h0 : a1 + a2 = 0
        · rw [h0] at hgt
          have hp := two_mul_sq_pos (by omega : -(b1 + b2) > 0)
          rw [int_neg_sq2] at hp; omega
        · omega
      exact ⟨hap, by omega, hgt⟩
  · have hbgt : b1 + b2 > 0 := by
      by_cases hble : b1 + b2 ≤ 0
      · have hble2 : b2 * b2 ≤ (-b1) * (-b1) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        rw [Int.neg_mul_neg] at hble2
        have h2b : 2 * b2 * b2 ≤ 2 * b1 * b1 := by
          rw [Int.mul_assoc 2 b2 b2, Int.mul_assoc 2 b1 b1]; omega
        have halt2 : a1 * a1 < (-a2) * (-a2) := int_sq_strict (by omega) (by omega) (by omega)
        rw [Int.neg_mul_neg] at halt2
        omega
      · omega
    have hgt : 2 * (b1 + b2) * (b1 + b2) > (a1 + a2) * (a1 + a2) := by
      by_cases hle : 2 * (b1 + b2) * (b1 + b2) ≤ (a1 + a2) * (a1 + a2)
      · have ha12 : -(a1 + a2) > 0 := by omega
        have h1' : (-(a1 + a2)) * (-(a1 + a2)) ≥ 2 * (b1 + b2) * (b1 + b2) := by
          rw [Int.neg_mul_neg]; exact hle
        have h2' : a1 * a1 > 2 * (-b1) * (-b1) := by rw [int_neg_sq2]; exact h1
        have hprod : ((-(a1 + a2)) * a1) * ((-(a1 + a2)) * a1) >
                     (2 * (b1 + b2) * (-b1)) * (2 * (b1 + b2) * (-b1)) := by
          have p1 : ((-(a1 + a2)) * (-(a1 + a2))) * (a1 * a1) ≥
                    (2 * (b1 + b2) * (b1 + b2)) * (a1 * a1) :=
            Int.mul_le_mul_of_nonneg_right h1' (Int.mul_nonneg (by omega) (by omega))
          have p2 : (2 * (b1 + b2) * (b1 + b2)) * (a1 * a1) >
                    (2 * (b1 + b2) * (b1 + b2)) * (2 * (-b1) * (-b1)) :=
            Int.mul_lt_mul_of_pos_left h2' (two_mul_sq_pos hbgt)
          have e1 : ((-(a1 + a2)) * a1) * ((-(a1 + a2)) * a1) =
                    ((-(a1 + a2)) * (-(a1 + a2))) * (a1 * a1) := by ac_rfl
          have e2 : (2 * (b1 + b2) * (-b1)) * (2 * (b1 + b2) * (-b1)) =
                    (2 * (b1 + b2) * (b1 + b2)) * (2 * (-b1) * (-b1)) := by ac_rfl
          omega
        have hlin : (-(a1 + a2)) * a1 > 2 * (b1 + b2) * (-b1) := by
          by_cases hle2 : (-(a1 + a2)) * a1 ≤ 2 * (b1 + b2) * (-b1)
          · have := Int.mul_le_mul hle2 hle2 (by have := Int.mul_pos ha12 ha1; omega)
              (by have := two_mul_pos_prod hbgt (by omega : -b1 > 0); omega)
            omega
          · omega
        have heqa : a2 * a2 = (-(a1 + a2)) * (-(a1 + a2)) + a1 * a1 + 2 * ((-(a1 + a2)) * a1) := by
          have hsq := add_sq (-(a1 + a2)) a1
          have hs : -(a1 + a2) + a1 = -a2 := by omega
          rw [hs, Int.neg_mul_neg] at hsq; exact hsq
        have heqb : 2 * b2 * b2 = 2 * (b1 + b2) * (b1 + b2) + 2 * (-b1) * (-b1) +
                                  2 * (2 * (b1 + b2) * (-b1)) := by
          have hsq := two_mul_add_sq (b1 + b2) (-b1)
          have hs : (b1 + b2) + (-b1) = b2 := by omega
          rw [hs] at hsq; exact hsq
        omega
      · omega
    right; right; exact ⟨by omega, hbgt, hgt⟩

/-- Full exact real positivity `a + b*sqrt(2) > 0` closed under `+`. -/
theorem pos_add {x y : ZSqrt2} (hx : Pos x) (hy : Pos y) : Pos (x + y) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  simp only [Pos, add_a, add_b] at hx hy ⊢
  rcases hx with ⟨ha1, hb1, hp1⟩ | ⟨ha1, hb1, h1⟩ | ⟨ha1, hb1, h1⟩ <;>
  rcases hy with ⟨ha2, hb2, hp2⟩ | ⟨ha2, hb2, h2⟩ | ⟨ha2, hb2, h2⟩
  · left
    refine ⟨by omega, by omega, ?_⟩
    rcases hp1 with ha1p | hb1p
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · by_cases hb : b1 + b2 ≥ 0
    · left; exact ⟨by omega, hb, Or.inl (by omega)⟩
    · right; left; refine ⟨by omega, by omega, ?_⟩
      have ha : (a1 + a2) * (a1 + a2) ≥ a2 * a2 :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have hb' : (-(b1 + b2)) * (-(b1 + b2)) ≤ (-b2) * (-b2) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      rw [Int.neg_mul_neg, Int.neg_mul_neg] at hb'
      have h2b : 2 * (b1 + b2) * (b1 + b2) ≤ 2 * b2 * b2 := by
        rw [Int.mul_assoc 2 (b1 + b2), Int.mul_assoc 2 b2]; omega
      omega
  · by_cases ha : a1 + a2 ≥ 0
    · left; exact ⟨ha, by omega, Or.inr (by omega)⟩
    · right; right; refine ⟨by omega, by omega, ?_⟩
      have hb : (b1 + b2) * (b1 + b2) ≥ b2 * b2 :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have h2b : 2 * (b1 + b2) * (b1 + b2) ≥ 2 * b2 * b2 := by
        rw [Int.mul_assoc 2 (b1 + b2), Int.mul_assoc 2 b2]; omega
      have ha' : (-(a1 + a2)) * (-(a1 + a2)) ≤ (-a2) * (-a2) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      rw [Int.neg_mul_neg, Int.neg_mul_neg] at ha'
      omega
  · by_cases hb : b1 + b2 ≥ 0
    · left; exact ⟨by omega, hb, Or.inl (by omega)⟩
    · right; left; refine ⟨by omega, by omega, ?_⟩
      have ha : (a1 + a2) * (a1 + a2) ≥ a1 * a1 :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have hb' : (-(b1 + b2)) * (-(b1 + b2)) ≤ (-b1) * (-b1) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      rw [Int.neg_mul_neg, Int.neg_mul_neg] at hb'
      have h2b : 2 * (b1 + b2) * (b1 + b2) ≤ 2 * b1 * b1 := by
        rw [Int.mul_assoc 2 (b1 + b2), Int.mul_assoc 2 b1]; omega
      omega
  · right; left; refine ⟨by omega, by omega, ?_⟩
    have h1' : a1 * a1 > 2 * (-b1) * (-b1) := by rw [int_neg_sq2]; exact h1
    have h2' : a2 * a2 > 2 * (-b2) * (-b2) := by rw [int_neg_sq2]; exact h2
    have hcr := int_cross_gt ha1 (by omega) ha2 (by omega) h1' h2'
    have heq : 2 * (-b1 + -b2) * (-b1 + -b2) = 2 * (b1 + b2) * (b1 + b2) := by
      have : -b1 + -b2 = -(b1 + b2) := by omega
      rw [this, int_neg_sq2]
    omega
  · exact pos_add_pm_mp ha1 hb1 h1 ha2 hb2 h2
  · by_cases ha : a1 + a2 ≥ 0
    · left; exact ⟨ha, by omega, Or.inr (by omega)⟩
    · right; right; refine ⟨by omega, by omega, ?_⟩
      have hb : (b1 + b2) * (b1 + b2) ≥ b1 * b1 :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have h2b : 2 * (b1 + b2) * (b1 + b2) ≥ 2 * b1 * b1 := by
        rw [Int.mul_assoc 2 (b1 + b2), Int.mul_assoc 2 b1]; omega
      have ha' : (-(a1 + a2)) * (-(a1 + a2)) ≤ (-a1) * (-a1) :=
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      rw [Int.neg_mul_neg, Int.neg_mul_neg] at ha'
      omega
  · have h := pos_add_pm_mp ha2 hb2 h2 ha1 hb1 h1
    have hc : (⟨a2 + a1, b2 + b1⟩ : ZSqrt2) = ⟨a1 + a2, b1 + b2⟩ := by apply ext <;> simp <;> omega
    rw [hc] at h; exact h
  · right; right; refine ⟨by omega, by omega, ?_⟩
    have h1' : 2 * b1 * b1 > (-a1) * (-a1) := by rw [Int.neg_mul_neg]; exact h1
    have h2' : 2 * b2 * b2 > (-a2) * (-a2) := by rw [Int.neg_mul_neg]; exact h2
    have hcr := int_cross_gt2 (by omega) hb1 (by omega) hb2 h1' h2'
    have heq : (-a1 + -a2) * (-a1 + -a2) = (a1 + a2) * (a1 + a2) := by
      have : -a1 + -a2 = -(a1 + a2) := by omega
      rw [this, Int.neg_mul_neg]
    omega

theorem mul_comm (x y : ZSqrt2) : x * y = y * x := by
  apply ext <;> simp only [mul_a, mul_b]
  · have h1 : x.a * y.a = y.a * x.a := Int.mul_comm _ _
    have h2 : 2 * x.b * y.b = 2 * y.b * x.b := by ac_rfl
    omega
  · rw [Int.mul_comm x.a y.b, Int.mul_comm x.b y.a]; omega

private theorem pos_mul_quad_left {a1 b1 : Int} {y : ZSqrt2}
    (ha1 : a1 ≥ 0) (hb1 : b1 ≥ 0) (hp1 : a1 > 0 ∨ b1 > 0) (hy : Pos y) :
    Pos (⟨a1, b1⟩ * y) := by
  have hsqrt2_pos : ∀ z : ZSqrt2, Pos z → Pos (sqrt2 * z) := by
    intro z hz; cases z with | mk c d =>
    simp only [Pos, mul_a, mul_b, sqrt2_a, sqrt2_b, Int.zero_mul, Int.one_mul, Int.zero_add,
               Int.mul_one] at hz ⊢
    rcases hz with ⟨hc, hd, hp⟩ | ⟨hc, hd, h⟩ | ⟨hc, hd, h⟩
    · left
      refine ⟨by omega, by omega, ?_⟩
      rcases hp with hcp | hdp
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    · right; right; refine ⟨by omega, by omega, ?_⟩
      have e : (2 * d) * (2 * d) = 2 * (2 * d * d) := by ac_rfl
      have e2 : 2 * c * c = 2 * (c * c) := Int.mul_assoc 2 c c
      omega
    · right; left; refine ⟨by omega, by omega, ?_⟩
      have e : (2 * d) * (2 * d) = 2 * (2 * d * d) := by ac_rfl
      have e2 : 2 * c * c = 2 * (c * c) := Int.mul_assoc 2 c c
      omega
  have hscale_pos : ∀ (k : Int) (z : ZSqrt2), k > 0 → Pos z → Pos (ofInt k * z) := by
    intro k z hk hz; cases z with | mk c d =>
    simp only [Pos, mul_a, mul_b, ofInt_a, ofInt_b, Int.mul_zero, Int.zero_mul, Int.add_zero] at hz ⊢
    rcases hz with ⟨hc, hd, hp⟩ | ⟨hc, hd, h⟩ | ⟨hc, hd, h⟩
    · left
      refine ⟨Int.mul_nonneg (by omega) hc, Int.mul_nonneg (by omega) hd, ?_⟩
      rcases hp with hcp | hdp
      · left; exact Int.mul_pos hk hcp
      · right; exact Int.mul_pos hk hdp
    · right; left
      refine ⟨Int.mul_pos hk hc, Int.mul_neg_of_pos_of_neg hk hd, ?_⟩
      have p := Int.mul_lt_mul_of_pos_left h (Int.mul_pos hk hk)
      have e1 : k * k * (c * c) = k * c * (k * c) := by ac_rfl
      have e2 : k * k * (2 * d * d) = 2 * (k * d) * (k * d) := by ac_rfl
      omega
    · right; right
      refine ⟨Int.mul_neg_of_pos_of_neg hk hc, Int.mul_pos hk hd, ?_⟩
      have p := Int.mul_lt_mul_of_pos_left h (Int.mul_pos hk hk)
      have e1 : k * k * (c * c) = k * c * (k * c) := by ac_rfl
      have e2 : k * k * (2 * d * d) = 2 * (k * d) * (k * d) := by ac_rfl
      omega
  cases y with | mk a2 b2 =>
  have hsplit : (⟨a1, b1⟩ : ZSqrt2) * ⟨a2, b2⟩ =
      ofInt a1 * ⟨a2, b2⟩ + ofInt b1 * (sqrt2 * ⟨a2, b2⟩) := by
    apply ext <;> simp
    · ac_rfl
  rw [hsplit]
  by_cases ha1p : a1 > 0
  · by_cases hb1p : b1 > 0
    · exact pos_add (hscale_pos a1 _ ha1p hy) (hscale_pos b1 _ hb1p (hsqrt2_pos _ hy))
    · have hb0 : b1 = 0 := by omega
      rw [hb0]
      have hz : ofInt a1 * ⟨a2, b2⟩ + ofInt 0 * (sqrt2 * ⟨a2, b2⟩) = ofInt a1 * ⟨a2, b2⟩ := by
        apply ext <;> simp
      rw [hz]; exact hscale_pos a1 _ ha1p hy
  · have ha0 : a1 = 0 := by omega
    have hb1p : b1 > 0 := by omega
    rw [ha0]
    have hz : ofInt 0 * ⟨a2, b2⟩ + ofInt b1 * (sqrt2 * ⟨a2, b2⟩) = ofInt b1 * (sqrt2 * ⟨a2, b2⟩) := by
      apply ext <;> simp
    rw [hz]; exact hscale_pos b1 _ hb1p (hsqrt2_pos _ hy)

private theorem brahma_zsqrt2 (a1 b1 a2 b2 : Int) :
    (a1 * a2 + 2 * b1 * b2) * (a1 * a2 + 2 * b1 * b2) -
    2 * (a1 * b2 + b1 * a2) * (a1 * b2 + b1 * a2) =
    (a1 * a1 - 2 * b1 * b1) * (a2 * a2 - 2 * b2 * b2) := by
  have e8 : 2 * (a1 * b2 + b1 * a2) = 2 * (a1 * b2) + 2 * (b1 * a2) := Int.mul_add _ _ _
  rw [e8]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have e1 : a1 * a2 * (a1 * a2) = a1 * a1 * (a2 * a2) := by ac_rfl
  have e2 : 2 * b1 * b2 * (2 * b1 * b2) = 2 * b1 * b1 * (2 * b2 * b2) := by ac_rfl
  have e3 : 2 * (a1 * b2) * (a1 * b2) = a1 * a1 * (2 * b2 * b2) := by ac_rfl
  have e4 : 2 * (b1 * a2) * (b1 * a2) = 2 * b1 * b1 * (a2 * a2) := by ac_rfl
  have e5 : a1 * a2 * (2 * b1 * b2) = 2 * (a1 * b2) * (b1 * a2) := by ac_rfl
  have e6 : 2 * b1 * b2 * (a1 * a2) = 2 * (a1 * b2) * (b1 * a2) := by ac_rfl
  have e7 : 2 * (b1 * a2) * (a1 * b2) = 2 * (a1 * b2) * (b1 * a2) := by ac_rfl
  rw [e1, e2, e3, e4, e5, e6, e7]
  omega

private theorem pos_mul_pm_mp {a1 b1 a2 b2 : Int}
    (ha1 : a1 > 0) (hb1 : b1 < 0) (h1 : a1 * a1 > 2 * b1 * b1)
    (ha2 : a2 < 0) (hb2 : b2 > 0) (h2 : 2 * b2 * b2 > a2 * a2) :
    Pos (⟨a1, b1⟩ * ⟨a2, b2⟩) := by
  have hbrahma := brahma_zsqrt2 a1 b1 a2 b2
  right; right
  simp only [mul_a, mul_b]
  have hA : a1 * a2 + 2 * b1 * b2 < 0 := by
    have n1 := Int.mul_neg_of_pos_of_neg ha1 ha2
    have n2 : 2 * b1 * b2 < 0 := by
      have := Int.mul_neg_of_neg_of_pos hb1 hb2
      rw [Int.mul_assoc]; omega
    omega
  have hB : a1 * b2 + b1 * a2 > 0 := by
    have p1 := Int.mul_pos ha1 hb2
    have p2 : (-b1) * (-a2) > 0 := Int.mul_pos (by omega) (by omega)
    rw [Int.neg_mul_neg] at p2; omega
  have hN := Int.mul_neg_of_pos_of_neg (by omega : a1 * a1 - 2 * b1 * b1 > 0)
                                       (by omega : a2 * a2 - 2 * b2 * b2 < 0)
  exact ⟨hA, hB, by omega⟩

/-- Full exact real positivity `a + b*sqrt(2) > 0` closed under `*` (non-recursive). -/
theorem pos_mul {x y : ZSqrt2} (hx : Pos x) (hy : Pos y) : Pos (x * y) := by
  cases x with | mk a1 b1 =>
  cases y with | mk a2 b2 =>
  have hbrahma := brahma_zsqrt2 a1 b1 a2 b2
  simp only [Pos] at hx hy
  rcases hx with ⟨ha1, hb1, hp1⟩ | ⟨ha1, hb1, h1⟩ | ⟨ha1, hb1, h1⟩
  · exact pos_mul_quad_left ha1 hb1 hp1 hy
  · rcases hy with ⟨ha2, hb2, hp2⟩ | ⟨ha2, hb2, h2⟩ | ⟨ha2, hb2, h2⟩
    · rw [mul_comm]
      exact pos_mul_quad_left ha2 hb2 hp2 (Or.inr (Or.inl ⟨ha1, hb1, h1⟩))
    · right; left
      simp only [mul_a, mul_b]
      have hA : a1 * a2 + 2 * b1 * b2 > 0 := by
        have p1 := Int.mul_pos ha1 ha2
        have p2 : (-b1) * (-b2) > 0 := Int.mul_pos (by omega) (by omega)
        rw [Int.neg_mul_neg] at p2
        have p3 : 2 * b1 * b2 = 2 * (b1 * b2) := Int.mul_assoc 2 b1 b2
        omega
      have hB : a1 * b2 + b1 * a2 < 0 := by
        have n1 := Int.mul_neg_of_pos_of_neg ha1 hb2
        have n2 := Int.mul_neg_of_neg_of_pos hb1 ha2; omega
      have hN := Int.mul_pos (by omega : a1 * a1 - 2 * b1 * b1 > 0) (by omega : a2 * a2 - 2 * b2 * b2 > 0)
      exact ⟨hA, hB, by omega⟩
    · exact pos_mul_pm_mp ha1 hb1 h1 ha2 hb2 h2
  · rcases hy with ⟨ha2, hb2, hp2⟩ | ⟨ha2, hb2, h2⟩ | ⟨ha2, hb2, h2⟩
    · rw [mul_comm]
      exact pos_mul_quad_left ha2 hb2 hp2 (Or.inr (Or.inr ⟨ha1, hb1, h1⟩))
    · rw [mul_comm]
      exact pos_mul_pm_mp ha2 hb2 h2 ha1 hb1 h1
    · right; left
      simp only [mul_a, mul_b]
      have hA : a1 * a2 + 2 * b1 * b2 > 0 := by
        have p1 : (-a1) * (-a2) > 0 := Int.mul_pos (by omega) (by omega)
        rw [Int.neg_mul_neg] at p1
        have p2 := two_mul_pos_prod hb1 hb2; omega
      have hB : a1 * b2 + b1 * a2 < 0 := by
        have n1 := Int.mul_neg_of_neg_of_pos ha1 hb2
        have n2 := Int.mul_neg_of_pos_of_neg hb1 ha2; omega
      have hN : (a1 * a1 - 2 * b1 * b1) * (a2 * a2 - 2 * b2 * b2) > 0 := by
        have p := Int.mul_pos (by omega : -(a1 * a1 - 2 * b1 * b1) > 0)
                              (by omega : -(a2 * a2 - 2 * b2 * b2) > 0)
        rw [Int.neg_mul_neg] at p; exact p
      exact ⟨hA, hB, by omega⟩

theorem conj_add (x y : ZSqrt2) : (x + y).conj = x.conj + y.conj := by
  apply ext <;> simp <;> omega

theorem conj_sub (x y : ZSqrt2) : (x - y).conj = x.conj - y.conj := by
  apply ext <;> simp <;> omega

theorem conj_mul (x y : ZSqrt2) : (x * y).conj = x.conj * y.conj := by
  apply ext <;> simp
  · have h1 : 2 * (-x.b) * (-y.b) = 2 * ((-x.b) * (-y.b)) := Int.mul_assoc _ _ _
    rw [h1, Int.neg_mul_neg, ← Int.mul_assoc]
  · rw [Int.mul_neg, Int.neg_mul]; omega

theorem conj_ofInt (m : Int) : (ofInt m).conj = ofInt m := by apply ext <;> simp

def chebZSqrt2 : Nat → ZSqrt2 → ZSqrt2
  | 0, _ => ofInt 2
  | 1, x => x
  | n + 2, x => x * chebZSqrt2 (n + 1) x - chebZSqrt2 n x

def IsPiRationalZSqrt2 (x : ZSqrt2) : Prop :=
  ∃ n : Nat, n ≥ 1 ∧ (chebZSqrt2 n x = ofInt 2 ∨ chebZSqrt2 n x = ofInt (-2))

def IsPiRationalSqZSqrt2 (u : ZSqrt2) : Prop :=
  ∃ n : Nat, n ≥ 1 ∧ chebZSqrt2 n (u - ofInt 2) = ofInt 2

theorem conj_chebZSqrt2 (n : Nat) (x : ZSqrt2) :
    (chebZSqrt2 n x).conj = chebZSqrt2 n x.conj := by
  match n with
  | 0 => exact conj_ofInt 2
  | 1 => rfl
  | k + 2 =>
    have ih1 := conj_chebZSqrt2 (k + 1) x
    have ih0 := conj_chebZSqrt2 k x
    simp only [chebZSqrt2, conj_sub, conj_mul, ih1, ih0]

theorem chebZSqrt2_neg (n : Nat) (x : ZSqrt2) :
    chebZSqrt2 n (-x) = ofInt ((-1) ^ n) * chebZSqrt2 n x := by
  match n with
  | 0 => apply ext <;> simp [chebZSqrt2]
  | 1 => apply ext <;> simp [chebZSqrt2]
  | k + 2 =>
    have ih1 := chebZSqrt2_neg (k + 1) x
    have ih0 := chebZSqrt2_neg k x
    simp only [chebZSqrt2, ih1, ih0]
    have hp1 : (-1 : Int) ^ (k + 1) = -((-1 : Int) ^ k) := by rw [Int.pow_succ]; omega
    have hp2 : (-1 : Int) ^ (k + 2) = (-1) ^ k := by rw [Int.pow_succ, hp1]; omega
    rw [hp1, hp2]
    cases x with | mk xa xb =>
    cases (chebZSqrt2 (k + 1) ⟨xa, xb⟩) with | mk c1a c1b =>
    cases (chebZSqrt2 k ⟨xa, xb⟩) with | mk c0a c0b =>
    apply ext <;> simp only [mul_a, mul_b, sub_a, sub_b, neg_a, neg_b, ofInt_a, ofInt_b,
                             Int.mul_zero, Int.zero_mul, Int.add_zero]
    · have h1 : (-xa) * (-((-1) ^ k) * c1a) = (-1) ^ k * (xa * c1a) := by
        rw [Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; ac_rfl
      have h2 : 2 * (-xb) * (-((-1) ^ k) * c1b) = (-1) ^ k * (2 * xb * c1b) := by
        rw [Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; ac_rfl
      rw [Int.mul_sub, Int.mul_add]; omega
    · have h1 : (-xa) * (-((-1) ^ k) * c1b) = (-1) ^ k * (xa * c1b) := by
        rw [Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; ac_rfl
      have h2 : (-xb) * (-((-1) ^ k) * c1a) = (-1) ^ k * (xb * c1a) := by
        rw [Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]; ac_rfl
      rw [Int.mul_sub, Int.mul_add]; omega

/-- Strict monotonic escape of `C_n(y)` above `2` for any `y ∈ Z[sqrt(2)]` with `y > 2`. -/
theorem chebZSqrt2_escape_pos (y : ZSqrt2) (hy : Pos (y - ofInt 2)) :
    ∀ n : Nat, Pos (chebZSqrt2 (n + 1) y - chebZSqrt2 n y) ∧
               Pos (chebZSqrt2 (n + 1) y - ofInt 2) := by
  intro n
  induction n with
  | zero => exact ⟨hy, hy⟩
  | succ k ih =>
    rcases ih with ⟨hstep, hgt2⟩
    have hCk_pos : Pos (chebZSqrt2 (k + 1) y) := by
      have hsum : chebZSqrt2 (k + 1) y = (chebZSqrt2 (k + 1) y - ofInt 2) + ofInt 2 := by
        apply ext <;> simp
      rw [hsum]
      exact pos_add hgt2 (Or.inl ⟨by decide, by decide, Or.inl (by decide)⟩)
    have hstep_next : Pos (chebZSqrt2 (k + 2) y - chebZSqrt2 (k + 1) y) := by
      have hid : chebZSqrt2 (k + 2) y - chebZSqrt2 (k + 1) y =
          (y - ofInt 2) * chebZSqrt2 (k + 1) y + (chebZSqrt2 (k + 1) y - chebZSqrt2 k y) := by
        simp only [chebZSqrt2]
        apply ext <;> simp only [add_a, add_b, sub_a, sub_b, mul_a, mul_b, ofInt_a, ofInt_b,
                                 Int.sub_zero, Int.sub_mul] <;> omega
      rw [hid]
      exact pos_add (pos_mul hy hCk_pos) hstep
    have hgt2_next : Pos (chebZSqrt2 (k + 2) y - ofInt 2) := by
      have hid : chebZSqrt2 (k + 2) y - ofInt 2 =
          (chebZSqrt2 (k + 2) y - chebZSqrt2 (k + 1) y) + (chebZSqrt2 (k + 1) y - ofInt 2) := by
        apply ext <;> simp <;> omega
      rw [hid]
      exact pos_add hstep_next hgt2
    exact ⟨hstep_next, hgt2_next⟩

/-- General Galois-Conjugate `> 2` Escape Obstruction Theorem (positive conjugate branch):
    for any `x ∈ Z[sqrt(2)]`, if `sigma(x) > 2`, then `x` cannot be pi-rational. -/
theorem not_piRationalZSqrt2_of_conj_gt_two {x : ZSqrt2}
    (hgt : Pos (x.conj - ofInt 2)) : ¬ IsPiRationalZSqrt2 x := by
  intro ⟨n, hn, hcheb⟩
  match n with
  | 0 => omega
  | k + 1 =>
    have ⟨_, hpos⟩ := chebZSqrt2_escape_pos x.conj hgt k
    have hconj : chebZSqrt2 (k + 1) x.conj = ofInt 2 ∨ chebZSqrt2 (k + 1) x.conj = ofInt (-2) := by
      rw [← conj_chebZSqrt2]
      rcases hcheb with h | h
      · left; rw [h, conj_ofInt]
      · right; rw [h, conj_ofInt]
    rcases hconj with h | h
    · rw [h] at hpos
      exact pos_ne_zero hpos (by apply ext <;> simp)
    · rw [h] at hpos
      rcases hpos with ⟨ha, _, _⟩ | ⟨ha, _, _⟩ | ⟨_, hb, _⟩ <;> simp at *

/-- General Galois-Conjugate `< -2` Escape Obstruction Theorem (negative conjugate branch):
    for any `x ∈ Z[sqrt(2)]`, if `sigma(x) < -2`, then `x` cannot be pi-rational. -/
theorem not_piRationalZSqrt2_of_conj_lt_neg_two {x : ZSqrt2}
    (hlt : Pos ((-x).conj - ofInt 2)) : ¬ IsPiRationalZSqrt2 x := by
  intro ⟨n, hn, hcheb⟩
  have hneg_pi : IsPiRationalZSqrt2 (-x) := by
    refine ⟨n, hn, ?_⟩
    rw [chebZSqrt2_neg]
    rcases neg_one_pow_cases n with hs | hs <;> rcases hcheb with hc | hc
    · left; rw [hs, hc]; rfl
    · right; rw [hs, hc]; rfl
    · right; rw [hs, hc]; rfl
    · left; rw [hs, hc]; rfl
  exact not_piRationalZSqrt2_of_conj_gt_two hlt hneg_pi

/-- General Degree-4 Galois-Conjugate `> 4` Escape Obstruction for squared cosines `u = t^2 ∈ Z[sqrt(2)]`:
    if `sigma(u) > 4`, then `u` cannot be pi-rational. -/
theorem not_piRationalSqZSqrt2_of_conj_gt_four {u : ZSqrt2}
    (hgt : Pos (u.conj - ofInt 4)) : ¬ IsPiRationalSqZSqrt2 u := by
  intro ⟨n, hn, hcheb⟩
  have hgt' : Pos ((u - ofInt 2).conj - ofInt 2) := by
    have heq : (u - ofInt 2).conj - ofInt 2 = u.conj - ofInt 4 := by
      apply ext <;> simp <;> omega
    rw [heq]; exact hgt
  exact not_piRationalZSqrt2_of_conj_gt_two hgt' ⟨n, hn, Or.inl hcheb⟩

/-- Certified Degree-2 Monic Galois-Escape Witness:
    `t = -1 + sqrt(2) ∈ (-2, 2)` satisfies monic `t^2 + 2t - 1 = 0`,
    yet its Galois conjugate `-1 - sqrt(2) < -2` forces `¬ IsPiRationalZSqrt2 t`. -/
def monicDeg2Witness : ZSqrt2 := ⟨-1, 1⟩

theorem monicDeg2Witness_minpoly :
    monicDeg2Witness * monicDeg2Witness + ofInt 2 * monicDeg2Witness - one = zero := rfl

theorem monicDeg2Witness_in_interval :
    Pos (monicDeg2Witness - ofInt (-2)) ∧ Pos (ofInt 2 - monicDeg2Witness) := by
  constructor
  · exact Or.inl ⟨by decide, by decide, Or.inl (by decide)⟩
  · exact Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)

theorem monicDeg2Witness_pi_defect : ¬ IsPiRationalZSqrt2 monicDeg2Witness := by
  apply not_piRationalZSqrt2_of_conj_lt_neg_two
  exact Or.inr (Or.inr ⟨by decide, by decide, by decide⟩)

/-- Certified Degree-4 Monic Galois-Escape Witness:
    `u = t^2 = 3 - sqrt(2) ∈ (0, 4)` satisfies monic `u^2 - 6u + 7 = 0` (`t^4 - 6t^2 + 7 = 0`),
    yet its Galois conjugate `3 + sqrt(2) > 4` forces `¬ IsPiRationalSqZSqrt2 u`. -/
def monicDeg4Witness : ZSqrt2 := ⟨3, -1⟩

theorem monicDeg4Witness_minpoly :
    monicDeg4Witness * monicDeg4Witness - ofInt 6 * monicDeg4Witness + ofInt 7 = zero := rfl

theorem monicDeg4Witness_in_interval :
    Pos monicDeg4Witness ∧ Pos (ofInt 4 - monicDeg4Witness) := by
  constructor
  · exact Or.inr (Or.inl ⟨by decide, by decide, by decide⟩)
  · exact Or.inl ⟨by decide, by decide, Or.inl (by decide)⟩

theorem monicDeg4Witness_pi_defect : ¬ IsPiRationalSqZSqrt2 monicDeg4Witness := by
  apply not_piRationalSqZSqrt2_of_conj_gt_four
  exact Or.inr (Or.inr ⟨by decide, by decide, by decide⟩)

end ZSqrt2

end PiDichotomy.Chebyshev
