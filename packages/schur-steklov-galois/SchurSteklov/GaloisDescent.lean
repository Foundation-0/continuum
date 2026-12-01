/-
SchurSteklov/GaloisDescent.lean
Part B1: Pure-Init Lean 4.36.0 proof of the Niven-Chebyshev Finiteness Classification
and the COMPLETE algebraic Schur-complement rationality iff over any torsion-free
commutative ring containing a primitive (2M)-th root of unity:
  - A rational x = p/q has exact Chebyshev order M (C_M(x) = 2 and C_k(x) != 2 for 1 <= k < M)
    iff q = 1 and M in {1, 2, 3, 4, 6}, i.e. N = 2M in {2, 4, 6, 8, 12}.
  - For ANY torsion-free CRing R with primitive (2M)-th root zeta (zeta^M = -1, xi = zeta^2)
    and odd-harmonic couplings c_j satisfying (1 - r_j)^2 * c_j = -4 * r_j:
      * Every entry of the exact M x M Schur complement matrix S_{2M} is rational in R
        IF AND ONLY IF M in {1, 2, 3, 4, 6} (N in {2, 4, 6, 8, 12}), with N = 12 unique max.
      * Every odd-harmonic coupling c_j of A_{2M} is rational in R
        IF AND ONLY IF M in {1, 2, 3} (N in {2, 4, 6}).
      * Strict nontrivial Galois descent (S_{2M} rational while A_{2M} irrational)
        occurs IF AND ONLY IF M in {4, 6} (N in {8, 12}).
  (The standard analytic specialization R = C, zeta = exp(i*pi/M) identifies
   c_j = csc^2(pi*(2j+1)/(2M)) and xi^k + xi^{-k} = 2*cos(2*pi*k/M).)

Pure Init Lean 4.36.0 ([propext, Quot.sound] only — zero Mathlib, zero Classical.choice).
-/

import SchurSteklov.PolyIdentity

namespace SchurSteklov.GaloisDescent

open SchurSteklov.PolyIdentity

/-- Integer power x^n. -/
def ipow (x : Int) : Nat → Int
  | 0 => 1
  | n + 1 => ipow x n * x

/-- Homogenized monic Chebyshev polynomial C_n^hom(p, q) = q^n * C_n(p/q)
    where C_0(x) = 2, C_1(x) = x, C_{n+2}(x) = x * C_{n+1}(x) - C_n(x)
    (so C_n(2 cos theta) = 2 cos(n theta)). -/
def chebHom : Nat → Int → Int → Int
  | 0, _, _ => 2
  | 1, p, _ => p
  | n + 2, p, q => p * chebHom (n + 1) p q - q * q * chebHom n p q

/-- Monic Chebyshev polynomial evaluated at an integer p: C_n(p) = C_n^hom(p, 1). -/
def cheb (n : Nat) (p : Int) : Int := chebHom n p 1

/-- Exact Chebyshev order M for a rational x = p/q (in lowest terms):
    C_M(p/q) = 2 and C_k(p/q) != 2 for every 1 <= k < M. -/
def ExactChebOrder (M : Nat) (p : Int) (q : Nat) : Prop :=
  1 ≤ M ∧
  chebHom M p (q : Int) = 2 * ipow (q : Int) M ∧
  ∀ k : Nat, 1 ≤ k → k < M → chebHom k p (q : Int) ≠ 2 * ipow (q : Int) k

/-- A positive integer M admits a rational of exact Chebyshev order M. -/
def HasRationalChebOrder (M : Nat) : Prop :=
  ∃ p : Int, ∃ q : Nat, 0 < q ∧ Nat.Coprime p.natAbs q ∧ ExactChebOrder M p q

/-! ### Step 1: Monic Rational Root Theorem for Chebyshev Polynomials -/

theorem ipow_natAbs (p : Int) (n : Nat) : (ipow p n).natAbs = p.natAbs ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ipow, Int.natAbs_mul, ih, Nat.pow_succ]

theorem ipow_one (n : Nat) : ipow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ipow, ih]
    rfl

/-- Key congruence: for every n >= 1, q divides C_n^hom(p, q) - p^n. -/
theorem chebHom_sub_pow_dvd (n : Nat) (hn : 1 ≤ n) (p q : Int) :
    ∃ k : Int, chebHom n p q - ipow p n = q * k := by
  have hpair : ∀ m : Nat,
      (∃ k1 : Int, chebHom (m + 1) p q - ipow p (m + 1) = q * k1) ∧
      (∃ k2 : Int, chebHom (m + 2) p q - ipow p (m + 2) = q * k2) := by
    intro m
    induction m with
    | zero =>
      constructor
      · refine ⟨0, ?_⟩
        simp only [chebHom, ipow, Int.one_mul, Int.mul_zero, Int.sub_self]
      · refine ⟨-2 * q, ?_⟩
        simp only [chebHom, ipow, Int.one_mul]
        have h1 : q * (-2 * q) = -(q * q * 2) := by
          have h2 : q * (2 * q) = q * q * 2 := by
            rw [← Int.mul_assoc, Int.mul_comm q 2, Int.mul_assoc, Int.mul_comm 2 (q * q)]
          have hneg : -2 * q = -(2 * q) := Int.neg_mul 2 q
          rw [hneg, Int.mul_neg, h2]
        rw [h1, Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_comm (p * p) (-(q * q * 2)),
            Int.add_assoc, Int.add_right_neg, Int.add_zero]
    | succ m ih =>
      obtain ⟨_, ⟨k2, hk2⟩⟩ := ih
      refine ⟨⟨k2, hk2⟩, ?_⟩
      refine ⟨p * k2 - q * chebHom (m + 1) p q, ?_⟩
      have hrec : chebHom (m + 3) p q - ipow p (m + 3) =
          p * (chebHom (m + 2) p q - ipow p (m + 2)) - q * q * chebHom (m + 1) p q := by
        show (p * chebHom (m + 2) p q - q * q * chebHom (m + 1) p q) - ipow p (m + 2) * p =
             p * (chebHom (m + 2) p q - ipow p (m + 2)) - q * q * chebHom (m + 1) p q
        have hmul : ipow p (m + 2) * p = p * ipow p (m + 2) := Int.mul_comm _ _
        rw [hmul]
        simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
        rw [Int.add_assoc (p * chebHom (m + 2) p q),
            Int.add_comm (-(q * q * chebHom (m + 1) p q)) (-(p * ipow p (m + 2))),
            ← Int.add_assoc]
      rw [hrec, hk2]
      have h1 : p * (q * k2) = q * (p * k2) := by
        rw [← Int.mul_assoc, Int.mul_comm p q, Int.mul_assoc]
      have h2 : q * q * chebHom (m + 1) p q = q * (q * chebHom (m + 1) p q) := Int.mul_assoc _ _ _
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]
      rw [h1, h2]
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m => exact (hpair m).1

/-- Elementary coprime-power lemma in pure Init:
    gcd(a, q) = 1 implies gcd(a^n, q) = 1. -/
theorem coprime_pow_left (a q : Nat) (h : Nat.Coprime a q) (n : Nat) :
    Nat.Coprime (a ^ n) q := by
  induction n with
  | zero =>
    show Nat.gcd 1 q = 1
    exact Nat.gcd_one_left q
  | succ n ih =>
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_left ih h

/-- Monic Chebyshev Rational-Root Integrality:
    If gcd(|p|, q) = 1, q > 0, M >= 1, and C_M^hom(p, q) = 2 * q^M, then q = 1! -/
theorem cheb_root_is_integer (M : Nat) (hM : 1 ≤ M) (p : Int) (q : Nat)
    (_hq : 0 < q) (hcop : Nat.Coprime p.natAbs q)
    (heq : chebHom M p (q : Int) = 2 * ipow (q : Int) M) :
    q = 1 := by
  obtain ⟨k, hk⟩ := chebHom_sub_pow_dvd M hM p (q : Int)
  -- Since M >= 1, ipow q M = q * ipow q (M - 1)
  have hqpow : ipow (q : Int) M = (q : Int) * ipow (q : Int) (M - 1) := by
    cases M with
    | zero => exact absurd hM (by decide)
    | succ m =>
      simp only [ipow, Nat.add_sub_cancel]
      exact Int.mul_comm _ _
  have hpdvd : ipow p M = (q : Int) * (2 * ipow (q : Int) (M - 1) - k) := by
    have h1 : ipow p M = chebHom M p (q : Int) - (q : Int) * k := by omega
    rw [h1, heq, hqpow]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_comm, Int.mul_left_comm]
  have hnat : p.natAbs ^ M = q * (2 * ipow (q : Int) (M - 1) - k).natAbs := by
    have habs := congrArg Int.natAbs hpdvd
    rw [ipow_natAbs, Int.natAbs_mul, Int.natAbs_natCast] at habs
    exact habs
  have hdvd : q ∣ p.natAbs ^ M := ⟨(2 * ipow (q : Int) (M - 1) - k).natAbs, hnat⟩
  have hcopM : Nat.Coprime (p.natAbs ^ M) q := coprime_pow_left p.natAbs q hcop M
  have hgcd : Nat.gcd (p.natAbs ^ M) q = 1 := hcopM
  have hdvd1 : q ∣ 1 := by
    rw [← hgcd]
    exact Nat.dvd_gcd hdvd (Nat.dvd_refl q)
  exact Nat.eq_one_of_dvd_one hdvd1

/-! ### Step 2: Strict Growth Outside [-2, 2] -/

theorem cheb_step (n : Nat) (p : Int) :
    cheb (n + 2) p = p * cheb (n + 1) p - cheb n p := by
  simp only [cheb, chebHom, Int.one_mul]

/-- For p >= 3, C_n(p) is strictly increasing with C_0(p) = 2 < C_1(p) = p. -/
theorem cheb_strict_mono_ge_three (p : Int) (hp : 3 ≤ p) (n : Nat) :
    2 ≤ cheb n p ∧ cheb n p < cheb (n + 1) p := by
  induction n with
  | zero =>
    simp only [cheb, chebHom]
    exact ⟨by omega, by omega⟩
  | succ n ih =>
    obtain ⟨hge2, hlt⟩ := ih
    constructor
    · omega
    · rw [cheb_step]
      have hmul : 3 * cheb (n + 1) p ≤ p * cheb (n + 1) p := by
        have hnonneg : 0 ≤ cheb (n + 1) p := by omega
        have hdiff : 0 ≤ (p - 3) * cheb (n + 1) p := Int.mul_nonneg (by omega) hnonneg
        have hexp : (p - 3) * cheb (n + 1) p = p * cheb (n + 1) p - 3 * cheb (n + 1) p := by
          simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
        omega
      omega

theorem cheb_ge_three_of_ge_three (p : Int) (hp : 3 ≤ p) (n : Nat) (hn : 1 ≤ n) :
    3 ≤ cheb n p := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    have h := cheb_strict_mono_ge_three p hp m
    omega

/-- Parity of Chebyshev polynomials: C_n(-p) = (-1)^n * C_n(p). -/
theorem cheb_neg (p : Int) (n : Nat) :
    cheb n (-p) = if n % 2 = 0 then cheb n p else -(cheb n p) := by
  have hpair : ∀ m : Nat,
      (cheb m (-p) = if m % 2 = 0 then cheb m p else -(cheb m p)) ∧
      (cheb (m + 1) (-p) = if (m + 1) % 2 = 0 then cheb (m + 1) p else -(cheb (m + 1) p)) := by
    intro m
    induction m with
    | zero =>
      constructor
      · rfl
      · simp only [cheb, chebHom]; rfl
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      refine ⟨ih1, ?_⟩
      rw [cheb_step, ih0, ih1]
      cases Nat.decEq (m % 2) 0 with
      | isTrue he =>
        have he1 : (m + 1) % 2 ≠ 0 := by omega
        have he2 : (m + 2) % 2 = 0 := by omega
        simp only [he, he1, he2, ↓reduceIte]
        rw [cheb_step, Int.neg_mul, Int.mul_neg, Int.neg_neg]
      | isFalse he =>
        have he1 : (m + 1) % 2 = 0 := by omega
        have he2 : (m + 2) % 2 ≠ 0 := by omega
        simp only [he, he1, he2, ↓reduceIte]
        rw [cheb_step, Int.neg_mul]
        omega
  exact (hpair n).1

theorem cheb_ne_two_of_le_neg_three (p : Int) (hp : p ≤ -3) (n : Nat) (hn : 1 ≤ n) :
    cheb n p ≠ 2 := by
  have hpos : 3 ≤ cheb n (-p) := cheb_ge_three_of_ge_three (-p) (by omega) n hn
  have hneg := cheb_neg p n
  cases Nat.decEq (n % 2) 0 with
  | isTrue he =>
    simp only [he, ↓reduceIte] at hneg
    omega
  | isFalse he =>
    simp only [he, ↓reduceIte] at hneg
    omega

/-! ### Step 3: Exact Niven-Chebyshev Finiteness Classification -/

/-- Exact period checks for all five integers p in {-2, -1, 0, 1, 2}. -/
theorem cheb_small_values :
    (cheb 1 2 = 2) ∧
    (cheb 1 (-2) = -2 ∧ cheb 2 (-2) = 2) ∧
    (cheb 1 (-1) = -1 ∧ cheb 2 (-1) = -1 ∧ cheb 3 (-1) = 2) ∧
    (cheb 1 0 = 0 ∧ cheb 2 0 = -2 ∧ cheb 3 0 = 0 ∧ cheb 4 0 = 2) ∧
    (cheb 1 1 = 1 ∧ cheb 2 1 = -1 ∧ cheb 3 1 = -2 ∧ cheb 4 1 = -1 ∧
     cheb 5 1 = 1 ∧ cheb 6 1 = 2) :=
  ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Theorem B1.1 (Niven-Chebyshev Finiteness Classification):
    Any rational p/q (in lowest terms, q > 0) of exact Chebyshev order M satisfies:
      q = 1,  -2 <= p <= 2,  and  M in {1, 2, 3, 4, 6} (i.e. N = 2M in {2, 4, 6, 8, 12}),
    with exact correspondence p = 2 -> M = 1, p = -2 -> M = 2, p = -1 -> M = 3,
    p = 0 -> M = 4, p = 1 -> M = 6. -/
theorem niven_chebyshev_finiteness (M : Nat) (p : Int) (q : Nat)
    (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q) (hord : ExactChebOrder M p q) :
    q = 1 ∧ (-2 ≤ p ∧ p ≤ 2) ∧ (M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 6) := by
  obtain ⟨hM1, hroot, hmin⟩ := hord
  have hq1 : q = 1 := cheb_root_is_integer M hM1 p q hq hcop hroot
  subst hq1
  have hcm : cheb M p = 2 := by
    have h : chebHom M p 1 = 2 * ipow 1 M := hroot
    rw [ipow_one, Int.mul_one] at h
    exact h
  have hcmin : ∀ k : Nat, 1 ≤ k → k < M → cheb k p ≠ 2 := by
    intro k hk1 hkM
    have h : chebHom k p 1 ≠ 2 * ipow 1 k := hmin k hk1 hkM
    rw [ipow_one, Int.mul_one] at h
    exact h
  have hge : -2 ≤ p := by
    cases Int.decLe p (-3) with
    | isTrue hlt => exact absurd hcm (cheb_ne_two_of_le_neg_three p hlt M hM1)
    | isFalse hnot => omega
  have hle : p ≤ 2 := by
    cases Int.decLe 3 p with
    | isTrue hgt =>
      have h3 := cheb_ge_three_of_ge_three p hgt M hM1
      omega
    | isFalse hnot => omega
  refine ⟨rfl, ⟨hge, hle⟩, ?_⟩
  have hcases : p = -2 ∨ p = -1 ∨ p = 0 ∨ p = 1 ∨ p = 2 := by
    cases Int.decEq p (-2) with
    | isTrue h => exact Or.inl h
    | isFalse h1 =>
      cases Int.decEq p (-1) with
      | isTrue h => exact Or.inr (Or.inl h)
      | isFalse h2 =>
        cases Int.decEq p 0 with
        | isTrue h => exact Or.inr (Or.inr (Or.inl h))
        | isFalse h3 =>
          cases Int.decEq p 1 with
          | isTrue h => exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          | isFalse h4 => exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · -- p = -2 -> M = 2
    cases Nat.decEq M 1 with
    | isTrue h1 => subst h1; exact absurd hcm (by decide)
    | isFalse h1 =>
      cases Nat.decEq M 2 with
      | isTrue h2 => exact Or.inr (Or.inl h2)
      | isFalse h2 => exact absurd (by rfl : cheb 2 (-2) = 2) (hcmin 2 (by omega) (by omega))
  · -- p = -1 -> M = 3
    cases Nat.decEq M 1 with
    | isTrue h1 => subst h1; exact absurd hcm (by decide)
    | isFalse h1 =>
      cases Nat.decEq M 2 with
      | isTrue h2 => subst h2; exact absurd hcm (by decide)
      | isFalse h2 =>
        cases Nat.decEq M 3 with
        | isTrue h3 => exact Or.inr (Or.inr (Or.inl h3))
        | isFalse h3 => exact absurd (by rfl : cheb 3 (-1) = 2) (hcmin 3 (by omega) (by omega))
  · -- p = 0 -> M = 4
    cases Nat.decEq M 1 with
    | isTrue h1 => subst h1; exact absurd hcm (by decide)
    | isFalse h1 =>
      cases Nat.decEq M 2 with
      | isTrue h2 => subst h2; exact absurd hcm (by decide)
      | isFalse h2 =>
        cases Nat.decEq M 3 with
        | isTrue h3 => subst h3; exact absurd hcm (by decide)
        | isFalse h3 =>
          cases Nat.decEq M 4 with
          | isTrue h4 => exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
          | isFalse h4 => exact absurd (by rfl : cheb 4 0 = 2) (hcmin 4 (by omega) (by omega))
  · -- p = 1 -> M = 6
    cases Nat.decEq M 1 with
    | isTrue h1 => subst h1; exact absurd hcm (by decide)
    | isFalse h1 =>
      cases Nat.decEq M 2 with
      | isTrue h2 => subst h2; exact absurd hcm (by decide)
      | isFalse h2 =>
        cases Nat.decEq M 3 with
        | isTrue h3 => subst h3; exact absurd hcm (by decide)
        | isFalse h3 =>
          cases Nat.decEq M 4 with
          | isTrue h4 => subst h4; exact absurd hcm (by decide)
          | isFalse h4 =>
            cases Nat.decEq M 5 with
            | isTrue h5 => subst h5; exact absurd hcm (by decide)
            | isFalse h5 =>
              cases Nat.decEq M 6 with
              | isTrue h6 => exact Or.inr (Or.inr (Or.inr (Or.inr h6)))
              | isFalse h6 => exact absurd (by rfl : cheb 6 1 = 2) (hcmin 6 (by omega) (by omega))
  · -- p = 2 -> M = 1
    cases Nat.decEq M 1 with
    | isTrue h1 => exact Or.inl h1
    | isFalse h1 => exact absurd (by rfl : cheb 1 2 = 2) (hcmin 1 (by omega) (by omega))

/-- Theorem B1.2 (Complete IFF Characterization of Rational Chebyshev Orders):
    HasRationalChebOrder M  <->  M in {1, 2, 3, 4, 6} (i.e. N = 2M in {2, 4, 6, 8, 12}). -/
theorem galois_descent_iff_1_2_3_4_6 (M : Nat) :
    HasRationalChebOrder M ↔ (M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 6) := by
  constructor
  · intro ⟨p, q, hq, hcop, hord⟩
    exact (niven_chebyshev_finiteness M p q hq hcop hord).2.2
  · intro hM
    rcases hM with rfl | rfl | rfl | rfl | rfl
    · refine ⟨2, 1, by omega, by decide, by omega, rfl, ?_⟩
      intro k hk1 hklt; exact absurd hk1 (by omega)
    · refine ⟨-2, 1, by omega, by decide, by omega, rfl, ?_⟩
      intro k hk1 hklt
      have hk : k = 1 := by omega
      subst hk; decide
    · refine ⟨-1, 1, by omega, by decide, by omega, rfl, ?_⟩
      intro k hk1 hklt
      cases Nat.decEq k 1 with
      | isTrue h => subst h; decide
      | isFalse h1 =>
        have h2 : k = 2 := by omega
        subst h2; decide
    · refine ⟨0, 1, by omega, by decide, by omega, rfl, ?_⟩
      intro k hk1 hklt
      cases Nat.decEq k 1 with
      | isTrue h => subst h; decide
      | isFalse h1 =>
        cases Nat.decEq k 2 with
        | isTrue h => subst h; decide
        | isFalse h2 =>
          have h3 : k = 3 := by omega
          subst h3; decide
    · refine ⟨1, 1, by omega, by decide, by omega, rfl, ?_⟩
      intro k hk1 hklt
      cases Nat.decEq k 1 with
      | isTrue h => subst h; decide
      | isFalse h1 =>
        cases Nat.decEq k 2 with
        | isTrue h => subst h; decide
        | isFalse h2 =>
          cases Nat.decEq k 3 with
          | isTrue h => subst h; decide
          | isFalse h3 =>
            cases Nat.decEq k 4 with
            | isTrue h => subst h; decide
            | isFalse h4 =>
              have h5 : k = 5 := by omega
              subst h5; decide

/-- Theorem B1.3 (Even-Ring Form & Unique Maximality of N = 12 for Rational Chebyshev Orders):
    HasRationalChebOrder M implies 2*M in {2, 4, 6, 8, 12} and 2*M <= 12. -/
theorem galois_descent_even_n_max_12 (M : Nat) (h : HasRationalChebOrder M) :
    (2 * M = 2 ∨ 2 * M = 4 ∨ 2 * M = 6 ∨ 2 * M = 8 ∨ 2 * M = 12) ∧ 2 * M ≤ 12 := by
  have hm := (galois_descent_iff_1_2_3_4_6 M).mp h
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact ⟨Or.inl rfl, by decide⟩
  · exact ⟨Or.inr (Or.inl rfl), by decide⟩
  · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by decide⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), by decide⟩

/-- Theorem B1.4 (Chebyshev-Order Strict Descent Arithmetic Characterization):
    HasRationalChebOrder M ∧ ¬ HasRationalChebOrder (2*M)  <->  M in {4, 6} (N in {8, 12}).
    (See `strict_schur_galois_descent_iff_8_or_12` below for the full matrix-level iff
     connecting A_{2M} and S_{2M} directly in any torsion-free CRing.) -/
theorem strict_galois_descent_iff_8_or_12 (M : Nat) :
    (HasRationalChebOrder M ∧ ¬ HasRationalChebOrder (2 * M)) ↔ (M = 4 ∨ M = 6) := by
  rw [galois_descent_iff_1_2_3_4_6 M, galois_descent_iff_1_2_3_4_6 (2 * M)]
  constructor
  · intro ⟨hM, hnot2M⟩
    rcases hM with rfl | rfl | rfl | rfl | rfl
    · exact absurd (Or.inr (Or.inl rfl)) hnot2M
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hnot2M
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hnot2M
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h
    rcases h with rfl | rfl
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      intro h8
      rcases h8 with h | h | h | h | h <;> exact absurd h (by decide)
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
      intro h12
      rcases h12 with h | h | h | h | h <;> exact absurd h (by decide)

/-- Theorem B1.5 (Lowest-Terms Rational Reduction Bridge):
    For M >= 2, if a != 0, b > 0, and the reduced fraction of (2*(M+1)*a + 8*b)/((M+1)*a)
    has exact Chebyshev order M, then M in {2, 3, 4, 6}. -/
theorem schur_entry_s1_rational_forces_2_3_4_6 (M : Nat) (hM2 : 2 ≤ M)
    (a : Int) (b : Nat) (ha : a ≠ 0) (_hb : 0 < b)
    (hord_raw :
      let num : Int := 2 * ((M : Int) + 1) * a + 8 * (b : Int)
      let den : Int := ((M : Int) + 1) * a
      let denSign : Int := if 0 < den then 1 else -1
      let g : Nat := Nat.gcd num.natAbs den.natAbs
      ExactChebOrder M ((denSign * num) / (g : Int)) (den.natAbs / g)) :
    M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 6 := by
  let num : Int := 2 * ((M : Int) + 1) * a + 8 * (b : Int)
  let den : Int := ((M : Int) + 1) * a
  let denSign : Int := if 0 < den then 1 else -1
  let g : Nat := Nat.gcd num.natAbs den.natAbs
  have hden_ne : den ≠ 0 := by
    intro h0
    cases Int.mul_eq_zero.mp h0 with
    | inl hM0 => omega
    | inr ha0 => exact ha ha0
  have hden_pos : 0 < den.natAbs := Int.natAbs_pos.mpr hden_ne
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right num.natAbs hden_pos
  have hg_dvd_num : g ∣ num.natAbs := Nat.gcd_dvd_left num.natAbs den.natAbs
  have hg_dvd_den : g ∣ den.natAbs := Nat.gcd_dvd_right num.natAbs den.natAbs
  have hq_pos : 0 < den.natAbs / g := by
    obtain ⟨k, hk⟩ := hg_dvd_den
    have hk_pos : 0 < k := by
      cases k with
      | zero => omega
      | succ k' => exact Nat.zero_lt_succ k'
    rw [hk, Nat.mul_div_cancel_left k hg_pos]
    exact hk_pos
  have hsign_abs : (denSign * num).natAbs = num.natAbs := by
    cases Int.decLt 0 den with
    | isTrue hs =>
      have hds : denSign = 1 := by simp only [denSign, hs, ↓reduceIte]
      rw [hds, Int.one_mul]
    | isFalse hs =>
      have hds : denSign = -1 := by simp only [denSign, hs, ↓reduceIte]
      rw [hds, Int.neg_mul, Int.one_mul, Int.natAbs_neg]
  have hdiv_abs : ((denSign * num) / (g : Int)).natAbs = num.natAbs / g := by
    obtain ⟨k, hk⟩ := hg_dvd_num
    have hk' : (denSign * num).natAbs = g * k := by rw [hsign_abs, hk]
    have hex : ∃ m : Int, denSign * num = (g : Int) * m := by
      cases hval : (denSign * num) with
      | ofNat n =>
        rw [hval] at hk'
        refine ⟨(k : Int), ?_⟩
        have hnk : n = g * k := hk'
        rw [hnk]
        rfl
      | negSucc n =>
        rw [hval] at hk'
        refine ⟨-(k : Int), ?_⟩
        have hnk : n + 1 = g * k := hk'
        show -(Int.ofNat (n + 1)) = (g : Int) * -(k : Int)
        rw [hnk, Int.mul_neg]
        rfl
    obtain ⟨m, hm⟩ := hex
    have hgne : (g : Int) ≠ 0 := by omega
    rw [hm, Int.mul_ediv_cancel_left m hgne]
    have hmabs : g * m.natAbs = g * k := by
      calc g * m.natAbs
          = ((g : Int) * m).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
        _ = (denSign * num).natAbs := congrArg Int.natAbs hm.symm
        _ = g * k := hk'
    have hmeq : m.natAbs = k := Nat.eq_of_mul_eq_mul_left hg_pos hmabs
    rw [hk, Nat.mul_div_cancel_left k hg_pos, hmeq]
  have hcop_nat : Nat.Coprime (num.natAbs / g) (den.natAbs / g) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hcop : Nat.Coprime ((denSign * num) / (g : Int)).natAbs (den.natAbs / g) := by
    rw [hdiv_abs]
    exact hcop_nat
  have hfin := (niven_chebyshev_finiteness M ((denSign * num) / (g : Int)) (den.natAbs / g)
    hq_pos hcop hord_raw).2.2
  rcases hfin with rfl | rfl | rfl | rfl | rfl
  · exact absurd hM2 (by decide)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-! ### Step 4: Complete Algebraic Bridge from Matrix Schur Complement S_{2M} to Niven-Chebyshev -/

/-- Element x of a CRing R is rational (in the prime subfield Q) iff b * x = a * 1_R
    for some integer a and positive natural number b. -/
def IsRationalInRing {R : Type} (C : CRing R) (x : R) : Prop :=
  ∃ (a : Int) (b : Nat), 0 < b ∧ C.mul (ofNat C b) x = ofInt C a

/-- Monic Chebyshev polynomial evaluated in any CRing R:
    C_0(x) = 2, C_1(x) = x, C_{n+2}(x) = x * C_{n+1}(x) - C_n(x). -/
def chebCRing {R : Type} (C : CRing R) : Nat → R → R
  | 0, _ => ofInt C 2
  | 1, x => x
  | n + 2, x => rsub C (C.mul x (chebCRing C (n + 1) x)) (chebCRing C n x)

/-- Exact identity in any CRing: if u * uInv = 1, then C_n(u + uInv) = u^n + uInv^n. -/
theorem chebCRing_unit_sum {R : Type} (C : CRing R) (u uInv : R)
    (hinv : C.mul u uInv = C.one) (n : Nat) :
    chebCRing C n (C.add u uInv) = C.add (rpow C u n) (rpow C uInv n) := by
  have hpair : ∀ m : Nat,
      (chebCRing C m (C.add u uInv) = C.add (rpow C u m) (rpow C uInv m)) ∧
      (chebCRing C (m + 1) (C.add u uInv) = C.add (rpow C u (m + 1)) (rpow C uInv (m + 1))) := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp only [chebCRing, rpow]
        show C.add (C.add C.zero C.one) C.one = C.add C.one C.one
        rw [C.zero_add]
      · simp only [chebCRing, rpow, C.one_mul]
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      refine ⟨ih1, ?_⟩
      show rsub C (C.mul (C.add u uInv) (chebCRing C (m + 1) (C.add u uInv)))
                  (chebCRing C m (C.add u uInv)) =
           C.add (rpow C u (m + 2)) (rpow C uInv (m + 2))
      rw [ih1, ih0]
      simp only [rpow]
      have hcross1 : C.mul u (C.mul (rpow C uInv m) uInv) = rpow C uInv m := by
        rw [C.mul_comm (rpow C uInv m) uInv, ← C.mul_assoc, hinv, C.one_mul]
      have hcross2 : C.mul uInv (C.mul (rpow C u m) u) = rpow C u m := by
        rw [C.mul_comm (rpow C u m) u, ← C.mul_assoc, C.mul_comm uInv u, hinv, C.one_mul]
      have hu2 : C.mul u (C.mul (rpow C u m) u) = C.mul (C.mul (rpow C u m) u) u := C.mul_comm _ _
      have hui2 : C.mul uInv (C.mul (rpow C uInv m) uInv) = C.mul (C.mul (rpow C uInv m) uInv) uInv :=
        C.mul_comm _ _
      rw [right_distrib, C.left_distrib, C.left_distrib, hcross1, hcross2, hu2, hui2]
      simp only [rsub]
      have hcancel : ∀ a b c d : R,
          C.add (C.add (C.add a b) (C.add c d)) (C.neg (C.add c b)) = C.add a d := by
        intro a b c d
        rw [add_four C a b c d, C.add_comm b d, C.add_comm (C.add a c),
            add_four C d b a c, C.add_comm d a, C.add_comm b c,
            C.add_assoc, C.add_neg, add_zero]
      exact hcancel (C.mul (C.mul (rpow C u m) u) u) (rpow C uInv m)
                    (rpow C u m) (C.mul (C.mul (rpow C uInv m) uInv) uInv)
  exact (hpair n).1

/-- Scaling identity: if q * x = p * 1_R in CRing R, then q^n * C_n(x) = ofInt C (chebHom n p q). -/
theorem chebCRing_of_rational {R : Type} (C : CRing R) (x : R) (p : Int) (q : Nat)
    (hx : C.mul (ofNat C q) x = ofInt C p) (n : Nat) :
    C.mul (rpow C (ofNat C q) n) (chebCRing C n x) = ofInt C (chebHom n p (q : Int)) := by
  have hpair : ∀ m : Nat,
      (C.mul (rpow C (ofNat C q) m) (chebCRing C m x) = ofInt C (chebHom m p (q : Int))) ∧
      (C.mul (rpow C (ofNat C q) (m + 1)) (chebCRing C (m + 1) x) = ofInt C (chebHom (m + 1) p (q : Int))) := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp only [rpow, chebCRing, chebHom, C.one_mul]
      · simp only [rpow, chebCRing, chebHom, C.one_mul]
        exact hx
    | succ m ih =>
      obtain ⟨ih0, ih1⟩ := ih
      refine ⟨ih1, ?_⟩
      show C.mul (rpow C (ofNat C q) (m + 2))
                 (rsub C (C.mul x (chebCRing C (m + 1) x)) (chebCRing C m x)) =
           ofInt C (p * chebHom (m + 1) p (q : Int) - (q : Int) * (q : Int) * chebHom m p (q : Int))
      rw [mul_rsub, ofInt_sub, ofInt_mul, ofInt_mul, ofInt_mul]
      have hterm1 : C.mul (rpow C (ofNat C q) (m + 2)) (C.mul x (chebCRing C (m + 1) x)) =
          C.mul (ofInt C p) (ofInt C (chebHom (m + 1) p (q : Int))) := by
        show C.mul (C.mul (rpow C (ofNat C q) (m + 1)) (ofNat C q)) (C.mul x (chebCRing C (m + 1) x)) = _
        rw [C.mul_assoc, ← C.mul_assoc (ofNat C q) x, hx, C.mul_comm (ofInt C p),
            ← C.mul_assoc, ih1, C.mul_comm]
      have hterm2 : C.mul (rpow C (ofNat C q) (m + 2)) (chebCRing C m x) =
          C.mul (C.mul (ofInt C (q : Int)) (ofInt C (q : Int))) (ofInt C (chebHom m p (q : Int))) := by
        show C.mul (C.mul (C.mul (rpow C (ofNat C q) m) (ofNat C q)) (ofNat C q)) (chebCRing C m x) = _
        rw [C.mul_assoc (rpow C (ofNat C q) m), C.mul_comm (rpow C (ofNat C q) m),
            C.mul_assoc, ih0]
        rfl
      rw [hterm1, hterm2]
  exact (hpair n).1

/-- Helper: torsion-free nontrivial CRing has injective ofInt embedding. -/
theorem ofInt_injective_of_torsion_free {R : Type} (C : CRing R)
    (hone_ne_zero : C.one ≠ C.zero)
    (htf : ∀ n : Nat, 0 < n → ∀ z : R, C.mul (ofNat C n) z = C.zero → z = C.zero)
    (a b : Int) (heq : ofInt C a = ofInt C b) : a = b := by
  have hsub0 : ofInt C (a - b) = C.zero := by
    rw [ofInt_sub, heq]
    simp only [rsub, C.add_neg]
  cases Int.decEq (a - b) 0 with
  | isTrue h0 => omega
  | isFalse hne =>
    have hpos : 0 < (a - b).natAbs := Int.natAbs_pos.mpr hne
    have hmul0 : C.mul (ofNat C (a - b).natAbs) C.one = C.zero := by
      rw [mul_one]
      cases hval : (a - b) with
      | ofNat k =>
        rw [hval] at hsub0
        exact hsub0
      | negSucc k =>
        rw [hval] at hsub0
        have hneg0 : C.neg (ofNat C (k + 1)) = C.zero := hsub0
        have hnn := congrArg C.neg hneg0
        rw [neg_neg, neg_zero] at hnn
        exact hnn
    exact absurd (htf (a - b).natAbs hpos C.one hmul0) hone_ne_zero

/-- Helper: reduce a rational relation b * x = a * 1_R (b > 0) to lowest terms q * x = p * 1_R. -/
theorem rational_lowest_terms {R : Type} (C : CRing R)
    (htf : ∀ n : Nat, 0 < n → ∀ z : R, C.mul (ofNat C n) z = C.zero → z = C.zero)
    (x : R) (hx : IsRationalInRing C x) :
    ∃ (p : Int) (q : Nat), 0 < q ∧ Nat.Coprime p.natAbs q ∧ C.mul (ofNat C q) x = ofInt C p := by
  obtain ⟨a, b, hb, hbx⟩ := hx
  let g : Nat := Nat.gcd a.natAbs b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a.natAbs hb
  have hg_dvd_a : g ∣ a.natAbs := Nat.gcd_dvd_left a.natAbs b
  have hg_dvd_b : g ∣ b := Nat.gcd_dvd_right a.natAbs b
  let q : Nat := b / g
  have hq_pos : 0 < q := by
    obtain ⟨k, hk⟩ := hg_dvd_b
    have hk_pos : 0 < k := by cases k with | zero => omega | succ k' => exact Nat.zero_lt_succ k'
    show 0 < b / g
    rw [hk, Nat.mul_div_cancel_left k hg_pos]
    exact hk_pos
  have hbg : b = g * q := by
    obtain ⟨k, hk⟩ := hg_dvd_b
    show b = g * (b / g)
    rw [hk, Nat.mul_div_cancel_left k hg_pos]
  let p : Int := a / (g : Int)
  have hap : a = (g : Int) * p := by
    obtain ⟨k, hk⟩ := hg_dvd_a
    have hex : ∃ m : Int, a = (g : Int) * m := by
      cases hval : a with
      | ofNat n =>
        rw [hval] at hk
        refine ⟨(k : Int), ?_⟩
        have hnk : n = g * k := hk
        rw [hnk]; rfl
      | negSucc n =>
        rw [hval] at hk
        refine ⟨-(k : Int), ?_⟩
        have hnk : n + 1 = g * k := hk
        show -(Int.ofNat (n + 1)) = (g : Int) * -(k : Int)
        rw [hnk, Int.mul_neg]; rfl
    obtain ⟨m, hm⟩ := hex
    have hgne : (g : Int) ≠ 0 := by omega
    show a = (g : Int) * (a / (g : Int))
    rw [hm, Int.mul_ediv_cancel_left m hgne]
  have hp_abs : p.natAbs = a.natAbs / g := by
    have hmul_abs : g * p.natAbs = a.natAbs := by
      calc g * p.natAbs
          = ((g : Int) * p).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
        _ = a.natAbs := congrArg Int.natAbs hap.symm
    obtain ⟨k, hk⟩ := hg_dvd_a
    rw [hk] at hmul_abs ⊢
    rw [Nat.mul_div_cancel_left k hg_pos]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul_abs
  have hcop : Nat.Coprime p.natAbs q := by
    rw [hp_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hqx : C.mul (ofNat C q) x = ofInt C p := by
    have hdiff0 : C.mul (ofNat C g) (rsub C (C.mul (ofNat C q) x) (ofInt C p)) = C.zero := by
      rw [mul_rsub, ← C.mul_assoc, ← ofNat_mul, ← hbg, hbx]
      have hgp : C.mul (ofNat C g) (ofInt C p) = ofInt C a := by
        show C.mul (ofInt C (g : Int)) (ofInt C p) = ofInt C a
        rw [← ofInt_mul, ← hap]
      rw [hgp]
      simp only [rsub, C.add_neg]
    have hsub0 := htf g hg_pos _ hdiff0
    have hadd := congrArg (fun z => C.add z (ofInt C p)) hsub0
    simp only [rsub, C.zero_add] at hadd
    rw [C.add_assoc, neg_add, add_zero] at hadd
    exact hadd
  exact ⟨p, q, hq_pos, hcop, hqx⟩

/-- Key bridge theorem: if u is a primitive K-th root of unity in a torsion-free nontrivial CRing
    (u * uInv = 1, u^K = 1, 1 - u^d cancellative for 0 < d < K) and u + uInv is rational in R,
    then HasRationalChebOrder K! -/
theorem unit_sum_exact_cheb_order_of_rational {R : Type} (C : CRing R) (K : Nat) (hK : 1 ≤ K)
    (hone_ne_zero : C.one ≠ C.zero)
    (htf : ∀ n : Nat, 0 < n → ∀ z : R, C.mul (ofNat C n) z = C.zero → z = C.zero)
    (u uInv : R) (hinv : C.mul u uInv = C.one) (hpowK : rpow C u K = C.one)
    (hcancel : ∀ d : Nat, 0 < d → d < K →
      ∀ z : R, C.mul (rsub C C.one (rpow C u d)) z = C.zero → z = C.zero)
    (hrat : IsRationalInRing C (C.add u uInv)) :
    HasRationalChebOrder K := by
  obtain ⟨p, q, hq_pos, hcop, hqx⟩ := rational_lowest_terms C htf (C.add u uInv) hrat
  have hinvK : rpow C uInv K = C.one := by
    have h1 : C.mul (rpow C u K) (rpow C uInv K) = C.one := by
      rw [← mul_rpow, hinv, rpow_one_base]
    rw [hpowK, C.one_mul] at h1
    exact h1
  have hqpow_pos : ∀ n : Nat, 0 < q ^ n := fun n => Nat.pow_pos hq_pos
  have hqpow_eq : ∀ n : Nat, rpow C (ofNat C q) n = ofNat C (q ^ n) := by
    intro n
    induction n with
    | zero => exact (ofInt_one C).symm
    | succ n ih =>
      simp only [rpow, Nat.pow_succ]
      rw [ih, ofNat_mul]
  have hipow_eq : ∀ n : Nat, ipow (q : Int) n = ((q ^ n : Nat) : Int) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [ipow, Nat.pow_succ, Int.natCast_mul]
      rw [ih]
  refine ⟨p, q, hq_pos, hcop, hK, ?_, ?_⟩
  · -- chebHom K p q = 2 * ipow q K
    have h1 := chebCRing_of_rational C (C.add u uInv) p q hqx K
    rw [chebCRing_unit_sum C u uInv hinv K, hpowK, hinvK, hqpow_eq K] at h1
    have h2 : C.mul (ofNat C (q ^ K)) (C.add C.one C.one) = ofInt C (2 * ipow (q : Int) K) := by
      have htwo : C.add C.one C.one = ofInt C 2 := by
        show C.add C.one C.one = C.add (C.add C.zero C.one) C.one
        rw [C.zero_add]
      rw [htwo, hipow_eq K]
      show C.mul (ofInt C ((q ^ K : Nat) : Int)) (ofInt C 2) = _
      rw [← ofInt_mul, Int.mul_comm]
    rw [h2] at h1
    exact (ofInt_injective_of_torsion_free C hone_ne_zero htf _ _ h1).symm
  · -- For 1 <= k < K, chebHom k p q != 2 * ipow q k
    intro k hk1 hkK hbad
    have h1 := chebCRing_of_rational C (C.add u uInv) p q hqx k
    rw [chebCRing_unit_sum C u uInv hinv k, hqpow_eq k, hbad] at h1
    have h2 : ofInt C (2 * ipow (q : Int) k) = C.mul (ofNat C (q ^ k)) (ofInt C 2) := by
      rw [hipow_eq k]
      show ofInt C (2 * ((q ^ k : Nat) : Int)) = C.mul (ofInt C ((q ^ k : Nat) : Int)) (ofInt C 2)
      rw [← ofInt_mul, Int.mul_comm]
    rw [h2] at h1
    have hdiff0 : C.mul (ofNat C (q ^ k)) (rsub C (C.add (rpow C u k) (rpow C uInv k)) (ofInt C 2)) = C.zero := by
      rw [mul_rsub, h1]
      simp only [rsub, C.add_neg]
    have hsum2_sub := htf (q ^ k) (hqpow_pos k) _ hdiff0
    -- Multiply (u^k + uInv^k - 2) = 0 by u^k to get (1 - u^k)^2 = 0!
    have hsq0 : C.mul (rsub C C.one (rpow C u k)) (rsub C C.one (rpow C u k)) = C.zero := by
      have hmul := congrArg (C.mul (rpow C u k)) hsum2_sub
      rw [mul_zero] at hmul
      have hident : C.mul (rpow C u k) (rsub C (C.add (rpow C u k) (rpow C uInv k)) (ofInt C 2)) =
          C.mul (rsub C C.one (rpow C u k)) (rsub C C.one (rpow C u k)) := by
        rw [one_sub_sq, mul_rsub, C.left_distrib]
        have huu : C.mul (rpow C u k) (rpow C uInv k) = C.one := by
          rw [← mul_rpow, hinv, rpow_one_base]
        rw [huu]
        simp only [rsub]
        have hm2 : C.neg (C.mul (rpow C u k) (ofInt C 2)) = C.mul (ofInt C (-2)) (rpow C u k) := by
          rw [C.mul_comm (rpow C u k) (ofInt C 2), ← neg_mul, ← ofInt_neg]
        rw [hm2, C.add_comm (C.mul (rpow C u k) (rpow C u k)) C.one,
            C.add_assoc C.one (C.mul (rpow C u k) (rpow C u k)),
            C.add_comm (C.mul (rpow C u k) (rpow C u k)) (C.mul (ofInt C (-2)) (rpow C u k)),
            ← C.add_assoc]
      rw [hident] at hmul
      exact hmul
    have h1sub0 : rsub C C.one (rpow C u k) = C.zero := hcancel k hk1 hkK _ hsq0
    have hone0 : C.one = C.zero := by
      apply hcancel k hk1 hkK C.one
      rw [h1sub0, zero_mul]
    exact hone_ne_zero hone0

theorem one_sub_mul_one_add {R : Type} (C : CRing R) (a : R) :
    C.mul (rsub C C.one a) (C.add C.one a) = rsub C C.one (C.mul a a) := by
  simp only [rsub]
  rw [right_distrib, C.one_mul, C.left_distrib, neg_mul, mul_one, neg_mul,
      C.add_assoc C.one a, ← C.add_assoc a (C.neg a), C.add_neg, C.zero_add]

/-- Algebraic converse: for any primitive K-th root u in any CRing with K in {1, 2, 3, 4, 6},
    u + uInv is an exact integer in {2, -2, -1, 0, 1} respectively! -/
theorem unit_sum_int_of_order_1_2_3_4_6 {R : Type} (C : CRing R) (K : Nat)
    (u uInv : R) (hinv : C.mul u uInv = C.one) (hpowK : rpow C u K = C.one)
    (hcancel : ∀ d : Nat, 0 < d → d < K →
      ∀ z : R, C.mul (rsub C C.one (rpow C u d)) z = C.zero → z = C.zero) :
    (K = 1 → C.add u uInv = ofInt C 2) ∧
    (K = 2 → C.add u uInv = ofInt C (-2)) ∧
    (K = 3 → C.add u uInv = ofInt C (-1)) ∧
    (K = 4 → C.add u uInv = ofInt C 0) ∧
    (K = 6 → C.add u uInv = ofInt C 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h1; subst h1
    have hu1 : u = C.one := by simpa [rpow, C.one_mul] using hpowK
    have hui1 : uInv = C.one := by rw [hu1, C.one_mul] at hinv; exact hinv
    rw [hu1, hui1]
    show C.add C.one C.one = C.add (C.add C.zero C.one) C.one
    rw [C.zero_add]
  · intro h2; subst h2
    have hfact : C.mul (rsub C C.one (rpow C u 1)) (C.add C.one u) = C.zero := by
      have hu1 : rpow C u 1 = u := by simp only [rpow, C.one_mul]
      rw [hu1, one_sub_mul_one_add]
      have hu2 : C.mul u u = C.one := by simpa [rpow, C.one_mul] using hpowK
      rw [hu2]; simp only [rsub, C.add_neg]
    have h1u : C.add C.one u = C.zero := hcancel 1 (by decide) (by decide) _ hfact
    have huneg : u = C.neg C.one := neg_unique C C.one u h1u
    have huineg : uInv = C.neg C.one := by
      have h1 : C.mul (C.neg C.one) uInv = C.one := by rw [← huneg]; exact hinv
      rw [neg_mul, C.one_mul] at h1
      have h2 := congrArg C.neg h1
      rw [neg_neg] at h2
      exact h2
    rw [huneg, huineg]
    rw [ofInt_neg]
    show C.add (C.neg C.one) (C.neg C.one) = C.neg (C.add (C.add C.zero C.one) C.one)
    rw [C.zero_add, neg_add_distrib]
  · intro h3; subst h3
    have hgeom : geomSum C 3 u = C.zero :=
      root_geom_sum_zero C 3 u hpowK (fun z hz => hcancel 1 (by decide) (by decide) z (by simpa [rpow, C.one_mul] using hz))
    have hexp : C.add (C.add C.one u) (C.mul u u) = C.zero := by
      simp only [geomSum, rsum, rpow, C.zero_add, C.one_mul] at hgeom
      exact hgeom
    have hmul := congrArg (C.mul uInv) hexp
    rw [mul_zero, C.left_distrib, C.left_distrib, mul_one, C.mul_comm uInv u, hinv,
        ← C.mul_assoc, C.mul_comm uInv u, hinv, C.one_mul] at hmul
    have hsum : C.add C.one (C.add u uInv) = C.zero := by
      rw [C.add_comm uInv C.one, C.add_assoc, C.add_comm uInv u] at hmul
      exact hmul
    rw [neg_unique C C.one (C.add u uInv) hsum, ofInt_neg, ofInt_one]
  · intro h4; subst h4
    have hfact : C.mul (rsub C C.one (rpow C u 2)) (C.add C.one (rpow C u 2)) = C.zero := by
      rw [one_sub_mul_one_add, ← rpow_add]
      have h22 : 2 + 2 = 4 := rfl
      rw [h22, hpowK]; simp only [rsub, C.add_neg]
    have hu2 : C.add C.one (rpow C u 2) = C.zero := hcancel 2 (by decide) (by decide) _ hfact
    have hmul := congrArg (C.mul uInv) hu2
    rw [mul_zero, C.left_distrib, mul_one] at hmul
    have hu2eq : C.mul uInv (rpow C u 2) = u := by
      simp only [rpow, C.one_mul]
      rw [← C.mul_assoc, C.mul_comm uInv u, hinv, C.one_mul]
    rw [hu2eq, C.add_comm] at hmul
    exact hmul
  · intro h6; subst h6
    have hfact3 : C.mul (rsub C C.one (rpow C u 3)) (C.add C.one (rpow C u 3)) = C.zero := by
      rw [one_sub_mul_one_add, ← rpow_add]
      have h33 : 3 + 3 = 6 := rfl
      rw [h33, hpowK]; simp only [rsub, C.add_neg]
    have hu3 : C.add C.one (rpow C u 3) = C.zero := hcancel 3 (by decide) (by decide) _ hfact3
    have h1pu_cancel : ∀ z : R, C.mul (C.add C.one u) z = C.zero → z = C.zero := by
      intro z hz
      apply hcancel 2 (by decide) (by decide) z
      have hdiff2 : rsub C C.one (rpow C u 2) = C.mul (rsub C C.one u) (C.add C.one u) := by
        have hu2 : rpow C u 2 = C.mul u u := by simp only [rpow, C.one_mul]
        rw [hu2, one_sub_mul_one_add]
      rw [hdiff2, C.mul_assoc, hz, mul_zero]
    have hcyc6 : C.mul (C.add C.one u) (C.add (rsub C C.one u) (C.mul u u)) = C.zero := by
      have hcube : C.mul (C.add C.one u) (C.add (rsub C C.one u) (C.mul u u)) =
          C.add C.one (rpow C u 3) := by
        simp only [rpow, C.one_mul, rsub]
        rw [right_distrib, C.one_mul, C.left_distrib, C.left_distrib, mul_one, mul_neg]
        have hstep : ∀ a b c : R,
            C.add (C.add (C.add C.one (C.neg a)) b) (C.add (C.add a (C.neg b)) c) = C.add C.one c := by
          intro a b c
          rw [C.add_assoc (C.add C.one (C.neg a)) b,
              ← C.add_assoc b (C.add a (C.neg b)),
              C.add_comm a (C.neg b), ← C.add_assoc b (C.neg b) a, C.add_neg, C.zero_add,
              ← C.add_assoc (C.add C.one (C.neg a)) a c,
              C.add_assoc C.one (C.neg a) a, neg_add, add_zero]
        rw [C.mul_comm u (C.mul u u)]
        exact hstep u (C.mul u u) (C.mul (C.mul u u) u)
      rw [hcube, hu3]
    have hq6 : C.add (rsub C C.one u) (C.mul u u) = C.zero := h1pu_cancel _ hcyc6
    have hmul := congrArg (C.mul uInv) hq6
    rw [mul_zero, C.left_distrib, mul_rsub, mul_one, C.mul_comm uInv u, hinv,
        ← C.mul_assoc, C.mul_comm uInv u, hinv, C.one_mul] at hmul
    -- uInv - 1 + u = 0 -> u + uInv = 1
    have hadd := congrArg (fun z => C.add z C.one) hmul
    simp only [rsub, C.zero_add] at hadd
    rw [C.add_assoc uInv (C.neg C.one) u, C.add_comm (C.neg C.one) u, ← C.add_assoc uInv u (C.neg C.one),
        C.add_assoc (C.add uInv u) (C.neg C.one) C.one, neg_add, add_zero, C.add_comm] at hadd
    rw [hadd, ofInt_one]

/-- Bundled odd-harmonic ring data over any torsion-free nontrivial CRing R. -/
structure OddHarmonicRingData {R : Type} (C : CRing R) (M : Nat) where
  hM : 1 ≤ M
  hone_ne_zero : C.one ≠ C.zero
  htorsion_free : ∀ n : Nat, 0 < n → ∀ z : R, C.mul (ofNat C n) z = C.zero → z = C.zero
  zeta : R
  xi : R
  c : Nat → R
  rinv : Nat → R
  hxi : xi = C.mul zeta zeta
  hzetaM : rpow C zeta M = C.neg C.one
  hxi_cancel : ∀ d : Nat, 0 < d → d < M →
    ∀ z : R, C.mul (rsub C C.one (rpow C xi d)) z = C.zero → z = C.zero
  hr_cancel : ∀ j : Nat, j < M →
    ∀ a b : R,
      let rj := C.mul zeta (rpow C xi j)
      C.mul (C.mul (rsub C C.one rj) (rsub C C.one rj)) a =
      C.mul (C.mul (rsub C C.one rj) (rsub C C.one rj)) b → a = b
  hc : ∀ j : Nat, j < M →
    let rj := C.mul zeta (rpow C xi j)
    C.mul (C.mul (rsub C C.one rj) (rsub C C.one rj)) (c j) =
    C.neg (C.mul (ofInt C 4) rj)
  hrinv : ∀ j : Nat, j < M → C.mul (C.mul zeta (rpow C xi j)) (rinv j) = C.one

/-- Helper: primitive (2M)-th root zeta has (1 - zeta^d) cancellative for all 0 < d < 2*M. -/
theorem zeta_prim_cancel {R : Type} {C : CRing R} {M : Nat} (D : OddHarmonicRingData C M) :
    rpow C D.zeta (2 * M) = C.one ∧
    ∀ d : Nat, 0 < d → d < 2 * M →
      ∀ z : R, C.mul (rsub C C.one (rpow C D.zeta d)) z = C.zero → z = C.zero := by
  have hxiM : rpow C D.xi M = C.one := by
    rw [D.hxi, mul_rpow, D.hzetaM, neg_mul, mul_neg, C.one_mul, neg_neg]
  have h2M : rpow C D.zeta (2 * M) = C.one := by
    rw [rpow_mul]
    have hz2 : rpow C D.zeta 2 = D.xi := by simp only [rpow, C.one_mul, D.hxi]
    rw [hz2, hxiM]
  refine ⟨h2M, ?_⟩
  intro d hd0 hd2M z hz
  have hz2 : rpow C D.zeta 2 = D.xi := by simp only [rpow, C.one_mul, D.hxi]
  cases Nat.decEq d M with
  | isTrue hdM =>
    subst hdM
    rw [D.hzetaM] at hz
    simp only [rsub, neg_neg] at hz
    have h2 : C.add C.one C.one = ofNat C 2 := by
      show C.add C.one C.one = C.add (C.add C.zero C.one) C.one
      rw [C.zero_add]
    rw [h2] at hz
    exact D.htorsion_free 2 (by decide) z hz
  | isFalse hdneM =>
    let d' := d % M
    have hd'_pos : 0 < d' := by
      cases Nat.lt_or_gt_of_ne hdneM with
      | inl hlt =>
        show 0 < d % M
        rw [Nat.mod_eq_of_lt hlt]; exact hd0
      | inr hgt =>
        show 0 < d % M
        have hsub : d = (d - M) + M := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hd'_lt : d' < M := Nat.mod_lt d (by omega)
    apply D.hxi_cancel d' hd'_pos hd'_lt z
    have hpow_eq : rpow C D.xi d' = rpow C D.zeta (2 * d) := by
      cases Nat.lt_or_gt_of_ne hdneM with
      | inl hlt =>
        have hdeq : d' = d := Nat.mod_eq_of_lt hlt
        rw [hdeq, ← hz2, ← rpow_mul]
      | inr hgt =>
        have hdeq : d' = d - M := by
          have hsub : d = (d - M) + M := by omega
          calc d % M = ((d - M) + M) % M := congrArg (· % M) hsub
            _ = (d - M) % M := Nat.add_mod_right _ _
            _ = d - M := Nat.mod_eq_of_lt (by omega)
        have h2d : 2 * d = 2 * d' + 2 * M := by omega
        rw [h2d, rpow_add, h2M, mul_one, rpow_mul, hz2]
    rw [hpow_eq]
    have hsq_fact : rsub C C.one (rpow C D.zeta (2 * d)) =
        C.mul (C.add C.one (rpow C D.zeta d)) (rsub C C.one (rpow C D.zeta d)) := by
      have h2d : 2 * d = d + d := by omega
      rw [h2d, rpow_add, C.mul_comm (C.add C.one (rpow C D.zeta d)), one_sub_mul_one_add]
    rw [hsq_fact, C.mul_assoc, hz, mul_zero]

/-- Theorem B1.6 (Complete Pure-Init Algebraic Schur-Matrix Rationality IFF):
    For ANY torsion-free nontrivial CRing R containing a primitive (2M)-th root zeta
    with odd-harmonic couplings c_j satisfying (1 - r_j)^2 * c_j = -4 * r_j:
      Every entry of the exact M x M matrix Schur complement S_{2M} is rational in R
      IF AND ONLY IF  M in {1, 2, 3, 4, 6}  (i.e. N = 2M in {2, 4, 6, 8, 12})! -/
theorem schur_matrix_rational_iff_1_2_3_4_6 {R : Type} {C : CRing R} {M : Nat}
    (D : OddHarmonicRingData C M) :
    (∀ i j : Nat, i < M → j < M → IsRationalInRing C (clearedSchurMat C M D.c i j)) ↔
      (M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 6) := by
  have hM_cancel : ∀ z : R, C.mul (ofNat C M) z = C.zero → z = C.zero :=
    D.htorsion_free M (by have := D.hM; omega)
  have ⟨hS0, hSk, _⟩ := all_even_n_schur_entry_closed_form C M D.hM D.zeta D.xi D.c D.rinv
    D.hxi D.hzetaM D.hxi_cancel D.hr_cancel D.hc D.hrinv hM_cancel
  let zetaInv := D.rinv 0
  let xiInv := C.mul zetaInv zetaInv
  have hzeta_inv : C.mul D.zeta zetaInv = C.one := by
    have h0 := D.hrinv 0 (by have := D.hM; omega)
    simp only [rpow, mul_one] at h0; exact h0
  have hxi_inv : C.mul D.xi xiInv = C.one := by
    show C.mul D.xi (C.mul zetaInv zetaInv) = C.one
    rw [D.hxi]
    calc C.mul (C.mul D.zeta D.zeta) (C.mul zetaInv zetaInv)
        = C.mul (C.mul D.zeta zetaInv) (C.mul D.zeta zetaInv) := by
            rw [C.mul_assoc, ← C.mul_assoc D.zeta zetaInv zetaInv, C.mul_comm D.zeta zetaInv,
                C.mul_assoc zetaInv D.zeta zetaInv, ← C.mul_assoc, C.mul_comm D.zeta zetaInv, C.mul_assoc]
      _ = C.one := by rw [hzeta_inv, C.one_mul]
  have hxiM : rpow C D.xi M = C.one := by
    rw [D.hxi, mul_rpow, D.hzetaM, neg_mul, mul_neg, C.one_mul, neg_neg]
  constructor
  · intro hall
    cases Nat.decEq M 1 with
    | isTrue h1 => exact Or.inl h1
    | isFalse hne1 =>
      have hM2 : 2 ≤ M := by have := D.hM; omega
      have hrat01 := hall 0 1 (by omega) (by omega)
      rw [clearedSchurMat_eq_circulant C M D.c 0 1 (by omega) (by omega)] at hrat01
      have hmod1 : (1 + M - 0) % M = 1 := by
        have ha : 1 + M - 0 = 1 + M := by omega
        rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod1] at hrat01
      obtain ⟨a, b, hb, hbs1⟩ := hrat01
      have hrel1 := hSk 1 (by decide) (by omega)
      simp only [rpow, C.one_mul] at hrel1
      -- Multiply (2 - (xi + xiInv)) * tildeS_1 = -8*M^2 by b:
      --   (2 - (xi + xiInv)) * a = -8*M^2 * b  =>  a * (xi + xiInv) = 2*a + 8*M^2*b
      have hba : C.mul (rsub C (ofInt C 2) (C.add D.xi xiInv)) (ofInt C a) =
          ofInt C (-(8 * ((M * M : Nat) : Int)) * (b : Int)) := by
        rw [← hbs1, C.mul_comm (ofNat C b), ← C.mul_assoc, hrel1]
        show C.mul (ofInt C (-(8 * ((M * M : Nat) : Int)))) (ofInt C (b : Int)) = _
        rw [← ofInt_mul]
      have ha_ne : a ≠ 0 := by
        intro ha0
        rw [ha0, ofInt_zero, mul_zero] at hba
        have h0 := ofInt_injective_of_torsion_free C D.hone_ne_zero D.htorsion_free 0 _ hba
        have hMpos : 0 < M * M := Nat.mul_pos (by omega) (by omega)
        have hprod_pos : 0 < 8 * ((M * M : Nat) : Int) * (b : Int) :=
          Int.mul_pos (by omega) (by omega)
        have hneg_eq : -(8 * ((M * M : Nat) : Int)) * (b : Int) = -(8 * ((M * M : Nat) : Int) * (b : Int)) :=
          Int.neg_mul _ _
        omega
      -- Deduce IsRationalInRing C (xi + xiInv)
      have hrat_x : IsRationalInRing C (C.add D.xi xiInv) := by
        have hax : C.mul (ofInt C a) (C.add D.xi xiInv) =
            ofInt C (2 * a + 8 * ((M * M : Nat) : Int) * (b : Int)) := by
          have h1 : rsub C (ofInt C (2 * a)) (C.mul (ofInt C a) (C.add D.xi xiInv)) =
              ofInt C (-(8 * ((M * M : Nat) : Int)) * (b : Int)) := by
            rw [← hba, rsub_mul, ← ofInt_mul, C.mul_comm (C.add D.xi xiInv) (ofInt C a)]
          have h2 := congrArg (fun z => C.add z (C.mul (ofInt C a) (C.add D.xi xiInv))) h1
          simp only [rsub] at h2
          rw [C.add_assoc, neg_add, add_zero] at h2
          have h3 := congrArg (fun z => C.add z (ofInt C (8 * ((M * M : Nat) : Int) * (b : Int)))) h2
          rw [C.add_comm (ofInt C (-(8 * ((M * M : Nat) : Int)) * (b : Int))),
              C.add_assoc, ← ofInt_add, ← ofInt_add] at h3
          have hzero : -(8 * ((M * M : Nat) : Int)) * (b : Int) + 8 * ((M * M : Nat) : Int) * (b : Int) = 0 := by
            rw [Int.neg_mul]; omega
          rw [hzero, ofInt_zero, add_zero] at h3
          exact h3.symm
        cases Int.decLt 0 a with
        | isTrue hpos =>
          refine ⟨2 * a + 8 * ((M * M : Nat) : Int) * (b : Int), a.natAbs, Int.natAbs_pos.mpr ha_ne, ?_⟩
          have ha_cast : ofNat C a.natAbs = ofInt C a := by
            have h1 : ((a.natAbs : Nat) : Int) = a := Int.natAbs_of_nonneg (by omega)
            show ofInt C ((a.natAbs : Nat) : Int) = ofInt C a
            rw [h1]
          rw [ha_cast, hax]
        | isFalse hnonpos =>
          refine ⟨-(2 * a + 8 * ((M * M : Nat) : Int) * (b : Int)), a.natAbs, Int.natAbs_pos.mpr ha_ne, ?_⟩
          have ha_cast : ofNat C a.natAbs = ofInt C (-a) := by
            have h1 : ((a.natAbs : Nat) : Int) = -a := by
              have hneg : 0 ≤ -a := by omega
              rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg hneg
            show ofInt C ((a.natAbs : Nat) : Int) = ofInt C (-a)
            rw [h1]
          rw [ha_cast, ofInt_neg, neg_mul, hax, ← ofInt_neg]
      have hcheb := unit_sum_exact_cheb_order_of_rational C M D.hM D.hone_ne_zero D.htorsion_free
        D.xi xiInv hxi_inv hxiM D.hxi_cancel hrat_x
      exact (galois_descent_iff_1_2_3_4_6 M).mp hcheb
  · intro hMset i j hi hj
    rw [clearedSchurMat_eq_circulant C M D.c i j hi hj]
    have hklt0 : (j + M - i) % M < M := Nat.mod_lt _ (by have := D.hM; omega)
    generalize (j + M - i) % M = k at hklt0 ⊢
    cases Nat.decEq k 0 with
    | isTrue hk0 =>
      rw [hk0]
      exact ⟨((M * M * (2 * M * M + 6 * M + 1) : Nat) : Int), 3, by decide, hS0⟩
    | isFalse hkne0 =>
      have hk1 : 1 ≤ k := by omega
      have hrelk := hSk k hk1 hklt0
      have hcheb_k : C.add (rpow C D.xi k) (rpow C xiInv k) = chebCRing C k (C.add D.xi xiInv) :=
        (chebCRing_unit_sum C D.xi xiInv hxi_inv k).symm
      rw [hcheb_k] at hrelk
      have hunit := unit_sum_int_of_order_1_2_3_4_6 C M D.xi xiInv hxi_inv hxiM D.hxi_cancel
      have hcheb_int : ∀ (p : Int) (n : Nat), chebCRing C n (ofInt C p) = ofInt C (cheb n p) := by
        intro p n
        have h1 := chebCRing_of_rational C (ofInt C p) p 1 (by simp only [ofNat, C.zero_add, C.one_mul]) n
        have hone1 : rpow C (ofNat C 1) n = C.one := by
          have ho : ofNat C 1 = C.one := ofInt_one C
          rw [ho, rpow_one_base]
        rw [hone1, C.one_mul] at h1
        exact h1
      have hrat_from_p : ∀ p : Int, C.add D.xi xiInv = ofInt C p → 0 < 2 - cheb k p →
          IsRationalInRing C (clearedSchurRowC C M D.c k) := by
        intro p hp hpos
        rw [hp, hcheb_int p k, ← ofInt_sub] at hrelk
        let d : Nat := (2 - cheb k p).natAbs
        have hd_pos : 0 < d := Int.natAbs_pos.mpr (by omega)
        have hd_cast : ofNat C d = ofInt C (2 - cheb k p) := by
          have h1 : ((d : Nat) : Int) = 2 - cheb k p := Int.natAbs_of_nonneg (by omega)
          show ofInt C ((d : Nat) : Int) = ofInt C (2 - cheb k p)
          rw [h1]
        exact ⟨-(8 * ((M * M : Nat) : Int)), d, hd_pos, by rw [hd_cast]; exact hrelk⟩
      rcases hMset with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (by omega)
      · have hk1' : k = 1 := by omega
        subst hk1'
        exact hrat_from_p (-2) (hunit.2.1 rfl) (by decide)
      · have hkp : 0 < 2 - cheb k (-1) := by
          cases Nat.decEq k 1 with
          | isTrue h => rw [h]; decide
          | isFalse h1 =>
            have h2 : k = 2 := by omega
            rw [h2]; decide
        exact hrat_from_p (-1) (hunit.2.2.1 rfl) hkp
      · have hkp : 0 < 2 - cheb k 0 := by
          cases Nat.decEq k 1 with
          | isTrue h => rw [h]; decide
          | isFalse h1 =>
            cases Nat.decEq k 2 with
            | isTrue h => rw [h]; decide
            | isFalse h2 =>
              have h3 : k = 3 := by omega
              rw [h3]; decide
        exact hrat_from_p 0 (hunit.2.2.2.1 rfl) hkp
      · have hkp : 0 < 2 - cheb k 1 := by
          cases Nat.decEq k 1 with
          | isTrue h => rw [h]; decide
          | isFalse h1 =>
            cases Nat.decEq k 2 with
            | isTrue h => rw [h]; decide
            | isFalse h2 =>
              cases Nat.decEq k 3 with
              | isTrue h => rw [h]; decide
              | isFalse h3 =>
                cases Nat.decEq k 4 with
                | isTrue h => rw [h]; decide
                | isFalse h4 =>
                  have h5 : k = 5 := by omega
                  rw [h5]; decide
        exact hrat_from_p 1 (hunit.2.2.2.2 rfl) hkp

/-- Theorem B1.7 (Complete Pure-Init Odd-Ring A_{2M} Coupling Rationality IFF):
    For ANY torsion-free nontrivial CRing R containing a primitive (2M)-th root zeta
    with odd-harmonic couplings c_j satisfying (1 - r_j)^2 * c_j = -4 * r_j:
      Every coupling c_j (0 <= j < M) is rational in R
      IF AND ONLY IF  M in {1, 2, 3}  (i.e. N = 2M in {2, 4, 6})! -/
theorem odd_ring_couplings_rational_iff_1_2_3 {R : Type} {C : CRing R} {M : Nat}
    (D : OddHarmonicRingData C M) :
    (∀ j : Nat, j < M → IsRationalInRing C (D.c j)) ↔ (M = 1 ∨ M = 2 ∨ M = 3) := by
  have hM_cancel : ∀ z : R, C.mul (ofNat C M) z = C.zero → z = C.zero :=
    D.htorsion_free M (by have := D.hM; omega)
  have ⟨_, _, hcj⟩ := all_even_n_schur_entry_closed_form C M D.hM D.zeta D.xi D.c D.rinv
    D.hxi D.hzetaM D.hxi_cancel D.hr_cancel D.hc D.hrinv hM_cancel
  let zetaInv := D.rinv 0
  have hzeta_inv : C.mul D.zeta zetaInv = C.one := by
    have h0 := D.hrinv 0 (by have := D.hM; omega)
    simp only [rpow, mul_one] at h0; exact h0
  have ⟨hpow2M, hcancel2M⟩ := zeta_prim_cancel D
  constructor
  · intro hall
    obtain ⟨a, b, hb, hbc0⟩ := hall 0 (by have := D.hM; omega)
    have hrel0 := hcj 0 (by have := D.hM; omega)
    simp only [rpow, mul_one] at hrel0
    have hba : C.mul (rsub C (ofInt C 2) (C.add D.zeta zetaInv)) (ofInt C a) =
        ofInt C (4 * (b : Int)) := by
      rw [← hbc0, C.mul_comm (ofNat C b), ← C.mul_assoc, hrel0]
      show C.mul (ofInt C 4) (ofInt C (b : Int)) = _
      rw [← ofInt_mul]
    have ha_ne : a ≠ 0 := by
      intro ha0
      rw [ha0, ofInt_zero, mul_zero] at hba
      have h0 := ofInt_injective_of_torsion_free C D.hone_ne_zero D.htorsion_free 0 _ hba
      omega
    have hrat_y : IsRationalInRing C (C.add D.zeta zetaInv) := by
      have hay : C.mul (ofInt C a) (C.add D.zeta zetaInv) = ofInt C (2 * a - 4 * (b : Int)) := by
        have h1 : rsub C (ofInt C (2 * a)) (C.mul (ofInt C a) (C.add D.zeta zetaInv)) =
            ofInt C (4 * (b : Int)) := by
          rw [← hba, rsub_mul, ← ofInt_mul, C.mul_comm (C.add D.zeta zetaInv) (ofInt C a)]
        have h2 := congrArg (fun z => C.add z (C.mul (ofInt C a) (C.add D.zeta zetaInv))) h1
        simp only [rsub] at h2
        rw [C.add_assoc, neg_add, add_zero] at h2
        have h3 := congrArg (fun z => C.add z (C.neg (ofInt C (4 * (b : Int))))) h2
        rw [C.add_comm (ofInt C (4 * (b : Int))), C.add_assoc, C.add_neg, add_zero,
            ← ofInt_neg, ← ofInt_add] at h3
        have hsub_eq : 2 * a + -(4 * (b : Int)) = 2 * a - 4 * (b : Int) := by omega
        rw [hsub_eq] at h3
        exact h3.symm
      cases Int.decLt 0 a with
      | isTrue hpos =>
        refine ⟨2 * a - 4 * (b : Int), a.natAbs, Int.natAbs_pos.mpr ha_ne, ?_⟩
        have ha_cast : ofNat C a.natAbs = ofInt C a := by
          have h1 : ((a.natAbs : Nat) : Int) = a := Int.natAbs_of_nonneg (by omega)
          show ofInt C ((a.natAbs : Nat) : Int) = ofInt C a
          rw [h1]
        rw [ha_cast, hay]
      | isFalse hnonpos =>
        refine ⟨-(2 * a - 4 * (b : Int)), a.natAbs, Int.natAbs_pos.mpr ha_ne, ?_⟩
        have ha_cast : ofNat C a.natAbs = ofInt C (-a) := by
          have h1 : ((a.natAbs : Nat) : Int) = -a := by
            rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (by omega)
          show ofInt C ((a.natAbs : Nat) : Int) = ofInt C (-a)
          rw [h1]
        rw [ha_cast, ofInt_neg, neg_mul, hay, ← ofInt_neg]
    have hcheb := unit_sum_exact_cheb_order_of_rational C (2 * M) (by have := D.hM; omega)
      D.hone_ne_zero D.htorsion_free D.zeta zetaInv hzeta_inv hpow2M hcancel2M hrat_y
    have h2Mset := (galois_descent_iff_1_2_3_4_6 (2 * M)).mp hcheb
    rcases h2Mset with h | h | h | h | h
    · omega
    · exact Or.inl (by omega)
    · omega
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  · intro hMset j hj
    have hrelj := hcj j hj
    have hrj_pow : C.mul D.zeta (rpow C D.xi j) = rpow C D.zeta (2 * j + 1) := by
      have hz2 : rpow C D.zeta 2 = D.xi := by simp only [rpow, C.one_mul, D.hxi]
      rw [← hz2, ← rpow_mul, rpow_add, C.mul_comm]
      simp only [rpow, C.one_mul]
    have hrinvj_pow : D.rinv j = rpow C zetaInv (2 * j + 1) := by
      have hprod : C.mul (rpow C D.zeta (2 * j + 1)) (rpow C zetaInv (2 * j + 1)) = C.one := by
        rw [← mul_rpow, hzeta_inv, rpow_one_base]
      calc D.rinv j
          = C.mul C.one (D.rinv j) := (C.one_mul _).symm
        _ = C.mul (C.mul (rpow C zetaInv (2 * j + 1)) (rpow C D.zeta (2 * j + 1))) (D.rinv j) := by
              rw [C.mul_comm (rpow C zetaInv _), hprod]
        _ = C.mul (rpow C zetaInv (2 * j + 1)) (C.mul (C.mul D.zeta (rpow C D.xi j)) (D.rinv j)) := by
              rw [C.mul_assoc, hrj_pow]
        _ = rpow C zetaInv (2 * j + 1) := by rw [D.hrinv j hj, mul_one]
    have hsumj : C.add (C.mul D.zeta (rpow C D.xi j)) (D.rinv j) =
        chebCRing C (2 * j + 1) (C.add D.zeta zetaInv) := by
      rw [hrj_pow, hrinvj_pow, chebCRing_unit_sum C D.zeta zetaInv hzeta_inv (2 * j + 1)]
    have hrelj' : C.mul (rsub C (ofInt C 2) (chebCRing C (2 * j + 1) (C.add D.zeta zetaInv))) (D.c j) =
        ofInt C 4 := by
      rw [← hsumj]; exact hrelj
    have hunit := unit_sum_int_of_order_1_2_3_4_6 C (2 * M) D.zeta zetaInv hzeta_inv hpow2M hcancel2M
    have hcheb_int : ∀ (p : Int) (n : Nat), chebCRing C n (ofInt C p) = ofInt C (cheb n p) := by
      intro p n
      have h1 := chebCRing_of_rational C (ofInt C p) p 1 (by simp only [ofNat, C.zero_add, C.one_mul]) n
      have hone1 : rpow C (ofNat C 1) n = C.one := by
        have ho : ofNat C 1 = C.one := ofInt_one C
        rw [ho, rpow_one_base]
      rw [hone1, C.one_mul] at h1
      exact h1
    have hrat_from_p : ∀ p : Int, C.add D.zeta zetaInv = ofInt C p → 0 < 2 - cheb (2 * j + 1) p →
        IsRationalInRing C (D.c j) := by
      intro p hp hpos
      rw [hp, hcheb_int p (2 * j + 1), ← ofInt_sub] at hrelj'
      let d : Nat := (2 - cheb (2 * j + 1) p).natAbs
      have hd_pos : 0 < d := Int.natAbs_pos.mpr (by omega)
      have hd_cast : ofNat C d = ofInt C (2 - cheb (2 * j + 1) p) := by
        have h1 : ((d : Nat) : Int) = 2 - cheb (2 * j + 1) p := Int.natAbs_of_nonneg (by omega)
        show ofInt C ((d : Nat) : Int) = ofInt C (2 - cheb (2 * j + 1) p)
        rw [h1]
      exact ⟨4, d, hd_pos, by rw [hd_cast]; exact hrelj'⟩
    rcases hMset with rfl | rfl | rfl
    · have hj0 : j = 0 := by omega
      subst hj0
      exact hrat_from_p (-2) (hunit.2.1 rfl) (by decide)
    · have hjp : 0 < 2 - cheb (2 * j + 1) 0 := by
        cases Nat.decEq j 0 with
        | isTrue h => subst h; decide
        | isFalse h0 =>
          have h1 : j = 1 := by omega
          subst h1; decide
      exact hrat_from_p 0 (hunit.2.2.2.1 rfl) hjp
    · have hjp : 0 < 2 - cheb (2 * j + 1) 1 := by
        cases Nat.decEq j 0 with
        | isTrue h => subst h; decide
        | isFalse h0 =>
          cases Nat.decEq j 1 with
          | isTrue h => subst h; decide
          | isFalse h1 =>
            have h2 : j = 2 := by omega
            subst h2; decide
      exact hrat_from_p 1 (hunit.2.2.2.2 rfl) hjp

/-- Theorem B1.8 (Complete Pure-Init Strict Matrix Galois Descent IFF — N in {8, 12} ONLY!):
    For ANY torsion-free nontrivial CRing R containing a primitive (2M)-th root zeta
    with odd-harmonic couplings c_j:
      S_{2M} is rational in R AND A_{2M} is NOT rational in R
      IF AND ONLY IF  M in {4, 6}  (i.e. N = 2M in {8, 12})! -/
theorem strict_schur_galois_descent_iff_8_or_12 {R : Type} {C : CRing R} {M : Nat}
    (D : OddHarmonicRingData C M) :
    ((∀ i j : Nat, i < M → j < M → IsRationalInRing C (clearedSchurMat C M D.c i j)) ∧
     ¬ (∀ j : Nat, j < M → IsRationalInRing C (D.c j))) ↔ (M = 4 ∨ M = 6) := by
  rw [schur_matrix_rational_iff_1_2_3_4_6 D, odd_ring_couplings_rational_iff_1_2_3 D]
  constructor
  · intro ⟨hS, hnotA⟩
    rcases hS with rfl | rfl | rfl | rfl | rfl
    · exact absurd (Or.inl rfl) hnotA
    · exact absurd (Or.inr (Or.inl rfl)) hnotA
    · exact absurd (Or.inr (Or.inr rfl)) hnotA
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h
    rcases h with rfl | rfl
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      intro hA; rcases hA with h | h | h <;> exact absurd h (by decide)
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
      intro hA; rcases hA with h | h | h <;> exact absurd h (by decide)

/-- NonVacuity witness for Part B1 (confirming N=10 and N=14 are excluded while N=12 passes). -/
theorem nonvacuity_galois_descent :
    HasRationalChebOrder 6 ∧ ¬ HasRationalChebOrder 5 ∧ ¬ HasRationalChebOrder 7 ∧
    (HasRationalChebOrder 6 ∧ ¬ HasRationalChebOrder 12) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (galois_descent_iff_1_2_3_4_6 6).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · intro h5; have h := (galois_descent_iff_1_2_3_4_6 5).mp h5
    rcases h with h | h | h | h | h <;> exact absurd h (by decide)
  · intro h7; have h := (galois_descent_iff_1_2_3_4_6 7).mp h7
    rcases h with h | h | h | h | h <;> exact absurd h (by decide)
  · exact (strict_galois_descent_iff_8_or_12 6).mpr (Or.inr rfl)

end SchurSteklov.GaloisDescent
