/-
SPDX-License-Identifier: Apache-2.0
TrigCReal/AlgebraicBridge.lean

Constructive Archimedes `piCReal` bracket (`223/71 ≤ piCReal ≤ 22/7`),
constructive injective algebraic ring embeddings (`ℤ[√d]`, `ℤ[√2]`, `ℤ[√3]`,
`ℤ[φ]`, `ℤ[φ,√2]`), universal polymorphic Chebyshev `RingEmbed` bridges
(`chebHom`, `chebZPhi`, `chebZSqrt2`, `chebZSqrt3`, `chebRecip`, `evalCleared`),
and the unconditional quadratic-algebraic cosine criterion `quad_cos_irrational_over_pi`
(both non-monic norm obstruction and Galois-conjugate `|σ(2 cos θ)| > 2` escape).

Axioms used: propext and Quot.sound only (zero Classical.choice, zero sorryAx,
zero Lean.ofReduceBool / Lean.ofReduceNat / Lean.trustCompiler, zero Mathlib).
-/

import TrigCReal.UniversalArccos

namespace TrigCReal

/-! ### Part 1: Constructive Archimedes Bracket `223 / 71 ≤ piCReal ≤ 22 / 7` -/

private theorem cosPartialQ_10_eq (x : RatQ) :
    cosPartialQ x 10 =
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  unfold cosPartialQ
  rw [sumN_succ, sumN_succ, sumN_succ, sumN_succ, sumN_succ,
      sumN_succ, sumN_succ, sumN_succ, sumN_succ, sumN_succ, sumN_zero, RatQ.zero_add]
  unfold cosTermQ trigCoefCos expTerm fact
  change (1 : RatQ) * (x ^ 0 / 1) + (0 : RatQ) * _ + (-1 : RatQ) * (x ^ 2 / 2) +
    (0 : RatQ) * _ + (1 : RatQ) * (x ^ 4 / 24) + (0 : RatQ) * _ + (-1 : RatQ) * (x ^ 6 / 720) +
    (0 : RatQ) * _ + (1 : RatQ) * (x ^ 8 / 40320) + (0 : RatQ) * _ = _
  rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_mul,
      RatQ.add_zero, RatQ.add_zero, RatQ.add_zero, RatQ.add_zero, RatQ.add_zero,
      RatQ.one_mul, RatQ.one_mul, RatQ.one_mul, RatQ.neg_mul, RatQ.neg_mul,
      RatQ.one_mul, RatQ.one_mul, RatQ.pow_zero, RatQ.div_one,
      RatQ.sub_eq_add_neg 1, RatQ.sub_eq_add_neg (1 + -(x ^ 2 / 2) + x ^ 4 / 24)]

private theorem cosPartialQ_12_eq (x : RatQ) :
    cosPartialQ x 12 =
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 := by
  unfold cosPartialQ
  rw [sumN_succ, sumN_succ]
  have h10 := cosPartialQ_10_eq x
  unfold cosPartialQ at h10
  rw [h10]
  unfold cosTermQ trigCoefCos expTerm fact
  change _ + (-1 : RatQ) * (x ^ 10 / 3628800) + (0 : RatQ) * _ = _
  rw [RatQ.zero_mul, RatQ.add_zero, RatQ.neg_mul, RatQ.one_mul,
      RatQ.sub_eq_add_neg (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320)]

private theorem int_sq_nonneg (x : Int) : (0 : Int) ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    rw [← Int.neg_mul_neg]
    exact Int.mul_nonneg hnx hnx

private theorem rat_int_le_of_int {a b : Int} (h : a ≤ b) : RatQ.ofInt a ≤ RatQ.ofInt b := by
  change PreRat.le (PreRat.ofInt a) (PreRat.ofInt b)
  unfold PreRat.le PreRat.ofInt; dsimp only; omega

private theorem cosPartialQ_223_142_nonneg :
    (0 : RatQ) ≤ cosPartialQ ((223 : RatQ) / 142) 12 := by
  rw [cosPartialQ_12_eq]
  have hD_pos : (0 : RatQ) < RatQ.ofNat (3628800 * 142 ^ 10) :=
    RatQ.ofNat_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  have hmul_pos : (0 : RatQ) ≤
      (1 - ((223 : RatQ) / 142) ^ 2 / 2 + ((223 : RatQ) / 142) ^ 4 / 24 -
        ((223 : RatQ) / 142) ^ 6 / 720 + ((223 : RatQ) / 142) ^ 8 / 40320 -
        ((223 : RatQ) / 142) ^ 10 / 3628800) * RatQ.ofNat (3628800 * 142 ^ 10) := by
    have h142ne : (142 : RatQ) ≠ 0 := by decide
    have hterm : ∀ (k : Nat) (f c : Nat),
        f ≠ 0 → 3628800 = c * f → k ≤ 10 →
        (((223 : RatQ) / 142) ^ k / RatQ.ofNat f) * RatQ.ofNat (3628800 * 142 ^ 10) =
          RatQ.ofNat (223 ^ k * c * 142 ^ (10 - k)) := by
      intro k f c hf hfc hk
      rw [RatQ.div_pow 223 142 h142ne k]
      have h142k_ne : (142 : RatQ) ^ k ≠ 0 := by
        change (RatQ.ofNat 142) ^ k ≠ 0
        rw [← RatQ.ofNat_pow]; exact RatQ.ofNat_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by decide)))
      have hf_ne : RatQ.ofNat f ≠ 0 := RatQ.ofNat_ne_zero hf
      have hpow_split : 142 ^ 10 = 142 ^ k * 142 ^ (10 - k) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hden_eq : 3628800 * 142 ^ 10 = (f * 142 ^ k) * (c * 142 ^ (10 - k)) := by
        rw [hfc, hpow_split]
        calc c * f * (142 ^ k * 142 ^ (10 - k))
            = (f * c) * (142 ^ k * 142 ^ (10 - k)) := by rw [Nat.mul_comm c f]
          _ = f * (c * (142 ^ k * 142 ^ (10 - k))) := Nat.mul_assoc _ _ _
          _ = f * (142 ^ k * (c * 142 ^ (10 - k))) := by rw [Nat.mul_left_comm c (142 ^ k)]
          _ = (f * 142 ^ k) * (c * 142 ^ (10 - k)) := (Nat.mul_assoc _ _ _).symm
      have hdiv_comb : ((223 : RatQ) ^ k / (142 : RatQ) ^ k) / RatQ.ofNat f =
          RatQ.ofNat (223 ^ k) / RatQ.ofNat (f * 142 ^ k) := by
        change ((RatQ.ofNat 223) ^ k * RatQ.inv ((RatQ.ofNat 142) ^ k)) * RatQ.inv (RatQ.ofNat f) =
          RatQ.ofNat (223 ^ k) * RatQ.inv (RatQ.ofNat (f * 142 ^ k))
        rw [← RatQ.ofNat_pow, ← RatQ.ofNat_pow, RatQ.mul_assoc,
            ← RatQ.inv_mul_rev (RatQ.ofNat f) (RatQ.ofNat (142 ^ k)) hf_ne
              (RatQ.ofNat_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by decide)))),
            ← RatQ.ofNat_mul]
      rw [hdiv_comb, hden_eq, RatQ.ofNat_mul (f * 142 ^ k), ← RatQ.mul_assoc,
          RatQ.div_mul_cancel _ (RatQ.ofNat_ne_zero (Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hf) (Nat.pow_pos (by decide))))),
          ← RatQ.ofNat_mul, ← Nat.mul_assoc]
    rw [RatQ.sub_mul, RatQ.add_mul, RatQ.sub_mul, RatQ.add_mul, RatQ.sub_mul, RatQ.one_mul]
    change (0 : RatQ) ≤
      RatQ.ofNat (3628800 * 142 ^ 10) -
        ((223 : RatQ) / 142) ^ 2 / RatQ.ofNat 2 * RatQ.ofNat (3628800 * 142 ^ 10) +
        ((223 : RatQ) / 142) ^ 4 / RatQ.ofNat 24 * RatQ.ofNat (3628800 * 142 ^ 10) -
        ((223 : RatQ) / 142) ^ 6 / RatQ.ofNat 720 * RatQ.ofNat (3628800 * 142 ^ 10) +
        ((223 : RatQ) / 142) ^ 8 / RatQ.ofNat 40320 * RatQ.ofNat (3628800 * 142 ^ 10) -
        ((223 : RatQ) / 142) ^ 10 / RatQ.ofNat 3628800 * RatQ.ofNat (3628800 * 142 ^ 10)
    rw [hterm 2 2 1814400 (by decide) (by decide) (by decide),
        hterm 4 24 151200 (by decide) (by decide) (by decide),
        hterm 6 720 5040 (by decide) (by decide) (by decide),
        hterm 8 40320 90 (by decide) (by decide) (by decide),
        hterm 10 3628800 1 (by decide) (by decide) (by decide)]
    rw [RatQ.ofNat_eq_ofInt, RatQ.ofNat_eq_ofInt, RatQ.ofNat_eq_ofInt, RatQ.ofNat_eq_ofInt,
        RatQ.ofNat_eq_ofInt, RatQ.ofNat_eq_ofInt,
        ← RatQ.ofInt_sub, ← RatQ.ofInt_add, ← RatQ.ofInt_sub, ← RatQ.ofInt_add, ← RatQ.ofInt_sub]
    change RatQ.ofInt 0 ≤ _
    exact rat_int_le_of_int (by decide)
  have hdiv := RatQ.div_le_div_of_nonneg_right hmul_pos hD_pos
  rw [RatQ.zero_div, RatQ.mul_div_cancel _ (RatQ.ne_of_gt hD_pos)] at hdiv
  exact hdiv

private theorem cosPartialQ_11_7_nonpos :
    cosPartialQ ((11 : RatQ) / 7) 10 ≤ 0 := by
  rw [cosPartialQ_10_eq]
  have hD_pos : (0 : RatQ) < RatQ.ofNat (40320 * 7 ^ 8) :=
    RatQ.ofNat_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  have hmul_nonpos :
      (1 - ((11 : RatQ) / 7) ^ 2 / 2 + ((11 : RatQ) / 7) ^ 4 / 24 -
        ((11 : RatQ) / 7) ^ 6 / 720 + ((11 : RatQ) / 7) ^ 8 / 40320) *
        RatQ.ofNat (40320 * 7 ^ 8) ≤ 0 := by
    have h7ne : (7 : RatQ) ≠ 0 := by decide
    have hterm : ∀ (k : Nat) (f c : Nat),
        f ≠ 0 → 40320 = c * f → k ≤ 8 →
        (((11 : RatQ) / 7) ^ k / RatQ.ofNat f) * RatQ.ofNat (40320 * 7 ^ 8) =
          RatQ.ofNat (11 ^ k * c * 7 ^ (8 - k)) := by
      intro k f c hf hfc hk
      rw [RatQ.div_pow 11 7 h7ne k]
      have hf_ne : RatQ.ofNat f ≠ 0 := RatQ.ofNat_ne_zero hf
      have hpow_split : 7 ^ 8 = 7 ^ k * 7 ^ (8 - k) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hden_eq : 40320 * 7 ^ 8 = (f * 7 ^ k) * (c * 7 ^ (8 - k)) := by
        rw [hfc, hpow_split]
        calc c * f * (7 ^ k * 7 ^ (8 - k))
            = (f * c) * (7 ^ k * 7 ^ (8 - k)) := by rw [Nat.mul_comm c f]
          _ = f * (c * (7 ^ k * 7 ^ (8 - k))) := Nat.mul_assoc _ _ _
          _ = f * (7 ^ k * (c * 7 ^ (8 - k))) := by rw [Nat.mul_left_comm c (7 ^ k)]
          _ = (f * 7 ^ k) * (c * 7 ^ (8 - k)) := (Nat.mul_assoc _ _ _).symm
      have hdiv_comb : ((11 : RatQ) ^ k / (7 : RatQ) ^ k) / RatQ.ofNat f =
          RatQ.ofNat (11 ^ k) / RatQ.ofNat (f * 7 ^ k) := by
        change ((RatQ.ofNat 11) ^ k * RatQ.inv ((RatQ.ofNat 7) ^ k)) * RatQ.inv (RatQ.ofNat f) =
          RatQ.ofNat (11 ^ k) * RatQ.inv (RatQ.ofNat (f * 7 ^ k))
        rw [← RatQ.ofNat_pow, ← RatQ.ofNat_pow, RatQ.mul_assoc,
            ← RatQ.inv_mul_rev (RatQ.ofNat f) (RatQ.ofNat (7 ^ k)) hf_ne
              (RatQ.ofNat_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by decide)))),
            ← RatQ.ofNat_mul]
      rw [hdiv_comb, hden_eq, RatQ.ofNat_mul (f * 7 ^ k), ← RatQ.mul_assoc,
          RatQ.div_mul_cancel _ (RatQ.ofNat_ne_zero (Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hf) (Nat.pow_pos (by decide))))),
          ← RatQ.ofNat_mul, ← Nat.mul_assoc]
    rw [RatQ.add_mul, RatQ.sub_mul, RatQ.add_mul, RatQ.sub_mul, RatQ.one_mul]
    change RatQ.ofNat (40320 * 7 ^ 8) -
        ((11 : RatQ) / 7) ^ 2 / RatQ.ofNat 2 * RatQ.ofNat (40320 * 7 ^ 8) +
        ((11 : RatQ) / 7) ^ 4 / RatQ.ofNat 24 * RatQ.ofNat (40320 * 7 ^ 8) -
        ((11 : RatQ) / 7) ^ 6 / RatQ.ofNat 720 * RatQ.ofNat (40320 * 7 ^ 8) +
        ((11 : RatQ) / 7) ^ 8 / RatQ.ofNat 40320 * RatQ.ofNat (40320 * 7 ^ 8) ≤ 0
    rw [hterm 2 2 20160 (by decide) (by decide) (by decide),
        hterm 4 24 1680 (by decide) (by decide) (by decide),
        hterm 6 720 56 (by decide) (by decide) (by decide),
        hterm 8 40320 1 (by decide) (by decide) (by decide)]
    rw [RatQ.ofNat_eq_ofInt, RatQ.ofNat_eq_ofInt, RatQ.ofNat_eq_ofInt,
        RatQ.ofNat_eq_ofInt, RatQ.ofNat_eq_ofInt,
        ← RatQ.ofInt_sub, ← RatQ.ofInt_add, ← RatQ.ofInt_sub, ← RatQ.ofInt_add]
    change _ ≤ RatQ.ofInt 0
    exact rat_int_le_of_int (by decide)
  have hdiv := RatQ.div_le_div_of_nonneg_right hmul_nonpos hD_pos
  rw [RatQ.zero_div, RatQ.mul_div_cancel _ (RatQ.ne_of_gt hD_pos)] at hdiv
  exact hdiv

theorem archimedes_piHalf_bracket :
    CReal.ofRat ((223 : RatQ) / 142) ≤ piHalf ∧ piHalf ≤ CReal.ofRat ((11 : RatQ) / 7) := by
  constructor
  · apply le_of_cosCReal_ge_on_0_2
      (by change CReal.ofRat 0 ≤ CReal.ofRat ((223 : RatQ) / 142); exact CReal.ofRat_le_ofRat.mpr (by decide))
      (CReal.ofRat_le_ofRat.mpr (by decide))
      piHalf_nonneg piHalf_le_two
    rw [cosCReal_piHalf, cosCReal_ofRat]
    have hge := cosQ_ge_partial_four_mul (x := (223 : RatQ) / 142) (by decide) (by decide) 3 (by omega)
    exact CReal.le_trans (by change CReal.ofRat 0 ≤ _; exact CReal.ofRat_le_ofRat.mpr cosPartialQ_223_142_nonneg) hge
  · apply le_of_cosCReal_ge_on_0_2 piHalf_nonneg piHalf_le_two
      (by change CReal.ofRat 0 ≤ CReal.ofRat ((11 : RatQ) / 7); exact CReal.ofRat_le_ofRat.mpr (by decide))
      (CReal.ofRat_le_ofRat.mpr (by decide))
    rw [cosCReal_piHalf, cosCReal_ofRat]
    have hle := cosQ_le_partial_four_mul_add_two (x := (11 : RatQ) / 7) (by decide) (by decide) 2 (by omega)
    exact CReal.le_trans hle (by change _ ≤ CReal.ofRat 0; exact CReal.ofRat_le_ofRat.mpr cosPartialQ_11_7_nonpos)

/-- Constructive pure-Init Archimedes bound on `piCReal`: `223/71 ≤ piCReal ≤ 22/7`. -/
theorem archimedes_piCReal_bracket :
    CReal.ofRat ((223 : RatQ) / 71) ≤ piCReal ∧ piCReal ≤ CReal.ofRat ((22 : RatQ) / 7) := by
  have hb := archimedes_piHalf_bracket
  unfold piCReal
  constructor
  · have h := creal_add_le_add hb.1 hb.1
    rw [← CReal.ofRat_add] at h
    have heq : (223 : RatQ) / 142 + (223 : RatQ) / 142 = (223 : RatQ) / 71 := by decide
    rwa [heq] at h
  · have h := creal_add_le_add hb.2 hb.2
    rw [← CReal.ofRat_add] at h
    have heq : (11 : RatQ) / 7 + (11 : RatQ) / 7 = (22 : RatQ) / 7 := by decide
    rwa [heq] at h

/-! ### Part 2: Constructive Injective Algebraic Ring Embeddings (`ℤ[√d]`, `ℤ[√2]`, `ℤ[√3]`, `ℤ[φ]`, `ℤ[φ,√2]`) -/

/-- `d : Nat` is non-square over `ℤ` (constructive predicate for `√d ∉ ℚ`). -/
def NotSquareInt (d : Nat) : Prop :=
  ∀ x y : Int, y ≠ 0 → x * x ≠ (d : Int) * (y * y)

theorem notSquareInt_of_prime (p : Nat) (hp2 : 2 ≤ p)
    (hprime : ∀ a b : Int, (p : Int) ∣ a * b → (p : Int) ∣ a ∨ (p : Int) ∣ b) :
    NotSquareInt p := by
  have hdescent : ∀ n : Nat, ∀ x y : Int, x.natAbs + y.natAbs ≤ n →
      x * x = (p : Int) * (y * y) → x = 0 ∧ y = 0 := by
    intro n
    induction n with
    | zero =>
      intro x y hxy _
      exact ⟨by omega, by omega⟩
    | succ k ih =>
      intro x y hxy heq
      by_cases hy0 : y = 0
      · subst hy0
        simp only [Int.mul_zero] at heq
        have hx0 : x = 0 := by
          rcases Int.mul_eq_zero.mp heq with h | h <;> exact h
        exact ⟨hx0, rfl⟩
      · have hpx2 : (p : Int) ∣ x * x := ⟨y * y, heq⟩
        have hpx : (p : Int) ∣ x := by
          rcases hprime x x hpx2 with h | h <;> exact h
        rcases hpx with ⟨x', hx'⟩
        have hpy2 : (p : Int) * (y * y) = (p : Int) * ((p : Int) * (x' * x')) := by
          rw [← heq, hx']
          calc (p : Int) * x' * ((p : Int) * x')
              = (p : Int) * (x' * ((p : Int) * x')) := Int.mul_assoc _ _ _
            _ = (p : Int) * ((p : Int) * (x' * x')) := by rw [Int.mul_left_comm x' (p : Int) x']
        have hy2 : y * y = (p : Int) * (x' * x') :=
          Int.eq_of_mul_eq_mul_left (by omega : (p : Int) ≠ 0) hpy2
        have hpy : (p : Int) ∣ y := by
          rcases hprime y y ⟨x' * x', hy2⟩ with h | h <;> exact h
        rcases hpy with ⟨y', hy'⟩
        have heq' : x' * x' = (p : Int) * (y' * y') := by
          have h1 : (p : Int) * (x' * x') = (p : Int) * ((p : Int) * (y' * y')) := by
            rw [← hy2, hy']
            calc (p : Int) * y' * ((p : Int) * y')
                = (p : Int) * (y' * ((p : Int) * y')) := Int.mul_assoc _ _ _
              _ = (p : Int) * ((p : Int) * (y' * y')) := by rw [Int.mul_left_comm y' (p : Int) y']
          exact Int.eq_of_mul_eq_mul_left (by omega : (p : Int) ≠ 0) h1
        have hxa : x.natAbs = p * x'.natAbs := by rw [hx', Int.natAbs_mul, Int.natAbs_natCast]
        have hya : y.natAbs = p * y'.natAbs := by rw [hy', Int.natAbs_mul, Int.natAbs_natCast]
        have hy'_ne : y'.natAbs ≠ 0 := by intro hz; rw [hz, Nat.mul_zero] at hya; omega
        have hsmall : x'.natAbs + y'.natAbs ≤ k := by
          have h1 : 2 * x'.natAbs ≤ p * x'.natAbs := Nat.mul_le_mul_right _ hp2
          have h2 : 2 * y'.natAbs ≤ p * y'.natAbs := Nat.mul_le_mul_right _ hp2
          omega
        have ⟨hx'0, hy'0⟩ := ih x' y' hsmall heq'
        exact ⟨by rw [hx', hx'0, Int.mul_zero], by rw [hy', hy'0, Int.mul_zero]⟩
  intro x y hy heq
  exact hy (hdescent (x.natAbs + y.natAbs) x y (Nat.le_refl _) heq).2

theorem notSquareInt_two : NotSquareInt 2 := by
  apply notSquareInt_of_prime 2 (by omega)
  intro a b hab
  have hm : (a * b) % 2 = 0 := Int.emod_eq_zero_of_dvd hab
  rw [Int.mul_emod] at hm
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha0 | ha1
  · exact Or.inl (Int.dvd_of_emod_eq_zero ha0)
  · rcases hb with hb0 | hb1
    · exact Or.inr (Int.dvd_of_emod_eq_zero hb0)
    · rw [ha1, hb1] at hm; omega

theorem notSquareInt_three : NotSquareInt 3 := by
  apply notSquareInt_of_prime 3 (by omega)
  intro a b hab
  have hm : (a * b) % 3 = 0 := Int.emod_eq_zero_of_dvd hab
  rw [Int.mul_emod] at hm
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha0 | ha1 | ha2
  · exact Or.inl (Int.dvd_of_emod_eq_zero ha0)
  · rcases hb with hb0 | hb1 | hb2
    · exact Or.inr (Int.dvd_of_emod_eq_zero hb0)
    · rw [ha1, hb1] at hm; omega
    · rw [ha1, hb2] at hm; omega
  · rcases hb with hb0 | hb1 | hb2
    · exact Or.inr (Int.dvd_of_emod_eq_zero hb0)
    · rw [ha2, hb1] at hm; omega
    · rw [ha2, hb2] at hm; omega

theorem notSquareInt_five : NotSquareInt 5 := by
  apply notSquareInt_of_prime 5 (by omega)
  intro a b hab
  have hm : (a * b) % 5 = 0 := Int.emod_eq_zero_of_dvd hab
  rw [Int.mul_emod] at hm
  have ha : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
  have hb : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
  rcases ha with ha0 | ha1 | ha2 | ha3 | ha4
  · exact Or.inl (Int.dvd_of_emod_eq_zero ha0)
  · rcases hb with hb0 | hb1 | hb2 | hb3 | hb4
    · exact Or.inr (Int.dvd_of_emod_eq_zero hb0)
    · rw [ha1, hb1] at hm; omega
    · rw [ha1, hb2] at hm; omega
    · rw [ha1, hb3] at hm; omega
    · rw [ha1, hb4] at hm; omega
  · rcases hb with hb0 | hb1 | hb2 | hb3 | hb4
    · exact Or.inr (Int.dvd_of_emod_eq_zero hb0)
    · rw [ha2, hb1] at hm; omega
    · rw [ha2, hb2] at hm; omega
    · rw [ha2, hb3] at hm; omega
    · rw [ha2, hb4] at hm; omega
  · rcases hb with hb0 | hb1 | hb2 | hb3 | hb4
    · exact Or.inr (Int.dvd_of_emod_eq_zero hb0)
    · rw [ha3, hb1] at hm; omega
    · rw [ha3, hb2] at hm; omega
    · rw [ha3, hb3] at hm; omega
    · rw [ha3, hb4] at hm; omega
  · rcases hb with hb0 | hb1 | hb2 | hb3 | hb4
    · exact Or.inr (Int.dvd_of_emod_eq_zero hb0)
    · rw [ha4, hb1] at hm; omega
    · rw [ha4, hb2] at hm; omega
    · rw [ha4, hb3] at hm; omega
    · rw [ha4, hb4] at hm; omega

/-- Operations on `ℤ[√d]` represented as `Int × Int` (`(a, b) ↦ a + b√d`). -/
def zSqrtDAdd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
def zSqrtDSub (x y : Int × Int) : Int × Int := (x.1 - y.1, x.2 - y.2)
def zSqrtDNeg (x : Int × Int) : Int × Int := (-x.1, -x.2)
def zSqrtDMul (d : Nat) (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 + (d : Int) * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def zSqrtDConj (x : Int × Int) : Int × Int := (x.1, -x.2)
def zSqrtDNorm (d : Nat) (x : Int × Int) : Int := x.1 * x.1 - (d : Int) * x.2 * x.2

def embedZSqrtD (d : Nat) (x : Int × Int) : CReal :=
  CReal.ofRat (RatQ.ofInt x.1) +
    CReal.ofRat (RatQ.ofInt x.2) * sqrtCReal (RatQ.ofNat d) (RatQ.ofNat_nonneg d)

theorem embedZSqrtD_ofInt (d : Nat) (m : Int) :
    embedZSqrtD d (m, 0) = CReal.ofRat (RatQ.ofInt m) := by
  unfold embedZSqrtD
  change CReal.ofRat (RatQ.ofInt m) + 0 * _ = CReal.ofRat (RatQ.ofInt m)
  rw [CReal.zero_mul, CReal.add_zero]

theorem embedZSqrtD_add (d : Nat) (x y : Int × Int) :
    embedZSqrtD d (zSqrtDAdd x y) = embedZSqrtD d x + embedZSqrtD d y := by
  unfold embedZSqrtD zSqrtDAdd
  let s := sqrtCReal (RatQ.ofNat d) (RatQ.ofNat_nonneg d)
  rw [RatQ.ofInt_add, RatQ.ofInt_add, CReal.ofRat_add, CReal.ofRat_add, CReal.add_mul]
  let a1 := CReal.ofRat (RatQ.ofInt x.1)
  let a2 := CReal.ofRat (RatQ.ofInt y.1)
  let b1 := CReal.ofRat (RatQ.ofInt x.2) * s
  let b2 := CReal.ofRat (RatQ.ofInt y.2) * s
  change (a1 + a2) + (b1 + b2) = (a1 + b1) + (a2 + b2)
  calc (a1 + a2) + (b1 + b2)
      = a1 + (a2 + (b1 + b2)) := CReal.add_assoc _ _ _
    _ = a1 + (b1 + (a2 + b2)) := by rw [CReal.add_left_comm a2 b1 b2]
    _ = (a1 + b1) + (a2 + b2) := (CReal.add_assoc _ _ _).symm

theorem embedZSqrtD_neg (d : Nat) (x : Int × Int) :
    embedZSqrtD d (zSqrtDNeg x) = -embedZSqrtD d x := by
  unfold embedZSqrtD zSqrtDNeg
  rw [RatQ.ofInt_neg, RatQ.ofInt_neg, CReal.ofRat_neg, CReal.ofRat_neg,
      CReal.neg_mul, CReal.neg_add]

theorem embedZSqrtD_sub (d : Nat) (x y : Int × Int) :
    embedZSqrtD d (zSqrtDSub x y) = embedZSqrtD d x - embedZSqrtD d y := by
  have h : zSqrtDSub x y = zSqrtDAdd x (zSqrtDNeg y) := by
    unfold zSqrtDSub zSqrtDAdd zSqrtDNeg
    apply Prod.ext <;> omega
  rw [h, embedZSqrtD_add, embedZSqrtD_neg, CReal.sub_eq_add_neg]

theorem embedZSqrtD_mul (d : Nat) (x y : Int × Int) :
    embedZSqrtD d (zSqrtDMul d x y) = embedZSqrtD d x * embedZSqrtD d y := by
  unfold embedZSqrtD zSqrtDMul
  let s := sqrtCReal (RatQ.ofNat d) (RatQ.ofNat_nonneg d)
  have hs2 : s * s = CReal.ofRat (RatQ.ofInt (d : Int)) := by
    rw [← RatQ.ofNat_eq_ofInt]; exact sqrtCReal_sq (RatQ.ofNat d) (RatQ.ofNat_nonneg d)
  let a1 := CReal.ofRat (RatQ.ofInt x.1)
  let b1 := CReal.ofRat (RatQ.ofInt x.2)
  let a2 := CReal.ofRat (RatQ.ofInt y.1)
  let b2 := CReal.ofRat (RatQ.ofInt y.2)
  let dC := CReal.ofRat (RatQ.ofInt (d : Int))
  have hL : CReal.ofRat (RatQ.ofInt (x.1 * y.1 + (d : Int) * x.2 * y.2)) +
      CReal.ofRat (RatQ.ofInt (x.1 * y.2 + x.2 * y.1)) * s =
      (a1 * a2 + dC * b1 * b2) + (a1 * b2 + b1 * a2) * s := by
    rw [RatQ.ofInt_add, RatQ.ofInt_mul, RatQ.ofInt_mul, RatQ.ofInt_mul,
        RatQ.ofInt_add, RatQ.ofInt_mul, RatQ.ofInt_mul,
        CReal.ofRat_add, CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_mul,
        CReal.ofRat_add, CReal.ofRat_mul, CReal.ofRat_mul]
  change CReal.ofRat (RatQ.ofInt (x.1 * y.1 + (d : Int) * x.2 * y.2)) +
      CReal.ofRat (RatQ.ofInt (x.1 * y.2 + x.2 * y.1)) * s =
      (a1 + b1 * s) * (a2 + b2 * s)
  rw [hL, CReal.add_mul (a1 * b2), CReal.add_mul a1, CReal.mul_add a1, CReal.mul_add (b1 * s)]
  have ht1 : a1 * (b2 * s) = a1 * b2 * s := (CReal.mul_assoc a1 b2 s).symm
  have ht2 : b1 * s * a2 = b1 * a2 * s := by
    rw [CReal.mul_assoc b1 s a2, CReal.mul_comm s a2, ← CReal.mul_assoc b1 a2 s]
  have ht3 : b1 * s * (b2 * s) = dC * b1 * b2 := by
    calc b1 * s * (b2 * s)
        = (b1 * b2) * (s * s) := by
            rw [CReal.mul_assoc b1 s (b2 * s), CReal.mul_left_comm s b2 s, ← CReal.mul_assoc b1 b2]
      _ = (b1 * b2) * dC := by rw [hs2]
      _ = dC * (b1 * b2) := CReal.mul_comm _ _
      _ = dC * b1 * b2 := (CReal.mul_assoc dC b1 b2).symm
  rw [ht1, ht2, ht3]
  calc (a1 * a2 + dC * b1 * b2) + (a1 * b2 * s + b1 * a2 * s)
      = a1 * a2 + (dC * b1 * b2 + (a1 * b2 * s + b1 * a2 * s)) := CReal.add_assoc _ _ _
    _ = a1 * a2 + (a1 * b2 * s + (b1 * a2 * s + dC * b1 * b2)) := by
          rw [CReal.add_comm (dC * b1 * b2), CReal.add_assoc]
    _ = (a1 * a2 + a1 * b2 * s) + (b1 * a2 * s + dC * b1 * b2) := (CReal.add_assoc _ _ _).symm

theorem embedZSqrtD_eq_zero_iff {d : Nat} (hd : NotSquareInt d) (x : Int × Int) :
    embedZSqrtD d x = 0 ↔ x = (0, 0) := by
  constructor
  · intro h0
    unfold embedZSqrtD at h0
    let s := sqrtCReal (RatQ.ofNat d) (RatQ.ofNat_nonneg d)
    have h1 : CReal.ofRat (RatQ.ofInt x.1) = -(CReal.ofRat (RatQ.ofInt x.2) * s) := by
      have := congrArg (fun z => z - CReal.ofRat (RatQ.ofInt x.2) * s) h0
      rw [CReal.add_sub_cancel, CReal.zero_sub] at this
      exact this
    have hsq : CReal.ofRat (RatQ.ofInt (x.1 * x.1)) =
        CReal.ofRat (RatQ.ofInt ((d : Int) * (x.2 * x.2))) := by
      rw [RatQ.ofInt_mul, RatQ.ofInt_mul, RatQ.ofInt_mul,
          CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_mul, h1,
          CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]
      have hs2 : s * s = CReal.ofRat (RatQ.ofInt (d : Int)) := by
        rw [← RatQ.ofNat_eq_ofInt]; exact sqrtCReal_sq (RatQ.ofNat d) (RatQ.ofNat_nonneg d)
      calc CReal.ofRat (RatQ.ofInt x.2) * s * (CReal.ofRat (RatQ.ofInt x.2) * s)
          = (CReal.ofRat (RatQ.ofInt x.2) * CReal.ofRat (RatQ.ofInt x.2)) * (s * s) := by
              rw [CReal.mul_assoc, CReal.mul_left_comm s, ← CReal.mul_assoc]
        _ = (CReal.ofRat (RatQ.ofInt x.2) * CReal.ofRat (RatQ.ofInt x.2)) *
              CReal.ofRat (RatQ.ofInt (d : Int)) := by rw [hs2]
        _ = CReal.ofRat (RatQ.ofInt (d : Int)) *
              (CReal.ofRat (RatQ.ofInt x.2) * CReal.ofRat (RatQ.ofInt x.2)) := CReal.mul_comm _ _
    have hint : x.1 * x.1 = (d : Int) * (x.2 * x.2) :=
      RatQ.ofInt_inj (CReal.ofRat_injective hsq)
    have hx2 : x.2 = 0 := by
      by_cases h : x.2 = 0
      · exact h
      · exact False.elim (hd x.1 x.2 h hint)
    have hx1 : x.1 = 0 := by
      rw [hx2, Int.mul_zero, Int.mul_zero] at hint
      rcases Int.mul_eq_zero.mp hint with h | h <;> exact h
    exact Prod.ext hx1 hx2
  · intro hx; rw [hx]; exact embedZSqrtD_ofInt d 0

theorem embedZSqrtD_injective {d : Nat} (hd : NotSquareInt d) {x y : Int × Int}
    (h : embedZSqrtD d x = embedZSqrtD d y) : x = y := by
  have h0 : embedZSqrtD d (zSqrtDSub x y) = 0 := by
    rw [embedZSqrtD_sub, h, CReal.sub_self]
  have hsub := (embedZSqrtD_eq_zero_iff hd (zSqrtDSub x y)).mp h0
  unfold zSqrtDSub at hsub
  have h1 : x.1 - y.1 = 0 := congrArg Prod.fst hsub
  have h2 : x.2 - y.2 = 0 := congrArg Prod.snd hsub
  exact Prod.ext (by omega) (by omega)

theorem zSqrtDNorm_mul (d : Nat) (x y : Int × Int) :
    zSqrtDNorm d (zSqrtDMul d x y) = zSqrtDNorm d x * zSqrtDNorm d y := by
  unfold zSqrtDNorm zSqrtDMul
  dsimp only
  let a := x.1; let b := x.2; let c := y.1; let e := y.2; let D : Int := d
  change (a * c + D * b * e) * (a * c + D * b * e) - D * (a * e + b * c) * (a * e + b * c) =
    (a * a - D * b * b) * (c * c - D * e * e)
  have hL : (a * c + D * b * e) * (a * c + D * b * e) =
      a * a * (c * c) + 2 * (D * a * b * c * e) + D * b * b * (D * e * e) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : a * c * (a * c) = a * a * (c * c) := by ac_rfl
    have t2 : a * c * (D * b * e) = D * a * b * c * e := by ac_rfl
    have t3 : D * b * e * (a * c) = D * a * b * c * e := by ac_rfl
    have t4 : D * b * e * (D * b * e) = D * b * b * (D * e * e) := by ac_rfl
    rw [t1, t2, t3, t4]; omega
  have hR : D * (a * e + b * c) * (a * e + b * c) =
      a * a * (D * e * e) + 2 * (D * a * b * c * e) + D * b * b * (c * c) := by
    rw [Int.mul_add D (a * e) (b * c), Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : D * (a * e) * (a * e) = a * a * (D * e * e) := by ac_rfl
    have t2 : D * (a * e) * (b * c) = D * a * b * c * e := by ac_rfl
    have t3 : D * (b * c) * (a * e) = D * a * b * c * e := by ac_rfl
    have t4 : D * (b * c) * (b * c) = D * b * b * (c * c) := by ac_rfl
    rw [t1, t2, t3, t4]; omega
  have hF : (a * a - D * b * b) * (c * c - D * e * e) =
      a * a * (c * c) - a * a * (D * e * e) - (D * b * b * (c * c) - D * b * b * (D * e * e)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [hL, hR, hF]; omega

/-- Concrete injective embedding `ℤ[√2] ↪ CReal`. -/
def embedZSqrt2 (x : Int × Int) : CReal := embedZSqrtD 2 x

theorem embedZSqrt2_eq (x : Int × Int) :
    embedZSqrt2 x = CReal.ofRat (RatQ.ofInt x.1) + CReal.ofRat (RatQ.ofInt x.2) * sqrt2CReal := rfl
theorem embedZSqrt2_ofInt (m : Int) : embedZSqrt2 (m, 0) = CReal.ofRat (RatQ.ofInt m) :=
  embedZSqrtD_ofInt 2 m
theorem embedZSqrt2_add (x y : Int × Int) :
    embedZSqrt2 (zSqrtDAdd x y) = embedZSqrt2 x + embedZSqrt2 y := embedZSqrtD_add 2 x y
theorem embedZSqrt2_sub (x y : Int × Int) :
    embedZSqrt2 (zSqrtDSub x y) = embedZSqrt2 x - embedZSqrt2 y := embedZSqrtD_sub 2 x y
theorem embedZSqrt2_neg (x : Int × Int) :
    embedZSqrt2 (zSqrtDNeg x) = -embedZSqrt2 x := embedZSqrtD_neg 2 x
theorem embedZSqrt2_mul (x y : Int × Int) :
    embedZSqrt2 (zSqrtDMul 2 x y) = embedZSqrt2 x * embedZSqrt2 y := embedZSqrtD_mul 2 x y
theorem embedZSqrt2_injective {x y : Int × Int} (h : embedZSqrt2 x = embedZSqrt2 y) : x = y :=
  embedZSqrtD_injective notSquareInt_two h

/-- Concrete injective embedding `ℤ[√3] ↪ CReal`. -/
def embedZSqrt3 (x : Int × Int) : CReal := embedZSqrtD 3 x

theorem embedZSqrt3_eq (x : Int × Int) :
    embedZSqrt3 x = CReal.ofRat (RatQ.ofInt x.1) + CReal.ofRat (RatQ.ofInt x.2) * sqrt3CReal := rfl
theorem embedZSqrt3_ofInt (m : Int) : embedZSqrt3 (m, 0) = CReal.ofRat (RatQ.ofInt m) :=
  embedZSqrtD_ofInt 3 m
theorem embedZSqrt3_add (x y : Int × Int) :
    embedZSqrt3 (zSqrtDAdd x y) = embedZSqrt3 x + embedZSqrt3 y := embedZSqrtD_add 3 x y
theorem embedZSqrt3_sub (x y : Int × Int) :
    embedZSqrt3 (zSqrtDSub x y) = embedZSqrt3 x - embedZSqrt3 y := embedZSqrtD_sub 3 x y
theorem embedZSqrt3_neg (x : Int × Int) :
    embedZSqrt3 (zSqrtDNeg x) = -embedZSqrt3 x := embedZSqrtD_neg 3 x
theorem embedZSqrt3_mul (x y : Int × Int) :
    embedZSqrt3 (zSqrtDMul 3 x y) = embedZSqrt3 x * embedZSqrt3 y := embedZSqrtD_mul 3 x y
theorem embedZSqrt3_injective {x y : Int × Int} (h : embedZSqrt3 x = embedZSqrt3 y) : x = y :=
  embedZSqrtD_injective notSquareInt_three h

/-- Operations and injective embedding `ℤ[φ] ↪ CReal` (`(a, b) ↦ a + bφ`). -/
def zPhiAdd (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
def zPhiSub (x y : Int × Int) : Int × Int := (x.1 - y.1, x.2 - y.2)
def zPhiNeg (x : Int × Int) : Int × Int := (-x.1, -x.2)
def zPhiMul (x y : Int × Int) : Int × Int :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
def zPhiConj (x : Int × Int) : Int × Int := (x.1 + x.2, -x.2)
def zPhiNorm (x : Int × Int) : Int := x.1 * x.1 + x.1 * x.2 - x.2 * x.2

def embedZPhi (x : Int × Int) : CReal :=
  CReal.ofRat (RatQ.ofInt x.1) + CReal.ofRat (RatQ.ofInt x.2) * phiCReal

theorem embedZPhi_ofInt (m : Int) : embedZPhi (m, 0) = CReal.ofRat (RatQ.ofInt m) := by
  unfold embedZPhi
  change CReal.ofRat (RatQ.ofInt m) + 0 * phiCReal = CReal.ofRat (RatQ.ofInt m)
  rw [CReal.zero_mul, CReal.add_zero]

theorem embedZPhi_add (x y : Int × Int) :
    embedZPhi (zPhiAdd x y) = embedZPhi x + embedZPhi y := by
  unfold embedZPhi zPhiAdd
  rw [RatQ.ofInt_add, RatQ.ofInt_add, CReal.ofRat_add, CReal.ofRat_add, CReal.add_mul]
  let a1 := CReal.ofRat (RatQ.ofInt x.1)
  let a2 := CReal.ofRat (RatQ.ofInt y.1)
  let b1 := CReal.ofRat (RatQ.ofInt x.2) * phiCReal
  let b2 := CReal.ofRat (RatQ.ofInt y.2) * phiCReal
  change (a1 + a2) + (b1 + b2) = (a1 + b1) + (a2 + b2)
  calc (a1 + a2) + (b1 + b2)
      = a1 + (a2 + (b1 + b2)) := CReal.add_assoc _ _ _
    _ = a1 + (b1 + (a2 + b2)) := by rw [CReal.add_left_comm a2 b1 b2]
    _ = (a1 + b1) + (a2 + b2) := (CReal.add_assoc _ _ _).symm

theorem embedZPhi_neg (x : Int × Int) : embedZPhi (zPhiNeg x) = -embedZPhi x := by
  unfold embedZPhi zPhiNeg
  rw [RatQ.ofInt_neg, RatQ.ofInt_neg, CReal.ofRat_neg, CReal.ofRat_neg,
      CReal.neg_mul, CReal.neg_add]

theorem embedZPhi_sub (x y : Int × Int) :
    embedZPhi (zPhiSub x y) = embedZPhi x - embedZPhi y := by
  have h : zPhiSub x y = zPhiAdd x (zPhiNeg y) := by
    unfold zPhiSub zPhiAdd zPhiNeg; apply Prod.ext <;> omega
  rw [h, embedZPhi_add, embedZPhi_neg, CReal.sub_eq_add_neg]

theorem embedZPhi_mul (x y : Int × Int) :
    embedZPhi (zPhiMul x y) = embedZPhi x * embedZPhi y := by
  unfold embedZPhi zPhiMul
  let a1 := CReal.ofRat (RatQ.ofInt x.1)
  let b1 := CReal.ofRat (RatQ.ofInt x.2)
  let a2 := CReal.ofRat (RatQ.ofInt y.1)
  let b2 := CReal.ofRat (RatQ.ofInt y.2)
  have hL : CReal.ofRat (RatQ.ofInt (x.1 * y.1 + x.2 * y.2)) +
      CReal.ofRat (RatQ.ofInt (x.1 * y.2 + x.2 * y.1 + x.2 * y.2)) * phiCReal =
      (a1 * a2 + b1 * b2) + (a1 * b2 + b1 * a2 + b1 * b2) * phiCReal := by
    rw [RatQ.ofInt_add, RatQ.ofInt_mul, RatQ.ofInt_mul,
        RatQ.ofInt_add, RatQ.ofInt_add, RatQ.ofInt_mul, RatQ.ofInt_mul, RatQ.ofInt_mul,
        CReal.ofRat_add, CReal.ofRat_mul, CReal.ofRat_mul,
        CReal.ofRat_add, CReal.ofRat_add, CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_mul]
  change CReal.ofRat (RatQ.ofInt (x.1 * y.1 + x.2 * y.2)) +
      CReal.ofRat (RatQ.ofInt (x.1 * y.2 + x.2 * y.1 + x.2 * y.2)) * phiCReal =
      (a1 + b1 * phiCReal) * (a2 + b2 * phiCReal)
  rw [hL, CReal.add_mul (a1 * b2 + b1 * a2), CReal.add_mul (a1 * b2),
      CReal.add_mul a1, CReal.mul_add a1, CReal.mul_add (b1 * phiCReal)]
  have ht1 : a1 * (b2 * phiCReal) = a1 * b2 * phiCReal := (CReal.mul_assoc a1 b2 phiCReal).symm
  have ht2 : b1 * phiCReal * a2 = b1 * a2 * phiCReal := by
    rw [CReal.mul_assoc b1 phiCReal a2, CReal.mul_comm phiCReal a2, ← CReal.mul_assoc b1 a2 phiCReal]
  have ht3 : b1 * phiCReal * (b2 * phiCReal) = b1 * b2 * phiCReal + b1 * b2 := by
    calc b1 * phiCReal * (b2 * phiCReal)
        = (b1 * b2) * (phiCReal * phiCReal) := by
            rw [CReal.mul_assoc b1 phiCReal (b2 * phiCReal),
                CReal.mul_left_comm phiCReal b2 phiCReal, ← CReal.mul_assoc b1 b2]
      _ = (b1 * b2) * (phiCReal + 1) := by rw [phiCReal_sq]
      _ = b1 * b2 * phiCReal + b1 * b2 := by rw [CReal.mul_add, CReal.mul_one]
  rw [ht1, ht2, ht3]
  let p1 := a1 * a2; let p2 := b1 * b2
  let q1 := a1 * b2 * phiCReal; let q2 := b1 * a2 * phiCReal; let q3 := b1 * b2 * phiCReal
  change (p1 + p2) + ((q1 + q2) + q3) = (p1 + q1) + (q2 + (q3 + p2))
  calc (p1 + p2) + ((q1 + q2) + q3)
      = p1 + (p2 + (q1 + (q2 + q3))) := by rw [CReal.add_assoc p1 p2, CReal.add_assoc q1 q2 q3]
    _ = p1 + (q1 + (p2 + (q2 + q3))) := by rw [CReal.add_left_comm p2 q1]
    _ = p1 + (q1 + (q2 + (q3 + p2))) := by
          rw [CReal.add_comm p2 (q2 + q3), CReal.add_assoc q2 q3 p2]
    _ = (p1 + q1) + (q2 + (q3 + p2)) := (CReal.add_assoc p1 q1 _).symm

theorem two_mul_embedZPhi (x : Int × Int) :
    2 * embedZPhi x = embedZSqrtD 5 (2 * x.1 + x.2, x.2) := by
  unfold embedZPhi embedZSqrtD
  rw [CReal.mul_add, CReal.mul_left_comm (2 : CReal) (CReal.ofRat (RatQ.ofInt x.2)) phiCReal,
      two_mul_phiCReal, CReal.mul_add, CReal.mul_one]
  have h2a : (2 : CReal) * CReal.ofRat (RatQ.ofInt x.1) = CReal.ofRat (RatQ.ofInt (2 * x.1)) := by
    change CReal.ofRat (RatQ.ofInt 2) * CReal.ofRat (RatQ.ofInt x.1) = _
    rw [← CReal.ofRat_mul, ← RatQ.ofInt_mul]
  rw [h2a, ← CReal.add_assoc, ← CReal.ofRat_add, ← RatQ.ofInt_add]
  rfl

theorem embedZPhi_injective {x y : Int × Int} (h : embedZPhi x = embedZPhi y) : x = y := by
  have h2 := congrArg (fun z => (2 : CReal) * z) h
  rw [two_mul_embedZPhi x, two_mul_embedZPhi y] at h2
  have hp := embedZSqrtD_injective notSquareInt_five h2
  rcases Prod.mk.inj hp with ⟨h1, h2'⟩
  exact Prod.ext (by omega) h2'

theorem zPhiNorm_mul (x y : Int × Int) : zPhiNorm (zPhiMul x y) = zPhiNorm x * zPhiNorm y := by
  unfold zPhiNorm zPhiMul
  dsimp only
  let a := x.1; let b := x.2; let c := y.1; let d := y.2
  change (a * c + b * d) * (a * c + b * d) +
    (a * c + b * d) * (a * d + b * c + b * d) -
    (a * d + b * c + b * d) * (a * d + b * c + b * d) =
    (a * a + a * b - b * b) * (c * c + c * d - d * d)
  have h1 : (a * c + b * d) * (a * c + b * d) +
      (a * c + b * d) * (a * d + b * c + b * d) -
      (a * d + b * c + b * d) * (a * d + b * c + b * d) =
      a * a * c * c + a * a * c * d - a * a * d * d +
      a * b * c * c + a * b * c * d - a * b * d * d -
      b * b * c * c - b * b * c * d + b * b * d * d := by
    simp only [Int.add_mul, Int.mul_add]
    have e1 : a * c * (b * d) = a * b * c * d := by ac_rfl
    have e2 : b * d * (a * c) = a * b * c * d := by ac_rfl
    have e3 : a * c * (a * c) = a * a * c * c := by ac_rfl
    have e4 : b * d * (b * d) = b * b * d * d := by ac_rfl
    have e5 : a * c * (a * d) = a * a * c * d := by ac_rfl
    have e6 : a * c * (b * c) = a * b * c * c := by ac_rfl
    have e7 : b * d * (a * d) = a * b * d * d := by ac_rfl
    have e8 : b * d * (b * c) = b * b * c * d := by ac_rfl
    have e9 : a * d * (a * d) = a * a * d * d := by ac_rfl
    have e10 : a * d * (b * c) = a * b * c * d := by ac_rfl
    have e11 : a * d * (b * d) = a * b * d * d := by ac_rfl
    have e12 : b * c * (a * d) = a * b * c * d := by ac_rfl
    have e13 : b * c * (b * c) = b * b * c * c := by ac_rfl
    have e14 : b * c * (b * d) = b * b * c * d := by ac_rfl
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]
    omega
  have h2 : (a * a + a * b - b * b) * (c * c + c * d - d * d) =
      a * a * c * c + a * a * c * d - a * a * d * d +
      a * b * c * c + a * b * c * d - a * b * d * d -
      b * b * c * c - b * b * c * d + b * b * d * d := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    omega
  rw [h1, h2]

/-- Operations and injective embedding `ℤ[φ, √2] ↪ CReal` (`((a,b),(c,d)) ↦ (a+bφ) + (c+dφ)√2`). -/
def zPhiSqrt2Add (x y : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) :=
  (zPhiAdd x.1 y.1, zPhiAdd x.2 y.2)
def zPhiSqrt2Sub (x y : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) :=
  (zPhiSub x.1 y.1, zPhiSub x.2 y.2)
def zPhiSqrt2Neg (x : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) :=
  (zPhiNeg x.1, zPhiNeg x.2)
def zPhiSqrt2Mul (x y : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) :=
  (zPhiAdd (zPhiMul x.1 y.1) (zPhiMul (2, 0) (zPhiMul x.2 y.2)),
   zPhiAdd (zPhiMul x.1 y.2) (zPhiMul x.2 y.1))

def embedZPhiSqrt2 (x : (Int × Int) × (Int × Int)) : CReal :=
  embedZPhi x.1 + embedZPhi x.2 * sqrt2CReal

theorem embedZPhiSqrt2_ofInt (m : Int) :
    embedZPhiSqrt2 ((m, 0), (0, 0)) = CReal.ofRat (RatQ.ofInt m) := by
  unfold embedZPhiSqrt2
  rw [embedZPhi_ofInt m, embedZPhi_ofInt 0]
  change CReal.ofRat (RatQ.ofInt m) + 0 * sqrt2CReal = CReal.ofRat (RatQ.ofInt m)
  rw [CReal.zero_mul, CReal.add_zero]

theorem embedZPhiSqrt2_add (x y : (Int × Int) × (Int × Int)) :
    embedZPhiSqrt2 (zPhiSqrt2Add x y) = embedZPhiSqrt2 x + embedZPhiSqrt2 y := by
  unfold embedZPhiSqrt2 zPhiSqrt2Add
  rw [embedZPhi_add, embedZPhi_add, CReal.add_mul]
  let a1 := embedZPhi x.1; let a2 := embedZPhi y.1
  let b1 := embedZPhi x.2 * sqrt2CReal; let b2 := embedZPhi y.2 * sqrt2CReal
  change (a1 + a2) + (b1 + b2) = (a1 + b1) + (a2 + b2)
  calc (a1 + a2) + (b1 + b2)
      = a1 + (a2 + (b1 + b2)) := CReal.add_assoc _ _ _
    _ = a1 + (b1 + (a2 + b2)) := by rw [CReal.add_left_comm a2 b1 b2]
    _ = (a1 + b1) + (a2 + b2) := (CReal.add_assoc _ _ _).symm

theorem embedZPhiSqrt2_neg (x : (Int × Int) × (Int × Int)) :
    embedZPhiSqrt2 (zPhiSqrt2Neg x) = -embedZPhiSqrt2 x := by
  unfold embedZPhiSqrt2 zPhiSqrt2Neg
  rw [embedZPhi_neg, embedZPhi_neg, CReal.neg_mul, CReal.neg_add]

theorem embedZPhiSqrt2_sub (x y : (Int × Int) × (Int × Int)) :
    embedZPhiSqrt2 (zPhiSqrt2Sub x y) = embedZPhiSqrt2 x - embedZPhiSqrt2 y := by
  have h : zPhiSqrt2Sub x y = zPhiSqrt2Add x (zPhiSqrt2Neg y) := by
    unfold zPhiSqrt2Sub zPhiSqrt2Add zPhiSqrt2Neg zPhiSub zPhiAdd zPhiNeg
    apply Prod.ext <;> (apply Prod.ext <;> dsimp only <;> omega)
  rw [h, embedZPhiSqrt2_add, embedZPhiSqrt2_neg, CReal.sub_eq_add_neg]

theorem embedZPhiSqrt2_mul (x y : (Int × Int) × (Int × Int)) :
    embedZPhiSqrt2 (zPhiSqrt2Mul x y) = embedZPhiSqrt2 x * embedZPhiSqrt2 y := by
  unfold embedZPhiSqrt2 zPhiSqrt2Mul
  rw [embedZPhi_add, embedZPhi_mul, embedZPhi_mul, embedZPhi_ofInt 2, embedZPhi_mul,
      embedZPhi_add, embedZPhi_mul, embedZPhi_mul, CReal.add_mul,
      CReal.add_mul, CReal.mul_add, CReal.mul_add]
  let a1 := embedZPhi x.1; let b1 := embedZPhi x.2
  let a2 := embedZPhi y.1; let b2 := embedZPhi y.2
  have ht1 : a1 * (b2 * sqrt2CReal) = a1 * b2 * sqrt2CReal := (CReal.mul_assoc a1 b2 sqrt2CReal).symm
  have ht2 : b1 * sqrt2CReal * a2 = b1 * a2 * sqrt2CReal := by
    rw [CReal.mul_assoc b1 sqrt2CReal a2, CReal.mul_comm sqrt2CReal a2, ← CReal.mul_assoc b1 a2 sqrt2CReal]
  have ht3 : b1 * sqrt2CReal * (b2 * sqrt2CReal) = CReal.ofRat (RatQ.ofInt 2) * (b1 * b2) := by
    calc b1 * sqrt2CReal * (b2 * sqrt2CReal)
        = (b1 * b2) * (sqrt2CReal * sqrt2CReal) := by
            rw [CReal.mul_assoc b1 sqrt2CReal (b2 * sqrt2CReal),
                CReal.mul_left_comm sqrt2CReal b2 sqrt2CReal, ← CReal.mul_assoc b1 b2]
      _ = (b1 * b2) * 2 := by rw [sqrt2CReal_sq]
      _ = 2 * (b1 * b2) := CReal.mul_comm _ _
  change (a1 * a2 + CReal.ofRat (RatQ.ofInt 2) * (b1 * b2)) +
      (a1 * b2 * sqrt2CReal + b1 * a2 * sqrt2CReal) =
      (a1 * a2 + a1 * (b2 * sqrt2CReal)) + (b1 * sqrt2CReal * a2 + b1 * sqrt2CReal * (b2 * sqrt2CReal))
  rw [ht1, ht2, ht3]
  let p1 := a1 * a2; let p2 := CReal.ofRat (RatQ.ofInt 2) * (b1 * b2)
  let q1 := a1 * b2 * sqrt2CReal; let q2 := b1 * a2 * sqrt2CReal
  calc (p1 + p2) + (q1 + q2)
      = p1 + (p2 + (q1 + q2)) := CReal.add_assoc _ _ _
    _ = p1 + (q1 + (q2 + p2)) := by rw [CReal.add_comm p2 (q1 + q2), CReal.add_assoc q1 q2 p2]
    _ = (p1 + q1) + (q2 + p2) := (CReal.add_assoc p1 q1 _).symm

/-- 2-adic infinite descent proving `a² + b² = 2(c² + d²)` and `2ab + b² = 2(2cd + d²)` has only
    the zero solution `(0, 0, 0, 0)` over `ℤ`. -/
private theorem zPhiSqrt2_descent :
    ∀ n : Nat, ∀ a b c d : Int,
      a.natAbs + b.natAbs + c.natAbs + d.natAbs ≤ n →
      a * a + b * b = 2 * (c * c + d * d) →
      2 * a * b + b * b = 2 * (2 * c * d + d * d) →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro n
  induction n with
  | zero => intro a b c d h _ _; exact ⟨by omega, by omega, by omega, by omega⟩
  | succ k ih =>
    intro a b c d hsum h1 h2
    have h2ab : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
    have hbmod : (b * b) % 2 = 0 := by omega
    rw [Int.mul_emod] at hbmod
    have hb_even : b % 2 = 0 := by
      have : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases this with h0 | h1'
      · exact h0
      · rw [h1'] at hbmod; omega
    obtain ⟨b', hb'⟩ : 2 ∣ b := Int.dvd_of_emod_eq_zero hb_even
    have hamod : (a * a) % 2 = 0 := by
      have : b * b = 4 * (b' * b') := by rw [hb']; ac_rfl
      omega
    rw [Int.mul_emod] at hamod
    have ha_even : a % 2 = 0 := by
      have : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases this with h0 | h1'
      · exact h0
      · rw [h1'] at hamod; omega
    obtain ⟨a', ha'⟩ : 2 ∣ a := Int.dvd_of_emod_eq_zero ha_even
    have h1' : c * c + d * d = 2 * (a' * a' + b' * b') := by
      have ha2 : a * a = 4 * (a' * a') := by rw [ha']; ac_rfl
      have hb2 : b * b = 4 * (b' * b') := by rw [hb']; ac_rfl
      omega
    have h2' : 2 * c * d + d * d = 2 * (2 * a' * b' + b' * b') := by
      have hab : 2 * a * b = 8 * (a' * b') := by rw [ha', hb']; ac_rfl
      have h2a'b' : 2 * a' * b' = 2 * (a' * b') := Int.mul_assoc 2 a' b'
      have hb2 : b * b = 4 * (b' * b') := by rw [hb']; ac_rfl
      omega
    have haa : a.natAbs = 2 * a'.natAbs := by rw [ha', Int.natAbs_mul]; rfl
    have hba : b.natAbs = 2 * b'.natAbs := by rw [hb', Int.natAbs_mul]; rfl
    if ha0 : a' = 0 then
      if hb0 : b' = 0 then
        rw [ha0, hb0] at h1'
        have hc0 : c * c ≥ 0 := int_sq_nonneg c
        have hd0 : d * d ≥ 0 := int_sq_nonneg d
        have hcc0 : c * c = 0 := by omega
        have hdd0 : d * d = 0 := by omega
        have hc_eq : c = 0 := by rcases Int.mul_eq_zero.mp hcc0 with h | h <;> exact h
        have hd_eq : d = 0 := by rcases Int.mul_eq_zero.mp hdd0 with h | h <;> exact h
        exact ⟨by rw [ha', ha0]; rfl, by rw [hb', hb0]; rfl, hc_eq, hd_eq⟩
      else
        have hsmall : c.natAbs + d.natAbs + a'.natAbs + b'.natAbs ≤ k := by omega
        have ⟨hc0, hd0, ha'0, hb'0⟩ := ih c d a' b' hsmall h1' h2'
        exact ⟨by rw [ha', ha'0]; rfl, by rw [hb', hb'0]; rfl, hc0, hd0⟩
    else
      have hsmall : c.natAbs + d.natAbs + a'.natAbs + b'.natAbs ≤ k := by omega
      have ⟨hc0, hd0, ha'0, hb'0⟩ := ih c d a' b' hsmall h1' h2'
      exact ⟨by rw [ha', ha'0]; rfl, by rw [hb', hb'0]; rfl, hc0, hd0⟩

theorem embedZPhiSqrt2_injective {x y : (Int × Int) × (Int × Int)}
    (h : embedZPhiSqrt2 x = embedZPhiSqrt2 y) : x = y := by
  have h0 : embedZPhiSqrt2 (zPhiSqrt2Sub x y) = 0 := by
    rw [embedZPhiSqrt2_sub, h, CReal.sub_self]
  let u := zPhiSqrt2Sub x y
  change embedZPhi u.1 + embedZPhi u.2 * sqrt2CReal = 0 at h0
  have h1 : embedZPhi u.1 = -(embedZPhi u.2 * sqrt2CReal) := by
    have := congrArg (fun z => z - embedZPhi u.2 * sqrt2CReal) h0
    rw [CReal.add_sub_cancel, CReal.zero_sub] at this
    exact this
  have hsq : embedZPhi (zPhiMul u.1 u.1) = embedZPhi (zPhiMul (2, 0) (zPhiMul u.2 u.2)) := by
    rw [embedZPhi_mul, embedZPhi_mul, embedZPhi_ofInt 2, embedZPhi_mul, h1,
        CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]
    calc embedZPhi u.2 * sqrt2CReal * (embedZPhi u.2 * sqrt2CReal)
        = (embedZPhi u.2 * embedZPhi u.2) * (sqrt2CReal * sqrt2CReal) := by
            rw [CReal.mul_assoc, CReal.mul_left_comm sqrt2CReal, ← CReal.mul_assoc]
      _ = (embedZPhi u.2 * embedZPhi u.2) * 2 := by rw [sqrt2CReal_sq]
      _ = 2 * (embedZPhi u.2 * embedZPhi u.2) := CReal.mul_comm _ _
  have heq := embedZPhi_injective hsq
  unfold zPhiMul at heq
  have ha1 : u.1.1 * u.1.1 + u.1.2 * u.1.2 = 2 * (u.2.1 * u.2.1 + u.2.2 * u.2.2) := by
    have hfst := congrArg Prod.fst heq; dsimp only at hfst; omega
  have ha2 : 2 * u.1.1 * u.1.2 + u.1.2 * u.1.2 = 2 * (2 * u.2.1 * u.2.2 + u.2.2 * u.2.2) := by
    have hsnd := congrArg Prod.snd heq; dsimp only at hsnd
    have e1 : u.1.1 * u.1.2 + u.1.2 * u.1.1 = 2 * u.1.1 * u.1.2 := by
      have : u.1.2 * u.1.1 = u.1.1 * u.1.2 := Int.mul_comm _ _
      have : 2 * u.1.1 * u.1.2 = 2 * (u.1.1 * u.1.2) := Int.mul_assoc _ _ _
      omega
    have e2 : u.2.1 * u.2.2 + u.2.2 * u.2.1 = 2 * u.2.1 * u.2.2 := by
      have : u.2.2 * u.2.1 = u.2.1 * u.2.2 := Int.mul_comm _ _
      have : 2 * u.2.1 * u.2.2 = 2 * (u.2.1 * u.2.2) := Int.mul_assoc _ _ _
      omega
    omega
  have ⟨h11, h12, h21, h22⟩ := zPhiSqrt2_descent _ u.1.1 u.1.2 u.2.1 u.2.2 (Nat.le_refl _) ha1 ha2
  dsimp only [u, zPhiSqrt2Sub, zPhiSub] at h11 h12 h21 h22
  exact Prod.ext (Prod.ext (by omega) (by omega)) (Prod.ext (by omega) (by omega))

/-! ### Part 3: Universal Polymorphic Chebyshev Ring-Bridge (`RingEmbed`) -/

def chebHomCReal : Nat → CReal → CReal → CReal
  | 0, _, _ => 2
  | 1, x, _ => x
  | n + 2, x, q => x * chebHomCReal (n + 1) x q - q * q * chebHomCReal n x q

theorem chebHomCReal_eq_pow_mul_cheb2 (x q t : CReal) (hqt : q * t = x) :
    ∀ n : Nat, chebHomCReal n x q = creal_pow q n * cheb2 n t
  | 0 => by simp only [chebHomCReal, creal_pow, cheb2, CReal.one_mul]
  | 1 => by simp only [chebHomCReal, creal_pow, cheb2, CReal.one_mul, hqt]
  | n + 2 => by
    have ih1 := chebHomCReal_eq_pow_mul_cheb2 x q t hqt (n + 1)
    have ih0 := chebHomCReal_eq_pow_mul_cheb2 x q t hqt n
    simp only [chebHomCReal, ih1, ih0, cheb2]
    rw [CReal.mul_sub]
    have h1 : x * (creal_pow q (n + 1) * cheb2 (n + 1) t) =
        creal_pow q (n + 2) * (t * cheb2 (n + 1) t) := by
      rw [← hqt, creal_pow_succ q (n + 1)]
      calc (q * t) * (creal_pow q (n + 1) * cheb2 (n + 1) t)
          = q * (t * (creal_pow q (n + 1) * cheb2 (n + 1) t)) := CReal.mul_assoc _ _ _
        _ = q * (creal_pow q (n + 1) * (t * cheb2 (n + 1) t)) := by
              rw [CReal.mul_left_comm t (creal_pow q (n + 1))]
        _ = (q * creal_pow q (n + 1)) * (t * cheb2 (n + 1) t) := (CReal.mul_assoc _ _ _).symm
        _ = (creal_pow q (n + 1) * q) * (t * cheb2 (n + 1) t) := by rw [CReal.mul_comm q]
    have h2 : q * q * (creal_pow q n * cheb2 n t) = creal_pow q (n + 2) * cheb2 n t := by
      rw [creal_pow_succ q (n + 1), creal_pow_succ q n]
      calc q * q * (creal_pow q n * cheb2 n t)
          = (creal_pow q n * (q * q)) * cheb2 n t := by
              rw [← CReal.mul_assoc (q * q), CReal.mul_comm (q * q) (creal_pow q n)]
        _ = (creal_pow q n * q * q) * cheb2 n t := by rw [CReal.mul_assoc (creal_pow q n) q q]
    rw [h1, h2]

theorem isRealPiRational_implies_cheb2_eq_two {θ : CReal} (h : IsRealPiRational θ) :
    ∃ n : Nat, 1 ≤ n ∧ cheb2 n (2 * cosCReal θ) = 2 := by
  rcases h with ⟨m, k, hk, hrat⟩
  refine ⟨2 * k, by omega, ?_⟩
  have hmul2 := congrArg (fun z => (2 : CReal) * z) hrat
  have hL : (2 : CReal) * (CReal.ofRat (RatQ.ofNat k) * θ) =
      CReal.ofRat (RatQ.ofNat (2 * k)) * θ := by
    rw [← CReal.mul_assoc]
    apply congrArg (fun z => z * θ)
    change CReal.ofRat (RatQ.ofNat 2) * CReal.ofRat (RatQ.ofNat k) = _
    rw [← CReal.ofRat_mul, ← RatQ.ofNat_mul]
  have hR : (2 : CReal) * (CReal.ofRat (RatQ.ofInt m) * piCReal) =
      CReal.ofRat (RatQ.ofInt (2 * m)) * piCReal := by
    rw [← CReal.mul_assoc]
    apply congrArg (fun z => z * piCReal)
    change CReal.ofRat (RatQ.ofInt 2) * CReal.ofRat (RatQ.ofInt m) = _
    rw [← CReal.ofRat_mul, ← RatQ.ofInt_mul]
  rw [hL, hR] at hmul2
  rw [← two_mul_cosCReal_nat_mul θ (2 * k), hmul2, cosCReal_two_int_mul_pi m, CReal.mul_one]

theorem isRealPiRational_implies_chebHomCReal {θ x q : CReal}
    (hcos : q * (2 * cosCReal θ) = x) (h : IsRealPiRational θ) :
    ∃ n : Nat, 1 ≤ n ∧ chebHomCReal n x q = 2 * creal_pow q n := by
  obtain ⟨n, hn, hcheb⟩ := isRealPiRational_implies_cheb2_eq_two h
  refine ⟨n, hn, ?_⟩
  rw [chebHomCReal_eq_pow_mul_cheb2 x q (2 * cosCReal θ) hcos n, hcheb, CReal.mul_comm]

theorem isRealPiRational_sq_implies_chebHomCReal {θ α q : CReal}
    (hcos : q * (4 * cosCReal θ * cosCReal θ) = α) (h : IsRealPiRational θ) :
    ∃ n : Nat, 1 ≤ n ∧ chebHomCReal n (α - 2 * q) q = 2 * creal_pow q n := by
  have h2t : 2 * θ = θ + θ := by
    have h2 : (2 : CReal) = 1 + 1 := by
      change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rw [h2, CReal.add_mul, CReal.one_mul]
  have h2cos : q * (2 * cosCReal (2 * θ)) = α - 2 * q := by
    rw [h2t, cosCReal_double θ, CReal.mul_sub, CReal.mul_one, ← CReal.mul_assoc 2,
        ← CReal.mul_assoc 2]
    have h4 : (2 : CReal) * 2 = 4 := by
      change CReal.ofRat 2 * CReal.ofRat 2 = CReal.ofRat 4
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rw [h4, CReal.mul_sub, hcos, CReal.mul_comm q 2]
  exact isRealPiRational_implies_chebHomCReal h2cos (isRealPiRational_two_mul_of h)

/-- Universal constructive injective ring embedding into `CReal`. -/
structure RingEmbed (R : Type) where
  zero      : R
  one       : R
  add       : R → R → R
  sub       : R → R → R
  mul       : R → R → R
  ofInt     : Int → R
  toCReal   : R → CReal
  map_zero  : toCReal zero = 0
  map_one   : toCReal one = 1
  map_add   : ∀ x y, toCReal (add x y) = toCReal x + toCReal y
  map_sub   : ∀ x y, toCReal (sub x y) = toCReal x - toCReal y
  map_mul   : ∀ x y, toCReal (mul x y) = toCReal x * toCReal y
  map_ofInt : ∀ m, toCReal (ofInt m) = CReal.ofRat (RatQ.ofInt m)
  injective : ∀ {x y}, toCReal x = toCReal y → x = y

def powRing {R : Type} (E : RingEmbed R) (x : R) : Nat → R
  | 0 => E.one
  | n + 1 => E.mul (powRing E x n) x

theorem map_powRing {R : Type} (E : RingEmbed R) (x : R) :
    ∀ n : Nat, E.toCReal (powRing E x n) = creal_pow (E.toCReal x) n
  | 0 => E.map_one
  | n + 1 => by rw [powRing, E.map_mul, map_powRing E x n, creal_pow_succ]

def chebHomRing {R : Type} (E : RingEmbed R) : Nat → R → R → R
  | 0, _, _ => E.ofInt 2
  | 1, x, _ => x
  | n + 2, x, q => E.sub (E.mul x (chebHomRing E (n + 1) x q))
      (E.mul (E.mul q q) (chebHomRing E n x q))

theorem map_chebHomRing {R : Type} (E : RingEmbed R) (x q : R) :
    ∀ n : Nat, E.toCReal (chebHomRing E n x q) = chebHomCReal n (E.toCReal x) (E.toCReal q)
  | 0 => E.map_ofInt 2
  | 1 => rfl
  | n + 2 => by
    simp only [chebHomRing, chebHomCReal, E.map_sub, E.map_mul,
      map_chebHomRing E x q (n + 1), map_chebHomRing E x q n]

/-- **Universal Ring-Bridge Theorem (linear cosine)**:
    for ANY injective ring embedding `E : RingEmbed R`, if `q * (2 cos θ) = α` in `CReal`
    and `IsRealPiRational θ`, then `∃ n ≥ 1, chebHomRing E n α q = 2 * q^n` in `R`. -/
theorem isRealPiRational_implies_chebHomRing {R : Type} (E : RingEmbed R)
    {θ : CReal} {α q : R}
    (hcos : E.toCReal q * (2 * cosCReal θ) = E.toCReal α) (h : IsRealPiRational θ) :
    ∃ n : Nat, 1 ≤ n ∧ chebHomRing E n α q = E.mul (E.ofInt 2) (powRing E q n) := by
  obtain ⟨n, hn, hC⟩ := isRealPiRational_implies_chebHomCReal hcos h
  refine ⟨n, hn, E.injective ?_⟩
  rw [map_chebHomRing, E.map_mul, E.map_ofInt 2, map_powRing]
  exact hC

/-- **Universal Ring-Bridge Theorem (squared cosine)**:
    if `q * (4 cos² θ) = α` in `CReal` and `IsRealPiRational θ`, then
    `∃ n ≥ 1, chebHomRing E n (α - 2q) q = 2 * q^n` in `R`. -/
theorem isRealPiRational_sq_implies_chebHomRing {R : Type} (E : RingEmbed R)
    {θ : CReal} {α q : R}
    (hcos : E.toCReal q * (4 * cosCReal θ * cosCReal θ) = E.toCReal α) (h : IsRealPiRational θ) :
    ∃ n : Nat, 1 ≤ n ∧
      chebHomRing E n (E.sub α (E.mul (E.ofInt 2) q)) q = E.mul (E.ofInt 2) (powRing E q n) := by
  obtain ⟨n, hn, hC⟩ := isRealPiRational_sq_implies_chebHomCReal hcos h
  refine ⟨n, hn, E.injective ?_⟩
  rw [map_chebHomRing, E.map_sub, E.map_mul, E.map_ofInt 2, E.map_mul, E.map_ofInt 2, map_powRing]
  exact hC

/-- **Universal Ring-Bridge Theorem (reciprocal squared cosine, e.g. `V720` `chebRecip`)**:
    if `w * (4 cos² θ) = 1` in `CReal` and `IsRealPiRational θ`, then
    `∃ n ≥ 1, chebHomRing E n (1 - 2w) w = 2 * w^n` in `R`. -/
theorem isRealPiRational_recip_implies_chebHomRing {R : Type} (E : RingEmbed R)
    {θ : CReal} {w : R}
    (hcos : E.toCReal w * (4 * cosCReal θ * cosCReal θ) = 1) (h : IsRealPiRational θ) :
    ∃ n : Nat, 1 ≤ n ∧
      chebHomRing E n (E.sub E.one (E.mul (E.ofInt 2) w)) w = E.mul (E.ofInt 2) (powRing E w n) :=
  isRealPiRational_sq_implies_chebHomRing E (α := E.one) (q := w) (by rw [E.map_one]; exact hcos) h

/-- Polynomial cleared-evaluation bridge matching homogenized Chebyshev evaluation `chebC` / `evalClearedZPhi` / `evalClearedS2`. -/
def polyAddC : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | a :: as, b :: bs => (a + b) :: polyAddC as bs

def polySubC : List Int → List Int → List Int
  | [], [] => []
  | a :: as, [] => a :: as
  | [], b :: bs => (-b) :: polySubC [] bs
  | a :: as, b :: bs => (a - b) :: polySubC as bs

def chebPolyC : Nat → List Int
  | 0 => [2]
  | 1 => [0, 1]
  | n + 2 => polySubC (0 :: chebPolyC (n + 1)) (chebPolyC n)

private theorem polySubC_length (P Q : List Int) :
    (polySubC P Q).length = max P.length Q.length := by
  induction P generalizing Q with
  | nil =>
    induction Q with
    | nil => rfl
    | cons b bs ihq => simp [polySubC, ihq]
  | cons a as ih =>
    cases Q with
    | nil => simp [polySubC]
    | cons b bs => simp [polySubC, ih]

theorem chebPolyC_length : ∀ n : Nat, (chebPolyC n).length = n + 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    unfold chebPolyC
    rw [polySubC_length]
    simp only [List.length_cons, chebPolyC_length (n + 1), chebPolyC_length n]
    omega

def evalPolyCReal : List Int → CReal → CReal
  | [], _ => 0
  | c :: cs, t => CReal.ofRat (RatQ.ofInt c) + t * evalPolyCReal cs t

theorem evalPolyCReal_polySubC (P Q : List Int) (t : CReal) :
    evalPolyCReal (polySubC P Q) t = evalPolyCReal P t - evalPolyCReal Q t := by
  induction P generalizing Q with
  | nil =>
    induction Q with
    | nil => simp [polySubC, evalPolyCReal, CReal.sub_self]
    | cons b bs ih =>
      simp only [polySubC, evalPolyCReal]
      rw [ih, RatQ.ofInt_neg, CReal.ofRat_neg]
      change -CReal.ofRat (RatQ.ofInt b) + t * (0 - evalPolyCReal bs t) =
        0 - (CReal.ofRat (RatQ.ofInt b) + t * evalPolyCReal bs t)
      rw [CReal.zero_sub, CReal.zero_sub, CReal.mul_neg, CReal.neg_add]
  | cons a as ih =>
    cases Q with
    | nil =>
      simp only [polySubC, evalPolyCReal, CReal.sub_zero]
    | cons b bs =>
      simp only [polySubC, evalPolyCReal]
      rw [ih bs, RatQ.ofInt_sub, CReal.ofRat_sub, CReal.mul_sub]
      let ca := CReal.ofRat (RatQ.ofInt a); let cb := CReal.ofRat (RatQ.ofInt b)
      let pa := t * evalPolyCReal as t; let pb := t * evalPolyCReal bs t
      change (ca - cb) + (pa - pb) = (ca + pa) - (cb + pb)
      rw [CReal.sub_eq_add_neg ca cb, CReal.sub_eq_add_neg pa pb,
          CReal.sub_eq_add_neg (ca + pa), CReal.neg_add]
      calc (ca + -cb) + (pa + -pb)
          = ca + (-cb + (pa + -pb)) := CReal.add_assoc _ _ _
        _ = ca + (pa + (-cb + -pb)) := by rw [CReal.add_left_comm (-cb) pa (-pb)]
        _ = (ca + pa) + (-cb + -pb) := (CReal.add_assoc _ _ _).symm

theorem evalPolyCReal_chebPolyC (t : CReal) : ∀ n : Nat, evalPolyCReal (chebPolyC n) t = cheb2 n t
  | 0 => by simp only [chebPolyC, evalPolyCReal, cheb2, CReal.mul_zero, CReal.add_zero]; rfl
  | 1 => by
    simp only [chebPolyC, evalPolyCReal, cheb2, CReal.mul_zero, CReal.add_zero]
    change 0 + t * 1 = t; rw [CReal.zero_add, CReal.mul_one]
  | n + 2 => by
    unfold chebPolyC cheb2
    rw [evalPolyCReal_polySubC, evalPolyCReal_chebPolyC t n]
    simp only [evalPolyCReal, evalPolyCReal_chebPolyC t (n + 1)]
    change (0 + t * cheb2 (n + 1) t) - cheb2 n t = t * cheb2 (n + 1) t - cheb2 n t
    rw [CReal.zero_add]

def evalClearedPolyRingAux {R : Type} (E : RingEmbed R) : List Int → Nat → R → Int → R
  | [], _, _, _ => E.zero
  | c :: cs, k, num, den =>
    E.add (E.mul (E.ofInt (c * den ^ cs.length)) (powRing E num k))
      (evalClearedPolyRingAux E cs (k + 1) num den)

def evalClearedPolyRing {R : Type} (E : RingEmbed R) (P : List Int) (num : R) (den : Int) : R :=
  evalClearedPolyRingAux E P 0 num den

private theorem map_evalClearedPolyRingAux {R : Type} (E : RingEmbed R)
    (P : List Int) (k : Nat) (num : R) (den : Int) (t : CReal)
    (hqt : CReal.ofRat (RatQ.ofInt den) * t = E.toCReal num) :
    E.toCReal (evalClearedPolyRingAux E P k num den) =
      creal_pow (E.toCReal num) k *
        (creal_pow (CReal.ofRat (RatQ.ofInt den)) (P.length - 1) * evalPolyCReal P t) := by
  induction P generalizing k with
  | nil =>
    simp only [evalClearedPolyRingAux, evalPolyCReal, E.map_zero, CReal.mul_zero]
  | cons c cs ih =>
    simp only [evalClearedPolyRingAux, evalPolyCReal, E.map_add, E.map_mul, E.map_ofInt, map_powRing]
    rw [ih (k + 1)]
    cases cs with
    | nil =>
      simp only [List.length_nil, Int.pow_zero, Int.mul_one, evalPolyCReal, CReal.mul_zero,
        CReal.add_zero]
      change CReal.ofRat (RatQ.ofInt c) * creal_pow (E.toCReal num) k =
        creal_pow (E.toCReal num) k * (creal_pow (CReal.ofRat (RatQ.ofInt den)) 0 * CReal.ofRat (RatQ.ofInt c))
      rw [creal_pow_zero, CReal.one_mul, CReal.mul_comm]
    | cons c' cs' =>
      simp only [List.length_cons, Nat.add_sub_cancel]
      have hd_pow : CReal.ofRat (RatQ.ofInt (c * den ^ (cs'.length + 1))) =
          CReal.ofRat (RatQ.ofInt c) * creal_pow (CReal.ofRat (RatQ.ofInt den)) (cs'.length + 1) := by
        rw [RatQ.ofInt_mul, RatQ.ofInt_pow, CReal.ofRat_mul, creal_ofRat_pow]
      rw [hd_pow, CReal.mul_add, CReal.mul_add]
      have h1 : CReal.ofRat (RatQ.ofInt c) * creal_pow (CReal.ofRat (RatQ.ofInt den)) (cs'.length + 1) *
          creal_pow (E.toCReal num) k =
          creal_pow (E.toCReal num) k *
          (creal_pow (CReal.ofRat (RatQ.ofInt den)) (cs'.length + 1) * CReal.ofRat (RatQ.ofInt c)) := by
        rw [CReal.mul_comm _ (creal_pow (E.toCReal num) k),
            CReal.mul_comm (CReal.ofRat (RatQ.ofInt c))]
      have h2 : creal_pow (E.toCReal num) (k + 1) *
          (creal_pow (CReal.ofRat (RatQ.ofInt den)) cs'.length * evalPolyCReal (c' :: cs') t) =
          creal_pow (E.toCReal num) k *
          (creal_pow (CReal.ofRat (RatQ.ofInt den)) (cs'.length + 1) * (t * evalPolyCReal (c' :: cs') t)) := by
        rw [creal_pow_succ (E.toCReal num) k, creal_pow_succ (CReal.ofRat (RatQ.ofInt den)) cs'.length,
            ← hqt]
        let nk := creal_pow (CReal.ofRat (RatQ.ofInt den) * t) k
        let dl := creal_pow (CReal.ofRat (RatQ.ofInt den)) cs'.length
        let dC := CReal.ofRat (RatQ.ofInt den)
        let ev := evalPolyCReal (c' :: cs') t
        change nk * (dC * t) * (dl * ev) = nk * (dl * dC * (t * ev))
        calc nk * (dC * t) * (dl * ev)
            = nk * ((dC * t) * (dl * ev)) := CReal.mul_assoc _ _ _
          _ = nk * (dC * (t * (dl * ev))) := by rw [CReal.mul_assoc dC t]
          _ = nk * (dC * (dl * (t * ev))) := by rw [CReal.mul_left_comm t dl ev]
          _ = nk * ((dC * dl) * (t * ev)) := by rw [← CReal.mul_assoc dC dl]
          _ = nk * ((dl * dC) * (t * ev)) := by rw [CReal.mul_comm dC dl]
      rw [h1, h2]

theorem isRealPiRational_implies_evalClearedPolyRing_zero {R : Type} (E : RingEmbed R)
    {θ : CReal} {num : R} {den : Int}
    (hcos : CReal.ofRat (RatQ.ofInt den) * (2 * cosCReal θ) = E.toCReal num)
    (h : IsRealPiRational θ) :
    ∃ d : Nat, 1 ≤ d ∧ evalClearedPolyRing E (polySubC (chebPolyC d) [2]) num den = E.zero := by
  obtain ⟨d, hd, hcheb⟩ := isRealPiRational_implies_cheb2_eq_two h
  refine ⟨d, hd, E.injective ?_⟩
  unfold evalClearedPolyRing
  rw [map_evalClearedPolyRingAux E _ 0 num den (2 * cosCReal θ) hcos,
      E.map_zero, creal_pow_zero, CReal.one_mul,
      evalPolyCReal_polySubC, evalPolyCReal_chebPolyC, hcheb]
  have h2 : evalPolyCReal [2] (2 * cosCReal θ) = 2 := by
    simp only [evalPolyCReal, CReal.mul_zero, CReal.add_zero]; rfl
  rw [h2, CReal.sub_self, CReal.mul_zero]

/-! ### Concrete `RingEmbed` Instances (`ℤ`, `ℤ[√d]`, `ℤ[√2]`, `ℤ[√3]`, `ℤ[φ]`, `ℤ[φ,√2]`) -/

def intRingEmbed : RingEmbed Int where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  ofInt := id
  toCReal m := CReal.ofRat (RatQ.ofInt m)
  map_zero := rfl
  map_one := rfl
  map_add x y := by rw [RatQ.ofInt_add, CReal.ofRat_add]
  map_sub x y := by rw [RatQ.ofInt_sub, CReal.ofRat_sub]
  map_mul x y := by rw [RatQ.ofInt_mul, CReal.ofRat_mul]
  map_ofInt _ := rfl
  injective h := RatQ.ofInt_inj (CReal.ofRat_injective h)

def zSqrtDRingEmbed (d : Nat) (hd : NotSquareInt d) : RingEmbed (Int × Int) where
  zero := (0, 0)
  one := (1, 0)
  add := zSqrtDAdd
  sub := zSqrtDSub
  mul := zSqrtDMul d
  ofInt m := (m, 0)
  toCReal := embedZSqrtD d
  map_zero := embedZSqrtD_ofInt d 0
  map_one := embedZSqrtD_ofInt d 1
  map_add := embedZSqrtD_add d
  map_sub := embedZSqrtD_sub d
  map_mul := embedZSqrtD_mul d
  map_ofInt := embedZSqrtD_ofInt d
  injective := embedZSqrtD_injective hd

def zSqrt2RingEmbed : RingEmbed (Int × Int) := zSqrtDRingEmbed 2 notSquareInt_two
def zSqrt3RingEmbed : RingEmbed (Int × Int) := zSqrtDRingEmbed 3 notSquareInt_three

def zPhiRingEmbed : RingEmbed (Int × Int) where
  zero := (0, 0)
  one := (1, 0)
  add := zPhiAdd
  sub := zPhiSub
  mul := zPhiMul
  ofInt m := (m, 0)
  toCReal := embedZPhi
  map_zero := embedZPhi_ofInt 0
  map_one := embedZPhi_ofInt 1
  map_add := embedZPhi_add
  map_sub := embedZPhi_sub
  map_mul := embedZPhi_mul
  map_ofInt := embedZPhi_ofInt
  injective := embedZPhi_injective

def zPhiSqrt2RingEmbed : RingEmbed ((Int × Int) × (Int × Int)) where
  zero := ((0, 0), (0, 0))
  one := ((1, 0), (0, 0))
  add := zPhiSqrt2Add
  sub := zPhiSqrt2Sub
  mul := zPhiSqrt2Mul
  ofInt m := ((m, 0), (0, 0))
  toCReal := embedZPhiSqrt2
  map_zero := embedZPhiSqrt2_ofInt 0
  map_one := embedZPhiSqrt2_ofInt 1
  map_add := embedZPhiSqrt2_add
  map_sub := embedZPhiSqrt2_sub
  map_mul := embedZPhiSqrt2_mul
  map_ofInt := embedZPhiSqrt2_ofInt
  injective := embedZPhiSqrt2_injective

/-! ### Part 4: Quadratic-Algebraic Cosine Irrationality Criterion (`quad_cos_irrational_over_pi`) -/

/-- Chebyshev real escape for `s ≥ 2 + eps` (`eps > 0`):
    for all `n`, `cheb2 (n + 1) s ≥ cheb2 n s + eps` and `cheb2 n s ≥ 2`. -/
private theorem creal_cheb2_escape_aux {s : CReal} {eps : RatQ} (heps : 0 < eps)
    (hs : 2 + CReal.ofRat eps ≤ s) :
    ∀ n : Nat, (2 : CReal) ≤ cheb2 n s ∧ cheb2 n s + CReal.ofRat eps ≤ cheb2 (n + 1) s
  | 0 => by
    simp only [cheb2]
    exact ⟨CReal.le_refl 2, hs⟩
  | n + 1 => by
    have ⟨hge, hstep⟩ := creal_cheb2_escape_aux heps hs n
    have hepsC : (0 : CReal) ≤ CReal.ofRat eps := by
      change CReal.ofRat 0 ≤ CReal.ofRat eps; exact CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt heps)
    have hge1 : (2 : CReal) ≤ cheb2 (n + 1) s := by
      have h0 : (2 : CReal) ≤ cheb2 n s + CReal.ofRat eps := by
        have := creal_add_le_add hge hepsC; rwa [CReal.add_zero] at this
      exact CReal.le_trans h0 hstep
    refine ⟨hge1, ?_⟩
    simp only [cheb2]
    have h02 : (0 : CReal) ≤ 2 := by
      change CReal.ofRat 0 ≤ CReal.ofRat 2; exact CReal.ofRat_le_ofRat.mpr (by decide)
    have hcn1_nn : (0 : CReal) ≤ cheb2 (n + 1) s := CReal.le_trans h02 hge1
    have h2e_nn : (0 : CReal) ≤ 2 + CReal.ofRat eps := by
      have := creal_add_le_add h02 hepsC; rwa [CReal.add_zero] at this
    have hmul := creal_mul_le_mul_of_nonneg h2e_nn hs hcn1_nn (CReal.le_refl (cheb2 (n + 1) s))
    rw [CReal.add_mul] at hmul
    have h2c : (2 : CReal) * cheb2 (n + 1) s = cheb2 (n + 1) s + cheb2 (n + 1) s := by
      have h11 : (2 : CReal) = 1 + 1 := by
        change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
        rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
      rw [h11, CReal.add_mul, CReal.one_mul]
    have hsub := creal_sub_le_sub hmul (CReal.le_refl (cheb2 n s))
    have hge_diff : (0 : CReal) ≤ cheb2 (n + 1) s - cheb2 n s := by
      apply creal_sub_nonneg_iff.mpr
      have h0 : cheb2 n s ≤ cheb2 n s + CReal.ofRat eps := by
        have := creal_add_le_add (CReal.le_refl (cheb2 n s)) hepsC
        rwa [CReal.add_zero] at this
      exact CReal.le_trans h0 hstep
    have heps_mul : CReal.ofRat eps ≤ CReal.ofRat eps * cheb2 (n + 1) s := by
      have h1le2 : (1 : CReal) ≤ 2 := by
        change CReal.ofRat 1 ≤ CReal.ofRat 2; exact CReal.ofRat_le_ofRat.mpr (by decide)
      have h1le := CReal.le_trans h1le2 hge1
      have h01 : (0 : CReal) ≤ 1 := by
        change CReal.ofRat 0 ≤ CReal.ofRat 1; exact CReal.ofRat_le_ofRat.mpr (by decide)
      have := creal_mul_le_mul_of_nonneg hepsC (CReal.le_refl _) h01 h1le
      rwa [CReal.mul_one] at this
    have hmid : cheb2 (n + 1) s + CReal.ofRat eps ≤
        2 * cheb2 (n + 1) s + CReal.ofRat eps * cheb2 (n + 1) s - cheb2 n s := by
      rw [h2c]
      have hre : cheb2 (n + 1) s + cheb2 (n + 1) s + CReal.ofRat eps * cheb2 (n + 1) s - cheb2 n s =
          cheb2 (n + 1) s + CReal.ofRat eps * cheb2 (n + 1) s + (cheb2 (n + 1) s - cheb2 n s) := by
        rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
        let x := cheb2 (n + 1) s; let y := CReal.ofRat eps * x; let z := -cheb2 n s
        change x + x + y + z = x + y + (x + z)
        calc x + x + y + z
            = (x + x) + (y + z) := CReal.add_assoc (x + x) y z
          _ = x + (x + (y + z)) := CReal.add_assoc x x (y + z)
          _ = x + (y + (x + z)) := by rw [CReal.add_left_comm x y z]
          _ = (x + y) + (x + z) := (CReal.add_assoc x y _).symm
      rw [hre]
      have h1 := creal_add_le_add (creal_add_le_add (CReal.le_refl (cheb2 (n + 1) s)) heps_mul) hge_diff
      rwa [CReal.add_zero] at h1
    exact CReal.le_trans hmid hsub

theorem creal_cheb2_escape_pos {s : CReal} {eps : RatQ} (heps : 0 < eps)
    (hs : 2 + CReal.ofRat eps ≤ s) {n : Nat} (hn : 1 ≤ n) :
    2 + CReal.ofRat eps ≤ cheb2 n s := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ m =>
    have ⟨hge, hstep⟩ := creal_cheb2_escape_aux heps hs m
    exact CReal.le_trans (creal_add_le_add hge (CReal.le_refl _)) hstep

theorem cheb2_neg (s : CReal) :
    ∀ n : Nat, cheb2 n (-s) = CReal.ofRat (RatQ.ofInt ((-1 : Int) ^ n)) * cheb2 n s
  | 0 => by simp only [cheb2, Int.pow_zero]; change (2 : CReal) = 1 * 2; rw [CReal.one_mul]
  | 1 => by
    simp only [cheb2, Int.pow_one]
    change -s = CReal.ofRat (-1) * s
    rw [CReal.ofRat_neg, CReal.neg_mul]; change -s = -(1 * s); rw [CReal.one_mul]
  | n + 2 => by
    have ih1 := cheb2_neg s (n + 1)
    have ih0 := cheb2_neg s n
    simp only [cheb2, ih1, ih0]
    have hp1 : (-1 : Int) ^ (n + 1) = -((-1 : Int) ^ n) := by rw [Int.pow_succ]; omega
    have hp2 : (-1 : Int) ^ (n + 2) = (-1 : Int) ^ n := by rw [Int.pow_succ, hp1]; omega
    rw [hp1, hp2, RatQ.ofInt_neg, CReal.ofRat_neg, CReal.neg_mul s,
        CReal.neg_mul (CReal.ofRat (RatQ.ofInt ((-1 : Int) ^ n))), CReal.mul_neg s,
        CReal.neg_neg, CReal.mul_sub, CReal.mul_left_comm s]

theorem cheb2_double_eq (s : CReal) (n : Nat) :
    cheb2 (2 * n) s = cheb2 n s * cheb2 n s - 2 := by
  have hrec : ∀ p : Nat, ∀ q : Nat, p ≤ q →
      cheb2 (q + p) s + cheb2 (q - p) s = cheb2 q s * cheb2 p s := by
    intro p
    induction p using Nat.strongRecOn with
    | ind p ihp =>
      intro q hpq
      match p with
      | 0 =>
        simp only [Nat.add_zero, Nat.sub_zero, cheb2]
        have h2 : (2 : CReal) = 1 + 1 := by
          change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
          rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
        rw [h2, CReal.mul_add, CReal.mul_one]
      | 1 =>
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hpq
        have e1 : 1 + j + 1 = j + 2 := by omega
        have e2 : 1 + j - 1 = j := by omega
        have e3 : 1 + j = j + 1 := by omega
        rw [e1, e2, e3]; simp only [cheb2, CReal.sub_add_cancel, CReal.mul_comm]
      | r + 2 =>
        have hr1 := ihp (r + 1) (by omega) q (by omega)
        have hr0 := ihp r (by omega) q (by omega)
        have e_add : q + (r + 2) = (q + r) + 2 := by omega
        have e_add1 : q + r + 1 = q + (r + 1) := by omega
        have e_sub : q - r = (q - (r + 2)) + 2 := by omega
        have e_sub1 : q - (r + 2) + 1 = q - (r + 1) := by omega
        have hstep_a : cheb2 (q + (r + 2)) s = s * cheb2 (q + (r + 1)) s - cheb2 (q + r) s := by
          rw [e_add, cheb2, e_add1]
        have hstep_b : cheb2 (q - (r + 2)) s = s * cheb2 (q - (r + 1)) s - cheb2 (q - r) s := by
          have hdef : cheb2 (q - r) s = s * cheb2 (q - (r + 1)) s - cheb2 (q - (r + 2)) s := by
            rw [e_sub, cheb2, e_sub1]
          rw [hdef, CReal.sub_eq_add_neg (s * cheb2 (q - (r + 1)) s),
              CReal.sub_eq_add_neg (s * cheb2 (q - (r + 1)) s), CReal.neg_add, CReal.neg_neg,
              ← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add]
        rw [hstep_a, hstep_b]
        simp only [cheb2]
        rw [CReal.mul_sub, ← CReal.mul_assoc (cheb2 q s) s, CReal.mul_comm (cheb2 q s) s,
            CReal.mul_assoc s (cheb2 q s), ← hr1, ← hr0, CReal.mul_add]
        let A := s * cheb2 (q + (r + 1)) s; let B := cheb2 (q + r) s
        let C := s * cheb2 (q - (r + 1)) s; let D := cheb2 (q - r) s
        change (A - B) + (C - D) = (A + C) - (B + D)
        rw [CReal.sub_eq_add_neg A B, CReal.sub_eq_add_neg C D,
            CReal.sub_eq_add_neg (A + C), CReal.neg_add]
        calc (A + -B) + (C + -D)
            = A + (-B + (C + -D)) := CReal.add_assoc _ _ _
          _ = A + (C + (-B + -D)) := by rw [CReal.add_left_comm (-B) C (-D)]
          _ = (A + C) + (-B + -D) := (CReal.add_assoc _ _ _).symm
  have h := hrec n n (Nat.le_refl n)
  have e1 : n + n = 2 * n := by omega
  rw [e1, Nat.sub_self, cheb2] at h
  have := congrArg (fun z => z - 2) h
  rwa [CReal.add_sub_cancel] at this

theorem creal_cheb2_escape_neg {s : CReal} {eps : RatQ} (heps : 0 < eps)
    (hs : s ≤ CReal.ofRat (-2) - CReal.ofRat eps) {n : Nat} (hn : 1 ≤ n) :
    2 + CReal.ofRat eps ≤ cheb2 (2 * n) s := by
  have hns : 2 + CReal.ofRat eps ≤ -s := by
    have h1 := creal_neg_le_neg hs
    have hre : -(CReal.ofRat (-2) - CReal.ofRat eps) = 2 + CReal.ofRat eps := by
      rw [CReal.neg_sub, CReal.sub_eq_add_neg, ← CReal.ofRat_neg, RatQ.neg_neg, CReal.add_comm]
      rfl
    rwa [hre] at h1
  have hesc := creal_cheb2_escape_pos heps hns (n := 2 * n) (by omega)
  have heven : cheb2 (2 * n) (-s) = cheb2 (2 * n) s := by
    rw [cheb2_neg s (2 * n)]
    have hpow : (-1 : Int) ^ (2 * n) = 1 := by
      clear hn hesc
      induction n with
      | zero => rfl
      | succ k ih =>
        have e : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [e, Int.pow_succ, Int.pow_succ, ih]; decide
    rw [hpow]; change 1 * cheb2 (2 * n) s = cheb2 (2 * n) s; rw [CReal.one_mul]
  rwa [heven] at hesc

/-- Homogenized integer Chebyshev recurrence in `ℤ[√d]`. -/
def chebHomZSqrtD (d : Nat) : Nat → (Int × Int) → Int → (Int × Int)
  | 0, _, _ => (2, 0)
  | 1, α, _ => α
  | n + 2, α, q => zSqrtDSub (zSqrtDMul d α (chebHomZSqrtD d (n + 1) α q))
      (zSqrtDMul d (q * q, 0) (chebHomZSqrtD d n α q))

def zSqrtDPow (d : Nat) (x : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => zSqrtDMul d (zSqrtDPow d x n) x

theorem zSqrtDNorm_pow (d : Nat) (x : Int × Int) :
    ∀ n : Nat, zSqrtDNorm d (zSqrtDPow d x n) = (zSqrtDNorm d x) ^ n
  | 0 => by simp [zSqrtDPow, zSqrtDNorm]
  | n + 1 => by rw [zSqrtDPow, zSqrtDNorm_mul, zSqrtDNorm_pow d x n, Int.pow_succ]

private theorem zSqrtDMul_assoc (d : Nat) (x y z : Int × Int) :
    zSqrtDMul d (zSqrtDMul d x y) z = zSqrtDMul d x (zSqrtDMul d y z) := by
  unfold zSqrtDMul; dsimp only
  apply Prod.ext
  · simp only [Int.add_mul, Int.mul_add]
    have t1 : (d : Int) * x.2 * y.2 * z.1 = (d : Int) * x.2 * (y.2 * z.1) := by ac_rfl
    have t2 : (d : Int) * (x.1 * y.2) * z.2 = x.1 * ((d : Int) * y.2 * z.2) := by ac_rfl
    have t3 : (d : Int) * (x.2 * y.1) * z.2 = (d : Int) * x.2 * (y.1 * z.2) := by ac_rfl
    have t4 : x.1 * y.1 * z.1 = x.1 * (y.1 * z.1) := Int.mul_assoc _ _ _
    rw [t1, t2, t3, t4]; omega
  · simp only [Int.add_mul, Int.mul_add]
    have t1 : x.1 * y.1 * z.2 = x.1 * (y.1 * z.2) := Int.mul_assoc _ _ _
    have t2 : (d : Int) * x.2 * y.2 * z.2 = x.2 * ((d : Int) * y.2 * z.2) := by ac_rfl
    have t3 : x.1 * y.2 * z.1 = x.1 * (y.2 * z.1) := Int.mul_assoc _ _ _
    have t4 : x.2 * y.1 * z.1 = x.2 * (y.1 * z.1) := Int.mul_assoc _ _ _
    rw [t1, t2, t3, t4]; omega

private theorem zSqrtDMul_comm (d : Nat) (x y : Int × Int) :
    zSqrtDMul d x y = zSqrtDMul d y x := by
  unfold zSqrtDMul; apply Prod.ext
  · have t1 : x.1 * y.1 = y.1 * x.1 := Int.mul_comm _ _
    have t2 : (d : Int) * x.2 * y.2 = (d : Int) * y.2 * x.2 := by ac_rfl
    omega
  · have t1 : x.1 * y.2 = y.2 * x.1 := Int.mul_comm _ _
    have t2 : x.2 * y.1 = y.1 * x.2 := Int.mul_comm _ _
    omega

private theorem chebHomZSqrtD_sub_pow_dvd_aux (d : Nat) (m : Nat) (α : Int × Int) (q : Int) :
    ∃ r : Int × Int, zSqrtDSub (chebHomZSqrtD d (m + 1) α q) (zSqrtDPow d α (m + 1)) =
      zSqrtDMul d (q, 0) r := by
  induction m with
  | zero =>
    refine ⟨(0, 0), ?_⟩
    apply Prod.ext <;> simp [chebHomZSqrtD, zSqrtDPow, zSqrtDSub, zSqrtDMul]
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨(-2 * q, 0), ?_⟩
      apply Prod.ext
      · simp only [chebHomZSqrtD, zSqrtDPow, zSqrtDSub, zSqrtDMul, Int.one_mul, Int.zero_mul,
          Int.mul_zero, Int.add_zero, Int.sub_zero]
        have h1 : q * q * 2 = 2 * (q * q) := Int.mul_comm _ _
        have h2 : q * (-2 * q) = (-2) * (q * q) := by ac_rfl
        omega
      · simp [chebHomZSqrtD, zSqrtDPow, zSqrtDSub, zSqrtDMul]
    | succ j =>
      rcases ih with ⟨r, hr⟩
      refine ⟨zSqrtDSub (zSqrtDMul d α r) (zSqrtDMul d (q, 0) (chebHomZSqrtD d (j + 1) α q)), ?_⟩
      change zSqrtDSub
        (zSqrtDSub (zSqrtDMul d α (chebHomZSqrtD d (j + 2) α q))
          (zSqrtDMul d (q * q, 0) (chebHomZSqrtD d (j + 1) α q)))
        (zSqrtDMul d (zSqrtDPow d α (j + 2)) α) =
        zSqrtDMul d (q, 0) (zSqrtDSub (zSqrtDMul d α r) (zSqrtDMul d (q, 0) (chebHomZSqrtD d (j + 1) α q)))
      have hpow : zSqrtDMul d (zSqrtDPow d α (j + 2)) α = zSqrtDMul d α (zSqrtDPow d α (j + 2)) :=
        zSqrtDMul_comm d _ _
      rw [hpow]
      have h1 : zSqrtDSub (zSqrtDMul d α (chebHomZSqrtD d (j + 2) α q))
          (zSqrtDMul d α (zSqrtDPow d α (j + 2))) =
          zSqrtDMul d (q, 0) (zSqrtDMul d α r) := by
        have hdist : ∀ u v w : Int × Int,
            zSqrtDSub (zSqrtDMul d u v) (zSqrtDMul d u w) = zSqrtDMul d u (zSqrtDSub v w) := by
          intro u v w; unfold zSqrtDSub zSqrtDMul
          apply Prod.ext
          · simp only [Int.mul_sub]; have : (d : Int) * u.2 * (v.2 - w.2) = (d : Int) * u.2 * v.2 - (d : Int) * u.2 * w.2 := Int.mul_sub _ _ _; omega
          · simp only [Int.mul_sub]; omega
        rw [hdist, hr, ← zSqrtDMul_assoc, zSqrtDMul_comm d α (q, 0), zSqrtDMul_assoc]
      have h2 : zSqrtDMul d (q * q, 0) (chebHomZSqrtD d (j + 1) α q) =
          zSqrtDMul d (q, 0) (zSqrtDMul d (q, 0) (chebHomZSqrtD d (j + 1) α q)) := by
        rw [← zSqrtDMul_assoc]
        have : zSqrtDMul d (q, 0) (q, 0) = (q * q, 0) := by unfold zSqrtDMul; apply Prod.ext <;> simp
        rw [this]
      have hdist2 : ∀ u v w : Int × Int,
          zSqrtDMul d u (zSqrtDSub v w) = zSqrtDSub (zSqrtDMul d u v) (zSqrtDMul d u w) := by
        intro u v w; unfold zSqrtDSub zSqrtDMul
        apply Prod.ext
        · simp only [Int.mul_sub]; have : (d : Int) * u.2 * (v.2 - w.2) = (d : Int) * u.2 * v.2 - (d : Int) * u.2 * w.2 := Int.mul_sub _ _ _; omega
        · simp only [Int.mul_sub]; omega
      rw [hdist2, ← h1, ← h2]
      unfold zSqrtDSub; apply Prod.ext <;> omega

private theorem chebHomRing_eq_chebHomZSqrtD (d : Nat) (hd : NotSquareInt d)
    (α : Int × Int) (q : Int) :
    ∀ n : Nat, chebHomRing (zSqrtDRingEmbed d hd) n α (q, 0) = chebHomZSqrtD d n α q
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    unfold chebHomRing chebHomZSqrtD
    rw [chebHomRing_eq_chebHomZSqrtD d hd α q (n + 1), chebHomRing_eq_chebHomZSqrtD d hd α q n]
    have hqq : (zSqrtDRingEmbed d hd).mul (q, 0) (q, 0) = (q * q, 0) := by
      change zSqrtDMul d (q, 0) (q, 0) = (q * q, 0); unfold zSqrtDMul; apply Prod.ext <;> simp
    rw [hqq]; rfl

private theorem powRing_zSqrtD_ofInt (d : Nat) (hd : NotSquareInt d) (q : Int) :
    ∀ n : Nat, powRing (zSqrtDRingEmbed d hd) (q, 0) n = (q ^ n, 0)
  | 0 => by simp [powRing, zSqrtDRingEmbed]
  | n + 1 => by
    rw [powRing, powRing_zSqrtD_ofInt d hd q n]
    change zSqrtDMul d (q ^ n, 0) (q, 0) = (q ^ (n + 1), 0)
    unfold zSqrtDMul; apply Prod.ext <;> simp [Int.pow_succ]

private theorem nat_gcd_pow_eq_one {g a : Nat} (h : Nat.gcd g a = 1) :
    ∀ n : Nat, Nat.gcd g (a ^ n) = 1
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ]
    exact Nat.Coprime.mul_right (nat_gcd_pow_eq_one h n) h

/-- **Quadratic Cosine Criterion (Part A — Non-Monic Norm Obstruction)**:
    for ANY non-square `d : Nat` and `q * (2 cos θ) = a + b√d`, if some divisor `g ≥ 2` of `q`
    is coprime to `a² - d·b²`, then `¬ IsRealPiRational θ` unconditionally on `CReal`. -/
theorem quad_cos_irrational_of_norm_obstruction {d : Nat} (hd : NotSquareInt d)
    (θ : CReal) (a b q : Int) (g : Nat) (hg : 2 ≤ g)
    (hgq : (g : Int) ∣ q) (hcop : Nat.gcd g (zSqrtDNorm d (a, b)).natAbs = 1)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ) = embedZSqrtD d (a, b)) :
    ¬ IsRealPiRational θ := by
  intro hrat
  have hcos' : (zSqrtDRingEmbed d hd).toCReal (q, 0) * (2 * cosCReal θ) =
      (zSqrtDRingEmbed d hd).toCReal (a, b) := by
    change embedZSqrtD d (q, 0) * (2 * cosCReal θ) = embedZSqrtD d (a, b)
    rwa [embedZSqrtD_ofInt d q]
  obtain ⟨n, hn, hcheb⟩ := isRealPiRational_implies_chebHomRing (zSqrtDRingEmbed d hd) hcos' hrat
  rw [chebHomRing_eq_chebHomZSqrtD, powRing_zSqrtD_ofInt] at hcheb
  have hrhs : (zSqrtDRingEmbed d hd).mul ((zSqrtDRingEmbed d hd).ofInt 2) (q ^ n, 0) =
      (2 * q ^ n, 0) := by
    change zSqrtDMul d (2, 0) (q ^ n, 0) = (2 * q ^ n, 0)
    unfold zSqrtDMul; apply Prod.ext <;> simp
  rw [hrhs] at hcheb
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ m =>
    obtain ⟨r, hr⟩ := chebHomZSqrtD_sub_pow_dvd_aux d m (a, b) q
    rw [hcheb] at hr
    -- (a, b)^(m+1) = (2 * q^(m+1), 0) - q * r = q * ((2 * q^m, 0) - r)
    have hpow_eq : zSqrtDPow d (a, b) (m + 1) = zSqrtDMul d (q, 0) (zSqrtDSub (2 * q ^ m, 0) r) := by
      have hqpow : 2 * q ^ (m + 1) = q * (2 * q ^ m) := by
        rw [Int.pow_succ]; ac_rfl
      have h1 := congrArg Prod.fst hr
      have h2 := congrArg Prod.snd hr
      dsimp only [zSqrtDSub, zSqrtDMul] at h1 h2
      unfold zSqrtDMul zSqrtDSub
      apply Prod.ext <;> (dsimp only; simp only [Int.mul_sub, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero]; omega)
    have hnorm := congrArg (zSqrtDNorm d) hpow_eq
    rw [zSqrtDNorm_pow, zSqrtDNorm_mul] at hnorm
    have hnq : zSqrtDNorm d (q, 0) = q * q := by unfold zSqrtDNorm; simp
    rw [hnq] at hnorm
    have hgdvd : (g : Int) ∣ (zSqrtDNorm d (a, b)) ^ (m + 1) := by
      rcases hgq with ⟨c, hc⟩
      refine ⟨c * q * zSqrtDNorm d (zSqrtDSub (2 * q ^ m, 0) r), ?_⟩
      rw [hnorm, hc]; ac_rfl
    have hgdvd_nat : g ∣ ((zSqrtDNorm d (a, b)) ^ (m + 1)).natAbs := Int.ofNat_dvd_left.mp hgdvd
    have hpow_abs : ((zSqrtDNorm d (a, b)) ^ (m + 1)).natAbs = (zSqrtDNorm d (a, b)).natAbs ^ (m + 1) := by
      clear hgdvd hgdvd_nat hnorm
      induction (m + 1) with
      | zero => simp
      | succ k ih => rw [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, ih]
    rw [hpow_abs] at hgdvd_nat
    have hcop_pow := nat_gcd_pow_eq_one hcop (m + 1)
    have hgd := Nat.dvd_gcd (Nat.dvd_refl g) hgdvd_nat
    rw [hcop_pow] at hgd
    have hle := Nat.le_of_dvd Nat.zero_lt_one hgd
    omega

/-- Conjugate embedding `embedZSqrtD d (zSqrtDConj x)` is ALSO a ring homomorphism into `CReal`. -/
theorem embedZSqrtD_conj_mul (d : Nat) (x y : Int × Int) :
    embedZSqrtD d (zSqrtDConj (zSqrtDMul d x y)) =
      embedZSqrtD d (zSqrtDConj x) * embedZSqrtD d (zSqrtDConj y) := by
  have h : zSqrtDConj (zSqrtDMul d x y) = zSqrtDMul d (zSqrtDConj x) (zSqrtDConj y) := by
    unfold zSqrtDConj zSqrtDMul; apply Prod.ext <;> dsimp only
    · have : (d : Int) * (-x.2) * (-y.2) = (d : Int) * x.2 * y.2 := by
        rw [Int.mul_assoc (d : Int) (-x.2) (-y.2), Int.neg_mul_neg, ← Int.mul_assoc]
      omega
    · rw [Int.mul_neg, Int.neg_mul]; omega
  rw [h, embedZSqrtD_mul]

private theorem embedZSqrtD_conj_chebHom (d : Nat) (α : Int × Int) (q : Int) :
    ∀ n : Nat, embedZSqrtD d (zSqrtDConj (chebHomZSqrtD d n α q)) =
      chebHomCReal n (embedZSqrtD d (zSqrtDConj α)) (CReal.ofRat (RatQ.ofInt q))
  | 0 => by
    unfold chebHomZSqrtD zSqrtDConj chebHomCReal
    change embedZSqrtD d (2, -0) = 2
    rw [Int.neg_zero, embedZSqrtD_ofInt]; rfl
  | 1 => rfl
  | n + 2 => by
    unfold chebHomZSqrtD chebHomCReal
    have hsub : ∀ u v : Int × Int, zSqrtDConj (zSqrtDSub u v) = zSqrtDSub (zSqrtDConj u) (zSqrtDConj v) := by
      intro u v; unfold zSqrtDConj zSqrtDSub; apply Prod.ext <;> omega
    rw [hsub, embedZSqrtD_sub, embedZSqrtD_conj_mul, embedZSqrtD_conj_mul,
        embedZSqrtD_conj_chebHom d α q (n + 1), embedZSqrtD_conj_chebHom d α q n]
    have hqq : embedZSqrtD d (zSqrtDConj (q * q, 0)) =
        CReal.ofRat (RatQ.ofInt q) * CReal.ofRat (RatQ.ofInt q) := by
      unfold zSqrtDConj
      rw [Int.neg_zero, embedZSqrtD_ofInt, RatQ.ofInt_mul, CReal.ofRat_mul]
    rw [hqq]

/-- **Quadratic Cosine Criterion (Part B — Galois-Conjugate `|σ(2 cos θ)| > 2` Escape)**:
    for ANY non-square `d : Nat` and `q * (2 cos θ) = a + b√d` (`q > 0`), if the Galois conjugate
    `σ(a + b√d) = a - b√d` satisfies `a - b√d > 2q` or `a - b√d < -2q`, then `¬ IsRealPiRational θ`
    unconditionally on `CReal`! -/
theorem quad_cos_irrational_of_galois_escape {d : Nat} (hd : NotSquareInt d)
    (θ : CReal) (a b q : Int) (hq : 0 < q)
    (hesc : CReal.lt (CReal.ofRat (RatQ.ofInt (2 * q))) (embedZSqrtD d (a, -b)) ∨
            CReal.lt (embedZSqrtD d (a, -b)) (CReal.ofRat (RatQ.ofInt (-(2 * q)))))
    (hcos : CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ) = embedZSqrtD d (a, b)) :
    ¬ IsRealPiRational θ := by
  intro hrat
  have hcos' : (zSqrtDRingEmbed d hd).toCReal (q, 0) * (2 * cosCReal θ) =
      (zSqrtDRingEmbed d hd).toCReal (a, b) := by
    change embedZSqrtD d (q, 0) * (2 * cosCReal θ) = embedZSqrtD d (a, b)
    rwa [embedZSqrtD_ofInt d q]
  obtain ⟨n, hn, hcheb⟩ := isRealPiRational_implies_chebHomRing (zSqrtDRingEmbed d hd) hcos' hrat
  rw [chebHomRing_eq_chebHomZSqrtD, powRing_zSqrtD_ofInt] at hcheb
  have hrhs : (zSqrtDRingEmbed d hd).mul ((zSqrtDRingEmbed d hd).ofInt 2) (q ^ n, 0) =
      (2 * q ^ n, 0) := by
    change zSqrtDMul d (2, 0) (q ^ n, 0) = (2 * q ^ n, 0)
    unfold zSqrtDMul; apply Prod.ext <;> simp
  rw [hrhs] at hcheb
  -- Apply conjugate embedding to exact algebraic equation chebHomZSqrtD d n (a, b) q = (2 * q^n, 0)
  have hconj := congrArg (fun z => embedZSqrtD d (zSqrtDConj z)) hcheb
  rw [embedZSqrtD_conj_chebHom] at hconj
  have hconj_rhs : embedZSqrtD d (zSqrtDConj (2 * q ^ n, 0)) =
      2 * creal_pow (CReal.ofRat (RatQ.ofInt q)) n := by
    unfold zSqrtDConj
    rw [Int.neg_zero, embedZSqrtD_ofInt, RatQ.ofInt_mul, RatQ.ofInt_pow,
        CReal.ofRat_mul, creal_ofRat_pow]; rfl
  rw [hconj_rhs] at hconj
  let qR : RatQ := RatQ.ofInt q
  have hqR_pos : 0 < qR := by
    change PreRat.lt (PreRat.ofInt 0) (PreRat.ofInt q)
    unfold PreRat.lt PreRat.ofInt; dsimp only; omega
  have hqR_ne : qR ≠ 0 := RatQ.ne_of_gt hqR_pos
  let s : CReal := CReal.ofRat (RatQ.inv qR) * embedZSqrtD d (a, -b)
  have hqs : CReal.ofRat qR * s = embedZSqrtD d (a, -b) := by
    dsimp only [s]
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, RatQ.mul_inv_cancel hqR_ne]
    exact CReal.one_mul _
  change chebHomCReal n (embedZSqrtD d (a, -b)) (CReal.ofRat qR) =
    2 * creal_pow (CReal.ofRat qR) n at hconj
  rw [chebHomCReal_eq_pow_mul_cheb2 (embedZSqrtD d (a, -b)) (CReal.ofRat qR) s hqs n] at hconj
  have hqpow_pos : (0 : RatQ) < qR ^ n := by
    clear hconj hcheb hn hrhs hconj_rhs
    induction n with
    | zero => rw [RatQ.pow_zero]; decide
    | succ k ih => rw [RatQ.pow_succ]; exact RatQ.mul_pos ih hqR_pos
  have hcheb_s : cheb2 n s = 2 := by
    apply creal_eq_of_mul_eq_mul_left hqpow_pos
    rw [creal_ofRat_pow qR n, hconj, CReal.mul_comm]
  have hcheb_2s : cheb2 (2 * n) s = 2 := by
    rw [cheb2_double_eq s n, hcheb_s]
    change CReal.ofRat 2 * CReal.ofRat 2 - CReal.ofRat 2 = CReal.ofRat 2
    rw [← CReal.ofRat_mul, ← CReal.ofRat_sub]; exact congrArg CReal.ofRat (by decide)
  have hinv_pos : 0 < RatQ.inv qR := RatQ.inv_pos hqR_pos
  have hinv_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.inv qR) := by
    change CReal.ofRat 0 ≤ CReal.ofRat (RatQ.inv qR)
    exact CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt hinv_pos)
  rcases hesc with ⟨eps, heps, hle⟩ | ⟨eps, heps, hle⟩
  · have hs_ge : 2 + CReal.ofRat (RatQ.inv qR * eps) ≤ s := by
      have hmul := creal_mul_le_mul_of_nonneg hinv_nn (CReal.le_refl _)
        (by
          have h2q_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt (2 * q)) := by
            change CReal.ofRat (RatQ.ofInt 0) ≤ _; exact CReal.ofRat_le_ofRat.mpr (rat_int_le_of_int (by omega))
          have he_nn : (0 : CReal) ≤ CReal.ofRat eps := by
            change CReal.ofRat 0 ≤ _; exact CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt heps)
          have := creal_add_le_add h2q_nn he_nn; rwa [CReal.add_zero] at this) hle
      rw [CReal.mul_add, ← CReal.ofRat_mul, ← CReal.ofRat_mul] at hmul
      have h2q : RatQ.inv qR * RatQ.ofInt (2 * q) = 2 := by
        rw [RatQ.ofInt_mul, ← RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv qR) (RatQ.ofInt 2),
            RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv qR) qR, RatQ.mul_inv_cancel hqR_ne, RatQ.mul_one]
        rfl
      rwa [h2q] at hmul
    have hge := creal_cheb2_escape_pos (RatQ.mul_pos hinv_pos heps) hs_ge hn
    rw [hcheb_s] at hge
    have h1 := creal_add_le_add hge (CReal.le_refl (-(2 : CReal)))
    rw [CReal.add_comm 2 (CReal.ofRat _), CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h1
    exact RatQ.not_le_of_lt (RatQ.mul_pos hinv_pos heps) (CReal.ofRat_le_ofRat.mp h1)
  · have hs_le : s ≤ CReal.ofRat (-2) - CReal.ofRat (RatQ.inv qR * eps) := by
      have hdiff : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt (-(2 * q))) - (embedZSqrtD d (a, -b) + CReal.ofRat eps) :=
        creal_sub_nonneg_iff.mpr hle
      have hmul := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hinv_nn (CReal.le_refl 0) hdiff
      rw [CReal.zero_mul, CReal.mul_sub, CReal.mul_add, ← CReal.ofRat_mul, ← CReal.ofRat_mul] at hmul
      have h2q : RatQ.inv qR * RatQ.ofInt (-(2 * q)) = -2 := by
        rw [RatQ.ofInt_neg, RatQ.ofInt_mul, RatQ.mul_neg, ← RatQ.mul_assoc,
            RatQ.mul_comm (RatQ.inv qR) (RatQ.ofInt 2), RatQ.mul_assoc,
            RatQ.mul_comm (RatQ.inv qR) qR, RatQ.mul_inv_cancel hqR_ne, RatQ.mul_one]
        rfl
      rw [h2q] at hmul
      have h1 := creal_sub_nonneg_iff.mp hmul
      have h2 := creal_sub_le_sub h1 (CReal.le_refl (CReal.ofRat (RatQ.inv qR * eps)))
      rwa [CReal.add_sub_cancel] at h2
    have hge := creal_cheb2_escape_neg (RatQ.mul_pos hinv_pos heps) hs_le hn
    rw [hcheb_2s] at hge
    have h1 := creal_add_le_add hge (CReal.le_refl (-(2 : CReal)))
    rw [CReal.add_comm 2 (CReal.ofRat _), CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h1
    exact RatQ.not_le_of_lt (RatQ.mul_pos hinv_pos heps) (CReal.ofRat_le_ofRat.mp h1)

/-- Pure-integer witness constructor for `2q < a - b√d`:
    handles both `b ≥ 0` (`a - 2q > 0 ∧ (a - 2q)² > d·b²`) and `b < 0`
    (`a - 2q ≥ 0 ∨ d·b² > (2q - a)²`). -/
theorem quad_galois_escape_pos_of_int {d : Nat} (hd1 : 1 ≤ d) {a b q : Int}
    (h : (0 ≤ b ∧ 2 * q < a ∧ (d : Int) * (b * b) < (a - 2 * q) * (a - 2 * q)) ∨
         (b < 0 ∧ (2 * q ≤ a ∨ (2 * q - a) * (2 * q - a) < (d : Int) * (b * b)))) :
    CReal.lt (CReal.ofRat (RatQ.ofInt (2 * q))) (embedZSqrtD d (a, -b)) := by
  let sd := sqrtCReal (RatQ.ofNat d) (RatQ.ofNat_nonneg d)
  have hsd_nn : (0 : CReal) ≤ sd := sqrtCReal_nonneg _ _
  have hsd_sq : sd * sd = CReal.ofRat (RatQ.ofInt (d : Int)) := by
    rw [← RatQ.ofNat_eq_ofInt]; exact sqrtCReal_sq _ _
  have hsd_ge1 : (1 : CReal) ≤ sd := by
    have h01 : (0 : CReal) ≤ 1 := by
      change CReal.ofRat 0 ≤ CReal.ofRat 1; exact CReal.ofRat_le_ofRat.mpr (by decide)
    apply creal_le_of_sq_le_of_nonneg h01 hsd_nn
    rw [CReal.one_mul, hsd_sq]
    change CReal.ofRat (RatQ.ofInt 1) ≤ CReal.ofRat (RatQ.ofInt (d : Int))
    exact CReal.ofRat_le_ofRat.mpr (rat_int_le_of_int (by omega))
  have hsd_le : sd ≤ CReal.ofRat (RatQ.ofInt ((d : Int) + 1)) := by
    have hd_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt ((d : Int) + 1)) := by
      change CReal.ofRat (RatQ.ofInt 0) ≤ _; exact CReal.ofRat_le_ofRat.mpr (rat_int_le_of_int (by omega))
    apply creal_le_of_sq_le_of_nonneg hsd_nn hd_nn
    rw [hsd_sq, ← CReal.ofRat_mul, ← RatQ.ofInt_mul]
    apply CReal.ofRat_le_ofRat.mpr (rat_int_le_of_int ?_)
    have : ((d : Int) + 1) * ((d : Int) + 1) = (d : Int) * (d : Int) + 2 * (d : Int) + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hdd : 0 ≤ (d : Int) * (d : Int) := int_sq_nonneg _
    omega
  rcases h with ⟨hb0, hgt, hsq⟩ | ⟨hbneg, hcase⟩
  · -- b >= 0, c := a - 2q > 0, c^2 >= d*b^2 + 1 => c - b√d >= 1 / (2*c)
    let c : Int := a - 2 * q
    have hc_pos : 0 < c := by omega
    let eps : RatQ := 1 / RatQ.ofInt (2 * c)
    have h2c_pos : (0 : RatQ) < RatQ.ofInt (2 * c) := by
      change PreRat.lt (PreRat.ofInt 0) (PreRat.ofInt (2 * c))
      unfold PreRat.lt PreRat.ofInt; dsimp only; omega
    have heps_pos : 0 < eps := RatQ.div_pos (by decide) h2c_pos
    refine ⟨eps, heps_pos, ?_⟩
    -- Need: 2q + eps <= a - b*sd, i.e. b*sd <= c - eps
    have hceps_nn : (0 : RatQ) ≤ RatQ.ofInt c - eps := by
      apply RatQ.sub_nonneg_iff.mpr
      dsimp only [eps]
      rw [RatQ.div_le_iff h2c_pos, ← RatQ.ofInt_mul]
      change RatQ.ofInt 1 ≤ _
      exact rat_int_le_of_int (by
        have hcc : 1 ≤ c * c := Int.mul_pos hc_pos hc_pos
        have hc2 : c * (2 * c) = 2 * (c * c) := by ac_rfl
        omega)
    have hbs_le : CReal.ofRat (RatQ.ofInt b) * sd ≤ CReal.ofRat (RatQ.ofInt c - eps) := by
      have hbs_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt b) * sd := by
        have hbC : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt b) := by
          change CReal.ofRat (RatQ.ofInt 0) ≤ _; exact CReal.ofRat_le_ofRat.mpr (rat_int_le_of_int hb0)
        have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hbC (CReal.le_refl 0) hsd_nn
        rwa [CReal.zero_mul] at this
      apply creal_le_of_sq_le_of_nonneg hbs_nn
        (by change CReal.ofRat 0 ≤ _; exact CReal.ofRat_le_ofRat.mpr hceps_nn)
      have hL : (CReal.ofRat (RatQ.ofInt b) * sd) * (CReal.ofRat (RatQ.ofInt b) * sd) =
          CReal.ofRat (RatQ.ofInt ((d : Int) * (b * b))) := by
        calc CReal.ofRat (RatQ.ofInt b) * sd * (CReal.ofRat (RatQ.ofInt b) * sd)
            = (CReal.ofRat (RatQ.ofInt b) * CReal.ofRat (RatQ.ofInt b)) * (sd * sd) := by
                rw [CReal.mul_assoc, CReal.mul_left_comm sd, ← CReal.mul_assoc]
          _ = CReal.ofRat (RatQ.ofInt (b * b)) * CReal.ofRat (RatQ.ofInt (d : Int)) := by
                rw [← CReal.ofRat_mul, ← RatQ.ofInt_mul, hsd_sq]
          _ = CReal.ofRat (RatQ.ofInt ((d : Int) * (b * b))) := by
                rw [← CReal.ofRat_mul, ← RatQ.ofInt_mul, Int.mul_comm]
      rw [hL, ← CReal.ofRat_mul]
      apply CReal.ofRat_le_ofRat.mpr
      -- Show d*b^2 <= (c - 1/(2c))^2 = c^2 - 1 + 1/(4c^2)
      have hsq_ge : RatQ.ofInt (c * c - 1) ≤ (RatQ.ofInt c - eps) * (RatQ.ofInt c - eps) := by
        have h2ceps : RatQ.ofInt (2 * c) * eps = 1 := by
          dsimp only [eps]
          rw [← RatQ.mul_div_assoc, RatQ.mul_one, RatQ.div_self (RatQ.ne_of_gt h2c_pos)]
        have hexp : (RatQ.ofInt c - eps) * (RatQ.ofInt c - eps) =
            RatQ.ofInt (c * c - 1) + eps * eps := by
          rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_comm eps (RatQ.ofInt c),
              ← RatQ.ofInt_mul, RatQ.ofInt_sub (c * c) 1,
              RatQ.sub_eq_add_neg (RatQ.ofInt (c * c)),
              RatQ.sub_eq_add_neg (RatQ.ofInt c * eps),
              RatQ.sub_eq_add_neg (RatQ.ofInt (c * c) + -(RatQ.ofInt c * eps)),
              RatQ.neg_add, RatQ.neg_neg]
          have h2eq : RatQ.ofInt c * eps + RatQ.ofInt c * eps = 1 := by
            have h2 : RatQ.ofInt (2 * c) = RatQ.ofInt c + RatQ.ofInt c := by
              rw [← RatQ.ofInt_add]; congr 1; omega
            rw [← RatQ.add_mul, ← h2, h2ceps]
          calc RatQ.ofInt (c * c) + -(RatQ.ofInt c * eps) + (-(RatQ.ofInt c * eps) + eps * eps)
              = RatQ.ofInt (c * c) + (-(RatQ.ofInt c * eps) + -(RatQ.ofInt c * eps)) + eps * eps := by
                  rw [RatQ.add_assoc (RatQ.ofInt (c * c)), ← RatQ.add_assoc (-(RatQ.ofInt c * eps)),
                      ← RatQ.add_assoc (RatQ.ofInt (c * c))]
            _ = RatQ.ofInt (c * c) + -1 + eps * eps := by rw [← RatQ.neg_add, h2eq]
            _ = RatQ.ofInt (c * c) + -RatQ.ofInt 1 + eps * eps := rfl
        rw [hexp]
        have := RatQ.add_le_add_left (RatQ.sq_nonneg eps) (RatQ.ofInt (c * c - 1))
        rwa [RatQ.add_zero] at this
      have hcc_eq : c * c = (a - 2 * q) * (a - 2 * q) := rfl
      exact RatQ.le_trans (rat_int_le_of_int (by omega)) hsq_ge
    unfold embedZSqrtD
    rw [RatQ.ofInt_neg, CReal.ofRat_neg, CReal.neg_mul]
    have h1 := creal_add_le_add (CReal.le_refl (CReal.ofRat (RatQ.ofInt (2 * q)))) hbs_le
    have h2 := creal_sub_le_sub h1 (CReal.le_refl (CReal.ofRat (RatQ.ofInt b) * sd))
    rw [CReal.add_sub_cancel] at h2
    have hre : CReal.ofRat (RatQ.ofInt (2 * q)) + CReal.ofRat (RatQ.ofInt c - eps) -
        CReal.ofRat (RatQ.ofInt b) * sd =
        CReal.ofRat (RatQ.ofInt a) + -(CReal.ofRat (RatQ.ofInt b) * sd) - CReal.ofRat eps := by
      rw [CReal.ofRat_sub, CReal.sub_eq_add_neg (CReal.ofRat (RatQ.ofInt c)),
          ← CReal.add_assoc, ← CReal.ofRat_add, ← RatQ.ofInt_add]
      have ha_eq : 2 * q + c = a := by omega
      rw [ha_eq, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
          CReal.add_assoc (CReal.ofRat (RatQ.ofInt a)),
          CReal.add_comm (-CReal.ofRat eps), ← CReal.add_assoc]
    rw [hre] at h2
    have h3 := creal_add_le_add h2 (CReal.le_refl (CReal.ofRat eps))
    rwa [CReal.sub_add_cancel] at h3
  · -- b < 0, let m := -b >= 1, so embedZSqrtD d (a, -b) = a + m*sd
    let m : Int := -b
    have hm_pos : 1 ≤ m := by omega
    rcases hcase with hge | hsq
    · -- 2q <= a, so a + m*sd >= 2q + 1
      refine ⟨1, by decide, ?_⟩
      unfold embedZSqrtD
      have h1 : CReal.ofRat (RatQ.ofInt (2 * q)) ≤ CReal.ofRat (RatQ.ofInt a) :=
        CReal.ofRat_le_ofRat.mpr (rat_int_le_of_int hge)
      have h2 : (1 : CReal) ≤ CReal.ofRat (RatQ.ofInt m) * sd := by
        have hm1 : (1 : CReal) ≤ CReal.ofRat (RatQ.ofInt m) := by
          change CReal.ofRat (RatQ.ofInt 1) ≤ _; exact CReal.ofRat_le_ofRat.mpr (rat_int_le_of_int hm_pos)
        have h01 : (0 : CReal) ≤ 1 := by
          change CReal.ofRat 0 ≤ CReal.ofRat 1; exact CReal.ofRat_le_ofRat.mpr (by decide)
        have := creal_mul_le_mul_of_nonneg h01 hm1 h01 hsd_ge1
        rwa [CReal.one_mul] at this
      exact creal_add_le_add h1 h2
    · -- d*m^2 > (2q - a)^2; if 2q <= a handled, else c := 2q - a > 0 and m*sd >= c + 1/(2*(c+1))
      by_cases hge' : 2 * q ≤ a
      · refine ⟨1, by decide, ?_⟩
        unfold embedZSqrtD
        have h1 : CReal.ofRat (RatQ.ofInt (2 * q)) ≤ CReal.ofRat (RatQ.ofInt a) :=
          CReal.ofRat_le_ofRat.mpr (rat_int_le_of_int hge')
        have h2 : (1 : CReal) ≤ CReal.ofRat (RatQ.ofInt m) * sd := by
          have hm1 : (1 : CReal) ≤ CReal.ofRat (RatQ.ofInt m) := by
            change CReal.ofRat (RatQ.ofInt 1) ≤ _; exact CReal.ofRat_le_ofRat.mpr (rat_int_le_of_int hm_pos)
          have h01 : (0 : CReal) ≤ 1 := by
            change CReal.ofRat 0 ≤ CReal.ofRat 1; exact CReal.ofRat_le_ofRat.mpr (by decide)
          have := creal_mul_le_mul_of_nonneg h01 hm1 h01 hsd_ge1
          rwa [CReal.one_mul] at this
        exact creal_add_le_add h1 h2
      · let c : Int := 2 * q - a
        have hc_pos : 0 < c := by omega
        let eps : RatQ := 1 / RatQ.ofInt (2 * c + 1)
        have h2c1_pos : (0 : RatQ) < RatQ.ofInt (2 * c + 1) := by
          change PreRat.lt (PreRat.ofInt 0) (PreRat.ofInt (2 * c + 1))
          unfold PreRat.lt PreRat.ofInt; dsimp only; omega
        have heps_pos : 0 < eps := RatQ.div_pos (by decide) h2c1_pos
        refine ⟨eps, heps_pos, ?_⟩
        have hceps_le : CReal.ofRat (RatQ.ofInt c + eps) ≤ CReal.ofRat (RatQ.ofInt m) * sd := by
          have hceps_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt c + eps) := by
            change CReal.ofRat 0 ≤ _
            have hq_nn : (0 : RatQ) ≤ RatQ.ofInt c + eps := by
              have h := RatQ.add_le_add (rat_int_le_of_int (by omega : (0 : Int) ≤ c)) (RatQ.le_of_lt heps_pos)
              change (0 : RatQ) + 0 ≤ RatQ.ofInt c + eps at h
              rwa [RatQ.add_zero] at h
            exact CReal.ofRat_le_ofRat.mpr hq_nn
          have hms_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt m) * sd := by
            have hmC : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt m) := by
              change CReal.ofRat (RatQ.ofInt 0) ≤ _; exact CReal.ofRat_le_ofRat.mpr (rat_int_le_of_int (by omega))
            have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hmC (CReal.le_refl 0) hsd_nn
            rwa [CReal.zero_mul] at this
          apply creal_le_of_sq_le_of_nonneg hceps_nn hms_nn
          have hR : (CReal.ofRat (RatQ.ofInt m) * sd) * (CReal.ofRat (RatQ.ofInt m) * sd) =
              CReal.ofRat (RatQ.ofInt ((d : Int) * (m * m))) := by
            calc CReal.ofRat (RatQ.ofInt m) * sd * (CReal.ofRat (RatQ.ofInt m) * sd)
                = (CReal.ofRat (RatQ.ofInt m) * CReal.ofRat (RatQ.ofInt m)) * (sd * sd) := by
                    rw [CReal.mul_assoc, CReal.mul_left_comm sd, ← CReal.mul_assoc]
              _ = CReal.ofRat (RatQ.ofInt (m * m)) * CReal.ofRat (RatQ.ofInt (d : Int)) := by
                    rw [← CReal.ofRat_mul, ← RatQ.ofInt_mul, hsd_sq]
              _ = CReal.ofRat (RatQ.ofInt ((d : Int) * (m * m))) := by
                    rw [← CReal.ofRat_mul, ← RatQ.ofInt_mul, Int.mul_comm]
          rw [hR, ← CReal.ofRat_mul]
          apply CReal.ofRat_le_ofRat.mpr
          have hle1 : (RatQ.ofInt c + eps) * (RatQ.ofInt c + eps) ≤ RatQ.ofInt (c * c + 1) := by
            have heps_le1 : eps ≤ 1 := by
              dsimp only [eps]
              rw [RatQ.div_le_iff h2c1_pos, RatQ.one_mul]
              change RatQ.ofInt 1 ≤ _; exact rat_int_le_of_int (by omega)
            have hexp : (RatQ.ofInt c + eps) * (RatQ.ofInt c + eps) =
                RatQ.ofInt (c * c) + (RatQ.ofInt (2 * c) + eps) * eps := by
              rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.add_mul,
                  RatQ.mul_comm eps (RatQ.ofInt c), ← RatQ.ofInt_mul]
              have h2c : RatQ.ofInt (2 * c) = RatQ.ofInt c + RatQ.ofInt c := by
                rw [← RatQ.ofInt_add]; congr 1; omega
              rw [h2c, RatQ.add_mul]; simp only [RatQ.add_assoc]
            rw [hexp, RatQ.ofInt_add]
            apply RatQ.add_le_add_left
            have hlin : RatQ.ofInt (2 * c) + eps ≤ RatQ.ofInt (2 * c + 1) := by
              rw [RatQ.ofInt_add]; exact RatQ.add_le_add_left heps_le1 _
            have h1 := RatQ.mul_le_mul_of_nonneg_right hlin (RatQ.le_of_lt heps_pos)
            have h2 : RatQ.ofInt (2 * c + 1) * eps = 1 := by
              dsimp only [eps]; rw [← RatQ.mul_div_assoc, RatQ.mul_one, RatQ.div_self (RatQ.ne_of_gt h2c1_pos)]
            rwa [h2] at h1
          have hmb : m * m = b * b := by dsimp only [m]; exact Int.neg_mul_neg b b
          have hcc_eq : c * c = (2 * q - a) * (2 * q - a) := rfl
          exact RatQ.le_trans hle1 (rat_int_le_of_int (by rw [hmb]; omega))
        unfold embedZSqrtD
        have h1 := creal_add_le_add (CReal.le_refl (CReal.ofRat (RatQ.ofInt a))) hceps_le
        rw [CReal.ofRat_add, ← CReal.add_assoc, ← CReal.ofRat_add, ← RatQ.ofInt_add] at h1
        have ha_eq : a + c = 2 * q := by omega
        rwa [ha_eq] at h1

theorem quad_galois_escape_neg_of_int {d : Nat} (hd1 : 1 ≤ d) {a b q : Int}
    (h : (0 ≤ -b ∧ 2 * q < -a ∧ (d : Int) * ((-b) * (-b)) < (-a - 2 * q) * (-a - 2 * q)) ∨
         (-b < 0 ∧ (2 * q ≤ -a ∨ (2 * q - -a) * (2 * q - -a) < (d : Int) * ((-b) * (-b))))) :
    CReal.lt (embedZSqrtD d (a, -b)) (CReal.ofRat (RatQ.ofInt (-(2 * q)))) := by
  obtain ⟨eps, heps, hle⟩ := quad_galois_escape_pos_of_int (d := d) hd1 (a := -a) (b := -b) (q := q) h
  refine ⟨eps, heps, ?_⟩
  have hneg := creal_neg_le_neg hle
  rw [CReal.neg_add, ← CReal.ofRat_neg, ← RatQ.ofInt_neg] at hneg
  have hL : -embedZSqrtD d (-a, -(-b)) = embedZSqrtD d (a, -b) := by
    rw [← embedZSqrtD_neg]; unfold zSqrtDNeg; congr 1; apply Prod.ext <;> omega
  rw [hL] at hneg
  have h1 := creal_add_le_add hneg (CReal.le_refl (CReal.ofRat eps))
  rwa [CReal.add_assoc, CReal.neg_add_cancel, CReal.add_zero] at h1

/-- **Unified Quadratic-Algebraic Cosine Irrationality Theorem**:
    for ANY non-square `d : Nat` and `θ : CReal` with `q * (2 cos θ) = a + b√d` (`q > 0`),
    EITHER a non-monic norm obstruction OR a Galois-conjugate `|a - b√d| > 2q` escape
    implies `¬ IsRealPiRational θ` unconditionally on `CReal`. -/
theorem quad_cos_irrational_over_pi {d : Nat} (hd : NotSquareInt d)
    (θ : CReal) (a b q : Int) (hq : 0 < q)
    (hobs : (∃ g : Nat, 2 ≤ g ∧ (g : Int) ∣ q ∧ Nat.gcd g (zSqrtDNorm d (a, b)).natAbs = 1) ∨
            CReal.lt (CReal.ofRat (RatQ.ofInt (2 * q))) (embedZSqrtD d (a, -b)) ∨
            CReal.lt (embedZSqrtD d (a, -b)) (CReal.ofRat (RatQ.ofInt (-(2 * q)))))
    (hcos : CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ) = embedZSqrtD d (a, b)) :
    ¬ IsRealPiRational θ := by
  rcases hobs with ⟨g, hg, hgq, hcop⟩ | hesc
  · exact quad_cos_irrational_of_norm_obstruction hd θ a b q g hg hgq hcop hcos
  · exact quad_cos_irrational_of_galois_escape hd θ a b q hq hesc hcos

theorem quad_cos_sq_irrational_over_pi {d : Nat} (hd : NotSquareInt d)
    (θ : CReal) (a b q : Int) (hq : 0 < q)
    (hobs : (∃ g : Nat, 2 ≤ g ∧ (g : Int) ∣ q ∧ Nat.gcd g (zSqrtDNorm d (a - 2 * q, b)).natAbs = 1) ∨
            CReal.lt (CReal.ofRat (RatQ.ofInt (2 * q))) (embedZSqrtD d (a - 2 * q, -b)) ∨
            CReal.lt (embedZSqrtD d (a - 2 * q, -b)) (CReal.ofRat (RatQ.ofInt (-(2 * q)))))
    (hcos : CReal.ofRat (RatQ.ofInt q) * (4 * cosCReal θ * cosCReal θ) = embedZSqrtD d (a, b)) :
    ¬ IsRealPiRational θ := by
  intro hrat
  have h2t : 2 * θ = θ + θ := by
    have h2 : (2 : CReal) = 1 + 1 := by
      change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rw [h2, CReal.add_mul, CReal.one_mul]
  have h2cos : CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal (2 * θ)) = embedZSqrtD d (a - 2 * q, b) := by
    rw [h2t, cosCReal_double θ, CReal.mul_sub, CReal.mul_one, ← CReal.mul_assoc 2,
        ← CReal.mul_assoc 2]
    have h4 : (2 : CReal) * 2 = 4 := by
      change CReal.ofRat 2 * CReal.ofRat 2 = CReal.ofRat 4
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rw [h4, CReal.mul_sub, hcos]
    have hsub : embedZSqrtD d (a, b) - CReal.ofRat (RatQ.ofInt q) * 2 = embedZSqrtD d (a - 2 * q, b) := by
      have h2q : CReal.ofRat (RatQ.ofInt q) * 2 = embedZSqrtD d (2 * q, 0) := by
        rw [embedZSqrtD_ofInt, RatQ.ofInt_mul, CReal.ofRat_mul, CReal.mul_comm]; rfl
      rw [h2q, ← embedZSqrtD_sub]
      unfold zSqrtDSub; congr 1; apply Prod.ext <;> omega
    exact hsub
  exact quad_cos_irrational_over_pi hd (2 * θ) (a - 2 * q) b q hq hobs h2cos
    (isRealPiRational_two_mul_of hrat)

/-- Direct `ℤ[φ]` norm obstruction criterion (covers `V120`, `V600`, `H3`, `H4` in one line!). -/
def chebHomZPhi : Nat → (Int × Int) → Int → (Int × Int)
  | 0, _, _ => (2, 0)
  | 1, α, _ => α
  | n + 2, α, q => zPhiSub (zPhiMul α (chebHomZPhi (n + 1) α q))
      (zPhiMul (q * q, 0) (chebHomZPhi n α q))

def zPhiPow (x : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => zPhiMul (zPhiPow x n) x

theorem zPhiNorm_pow (x : Int × Int) : ∀ n : Nat, zPhiNorm (zPhiPow x n) = (zPhiNorm x) ^ n
  | 0 => by simp [zPhiPow, zPhiNorm]
  | n + 1 => by rw [zPhiPow, zPhiNorm_mul, zPhiNorm_pow x n, Int.pow_succ]

private theorem zPhiMul_comm (x y : Int × Int) : zPhiMul x y = zPhiMul y x := by
  unfold zPhiMul; apply Prod.ext
  · have t1 : x.1 * y.1 = y.1 * x.1 := Int.mul_comm _ _
    have t2 : x.2 * y.2 = y.2 * x.2 := Int.mul_comm _ _
    omega
  · have t1 : x.1 * y.2 = y.2 * x.1 := Int.mul_comm _ _
    have t2 : x.2 * y.1 = y.1 * x.2 := Int.mul_comm _ _
    have t3 : x.2 * y.2 = y.2 * x.2 := Int.mul_comm _ _
    omega

private theorem zPhiMul_assoc (x y z : Int × Int) : zPhiMul (zPhiMul x y) z = zPhiMul x (zPhiMul y z) := by
  apply embedZPhi_injective
  rw [embedZPhi_mul, embedZPhi_mul, embedZPhi_mul, embedZPhi_mul, CReal.mul_assoc]

private theorem chebHomZPhi_sub_pow_dvd_aux (m : Nat) (α : Int × Int) (q : Int) :
    ∃ r : Int × Int, zPhiSub (chebHomZPhi (m + 1) α q) (zPhiPow α (m + 1)) = zPhiMul (q, 0) r := by
  induction m with
  | zero =>
    refine ⟨(0, 0), ?_⟩
    apply Prod.ext <;> simp [chebHomZPhi, zPhiPow, zPhiSub, zPhiMul]
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨(-2 * q, 0), ?_⟩
      apply Prod.ext
      · simp only [chebHomZPhi, zPhiPow, zPhiSub, zPhiMul, Int.one_mul, Int.zero_mul,
          Int.mul_zero, Int.add_zero, Int.sub_zero]
        have h1 : q * q * 2 = 2 * (q * q) := Int.mul_comm _ _
        have h2 : q * (-2 * q) = (-2) * (q * q) := by ac_rfl
        omega
      · simp [chebHomZPhi, zPhiPow, zPhiSub, zPhiMul]
    | succ j =>
      rcases ih with ⟨r, hr⟩
      refine ⟨zPhiSub (zPhiMul α r) (zPhiMul (q, 0) (chebHomZPhi (j + 1) α q)), ?_⟩
      apply embedZPhi_injective
      change embedZPhi (zPhiSub
          (zPhiSub (zPhiMul α (chebHomZPhi (j + 2) α q))
            (zPhiMul (q * q, 0) (chebHomZPhi (j + 1) α q)))
          (zPhiMul (zPhiPow α (j + 2)) α)) =
        embedZPhi (zPhiMul (q, 0) (zPhiSub (zPhiMul α r) (zPhiMul (q, 0) (chebHomZPhi (j + 1) α q))))
      rw [embedZPhi_sub, embedZPhi_sub, embedZPhi_mul, embedZPhi_mul, embedZPhi_mul,
          embedZPhi_mul, embedZPhi_sub, embedZPhi_mul, embedZPhi_mul,
          embedZPhi_ofInt (q * q), embedZPhi_ofInt q]
      have hrC := congrArg embedZPhi hr
      rw [embedZPhi_sub, embedZPhi_mul, embedZPhi_ofInt q] at hrC
      have h1 : embedZPhi α * embedZPhi (chebHomZPhi (j + 2) α q) -
          embedZPhi (zPhiPow α (j + 2)) * embedZPhi α =
          CReal.ofRat (RatQ.ofInt q) * (embedZPhi α * embedZPhi r) := by
        rw [CReal.mul_comm (embedZPhi (zPhiPow α (j + 2))), ← CReal.mul_sub, hrC,
            CReal.mul_left_comm]
      have h2 : CReal.ofRat (RatQ.ofInt (q * q)) * embedZPhi (chebHomZPhi (j + 1) α q) =
          CReal.ofRat (RatQ.ofInt q) * (CReal.ofRat (RatQ.ofInt q) * embedZPhi (chebHomZPhi (j + 1) α q)) := by
        rw [RatQ.ofInt_mul, CReal.ofRat_mul, CReal.mul_assoc]
      rw [h2, CReal.mul_sub, ← h1]
      let A := embedZPhi α * embedZPhi (chebHomZPhi (j + 2) α q)
      let B := CReal.ofRat (RatQ.ofInt q) * (CReal.ofRat (RatQ.ofInt q) * embedZPhi (chebHomZPhi (j + 1) α q))
      let C := embedZPhi (zPhiPow α (j + 2)) * embedZPhi α
      change A - B - C = (A - C) - B
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
          CReal.add_assoc A (-B) (-C), CReal.add_comm (-B) (-C), ← CReal.add_assoc A (-C) (-B)]

private theorem chebHomRing_eq_chebHomZPhi (α : Int × Int) (q : Int) :
    ∀ n : Nat, chebHomRing zPhiRingEmbed n α (q, 0) = chebHomZPhi n α q
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    unfold chebHomRing chebHomZPhi
    rw [chebHomRing_eq_chebHomZPhi α q (n + 1), chebHomRing_eq_chebHomZPhi α q n]
    have hqq : zPhiRingEmbed.mul (q, 0) (q, 0) = (q * q, 0) := by
      change zPhiMul (q, 0) (q, 0) = (q * q, 0); unfold zPhiMul; apply Prod.ext <;> simp
    rw [hqq]; rfl

private theorem powRing_zPhi_ofInt (q : Int) :
    ∀ n : Nat, powRing zPhiRingEmbed (q, 0) n = (q ^ n, 0)
  | 0 => by simp [powRing, zPhiRingEmbed]
  | n + 1 => by
    rw [powRing, powRing_zPhi_ofInt q n]
    change zPhiMul (q ^ n, 0) (q, 0) = (q ^ (n + 1), 0)
    unfold zPhiMul; apply Prod.ext <;> simp [Int.pow_succ]

theorem zPhi_cos_irrational_of_norm_obstruction (θ : CReal) (a b q : Int) (g : Nat) (hg : 2 ≤ g)
    (hgq : (g : Int) ∣ q) (hcop : Nat.gcd g (zPhiNorm (a, b)).natAbs = 1)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ) = embedZPhi (a, b)) :
    ¬ IsRealPiRational θ := by
  intro hrat
  have hcos' : zPhiRingEmbed.toCReal (q, 0) * (2 * cosCReal θ) = zPhiRingEmbed.toCReal (a, b) := by
    change embedZPhi (q, 0) * (2 * cosCReal θ) = embedZPhi (a, b)
    rwa [embedZPhi_ofInt q]
  obtain ⟨n, hn, hcheb⟩ := isRealPiRational_implies_chebHomRing zPhiRingEmbed hcos' hrat
  rw [chebHomRing_eq_chebHomZPhi, powRing_zPhi_ofInt] at hcheb
  have hrhs : zPhiRingEmbed.mul (zPhiRingEmbed.ofInt 2) (q ^ n, 0) = (2 * q ^ n, 0) := by
    change zPhiMul (2, 0) (q ^ n, 0) = (2 * q ^ n, 0); unfold zPhiMul; apply Prod.ext <;> simp
  rw [hrhs] at hcheb
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
  | succ m =>
    obtain ⟨r, hr⟩ := chebHomZPhi_sub_pow_dvd_aux m (a, b) q
    rw [hcheb] at hr
    have hpow_eq : zPhiPow (a, b) (m + 1) = zPhiMul (q, 0) (zPhiSub (2 * q ^ m, 0) r) := by
      have hqpow : 2 * q ^ (m + 1) = q * (2 * q ^ m) := by rw [Int.pow_succ]; ac_rfl
      have h1 := congrArg Prod.fst hr
      have h2 := congrArg Prod.snd hr
      dsimp only [zPhiSub, zPhiMul] at h1 h2
      unfold zPhiMul zPhiSub
      apply Prod.ext <;> (dsimp only; simp only [Int.mul_sub, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero]; omega)
    have hnorm := congrArg zPhiNorm hpow_eq
    rw [zPhiNorm_pow, zPhiNorm_mul] at hnorm
    have hnq : zPhiNorm (q, 0) = q * q := by unfold zPhiNorm; simp
    rw [hnq] at hnorm
    have hgdvd : (g : Int) ∣ (zPhiNorm (a, b)) ^ (m + 1) := by
      rcases hgq with ⟨c, hc⟩
      refine ⟨c * q * zPhiNorm (zPhiSub (2 * q ^ m, 0) r), ?_⟩
      rw [hnorm, hc]; ac_rfl
    have hgdvd_nat : g ∣ ((zPhiNorm (a, b)) ^ (m + 1)).natAbs := Int.ofNat_dvd_left.mp hgdvd
    have hpow_abs : ((zPhiNorm (a, b)) ^ (m + 1)).natAbs = (zPhiNorm (a, b)).natAbs ^ (m + 1) := by
      clear hgdvd hgdvd_nat hnorm
      induction (m + 1) with
      | zero => simp
      | succ k ih => rw [Int.pow_succ, Nat.pow_succ, Int.natAbs_mul, ih]
    rw [hpow_abs] at hgdvd_nat
    have hcop_pow := nat_gcd_pow_eq_one hcop (m + 1)
    have hgd := Nat.dvd_gcd (Nat.dvd_refl g) hgdvd_nat
    rw [hcop_pow] at hgd
    have hle := Nat.le_of_dvd Nat.zero_lt_one hgd
    omega

theorem zPhi_sq_cos_irrational_of_norm_obstruction (θ : CReal) (a b q : Int) (g : Nat) (hg : 2 ≤ g)
    (hgq : (g : Int) ∣ q) (hcop : Nat.gcd g (zPhiNorm (a - 2 * q, b)).natAbs = 1)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (4 * cosCReal θ * cosCReal θ) = embedZPhi (a, b)) :
    ¬ IsRealPiRational θ := by
  intro hrat
  have h2t : 2 * θ = θ + θ := by
    have h2 : (2 : CReal) = 1 + 1 := by
      change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rw [h2, CReal.add_mul, CReal.one_mul]
  have h2cos : CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal (2 * θ)) = embedZPhi (a - 2 * q, b) := by
    rw [h2t, cosCReal_double θ, CReal.mul_sub, CReal.mul_one, ← CReal.mul_assoc 2,
        ← CReal.mul_assoc 2]
    have h4 : (2 : CReal) * 2 = 4 := by
      change CReal.ofRat 2 * CReal.ofRat 2 = CReal.ofRat 4
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rw [h4, CReal.mul_sub, hcos]
    have h2q : CReal.ofRat (RatQ.ofInt q) * 2 = embedZPhi (2 * q, 0) := by
      rw [embedZPhi_ofInt, RatQ.ofInt_mul, CReal.ofRat_mul, CReal.mul_comm]; rfl
    rw [h2q, ← embedZPhi_sub]
    unfold zPhiSub; congr 1; apply Prod.ext <;> omega
  exact zPhi_cos_irrational_of_norm_obstruction (2 * θ) (a - 2 * q) b q g hg hgq hcop h2cos
    (isRealPiRational_two_mul_of hrat)

/-- **Galois-conjugate escape directly in `ℤ[φ]`**: if `q * (2 cos θ) = a + bφ` (`q > 0`) and
    its conjugate `(2a + b - b√5) / (2q)` lies strictly outside `[-2, 2]`, then `¬ IsRealPiRational θ`. -/
theorem zPhi_cos_irrational_of_galois_escape (θ : CReal) (a b q : Int) (hq : 0 < q)
    (hesc : CReal.lt (CReal.ofRat (RatQ.ofInt (4 * q))) (embedZSqrtD 5 (2 * a + b, -b)) ∨
            CReal.lt (embedZSqrtD 5 (2 * a + b, -b)) (CReal.ofRat (RatQ.ofInt (-(4 * q)))))
    (hcos : CReal.ofRat (RatQ.ofInt q) * (2 * cosCReal θ) = embedZPhi (a, b)) :
    ¬ IsRealPiRational θ := by
  have hcos5 : CReal.ofRat (RatQ.ofInt (2 * q)) * (2 * cosCReal θ) =
      embedZSqrtD 5 (2 * a + b, b) := by
    rw [RatQ.ofInt_mul, CReal.ofRat_mul, CReal.mul_assoc, hcos]
    exact two_mul_embedZPhi (a, b)
  have hesc' : CReal.lt (CReal.ofRat (RatQ.ofInt (2 * (2 * q)))) (embedZSqrtD 5 (2 * a + b, -b)) ∨
      CReal.lt (embedZSqrtD 5 (2 * a + b, -b)) (CReal.ofRat (RatQ.ofInt (-(2 * (2 * q))))) := by
    have h4 : 2 * (2 * q) = 4 * q := by omega
    rwa [h4]
  exact quad_cos_irrational_of_galois_escape notSquareInt_five θ (2 * a + b) b (2 * q)
    (by omega) hesc' hcos5

end TrigCReal
