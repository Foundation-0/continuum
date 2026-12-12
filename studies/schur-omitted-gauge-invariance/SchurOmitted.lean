/-
Exact two-loop omitted-variable Schur-complement
excess identity and exact equality locus (pure Init, Int, cleared denominators).

Model: Y = beta*X + gamma*Z (+ independent noise), Cov(X,Z) block [[a, b], [b, c]].
Omitting Z, the best linear predictor from X alone has
  bias numerator     a*(betaHat - beta) = gamma*b
  excess numerator   a*Var(beta X + gamma Z) - Cov(Y,X)^2 = gamma^2 * (a*c - b^2).
3x3 form (observed X1, X2; omitted Z): detA * excess = gamma^2 * det(Sigma3).
-/

namespace SchurOmitted

/-- a * Var(beta X + gamma Z) with the cross term written without numerals. -/
def fullVarNum (a b c beta gamma : Int) : Int :=
  a * (beta * beta * a + beta * gamma * b + beta * gamma * b + gamma * gamma * c)

/-- Cov(Y, X) = beta*a + gamma*b. -/
def covYX (a b beta gamma : Int) : Int := beta * a + gamma * b

/-- Cleared excess numerator a*(MSE_omitted - MSE_full) = a*Var - Cov^2. -/
def excessNum (a b c beta gamma : Int) : Int :=
  fullVarNum a b c beta gamma - covYX a b beta gamma * covYX a b beta gamma

/-- Theorem C (identity): excess numerator equals gamma^2 times the Schur determinant. -/
theorem theoremC_excess_identity (a b c beta gamma : Int) :
    excessNum a b c beta gamma = gamma * gamma * (a * c - b * b) := by
  simp only [excessNum, fullVarNum, covYX, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
    Int.neg_add, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Bias identity: a*betaHat = Cov(Y,X), so a*(betaHat - beta) = gamma*b. -/
theorem theoremC_bias_identity (a b beta gamma : Int) :
    covYX a b beta gamma - a * beta = gamma * b := by
  simp only [covYX, Int.mul_comm]
  omega

/-- Zero-bias locus: the omitted-variable bias vanishes iff gamma = 0 or b = 0. -/
theorem theoremC_zero_bias_locus (a b beta gamma : Int)
    (h : covYX a b beta gamma - a * beta = 0) : gamma = 0 ∨ b = 0 := by
  rw [theoremC_bias_identity] at h
  exact Int.mul_eq_zero.mp h

/-- Square of a nonzero integer is strictly positive (constructive case split). -/
theorem sq_pos_of_ne (g : Int) (hg : g ≠ 0) : 0 < g * g := by
  cases Int.lt_or_lt_of_ne hg with
  | inl hlt => exact Int.mul_pos_of_neg_of_neg hlt hlt
  | inr hgt => exact Int.mul_pos hgt hgt

/-- Theorem C (strict attenuation): positive-definite block (a*c - b^2 > 0) and
gamma ≠ 0 force a strictly positive excess. -/
theorem theoremC_strict_attenuation (a b c beta gamma : Int)
    (hpd : 0 < a * c - b * b) (hg : gamma ≠ 0) : 0 < excessNum a b c beta gamma := by
  rw [theoremC_excess_identity]
  exact Int.mul_pos (sq_pos_of_ne gamma hg) hpd

/-- Theorem C (full Sylvester PD2 hypothesis): 0 < a and 0 < a*c - b^2 with gamma ≠ 0. -/
theorem theoremC_strict_attenuation_pd2 (a b c beta gamma : Int)
    (ha : 0 < a) (hpd : 0 < a * c - b * b) (hg : gamma ≠ 0) :
    0 < a * excessNum a b c beta gamma :=
  Int.mul_pos ha (theoremC_strict_attenuation a b c beta gamma hpd hg)

/-- Theorem C (exact equality locus, B = 0 direction): gamma = 0 gives zero excess. -/
theorem theoremC_equality_of_zero (a b c beta : Int) : excessNum a b c beta 0 = 0 := by
  rw [theoremC_excess_identity]
  simp only [Int.zero_mul]

/-- Theorem C (exact equality locus, converse): on a PD block, zero excess forces gamma = 0. -/
theorem theoremC_zero_excess_forces (a b c beta gamma : Int)
    (hpd : 0 < a * c - b * b) (h0 : excessNum a b c beta gamma = 0) : gamma = 0 := by
  rw [theoremC_excess_identity] at h0
  cases Int.mul_eq_zero.mp h0 with
  | inl hgg =>
    cases Int.mul_eq_zero.mp hgg with
    | inl h => exact h
    | inr h => exact h
  | inr hd => exact absurd hd (Int.ne_of_gt hpd)

/-- 3x3 version: observed (X1, X2) with block A = [[p,q],[q,r]], cross b = (s,t),
omitted variance c.  adj(A) = [[r,-q],[-q,p]]. -/
def g1 (p q s beta1 beta2 gamma : Int) : Int := p * beta1 + q * beta2 + gamma * s
def g2 (q r t beta1 beta2 gamma : Int) : Int := q * beta1 + r * beta2 + gamma * t

def detA (p q r : Int) : Int := p * r - q * q

/-- det(Sigma3) by cofactor expansion along the first row of [[p,q,s],[q,r,t],[s,t,c]]. -/
def det3 (p q r s t c : Int) : Int :=
  p * (r * c - t * t) - q * (q * c - t * s) + s * (q * t - r * s)

/-- Var(beta1 X1 + beta2 X2 + gamma Z) (numeral-free cross terms). -/
def var3 (p q r s t c beta1 beta2 gamma : Int) : Int :=
  beta1 * beta1 * p + beta1 * beta2 * q + beta1 * beta2 * q + beta2 * beta2 * r
    + gamma * beta1 * s + gamma * beta1 * s + gamma * beta2 * t + gamma * beta2 * t
    + gamma * gamma * c

/-- g^T adj(A) g. -/
def adjForm (p q r g1v g2v : Int) : Int := r * g1v * g1v - q * g1v * g2v - q * g1v * g2v + p * g2v * g2v

/-- Theorem C (3x3 Schur identity): detA * Var - g^T adj(A) g = gamma^2 * det(Sigma3). -/
theorem theoremC_schur3_identity (p q r s t c beta1 beta2 gamma : Int) :
    detA p q r * var3 p q r s t c beta1 beta2 gamma
      - adjForm p q r (g1 p q s beta1 beta2 gamma) (g2 q r t beta1 beta2 gamma)
      = gamma * gamma * det3 p q r s t c := by
  simp only [detA, var3, adjForm, g1, g2, det3, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
    Int.neg_add, Int.neg_neg, Int.mul_comm, Int.mul_left_comm]
  omega

/-- 3x3 strict attenuation on a PD Sigma3 (det3 > 0) with gamma ≠ 0. -/
theorem theoremC_schur3_strict (p q r s t c beta1 beta2 gamma : Int)
    (hdet : 0 < det3 p q r s t c) (hg : gamma ≠ 0) :
    0 < detA p q r * var3 p q r s t c beta1 beta2 gamma
      - adjForm p q r (g1 p q s beta1 beta2 gamma) (g2 q r t beta1 beta2 gamma) := by
  rw [theoremC_schur3_identity]
  exact Int.mul_pos (sq_pos_of_ne gamma hg) hdet

/-- NonVacuity witnesses. -/
theorem nonvacuity_theoremC_strict_attenuation :
    ∃ a b c gamma : Int, 0 < a * c - b * b ∧ gamma ≠ 0 ∧ excessNum a b c 1 gamma = 3 :=
  ⟨2, 1, 2, 1, by decide, by decide, by decide⟩

theorem nonvacuity_theoremC_zero_bias_locus :
    ∃ a b beta gamma : Int, covYX a b beta gamma - a * beta = 0 ∧ gamma ≠ 0 :=
  ⟨2, 0, 1, 3, by decide, by decide⟩

theorem nonvacuity_theoremC_zero_excess_forces :
    ∃ a b c : Int, 0 < a * c - b * b ∧ excessNum a b c 5 0 = 0 :=
  ⟨2, 1, 2, by decide, by decide⟩

theorem nonvacuity_sq_pos_of_ne : ∃ g : Int, g ≠ 0 ∧ g * g = 9 := ⟨-3, by decide, by decide⟩

theorem nonvacuity_theoremC_schur3_strict :
    ∃ p q r s t c gamma : Int, 0 < detA p q r ∧ 0 < det3 p q r s t c ∧ gamma ≠ 0 ∧
      0 < detA p q r * var3 p q r s t c 1 (-1) gamma
        - adjForm p q r (g1 p q s 1 (-1) gamma) (g2 q r t 1 (-1) gamma) :=
  ⟨2, 1, 2, 1, 1, 2, 1, by decide, by decide, by decide, by decide⟩

theorem nonvacuity_theoremC_strict_attenuation_pd2 :
    ∃ a b c gamma : Int, 0 < a ∧ 0 < a * c - b * b ∧ gamma ≠ 0 ∧ excessNum a b c 1 gamma = 3 :=
  ⟨2, 1, 2, 1, by decide, by decide, by decide, by decide⟩

end SchurOmitted

#print axioms SchurOmitted.theoremC_excess_identity
#print axioms SchurOmitted.theoremC_bias_identity
#print axioms SchurOmitted.theoremC_zero_bias_locus
#print axioms SchurOmitted.sq_pos_of_ne
#print axioms SchurOmitted.theoremC_strict_attenuation
#print axioms SchurOmitted.theoremC_strict_attenuation_pd2
#print axioms SchurOmitted.theoremC_equality_of_zero
#print axioms SchurOmitted.theoremC_zero_excess_forces
#print axioms SchurOmitted.theoremC_schur3_identity
#print axioms SchurOmitted.theoremC_schur3_strict
#print axioms SchurOmitted.nonvacuity_theoremC_strict_attenuation
#print axioms SchurOmitted.nonvacuity_theoremC_zero_bias_locus
#print axioms SchurOmitted.nonvacuity_theoremC_zero_excess_forces
#print axioms SchurOmitted.nonvacuity_sq_pos_of_ne
#print axioms SchurOmitted.nonvacuity_theoremC_schur3_strict
#print axioms SchurOmitted.nonvacuity_theoremC_strict_attenuation_pd2
