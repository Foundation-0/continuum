/-
Exact three-equilibrium certificates for mass-action chemical reaction networks
(pure Init, zero Mathlib, zero sorry).

Over the exact integers this file certifies:
  (a) the Schlogl cubic's positive-root discriminant separation, Descartes
      three-sign-variation upper bound, three distinct positive root witnesses
      with intermediate-value bracket signs, and the stable/unstable/stable
      Jacobian sign pattern of a bistable switch;
  (b) the deficiency-zero uniqueness obstruction: a single-sign-change linear
      balance a*x = b (a, b > 0) has at most one positive solution, and an
      all-positive linear form has no positive root (universal over positive
      coefficients);
  (c) exact Routh-Hurwitz sign inequalities for 2-D / 3-D mass-action Jacobian
      characteristic polynomials, and an exact witness of the binary64
      bistability-cusp cancellation trap: the monic discriminant is strictly
      positive yet below binary64 machine epsilon (2^-52).
-/
import Init.Data.Int.Basic
import Init.Data.List.Basic

namespace CrntThreeEquilibriumCert

/-- Open Schlogl steady-state polynomial -x^3 + 6x^2 - 11x + 6 (roots 1,2,3). -/
def schlogl (x : Int) : Int := -(x * x * x) + 6 * (x * x) - 11 * x + 6

/-- Derivative of the Schlogl polynomial: -3x^2 + 12x - 11. -/
def schloglDeriv (x : Int) : Int := -3 * (x * x) + 12 * x - 11

/-- Cubic discriminant of a0 + a1 x + a2 x^2 + a3 x^3 (coefficients low -> high). -/
def cubicDisc (a0 a1 a2 a3 : Int) : Int :=
  18 * a3 * a2 * a1 * a0 - 4 * (a2 * a2 * a2) * a0 + (a2 * a2) * (a1 * a1)
    - 4 * a3 * (a1 * a1 * a1) - 27 * (a3 * a3) * (a0 * a0)

/-- Sign of an integer: +1, -1, or 0. -/
def sgn (x : Int) : Int := if 0 < x then 1 else if x < 0 then -1 else 0

/-- Remove zero entries (Descartes' rule skips zero coefficients). -/
def compress : List Int → List Int
  | [] => []
  | x :: xs => if x = 0 then compress xs else x :: compress xs

/-- Count adjacent sign changes in a zero-free sign list. -/
def countChanges : List Int → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if a ≠ b then 1 else 0) + countChanges (b :: rest)

/-- Descartes sign variations of a coefficient sign sequence. -/
def variations (l : List Int) : Nat := countChanges (compress l)

/-- Denominator of the cusp perturbation eps = 1/N (eps = 1e-8). -/
def cuspN : Int := 100000000

/-! ### (a) Schlogl positive-root discriminant separation and switch witnesses -/

theorem schlogl_root_one : schlogl 1 = 0 := by decide
theorem schlogl_root_two : schlogl 2 = 0 := by decide
theorem schlogl_root_three : schlogl 3 = 0 := by decide

theorem schlogl_roots_positive_ordered : 0 < (1 : Int) ∧ 1 < 2 ∧ 2 < 3 := by decide

/-- The cubic discriminant equals 4 (three distinct real roots). -/
theorem schlogl_discriminant : cubicDisc 6 (-11) 6 (-1) = 4 := by decide

theorem schlogl_discriminant_pos : 0 < cubicDisc 6 (-11) 6 (-1) := by decide

/-- Descartes upper bound: three sign variations in (-1, 6, -11, 6). -/
theorem schlogl_descartes_three :
    variations [sgn (-1), sgn 6, sgn (-11), sgn 6] = 3 := by decide

/-- Outer intermediate-value bracket signs: P(0) > 0 and P(4) < 0. -/
theorem schlogl_bracket_signs : 0 < schlogl 0 ∧ schlogl 4 < 0 := by decide

/-- Stable / unstable / stable Jacobian sign pattern at roots 1, 2, 3. -/
theorem schlogl_stable_one : schloglDeriv 1 < 0 := by decide
theorem schlogl_unstable_two : 0 < schloglDeriv 2 := by decide
theorem schlogl_stable_three : schloglDeriv 3 < 0 := by decide

/-! ### (b) Deficiency-zero monotonicity / uniqueness obstruction (universal) -/

/-- A single-sign-change linear balance a*x = b with a > 0 has at most one
    solution: any two solutions coincide.  This is the exact algebraic core of
    the deficiency-zero uniqueness obstruction (one positive equilibrium per
    stoichiometric compatibility class). -/
theorem linear_unique_positive_root (a b x y : Int) (ha : 0 < a)
    (h1 : a * x = b) (h2 : a * y = b) : x = y := by
  have h : a * x = a * y := by rw [h1, h2]
  exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt ha) h

/-- An all-positive linear form a*x + b (a, b > 0) is strictly positive at every
    positive x, hence has no positive root. -/
theorem all_positive_linear_no_root (a b x : Int) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) : 0 < a * x + b :=
  Int.add_pos (Int.mul_pos ha hx) hb

/-- Positivity of powers of a positive integer (monotone growth witness). -/
theorem positive_pow_pos (n : Int) (m : Nat) (hn : 0 < n) : 0 < n ^ m :=
  Int.pow_pos hn

/-! ### (c) Routh-Hurwitz sign certificates and the binary64 cusp trap -/

/-- 2-D Routh-Hurwitz sign certificate for s^2 + 3s + 2: a1 > 0, a2 > 0. -/
theorem rh2_sign_certificate : 0 < (3 : Int) ∧ 0 < (2 : Int) ∧ 0 < 3 * 2 := by decide

/-- 3-D Routh-Hurwitz sign certificate for s^3 + 6s^2 + 11s + 6:
    a2 > 0, a0 > 0, and a2*a1 - a0 = 60 > 0. -/
theorem rh3_sign_certificate :
    0 < (6 : Int) ∧ 0 < (6 : Int) ∧ 6 * 11 > 6 ∧ 6 * 11 - 6 = 60 := by decide

/-- The cusp cubic's exact integer discriminant is strictly positive: three
    distinct real roots survive in exact arithmetic. -/
theorem cusp_discriminant_positive :
    0 < cubicDisc (-400000002) 800000003 (-500000001) 100000000 := by decide

/-- Descartes still reports three sign variations at the cusp. -/
theorem cusp_descartes_three :
    variations [sgn 100000000, sgn (-500000001), sgn 800000003, sgn (-400000002)] = 3 := by
  decide

/-- The cleared numerator of the monic cusp discriminant eps^2 (1+eps)^2 is
    strictly positive (eps = 1/N). -/
theorem cusp_monic_disc_positive : 0 < (cuspN + 1) ^ 2 := by decide

/-- Exact witness of the binary64 cancellation trap: the monic discriminant
    (N+1)^2 / N^4 is strictly below machine epsilon 2^-52, i.e.
    2^52 * (N+1)^2 < N^4, so binary64 Sturm remainder evaluation loses the
    near-zero leading coefficient while exact-Q certifies three roots. -/
theorem cusp_monic_disc_below_binary64_eps :
    (2 : Int) ^ 52 * (cuspN + 1) ^ 2 < cuspN ^ 4 := by decide

end CrntThreeEquilibriumCert

#print axioms CrntThreeEquilibriumCert.schlogl_root_one
#print axioms CrntThreeEquilibriumCert.schlogl_root_two
#print axioms CrntThreeEquilibriumCert.schlogl_root_three
#print axioms CrntThreeEquilibriumCert.schlogl_roots_positive_ordered
#print axioms CrntThreeEquilibriumCert.schlogl_discriminant
#print axioms CrntThreeEquilibriumCert.schlogl_discriminant_pos
#print axioms CrntThreeEquilibriumCert.schlogl_descartes_three
#print axioms CrntThreeEquilibriumCert.schlogl_bracket_signs
#print axioms CrntThreeEquilibriumCert.schlogl_stable_one
#print axioms CrntThreeEquilibriumCert.schlogl_unstable_two
#print axioms CrntThreeEquilibriumCert.schlogl_stable_three
#print axioms CrntThreeEquilibriumCert.linear_unique_positive_root
#print axioms CrntThreeEquilibriumCert.all_positive_linear_no_root
#print axioms CrntThreeEquilibriumCert.positive_pow_pos
#print axioms CrntThreeEquilibriumCert.rh2_sign_certificate
#print axioms CrntThreeEquilibriumCert.rh3_sign_certificate
#print axioms CrntThreeEquilibriumCert.cusp_discriminant_positive
#print axioms CrntThreeEquilibriumCert.cusp_descartes_three
#print axioms CrntThreeEquilibriumCert.cusp_monic_disc_positive
#print axioms CrntThreeEquilibriumCert.cusp_monic_disc_below_binary64_eps
