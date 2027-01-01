/-
Schur-inlet dichotomy and the exact obstruction to a regular
boundary-triple renormalization at b* = 0.

The algebraic core is unconditional. It says that a zero source either
produces a genuine kernel vector, or the inlet state is trivial; if the
response is injective, a normalized inlet cannot be divisible by b*.
-/
import DazeConservedCurrent

open scoped ComplexConjugate
noncomputable section

variable {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E] [Module R E]

/-- Exact dichotomy at b*=0: either the response loses injectivity (a genuine
closed-channel resonance), or the inlet state is zero. -/
theorem schur_inlet_dichotomy (B Q : E →ₗ[R] E) (x e0 : E) (E0 bstar : R)
    (hinlet : (B - Q) x = (E0 * bstar) • e0) (hb : bstar = 0) :
    ¬ Function.Injective (B - Q) ∨ x = 0 := by
  by_cases hx : x = 0
  · exact Or.inr hx
  · left
    intro hinj
    exact hx (schur_inlet_injective_zero B Q x e0 E0 bstar hinlet hb hinj)

/-- A normalized inlet functional makes the injective branch impossible. -/
theorem schur_inlet_inlet_one_false [Nontrivial R]
    (B Q : E →ₗ[R] E) (x e0 : E) (E0 bstar : R) (ℓ : E →ₗ[R] R)
    (hinlet : (B - Q) x = (E0 * bstar) • e0) (hb : bstar = 0)
    (hinj : Function.Injective (B - Q)) (hlx : ℓ x = 1) : False := by
  have hx : x = 0 :=
    schur_inlet_injective_zero B Q x e0 E0 bstar hinlet hb hinj
  rw [hx, map_zero] at hlx
  exact zero_ne_one hlx

/-- If an inlet-one state were x=b*•y for a regular renormalized state y,
then b* could not be zero. Equivalently, division by b* cannot be performed
on a fixed inlet-one state through a zero of b*. -/
theorem inlet_one_not_divisible [Nontrivial R]
    (ℓ : E →ₗ[R] R) (x y : E) (b : R)
    (hxy : x = b • y) (hlx : ℓ x = 1) : b ≠ 0 := by
  intro hb
  rw [hxy, hb, zero_smul, map_zero] at hlx
  exact zero_ne_one hlx

/-- The contrapositive form used at a zero: if b*=0 and x=b*•y then every
linear inlet functional vanishes on x. -/
theorem inlet_vanishes_of_divisible (ℓ : E →ₗ[R] R)
    (x y : E) (b : R) (hb : b = 0) (hxy : x = b • y) : ℓ x = 0 := by
  rw [hxy, hb, zero_smul, map_zero]

/-- A regular inverse-response produces a nonzero renormalized vector away
from e0=0, but multiplying it by b* still gives the zero state at b*=0. -/
theorem regular_resolvent_renormalization (M : E ≃ₗ[R] E)
    (E0 b : R) (e0 : E) :
    b • (E0 • M.symm e0) = (E0 * b) • M.symm e0 := by
  rw [smul_smul, mul_comm]

#print axioms schur_inlet_dichotomy
#print axioms schur_inlet_inlet_one_false
#print axioms inlet_one_not_divisible
#print axioms inlet_vanishes_of_divisible
#print axioms regular_resolvent_renormalization