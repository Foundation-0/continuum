import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

/-!
# Collective synchronisation: exact operator statements

Five groups of theorems about oriented agents on graphs and in the continuum.
All constants are written out. Parameters: `χ` inertia, `η` friction, `J` stiffness,
`W` coupling weights, `lam` a graph Laplacian eigenvalue, `K = J * lam`, `τ` delay.
-/

open scoped Matrix
namespace AvianSync

/-! ## Pillar 1a. Discrete spin dynamics on a weighted graph -/

/-- Three-component real vectors. -/
abbrev V3 := Fin 3 → ℝ

/-- Product rule for the dot product of two moving vectors. -/
theorem hasDerivAt_dot {f g : ℝ → V3} {f' g' : V3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  rw [hasDerivAt_pi] at hf hg
  simp only [dotProduct, Fin.sum_univ_three]
  have h := (((hf 0).mul (hg 0)).add ((hf 1).mul (hg 1))).add ((hf 2).mul (hg 2))
  refine h.congr_deriv ?_
  ring

/-- The scalar equation `y' = -a y` has only the exponential solution. -/
theorem linear_decay {y : ℝ → ℝ} {a : ℝ} (h : ∀ t, HasDerivAt y (-a * y t) t) (t : ℝ) :
    y t = Real.exp (-a * t) * y 0 := by
  have key : ∀ t, HasDerivAt (fun t => Real.exp (a * t) * y t) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t => Real.exp (a * t)) (Real.exp (a * t) * a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).exp
    refine (h1.mul (h t)).congr_deriv ?_
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt)
    (fun t => (key t).deriv) t 0
  simp only [mul_zero, Real.exp_zero, one_mul] at hc
  rw [← hc, ← mul_assoc, ← Real.exp_add]
  simp

/-- Pointwise invariants for an arbitrary driving field `h`. This covers the continuum
equation at each point (`h = J * Laplacian v`), directed weights and delayed couplings. -/
theorem spin_pair_invariants {χ η : ℝ} {v s h : ℝ → V3}
    (hv : ∀ t, HasDerivAt v (χ⁻¹ • (s t ⨯₃ v t)) t)
    (hs : ∀ t, HasDerivAt s (v t ⨯₃ h t - (η / χ) • s t) t) (t : ℝ) :
    v t ⬝ᵥ v t = v 0 ⬝ᵥ v 0 ∧ s t ⬝ᵥ v t = Real.exp (-(η / χ) * t) * (s 0 ⬝ᵥ v 0) := by
  constructor
  · have key : ∀ t, HasDerivAt (fun t => v t ⬝ᵥ v t) 0 t := by
      intro t
      refine (hasDerivAt_dot (hv t) (hv t)).congr_deriv ?_
      simp [cross_apply, dotProduct, Fin.sum_univ_three]
      ring
    exact is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt)
      (fun t => (key t).deriv) t 0
  · refine linear_decay (y := fun t => s t ⬝ᵥ v t) (fun t => ?_) t
    refine (hasDerivAt_dot (hs t) (hv t)).congr_deriv ?_
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
    ring

section ISM
variable {N : Type*} [Fintype N]

/-- Exchange field `h_i = J * sum_j W_ij v_j`. -/
def field (J : ℝ) (W : N → N → ℝ) (v : N → V3) (i : N) : V3 := J • ∑ j, W i j • v j

/-- Inertial spin equations on a weighted graph, for all times. -/
structure IsISM (χ η J : ℝ) (W : N → N → ℝ) (v s : N → ℝ → V3) : Prop where
  dv : ∀ i t, HasDerivAt (v i) (χ⁻¹ • (s i t ⨯₃ v i t)) t
  ds : ∀ i t, HasDerivAt (s i)
    (v i t ⨯₃ field J W (fun j => v j t) i - (η / χ) • s i t) t

/-- Energy; the double sum runs over ordered pairs, so each undirected edge counts twice. -/
noncomputable def energy (χ J : ℝ) (W : N → N → ℝ) (v s : N → V3) : ℝ :=
  1 / (2 * χ) * ∑ i, s i ⬝ᵥ s i + J / 2 * ∑ i, ∑ j, W i j * (1 - v i ⬝ᵥ v j)

variable {χ η J : ℝ} {W : N → N → ℝ} {v s : N → ℝ → V3}

/-- Heading norms are constant along every solution. -/
theorem ism_norm_sq_const (h : IsISM χ η J W v s) (i : N) (t : ℝ) :
    v i t ⬝ᵥ v i t = v i 0 ⬝ᵥ v i 0 := by
  have key : ∀ t, HasDerivAt (fun t => v i t ⬝ᵥ v i t) 0 t := by
    intro t
    refine (hasDerivAt_dot (h.dv i t) (h.dv i t)).congr_deriv ?_
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  exact is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt)
    (fun t => (key t).deriv) t 0

/-- `s_i . v_i` decays exactly as `exp (-eta t / chi)`. -/
theorem ism_spin_dot_heading (h : IsISM χ η J W v s) (i : N) (t : ℝ) :
    s i t ⬝ᵥ v i t = Real.exp (-(η / χ) * t) * (s i 0 ⬝ᵥ v i 0) := by
  refine linear_decay (y := fun t => s i t ⬝ᵥ v i t) (fun t => ?_) t
  refine (hasDerivAt_dot (h.ds i t) (h.dv i t)).congr_deriv ?_
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- The constraint `s_i . v_i = 0` is preserved for all times. -/
theorem ism_orthogonality_preserved (h : IsISM χ η J W v s) (i : N)
    (h0 : s i 0 ⬝ᵥ v i 0 = 0) (t : ℝ) : s i t ⬝ᵥ v i t = 0 := by
  rw [ism_spin_dot_heading h i t, h0, mul_zero]

/-- Symmetric weights: the exchange torques sum to zero. -/
theorem exchange_torque_sum_zero (J : ℝ) (hW : ∀ i j, W i j = W j i) (v : N → V3) :
    ∑ i, v i ⨯₃ field J W v i = 0 := by
  have h1 : ∑ i, v i ⨯₃ field J W v i = J • ∑ i, ∑ j, W i j • (v i ⨯₃ v j) := by
    simp only [field, map_smul, map_sum, Finset.smul_sum]
  have h2 : ∑ i, ∑ j, W i j • (v i ⨯₃ v j) = -∑ i, ∑ j, W i j • (v i ⨯₃ v j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hW j i, ← smul_neg, cross_anticomm]
  have h3 : ∑ i, ∑ j, W i j • (v i ⨯₃ v j) = 0 := by
    have := h2
    ext k
    have hk := congrFun h2 k
    simp only [Pi.neg_apply, Pi.zero_apply] at hk ⊢
    linarith
  rw [h1, h3, smul_zero]

/-- Symmetric weights: total spin decays exactly as `exp (-eta t / chi)`. -/
theorem ism_total_spin (h : IsISM χ η J W v s) (hW : ∀ i j, W i j = W j i) (t : ℝ) :
    ∑ i, s i t = Real.exp (-(η / χ) * t) • ∑ i, s i 0 := by
  ext k
  have hd : ∀ t, HasDerivAt (fun t => (∑ i, s i t) k)
      (-(η / χ) * (∑ i, s i t) k) t := by
    intro t
    have h1 : HasDerivAt (fun t => ∑ i, s i t)
        (∑ i, (v i t ⨯₃ field J W (fun j => v j t) i - (η / χ) • s i t)) t :=
      HasDerivAt.fun_sum fun i _ => h.ds i t
    rw [Finset.sum_sub_distrib, exchange_torque_sum_zero J hW, zero_sub,
      ← Finset.smul_sum] at h1
    refine ((hasDerivAt_pi.1 h1) k).congr_deriv ?_
    simp
  simpa using linear_decay hd t

/-- Symmetric weights and no friction: total spin is conserved. -/
theorem ism_total_spin_conserved (h : IsISM χ 0 J W v s) (hW : ∀ i j, W i j = W j i)
    (t : ℝ) : ∑ i, s i t = ∑ i, s i 0 := by
  simpa using ism_total_spin h hW t

/-- Exact dissipation law `dH/dt = -(eta / chi^2) * sum |s_i|^2`. -/
theorem ism_energy_dissipation (hχ : χ ≠ 0) (h : IsISM χ η J W v s)
    (hW : ∀ i j, W i j = W j i) (t : ℝ) :
    HasDerivAt (fun t => energy χ J W (fun i => v i t) (fun i => s i t))
      (-(η / χ ^ 2) * ∑ i, s i t ⬝ᵥ s i t) t := by
  have hK : HasDerivAt (fun t => ∑ i, s i t ⬝ᵥ s i t)
      (∑ i, 2 * (s i t ⬝ᵥ (v i t ⨯₃ field J W (fun j => v j t) i - (η / χ) • s i t))) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    refine (hasDerivAt_dot (h.ds i t) (h.ds i t)).congr_deriv ?_
    rw [dotProduct_comm (_ - _) (s i t)]; ring
  have hE : HasDerivAt (fun t => ∑ i, ∑ j, W i j * (1 - v i t ⬝ᵥ v j t))
      (∑ i, ∑ j, W i j * (-(χ⁻¹ • (s i t ⨯₃ v i t) ⬝ᵥ v j t
        + v i t ⬝ᵥ χ⁻¹ • (s j t ⨯₃ v j t)))) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    refine HasDerivAt.const_mul _ ?_
    simpa using (hasDerivAt_dot (h.dv i t) (h.dv j t)).const_sub 1
  refine ((hK.const_mul (1 / (2 * χ))).add (hE.const_mul (J / 2))).congr_deriv ?_
  have hsw : ∑ i, ∑ j, W i j * (v i t ⬝ᵥ χ⁻¹ • (s j t ⨯₃ v j t))
      = ∑ i, ∑ j, W i j * (χ⁻¹ • (s i t ⨯₃ v i t) ⬝ᵥ v j t) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hW j i, dotProduct_comm]
  have hE' : ∑ i, ∑ j, W i j * (-(χ⁻¹ • (s i t ⨯₃ v i t) ⬝ᵥ v j t
        + v i t ⬝ᵥ χ⁻¹ • (s j t ⨯₃ v j t)))
      = -2 * χ⁻¹ * ∑ i, ∑ j, W i j * ((s i t ⨯₃ v i t) ⬝ᵥ v j t) := by
    have : ∀ i j, W i j * (-(χ⁻¹ • (s i t ⨯₃ v i t) ⬝ᵥ v j t
        + v i t ⬝ᵥ χ⁻¹ • (s j t ⨯₃ v j t))) =
        -(W i j * (χ⁻¹ • (s i t ⨯₃ v i t) ⬝ᵥ v j t))
        - W i j * (v i t ⬝ᵥ χ⁻¹ • (s j t ⨯₃ v j t)) := fun i j => by ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hsw]
    simp only [smul_dotProduct, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hf : ∀ i, s i t ⬝ᵥ (v i t ⨯₃ field J W (fun j => v j t) i - (η / χ) • s i t)
      = J * ∑ j, W i j * ((s i t ⨯₃ v i t) ⬝ᵥ v j t) - η / χ * (s i t ⬝ᵥ s i t) := by
    intro i
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, field, map_smul, map_sum,
      dotProduct_smul, smul_eq_mul, dotProduct_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, dotProduct_smul, smul_eq_mul, triple_product_permutation,
      triple_product_permutation, dotProduct_comm]
  rw [hE']
  simp only [hf]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  ring

/-- The energy never increases when `eta >= 0`. -/
theorem ism_energy_antitone (hχ : χ ≠ 0) (hη : 0 ≤ η) (h : IsISM χ η J W v s)
    (hW : ∀ i j, W i j = W j i) :
    Antitone (fun t => energy χ J W (fun i => v i t) (fun i => s i t)) := by
  refine antitone_of_deriv_nonpos
    (fun t => (ism_energy_dissipation hχ h hW t).differentiableAt) fun t => ?_
  rw [(ism_energy_dissipation hχ h hW t).deriv]
  have : 0 ≤ ∑ i, s i t ⬝ᵥ s i t := Finset.sum_nonneg fun i _ => by
    simp only [dotProduct, Fin.sum_univ_three]; nlinarith [mul_self_nonneg (s i t 0),
      mul_self_nonneg (s i t 1), mul_self_nonneg (s i t 2)]
  have h2 : 0 ≤ η / χ ^ 2 := by positivity
  nlinarith

/-- Total torque vanishes for all unit headings iff the weights are symmetric. -/
theorem spin_conservation_iff_symmetric (hJ : J ≠ 0) :
    (∀ v : N → V3, (∀ i, v i ⬝ᵥ v i = 1) → ∑ i, v i ⨯₃ field J W v i = 0)
      ↔ ∀ i j, W i j = W j i := by
  classical
  constructor
  · intro H i j
    by_cases hij : i = j
    · rw [hij]
    let v : N → V3 := fun a => if a = j then ![0, 1, 0] else if a = i then ![0, 0, 1]
      else ![1, 0, 0]
    have hv : ∀ a, v a ⬝ᵥ v a = 1 := by
      intro a
      by_cases h1 : a = j
      · simp [v, h1]
      · by_cases h2 : a = i
        · simp [v, h2, hij]
        · simp [v, h1, h2]
    have h0 := congrFun (H v hv) 0
    have hexp : (∑ a, v a ⨯₃ field J W v a) 0
        = J * ∑ a, ∑ b, W a b * ((v a ⨯₃ v b) 0) := by
      simp only [field, map_smul, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
    rw [hexp] at h0
    have hent : ∀ a b, W a b * ((v a ⨯₃ v b) 0)
        = (if a = j then (if b = i then W a b else 0) else 0)
          - (if a = i then (if b = j then W a b else 0) else 0) := by
      intro a b
      have hji : ¬ j = i := fun h => hij h.symm
      by_cases h1 : a = j <;> by_cases h2 : a = i <;> by_cases h3 : b = j <;>
        by_cases h4 : b = i <;> simp_all [v, cross_apply]
    simp only [hent, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at h0
    have := (mul_eq_zero.1 h0).resolve_left hJ
    linarith
  · intro hW v _
    exact exchange_torque_sum_zero J hW v

end ISM

/-! ## Pillar 1b. Poisson structure, friction, and the no-rotation obstruction -/

/-! se(3) -/
/-- Lie bracket of se(3) on pairs (a, b), a dual to the spin, b dual to the heading. -/
def se3Bracket (x y : V3 × V3) : V3 × V3 :=
  (x.1 ⨯₃ y.1, x.1 ⨯₃ y.2 - y.1 ⨯₃ x.2)

/-- The bracket is skew. -/
theorem se3Bracket_skew (x y : V3 × V3) : se3Bracket x y = -se3Bracket y x := by
  ext k <;> fin_cases k <;> simp [se3Bracket, cross_apply] <;> ring

/-- The bracket satisfies the Jacobi identity. -/
theorem se3Bracket_jacobi (x y z : V3 × V3) :
    se3Bracket x (se3Bracket y z) + se3Bracket y (se3Bracket z x)
      + se3Bracket z (se3Bracket x y) = 0 := by
  ext k <;> fin_cases k <;> simp [se3Bracket, cross_apply] <;> ring

/-- Lie-Poisson bracket at the state (s, v) of two observables with gradients
`(Fs, Fv)` and `(Gs, Gv)`. -/
def lpBracket (s v : V3) (F G : V3 × V3) : ℝ :=
  s ⬝ᵥ (se3Bracket F G).1 + v ⬝ᵥ (se3Bracket F G).2

/-- Hamiltonian vector field of an observable with gradient `(Hs, Hv)`. -/
def hamField (s v : V3) (H : V3 × V3) : V3 × V3 :=
  (H.1 ⨯₃ s + H.2 ⨯₃ v, H.1 ⨯₃ v)

/-- `{F, H}` is the derivative of `F` along the Hamiltonian field of `H`. -/
theorem hamField_generates_bracket (s v : V3) (F H : V3 × V3) :
    lpBracket s v F H = F.1 ⬝ᵥ (hamField s v H).1 + F.2 ⬝ᵥ (hamField s v H).2 := by
  simp [lpBracket, hamField, se3Bracket, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- The Lie-Poisson bracket is skew. -/
theorem lpBracket_skew (s v : V3) (F G : V3 × V3) :
    lpBracket s v F G = -lpBracket s v G F := by
  simp [lpBracket, se3Bracket, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- The reversible part does no work. -/
theorem reversible_power_zero (s v : V3) (H : V3 × V3) : lpBracket s v H H = 0 := by
  simp [lpBracket, se3Bracket, dotProduct]

/-- `|v|^2` (gradient `(0, 2v)`) and `s.v` (gradient `(v, s)`) are Casimirs. -/
theorem casimir_heading_norm (s v : V3) (F : V3 × V3) :
    lpBracket s v F (0, (2 : ℝ) • v) = 0 := by
  simp [lpBracket, se3Bracket, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- `s . v` is a Casimir: it commutes with every observable. -/
theorem casimir_spin_dot_heading (s v : V3) (F : V3 × V3) :
    lpBracket s v F (v, s) = 0 := by
  simp [lpBracket, se3Bracket, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- With `H = |s|^2/(2 chi) - v.h` the field is the undamped spin equation. -/
theorem hamField_is_ism (χ : ℝ) (s v h : V3) :
    hamField s v (χ⁻¹ • s, -h) = (v ⨯₃ h, χ⁻¹ • (s ⨯₃ v)) := by
  ext k <;> fin_cases k <;> simp [hamField, cross_apply] <;> ring

/-! Friction with bath energy -/
/-- Friction operator on covectors `(a, e)` of the fibre `(s, bath energy)`. -/
noncomputable def friction (η T χ : ℝ) (s : V3) (x : V3 × ℝ) : V3 × ℝ :=
  ((η * T) • (x.1 - (x.2 / χ) • s), -(η * T / χ) * (s ⬝ᵥ (x.1 - (x.2 / χ) • s)))

/-- The friction operator is symmetric. -/
theorem friction_symm (η T χ : ℝ) (s : V3) (x y : V3 × ℝ) :
    y.1 ⬝ᵥ (friction η T χ s x).1 + y.2 * (friction η T χ s x).2
      = x.1 ⬝ᵥ (friction η T χ s y).1 + x.2 * (friction η T χ s y).2 := by
  simp [friction, dotProduct, Fin.sum_univ_three]
  ring

/-- The friction quadratic form is a single square. -/
theorem friction_quadratic (η T χ : ℝ) (s : V3) (x : V3 × ℝ) :
    x.1 ⬝ᵥ (friction η T χ s x).1 + x.2 * (friction η T χ s x).2
      = η * T * ((x.1 - (x.2 / χ) • s) ⬝ᵥ (x.1 - (x.2 / χ) • s)) := by
  simp [friction, dotProduct, Fin.sum_univ_three]
  ring

/-- The friction operator is positive semidefinite. -/
theorem friction_psd {η T : ℝ} (hη : 0 ≤ η) (hT : 0 ≤ T) (χ : ℝ) (s : V3) (x : V3 × ℝ) :
    0 ≤ x.1 ⬝ᵥ (friction η T χ s x).1 + x.2 * (friction η T χ s x).2 := by
  rw [friction_quadratic]
  refine mul_nonneg (mul_nonneg hη hT) ?_
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg ((x.1 - (x.2 / χ) • s) 0),
    mul_self_nonneg ((x.1 - (x.2 / χ) • s) 1), mul_self_nonneg ((x.1 - (x.2 / χ) • s) 2)]

/-- Degeneracy: friction annihilates the gradient `(s/chi, 1)` of total energy. -/
theorem friction_energy_degenerate (η T χ : ℝ) (s : V3) :
    friction η T χ s (χ⁻¹ • s, 1) = 0 := by
  ext k
  · fin_cases k <;> simp [friction]
  · simp [friction]

/-- Friction applied to the entropy gradient `(0, 1/T)`. -/
theorem friction_entropy_drive (η χ : ℝ) {T : ℝ} (hT : T ≠ 0) (s : V3) :
    friction η T χ s (0, 1 / T) = (-(η / χ) • s, η / χ ^ 2 * (s ⬝ᵥ s)) := by
  ext k
  · fin_cases k <;> simp [friction] <;> field_simp
  · simp [friction, dotProduct, Fin.sum_univ_three]; field_simp; ring

/-- Without the bath coordinate the energy degeneracy fails away from rest. -/
theorem bare_friction_degenerate_iff {η χ : ℝ} (hη : η ≠ 0) (hχ : χ ≠ 0) (s : V3) :
    η • (χ⁻¹ • s) = 0 ↔ s = 0 := by
  simp [hη, hχ]

/-! No rotation from friction alone -/
section NoRot
variable {n : Type*} [Fintype n]

/-- A semidefinite times a symmetric matrix has no rotating plane. -/
theorem gradient_flow_no_rotation {M H : Matrix n n ℝ} (hM : M.PosSemidef)
    (hH : H.IsSymm) {w : ℝ} (hw : 0 < w) {x : n → ℝ}
    (hx : (M * H) *ᵥ ((M * H) *ᵥ x) = -w • x) : x = 0 := by
  classical
  set z := H *ᵥ x with hz
  set y := M *ᵥ z with hy
  set u := H *ᵥ y with hu
  have hMu : M *ᵥ u = -w • x := by
    rw [hu, hy, hz]; simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hx
  have sym : ∀ {A : Matrix n n ℝ}, A.IsSymm → ∀ p q : n → ℝ,
      p ⬝ᵥ (A *ᵥ q) = q ⬝ᵥ (A *ᵥ p) := by
    intro A hA p q
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
  have e1 : u ⬝ᵥ (M *ᵥ u) = -w * (z ⬝ᵥ (M *ᵥ z)) := by
    rw [hMu, dotProduct_smul, smul_eq_mul, hu, dotProduct_comm, sym hH x y, ← hz,
      dotProduct_comm, ← hy]
  have p1 : 0 ≤ u ⬝ᵥ (M *ᵥ u) := by simpa using hM.dotProduct_mulVec_nonneg u
  have p2 : 0 ≤ z ⬝ᵥ (M *ᵥ z) := by simpa using hM.dotProduct_mulVec_nonneg z
  have e2 : u ⬝ᵥ (M *ᵥ u) = 0 := by nlinarith
  have e3 : M *ᵥ u = 0 := (hM.dotProduct_mulVec_zero_iff (x := u)).1 (by simpa using e2)
  rw [e3] at hMu
  have := smul_eq_zero.1 hMu.symm
  exact this.resolve_left (by linarith)

/-- If `v x b = -M H v` for all `v` with `M >= 0`, `H` symmetric, then `b = 0`. -/
theorem no_magnetic_law_from_friction {M H : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.PosSemidef)
    (hH : H.IsSymm) {b : V3} (h : ∀ v : V3, v ⨯₃ b = -((M * H) *ᵥ v)) : b = 0 := by
  have hb : ∀ x : V3, b ⬝ᵥ x = 0 → 0 < b ⬝ᵥ b → x = 0 := by
    intro x hx hpos
    refine gradient_flow_no_rotation hM hH hpos (x := x) ?_
    have h1 : (M * H) *ᵥ x = -(x ⨯₃ b) := by rw [h x, neg_neg]
    rw [h1, Matrix.mulVec_neg]
    have h2 : (M * H) *ᵥ (x ⨯₃ b) = -((x ⨯₃ b) ⨯₃ b) := by rw [h (x ⨯₃ b), neg_neg]
    rw [h2, neg_neg]
    simp only [dotProduct, Fin.sum_univ_three] at hx
    ext k
    fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three]
    · linear_combination (b 0) * hx
    · linear_combination (b 1) * hx
    · linear_combination (b 2) * hx
  by_contra hne
  have hpos : 0 < b ⬝ᵥ b := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    simp only [Pi.zero_apply] at hi
    simp only [dotProduct]
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
      ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
  have k0 := hb ![0, b 2, -b 1] (by simp [dotProduct, Fin.sum_univ_three]; ring) hpos
  have k1 := hb ![b 2, 0, -b 0] (by simp [dotProduct, Fin.sum_univ_three]; ring) hpos
  have a1 := congrFun k0 1; have a2 := congrFun k0 2; have a3 := congrFun k1 2
  simp at a1 a2 a3
  exact hne (by ext k; fin_cases k <;> simp [a1, a2, a3])

/-- The oscillator generator is not a gradient flow for any admissible friction. -/
theorem oscillator_not_gradient {K : ℝ} (hK : 0 < K) {M H : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.PosSemidef) (hH : H.IsSymm) : !![0, 1; -K, 0] ≠ -(M * H) := by
  intro h
  have hMH : M * H = !![0, -1; K, 0] := by
    rw [← neg_neg (M * H), ← h]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have := gradient_flow_no_rotation hM hH hK (x := ![1, 0]) (by
    rw [hMH]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  simpa using congrFun this 0
end NoRot

/-! Planar reduction -/
theorem heading_deriv {θ : ℝ → ℝ} {ω t : ℝ} (h : HasDerivAt θ ω t) :
    HasDerivAt (fun t => (![Real.cos (θ t), Real.sin (θ t), 0] : V3))
      (![0, 0, ω] ⨯₃ ![Real.cos (θ t), Real.sin (θ t), 0]) t := by
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · simpa [cross_apply, mul_comm] using h.cos
  · simpa [cross_apply, mul_comm] using h.sin
  · simpa [cross_apply] using hasDerivAt_const t (0 : ℝ)

/-- Continuum torque in the plane: the quadratic gradient term drops out exactly. -/
theorem planar_torque_exact {θ θx : ℝ → ℝ} {θxx x : ℝ} (h1 : ∀ x, HasDerivAt θ (θx x) x)
    (h2 : HasDerivAt θx θxx x) :
    ∃ v' v'' : ℝ → V3,
      (∀ x, HasDerivAt (fun x => (![Real.cos (θ x), Real.sin (θ x), 0] : V3)) (v' x) x) ∧
      HasDerivAt v' (v'' x) x ∧
      (![Real.cos (θ x), Real.sin (θ x), 0] : V3) ⨯₃ v'' x = ![0, 0, θxx] := by
  refine ⟨fun x => ![-Real.sin (θ x) * θx x, Real.cos (θ x) * θx x, 0],
    fun y => ![-(Real.cos (θ y) * θx y) * θx y + -Real.sin (θ y) * θxx,
      -(Real.sin (θ y)) * θx y * θx y + Real.cos (θ y) * θxx, 0], ?_, ?_, ?_⟩
  · intro x
    rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa using (h1 x).cos
    · simpa using (h1 x).sin
    · simpa using hasDerivAt_const x (0 : ℝ)
  · rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa using ((h1 x).sin.neg).fun_mul h2
    · simpa using ((h1 x).cos).fun_mul h2
    · simpa using hasDerivAt_const x (0 : ℝ)
  · ext k
    fin_cases k <;> simp [cross_apply]
    linear_combination θxx * Real.sin_sq_add_cos_sq (θ x)

/-! Rational Poisson step -/
/-- Cayley rotation of `v` about the axis `a`. -/
noncomputable def cayley (a v : V3) : V3 :=
  v + (2 / (1 + a ⬝ᵥ a)) • (a ⨯₃ v + a ⨯₃ (a ⨯₃ v))

/-- The Cayley denominator is positive. -/
theorem cayley_den_pos (a : V3) : 0 < 1 + a ⬝ᵥ a := by
  simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [mul_self_nonneg (a 0), mul_self_nonneg (a 1), mul_self_nonneg (a 2)]

/-- The Cayley step preserves the heading norm exactly. -/
theorem cayley_norm_sq (a v : V3) : cayley a v ⬝ᵥ cayley a v = v ⬝ᵥ v := by
  have h := (cayley_den_pos a).ne'
  simp only [cayley]
  set c := 2 / (1 + a ⬝ᵥ a) with hc
  have hc' : c * (1 + (a 0 * a 0 + a 1 * a 1 + a 2 * a 2)) = 2 := by
    rw [hc]
    simp only [dotProduct, Fin.sum_univ_three] at h ⊢
    field_simp
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  linear_combination (c * ((a 1 * v 2 - a 2 * v 1) ^ 2 + (a 2 * v 0 - a 0 * v 2) ^ 2
    + (a 0 * v 1 - a 1 * v 0) ^ 2)) * hc'

/-- The Cayley step preserves the component along its axis exactly. -/
theorem cayley_axis_dot (a v : V3) : a ⬝ᵥ cayley a v = a ⬝ᵥ v := by
  simp [cayley, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-- Headings confined to a plane: the graph system is exactly the second-order phase
oscillator network `chi th'' + eta th' = J sum W sin(th_j - th_i)`. -/
theorem planar_graph_reduction {N : Type*} [Fintype N] {χ η J : ℝ} {W : N → N → ℝ}
    (hχ : χ ≠ 0) {θ ω : N → ℝ → ℝ} (h1 : ∀ i t, HasDerivAt (θ i) (ω i t) t)
    (h2 : ∀ i t, HasDerivAt (ω i)
      ((J * ∑ j, W i j * Real.sin (θ j t - θ i t) - η * ω i t) / χ) t) :
    IsISM χ η J W (fun i t => ![Real.cos (θ i t), Real.sin (θ i t), 0])
      (fun i t => ![0, 0, χ * ω i t]) := by
  refine ⟨fun i t => ?_, fun i t => ?_⟩
  · refine (heading_deriv (h1 i t)).congr_deriv ?_
    ext k; fin_cases k <;> simp [cross_apply] <;> field_simp
  · rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa [cross_apply, field] using hasDerivAt_const t (0 : ℝ)
    · simpa [cross_apply, field] using hasDerivAt_const t (0 : ℝ)
    · refine ((h2 i t).const_mul χ).congr_deriv ?_
      have hA : ∑ j, W i j * Real.sin (θ j t - θ i t)
          = Real.cos (θ i t) * ∑ j, W i j * Real.sin (θ j t)
            - Real.sin (θ i t) * ∑ j, W i j * Real.cos (θ j t) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.sin_sub]; ring
      rw [hA]
      simp [cross_apply, field]
      field_simp
      simp only [Finset.mul_sum, mul_assoc]

/-- Continuum energy balance with exchange flux `Q = -J v_x . v_t`. The two mixed
derivatives are supplied as one function. -/
theorem continuum_energy_balance {χ η J : ℝ} (hχ : χ ≠ 0) {v s vx vt : ℝ → ℝ → V3}
    {vxx vxt : V3} {x t : ℝ}
    (hvt' : ∀ x, vt x t = χ⁻¹ • (s x t ⨯₃ v x t))
    (hs : HasDerivAt (fun t => s x t) (v x t ⨯₃ (J • vxx) - (η / χ) • s x t) t)
    (hxx : HasDerivAt (fun x => vx x t) vxx x)
    (hxt : HasDerivAt (fun t => vx x t) vxt t)
    (htx : HasDerivAt (fun x => vt x t) vxt x) :
    ∃ ht Qx : ℝ,
      HasDerivAt (fun t => 1 / (2 * χ) * (s x t ⬝ᵥ s x t) + J / 2 * (vx x t ⬝ᵥ vx x t)) ht t ∧
      HasDerivAt (fun x => -J * (vx x t ⬝ᵥ vt x t)) Qx x ∧
      ht + Qx = -(η / χ ^ 2) * (s x t ⬝ᵥ s x t) := by
  refine ⟨_, _, ((hasDerivAt_dot hs hs).const_mul _).add ((hasDerivAt_dot hxt hxt).const_mul _),
    (hasDerivAt_dot hxx htx).const_mul _, ?_⟩
  rw [hvt' x]
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  field_simp
  ring

/-! ## Pillar 1c. Mode spectra, crossover, and time stepping -/

/-- Every complex number has a square root (explicit polar form). -/
theorem exists_complex_sqrt (D : ℂ) : ∃ w : ℂ, w ^ 2 = D := by
  refine ⟨(√‖D‖ : ℝ) * Complex.exp ((D.arg / 2 : ℝ) * Complex.I), ?_⟩
  rw [mul_pow, ← Complex.exp_nat_mul]
  have h1 : ((√‖D‖ : ℝ) : ℂ) ^ 2 = (‖D‖ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (norm_nonneg D)
  have h2 : ((2 : ℕ) : ℂ) * (((D.arg / 2 : ℝ) : ℂ) * Complex.I) = D.arg * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.norm_mul_exp_arg_mul_I]

/-! Telegrapher modes -/
theorem dispersion_iff {χ : ℝ} (hχ : χ ≠ 0) (η J lam : ℝ) (ω : ℂ) :
    (χ : ℂ) * (-Complex.I * ω) ^ 2 + η * (-Complex.I * ω) + J * lam = 0
      ↔ (ω + Complex.I * (η / (2 * χ))) ^ 2 = J / χ * lam - (η / (2 * χ)) ^ 2 := by
  have hc : (χ : ℂ) ≠ 0 := by exact_mod_cast hχ
  have key : (ω + Complex.I * (η / (2 * χ))) ^ 2 - (J / χ * lam - (η / (2 * χ)) ^ 2)
      = -(1 / χ) * ((χ : ℂ) * (-Complex.I * ω) ^ 2 + η * (-Complex.I * ω) + J * lam) := by
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  constructor
  · intro h
    rw [h, mul_zero] at key
    exact sub_eq_zero.1 key
  · intro h
    rw [h, sub_self] at key
    have := (mul_eq_zero.1 key.symm).resolve_left (by simp [hc])
    exact this

/-- Real-coefficient quadratic, complex root, split into real and imaginary parts. -/
theorem quad_root_parts {a b c : ℝ} {z : ℂ} (h : (a : ℂ) * z ^ 2 + b * z + c = 0) :
    a * (z.re ^ 2 - z.im ^ 2) + b * z.re + c = 0 ∧ z.im * (2 * a * z.re + b) = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [pow_two] at h1 h2
  constructor <;> nlinarith

/-- Above the critical eigenvalue: common decay rate `eta/(2 chi)` and real frequency. -/
theorem underdamped_root {χ η J lam : ℝ} (hχ : 0 < χ) (hJ : 0 < J)
    (hl : η ^ 2 / (4 * J * χ) < lam) {z : ℂ}
    (h : (χ : ℂ) * z ^ 2 + η * z + ((J * lam : ℝ) : ℂ) = 0) :
    z.re = -(η / (2 * χ)) ∧ z.im ^ 2 = J / χ * lam - (η / (2 * χ)) ^ 2 := by
  obtain ⟨h1, h2⟩ := quad_root_parts h
  rw [div_lt_iff₀ (by positivity)] at hl
  have him : z.im ≠ 0 := by
    intro h0
    rw [h0] at h1
    nlinarith [sq_nonneg (2 * χ * z.re + η)]
  have hre := (mul_eq_zero.1 h2).resolve_left him
  have hre' : z.re = -(η / (2 * χ)) := by field_simp; linarith
  refine ⟨hre', ?_⟩
  rw [hre'] at h1
  field_simp at h1 ⊢
  linarith

/-- Below the critical eigenvalue every root is real: no oscillation. -/
theorem overdamped_root {χ η J lam : ℝ} (hχ : 0 < χ) (hJ : 0 < J)
    (hl : lam < η ^ 2 / (4 * J * χ)) {z : ℂ}
    (h : (χ : ℂ) * z ^ 2 + η * z + ((J * lam : ℝ) : ℂ) = 0) : z.im = 0 := by
  obtain ⟨h1, h2⟩ := quad_root_parts h
  rw [lt_div_iff₀ (by positivity)] at hl
  by_contra him
  have hre := (mul_eq_zero.1 h2).resolve_left him
  have hpos : 0 < z.im ^ 2 := by positivity
  have hb : η = -(2 * χ * z.re) := by linarith
  subst hb
  nlinarith [mul_pos hχ hpos, mul_pos (mul_pos hχ hχ) hpos]

/-- Slow overdamped rate lies between `J lam / eta` and `2 J lam / eta`. -/
theorem slow_rate_bounds {χ η J lam : ℝ} (hχ : 0 < χ) (hη : 0 < η) (hJ : 0 < J)
    (hl0 : 0 < lam) (hl : 4 * χ * J * lam ≤ η ^ 2) :
    J * lam / η ≤ (η - √(η ^ 2 - 4 * χ * J * lam)) / (2 * χ) ∧
      (η - √(η ^ 2 - 4 * χ * J * lam)) / (2 * χ) ≤ 2 * (J * lam / η) := by
  set r := √(η ^ 2 - 4 * χ * J * lam) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = η ^ 2 - 4 * χ * J * lam := Real.sq_sqrt (by linarith)
  have hrη : r ≤ η := by
    have : 0 < χ * J * lam := by positivity
    nlinarith
  have hid : (η - r) / (2 * χ) = 2 * J * lam / (η + r) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; nlinarith
  rw [hid]
  constructor
  · rw [div_le_div_iff₀ hη (by positivity)]
    have : 0 < J * lam := by positivity
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have h3 : 0 < J * lam / η := by positivity
    have h4 : J * lam / η * η = J * lam := by field_simp
    nlinarith [mul_nonneg h3.le hr0]

/-- Lowest mode of a segment with free ends: `lam = (pi/L)^2`. -/
theorem critical_diameter {χ η J L : ℝ} (hχ : 0 < χ) (hη : 0 < η) (hJ : 0 < J) (hL : 0 < L) :
    η ^ 2 / (4 * J * χ) < (Real.pi / L) ^ 2 ↔ L < 2 * Real.pi * √(J * χ) / η := by
  have hs : 0 < √(J * χ) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(J * χ) ^ 2 = J * χ := Real.sq_sqrt (by positivity)
  have hπ := Real.pi_pos
  have e : η ^ 2 / (4 * J * χ) = (η / (2 * √(J * χ))) ^ 2 := by
    rw [div_pow, mul_pow, hs2]; ring_nf
  rw [e, sq_lt_sq₀ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) hL,
    lt_div_iff₀ hη]
  constructor <;> intro h <;> nlinarith

/-- Ballistic time `L / c` beats diffusive time `eta L^2 / J` iff `L > sqrt (J chi) / eta`. -/
theorem transit_crossover {χ η J L : ℝ} (hχ : 0 < χ) (hη : 0 < η) (hJ : 0 < J) (hL : 0 < L) :
    L / √(J / χ) < η / J * L ^ 2 ↔ √(J * χ) / η < L := by
  have hs : 0 < √(J / χ) := Real.sqrt_pos.2 (by positivity)
  have e : √(J * χ) = J / √(J / χ) := by
    rw [eq_div_iff hs.ne', ← Real.sqrt_mul (by positivity)]
    rw [show J * χ * (J / χ) = J ^ 2 by field_simp, Real.sqrt_sq hJ.le]
  rw [e, div_lt_iff₀ hs, div_lt_iff₀ hη, div_lt_iff₀ hs, div_mul_eq_mul_div,
    div_mul_eq_mul_div, lt_div_iff₀ hJ]
  constructor <;> intro h
  · have : L * J < L * (η * L * √(J / χ)) := by nlinarith
    have := lt_of_mul_lt_mul_left this hL.le
    nlinarith
  · have := mul_lt_mul_of_pos_left h hL
    nlinarith

/-! Jury criterion and leapfrog -/
theorem jury_lt {p q : ℝ} :
    (∀ z : ℂ, z ^ 2 - p * z + q = 0 → ‖z‖ < 1) ↔ |p| < 1 + q ∧ q < 1 := by
  have ns : ∀ z : ℂ, ‖z‖ < 1 ↔ z.re ^ 2 + z.im ^ 2 < 1 := by
    intro z
    rw [← Complex.normSq_add_mul_I, Complex.re_add_im, Complex.normSq_eq_norm_sq]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  constructor
  · intro H
    by_cases hd : 0 ≤ p ^ 2 - 4 * q
    · set r := √(p ^ 2 - 4 * q) with hr
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hr2 : r ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hd
      have h1 := H (((p + r) / 2 : ℝ) : ℂ) (by
        norm_cast; nlinarith)
      have h2 := H (((p - r) / 2 : ℝ) : ℂ) (by
        norm_cast; nlinarith)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1 h2
      constructor
      · rw [abs_lt]; constructor <;> nlinarith
      · nlinarith
    · push Not at hd
      set r := √(4 * q - p ^ 2) with hr
      have hr2 : r ^ 2 = 4 * q - p ^ 2 := Real.sq_sqrt (by linarith)
      have h1 := H ⟨p / 2, r / 2⟩ (by
        apply Complex.ext <;> simp [pow_two] <;> nlinarith)
      rw [ns] at h1
      simp only at h1
      have hq : q < 1 := by nlinarith
      refine ⟨?_, hq⟩
      have : p ^ 2 < (1 + q) ^ 2 := by nlinarith [sq_nonneg (1 - q)]
      exact abs_lt_of_sq_lt_sq this (by nlinarith [sq_nonneg p])
  · rintro ⟨h1, h2⟩ z hz
    rw [abs_lt] at h1
    have hz' : ((1 : ℝ) : ℂ) * z ^ 2 + ((-p : ℝ) : ℂ) * z + (q : ℂ) = 0 := by
      push_cast; linear_combination hz
    obtain ⟨e1, e2⟩ := quad_root_parts hz'
    rw [ns]
    rcases mul_eq_zero.1 e2 with h0 | h0
    · rw [h0] at e1 ⊢
      have hx : z.re < 1 := by
        by_contra hc; push Not at hc
        nlinarith
      have hx' : -1 < z.re := by
        by_contra hc; push Not at hc
        nlinarith
      nlinarith
    · have : p = 2 * z.re := by linarith
      subst this
      nlinarith

/-- Damped centred leapfrog. `a = eta dt / (2 chi)`, `x = dt^2 (J/chi) lam`. -/
theorem leapfrog_damped_iff {a x : ℝ} (ha : 0 < a) :
    (∀ z : ℂ, (1 + a : ℂ) * z ^ 2 - (2 - x) * z + (1 - a) = 0 → ‖z‖ < 1)
      ↔ 0 < x ∧ x < 4 := by
  have h1 : 0 < 1 + a := by linarith
  have hc : (1 + a : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have e : (∀ z : ℂ, (1 + a : ℂ) * z ^ 2 - (2 - x) * z + (1 - a) = 0 → ‖z‖ < 1) ↔
      (∀ z : ℂ, z ^ 2 - (((2 - x) / (1 + a) : ℝ) : ℂ) * z + (((1 - a) / (1 + a) : ℝ) : ℂ) = 0
        → ‖z‖ < 1) := by
    refine forall_congr' fun z => imp_congr_left ?_
    push_cast
    constructor <;> intro h
    · have : (1 + a : ℂ) * (z ^ 2 - (2 - x) / (1 + a) * z + (1 - a) / (1 + a)) = 0 := by
        field_simp; linear_combination h
      exact (mul_eq_zero.1 this).resolve_left hc
    · have : (1 + a : ℂ) * (z ^ 2 - (2 - x) / (1 + a) * z + (1 - a) / (1 + a)) = 0 := by
        rw [h, mul_zero]
      field_simp at this; linear_combination this
  rw [e, jury_lt, abs_lt]
  have e1 : 1 + (1 - a) / (1 + a) = 2 / (1 + a) := by field_simp; ring
  rw [e1, div_lt_div_iff_of_pos_right h1, ← neg_div, div_lt_div_iff_of_pos_right h1,
    div_lt_one h1]
  constructor
  · rintro ⟨⟨h2, h3⟩, _⟩; constructor <;> linarith
  · rintro ⟨h2, h3⟩; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- Undamped leapfrog: every root has modulus one iff `0 <= x <= 4`. -/
theorem leapfrog_unimodular_iff {x : ℝ} :
    (∀ z : ℂ, z ^ 2 - (2 - x) * z + 1 = 0 → ‖z‖ = 1) ↔ 0 ≤ x ∧ x ≤ 4 := by
  constructor
  · intro H
    by_contra hx
    have hd : 0 < (2 - x) ^ 2 - 4 := by
      rw [not_and_or] at hx
      rcases hx with h | h <;> push Not at h <;> nlinarith
    set r := √((2 - x) ^ 2 - 4) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hd
    have hr2 : r ^ 2 = (2 - x) ^ 2 - 4 := Real.sq_sqrt hd.le
    have h1 := H (((2 - x + r) / 2 : ℝ) : ℂ) (by
      push_cast
      have : (r : ℂ) ^ 2 = (2 - x) ^ 2 - 4 := by exact_mod_cast hr2
      linear_combination this / 4)
    have h2 := H (((2 - x - r) / 2 : ℝ) : ℂ) (by
      push_cast
      have : (r : ℂ) ^ 2 = (2 - x) ^ 2 - 4 := by exact_mod_cast hr2
      linear_combination this / 4)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_eq one_pos.le] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> nlinarith
  · rintro ⟨h0, h4⟩ z hz
    have hz' : ((1 : ℝ) : ℂ) * z ^ 2 + ((-(2 - x) : ℝ) : ℂ) * z + ((1 : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination hz
    obtain ⟨e1, e2⟩ := quad_root_parts hz'
    have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
      rcases mul_eq_zero.1 e2 with h | h
      · rw [h] at e1 ⊢
        have hsq : (z.re - (2 - x) / 2) ^ 2 = ((2 - x) ^ 2 - 4) / 4 := by nlinarith
        have : (z.re - (2 - x) / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (z.re - (2 - x) / 2)]
        have hz1 : z.re = (2 - x) / 2 := by
          have := pow_eq_zero_iff (two_ne_zero) |>.1 this
          linarith
        nlinarith
      · nlinarith
    have : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 this

/-- Resonance at both ends of the undamped interval: linear growth. -/
theorem leapfrog_endpoint_growth :
    (∀ n : ℕ, ((n : ℝ) + 2) * (-1) ^ (n + 2) - (2 - 4) * ((n + 1) * (-1) ^ (n + 1))
        + n * (-1) ^ n = 0) ∧
      ∀ B : ℝ, ∃ n : ℕ, B < |(n : ℝ) * (-1) ^ n| := by
  constructor
  · intro n; ring
  · intro B
    obtain ⟨n, hn⟩ := exists_nat_gt B
    refine ⟨n, ?_⟩
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    exact lt_of_lt_of_le hn (le_abs_self _)

/-- One-sided (explicit) friction: `b = eta dt / chi`. -/
theorem explicit_friction_iff {b x : ℝ} :
    (∀ z : ℂ, z ^ 2 - ((2 - b - x : ℝ) : ℂ) * z + ((1 - b : ℝ) : ℂ) = 0 → ‖z‖ < 1)
      ↔ 0 < b ∧ 0 < x ∧ x < 4 - 2 * b := by
  rw [jury_lt, abs_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- Mode reduction on a finite graph. -/
theorem leapfrog_mode {n : Type*} [Fintype n] (L : Matrix n n ℂ) {u : n → ℂ} (hu : u ≠ 0)
    {lam : ℂ} (hL : L.mulVec u = lam • u) (a c : ℂ) {z : ℂ} :
    (∀ k : ℕ, (1 + a) • (z ^ (k + 2) • u) - (2 : ℂ) • (z ^ (k + 1) • u)
        + (1 - a) • (z ^ k • u) + c • L.mulVec (z ^ (k + 1) • u) = 0)
      ↔ (1 + a) * z ^ 2 - (2 - c * lam) * z + (1 - a) = 0 := by
  have key : ∀ k : ℕ, (1 + a) • (z ^ (k + 2) • u) - (2 : ℂ) • (z ^ (k + 1) • u)
        + (1 - a) • (z ^ k • u) + c • L.mulVec (z ^ (k + 1) • u)
      = (z ^ k * ((1 + a) * z ^ 2 - (2 - c * lam) * z + (1 - a))) • u := by
    intro k
    rw [Matrix.mulVec_smul, hL]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro h
    have h0 := h 0
    rw [key, smul_eq_zero] at h0
    simpa using h0.resolve_right hu
  · intro h k
    rw [key, h, mul_zero, zero_smul]

/-- Directed couplings: a complex Laplacian eigenvalue `p + i q`. -/
theorem complex_mode_stable_iff {b p q : ℝ} (hb : 0 < b) :
    (∀ z : ℂ, z ^ 2 + b * z + (⟨p, q⟩ : ℂ) = 0 → z.re < 0) ↔ q ^ 2 < b ^ 2 * p := by
  constructor
  · intro H
    obtain ⟨w, hw⟩ := exists_complex_sqrt ((b : ℂ) ^ 2 / 4 - ⟨p, q⟩)
    have h1 := H (-(b / 2) + w) (by linear_combination hw)
    have h2 := H (-(b / 2) - w) (by linear_combination hw)
    have r1 := congrArg Complex.re hw
    have r2 := congrArg Complex.im hw
    have c1 : ((b : ℂ) ^ 2 / 4).re = b ^ 2 / 4 := by norm_cast
    have c2 : ((b : ℂ) ^ 2 / 4).im = 0 := by
      rw [show ((b : ℂ) ^ 2 / 4) = ((b ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
    have c3 : ((b : ℂ) / 2).re = b / 2 := by
      rw [show ((b : ℂ) / 2) = ((b / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [Complex.sub_re, c1] at r1
    rw [Complex.sub_im, c2] at r2
    simp only [pow_two, Complex.mul_re, Complex.mul_im] at r1 r2
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, c3] at h1 h2
    have hu : 0 < b ^ 2 - 4 * w.re ^ 2 := by nlinarith
    have hp : p = b ^ 2 / 4 - w.re ^ 2 + w.im ^ 2 := by nlinarith
    have hq : q = -(2 * w.re * w.im) := by linarith
    have hv : 0 < b ^ 2 / 4 + w.im ^ 2 := by positivity
    have := mul_pos hu hv
    rw [hp, hq]; nlinarith
  · intro h z hz
    have r1 := congrArg Complex.re hz
    have r2 := congrArg Complex.im hz
    simp [pow_two] at r1 r2
    by_contra hx
    push Not at hx
    have hp : p = z.im ^ 2 - z.re ^ 2 - b * z.re := by nlinarith
    have hq : q = -(z.im * (2 * z.re + b)) := by nlinarith
    rw [hp, hq] at h
    have h1 : 0 ≤ z.im ^ 2 * (4 * z.re ^ 2 + 4 * z.re * b) := by positivity
    have h2 : 0 ≤ b ^ 2 * (z.re ^ 2 + b * z.re) := by positivity
    nlinarith

/-- Undamped inertia on a directed graph: any non-real eigenvalue grows. -/
theorem complex_mode_undamped_unstable {p q : ℝ} (hq : q ≠ 0) :
    ∃ z : ℂ, z ^ 2 + (⟨p, q⟩ : ℂ) = 0 ∧ 0 < z.re := by
  obtain ⟨w, hw⟩ := exists_complex_sqrt (-⟨p, q⟩)
  have hr := congrArg Complex.im hw
  simp [pow_two] at hr
  have h0 : w.re ≠ 0 := by
    intro h; rw [h] at hr; exact hq (by linarith)
  rcases lt_or_gt_of_ne h0 with h | h
  · exact ⟨-w, by linear_combination hw, by simpa using h⟩
  · exact ⟨w, by linear_combination hw, h⟩

/-- Exponential modes of `chi x'' + eta x' + J L x = 0` on a graph. -/
theorem telegrapher_mode {n : Type*} [Fintype n] (L : Matrix n n ℂ) {u : n → ℂ} (hu : u ≠ 0)
    {lam : ℂ} (hL : L.mulVec u = lam • u) (χ η J z : ℂ) :
    χ • (z ^ 2 • u) + η • (z • u) + J • L.mulVec u = 0 ↔ χ * z ^ 2 + η * z + J * lam = 0 := by
  have e : χ • (z ^ 2 • u) + η • (z • u) + J • L.mulVec u
      = (χ * z ^ 2 + η * z + J * lam) • u := by
    rw [hL]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, smul_eq_zero, or_iff_left hu]

/-- No friction makes a mode relax faster than `sqrt (J lam / chi)`. -/
theorem relaxation_rate_bound {χ η K : ℝ} (hχ : 0 < χ) (hK : 0 < K) :
    ∃ z : ℂ, (χ : ℂ) * z ^ 2 + η * z + K = 0 ∧ -√(K / χ) ≤ z.re := by
  have hc : (χ : ℂ) ≠ 0 := by exact_mod_cast hχ.ne'
  obtain ⟨w, hw⟩ := exists_complex_sqrt (((η / (2 * χ)) ^ 2 - K / χ : ℝ) : ℂ)
  have hw' : w ^ 2 = (η / (2 * χ)) ^ 2 - K / χ := by rw [hw]; push_cast; ring
  set b : ℂ := ((η / (2 * χ) : ℝ) : ℂ) with hb
  have hb' : b = η / (2 * χ) := by rw [hb]; push_cast; ring
  have r1 : (χ : ℂ) * (-b + w) ^ 2 + η * (-b + w) + K = 0 := by
    have : (χ : ℂ) * (-b + w) ^ 2 + η * (-b + w) + K
        = χ * (w ^ 2 - ((η / (2 * χ)) ^ 2 - K / χ)) := by rw [hb']; field_simp; ring
    rw [this, hw', sub_self, mul_zero]
  have r2 : (χ : ℂ) * (-b - w) ^ 2 + η * (-b - w) + K = 0 := by
    have : (χ : ℂ) * (-b - w) ^ 2 + η * (-b - w) + K
        = χ * (w ^ 2 - ((η / (2 * χ)) ^ 2 - K / χ)) := by rw [hb']; field_simp; ring
    rw [this, hw', sub_self, mul_zero]
  by_contra hcon
  push Not at hcon
  have h1 := hcon _ r1
  have h2 := hcon _ r2
  set m := √(K / χ) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hm2 : m ^ 2 = K / χ := Real.sq_sqrt (by positivity)
  have hprod : (-b + w) * (-b - w) = ((m ^ 2 : ℝ) : ℂ) := by
    rw [hm2]
    have : (-b + w) * (-b - w) = b ^ 2 - w ^ 2 := by ring
    rw [this, hw', hb']; push_cast; ring
  have hn := congrArg norm hprod
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
  have a1 : m < ‖-b + w‖ := by
    have := Complex.abs_re_le_norm (-b + w)
    have := neg_abs_le (-b + w).re
    linarith
  have a2 : m < ‖-b - w‖ := by
    have := Complex.abs_re_le_norm (-b - w)
    have := neg_abs_le (-b - w).re
    linarith
  nlinarith [mul_lt_mul'' a1 a2 hm0.le hm0.le]

/-- Critical damping of the lowest mode is optimal for the whole network: with
`eta = 2 sqrt (chi K1)` every mode `K >= K1` relaxes at rate at least `sqrt (K1 / chi)`. -/
theorem optimal_damping_attained {χ K1 K : ℝ} (hχ : 0 < χ) (hK1 : 0 < K1) (hK : K1 ≤ K) {z : ℂ}
    (h : (χ : ℂ) * z ^ 2 + ((2 * √(χ * K1) : ℝ) : ℂ) * z + (K : ℂ) = 0) :
    z.re = -√(K1 / χ) := by
  obtain ⟨h1, h2⟩ := quad_root_parts h
  set r := √(χ * K1) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = χ * K1 := Real.sq_sqrt (by positivity)
  have hs : √(K1 / χ) = r / χ := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp; linarith
  have key : χ * z.re + r = 0 := by
    rcases mul_eq_zero.1 h2 with h0 | h0
    · rw [h0] at h1
      have : (χ * z.re + r) ^ 2 = χ * (K1 - K) := by nlinarith
      have h3 : (χ * z.re + r) ^ 2 ≤ 0 := by rw [this]; nlinarith
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
    · linarith
  rw [hs]; field_simp; linarith

/-- Light cone of a local update: after `n` steps the value at `i` depends only on data
within `n` hops, so no local rule beats the graph diameter. -/
theorem local_update_cone {ι S : Type*} (R : ι → ι → Prop) (F : (ι → S) → ι → S)
    (hF : ∀ x y i, x i = y i → (∀ j, R i j → x j = y j) → F x i = F y i)
    (B : ℕ → ι → ι → Prop) (hB0 : ∀ i, B 0 i i)
    (hBmono : ∀ n i j, B n i j → B (n + 1) i j)
    (hBstep : ∀ n i j l, R i j → B n j l → B (n + 1) i l) (n : ℕ) :
    ∀ x y i, (∀ j, B n i j → x j = y j) → F^[n] x i = F^[n] y i := by
  induction n with
  | zero => intro x y i h; exact h i (hB0 i)
  | succ n ih =>
    intro x y i h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine hF _ _ i (ih x y i fun j hj => h j (hBmono n i j hj)) fun j hij => ?_
    exact ih x y j fun l hl => h l (hBstep n i j l hij hl)

/-- The hypotheses `IsISM` are inhabited by a genuine motion: a collective turn whose rate
decays as `exp (-eta t / chi)`. -/
theorem collective_turn {N : Type*} [Fintype N] {χ η J a : ℝ} (hχ : χ ≠ 0) (hη : η ≠ 0)
    (W : N → N → ℝ) :
    IsISM χ η J W
      (fun _ t => ![Real.cos (-(χ / η) * a * Real.exp (-(η / χ) * t)),
        Real.sin (-(χ / η) * a * Real.exp (-(η / χ) * t)), 0])
      (fun _ t => ![0, 0, χ * (a * Real.exp (-(η / χ) * t))]) := by
  have he : ∀ t, HasDerivAt (fun t => Real.exp (-(η / χ) * t))
      (Real.exp (-(η / χ) * t) * -(η / χ)) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (-(η / χ))).exp
  refine planar_graph_reduction (θ := fun _ t => -(χ / η) * a * Real.exp (-(η / χ) * t))
    (ω := fun _ t => a * Real.exp (-(η / χ) * t)) hχ (fun _ t => ?_) (fun _ t => ?_)
  · refine ((he t).const_mul (-(χ / η) * a)).congr_deriv ?_
    field_simp
  · refine ((he t).const_mul a).congr_deriv ?_
    simp; field_simp

/-! ## Pillar 1d. Finite delay -/
section Delay
open Complex (I)

/-- Characteristic function of `chi x'' + eta x' + K x(t - tau) = 0`, `K = J lam`. -/
noncomputable def delayChar (χ η K τ : ℝ) (z : ℂ) : ℂ :=
  χ * z ^ 2 + η * z + K * Complex.exp (-(τ * z))

/-- Crossing frequency. -/
noncomputable def omegaC (χ η K : ℝ) : ℝ :=
  √((√(η ^ 4 + 4 * χ ^ 2 * K ^ 2) - η ^ 2) / (2 * χ ^ 2))

/-- Critical delay. -/
noncomputable def tauCrit (χ η K : ℝ) : ℝ :=
  Real.arctan (η / (χ * omegaC χ η K)) / omegaC χ η K

variable {χ η K τ : ℝ}

/-- Defining equation of the crossing frequency. -/
theorem omegaC_spec (hχ : 0 < χ) (hK : 0 < K) :
    0 < omegaC χ η K ∧
      χ ^ 2 * omegaC χ η K ^ 4 + η ^ 2 * omegaC χ η K ^ 2 = K ^ 2 := by
  set r := √(η ^ 4 + 4 * χ ^ 2 * K ^ 2) with hr
  have hr2 : r ^ 2 = η ^ 4 + 4 * χ ^ 2 * K ^ 2 := Real.sq_sqrt (by positivity)
  have hlt : η ^ 2 < r := by
    rw [hr]; apply Real.lt_sqrt_of_sq_lt
    have : 0 < χ ^ 2 * K ^ 2 := by positivity
    nlinarith
  have hpos : 0 < (r - η ^ 2) / (2 * χ ^ 2) := div_pos (by linarith) (by positivity)
  have h2 : omegaC χ η K ^ 2 = (r - η ^ 2) / (2 * χ ^ 2) := Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.2 hpos, ?_⟩
  have h4 : omegaC χ η K ^ 4 = ((r - η ^ 2) / (2 * χ ^ 2)) ^ 2 := by rw [← h2]; ring
  rw [h4, h2]
  field_simp
  nlinarith

/-- Real and imaginary parts. -/
theorem delayChar_parts {x y : ℝ} (h : delayChar χ η K τ ⟨x, y⟩ = 0) :
    χ * (x ^ 2 - y ^ 2) + η * x + K * Real.exp (-(τ * x)) * Real.cos (τ * y) = 0 ∧
      2 * χ * x * y + η * y = K * Real.exp (-(τ * x)) * Real.sin (τ * y) := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [delayChar, pow_two, Complex.exp_re, Complex.exp_im] at h1 h2
  constructor <;> nlinarith

/-- Converse of `delayChar_parts`. -/
theorem delayChar_of_parts {x y : ℝ}
    (h1 : χ * (x ^ 2 - y ^ 2) + η * x + K * Real.exp (-(τ * x)) * Real.cos (τ * y) = 0)
    (h2 : 2 * χ * x * y + η * y = K * Real.exp (-(τ * x)) * Real.sin (τ * y)) :
    delayChar χ η K τ ⟨x, y⟩ = 0 := by
  apply Complex.ext <;> simp [delayChar, pow_two, Complex.exp_re, Complex.exp_im] <;> nlinarith

/-- The critical delay is nonnegative. -/
theorem tauCrit_nonneg (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K) : 0 ≤ tauCrit χ η K := by
  have hw := (omegaC_spec (η := η) hχ hK).1
  exact div_nonneg (Real.arctan_nonneg.2 (by positivity)) hw.le

/-- Without friction the critical delay is zero. -/
theorem tauCrit_undamped : tauCrit χ 0 K = 0 := by simp [tauCrit]

/-- At the critical delay a conjugate pair sits on the imaginary axis. -/
theorem delay_crossing (hχ : 0 < χ) (hK : 0 < K) :
    delayChar χ η K (tauCrit χ η K) ⟨0, omegaC χ η K⟩ = 0 := by
  obtain ⟨hw, h4⟩ := omegaC_spec (η := η) hχ hK
  set w := omegaC χ η K with hwdef
  have hτ : tauCrit χ η K * w = Real.arctan (η / (χ * w)) := by
    rw [tauCrit, ← hwdef]; field_simp
  have hroot : √(1 + (η / (χ * w)) ^ 2) = K / (χ * w ^ 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp; nlinarith
  refine delayChar_of_parts ?_ ?_
  · rw [hτ, Real.cos_arctan, hroot]; simp; field_simp; ring
  · rw [hτ, Real.sin_arctan, hroot]; simp; field_simp

/-- A root in the closed right half-plane oscillates no faster than `omegaC`. -/
theorem delay_root_im_le (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K) (hτ0 : 0 ≤ τ) {x y : ℝ}
    (hx : 0 ≤ x) (h : delayChar χ η K τ ⟨x, y⟩ = 0) : y ≤ omegaC χ η K := by
  obtain ⟨hw, h4⟩ := omegaC_spec (η := η) hχ hK
  set w := omegaC χ η K with hwdef
  obtain ⟨e1, e2⟩ := delayChar_parts h
  set E := K * Real.exp (-(τ * x)) with hE
  have hE0 : 0 < E := by positivity
  have hE1 : E ≤ K := by
    have : Real.exp (-(τ * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith
  have hmod : (x ^ 2 + y ^ 2) * ((χ * x + η) ^ 2 + (χ * y) ^ 2) = E ^ 2 := by
    have c1 : E * Real.cos (τ * y) = -(χ * (x ^ 2 - y ^ 2) + η * x) := by linarith
    have c2 : E * Real.sin (τ * y) = 2 * χ * x * y + η * y := e2.symm
    calc _ = (E * Real.cos (τ * y)) ^ 2 + (E * Real.sin (τ * y)) ^ 2 := by rw [c1, c2]; ring
      _ = E ^ 2 * (Real.sin (τ * y) ^ 2 + Real.cos (τ * y) ^ 2) := by ring
      _ = E ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  by_contra hc
  push Not at hc
  have h1 : w ^ 2 < y ^ 2 := pow_lt_pow_left₀ hc hw.le two_ne_zero
  have hχx : 0 ≤ χ * x := mul_nonneg hχ.le hx
  have h2 : y ^ 2 * (η ^ 2 + (χ * y) ^ 2)
      ≤ (x ^ 2 + y ^ 2) * ((χ * x + η) ^ 2 + (χ * y) ^ 2) := by
    have a1 : y ^ 2 ≤ x ^ 2 + y ^ 2 := by linarith [sq_nonneg x]
    have a2 : η ^ 2 ≤ (χ * x + η) ^ 2 := pow_le_pow_left₀ hη (by linarith) 2
    exact mul_le_mul a1 (by linarith) (by positivity) (by positivity)
  have h3 : E ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hE0.le hE1 2
  have h6 : (χ * w) ^ 2 < (χ * y) ^ 2 :=
    pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hc hχ) (by positivity) two_ne_zero
  have h5 : w ^ 2 * (η ^ 2 + (χ * w) ^ 2) < y ^ 2 * (η ^ 2 + (χ * y) ^ 2) :=
    mul_lt_mul h1 (by linarith) (by positivity) (by positivity)
  have h7 : w ^ 2 * (η ^ 2 + (χ * w) ^ 2) = K ^ 2 := by rw [← h4]; ring
  linarith

/-- Below the critical delay the closed first quadrant contains no root. -/
theorem delay_quadrant_free (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K) (hτ0 : 0 ≤ τ)
    (hτ : τ < tauCrit χ η K) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    delayChar χ η K τ ⟨x, y⟩ ≠ 0 := by
  intro h
  have hyw := delay_root_im_le hχ hη hK hτ0 hx h
  obtain ⟨hw, -⟩ := omegaC_spec (η := η) hχ hK
  have hτw : tauCrit χ η K * omegaC χ η K
      = Real.arctan (η / (χ * omegaC χ η K)) := by rw [tauCrit]; field_simp
  set w := omegaC χ η K with hwdef
  obtain ⟨e1, e2⟩ := delayChar_parts h
  set E := K * Real.exp (-(τ * x)) with hE
  have hE0 : 0 < E := by positivity
  have hηx : 0 ≤ η * x := mul_nonneg hη hx
  have hχx : 0 ≤ χ * x ^ 2 := by positivity
  rcases hy.eq_or_lt with h0 | hy
  · rw [← h0] at e1
    simp only [mul_zero, Real.cos_zero, mul_one] at e1
    linarith
  have hlt : τ * y < Real.arctan (η / (χ * w)) := by
    rw [← hτw]
    calc τ * y ≤ τ * w := mul_le_mul_of_nonneg_left hyw hτ0
      _ < tauCrit χ η K * w := mul_lt_mul_of_pos_right hτ hw
  have hge : 0 ≤ τ * y := by positivity
  have hhalf : τ * y < Real.pi / 2 := hlt.trans (Real.arctan_lt_pi_div_two _)
  have hcos : 0 < Real.cos (τ * y) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf⟩
  have htan : Real.tan (τ * y) < η / (χ * w) := by
    have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos])
      (Real.arctan_lt_pi_div_two _) hlt
    rwa [Real.tan_arctan] at this
  rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcos (by positivity)] at htan
  have h7 : E * Real.sin (τ * y) * (χ * w) < η * (E * Real.cos (τ * y)) := by
    have := mul_lt_mul_of_pos_left htan hE0
    calc _ = E * (Real.sin (τ * y) * (χ * w)) := by ring
      _ < E * (η * Real.cos (τ * y)) := this
      _ = _ := by ring
  have h8 : E * Real.cos (τ * y) ≤ χ * y ^ 2 := by linarith
  have h9 : η * y ≤ E * Real.sin (τ * y) := by
    rw [← e2]
    have : 0 ≤ 2 * χ * x * y := by positivity
    linarith
  have h10 : η * y * (χ * w) ≤ E * Real.sin (τ * y) * (χ * w) :=
    mul_le_mul_of_nonneg_right h9 (by positivity)
  have h11 : η * (E * Real.cos (τ * y)) ≤ η * (χ * y ^ 2) := mul_le_mul_of_nonneg_left h8 hη
  have h12 : η * (χ * y ^ 2) ≤ η * y * (χ * w) := by
    have h13 : η * χ * y * y ≤ η * χ * y * w := mul_le_mul_of_nonneg_left hyw (by positivity)
    calc _ = η * χ * y * y := by ring
      _ ≤ η * χ * y * w := h13
      _ = _ := by ring
  linarith

/-- Below the critical delay every root is in the open left half-plane. -/
theorem delay_stable_below (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K) (hτ0 : 0 ≤ τ)
    (hτ : τ < tauCrit χ η K) {z : ℂ} (hz : delayChar χ η K τ z = 0) : z.re < 0 := by
  by_contra hx
  push Not at hx
  rcases le_total 0 z.im with hy | hy
  · exact delay_quadrant_free hχ hη hK hτ0 hτ hx hy (by simpa using hz)
  · refine delay_quadrant_free hχ hη hK hτ0 hτ hx (y := -z.im) (by linarith) ?_
    obtain ⟨e1, e2⟩ := delayChar_parts (x := z.re) (y := z.im) (by simpa using hz)
    refine delayChar_of_parts ?_ ?_
    · rw [mul_neg, Real.cos_neg]; linarith [e1]
    · rw [mul_neg τ, Real.sin_neg]; linarith [e2]

/-- Above the critical delay there is a root in the open right half-plane. -/
theorem delay_unstable_above (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K)
    (hτ : tauCrit χ η K < τ) : ∃ z : ℂ, delayChar χ η K τ z = 0 ∧ 0 < z.re := by
  obtain ⟨hw, h4⟩ := omegaC_spec (η := η) hχ hK
  have hτ0 : 0 < τ := (tauCrit_nonneg hχ hη hK).trans_lt hτ
  set w := omegaC χ η K with hwdef
  have hτw : tauCrit χ η K * w = Real.arctan (η / (χ * w)) := by
    rw [tauCrit, ← hwdef]; field_simp
  -- squared modulus `u` of the candidate root with real part `x`
  let B : ℝ → ℝ := fun x => 2 * χ * η * x + η ^ 2
  let S : ℝ → ℝ := fun x => √(B x ^ 2 + 4 * χ ^ 2 * (K * Real.exp (-(τ * x))) ^ 2)
  let u : ℝ → ℝ := fun x => (S x - B x) / (2 * χ ^ 2)
  have hS2 : ∀ x, S x ^ 2 = B x ^ 2 + 4 * χ ^ 2 * (K * Real.exp (-(τ * x))) ^ 2 :=
    fun x => Real.sq_sqrt (by positivity)
  have hu : ∀ x, u x * (χ ^ 2 * u x + B x) = (K * Real.exp (-(τ * x))) ^ 2 := by
    intro x
    have := hS2 x
    simp only [u]; field_simp; nlinarith
  have hupos : ∀ x, 0 < u x := by
    intro x
    refine div_pos ?_ (by positivity)
    have h1 : 0 < 4 * χ ^ 2 * (K * Real.exp (-(τ * x))) ^ 2 := by positivity
    have h2 : 0 ≤ S x := Real.sqrt_nonneg _
    by_contra hc
    push Not at hc
    nlinarith [hS2 x]
  have hucont : Continuous u := by
    simp only [u, S, B]; fun_prop
  have hu0 : u 0 = w ^ 2 := by
    have e1 := hu 0
    simp only [B, mul_zero, zero_add, neg_zero, Real.exp_zero, mul_one] at e1
    have hp := hupos 0
    by_contra hne
    have : (u 0 - w ^ 2) * (χ ^ 2 * (u 0 + w ^ 2) + η ^ 2) = 0 := by linear_combination e1 - h4
    rcases mul_eq_zero.1 this with h | h
    · exact hne (by linarith)
    · have : 0 < χ ^ 2 * (u 0 + w ^ 2) + η ^ 2 := by positivity
      linarith
  -- a zero `X > 0` of `u x - x^2`
  obtain ⟨X, hX0, hX⟩ : ∃ X, 0 < X ∧ u X = X ^ 2 := by
    have hc : ContinuousOn (fun x => u x - x ^ 2) (Set.Icc 0 (K / χ + 1)) :=
      (hucont.sub (by fun_prop)).continuousOn
    have hb : (0 : ℝ) ≤ K / χ + 1 := by positivity
    have hend : u (K / χ + 1) - (K / χ + 1) ^ 2 ≤ 0 := by
      set x := K / χ + 1 with hx
      have hx0 : 0 ≤ x := hb
      have h1 := hu x
      have hB : 0 ≤ B x := by simp only [B]; positivity
      have hexp : Real.exp (-(τ * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h2 : (K * Real.exp (-(τ * x))) ^ 2 ≤ K ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      have h3 : (χ * u x) ^ 2 ≤ K ^ 2 := by nlinarith [mul_nonneg (hupos x).le hB]
      have h4' : χ * u x ≤ K := (sq_le_sq₀ (mul_pos hχ (hupos x)).le hK.le).1 h3
      have h5 : u x ≤ K / χ := by rw [le_div_iff₀ hχ]; linarith
      have h6 : x ≤ x ^ 2 := by nlinarith [div_pos hK hχ]
      linarith
    obtain ⟨X, hXm, hX⟩ := intermediate_value_Icc' hb hc
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hend, by simpa using (hupos 0).le⟩)
    have hX' : u X = X ^ 2 := by simpa [sub_eq_zero] using hX
    refine ⟨X, lt_of_le_of_ne hXm.1 fun h => ?_, hX'⟩
    rw [← h] at hX'
    simp at hX'
    exact (hupos 0).ne' hX'
  -- before `X` the imaginary part is real
  have hge : ∀ x ∈ Set.Icc 0 X, x ^ 2 ≤ u x := by
    rintro x ⟨hx0, hxX⟩
    by_contra hc
    push Not at hc
    have h1 : u x < u X := by rw [hX]; exact hc.trans_le (pow_le_pow_left₀ hx0 hxX 2)
    have hB : B x ≤ B X := by
      simp only [B]
      have : 2 * χ * η * x ≤ 2 * χ * η * X := mul_le_mul_of_nonneg_left hxX (by positivity)
      linarith
    have hB0 : 0 ≤ B x := by simp only [B]; positivity
    have h2 : u x * (χ ^ 2 * u x + B x) < u X * (χ ^ 2 * u X + B X) := by
      have hχ2 : 0 < χ ^ 2 := by positivity
      have h3 : χ ^ 2 * u x + B x < χ ^ 2 * u X + B X := by nlinarith
      exact mul_lt_mul h1 h3.le (by have := hupos x; positivity) (hupos X).le
    rw [hu, hu] at h2
    have h3 : K * Real.exp (-(τ * X)) ≤ K * Real.exp (-(τ * x)) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      exact Real.exp_le_exp.2 (by nlinarith)
    have := pow_le_pow_left₀ (by positivity) h3 2
    linarith
  let y : ℝ → ℝ := fun x => √(u x - x ^ 2)
  have hycont : Continuous y := by
    simp only [y]; exact Real.continuous_sqrt.comp (hucont.sub (by fun_prop))
  have hy2 : ∀ x ∈ Set.Icc 0 X, x ^ 2 + y x ^ 2 = u x := by
    intro x hx
    have := Real.sq_sqrt (sub_nonneg.2 (hge x hx))
    simp only [y]; linarith
  have hy0 : y 0 = w := by
    simp only [y, hu0]; simp [Real.sqrt_sq hw.le]
  have hyX : y X = 0 := by simp only [y, hX]; simp
  let s : ℝ → ℂ := fun x => (x : ℂ) + (y x : ℂ) * I
  let r : ℝ → ℂ := fun x => ((χ * x + η : ℝ) : ℂ) + ((χ * y x : ℝ) : ℂ) * I
  have hscont : Continuous s := by simp only [s]; fun_prop
  have hrcont : Continuous r := by simp only [r]; fun_prop
  have hsre : ∀ x, (s x).re = x := fun x => by simp [s]
  have hsim : ∀ x, (s x).im = y x := fun x => by simp [s]
  have hrre : ∀ x, (r x).re = χ * x + η := fun x => by simp [r]
  have hrim : ∀ x, (r x).im = χ * y x := fun x => by simp [r]
  let Ψ : ℝ → ℝ := fun x => τ * y x + (s x).arg + (r x).arg
  have hΨc : ContinuousOn Ψ (Set.Icc 0 X) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hslit : s x ∈ Complex.slitPlane ∧ r x ∈ Complex.slitPlane := by
      rcases hx.1.eq_or_lt with h | h
      · constructor <;> right
        · rw [hsim, ← h, hy0]; exact hw.ne'
        · rw [hrim, ← h, hy0]; positivity
      · constructor <;> left
        · rw [hsre]; exact h
        · rw [hrre]; positivity
    exact ((continuousAt_const.mul hycont.continuousAt).add
      ((Complex.continuousAt_arg hslit.1).comp hscont.continuousAt)).add
      ((Complex.continuousAt_arg hslit.2).comp hrcont.continuousAt)
  have hΨX : Ψ X = 0 := by
    have e1 : s X = ((X : ℝ) : ℂ) := by simp [s, hyX]
    have e2 : r X = ((χ * X + η : ℝ) : ℂ) := by simp only [r, hyX]; simp
    simp only [Ψ]
    rw [e1, e2, hyX, Complex.arg_ofReal_of_nonneg hX0.le,
      Complex.arg_ofReal_of_nonneg (by positivity)]
    simp
  have hΨ0 : Real.pi < Ψ 0 := by
    have e1 : (s 0).arg = Real.pi / 2 := by
      have : s 0 = (w : ℂ) * (Real.cos (Real.pi / 2) + Real.sin (Real.pi / 2) * I) := by
        simp [s, hy0]
      rw [this]
      have := Complex.arg_mul_cos_add_sin_mul_I hw (θ := Real.pi / 2)
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      push_cast at this ⊢
      exact this
    set φ := Real.arctan (η / (χ * w)) with hφ
    have hφ0 : 0 ≤ φ := Real.arctan_nonneg.2 (by positivity)
    have hφ1 : φ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have e2 : (r 0).arg = Real.pi / 2 - φ := by
      have hR : 0 < χ * w * √(1 + (η / (χ * w)) ^ 2) := by positivity
      have hc : (r 0) = ((χ * w * √(1 + (η / (χ * w)) ^ 2) : ℝ) : ℂ)
          * (Complex.cos ((Real.pi / 2 - φ : ℝ) : ℂ)
            + Complex.sin ((Real.pi / 2 - φ : ℝ) : ℂ) * I) := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub,
          Real.sin_pi_div_two_sub, hφ, Real.sin_arctan, Real.cos_arctan]
        have hne : √(1 + (η / (χ * w)) ^ 2) ≠ 0 := by positivity
        have a1 : χ * w * √(1 + (η / (χ * w)) ^ 2)
            * (η / (χ * w) / √(1 + (η / (χ * w)) ^ 2)) = η := by field_simp
        have a2 : χ * w * √(1 + (η / (χ * w)) ^ 2)
            * (1 / √(1 + (η / (χ * w)) ^ 2)) = χ * w := by field_simp
        rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, a1, a2]
        simp only [r, hy0, mul_zero, zero_add]
      rw [hc]
      exact Complex.arg_mul_cos_add_sin_mul_I hR
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have : tauCrit χ η K * w < τ * w := mul_lt_mul_of_pos_right hτ hw
    simp only [Ψ]
    rw [e1, e2, hy0]
    linarith
  obtain ⟨x, hx, hΨx⟩ := intermediate_value_Icc' hX0.le hΨc
    (show Real.pi ∈ Set.Icc _ _ from ⟨by rw [hΨX]; exact Real.pi_pos.le, hΨ0.le⟩)
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun h => by
    rw [← h] at hΨx; exact hΨ0.ne' hΨx
  refine ⟨s x, ?_, by rw [hsre]; exact hx0⟩
  have hnorm : ‖s x‖ * ‖r x‖ = K * Real.exp (-(τ * x)) := by
    have n1 : ‖s x‖ ^ 2 = u x := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsre, hsim, ← hy2 x hx]; ring
    have n2 : ‖r x‖ ^ 2 = χ ^ 2 * u x + B x := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hrre, hrim, ← hy2 x hx]
      simp only [B]; ring
    have : (‖s x‖ * ‖r x‖) ^ 2 = (K * Real.exp (-(τ * x))) ^ 2 := by
      rw [mul_pow, n1, n2, hu]
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 this
  have hprod : s x * r x
      = ((K * Real.exp (-(τ * x)) : ℝ) : ℂ) * -Complex.exp (-((τ * y x : ℝ) : ℂ) * I) := by
    have harg : (((s x).arg : ℝ) : ℂ) * I + (((r x).arg : ℝ) : ℂ) * I
        = (Real.pi : ℂ) * I + -((τ * y x : ℝ) : ℂ) * I := by
      have : (s x).arg + (r x).arg = Real.pi - τ * y x := by
        have := hΨx; simp only [Ψ] at this; linarith
      rw [← add_mul, ← Complex.ofReal_add, this]; push_cast; ring
    calc s x * r x = (‖s x‖ * Complex.exp ((s x).arg * I))
            * (‖r x‖ * Complex.exp ((r x).arg * I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
      _ = ((‖s x‖ * ‖r x‖ : ℝ) : ℂ)
            * Complex.exp ((s x).arg * I + (r x).arg * I) := by
          rw [Complex.exp_add]; push_cast; ring
      _ = _ := by rw [hnorm, harg, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hchar : delayChar χ η K τ (s x)
      = s x * r x + ((K * Real.exp (-(τ * x)) : ℝ) : ℂ)
        * Complex.exp (-((τ * y x : ℝ) : ℂ) * I) := by
    have hr' : r x = χ * s x + η := by simp only [r, s]; push_cast; ring
    have he : Complex.exp (-(τ * s x))
        = ((Real.exp (-(τ * x)) : ℝ) : ℂ) * Complex.exp (-((τ * y x : ℝ) : ℂ) * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; simp only [s]; push_cast; ring
    rw [delayChar, he, hr']; push_cast; ring
  rw [hchar, hprod]; ring

/-- Exact stability threshold in the delay, boundary included. -/
theorem delay_threshold (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K) (hτ0 : 0 ≤ τ) :
    (∀ z, delayChar χ η K τ z = 0 → z.re < 0) ↔ τ < tauCrit χ η K := by
  constructor
  · intro H
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with h | h
    · have h1 := H _ (h ▸ delay_crossing (η := η) hχ hK)
      exact lt_irrefl _ h1
    · obtain ⟨z, hz, hp⟩ := delay_unstable_above hχ hη hK h
      exact absurd (H z hz) (not_lt.2 hp.le)
  · intro h z hz
    exact delay_stable_below hχ hη hK hτ0 h hz

/-- Zero friction: every positive delay destabilises every positive mode. -/
theorem undamped_delay_unstable (hχ : 0 < χ) (hK : 0 < K) (hτ : 0 < τ) :
    ∃ z : ℂ, delayChar χ 0 K τ z = 0 ∧ 0 < z.re :=
  delay_unstable_above hχ le_rfl hK (by rwa [tauCrit_undamped])

/-- The crossing frequency increases with the eigenvalue. -/
theorem omegaC_mono {K' : ℝ} (hχ : 0 < χ) (hK : 0 < K) (hKK : K ≤ K') :
    omegaC χ η K ≤ omegaC χ η K' := by
  unfold omegaC
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sub_le_sub_right
  apply Real.sqrt_le_sqrt
  have : K ^ 2 ≤ K' ^ 2 := pow_le_pow_left₀ hK.le hKK 2
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * χ ^ 2 by positivity)
  linarith

/-- The critical delay decreases with the eigenvalue, so the largest one decides. -/
theorem tauCrit_antitone {K' : ℝ} (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K) (hKK : K ≤ K') :
    tauCrit χ η K' ≤ tauCrit χ η K := by
  have h1 := (omegaC_spec (η := η) hχ hK).1
  have h2 := omegaC_mono (η := η) hχ hK hKK
  unfold tauCrit
  refine div_le_div₀ (Real.arctan_nonneg.2 (by positivity)) ?_ h1 h2
  apply Real.arctan_mono
  exact div_le_div_of_nonneg_left hη (by positivity) (mul_le_mul_of_nonneg_left h2 hχ.le)

/-- Simple sufficient rule: `K tau <= eta` is always inside the stable region. -/
theorem tauCrit_lower_bound (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K) :
    η / K ≤ tauCrit χ η K := by
  obtain ⟨hw, h4⟩ := omegaC_spec (η := η) hχ hK
  set w := omegaC χ η K with hwdef
  have hφ0 : 0 ≤ Real.arctan (η / (χ * w)) := Real.arctan_nonneg.2 (by positivity)
  have hroot : √(1 + (η / (χ * w)) ^ 2) = K / (χ * w ^ 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp; nlinarith
  have hs : Real.sin (Real.arctan (η / (χ * w))) = η * w / K := by
    rw [Real.sin_arctan, hroot]; field_simp
  have h := Real.sin_le hφ0
  rw [hs] at h
  rw [tauCrit, ← hwdef, le_div_iff₀ hw]
  calc η / K * w = η * w / K := by ring
    _ ≤ _ := h

/-- Whole-network version: all modes `0 < K <= Kmax` are stable below the threshold of
the largest one. -/
theorem network_delay_stable {Kmax : ℝ} (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K)
    (hKK : K ≤ Kmax) (hτ0 : 0 ≤ τ) (hτ : τ < tauCrit χ η Kmax) {z : ℂ}
    (hz : delayChar χ η K τ z = 0) : z.re < 0 :=
  delay_stable_below hχ hη hK hτ0 (hτ.trans_le (tauCrit_antitone hχ hη hK hKK)) hz
end Delay

/-! ## Pillar 2. Damped-wave kernels and the loxodromic subgroup -/
section Kernels
open scoped ComplexOrder

/-- Off the closed negative axis there is exactly one decaying square root. -/
theorem decaying_root_exists_unique {D : ℂ} (hD : 0 < D.re ∨ D.im ≠ 0) :
    ∃! g : ℂ, g ^ 2 = D ∧ 0 < g.re := by
  obtain ⟨w, hw⟩ := exists_complex_sqrt D
  have hr : w.re ≠ 0 := by
    intro h0
    have r1 := congrArg Complex.re hw
    have r2 := congrArg Complex.im hw
    simp [pow_two, h0] at r1 r2
    rcases hD with h | h
    · nlinarith [mul_self_nonneg w.im]
    · exact h r2.symm
  have huniq : ∀ g g' : ℂ, g ^ 2 = D → g' ^ 2 = D → 0 < g.re → 0 < g'.re → g = g' := by
    intro g g' h h' hp hp'
    have : (g - g') * (g + g') = 0 := by linear_combination h - h'
    rcases mul_eq_zero.1 this with h1 | h1
    · exact sub_eq_zero.1 h1
    · have := congrArg Complex.re h1
      simp at this; linarith
  rcases lt_or_gt_of_ne hr with h | h
  · exact ⟨-w, ⟨by rw [neg_sq, hw], by simpa using h⟩,
      fun g hg => huniq _ _ hg.1 (by rw [neg_sq, hw]) hg.2 (by simpa using h)⟩
  · exact ⟨w, ⟨hw, h⟩, fun g hg => huniq _ _ hg.1 hw hg.2 h⟩

/-- Equality of complex numbers written in real and imaginary parts. -/
theorem re_im_ext {a b c d : ℝ} (h : (a : ℂ) + b * Complex.I = c + d * Complex.I) :
    a = c ∧ b = d := by
  have r1 := congrArg Complex.re h
  have r2 := congrArg Complex.im h
  simp at r1 r2
  exact ⟨r1, r2⟩

/-- `gamma = kappa - i k` solves the telegrapher symbol iff these two real equations hold. -/
theorem telegrapher_symbol_iff {χ η J ω κ k : ℝ} (hJ : J ≠ 0) :
    ((κ : ℂ) - Complex.I * k) ^ 2 = (-(χ * ω ^ 2) - Complex.I * (η * ω)) / J
      ↔ κ ^ 2 - k ^ 2 = -(χ * ω ^ 2 / J) ∧ 2 * κ * k = η * ω / J := by
  have hJ' : (J : ℂ) ≠ 0 := by exact_mod_cast hJ
  have e1 : ((κ : ℂ) - Complex.I * k) ^ 2
      = ((κ ^ 2 - k ^ 2 : ℝ) : ℂ) + ((-(2 * κ * k) : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination ((k : ℂ) ^ 2) * Complex.I_sq
  have e2 : (-(χ * ω ^ 2 : ℂ) - Complex.I * (η * ω)) / J
      = ((-(χ * ω ^ 2 / J) : ℝ) : ℂ) + ((-(η * ω / J) : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp; ring
  rw [e1, e2]
  constructor
  · intro h
    obtain ⟨r1, r2⟩ := re_im_ext h
    exact ⟨r1, by linarith⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

/-- Spatial attenuation never exceeds the square root of the critical eigenvalue. -/
theorem attenuation_bound {χ η J ω κ k : ℝ} (hχ : 0 < χ) (hJ : 0 < J) (hω : ω ≠ 0)
    (hκ : 0 < κ) (h1 : κ ^ 2 - k ^ 2 = -(χ * ω ^ 2 / J)) (h2 : 2 * κ * k = η * ω / J) :
    κ ^ 2 < η ^ 2 / (4 * J * χ) := by
  have hω2 : 0 < ω ^ 2 := by positivity
  have hk : k ^ 2 = κ ^ 2 + χ * ω ^ 2 / J := by linarith
  have h3 : 4 * κ ^ 2 * k ^ 2 = η ^ 2 * ω ^ 2 / J ^ 2 := by
    calc _ = (2 * κ * k) ^ 2 := by ring
      _ = _ := by rw [h2]; ring
  rw [hk] at h3
  rw [lt_div_iff₀ (by positivity)]
  have hκ4 : 0 < κ ^ 4 := by positivity
  field_simp at h3
  have h4 : ω ^ 2 * (κ ^ 2 * (4 * J * χ)) < ω ^ 2 * η ^ 2 := by
    have : 0 < 4 * κ ^ 4 * J ^ 2 := by positivity
    nlinarith
  exact lt_of_mul_lt_mul_left h4 hω2.le

/-! One-dimensional kernel -/
/-- Normalised transfer factor. -/
noncomputable def transfer (g : ℂ) (x : ℝ) : ℂ := Complex.exp (-(g * x))

/-- Free-space kernel of `-G'' + g^2 G = delta`. -/
noncomputable def green1 (g : ℂ) (x : ℝ) : ℂ := 1 / (2 * g) * transfer g |x|

/-- The transfer factor solves `T' = -g T`. -/
theorem transfer_deriv (g : ℂ) (x : ℝ) :
    HasDerivAt (transfer g) (-g * transfer g x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(g * (x : ℂ))) (-(g * 1)) x :=
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul g).neg
  refine h1.cexp.congr_deriv ?_
  simp [transfer]; ring

/-- The normalised kernel is the transfer factor at `|x|`. -/
theorem green1_ratio {g : ℂ} (hg : g ≠ 0) (x : ℝ) :
    green1 g x / green1 g 0 = transfer g |x| := by
  simp only [green1, abs_zero]
  have : transfer g 0 = 1 := by simp [transfer]
  rw [this]; field_simp

/-- Semigroup law of the transfer factor. -/
theorem transfer_add (g : ℂ) (x y : ℝ) : transfer g (x + y) = transfer g x * transfer g y := by
  simp only [transfer]; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Exact factorisation through an intermediate point of an ordered triple. -/
theorem green1_factor {g : ℂ} (hg : g ≠ 0) {x y z : ℝ} (hxy : y ≤ x) (hyz : z ≤ y) :
    green1 g (x - z) / green1 g 0
      = green1 g (x - y) / green1 g 0 * (green1 g (y - z) / green1 g 0) := by
  rw [green1_ratio hg, green1_ratio hg, green1_ratio hg, abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), ← transfer_add]
  congr 1; ring

/-- Off the ordered triple the defect is `exp(-2 g min(p,q))`, never one. -/
theorem green1_backtrack_defect {g : ℂ} (hg : 0 < g.re) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    transfer g |p| * transfer g |-q| = transfer g |p - q| * transfer g (2 * min p q) ∧
      transfer g |p| * transfer g |-q| ≠ transfer g |p - q| := by
  have hmin : 0 < min p q := lt_min hp hq
  have e : |p| + |-q| = |p - q| + 2 * min p q := by
    rw [abs_neg, abs_of_pos hp, abs_of_pos hq]
    rcases le_total p q with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  have h1 : transfer g |p| * transfer g |-q| = transfer g |p - q| * transfer g (2 * min p q) := by
    rw [← transfer_add, ← transfer_add, e]
  refine ⟨h1, fun h2 => ?_⟩
  rw [h1] at h2
  have hne : transfer g |p - q| ≠ 0 := Complex.exp_ne_zero _
  have h3 : transfer g (2 * min p q) = 1 := mul_left_cancel₀ hne (by rw [h2, mul_one])
  have h4 := congrArg norm h3
  rw [transfer, Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at h4
  simp at h4
  rcases h4 with h | h
  · linarith
  · linarith

/-- Weak form: `integral G (-phi'' + g^2 phi) = phi 0` for `phi` flat at both ends. -/
theorem green1_weak {g : ℂ} (hg : g ≠ 0) {R : ℝ} (hR : 0 < R) {φ φ' φ'' : ℝ → ℂ}
    (h1 : ∀ x, HasDerivAt φ (φ' x) x) (h2 : ∀ x, HasDerivAt φ' (φ'' x) x)
    (hc : Continuous φ'') (e1 : φ R = 0) (e2 : φ' R = 0) (e3 : φ (-R) = 0) (e4 : φ' (-R) = 0) :
    ∫ x in (-R)..R, green1 g x * (-φ'' x + g ^ 2 * φ x) = φ 0 := by
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have ct : Continuous (transfer g) :=
    continuous_iff_continuousAt.2 fun x => (transfer_deriv g x).continuousAt
  have cG : Continuous (green1 g) := by
    unfold green1; exact continuous_const.mul (ct.comp continuous_abs)
  have cI : Continuous fun x => green1 g x * (-φ'' x + g ^ 2 * φ x) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (cI.intervalIntegrable _ _) (cI.intervalIntegrable _ _)]
  have right : ∫ x in (0 : ℝ)..R, green1 g x * (-φ'' x + g ^ 2 * φ x)
      = 1 / (2 * g) * φ' 0 + 1 / 2 * φ 0 := by
    have hd : ∀ x, HasDerivAt
        (fun x => 1 / (2 * g) * (-(transfer g x * φ' x) - g * (transfer g x * φ x)))
        (1 / (2 * g) * transfer g x * (-φ'' x + g ^ 2 * φ x)) x := by
      intro x
      have a := (transfer_deriv g x).fun_mul (h2 x)
      have b := (transfer_deriv g x).fun_mul (h1 x)
      refine ((a.fun_neg.fun_sub (b.const_mul g)).const_mul (1 / (2 * g))).congr_deriv ?_
      ring
    have hcongr : ∫ x in (0 : ℝ)..R, green1 g x * (-φ'' x + g ^ 2 * φ x)
        = ∫ x in (0 : ℝ)..R, 1 / (2 * g) * transfer g x * (-φ'' x + g ^ 2 * φ x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hR.le] at hx
      simp only [green1, abs_of_nonneg hx.1]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _), e1, e2]
    have : transfer g 0 = 1 := by simp [transfer]
    rw [this]; field_simp; ring
  have left : ∫ x in (-R)..0, green1 g x * (-φ'' x + g ^ 2 * φ x)
      = -(1 / (2 * g) * φ' 0) + 1 / 2 * φ 0 := by
    have hd : ∀ x, HasDerivAt
        (fun x => 1 / (2 * g) * (-(transfer (-g) x * φ' x) + g * (transfer (-g) x * φ x)))
        (1 / (2 * g) * transfer (-g) x * (-φ'' x + g ^ 2 * φ x)) x := by
      intro x
      have a := (transfer_deriv (-g) x).fun_mul (h2 x)
      have b := (transfer_deriv (-g) x).fun_mul (h1 x)
      refine ((a.fun_neg.fun_add (b.const_mul g)).const_mul (1 / (2 * g))).congr_deriv ?_
      ring
    have hcongr : ∫ x in (-R)..0, green1 g x * (-φ'' x + g ^ 2 * φ x)
        = ∫ x in (-R)..0, 1 / (2 * g) * transfer (-g) x * (-φ'' x + g ^ 2 * φ x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      simp only [green1, abs_of_nonpos hx.2, transfer]
      congr 3; push_cast; ring
    have ct' : Continuous (transfer (-g)) :=
      continuous_iff_continuousAt.2 fun x => (transfer_deriv (-g) x).continuousAt
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _), e3, e4]
    have : transfer (-g) 0 = 1 := by simp [transfer]
    rw [this]; field_simp; ring
  rw [left, right]; ring

/-! Loxodromic subgroup -/
/-- Diagonal lift with multiplier `exp z`. -/
noncomputable def loxo (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (z / 2), 0; 0, Complex.exp (-(z / 2))]

/-- The diagonal lift has determinant one. -/
theorem loxo_det (z : ℂ) : (loxo z).det = 1 := by
  rw [loxo, Matrix.det_fin_two_of, ← Complex.exp_add]; simp

/-- One-parameter group law. -/
theorem loxo_add (z w : ℂ) : loxo (z + w) = loxo z * loxo w := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [loxo, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> ring_nf

/-- Moebius action of `loxo z` is multiplication by `exp z`. -/
theorem loxo_action (z m : ℂ) :
    (loxo z 0 0 * m + loxo z 0 1) / (loxo z 1 0 * m + loxo z 1 1) = Complex.exp z * m := by
  have h : Complex.exp z = Complex.exp (z / 2) * Complex.exp (z / 2) := by
    rw [← Complex.exp_add]; ring_nf
  simp [loxo, Complex.exp_neg, h]; ring

/-- The normalised one-dimensional kernel is the loxodromic multiplier with radial rate
`-kappa` and twist `k`. -/
theorem green1_is_loxodromic {κ k : ℝ} (hκ : κ ≠ 0) {x : ℝ} (hx : 0 ≤ x) (m : ℂ) :
    green1 (κ - Complex.I * k) x / green1 (κ - Complex.I * k) 0 * m
      = (loxo (x * (-κ + Complex.I * k)) 0 0 * m + loxo (x * (-κ + Complex.I * k)) 0 1)
        / (loxo (x * (-κ + Complex.I * k)) 1 0 * m + loxo (x * (-κ + Complex.I * k)) 1 1) := by
  have hg : (κ : ℂ) - Complex.I * k ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hκ this
  rw [loxo_action, green1_ratio hg, abs_of_nonneg hx, transfer]
  congr 2; ring

/-! Three dimensions -/
noncomputable def green3 (g : ℂ) (r : ℝ) : ℂ := Complex.exp (-(g * r)) / (4 * Real.pi * r)

/-- `r G` satisfies the one-dimensional equation, so `G'' + (2/r) G' = g^2 G`. -/
theorem green3_radial (g : ℂ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => transfer g r / (4 * Real.pi)) (-g * transfer g r / (4 * Real.pi)) r ∧
      HasDerivAt (fun r : ℝ => -g * transfer g r / (4 * Real.pi))
        (g ^ 2 * (transfer g r / (4 * Real.pi))) r := by
  refine ⟨(transfer_deriv g r).div_const _, ?_⟩
  refine (((transfer_deriv g r).const_mul (-g)).div_const _).congr_deriv ?_
  ring

/-- Exact failure of the semigroup law in three dimensions: the factor `4 pi r s/(r+s)`. -/
theorem green3_defect (g : ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    green3 g (r + s) = (4 * Real.pi * (r * s / (r + s) : ℝ)) * (green3 g r * green3 g s) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h2 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h3 : (r : ℂ) + s ≠ 0 := by exact_mod_cast (add_pos hr hs).ne'
  have e : Complex.exp (-(g * ((r + s : ℝ) : ℂ)))
      = Complex.exp (-(g * r)) * Complex.exp (-(g * s)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [green3]
  rw [e]; push_cast; field_simp

/-- Cauchy kernel: no nontrivial finite combination vanishes at `N` further points. -/
theorem cauchy_kernel_injective {n : Type*} [Fintype n] [DecidableEq n] {r s : n → ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (hri : Function.Injective r)
    (hsi : Function.Injective s) {c : n → ℂ}
    (h : ∀ i, ∑ j, c j / ((r i : ℂ) + s j) = 0) : c = 0 := by
  classical
  let P : Polynomial ℂ := ∑ j, Polynomial.C (c j) *
    ∏ l ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (s l : ℂ))
  have hdeg : P.degree < (Finset.univ : Finset n).card := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (by exact_mod_cast WithBot.bot_lt_coe _)]
    intro j _
    by_cases hcj : c j = 0
    · rw [hcj, Polynomial.C_0, zero_mul, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    rw [Polynomial.degree_C_mul hcj, Polynomial.degree_prod]
    simp only [Polynomial.degree_X_add_C, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_erase_lt_of_mem (Finset.mem_univ j)
  have hne : ∀ i j, (r i : ℂ) + s j ≠ 0 := fun i j => by
    exact_mod_cast (add_pos (hr i) (hs j)).ne'
  have hz : ∀ i, P.eval (r i : ℂ) = 0 := by
    intro i
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X]
    have : ∀ j, c j * ∏ l ∈ Finset.univ.erase j, ((r i : ℂ) + s l)
        = (∏ l, ((r i : ℂ) + s l)) * (c j / ((r i : ℂ) + s j)) := by
      intro j
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      field_simp [hne i j]
    simp only [this, ← Finset.mul_sum, h i, mul_zero]
  have hP : P = 0 := by
    refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero (s := Finset.univ)
      (v := fun i => (r i : ℂ)) ?_ hdeg fun i _ => hz i
    intro a _ b _ hab
    exact hri (Complex.ofReal_injective hab)
  funext j
  have h1 := congrArg (Polynomial.eval (-(s j : ℂ))) hP
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_zero] at h1
  rw [Finset.sum_eq_single j] at h1
  · refine (mul_eq_zero.1 h1).resolve_right ?_
    refine Finset.prod_ne_zero_iff.2 ?_
    intro l hl
    have : l ≠ j := (Finset.mem_erase.1 hl).1
    intro h2
    have h3 : (s l : ℂ) = s j := by linear_combination h2
    exact this (hsi (by exact_mod_cast h3))
  · intro b _ hb
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hb.symm, Finset.mem_univ j⟩) (by ring), mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- For distinct positive radii in each list, the radius-sum cross-kernel matrix is
injective at every finite sample size. This excludes a fixed-rank separable
representation exact on all such inputs. -/
theorem green3_full_rank {n : Type*} [Fintype n] [DecidableEq n] (g : ℂ) {r s : n → ℝ}
    (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i) (hri : Function.Injective r)
    (hsi : Function.Injective s) {c : n → ℂ}
    (h : ∀ i, ∑ j, green3 g (r i + s j) * c j = 0) : c = 0 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have key : (fun j => c j * Complex.exp (-(g * s j))) = 0 := by
    refine cauchy_kernel_injective hr hs hri hsi fun i => ?_
    have h1 : ∑ j, green3 g (r i + s j) * c j
        = Complex.exp (-(g * r i)) / (4 * Real.pi)
          * ∑ j, c j * Complex.exp (-(g * s j)) / ((r i : ℂ) + s j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h3 : (r i : ℂ) + s j ≠ 0 := by exact_mod_cast (add_pos (hr i) (hs j)).ne'
      have e : Complex.exp (-(g * ((r i + s j : ℝ) : ℂ)))
          = Complex.exp (-(g * r i)) * Complex.exp (-(g * s j)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp only [green3]; rw [e]; push_cast; field_simp
    rw [h i] at h1
    refine (mul_eq_zero.1 h1.symm).resolve_left ?_
    exact div_ne_zero (Complex.exp_ne_zero _) (by simp [hπ])
  funext j
  have := congrFun key j
  simpa [Complex.exp_ne_zero] using this

/-- In particular it is not a product of a function of `r` and a function of `s`. -/
theorem green3_not_separable (g : ℂ) (a b : ℝ → ℂ) :
    ¬ ∀ r s : ℝ, 0 < r → 0 < s → green3 g (r + s) = a r * b s := by
  intro h
  have := green3_full_rank (n := Fin 2) g (r := ![1, 2]) (s := ![1, 2])
    (c := ![b 2, -b 1])
    (by intro i; fin_cases i <;> simp) (by intro i; fin_cases i <;> simp)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp)
    (by
      intro i
      have hi : 0 < (![1, 2] : Fin 2 → ℝ) i := by fin_cases i <;> simp
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h _ 1 hi one_pos, h _ 2 hi two_pos]; ring)
  have h0 : b 2 = 0 := by simpa using congrFun this 0
  have h1 := h 1 2 one_pos two_pos
  rw [h0, mul_zero] at h1
  refine absurd h1 ?_
  simp only [green3]
  refine div_ne_zero (Complex.exp_ne_zero _) ?_
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  refine mul_ne_zero (mul_ne_zero (by norm_num) hπ) (by norm_num)

/-! Inner-product obstruction -/
theorem unitary_obstruction {n : Type*} [Fintype n] {A P : Matrix n n ℂ} (hP : P.PosDef)
    (hA : Aᴴ * P * A = P) {z : ℂ} {x : n → ℂ} (hx : x ≠ 0) (hz : A *ᵥ x = z • x) : ‖z‖ = 1 := by
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hP).2 hx
  set q := star x ⬝ᵥ (P *ᵥ x) with hq
  have e : star x ⬝ᵥ ((Aᴴ * P * A) *ᵥ x) = (star z * z) * q := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz, Matrix.dotProduct_mulVec,
      ← Matrix.star_mulVec, hz, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc]
  rw [hA, ← hq] at e
  have h1 : star z * z = 1 := by
    have : (star z * z - 1) * q = 0 := by linear_combination -e
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hpos.ne')
  have h2 : ((‖z‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]; rfl
  have h3 : ‖z‖ ^ 2 = 1 := by exact_mod_cast h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h3

/-- A nonzero radial rate excludes every invariant inner product. -/
theorem loxodromic_no_inner_product {z : ℂ} (hz : z.re ≠ 0) :
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.PosDef ∧ (loxo z)ᴴ * P * loxo z = P := by
  rintro ⟨P, hP, hA⟩
  have h := unitary_obstruction hP hA (x := ![1, 0]) (z := Complex.exp (z / 2))
    (by intro h; simpa using congrFun h 0)
    (by ext i; fin_cases i <;> simp [loxo, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  rw [Complex.norm_exp, Real.exp_eq_one_iff] at h
  simp at h; exact hz h

/-- Unit-modulus eigenvalues do not suffice: a parabolic element is also excluded. -/
theorem parabolic_no_inner_product :
    ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.PosDef ∧ !![1, 1; 0, 1]ᴴ * P * !![1, 1; 0, 1] = P := by
  rintro ⟨P, hP, hA⟩
  have h01 := congrFun (congrFun hA 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h01
  have := hP.diag_pos (i := 0)
  rw [h01] at this
  exact lt_irrefl _ this

/-- With twist, not even an indefinite sesquilinear form on the plane survives. -/
theorem twisted_loxodromic_no_form {z : ℂ} (hz : z.re ≠ 0)
    (ht : Complex.exp (Complex.I * z.im) ≠ 1) {P : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : (loxo z)ᴴ * P * loxo z = P) : P = 0 := by
  have key : ∀ (p w : ℂ), Complex.exp w ≠ 1 → Complex.exp w * p = p → p = 0 := by
    intro p w hw h
    have : (Complex.exp w - 1) * p = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hw)
  have hre : ∀ x : ℝ, x ≠ 0 → Complex.exp (x : ℂ) ≠ 1 := by
    intro x hx h
    rw [← Complex.ofReal_exp] at h
    exact hx ((Real.exp_eq_one_iff x).1 (by exact_mod_cast h))
  have a00 := congrFun (congrFun hA 0) 0
  have a01 := congrFun (congrFun hA 0) 1
  have a10 := congrFun (congrFun hA 1) 0
  have a11 := congrFun (congrFun hA 1) 1
  simp only [loxo, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one,
    Complex.star_def, map_zero, zero_mul, mul_zero, add_zero, zero_add,
    ← Complex.exp_conj] at a00 a01 a10 a11
  have hc : (starRingEnd ℂ) (z / 2) = (starRingEnd ℂ) z / 2 := by rw [map_div₀, map_ofNat]
  rw [hc] at a00 a01
  rw [map_neg, hc] at a10 a11
  have b00 : P 0 0 = 0 := key _ (z.re : ℂ) (hre _ hz) (by
    conv_rhs => rw [← a00]
    rw [mul_right_comm, ← Complex.exp_add]; congr 2
    apply Complex.ext <;> simp; ring)
  have b11 : P 1 1 = 0 := key _ ((-z.re : ℝ) : ℂ) (hre _ (neg_ne_zero.2 hz)) (by
    conv_rhs => rw [← a11]
    rw [mul_right_comm, ← Complex.exp_add]; congr 2
    apply Complex.ext <;> simp <;> ring)
  have b10 : P 1 0 = 0 := key _ (Complex.I * z.im) ht (by
    conv_rhs => rw [← a10]
    rw [mul_right_comm, ← Complex.exp_add]; congr 2
    apply Complex.ext <;> simp; ring)
  have b01 : P 0 1 = 0 := by
    have e : Complex.exp (Complex.I * z.im) * P 0 1 = P 0 1 := by
      have e1 : Complex.exp ((starRingEnd ℂ) z / 2) * P 0 1 * Complex.exp (-(z / 2))
          = Complex.exp (-(Complex.I * z.im)) * P 0 1 := by
        rw [mul_right_comm, ← Complex.exp_add]; congr 2
        apply Complex.ext <;> simp; ring
      rw [e1] at a01
      conv_lhs => rw [← a01]
      rw [← mul_assoc, ← Complex.exp_add]; simp
    exact key _ _ ht e
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b00, b01, b10, b11]

/-- Congruence by `A` scales the determinant by `|det A|^2`; it is invariant on SL(2,C). -/
theorem hermitian_det_invariant {A X : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det = 1) :
    (A * X * Aᴴ).det = X.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hA]; simp

/-- The determinant of a Hermitian matrix is the Minkowski form. -/
theorem hermitian_det_minkowski (t x y z : ℝ) :
    (!![(t + z : ℂ), x - y * Complex.I; x + y * Complex.I, t - z]).det
      = ((t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two_of]; push_cast
  linear_combination (y : ℂ) ^ 2 * Complex.I_sq
end Kernels

/-! ## Pillar 3. Nearest-neighbour topology -/

section KNN
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K K' : Type*} [LinearOrder K] [LinearOrder K']

/-- Points strictly closer to `i` than `j` is. -/
def closer (d : ι → ι → K) (i j : ι) : Finset ι :=
  Finset.univ.filter fun l => l ≠ i ∧ d i l < d i j

/-- Directed `k`-nearest-neighbour relation of a distance table. -/
def knn (d : ι → ι → K) (k : ℕ) (i j : ι) : Prop := j ≠ i ∧ (closer d i j).card < k

instance (d : ι → ι → K) (k : ℕ) (i j : ι) : Decidable (knn d k i j) := by
  unfold knn; infer_instance

/-- Only the order of distances matters. -/
theorem knn_order_invariant {f : K → K'} (hf : StrictMono f) (d : ι → ι → K) (k : ℕ) :
    knn (fun i j => f (d i j)) k = knn d k := by
  funext i j
  simp only [knn, closer, hf.lt_iff_lt]

/-- Any map scaling all distances by one factor leaves the relation unchanged. -/
theorem knn_similarity_invariant {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {f : E → F} {α : ℝ} (hα : 0 < α) (hf : ∀ x y, dist (f x) (f y) = α * dist x y)
    (X : ι → E) (k : ℕ) :
    knn (fun i j => dist (f (X i)) (f (X j))) k = knn (fun i j => dist (X i) (X j)) k := by
  simp only [hf]
  exact knn_order_invariant (f := fun r : ℝ => α * r)
    (fun a b h => mul_lt_mul_of_pos_left h hα) (fun i j => dist (X i) (X j)) k

/-- Invariance under `x -> alpha R x + t` with `R` a linear isometry. -/
theorem knn_homothety_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E ≃ₗᵢ[ℝ] E) (t : E) {α : ℝ} (hα : 0 < α) (X : ι → E) (k : ℕ) :
    knn (fun i j => dist (α • R (X i) + t) (α • R (X j) + t)) k
      = knn (fun i j => dist (X i) (X j)) k := by
  refine knn_similarity_invariant (f := fun x => α • R x + t) hα (fun x y => ?_) X k
  rw [dist_add_right, dist_smul₀, R.dist_map, Real.norm_of_nonneg hα.le]

/-- Graph Laplacian of a weight table. -/
def lap {R : Type*} [AddCommGroup R] (W : ι → ι → R) (i j : ι) : R :=
  if i = j then (∑ l, W i l) - W i i else -W i j

/-- Unweighted adjacency of a decidable relation. -/
def adj (R : ι → ι → Prop) [∀ i j, Decidable (R i j)] (i j : ι) : ℝ := if R i j then 1 else 0

/-- The unweighted graph Laplacian is therefore the same matrix. -/
theorem knn_laplacian_homothety_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E ≃ₗᵢ[ℝ] E) (t : E) {α : ℝ} (hα : 0 < α) (X : ι → E) (k : ℕ) :
    lap (adj (knn (fun i j => dist (α • R (X i) + t) (α • R (X j) + t)) k))
      = lap (adj (knn (fun i j => dist (X i) (X j)) k)) := by
  have h := knn_homothety_invariant R t hα X k
  funext i j
  simp only [lap, adj, h]

/-- Fewer than `N - 1` points are strictly closer than any given neighbour. -/
theorem closer_card_lt (d : ι → ι → K) {i j : ι} (h : j ≠ i) :
    (closer d i j).card + 1 < Fintype.card ι := by
  have hs : closer d i j ⊆ (Finset.univ.erase i).erase j := by
    intro l hl
    simp only [closer, Finset.mem_filter, Finset.mem_univ, true_and] at hl
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun e => by rw [e] at hl; exact lt_irrefl _ hl.2, hl.1⟩
  have h1 := Finset.card_le_card hs
  have h2 : j ∈ Finset.univ.erase i := by simp [h]
  have h3 := Finset.card_erase_add_one h2
  have h4 := Finset.card_erase_add_one (Finset.mem_univ i)
  rw [Finset.card_univ] at h4
  omega

/-- In general distance position every out-degree is exactly `k`. -/
theorem knn_out_degree (d : ι → ι → K) (i : ι)
    (hd : ∀ a b, a ≠ i → b ≠ i → d i a = d i b → a = b) {k : ℕ}
    (hk : k + 1 ≤ Fintype.card ι) :
    (Finset.univ.filter fun j => knn d k i j).card = k := by
  set S := Finset.univ.erase i with hS
  have hScard : S.card + 1 = Fintype.card ι := by
    rw [hS, Finset.card_erase_add_one (Finset.mem_univ i), Finset.card_univ]
  have hlt : ∀ a b, a ≠ i → d i a < d i b → (closer d i a).card < (closer d i b).card := by
    intro a b ha hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [closer, ha, hab], by simp [closer]⟩
    · intro l hl
      simp only [closer, Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact ⟨hl.1, hl.2.trans hab⟩
  have hinj : Set.InjOn (fun j => (closer d i j).card) S := by
    intro a ha b hb hab
    simp only [hS, Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at ha hb
    simp only at hab
    rcases lt_trichotomy (d i a) (d i b) with h | h | h
    · exact absurd hab (hlt a b ha.2 h).ne
    · exact hd a b ha.2 hb.2 h
    · exact absurd hab (hlt b a hb.2 h).ne'
  have himg : S.image (fun j => (closer d i j).card) = Finset.range S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro m hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
      have := closer_card_lt d (i := i) (j := j) (by simpa [hS] using hj)
      rw [Finset.mem_range]; omega
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  have hset : (Finset.univ.filter fun j => knn d k i j)
      = S.filter fun j => (closer d i j).card < k := by
    ext j
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [knn, hS, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  rw [hset, ← Finset.card_image_of_injOn
    (hinj.mono (by intro x hx; exact (Finset.mem_filter.1 hx).1))]
  have : (S.filter fun j => (closer d i j).card < k).image (fun j => (closer d i j).card)
      = Finset.range k := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨j, ⟨_, h⟩, rfl⟩; exact h
    · intro hm
      have : m ∈ S.image (fun j => (closer d i j).card) := by
        rw [himg, Finset.mem_range]; omega
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 this
      exact ⟨j, ⟨hj, hm⟩, rfl⟩
  rw [this, Finset.card_range]

/-- Fixed metric radius. -/
def metricAdj {E : Type*} [Dist E] (X : ι → E) (r : ℝ) (i j : ι) : Prop :=
  i ≠ j ∧ dist (X i) (X j) ≤ r

omit [DecidableEq ι] in
/-- A fixed radius loses every edge under a large enough dilation. -/
theorem metric_disconnects {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ι → E} (hX : Function.Injective X) {r : ℝ} (hr : 0 < r) :
    ∃ α : ℝ, 0 < α ∧ ∀ i j, ¬ metricAdj (fun i => α • X i) r i j := by
  set S := ∑ p : ι × ι, r / dist (X p.1) (X p.2) with hS
  have hterm : ∀ p : ι × ι, 0 ≤ r / dist (X p.1) (X p.2) := fun p => by positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => hterm p
  refine ⟨1 + S, by linarith, fun i j => ?_⟩
  rintro ⟨hij, hd⟩
  have hdpos : 0 < dist (X i) (X j) := dist_pos.2 (hX.ne hij)
  rw [dist_smul₀, Real.norm_of_nonneg (by linarith)] at hd
  have h1 : r / dist (X i) (X j) ≤ S :=
    Finset.single_le_sum (f := fun p : ι × ι => r / dist (X p.1) (X p.2))
      (fun p _ => hterm p) (Finset.mem_univ (i, j))
  rw [div_le_iff₀ hdpos] at h1
  nlinarith

omit [DecidableEq ι] in
/-- A fixed radius gives the complete graph under a small enough contraction. -/
theorem metric_completes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ι → E) {r : ℝ} (hr : 0 < r) :
    ∃ α : ℝ, 0 < α ∧ ∀ i j, i ≠ j → metricAdj (fun i => α • X i) r i j := by
  set S := ∑ p : ι × ι, dist (X p.1) (X p.2) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ => dist_nonneg
  refine ⟨r / (1 + S), by positivity, fun i j hij => ⟨hij, ?_⟩⟩
  rw [dist_smul₀, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  have h1 : dist (X i) (X j) ≤ S :=
    Finset.single_le_sum (f := fun p : ι × ι => dist (X p.1) (X p.2))
      (fun p _ => dist_nonneg) (Finset.mem_univ (i, j))
  nlinarith

/-- No edges: the Laplacian vanishes, so every eigenvalue is zero. -/
theorem edgeless_laplacian_zero (R : ι → ι → Prop) [∀ i j, Decidable (R i j)]
    (h : ∀ i j, ¬ R i j) : lap (adj R) = 0 := by
  funext i j; simp [lap, adj, h]

/-- With two points or fewer the relation is always reciprocal. -/
theorem knn_reciprocal_of_card_le_two (h : Fintype.card ι ≤ 2) (d : ι → ι → K) (k : ℕ)
    (i j : ι) : knn d k i j ↔ knn d k j i := by
  have key : ∀ a b : ι, b ≠ a → (closer d a b).card = 0 := fun a b hab => by
    have := closer_card_lt d hab; omega
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by rw [key j i h1.symm]; omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, by rw [key i j h1.symm]; omega⟩

/-- Union symmetrisation: keep an edge if either end lists the other. -/
def unionRel (R : ι → ι → Prop) (i j : ι) : Prop := R i j ∨ R j i
/-- Mutual symmetrisation: keep an edge if both ends list each other. -/
def mutualRel (R : ι → ι → Prop) (i j : ι) : Prop := R i j ∧ R j i

omit [Fintype ι] [DecidableEq ι] in
/-- The union relation is symmetric. -/
theorem unionRel_symm (R : ι → ι → Prop) (i j : ι) : unionRel R i j ↔ unionRel R j i := or_comm
omit [Fintype ι] [DecidableEq ι] in
/-- The mutual relation is symmetric. -/
theorem mutualRel_symm (R : ι → ι → Prop) (i j : ι) : mutualRel R i j ↔ mutualRel R j i :=
  and_comm

omit [Fintype ι] [DecidableEq ι] in
/-- Directed reachability in the union graph is weak connectivity of the original. -/
theorem union_reach_iff_weak (R : ι → ι → Prop) (i j : ι) :
    Relation.ReflTransGen (unionRel R) i j ↔ Relation.EqvGen R i j := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hbc ih =>
      rcases hbc with h | h
      · exact ih.trans _ _ _ (Relation.EqvGen.rel _ _ h)
      · exact ih.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h))
  · intro h
    have hsymm : ∀ a b, Relation.ReflTransGen (unionRel R) a b →
        Relation.ReflTransGen (unionRel R) b a := by
      intro a b hab
      induction hab with
      | refl => exact .refl
      | tail _ hbc ih => exact (Relation.ReflTransGen.single ((unionRel_symm R _ _).1 hbc)).trans ih
    induction h with
    | rel a b hab => exact Relation.ReflTransGen.single (Or.inl hab)
    | refl a => exact Relation.ReflTransGen.refl
    | symm a b _ ih => exact hsymm _ _ ih
    | trans a b c _ _ h1 h2 => exact h1.trans h2
end KNN

section Witness
/-- Distance table of integer points on a line. -/
def lineDist {n : ℕ} (X : Fin n → ℤ) (i j : Fin n) : ℤ := |X i - X j|

/-- Points 0, 2, 3 with `k = 1`: 0 points to 2, 2 does not point back. -/
theorem knn_not_reciprocal :
    knn (lineDist ![0, 2, 3]) 1 0 1 ∧ ¬ knn (lineDist ![0, 2, 3]) 1 1 0 := by decide

/-- The same witness on the real line. -/
theorem knn_not_reciprocal_real :
    knn (fun i j => dist ((![0, 2, 3] : Fin 3 → ℤ) i : ℝ) ((![0, 2, 3] : Fin 3 → ℤ) j : ℝ)) 1 0 1 ∧
      ¬ knn (fun i j => dist ((![0, 2, 3] : Fin 3 → ℤ) i : ℝ)
        ((![0, 2, 3] : Fin 3 → ℤ) j : ℝ)) 1 1 0 := by
  have h : (fun i j => dist ((![0, 2, 3] : Fin 3 → ℤ) i : ℝ) ((![0, 2, 3] : Fin 3 → ℤ) j : ℝ))
      = fun i j => ((lineDist ![0, 2, 3] i j : ℤ) : ℝ) := by
    funext i j; simp [lineDist, Real.dist_eq]
  rw [h, knn_order_invariant (f := fun z : ℤ => (z : ℝ)) Int.cast_strictMono]
  exact knn_not_reciprocal

/-- Points 0, 1, 3 with `k = 1`: the mutual graph isolates the last point. -/
theorem mutual_can_disconnect :
    (∀ j, ¬ mutualRel (knn (lineDist ![0, 1, 3]) 1) 2 j) ∧
      ∀ i j, Relation.ReflTransGen (unionRel (knn (lineDist ![0, 1, 3]) 1)) i j := by
  constructor
  · unfold mutualRel; decide
  · have e01 : unionRel (knn (lineDist ![0, 1, 3]) 1) 0 1 := by unfold unionRel; decide
    have e21 : unionRel (knn (lineDist ![0, 1, 3]) 1) 2 1 := by unfold unionRel; decide
    have to1 : ∀ i, Relation.ReflTransGen (unionRel (knn (lineDist ![0, 1, 3]) 1)) i 1 := by
      intro i; fin_cases i
      · exact .single e01
      · exact .refl
      · exact .single e21
    have from1 : ∀ i, Relation.ReflTransGen (unionRel (knn (lineDist ![0, 1, 3]) 1)) 1 i := by
      intro i; fin_cases i
      · exact .single ((unionRel_symm _ _ _).1 e01)
      · exact .refl
      · exact .single ((unionRel_symm _ _ _).1 e21)
    exact fun i j => (to1 i).trans (from1 j)

/-- Points 0, 1, 10, 11 with `k = 1`: even the union graph is disconnected. -/
theorem union_can_disconnect :
    ¬ Relation.ReflTransGen (unionRel (knn (lineDist ![0, 1, 10, 11]) 1)) 0 2 := by
  intro h
  have key : ∀ j, Relation.ReflTransGen (unionRel (knn (lineDist ![0, 1, 10, 11]) 1)) 0 j →
      j = 0 ∨ j = 1 := by
    intro j hj
    induction hj with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      have aux : ∀ b c : Fin 4, unionRel (knn (lineDist ![0, 1, 10, 11]) 1) b c →
          (b = 0 ∨ b = 1) → (c = 0 ∨ c = 1) := by unfold unionRel; decide
      exact aux b c hbc ih
  have := key 2 h
  revert this; decide

/-- Row normalisation breaks symmetry even on an undirected path of three. -/
theorem row_normalised_not_symmetric :
    let A : Fin 3 → Fin 3 → ℚ := ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]
    (∀ i j, A i j = A j i) ∧ A 0 1 / (∑ l, A 0 l) ≠ A 1 0 / (∑ l, A 1 l) := by
  constructor
  · decide
  · simp [Fin.sum_univ_three]
end Witness

section Coupled
instance {ι : Type*} (R : ι → ι → Prop) [∀ i j, Decidable (R i j)] (i j : ι) :
    Decidable (unionRel R i j) := by unfold unionRel; infer_instance

instance {ι : Type*} (R : ι → ι → Prop) [∀ i j, Decidable (R i j)] (i j : ι) :
    Decidable (mutualRel R i j) := by unfold mutualRel; infer_instance

/-- Directed nearest-neighbour coupling does not conserve total spin: explicit points
0, 2, 3 with `k = 1` and some choice of unit headings give a nonzero total torque. -/
theorem directed_knn_breaks_spin {J : ℝ} (hJ : J ≠ 0) :
    ∃ v : Fin 3 → V3, (∀ i, v i ⬝ᵥ v i = 1) ∧
      ∑ i, v i ⨯₃ field J (adj (knn (lineDist ![0, 2, 3]) 1)) v i ≠ 0 := by
  by_contra hc
  push Not at hc
  have h := (spin_conservation_iff_symmetric hJ).1 hc 0 1
  have h01 : adj (knn (lineDist ![0, 2, 3]) 1) 0 1 = 1 := ite_eq_left knn_not_reciprocal.1
  have h10 : adj (knn (lineDist ![0, 2, 3]) 1) 1 0 = 0 := ite_eq_right knn_not_reciprocal.2
  rw [h01, h10] at h
  exact one_ne_zero h

variable {ι : Type*} [Fintype ι]

/-- Union and mutual symmetrisation both restore a vanishing total torque. -/
theorem union_knn_restores_spin (J : ℝ) (R : ι → ι → Prop) [∀ i j, Decidable (R i j)]
    (v : ι → V3) : ∑ i, v i ⨯₃ field J (adj (unionRel R)) v i = 0 :=
  exchange_torque_sum_zero J (fun i j => by simp only [adj, unionRel_symm R i j]) v

/-- The mutual graph also has zero total torque. -/
theorem mutual_knn_restores_spin (J : ℝ) (R : ι → ι → Prop) [∀ i j, Decidable (R i j)]
    (v : ι → V3) : ∑ i, v i ⨯₃ field J (adj (mutualRel R)) v i = 0 :=
  exchange_torque_sum_zero J (fun i j => by simp only [adj, mutualRel_symm R i j]) v
end Coupled

section Flutter
/-- Squared distances of the planar points (1,1), (3,3), (4,3), (3,0), (0,2). -/
def flock5 (i j : Fin 5) : ℤ :=
  ((![1, 3, 4, 3, 0] : Fin 5 → ℤ) i - (![1, 3, 4, 3, 0] : Fin 5 → ℤ) j) ^ 2
    + ((![1, 3, 3, 0, 2] : Fin 5 → ℤ) i - (![1, 3, 3, 0, 2] : Fin 5 → ℤ) j) ^ 2

/-- Complex Laplacian matrix of the directed relation with `k = 2`. -/
noncomputable def flock5Lap : Matrix (Fin 5) (Fin 5) ℂ :=
  fun i j => ((lap (adj (knn flock5 2)) i j : ℝ) : ℂ)

/-- Adjacency table of the relation. -/
def flock5Table : Fin 5 → Fin 5 → ℕ :=
  ![![0, 0, 0, 1, 1], ![1, 0, 1, 0, 0], ![0, 1, 0, 1, 0], ![1, 1, 0, 0, 0], ![1, 1, 0, 0, 0]]

/-- The table is computed from the distances by evaluation. -/
theorem flock5_table (i j : Fin 5) :
    flock5Table i j = if knn flock5 2 i j then 1 else 0 := by
  revert i j; decide

/-- The matrix written out. -/
theorem flock5Lap_eq : flock5Lap = !![2, 0, 0, -1, -1; -1, 2, -1, 0, 0; 0, -1, 2, -1, 0;
    -1, -1, 0, 2, 0; -1, -1, 0, 0, 2] := by
  have h : ∀ i j, adj (knn flock5 2) i j = (flock5Table i j : ℝ) := by
    intro i j; rw [flock5_table, adj]; split_ifs <;> simp
  ext i j
  simp only [flock5Lap, lap, h]
  fin_cases i <;> fin_cases j <;> simp [flock5Table, Fin.sum_univ_five] <;> norm_num

/-- A nearest-neighbour relation of five planar points has a non-real Laplacian eigenvalue. -/
theorem directed_knn_complex_eigenvalue :
    ∃ (mu : ℂ) (u : Fin 5 → ℂ), u ≠ 0 ∧ mu.im ≠ 0 ∧ flock5Lap *ᵥ u = mu • u := by
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ Set.Icc (0 : ℝ) 1, r ^ 3 + 2 * r ^ 2 + r - 1 = 0 := by
    have hc : ContinuousOn (fun r : ℝ => r ^ 3 + 2 * r ^ 2 + r - 1) (Set.Icc 0 1) := by fun_prop
    exact intermediate_value_Icc zero_le_one hc ⟨by norm_num, by norm_num⟩
  have hrpos : 0 < r := lt_of_le_of_ne hr.1 fun h => by rw [← h] at hr0; norm_num at hr0
  set s := √(3 * r ^ 2 + 4 * r) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = 3 * r ^ 2 + 4 * r := Real.sq_sqrt (by positivity)
  set m : ℂ := -(r + 2) / 2 + s / 2 * Complex.I with hm
  have hs2' : (s : ℂ) ^ 2 = 3 * r ^ 2 + 4 * r := by exact_mod_cast hs2
  have hr0' : (r : ℂ) ^ 3 + 2 * r ^ 2 + r - 1 = 0 := by exact_mod_cast hr0
  have hq : m ^ 2 + (r + 2) * m + (r + 1) ^ 2 = 0 := by
    rw [hm]; linear_combination (s : ℂ) ^ 2 / 4 * Complex.I_sq - hs2' / 4
  have hcub : m ^ 3 + 2 * m ^ 2 + m - 1 = 0 := by linear_combination (m - r) * hq + hr0'
  have him : m.im = s / 2 := by
    have : m = ((-(r + 2) / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hm]; push_cast; ring
    rw [this]; simp
  refine ⟨2 - m, ![2, m ^ 2 - 2, m ^ 3 - 2 * m - 2, m, m], ?_, ?_, ?_⟩
  · intro h; simpa using congrFun h 0
  · rw [Complex.sub_im, him]; simp; exact hs0.ne'
  · rw [flock5Lap_eq]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;>
      first | ring1 | linear_combination (m - 2) * hcub

/-- Without friction this directed flock has a growing mode, for every stiffness and inertia. -/
theorem directed_flock_flutter {χ J : ℝ} (hχ : 0 < χ) (hJ : 0 < J) :
    ∃ (z : ℂ) (u : Fin 5 → ℂ), u ≠ 0 ∧ 0 < z.re ∧
      (χ : ℂ) • (z ^ 2 • u) + (J : ℂ) • flock5Lap *ᵥ u = 0 := by
  obtain ⟨mu, u, hu, him, hL⟩ := directed_knn_complex_eigenvalue
  have hc : (χ : ℂ) ≠ 0 := by exact_mod_cast hχ.ne'
  have hq : J / χ * mu.im ≠ 0 := mul_ne_zero (div_pos hJ hχ).ne' him
  obtain ⟨z, hz, hp⟩ := complex_mode_undamped_unstable (p := J / χ * mu.re) hq
  have e : (⟨J / χ * mu.re, J / χ * mu.im⟩ : ℂ) = J / χ * mu := by
    rw [show (J / χ * mu : ℂ) = ((J / χ : ℝ) : ℂ) * mu by push_cast; ring]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
    · rw [Complex.im_ofReal_mul]
  rw [e] at hz
  refine ⟨z, u, hu, hp, ?_⟩
  rw [hL]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have : (χ : ℂ) * z ^ 2 + J * mu = 0 := by
    have h1 : (χ : ℂ) * (z ^ 2 + J / χ * mu) = 0 := by rw [hz, mul_zero]
    field_simp at h1; linear_combination h1
  linear_combination u i * this
end Flutter

/-! ## Pillar 4. Far-field expansion with a certified remainder -/
section FarField
open Finset

/-- Convolution square of the central binomials. -/
theorem centralBinom_convolution (n : ℕ) :
    ∑ p ∈ antidiagonal n, Nat.centralBinom p.1 * Nat.centralBinom p.2 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : ∀ (m : ℕ), 2 * ∑ p ∈ antidiagonal m,
        p.1 * (Nat.centralBinom p.1 * Nat.centralBinom p.2)
        = m * ∑ p ∈ antidiagonal m, Nat.centralBinom p.1 * Nat.centralBinom p.2 := by
      intro m
      have h1 : ∑ p ∈ antidiagonal m, p.1 * (Nat.centralBinom p.1 * Nat.centralBinom p.2)
          = ∑ p ∈ antidiagonal m, p.2 * (Nat.centralBinom p.1 * Nat.centralBinom p.2) := by
        rw [← Finset.Nat.sum_antidiagonal_swap]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [mul_comm]
      rw [two_mul]
      nth_rewrite 2 [h1]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← add_mul, mem_antidiagonal.1 hp]
    have h2 : ∑ p ∈ antidiagonal (n + 1), p.1 * (Nat.centralBinom p.1 * Nat.centralBinom p.2)
        = 2 * (2 * ∑ p ∈ antidiagonal n, p.1 * (Nat.centralBinom p.1 * Nat.centralBinom p.2)
          + ∑ p ∈ antidiagonal n, Nat.centralBinom p.1 * Nat.centralBinom p.2) := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [zero_mul, zero_add]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← mul_assoc, Nat.succ_mul_centralBinom_succ]; ring
    have h3 := hs (n + 1)
    rw [h2, hs n, ih] at h3
    have h4 : (n + 1) * ∑ p ∈ antidiagonal (n + 1), Nat.centralBinom p.1 * Nat.centralBinom p.2
        = (n + 1) * 4 ^ (n + 1) := by rw [← h3]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h4

/-- Taylor coefficient of `(1 - z)^(-1/2)`. -/
noncomputable def cb (n : ℕ) : ℝ := Nat.centralBinom n / 4 ^ n

/-- The coefficients are nonnegative. -/
theorem cb_nonneg (n : ℕ) : 0 ≤ cb n := by unfold cb; positivity
/-- The coefficients are at most one. -/
theorem cb_le_one (n : ℕ) : cb n ≤ 1 := by
  unfold cb; rw [div_le_one (by positivity)]; exact_mod_cast Nat.centralBinom_le_four_pow n

/-- Their convolution square is the constant sequence one. -/
theorem cb_convolution (n : ℕ) : ∑ p ∈ antidiagonal n, cb p.1 * cb p.2 = 1 := by
  have h : ∀ p ∈ antidiagonal n, cb p.1 * cb p.2
      = ((Nat.centralBinom p.1 * Nat.centralBinom p.2 : ℕ) : ℝ) / 4 ^ n := by
    intro p hp
    rw [← mem_antidiagonal.1 hp]; unfold cb; push_cast; rw [pow_add]; field_simp
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, ← Nat.cast_sum, centralBinom_convolution]
  push_cast; field_simp

/-- Zonal harmonic of degree `n`, i.e. the Legendre polynomial at `cos t`. -/
noncomputable def zonal (n : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ antidiagonal n, cb p.1 * cb p.2 * Real.cos (((p.1 : ℝ) - p.2) * t)

/-- Zonal harmonics are bounded by one. -/
theorem zonal_abs_le_one (n : ℕ) (t : ℝ) : |zonal n t| ≤ 1 := by
  rw [← cb_convolution n]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have h : 0 ≤ cb p.1 * cb p.2 := mul_nonneg (cb_nonneg _) (cb_nonneg _)
  rw [abs_mul, abs_of_nonneg h]
  exact mul_le_of_le_one_right h (Real.abs_cos_le_one _)

/-- Zonal harmonics equal one in the aligned direction. -/
theorem zonal_aligned (n : ℕ) : zonal n 0 = 1 := by simp [zonal, cb_convolution]

/-- Newton potential expansion. -/
theorem zonal_generating {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (t : ℝ) :
    HasSum (fun n => zonal n t * r ^ n) (1 / √(1 - 2 * r * Real.cos t + r ^ 2)) := by
  set z : ℂ := r * Complex.exp (t * Complex.I) with hz
  have hzn : ‖z‖ = r := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0]
  have hsum : ∀ w : ℂ, ‖w‖ < 1 → Summable fun n => ‖(cb n : ℂ) * w ^ n‖ := by
    intro w hw
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg w) hw)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (cb_nonneg n)]
    exact mul_le_of_le_one_left (by positivity) (cb_le_one n)
  let A : ℂ → ℂ := fun w => ∑' n, (cb n : ℂ) * w ^ n
  have hsq : ∀ w : ℂ, ‖w‖ < 1 → A w * A w = (1 - w)⁻¹ := by
    intro w hw
    simp only [A]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hsum w hw) (hsum w hw),
      ← tsum_geometric_of_norm_lt_one hw]
    refine tsum_congr fun n => ?_
    have : ∀ p ∈ antidiagonal n, (cb p.1 : ℂ) * w ^ p.1 * ((cb p.2 : ℂ) * w ^ p.2)
        = ((cb p.1 * cb p.2 : ℝ) : ℂ) * w ^ n := by
      intro p hp
      rw [← mem_antidiagonal.1 hp, pow_add]; push_cast; ring
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← Complex.ofReal_sum, cb_convolution]
    simp
  have hconj : A (starRingEnd ℂ z) = starRingEnd ℂ (A z) := by
    simp only [A]
    rw [Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    simp
  have hzc : ‖starRingEnd ℂ z‖ < 1 := by rw [Complex.norm_conj, hzn]; exact hr
  have hz1 : ‖z‖ < 1 := by rw [hzn]; exact hr
  have hprod : A z * A (starRingEnd ℂ z) = ((‖A z‖ ^ 2 : ℝ) : ℂ) := by
    rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hden : ‖1 - z‖ ^ 2 = 1 - 2 * r * Real.cos t + r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : z.re = r * Real.cos t := by simp [hz, Complex.exp_ofReal_mul_I_re]
    have h2 : z.im = r * Real.sin t := by simp [hz, Complex.exp_ofReal_mul_I_im]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, h1, h2]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
  have hval : ‖A z‖ ^ 2 = 1 / √(1 - 2 * r * Real.cos t + r ^ 2) := by
    rw [← hden, Real.sqrt_sq (norm_nonneg _), pow_two, ← norm_mul, hsq z hz1, norm_inv, one_div]
  have hcauchy := (summable_norm_sum_mul_antidiagonal_of_summable_norm (hsum z hz1)
    (hsum _ hzc)).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hsum z hz1) (hsum _ hzc)] at hcauchy
  have hre := Complex.hasSum_re hcauchy
  have e1 : ((∑' n, (cb n : ℂ) * z ^ n) * ∑' n, (cb n : ℂ) * (starRingEnd ℂ z) ^ n).re
      = 1 / √(1 - 2 * r * Real.cos t + r ^ 2) := by
    have : (∑' n, (cb n : ℂ) * z ^ n) * ∑' n, (cb n : ℂ) * (starRingEnd ℂ z) ^ n
        = A z * A (starRingEnd ℂ z) := rfl
    rw [this, hprod, Complex.ofReal_re, hval]
  rw [e1] at hre
  have hfun : (fun n => zonal n t * r ^ n) = fun n => (∑ p ∈ antidiagonal n,
      (cb p.1 : ℂ) * z ^ p.1 * ((cb p.2 : ℂ) * (starRingEnd ℂ z) ^ p.2)).re := by
    funext n
    rw [Complex.re_sum, zonal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hcz : starRingEnd ℂ z = r * Complex.exp (-(t * Complex.I)) := by
      rw [hz, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; simp
    have hterm : (cb p.1 : ℂ) * z ^ p.1 * ((cb p.2 : ℂ) * (starRingEnd ℂ z) ^ p.2)
        = ((cb p.1 * cb p.2 * r ^ n : ℝ) : ℂ)
          * Complex.exp (((((p.1 : ℝ) - p.2) * t : ℝ) : ℂ) * Complex.I) := by
      have h1 : Complex.exp (((((p.1 : ℝ) - p.2) * t : ℝ) : ℂ) * Complex.I)
          = Complex.exp (t * Complex.I) ^ p.1 * Complex.exp (-(t * Complex.I)) ^ p.2 := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [h1, hcz, hz, mul_pow, mul_pow, ← mem_antidiagonal.1 hp, pow_add]
      push_cast; ring
    rw [hterm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    ring
  rw [hfun]
  exact hre

/-- Geometric tail from degree `p + 1`. -/
theorem geometric_tail {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (p : ℕ) :
    HasSum (fun n => r ^ (n + (p + 1))) (r ^ (p + 1) / (1 - r)) := by
  have h := (hasSum_geometric_of_lt_one hr0 hr).mul_left (r ^ (p + 1))
  rw [← div_eq_mul_inv] at h
  simpa only [pow_add, mul_comm] using h

/-- Certified remainder of the order-`p` expansion. -/
theorem zonal_truncation {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (t : ℝ) (p : ℕ) :
    |1 / √(1 - 2 * r * Real.cos t + r ^ 2) - ∑ n ∈ range (p + 1), zonal n t * r ^ n|
      ≤ r ^ (p + 1) / (1 - r) := by
  have h := (hasSum_nat_add_iff' (p + 1)).2 (zonal_generating hr0 hr t)
  rw [← h.tsum_eq, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (geometric_tail hr0 hr p) fun n => ?_
  rw [norm_mul, norm_pow, Real.norm_of_nonneg hr0, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (zonal_abs_le_one _ _)

/-- The constant is attained when source and target are aligned. -/
theorem zonal_truncation_sharp {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (p : ℕ) :
    1 / √(1 - 2 * r * Real.cos 0 + r ^ 2) - ∑ n ∈ range (p + 1), zonal n 0 * r ^ n
      = r ^ (p + 1) / (1 - r) := by
  have h := (hasSum_nat_add_iff' (p + 1)).2 (zonal_generating hr0 hr 0)
  simp only [zonal_aligned, one_mul] at h ⊢
  exact h.unique (geometric_tail hr0 hr p)

section Points
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Order-`p` far field of a unit source at `y` seen from `x`. -/
noncomputable def farField (p : ℕ) (x y : E) : ℝ :=
  ∑ n ∈ range (p + 1), zonal n (InnerProductGeometry.angle x y) * ‖y‖ ^ n / ‖x‖ ^ (n + 1)

/-- Certified far-field error for one source. -/
theorem multipole_point {x y : E} (h : ‖y‖ < ‖x‖) (p : ℕ) :
    |1 / ‖x - y‖ - farField p x y|
      ≤ 1 / ‖x‖ * ((‖y‖ / ‖x‖) ^ (p + 1) / (1 - ‖y‖ / ‖x‖)) := by
  have hx : 0 < ‖x‖ := (norm_nonneg y).trans_lt h
  set r := ‖y‖ / ‖x‖ with hr
  set t := InnerProductGeometry.angle x y with ht
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one hx).2 h
  have hy : ‖y‖ = r * ‖x‖ := by rw [hr]; field_simp
  have hd : ‖x - y‖ = ‖x‖ * √(1 - 2 * r * Real.cos t + r ^ 2) := by
    have h1 := InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle x y
    have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 * (1 - 2 * r * Real.cos t + r ^ 2) := by
      rw [pow_two, h1, ← ht, hy]; ring
    rw [← Real.sqrt_sq (norm_nonneg (x - y)), h2, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hx.le]
  have hf : farField p x y = 1 / ‖x‖ * ∑ n ∈ range (p + 1), zonal n t * r ^ n := by
    rw [farField, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← ht, hr, div_pow, pow_succ]; field_simp
  have hfac : 1 / (‖x‖ * √(1 - 2 * r * Real.cos t + r ^ 2))
        - 1 / ‖x‖ * ∑ n ∈ range (p + 1), zonal n t * r ^ n
      = 1 / ‖x‖ * (1 / √(1 - 2 * r * Real.cos t + r ^ 2)
        - ∑ n ∈ range (p + 1), zonal n t * r ^ n) := by
    rw [mul_sub, one_div_mul_one_div]
  rw [hd, hf, hfac, abs_mul, abs_of_pos (one_div_pos.2 hx)]
  exact mul_le_mul_of_nonneg_left (zonal_truncation hr0 hr1 t p) (one_div_pos.2 hx).le

/-- Cluster of sources of radius `a` seen from distance at least `R > a`. -/
theorem cluster_multipole_error {ι : Type*} (S : Finset ι) (m : ι → ℝ) (y : ι → E) {x : E}
    {a R : ℝ} (ha : 0 ≤ a) (haR : a < R) (hy : ∀ i ∈ S, ‖y i‖ ≤ a) (hx : R ≤ ‖x‖) (p : ℕ) :
    |∑ i ∈ S, m i / ‖x - y i‖ - ∑ i ∈ S, m i * farField p x (y i)|
      ≤ (∑ i ∈ S, |m i|) / R * ((a / R) ^ (p + 1) / (1 - a / R)) := by
  have hR : 0 < R := ha.trans_lt haR
  have hxp : 0 < ‖x‖ := hR.trans_le hx
  rw [← Finset.sum_sub_distrib, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have h1 : m i / ‖x - y i‖ - m i * farField p x (y i)
      = m i * (1 / ‖x - y i‖ - farField p x (y i)) := by ring
  have hq : ‖y i‖ / ‖x‖ ≤ a / R := div_le_div₀ ha (hy i hi) hR hx
  have hρ : a / R < 1 := (div_lt_one hR).2 haR
  have h2 := multipole_point (x := x) (y := y i) ((hy i hi).trans_lt (haR.trans_le hx)) p
  have h3 : 1 / ‖x‖ * ((‖y i‖ / ‖x‖) ^ (p + 1) / (1 - ‖y i‖ / ‖x‖))
      ≤ 1 / R * ((a / R) ^ (p + 1) / (1 - a / R)) := by
    apply mul_le_mul (one_div_le_one_div_of_le hR hx) _ _ (by positivity)
    · exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hq _)
        (by linarith) (by linarith)
    · exact div_nonneg (by positivity) (by linarith)
  rw [h1, abs_mul]
  calc |m i| * |1 / ‖x - y i‖ - farField p x (y i)|
      ≤ |m i| * (1 / R * ((a / R) ^ (p + 1) / (1 - a / R))) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg _)
    _ = _ := by ring
end Points

/-- Aligned inverse-square (solid-angle) kernel: exact truncation error. -/
theorem inverse_square_tail {r : ℝ} (hr : r < 1) (p : ℕ) :
    1 / (1 - r) ^ 2 - ∑ n ∈ range (p + 1), ((n : ℝ) + 1) * r ^ n
      = r ^ (p + 1) / (1 - r) * ((p + 1) + 1 / (1 - r)) := by
  have h : 1 - r ≠ 0 := by linarith
  induction p with
  | zero => simp; field_simp; ring
  | succ p ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih]; push_cast; field_simp; ring

/-- Hence no constant independent of the order works for the solid-angle kernel. -/
theorem inverse_square_no_uniform_constant {r : ℝ} (hr0 : 0 < r) (hr : r < 1) (C : ℝ) :
    ∃ p : ℕ, C * (r ^ (p + 1) / (1 - r))
      < 1 / (1 - r) ^ 2 - ∑ n ∈ range (p + 1), ((n : ℝ) + 1) * r ^ n := by
  obtain ⟨p, hp⟩ := exists_nat_gt C
  refine ⟨p, ?_⟩
  have h1 : 0 < 1 - r := by linarith
  rw [inverse_square_tail hr, mul_comm C]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have : 0 < 1 / (1 - r) := by positivity
  linarith

/-- Number of zonal/tesseral coefficients through degree `p`. -/
theorem harmonic_count (p : ℕ) : ∑ n ∈ range (p + 1), (2 * n + 1) = (p + 1) ^ 2 := by
  induction p with
  | zero => simp
  | succ p ih => rw [Finset.sum_range_succ, ih]; ring

/-- Operation count: near field plus one expansion per target beats all pairs exactly when. -/
theorem cost_crossover {N k p : ℕ} (hN : 0 < N) :
    N * (k + (p + 1) ^ 2) < N * (N - 1) ↔ k + (p + 1) ^ 2 < N - 1 :=
  Nat.mul_lt_mul_left hN

/-- Projected shadows add exactly when they do not overlap. -/
theorem shadow_additive_iff {D : Type*} [DecidableEq D] (A B : Finset D) :
    (A ∪ B).card = A.card + B.card ↔ Disjoint A B := Finset.card_union_eq_card_add_card

/-! Angular projection -/
section Projection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radially weighted projection of a density seen from `x` along direction `u`. -/
noncomputable def proj (w : ℝ → ℝ) (ρ : E → ℝ) (x u : E) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), ρ (x + r • u) * w r

/-- Dilating the density about the observer rescales the projection by `α ^ (m + 1)`. -/
theorem proj_dilation (m : ℕ) (ρ : E → ℝ) (x u : E) {α : ℝ} (hα : 0 < α) :
    proj (fun r => r ^ m) (fun y => ρ (x + α⁻¹ • (y - x))) x u
      = α ^ (m + 1) * proj (fun r => r ^ m) ρ x u := by
  have hα' := hα.ne'
  have h := MeasureTheory.integral_comp_mul_left_Ioi
    (fun r : ℝ => ρ (x + r • u) * r ^ m) 0 (inv_pos.2 hα)
  simp only [mul_zero, inv_inv, smul_eq_mul] at h
  have e : ∀ r : ℝ, ρ (x + α⁻¹ • (x + r • u - x)) * r ^ m
      = α ^ m * (ρ (x + (α⁻¹ * r) • u) * (α⁻¹ * r) ^ m) := by
    intro r
    rw [add_sub_cancel_left, smul_smul, mul_pow, inv_pow]; field_simp
  simp only [proj, e]
  rw [MeasureTheory.integral_const_mul, h]; ring

/-- Silhouette of a set seen from `x`: directions that meet it. -/
def shadow (x : E) (A : Set E) : Set E := {u | ∃ r : ℝ, 0 < r ∧ x + r • u ∈ A}

/-- The silhouette of a union is the union of the silhouettes. -/
theorem shadow_union (x : E) (A B : Set E) : shadow x (A ∪ B) = shadow x A ∪ shadow x B := by
  ext u
  simp only [shadow, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨r, hr, h | h⟩
    · exact Or.inl ⟨r, hr, h⟩
    · exact Or.inr ⟨r, hr, h⟩
  · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩)
    · exact ⟨r, hr, Or.inl h⟩
    · exact ⟨r, hr, Or.inr h⟩

/-- The silhouette is unchanged by any dilation about the observer. -/
theorem shadow_dilation (x : E) (A : Set E) {α : ℝ} (hα : 0 < α) :
    shadow x ((fun y => x + α • (y - x)) '' A) = shadow x A := by
  ext u
  simp only [shadow, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨r, hr, y, hy, h⟩
    refine ⟨α⁻¹ * r, by positivity, ?_⟩
    have h1 : r • u = α • (y - x) := by simpa using h.symm
    have : x + (α⁻¹ * r) • u = y := by
      rw [← smul_smul, h1, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]; abel
    rwa [this]
  · rintro ⟨r, hr, h⟩
    refine ⟨α * r, by positivity, _, h, ?_⟩
    rw [add_sub_cancel_left, smul_smul]

/-- Occlusion: a second body on the same ray adds nothing to the silhouette. -/
theorem shadow_occluded (x : E) {A B : Set E} {α : ℝ} (hα : 0 < α)
    (hB : B ⊆ (fun y => x + α • (y - x)) '' A) : shadow x (A ∪ B) = shadow x A := by
  rw [shadow_union, Set.union_eq_left, ← shadow_dilation x A hα]
  rintro u ⟨r, hr, h⟩
  exact ⟨r, hr, hB h⟩
end Projection
end FarField

/-! ## Pillar 5. Phase locking and wavefront schedules -/

/-! Phase locking.  `psi' = d - K sin psi`. -/
theorem lock_exists_iff {K d : ℝ} (hK : 0 < K) : (∃ ψ, d - K * Real.sin ψ = 0) ↔ |d| ≤ K := by
  constructor
  · rintro ⟨ψ, h⟩
    have : d = K * Real.sin ψ := by linarith
    rw [this, abs_mul, abs_of_pos hK]
    exact mul_le_of_le_one_right hK.le (Real.abs_sin_le_one ψ)
  · intro h
    refine ⟨Real.arcsin (d / K), ?_⟩
    rw [abs_le] at h
    rw [Real.sin_arcsin (by rw [le_div_iff₀ hK]; linarith) (by rw [div_le_iff₀ hK]; linarith)]
    field_simp; ring

/-- Strict detuning margin: the locked phase has a strictly negative linearisation. -/
theorem lock_stable {K d : ℝ} (hK : 0 < K) (h : |d| < K) :
    ∃ ψ, d - K * Real.sin ψ = 0 ∧
      HasDerivAt (fun ψ => d - K * Real.sin ψ) (-√(K ^ 2 - d ^ 2)) ψ ∧
      -√(K ^ 2 - d ^ 2) < 0 := by
  have h' := abs_lt.1 h
  have hs : Real.sin (Real.arcsin (d / K)) = d / K :=
    Real.sin_arcsin (by rw [le_div_iff₀ hK]; linarith) (by rw [div_le_iff₀ hK]; linarith)
  refine ⟨Real.arcsin (d / K), ?_, ?_, ?_⟩
  · rw [hs]; field_simp; ring
  · refine (((Real.hasDerivAt_sin _).const_mul K).const_sub d).congr_deriv ?_
    rw [Real.cos_arcsin]
    have : √(K ^ 2 - d ^ 2) = K * √(1 - (d / K) ^ 2) := by
      rw [show K ^ 2 - d ^ 2 = K ^ 2 * (1 - (d / K) ^ 2) by field_simp,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hK.le]
    rw [this]
  · have : 0 < K ^ 2 - d ^ 2 := by
      have := sq_lt_sq.2 (show |d| < |K| by rwa [abs_of_pos hK]); linarith
    simpa using Real.sqrt_pos.2 this

/-- Beyond the threshold the phase slips without bound at rate at least `d - K`. -/
theorem phase_slip {K d : ℝ} (hK : 0 < K) {ψ : ℝ → ℝ}
    (h : ∀ t, HasDerivAt ψ (d - K * Real.sin (ψ t)) t) {t : ℝ} (ht : 0 ≤ t) :
    ψ 0 + (d - K) * t ≤ ψ t := by
  have hm : Monotone fun t => ψ t - (d - K) * t := by
    have hd : ∀ t, HasDerivAt (fun t => ψ t - (d - K) * t)
        (d - K * Real.sin (ψ t) - (d - K)) t := fun t => by
      simpa using (h t).fun_sub ((hasDerivAt_id t).const_mul (d - K))
    refine monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => ?_
    rw [(hd t).deriv]
    nlinarith [Real.sin_le_one (ψ t)]
  have := hm ht
  simp only [mul_zero, sub_zero] at this
  linarith

/-- Zero detuning: exact solution, exponential in `tan (psi/2)`. -/
theorem lock_exact_solution (K c t : ℝ) :
    HasDerivAt (fun t => 2 * Real.arctan (c * Real.exp (-K * t)))
      (0 - K * Real.sin (2 * Real.arctan (c * Real.exp (-K * t)))) t := by
  have h1 : HasDerivAt (fun t => c * Real.exp (-K * t)) (c * (Real.exp (-K * t) * -K)) t := by
    have := ((hasDerivAt_id t).const_mul (-K)).exp.const_mul c
    simpa using this
  refine (h1.arctan.const_mul 2).congr_deriv ?_
  set u := c * Real.exp (-K * t) with hu
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hp : 0 < 1 + u ^ 2 := by positivity
  have hs : √(1 + u ^ 2) * √(1 + u ^ 2) = 1 + u ^ 2 := Real.mul_self_sqrt hp.le
  have e : u / √(1 + u ^ 2) * (1 / √(1 + u ^ 2)) = u / (1 + u ^ 2) := by
    rw [div_mul_div_comm, mul_one, hs]
  rw [mul_assoc 2, e]
  rw [show c * (Real.exp (-K * t) * -K) = -K * u by rw [hu]; ring]
  field_simp; ring

/-- Unidirectional chain: a travelling-wave lock exists iff every stage is within `K` of
the leader frequency, whatever the length of the chain. -/
theorem chain_lock_iff {M : ℕ} {K : ℝ} (hK : 0 < K) (ω lag : ℕ → ℝ) :
    (∃ φ0 : ℕ → ℝ, ∀ i < M,
        ω (i + 1) + K * Real.sin (φ0 i - φ0 (i + 1) - lag (i + 1)) = ω 0)
      ↔ ∀ i < M, |ω 0 - ω (i + 1)| ≤ K := by
  constructor
  · rintro ⟨φ, h⟩ i hi
    exact (lock_exists_iff hK).1 ⟨_, by linarith [h i hi]⟩
  · intro h
    have hex : ∀ i, ∃ ψ, i < M → ω 0 - ω (i + 1) - K * Real.sin ψ = 0 := fun i => by
      by_cases hi : i < M
      · obtain ⟨ψ, hψ⟩ := (lock_exists_iff hK).2 (h i hi); exact ⟨ψ, fun _ => hψ⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose ψ hψ using hex
    refine ⟨fun n => -∑ j ∈ Finset.range n, (ψ j + lag (j + 1)), fun i hi => ?_⟩
    have : -∑ j ∈ Finset.range i, (ψ j + lag (j + 1))
        - -∑ j ∈ Finset.range (i + 1), (ψ j + lag (j + 1)) - lag (i + 1) = ψ i := by
      rw [Finset.sum_range_succ]; ring
    rw [this]; linarith [hψ i hi]

/-! Wavefront and barrier schedules. `T i k` is the duration of stage `i` on wave `k`. -/
/-- Completion time of stage `i` on wave `k` when each start waits only for its own
upstream stage and its own previous wave. -/
def wave (T : ℕ → ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, 0 => T 0 0
  | i + 1, 0 => wave T i 0 + T (i + 1) 0
  | 0, k + 1 => wave T 0 k + T 0 (k + 1)
  | i + 1, k + 1 => max (wave T i (k + 1)) (wave T (i + 1) k) + T (i + 1) (k + 1)
termination_by i k => i + k

/-- Any barrier schedule `c` whose cycle `m` covers all jobs with `i + k = m` is no faster. -/
theorem wave_le_barrier {T : ℕ → ℕ → ℚ} {c : ℕ → ℚ} {M : ℕ}
    (h : ∀ i k, i < M → T i k ≤ c (i + k)) :
    ∀ i k, i < M → wave T i k ≤ ∑ m ∈ Finset.range (i + k + 1), c m := by
  intro i k
  induction i, k using wave.induct with
  | case1 => intro hi; simpa [wave] using h 0 0 hi
  | case2 i ih =>
    intro hi
    rw [wave, Finset.sum_range_succ]
    have := ih (by omega); have := h (i + 1) 0 hi
    simp only [add_zero] at *; linarith
  | case3 k ih =>
    intro hi
    rw [wave, Finset.sum_range_succ]
    have := ih hi; have := h 0 (k + 1) hi
    simp only [zero_add] at *; linarith
  | case4 i k ih1 ih2 =>
    intro hi
    rw [wave, Finset.sum_range_succ]
    have h1 := ih1 (by omega); have h2 := ih2 hi; have h3 := h (i + 1) (k + 1) hi
    have e1 : i + (k + 1) + 1 = i + 1 + (k + 1) := by ring
    have e2 : i + 1 + k + 1 = i + 1 + (k + 1) := by ring
    rw [e1] at h1; rw [e2] at h2
    have := max_le h1 h2
    linarith

/-- No schedule beats the busiest stage: wavefront time is at least each stage's work. -/
theorem wave_ge_stage_work {T : ℕ → ℕ → ℚ} (hT : ∀ i k, 0 ≤ T i k) (i k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), T i m ≤ wave T i k := by
  have hw : ∀ i k, 0 ≤ wave T i k := by
    intro i k
    induction i, k using wave.induct with
    | case1 => simpa [wave] using hT 0 0
    | case2 i ih => rw [wave]; linarith [hT (i + 1) 0]
    | case3 k ih => rw [wave]; linarith [hT 0 (k + 1)]
    | case4 i k ih1 ih2 =>
      rw [wave]; linarith [hT (i + 1) (k + 1), le_max_left (wave T i (k + 1)) (wave T (i + 1) k)]
  induction k with
  | zero =>
    cases i with
    | zero => simp [wave]
    | succ i => simp [wave]; exact hw i 0
  | succ k ih =>
    rw [Finset.sum_range_succ]
    cases i with
    | zero => rw [wave]; linarith
    | succ i =>
      rw [wave]; linarith [le_max_right (wave T i (k + 1)) (wave T (i + 1) k)]

/-- Running maximum of the stage durations. -/
def runMax (t : ℕ → ℚ) : ℕ → ℚ
  | 0 => t 0
  | i + 1 => max (runMax t i) (t (i + 1))

/-- Time-independent stage durations: exact completion time. -/
theorem wave_constant (t : ℕ → ℚ) (i k : ℕ) :
    wave (fun i _ => t i) i k = ∑ j ∈ Finset.range (i + 1), t j + k * runMax t i := by
  induction i, k using wave.induct with
  | case1 => simp [wave]
  | case2 i ih => rw [wave, ih, Finset.sum_range_succ _ (i + 1)]; simp
  | case3 k ih => rw [wave, ih]; simp [runMax]; ring
  | case4 i k ih1 ih2 =>
    rw [wave, ih1, ih2, Finset.sum_range_succ _ (i + 1), runMax]
    set S := ∑ j ∈ Finset.range (i + 1), t j
    have hk : (0 : ℚ) ≤ k := by positivity
    push_cast
    rcases le_total (runMax t i) (t (i + 1)) with h | h
    · rw [max_eq_right h, max_eq_right (by nlinarith)]; ring
    · rw [max_eq_left h, max_eq_left (by nlinarith)]; ring

/-- Constant durations: the barrier excess is a one-off, independent of the wave count. -/
theorem constant_gap (t : ℕ → ℚ) (i k : ℕ) :
    ((i + k + 1 : ℕ) : ℚ) * runMax t i - wave (fun i _ => t i) i k
      = ∑ j ∈ Finset.range (i + 1), (runMax t i - t j) := by
  rw [wave_constant, Finset.sum_sub_distrib]
  simp; ring

/-- Rotating delay: stage `i` is slow exactly on waves `k = i mod M`. -/
def spike (M : ℕ) (a b : ℚ) (i k : ℕ) : ℚ := if k % M = i then b else a

/-- Number of slow jobs any dependency path to `(i, k)` can meet. -/
def slowCount (M i k : ℕ) : ℕ := i + (k + M - i) / M

/-- Counting step along waves. -/
theorem slowCount_wave_step {M i k : ℕ} (hi : i < M) :
    slowCount M i k + (if (k + 1) % M = i then 1 else 0) ≤ slowCount M i (k + 1) := by
  have e : k + 1 + M - i = (k + M - i) + 1 := by omega
  simp only [slowCount]
  rw [e, Nat.succ_div]
  have : (k + 1) % M = i → M ∣ k + M - i + 1 := by
    intro h
    have h1 := Nat.div_add_mod (k + 1) M
    exact ⟨(k + 1) / M + 1, by rw [mul_add, mul_one]; omega⟩
  split_ifs <;> omega

/-- Counting step along stages. -/
theorem slowCount_stage_step {M i k : ℕ} (hi : i + 1 < M) :
    slowCount M i k + (if k % M = i + 1 then 1 else 0) ≤ slowCount M (i + 1) k := by
  have e : k + M - i = (k + M - (i + 1)) + 1 := by omega
  simp only [slowCount]
  rw [e, Nat.succ_div]
  have : k % M = i + 1 → ¬ M ∣ k + M - (i + 1) + 1 := by
    rintro h ⟨c, hc⟩
    have h1 := Nat.div_add_mod k M
    have h2 : M * c = M * (k / M + 1) + 1 := by rw [mul_add, mul_one]; omega
    have h3 : M ∣ 1 := (Nat.dvd_add_right (Dvd.intro _ rfl)).1 (h2 ▸ Dvd.intro _ rfl)
    have := Nat.le_of_dvd one_pos h3
    omega
  split_ifs <;> omega

/-- Wavefront time under the rotating delay. -/
theorem wave_spike_bound {M : ℕ} {a b : ℚ} (hab : a ≤ b) :
    ∀ i k, i < M →
      wave (spike M a b) i k ≤ (i + k + 1 : ℕ) * a + (b - a) * slowCount M i k := by
  have hsp : ∀ i k, spike M a b i k = a + (b - a) * (if k % M = i then 1 else 0 : ℕ) := by
    intro i k; simp only [spike]; split_ifs <;> simp
  have step : ∀ (x : ℚ) (p q e n : ℕ), p + e ≤ q → x ≤ n * a + (b - a) * p →
      x + (a + (b - a) * e) ≤ (n + 1 : ℕ) * a + (b - a) * q := by
    intro x p q e n hpq hx
    have h1 : ((p + e : ℕ) : ℚ) ≤ q := by exact_mod_cast hpq
    have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hab)
    push_cast at h2 ⊢; linarith
  intro i k
  induction i, k using wave.induct with
  | case1 =>
    intro hi
    have : slowCount M 0 0 = 1 := by simp [slowCount, Nat.div_self hi]
    rw [wave, this]; simp [spike]
  | case2 i ih =>
    intro hi
    rw [wave, hsp]
    exact step _ _ _ _ _ (slowCount_stage_step hi) (ih (by omega))
  | case3 k ih =>
    intro hi
    rw [wave, hsp]
    have := step _ _ _ _ _ (slowCount_wave_step hi) (ih hi)
    simpa [add_assoc] using this
  | case4 i k ih1 ih2 =>
    intro hi
    rw [wave, hsp, max_add]
    refine max_le ?_ ?_
    · have := step _ _ _ _ _ (slowCount_stage_step hi) (ih1 (by omega))
      rwa [show i + (k + 1) + 1 + 1 = i + 1 + (k + 1) + 1 by ring] at this
    · have := step _ _ _ _ _ (slowCount_wave_step hi) (ih2 hi)
      rwa [show i + 1 + k + 1 + 1 = i + 1 + (k + 1) + 1 by ring] at this

/-- For odd `M`, from cycle `M` on, every barrier cycle contains a slow job. -/
theorem slow_job_every_cycle {M m : ℕ} (hodd : M % 2 = 1) (hm : M ≤ m) :
    ∃ i < M, i ≤ m ∧ (m - i) % M = i := by
  have hM : 0 < M := by omega
  have h1 := Nat.div_add_mod m M
  have h2 := Nat.mod_lt m hM
  set r := m % M with hr
  set q := m / M with hq
  have hq1 : 1 ≤ q := by rw [hq]; exact (Nat.one_le_div_iff hM).2 hm
  rcases Nat.even_or_odd' r with ⟨s, hs | hs⟩
  · refine ⟨s, by omega, by omega, ?_⟩
    have : m - s = s + M * q := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨u, hu⟩ : ∃ u, M = 2 * u + 1 := ⟨M / 2, by omega⟩
    refine ⟨s + 1 + u, by omega, by omega, ?_⟩
    obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have : m - (s + 1 + u) = (s + 1 + u) + M * q' := by
      rw [hq', mul_add, mul_one] at h1; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- Rotating delay on `M` stages (odd) and `M q` waves: the barrier loses at least
`(b - a) ((M - 1) q - M)`, that is `(b - a)(1 - 1/M)` per wave in the long run. -/
theorem rotating_delay_gap {M q : ℕ} (hodd : M % 2 = 1) (hq : 1 ≤ q) {a b : ℚ}
    (hab : a ≤ b) {c : ℕ → ℚ} (hc : ∀ i k, i < M → spike M a b i k ≤ c (i + k)) :
    (b - a) * ((M - 1) * q - M) ≤
      ∑ m ∈ Finset.range (M * q + M - 1), c m - wave (spike M a b) (M - 1) (M * q - 1) := by
  have hM : 0 < M := by omega
  have hMq : M ≤ M * q := Nat.le_mul_of_pos_right M hq
  have hslow : ∀ m, M ≤ m → b ≤ c m := by
    intro m hm
    obtain ⟨i, hi, him, hs⟩ := slow_job_every_cycle hodd hm
    have := hc i (m - i) hi
    rw [show i + (m - i) = m by omega] at this
    simpa [spike, hs] using this
  have hall : ∀ m, a ≤ c m := by
    intro m
    have := hc 0 m hM
    rw [zero_add] at this
    refine le_trans ?_ this
    simp only [spike]; split_ifs <;> linarith
  have hB : M * a + (M * q - 1 : ℕ) * b ≤ ∑ m ∈ Finset.range (M * q + M - 1), c m := by
    rw [show M * q + M - 1 = M + (M * q - 1) by omega, Finset.sum_range_add]
    refine add_le_add ?_ ?_
    · simpa using Finset.card_nsmul_le_sum (Finset.range M) c a fun m _ => hall m
    · simpa using Finset.card_nsmul_le_sum (Finset.range (M * q - 1))
        (fun m => c (M + m)) b fun m _ => hslow _ (by omega)
  have hW := wave_spike_bound hab (M := M) (M - 1) (M * q - 1) (by omega)
  have hs : slowCount M (M - 1) (M * q - 1) = M - 1 + q := by
    simp only [slowCount]
    rw [show M * q - 1 + M - (M - 1) = M * q by omega, Nat.mul_div_cancel_left _ hM]
  rw [hs, show M - 1 + (M * q - 1) + 1 = M * q + M - 1 by omega] at hW
  have c1 : ((M * q - 1 : ℕ) : ℚ) = M * q - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : ((M * q + M - 1 : ℕ) : ℚ) = M * q + M - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c3 : ((M - 1 + q : ℕ) : ℚ) = M - 1 + q := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  rw [c1] at hB
  rw [c2, c3] at hW
  nlinarith

/-- Per-stage finish-before-next-start is equivalent to the duration bound.
This identity does not establish cross-stage precedence. -/
theorem static_period_iff {M : ℕ} (T : ℕ → ℕ → ℚ) (S : ℕ → ℚ) (P : ℚ) :
    (∀ i < M, ∀ k : ℕ, S i + k * P + T i k ≤ S i + (k + 1 : ℕ) * P)
      ↔ ∀ i < M, ∀ k, T i k ≤ P := by
  refine forall₂_congr fun i _ => forall_congr' fun k => ?_
  push_cast
  constructor <;> intro h <;> linarith

/-- Two-way chain of `M + 1` oscillators with edge phases `psi`: a common frequency exists
iff every cumulative detuning stays within `K`. -/
theorem bidirectional_lock_iff {M : ℕ} {K Ω : ℝ} (hK : 0 < K) (ω : ℕ → ℝ) :
    (∃ ψ : ℕ → ℝ, ∀ i ≤ M, ω i + (if i < M then K * Real.sin (ψ i) else 0)
        - (if 0 < i then K * Real.sin (ψ (i - 1)) else 0) = Ω)
      ↔ ∑ j ∈ Finset.range (M + 1), (ω j - Ω) = 0 ∧
        ∀ i < M, |∑ j ∈ Finset.range (i + 1), (ω j - Ω)| ≤ K := by
  constructor
  · rintro ⟨ψ, h⟩
    have key : ∀ i < M, ∑ j ∈ Finset.range (i + 1), (ω j - Ω) = -(K * Real.sin (ψ i)) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have := h 0 (by omega)
        simp only [hi, ite_true, lt_irrefl, ite_false, sub_zero] at this
        simp; linarith
      | succ i ih =>
        intro hi
        have h1 := h (i + 1) (by omega)
        simp only [hi, ite_true, Nat.succ_pos, Nat.add_sub_cancel] at h1
        rw [Finset.sum_range_succ, ih (by omega)]; linarith
    refine ⟨?_, fun i hi => ?_⟩
    · have h1 := h M le_rfl
      simp only [lt_irrefl, ite_false, add_zero] at h1
      rw [Finset.sum_range_succ]
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM; simp at h1 ⊢; linarith
      · have h2 := key (M - 1) (by omega)
        rw [Nat.sub_add_cancel hM] at h2
        simp only [hM, ite_true] at h1
        rw [h2]; linarith
    · rw [key i hi, abs_neg, abs_mul, abs_of_pos hK]
      exact mul_le_of_le_one_right hK.le (Real.abs_sin_le_one _)
  · rintro ⟨h0, h⟩
    set S : ℕ → ℝ := fun i => ∑ j ∈ Finset.range (i + 1), (ω j - Ω) with hS
    have hsin : ∀ i < M, K * Real.sin (Real.arcsin (-S i / K)) = -S i := by
      intro i hi
      have := abs_le.1 (h i hi)
      rw [Real.sin_arcsin (by rw [le_div_iff₀ hK]; linarith [this.2])
        (by rw [div_le_iff₀ hK]; linarith [this.1])]
      field_simp
    refine ⟨fun i => Real.arcsin (-S i / K), fun i hi => ?_⟩
    have hstep : ∀ i, S (i + 1) = S i + (ω (i + 1) - Ω) := fun i => Finset.sum_range_succ _ _
    have hS0 : S 0 = ω 0 - Ω := by simp [hS]
    have hSM : S M = 0 := h0
    rcases Nat.eq_zero_or_pos i with h1 | h1
    · subst h1
      by_cases hM : 0 < M
      · simp only [hM, ite_true, lt_irrefl, ite_false]; rw [hsin 0 hM]; linarith
      · have : M = 0 := by omega
        subst this
        simp only [lt_irrefl, ite_false]; linarith
    · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      have h2 := hsin l (by omega)
      have h3 := hstep l
      simp only [Nat.succ_pos, ite_true, Nat.add_sub_cancel]
      rw [h2]
      by_cases hM : l + 1 < M
      · simp only [hM, ite_true]; rw [hsin _ hM]; linarith
      · have : l + 1 = M := by omega
        rw [this] at h3 ⊢
        simp only [lt_irrefl, ite_false]; linarith

end AvianSync
