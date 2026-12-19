/-
DazeContinuumSeam.lean
Kernel-checked statements at the seam between the continuum tripod and
Schur–Green structures and the DAZE package (paper eqs. (3.4), (3.5), (8.12),
(8.25)–(8.28), (10.3)), together with the Henriksson local factor `P t X`.
Standalone: imports Mathlib only. All proofs complete.
-/
import Mathlib

open Complex Matrix
open scoped ComplexConjugate

noncomputable section
namespace DazeContinuumSeam

/-! ## 1. Dissipative Schur inlet (dimension-free)

`M x = f • e0` with inlet `⟪x, e0⟫ = 1` is the fixed-inlet Schur state (paper (8.27)).
For a strictly dissipative `M` the Schur scalar equals the form value on the inlet state,
so it inherits the strict sign and cannot vanish. -/

theorem dissipative_inlet_scalar {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M : E →ₗ[ℂ] E) (hM : ∀ x : E, x ≠ 0 → (inner ℂ x (M x)).im < 0)
    {x e0 : E} {f : ℂ} (hx : M x = f • e0) (h1 : inner ℂ x e0 = 1) :
    f = inner ℂ x (M x) ∧ f.im < 0 ∧ f ≠ 0 := by
  have hf : f = inner ℂ x (M x) := by rw [hx, inner_smul_right, h1, mul_one]
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at h1
  have him : f.im < 0 := by rw [hf]; exact hM x hx0
  refine ⟨hf, him, ?_⟩
  rintro rfl
  simp at him

/-- If the inlet scalar factors as `E0 * bstar` (paper Theorem 9.2 / (9.32)), strict
dissipativity forces `bstar ≠ 0`.  Contrapositive of `schur_inlet_zero_division_obstruction`. -/
theorem dissipative_inlet_forces_seam_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (M : E →ₗ[ℂ] E)
    (hM : ∀ x : E, x ≠ 0 → (inner ℂ x (M x)).im < 0)
    {x e0 : E} {E0 bstar : ℂ} (hx : M x = (E0 * bstar) • e0) (h1 : inner ℂ x e0 = 1) :
    bstar ≠ 0 :=
  right_ne_zero_of_mul (dissipative_inlet_scalar M hM hx h1).2.2

/-- Every eigenvalue of a strictly dissipative operator has negative imaginary part.
In particular the spectrum is not closed under conjugation, so no pseudo-Hermitian
(PT–Krein) intertwiner `η M = M† η` with invertible `η` can exist in finite dimension. -/
theorem dissipative_eigenvalue_im_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (M : E →ₗ[ℂ] E) (hM : ∀ x : E, x ≠ 0 → (inner ℂ x (M x)).im < 0)
    {x : E} {μ : ℂ} (hx0 : x ≠ 0) (hx : M x = μ • x) : μ.im < 0 := by
  have h := hM x hx0
  rw [hx, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
  have hc : ((‖x‖ : ℂ)) ^ 2 = ((‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have h2 : μ.im * ‖x‖ ^ 2 < 0 := by
    have h3 : (μ * ((‖x‖ ^ 2 : ℝ) : ℂ)).im = μ.im * ‖x‖ ^ 2 := by
      rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
    rw [← h3, ← hc]
    exact h
  rcases lt_or_ge μ.im 0 with hlt | hge
  · exact hlt
  · have := mul_nonneg hge hpos.le
    linarith

/-! ## 2. The finite prime cut: `M = diag(b) − Q` with `Q` Hermitian -/

theorem im_form_diagonal_sub_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℂ) (Q : Matrix ι ι ℂ) (hQ : Q.IsHermitian) (x : ι → ℂ) :
    (star x ⬝ᵥ (Matrix.diagonal b - Q) *ᵥ x).im = ∑ i, (b i).im * Complex.normSq (x i) := by
  have hq : (star x ⬝ᵥ Q *ᵥ x).im = 0 := hQ.im_star_dotProduct_mulVec_self x
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im, hq, sub_zero]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : star (x i) * (b i * x i) = b i * ((Complex.normSq (x i) : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [Complex.star_def]
    ring
  rw [h]
  simp [Complex.mul_im]

/-- Paper (8.25) on a finite cut: negative imaginary diagonal, Hermitian `Q` ⇒ strict
dissipativity of the form, for every nonzero vector. -/
theorem diagonal_sub_hermitian_dissipative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℂ) (hb : ∀ i, (b i).im < 0) (Q : Matrix ι ι ℂ) (hQ : Q.IsHermitian)
    {x : ι → ℂ} (hx : x ≠ 0) :
    (star x ⬝ᵥ (Matrix.diagonal b - Q) *ᵥ x).im < 0 := by
  rw [im_form_diagonal_sub_hermitian b Q hQ x]
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  have hle : ∀ i ∈ Finset.univ, (b i).im * Complex.normSq (x i) ≤ 0 := fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (hb i).le (Complex.normSq_nonneg _)
  have hlt : (b j).im * Complex.normSq (x j) < 0 :=
    mul_neg_of_neg_of_pos (hb j) (Complex.normSq_pos.mpr hj)
  exact Finset.sum_neg' hle ⟨j, Finset.mem_univ j, hlt⟩

/-- The finite Schur inlet never decouples off the line: a kernel vector of
`diag(b) − Q` is zero as soon as every `b i` has negative imaginary part. -/
theorem finite_inlet_kernel_trivial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℂ) (hb : ∀ i, (b i).im < 0) (Q : Matrix ι ι ℂ) (hQ : Q.IsHermitian)
    (x : ι → ℂ) (hk : (Matrix.diagonal b - Q) *ᵥ x = 0) : x = 0 := by
  by_contra hx
  have h := diagonal_sub_hermitian_dissipative b hb Q hQ hx
  rw [hk] at h
  simp at h

/-- Matrix form of the inlet theorem: `(diag b − Q) x = f • e₀`, `x i₀ = 1` ⇒
`f = x† (diag b − Q) x`, `Im f = Σ Im(bᵢ)|xᵢ|² < 0`, `f ≠ 0`. -/
theorem finite_inlet_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℂ) (hb : ∀ i, (b i).im < 0) (Q : Matrix ι ι ℂ) (hQ : Q.IsHermitian)
    (x : ι → ℂ) (i0 : ι) (f : ℂ)
    (hinlet : (Matrix.diagonal b - Q) *ᵥ x = f • Pi.single i0 (1 : ℂ)) (h1 : x i0 = 1) :
    f.im = ∑ i, (b i).im * Complex.normSq (x i) ∧ f.im < 0 ∧ f ≠ 0 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h1
  have hform : star x ⬝ᵥ (Matrix.diagonal b - Q) *ᵥ x = f := by
    rw [hinlet, dotProduct_smul, dotProduct_single, Pi.star_apply, h1]
    simp
  have him := im_form_diagonal_sub_hermitian b Q hQ x
  rw [hform] at him
  have hneg := diagonal_sub_hermitian_dissipative b hb Q hQ hx
  rw [hform] at hneg
  refine ⟨him, hneg, ?_⟩
  rintro rfl
  simp at hneg

/-! ## 3. Cayley dilation law for the Julia cell

Paper (3.4), (8.12): the Cayley transform turns the Möbius reflection
`Θ = (z − r)/(1 − r z)` into multiplication by `κ = (1 − r)/(1 + r)`. -/

theorem cayley_julia_dilation (r : ℝ) (hr : r ≠ -1) (z : ℂ) (hz : z ≠ 1)
    (hden : 1 - (r : ℂ) * z ≠ 0) :
    -Complex.I * (1 + (z - r) / (1 - r * z)) / (1 - (z - r) / (1 - r * z)) =
      (((1 - r) / (1 + r) : ℝ) : ℂ) * (-Complex.I * (1 + z) / (1 - z)) := by
  have h1 : (1 : ℂ) + r ≠ 0 := by
    intro h
    apply hr
    have : ((1 + r : ℝ) : ℂ) = 0 := by push_cast; exact h
    have h2 : (1 + r : ℝ) = 0 := by exact_mod_cast this
    linarith
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hp : 1 + (z - r) / (1 - r * z) = (1 - r) * (1 + z) / (1 - r * z) := by
    rw [eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]
    ring
  have hm : 1 - (z - r) / (1 - r * z) = (1 + r) * (1 - z) / (1 - r * z) := by
    rw [eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
    ring
  rw [hp, hm, ← mul_div_assoc, div_div_div_cancel_right₀ hden]
  push_cast
  rw [div_eq_iff (mul_ne_zero h1 h2)]
  have e1 : ((1 : ℂ) - r) / (1 + r) * (1 + r) = 1 - r := div_mul_cancel₀ _ h1
  have e2 : (-Complex.I * (1 + z)) / (1 - z) * (1 - z) = -Complex.I * (1 + z) :=
    div_mul_cancel₀ _ h2
  calc -Complex.I * ((1 - r) * (1 + z))
      = (((1 : ℂ) - r) / (1 + r) * (1 + r)) *
          ((-Complex.I * (1 + z)) / (1 - z) * (1 - z)) := by rw [e1, e2]; ring
    _ = (1 - (r : ℂ)) / (1 + r) * (-Complex.I * (1 + z) / (1 - z)) * ((1 + r) * (1 - z)) := by
        ring

/-- Poisson form of the dissipative part of the bare delay: `Im(−i(1+z)/(1−z)) =
−(1−|z|²)/|1−z|²`. Its sign is the sign of `|z| − 1`. -/
theorem cayley_im_poisson (z : ℂ) (hz : z ≠ 1) :
    (-Complex.I * (1 + z) / (1 - z)).im = -(1 - Complex.normSq z) / Complex.normSq (1 - z) := by
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hn : Complex.normSq (1 - z) ≠ 0 := (Complex.normSq_pos.mpr h2).ne'
  rw [Complex.div_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.sub_re, Complex.sub_im]
  have hns : Complex.normSq (1 - z) = (1 - z.re) * (1 - z.re) + z.im * z.im := by
    simp [Complex.normSq_apply]
  have hnz : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
  rw [hns] at hn ⊢
  rw [hnz]
  field_simp
  ring

/-! ## 4. Star four-point obstruction for arbitrary positive arms

Generalises the continuum tripod obstruction from unit arms to any
positive arm lengths; specialises to arms `log p`. -/

/-- Polarised squared path distances of a star with centre `o` and arms `ℓ i`. -/
def starKernel (ℓ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = j then ℓ i ^ 2 else -(ℓ i * ℓ j)

theorem starKernel_energy (ℓ : Fin 3 → ℝ) (hℓ : ∀ i, ℓ i ≠ 0) :
    (fun i => (ℓ i)⁻¹) ⬝ᵥ starKernel ℓ *ᵥ (fun i => (ℓ i)⁻¹) = -3 := by
  have h0 := hℓ 0
  have h1 := hℓ 1
  have h2 := hℓ 2
  simp only [starKernel, dotProduct, mulVec, Fin.sum_univ_three, Matrix.of_apply]
  simp
  field_simp
  ring

theorem starKernel_det (ℓ : Fin 3 → ℝ) :
    (starKernel ℓ).det = -4 * (ℓ 0 * ℓ 1 * ℓ 2) ^ 2 := by
  simp [starKernel, Matrix.det_fin_three]
  ring

theorem starKernel_not_posSemidef (ℓ : Fin 3 → ℝ) (hℓ : ∀ i, ℓ i ≠ 0) :
    ¬ (starKernel ℓ).PosSemidef := by
  intro h
  have e := h.dotProduct_mulVec_nonneg (fun i => (ℓ i)⁻¹)
  rw [star_trivial, starKernel_energy ℓ hℓ] at e
  norm_num at e

/-- No centre plus three leaves at path distances `ℓ i` (leaf–leaf distance `ℓ i + ℓ j`)
embeds isometrically in a real inner product space. -/
theorem star_no_embedding {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ℓ : Fin 3 → ℝ) (hℓ : ∀ i, 0 < ℓ i) (o : E) (p : Fin 3 → E)
    (ho : ∀ i, dist (p i) o = ℓ i)
    (hp : ∀ i j, i ≠ j → dist (p i) (p j) = ℓ i + ℓ j) : False := by
  let v := fun i : Fin 3 => p i - o
  apply starKernel_not_posSemidef ℓ (fun i => (hℓ i).ne')
  have e : starKernel ℓ = Matrix.gram ℝ v := by
    ext i j
    change _ = inner ℝ (v i) (v j)
    have a := norm_sub_sq_real (v i) (v j)
    have hi : ‖v i‖ = ℓ i := by rw [← ho i, dist_eq_norm]
    have hj : ‖v j‖ = ℓ j := by rw [← ho j, dist_eq_norm]
    have hd : v i - v j = p i - p j := by simp [v]
    rw [hd, hi, hj] at a
    by_cases hij : i = j
    · subst hij
      simp only [starKernel, Matrix.of_apply, ↓reduceIte]
      rw [real_inner_self_eq_norm_sq, hi]
    · simp only [starKernel, Matrix.of_apply, hij, ↓reduceIte]
      have hn : ‖p i - p j‖ = ℓ i + ℓ j := by rw [← hp i j hij, dist_eq_norm]
      rw [hn] at a
      nlinarith [a]
  rw [e]
  exact Matrix.posSemidef_gram ℝ v

/-- Specialisation: three primes at logarithmic heights cannot be the leaves of an
isometrically embedded metric star. -/
theorem prime_log_star_no_embedding {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : Fin 3 → ℕ) (hq : ∀ i, (q i).Prime) (o : E) (p : Fin 3 → E)
    (ho : ∀ i, dist (p i) o = Real.log (q i))
    (hp : ∀ i j, i ≠ j → dist (p i) (p j) = Real.log (q i) + Real.log (q j)) : False :=
  star_no_embedding (fun i => Real.log (q i))
    (fun i => Real.log_pos (by exact_mod_cast (hq i).one_lt)) o p ho hp

/-! ## 5. Henriksson's local factor is a closed one-cell Julia return -/

/-- Henriksson local factor `P t X`. -/
def P (t : ℝ) (X : ℂ) : ℂ := 1 - t * X - X ^ 24 * (X - t)

theorem P_closed_return (t : ℝ) (X : ℂ) (h : 1 - (t : ℂ) * X ≠ 0) :
    P t X = (1 - t * X) * (1 - X ^ 24 * ((X - t) / (1 - t * X))) := by
  unfold P
  field_simp

/-- A root of `P t` away from the pivot is exactly a fixed point of the closed return
`X ↦ X²⁴ Θ_t(X)`. -/
theorem P_root_iff_return_fixed (t : ℝ) (X : ℂ) (h : 1 - (t : ℂ) * X ≠ 0) :
    P t X = 0 ↔ X ^ 24 * ((X - t) / (1 - t * X)) = 1 := by
  rw [P_closed_return t X h, mul_eq_zero]
  constructor
  · rintro (h0 | h0)
    · exact absurd h0 h
    · exact (sub_eq_zero.mp h0).symm
  · intro h1
    right
    rw [h1, sub_self]

/-- The conservative cell `[[−t, d], [d, t]]`, `d² = 1 − t²`, has integer entries only in the
degenerate cases: transparent (`t = 0`) or totally reflecting (`t = ±1`). -/
theorem integral_cell_iff (t : ℤ) : (∃ d : ℤ, d ^ 2 = 1 - t ^ 2) ↔ t = -1 ∨ t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨d, hd⟩
    have h1 : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg d]
    have h2 : -1 ≤ t := by nlinarith
    have h3 : t ≤ 1 := by nlinarith
    omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩

end DazeContinuumSeam

#print axioms DazeContinuumSeam.dissipative_inlet_scalar
#print axioms DazeContinuumSeam.dissipative_inlet_forces_seam_ne_zero
#print axioms DazeContinuumSeam.dissipative_eigenvalue_im_neg
#print axioms DazeContinuumSeam.im_form_diagonal_sub_hermitian
#print axioms DazeContinuumSeam.diagonal_sub_hermitian_dissipative
#print axioms DazeContinuumSeam.finite_inlet_kernel_trivial
#print axioms DazeContinuumSeam.finite_inlet_scalar
#print axioms DazeContinuumSeam.cayley_julia_dilation
#print axioms DazeContinuumSeam.cayley_im_poisson
#print axioms DazeContinuumSeam.starKernel_energy
#print axioms DazeContinuumSeam.starKernel_det
#print axioms DazeContinuumSeam.starKernel_not_posSemidef
#print axioms DazeContinuumSeam.star_no_embedding
#print axioms DazeContinuumSeam.prime_log_star_no_embedding
#print axioms DazeContinuumSeam.P_closed_return
#print axioms DazeContinuumSeam.P_root_iff_return_fixed
#print axioms DazeContinuumSeam.integral_cell_iff
