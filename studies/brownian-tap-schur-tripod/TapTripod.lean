module

public import Mathlib

@[expose] public section

noncomputable section
/-! Ground the node at time zero. Indices start at the first positive time. -/
namespace TapTripod
open Matrix
open scoped Matrix

variable {n m : ℕ}

structure Clock (n : ℕ) where
  t : Fin n → ℝ
  pos : ∀ i, 0 < t i
  mono : StrictMono t

namespace Clock
variable (c : Clock n)

def step (i : Fin n) :=
  if h : 0 < i.val then c.t i - c.t ⟨i.val - 1, by omega⟩ else c.t i

theorem step_pos (i : Fin n) : 0 < c.step i := by
  unfold step
  split
  · exact sub_pos.mpr (c.mono (by simp only [Fin.lt_def]; omega))
  · exact c.pos i

def gram : Matrix (Fin n) (Fin n) ℝ := of fun i j => min (c.t i) (c.t j)

def prefixSum : Matrix (Fin n) (Fin n) ℝ := of fun i j => if j ≤ i then 1 else 0

def diff : Matrix (Fin n) (Fin n) ℝ :=
  1 - of fun i j => if h : 0 < i.val then
    (1 : Matrix (Fin n) (Fin n) ℝ) ⟨i.val - 1, by omega⟩ j else 0

def conductance := diffᴴ * diagonal (fun i => (c.step i)⁻¹) * diff

theorem tridiagonal (i j : Fin n) (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    c.conductance i j = 0 := by
  rw [conductance, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [mul_diagonal, conjTranspose_apply, star_trivial]
  simp only [diff, Matrix.sub_apply, of_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem dissipation (x : Fin n → ℝ) :
    x ⬝ᵥ c.conductance *ᵥ x = ∑ i, ((diff *ᵥ x) i)^2 / c.step i := by
  rw [conductance, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_conjTranspose, star_trivial, star_trivial, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec_diagonal, div_eq_mul_inv]
  ring

theorem diff_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ((diff (n := n)) * A) i j = if h : 0 < i.val then A i j - A ⟨i.val - 1, by omega⟩ j
      else A i j := by
  rw [diff, sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply]
  by_cases h : 0 < i.val <;> simp [h, Matrix.one_apply]

theorem diff_prefix : (diff (n := n)) * prefixSum = 1 := by
  ext i j
  rw [diff_apply, Matrix.one_apply]
  simp only [prefixSum, of_apply, Fin.le_def]
  split_ifs <;> first | omega | norm_num

theorem diff_gram : diff * c.gram = diagonal c.step * prefixSumᴴ := by
  ext i j
  rw [diff_apply, diagonal_mul, conjTranspose_apply, star_trivial]
  simp only [gram, prefixSum, of_apply, step]
  by_cases h : i ≤ j
  · rw [ite_eq_left h, mul_one, min_eq_left (c.mono.monotone h)]
    split
    · rw [min_eq_left (c.mono.monotone (by simp only [Fin.le_def]; omega))]
    · rfl
  · have p : 0 < i.val := by omega
    rw [ite_eq_right h, mul_zero, dite_eq_left p, min_eq_right (c.mono.monotone (by simp only [Fin.le_def]; omega)),
      min_eq_right (c.mono.monotone (by simp only [Fin.le_def]; omega)), sub_self]

theorem inverse_product : c.gram * c.conductance = 1 := by
  have ht := congrArg Matrix.conjTranspose c.diff_gram
  have hg : c.gramᴴ = c.gram := by ext; simp [gram, min_comm]
  have dd : (diagonal c.step)ᴴ = diagonal c.step := (PosDef.diagonal c.step_pos).1
  simp only [conjTranspose_mul, hg, conjTranspose_conjTranspose, dd] at ht
  rw [conductance, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ht, Matrix.mul_assoc prefixSum,
    diagonal_mul_diagonal]
  have hd : (fun i => c.step i * (c.step i)⁻¹) = fun _ => 1 :=
    funext fun i => mul_inv_cancel₀ (c.step_pos i).ne'
  rw [hd, diagonal_one, Matrix.mul_one]
  exact mul_eq_one_comm.mp diff_prefix

theorem inverse : c.gram⁻¹ = c.conductance := inv_eq_right_inv c.inverse_product

theorem positive : c.conductance.PosDef := by
  apply (PosDef.diagonal (fun i => inv_pos.mpr (c.step_pos i))).conjTranspose_mul_mul_same
  intro x y h
  have e := congrArg (prefixSum.mulVec) h
  simpa [mulVec_mulVec, mul_eq_one_comm.mp (diff_prefix (n := n))] using e

theorem gram_positive : c.gram.PosDef := by
  rw [← inv_eq_right_inv (mul_eq_one_comm.mp c.inverse_product)]
  exact c.positive.inv

def taps (f : Fin m ↪o Fin n) : Clock m :=
  ⟨c.t ∘ f, fun _ => c.pos _, c.mono.comp f.strictMono⟩

end Clock

namespace Clock
variable (c : Clock n) (f : Fin m ↪o Fin n)
open scoped Classical

abbrev Hidden := {i : Fin n // i ∉ Set.range f}

def partition : Fin m ⊕ Hidden f ≃ Fin n :=
  (Equiv.sumCongr (Equiv.ofInjective f f.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range f))

def boundary := c.conductance.submatrix f f
def coupling := c.conductance.submatrix f (Subtype.val : Hidden f → Fin n)
def interior := c.conductance.submatrix (Subtype.val : Hidden f → Fin n)
  (Subtype.val : Hidden f → Fin n)

theorem interior_positive : (c.interior f).PosDef :=
  c.positive.submatrix Subtype.val_injective

def response := c.boundary f - c.coupling f * (c.interior f)⁻¹ * (c.coupling f)ᴴ

theorem blocks :
    c.conductance.submatrix (partition f) (partition f) =
      fromBlocks (c.boundary f) (c.coupling f) (c.coupling f)ᴴ (c.interior f) := by
  have h : (c.coupling f)ᴴ =
      c.conductance.submatrix (Subtype.val : Hidden f → Fin n) f := by
    rw [coupling, conjTranspose_submatrix, c.positive.isHermitian.eq]
  rw [h]
  ext (i | i) (j | j) <;> rfl

/-- Eliminate the hidden rows of K G = 1, including any free tail. -/
theorem tap : c.response f = (c.taps f).conductance := by
  let P := partition f
  let G := c.gram.submatrix P P
  have h := submatrix_mul_equiv c.conductance c.gram P P P
  rw [mul_eq_one_comm.mp c.inverse_product, submatrix_one_equiv, c.blocks f,
    ← fromBlocks_toBlocks (c.gram.submatrix P P), fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h
  let := (c.interior_positive f).isUnit.invertible
  have he : (c.coupling f)ᴴ * G.toBlocks₁₁ = -(c.interior f * G.toBlocks₂₁) :=
    eq_neg_of_add_eq_zero_left h.2.2.1
  rw [← inverse]
  symm
  apply inv_eq_left_inv
  change c.response f * G.toBlocks₁₁ = 1
  rw [response, sub_mul, Matrix.mul_assoc _ (c.coupling f)ᴴ, he, Matrix.mul_neg,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (c.interior f)⁻¹, Matrix.nonsing_inv_mul _ (isUnit_det_of_invertible _),
    Matrix.mul_one, sub_neg_eq_add]
  exact h.1

theorem tap_inverse : c.response f = (c.taps f).gram⁻¹ ∧
    c.response f * (c.taps f).gram = 1 := by
  rw [tap, inverse]
  exact ⟨rfl, mul_eq_one_comm.mp (c.taps f).inverse_product⟩

def energy (x : Fin m → ℝ) (y : Hidden f → ℝ) :=
  (Sum.elim x y) ⬝ᵥ c.conductance.submatrix (partition f) (partition f) *ᵥ Sum.elim x y

theorem minimum_energy (x : Fin m → ℝ) :
    IsLeast (Set.range (c.energy f x)) (x ⬝ᵥ (c.taps f).conductance *ᵥ x) := by
  let := (c.interior_positive f).isUnit.invertible
  let z := ((c.interior f)⁻¹ * (c.coupling f)ᴴ) *ᵥ x
  have h (y : Hidden f → ℝ) : c.energy f x y =
      (z + y) ⬝ᵥ (c.interior f) *ᵥ (z + y) + x ⬝ᵥ (c.taps f).conductance *ᵥ x := by
    rw [energy, blocks, ← tap, response]
    simpa only [star_trivial, ← dotProduct_mulVec] using
      schur_complement_eq₂₂ (c.boundary f) (c.coupling f) x y (c.interior_positive f).1
  refine ⟨⟨-z, by simp [h]⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [h]
  apply le_add_of_nonneg_left
  simpa using (c.interior_positive f).posSemidef.dotProduct_mulVec_nonneg (z + y)

/-- The scalar Schur test with the Gram block first. -/
theorem bordered_psd_iff (v : Fin n → ℝ) (H : ℝ) :
    0 ≤ H - v ⬝ᵥ c.gram⁻¹ *ᵥ v ↔
      (fromBlocks c.gram (of fun i (_ : Unit) => v i) (of fun i (_ : Unit) => v i)ᴴ
        (of fun _ _ : Unit => H)).PosSemidef := by
  let := c.gram_positive.isUnit.invertible
  rw [c.gram_positive.fromBlocks₁₁]
  have e : (of fun _ _ : Unit => H) - (of fun i (_ : Unit) => v i)ᴴ * c.gram⁻¹ * (of fun i (_ : Unit) => v i) =
      diagonal (fun _ : Unit => H - v ⬝ᵥ c.gram⁻¹ *ᵥ v) := by
    ext i j
    simp [Matrix.mul_assoc, Matrix.mul_apply, dotProduct, mulVec]
  rw [e, posSemidef_diagonal_iff]
  simp

end Clock

namespace Tripod

def starPath (r : Fin 4 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  of fun i j => if i = j then 0 else r i + r j

def path := starPath ![0, 1, 1, 1]

theorem metric :
    (∀ i j, path i j = 0 ↔ i = j) ∧ (∀ i j, path i j = path j i) ∧
    (∀ i j k, path i k ≤ path i j + path j k) ∧ (∀ i j, 0 ≤ path i j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel
  · intro i j; fin_cases i <;> fin_cases j <;> decide +kernel

def kernel : Matrix (Fin 3) (Fin 3) ℝ := of fun i j =>
  ((path i.succ 0 : ℝ)^2 + (path j.succ 0 : ℝ)^2 - (path i.succ j.succ : ℝ)^2) / 2

theorem kernel_eq : kernel = !![1,-1,-1; -1,1,-1; -1,-1,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [kernel, path, starPath, Fin.succ]

theorem negative :
    (1 : Fin 3 → ℝ) ⬝ᵥ kernel *ᵥ 1 = -3 ∧ kernel.det = -4 := by
  rw [kernel_eq]
  norm_num [det_fin_three, dotProduct, mulVec, Fin.sum_univ_succ]

theorem obstruction : ¬ kernel.PosSemidef := by
  intro h
  have e := h.dotProduct_mulVec_nonneg 1
  rw [star_trivial, negative.1] at e
  norm_num at e

theorem no_embedding {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Fin 4 → E) (h : ∀ i j, dist (p i) (p j) = (path i j : ℝ)) : False := by
  let v := fun i : Fin 3 => p i.succ - p 0
  apply obstruction
  have e : kernel = Matrix.gram ℝ v := by
    ext i j
    change _ = inner ℝ (v i) (v j)
    rw [kernel, of_apply, ← h, ← h, ← h, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have a := norm_sub_sq_real (v i) (v j)
    unfold v at *
    rw [sub_sub_sub_cancel_right] at a
    linarith
  rw [e]
  exact posSemidef_gram ℝ v

def cayley (d2 : Matrix (Fin 4) (Fin 4) ℚ) : Matrix (Fin 5) (Fin 5) ℚ :=
  of fun i j => Fin.cases (Fin.cases 0 (fun _ => 1) j)
    (fun a => Fin.cases 1 (fun b => d2 a b) j) i

def resistance := starPath ![0, 1, 1/2, 1/3]

set_option maxHeartbeats 4000000 in
theorem determinants :
    (cayley resistance).det = 4/3 ∧ (cayley (path.map (· ^ 2))).det = -32 := by
  simp only [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, det_isEmpty]
  decide +kernel

end Tripod
end TapTripod
