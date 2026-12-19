module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Finite real Schur traces and two pivots of a marked Gram matrix. -/
@[expose] public section
noncomputable section
namespace SchurGreen
open Matrix
open scoped Matrix

variable {T I U N : Type*}

def energy [Fintype T] (K : Matrix T T ℝ) (v : T → ℝ) := v ⬝ᵥ K *ᵥ v

theorem energy_nonneg [Fintype T] {K : Matrix T T ℝ} (h : K.PosSemidef) (v : T → ℝ) :
    0 ≤ energy K v := by
  simpa [energy] using h.dotProduct_mulVec_nonneg v

section Trace
variable [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
variable (A : Matrix T T ℝ) (C : Matrix T I ℝ) (D : Matrix I I ℝ)

def response := A - C * D⁻¹ * Cᵀ
def extension := fromRows (1 : Matrix T T ℝ) (-(D⁻¹ * Cᵀ))
def includeT (T I : Type*) [DecidableEq T] :=
  fromRows (1 : Matrix T T ℝ) (0 : Matrix I T ℝ)

/-- Theorem A. The upper block of the Green matrix is taken after inversion. -/
theorem schur_green_trace (hk : (fromBlocks A C Cᵀ D).PosDef) :
    let K := fromBlocks A C Cᵀ D
    let S := response A C D
    let E := extension C D
    let J := includeT T I
    S = ((K⁻¹).toBlocks₁₁)⁻¹ ∧ Jᵀ * E = 1 ∧ K * E = J * S ∧ Eᵀ * K * E = S := by
  intro K S E J
  have hd : D.PosDef := hk.submatrix (e := Sum.inr) Sum.inr_injective
  have ke : K * E = J * S := by
    dsimp [K, E, extension, J, includeT, S, response]
    rw [fromBlocks_mul_fromRows, fromRows_mul]
    simp [← Matrix.mul_assoc, mul_nonsing_inv D (isUnit_iff_isUnit_det D |>.mp hd.isUnit),
      sub_eq_add_neg]
  have je : Jᵀ * E = 1 := by simp [J, E, includeT, extension, transpose_fromRows, fromCols_mul_fromRows]
  have ej : Eᵀ * J = 1 := by simp [J, E, includeT, extension, transpose_fromRows, fromCols_mul_fromRows]
  have block : Jᵀ * K⁻¹ * J = (K⁻¹).toBlocks₁₁ := by
    generalize K⁻¹ = G
    conv => lhs; rw [← G.fromBlocks_toBlocks]
    simp [J, includeT, Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
  refine ⟨?_, je, ke, by rw [Matrix.mul_assoc, ke, ← Matrix.mul_assoc, ej, Matrix.one_mul]⟩
  apply Eq.symm
  apply inv_eq_right_inv
  rw [← block, Matrix.mul_assoc, ← ke, Matrix.mul_assoc, ← Matrix.mul_assoc K⁻¹,
    nonsing_inv_mul K ((isUnit_iff_isUnit_det K).mp hk.isUnit), Matrix.one_mul, je]

omit [DecidableEq T] in
theorem energy_split (hk : (fromBlocks A C Cᵀ D).PosDef) (v : T → ℝ) (y : I → ℝ) :
    let q := energy (response A C D) v
    let total := energy (fromBlocks A C Cᵀ D) (Sum.elim v y)
    total = q + energy D (y + (D⁻¹ * Cᵀ) *ᵥ v) ∧ q ≤ total := by
  intro q total
  have hd : D.PosDef := hk.submatrix (e := Sum.inr) Sum.inr_injective
  let := hd.isUnit.invertible
  have split : total = q + energy D (y + (D⁻¹ * Cᵀ) *ᵥ v) := by
    rw [add_comm q, add_comm y]
    simpa only [total, q, energy, response, star_trivial, conjTranspose_eq_transpose_of_trivial,
      dotProduct_mulVec] using schur_complement_eq₂₂ A C v y hd.1
  exact ⟨split, split.symm ▸ le_add_of_nonneg_right (energy_nonneg hd.posSemidef _)⟩

/- Strictness of the hidden pivot identifies the unique minimiser. -/
omit [DecidableEq T] in
theorem minimum_energy (hk : (fromBlocks A C Cᵀ D).PosDef) (v : T → ℝ) (y : I → ℝ) :
    energy (fromBlocks A C Cᵀ D) (Sum.elim v y) = energy (response A C D) v ↔
    y = -((D⁻¹ * Cᵀ) *ᵥ v) := by
  rw [(energy_split A C D hk v y).1, add_eq_left, ← add_eq_zero_iff_eq_neg]
  constructor
  · intro zero
    by_contra ne
    have hd : D.PosDef := hk.submatrix (e := Sum.inr) Sum.inr_injective
    have pos := hd.dotProduct_mulVec_pos ne
    simp only [star_trivial] at pos
    exact (ne_of_gt pos) zero
  · intro h
    simp [h, energy]
end Trace

section Mark
variable [Fintype T] [DecidableEq T] (G : Matrix T T ℝ) (v : T → ℝ) (H : ℝ)

def column := Matrix.of fun i (_ : Unit) => v i
def scalar := diagonal (fun _ : Unit => H)
def border := fromBlocks G (column v) (column v)ᴴ (scalar H)
def slack := H - energy G⁻¹ v
def residual := G - H⁻¹ • vecMulVec v v

theorem bordered_bessel (hg : G.PosDef) :
    ((border G v H).PosSemidef ↔ 0 ≤ slack G v H) ∧
    (border G v H).det = G.det * slack G v H := by
  let := hg.isUnit.invertible
  have pivot : scalar H - (column v)ᴴ * G⁻¹ * column v = scalar (slack G v H) := by
    ext i j
    cases i
    cases j
    rw [Matrix.mul_assoc]
    simp [scalar, slack, energy, Matrix.mul_apply, column, mulVec, dotProduct]
  unfold border
  constructor
  · rw [PosDef.fromBlocks₁₁ _ _ hg, pivot]
    simp [scalar, posSemidef_diagonal_iff]
  · rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv, pivot, det_unique (scalar _)]
    simp [scalar]

theorem saturation_kernel (hg : G.PosDef) (hs : slack G v H = 0) :
    border G v H *ᵥ Sum.elim (G⁻¹ *ᵥ v) (fun _ => -1) = 0 := by
  have hv : G *ᵥ G⁻¹ *ᵥ v = v := by
    rw [mulVec_mulVec, mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hg.isUnit), one_mulVec]
  have he : v ⬝ᵥ G⁻¹ *ᵥ v = H := (sub_eq_zero.mp hs).symm
  rw [border, fromBlocks_mulVec]
  funext i
  cases i with
  | inl i =>
    change (G *ᵥ G⁻¹ *ᵥ v) i + (column v *ᵥ (fun _ => -1)) i = 0
    rw [hv]
    simp [column, mulVec, dotProduct]
  | inr i =>
    change v ⬝ᵥ G⁻¹ *ᵥ v + (scalar H *ᵥ (fun _ => -1)) i = 0
    simp [he, scalar]

theorem second_pivot (hg : G.PosDef) (hp : 0 < H) :
    ((residual G v H).PosSemidef ↔ 0 ≤ slack G v H) ∧
    (residual G v H).det * H = G.det * slack G v H := by
  have hh : (scalar H).PosDef := PosDef.diagonal fun _ => hp
  let := hh.isUnit.invertible
  have pivot : G - column v * (scalar H)⁻¹ * (column v)ᴴ = residual G v H := by
    ext i j
    simp [scalar, vecMulVec, column, Matrix.mul_apply, residual, Ring.inverse_eq_inv]
    ring
  obtain ⟨psd, det⟩ := bordered_bessel G v H hg
  unfold border at psd det
  rw [PosDef.fromBlocks₂₂ _ _ hh, pivot] at psd
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv, pivot, det_unique, mul_comm] at det
  exact ⟨psd, by simpa [scalar] using det⟩

theorem determinant_ratio (hg : G.PosDef) (hp : 0 < H) :
    (residual G v H).det / G.det = slack G v H / H := by
  rw [div_eq_div_iff hg.det_pos.ne' hp.ne', mul_comm (slack G v H)]
  exact (second_pivot G v H hg hp).2
end Mark

/-- The same scalar controls both pivots of the restricted Green matrix,
with the recovered energy evaluated directly on the precision blocks. -/
theorem schur_green_information_bessel [Fintype T] [DecidableEq T]
    [Fintype I] [DecidableEq I] (A : Matrix T T ℝ) (C : Matrix T I ℝ)
    (D : Matrix I I ℝ) (hk : (fromBlocks A C Cᵀ D).PosDef)
    (v : T → ℝ) {H : ℝ} (hp : 0 < H) :
    let G := ((fromBlocks A C Cᵀ D)⁻¹).toBlocks₁₁
    let S := response A C D
    let s := H - energy S v
    G.PosDef ∧ S = G⁻¹ ∧
    ((border G v H).PosSemidef ↔ 0 ≤ s) ∧
    ((residual G v H).PosSemidef ↔ 0 ≤ s) ∧
    (border G v H).det = G.det * s ∧ (residual G v H).det * H = G.det * s ∧
    (s = 0 → border G v H *ᵥ Sum.elim (S *ᵥ v) (fun _ => -1) = 0) := by
  intro G S s
  have hg : G.PosDef := hk.inv.submatrix (e := Sum.inl) Sum.inl_injective
  have eq : S = G⁻¹ := (schur_green_trace A C D hk).1
  obtain ⟨p, d⟩ := bordered_bessel G v H hg
  obtain ⟨q, e⟩ := second_pivot G v H hg hp
  unfold s
  rw [eq]
  exact ⟨hg, rfl, p, q, d, e, saturation_kernel G v H hg⟩

/-- Squared separation in a symmetric Gram matrix. -/
def separation (G : Matrix T T ℝ) (i j : T) := G i i + G j j - 2 * G i j

/-- The hypothesis is the squared Lipschitz estimate after translating the two
observations independently by nonnegative multiples of the marked vector. -/
theorem height_rigidity (G : Matrix T T ℝ) (v h : T → ℝ) {H : ℝ} (hp : 0 < H)
    (L : ℝ) (i j : T)
    (translate : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (h i - h j)^2 ≤ L^2 * (separation G i j +
        2 * (a - b) * (v i - v j) + (a - b)^2 * H)) :
    (h i - h j)^2 ≤ L^2 * separation (residual G v H) i j ∧
    separation (residual G v H) i j = separation G i j - (v i - v j)^2 / H := by
  let t := (v i - v j) / H
  have ht : max 0 (-t) - max 0 t = -t := by
    rcases le_total 0 t with p | p
    · rw [max_eq_left (neg_nonpos.mpr p), max_eq_right p, zero_sub]
    · rw [max_eq_right (neg_nonneg.mpr p), max_eq_left p, sub_zero]
  have bound := translate _ _ (le_max_left 0 (-t)) (le_max_left 0 t)
  rw [ht] at bound
  have eq : separation (residual G v H) i j = separation G i j - (v i - v j)^2 / H := by
    simp [separation, residual, vecMulVec, div_eq_mul_inv]
    ring
  refine ⟨?_, eq⟩
  rw [eq]
  convert bound using 2
  unfold t
  field_simp
  ring

section Restrictions
variable [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]

def liftT (j : T → U) := (1 : Matrix U U ℝ).submatrix id j

omit [Fintype T] [DecidableEq T] in
theorem restrict_values (j : T → U) (x : U → ℝ) : (liftT j)ᵀ *ᵥ x = x ∘ j := by
  ext i
  simp [liftT, mulVec, dotProduct, Matrix.one_apply]

omit [Fintype T] [DecidableEq T] in
theorem restrict_gram (j : T → U) (G : Matrix U U ℝ) :
    (liftT j)ᵀ * G * liftT j = G.submatrix j j := by
  have tr : (liftT j)ᵀ = (1 : Matrix U U ℝ).submatrix j (Equiv.refl U) := by
    simp [liftT, transpose_submatrix]
  rw [tr, one_submatrix_mul]
  exact mul_submatrix_one (Equiv.refl U) j _

omit [Fintype U] [Fintype T] [DecidableEq T] [DecidableEq U] in
/-- The marked index survives every restriction. -/
theorem restrict_mark (j : T → U) {G : Matrix U U ℝ} {v : U → ℝ} {H : ℝ}
    (hm : (border G v H).PosSemidef) :
    (border (G.submatrix j j) (v ∘ j) H).PosSemidef := by
  have eq : border (G.submatrix j j) (v ∘ j) H =
      (border G v H).submatrix (Sum.map j id) (Sum.map j id) := by
    ext (i | i) (k | k) <;> rfl
  rw [eq]
  exact hm.submatrix _

theorem solve {G : Matrix U U ℝ} (hg : G.PosDef) (v : U → ℝ) :
    G *ᵥ G⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mul_nonsing_inv G ((isUnit_iff_isUnit_det G).mp hg.isUnit), one_mulVec]

/-- Nested loss: restricting the marked family from U to T increases the
slack by the Gram energy of the displacement between the two minimisers,
in the Gram norm on coefficients. The two embeddings specify T inside U
inside the original family N. -/
theorem nested_loss (u : U ↪ N) (j : T ↪ U) {G : Matrix N N ℝ} (hg : G.PosDef)
    {v : N → ℝ} {H : ℝ} (hm : (border G v H).PosSemidef) :
    let B := G.submatrix u u
    let A := B.submatrix j j
    let x := v ∘ u
    let y := x ∘ j
    let z := B⁻¹ *ᵥ x - liftT j *ᵥ A⁻¹ *ᵥ y
    0 ≤ slack B x H ∧
    slack A y H - slack B x H = energy B⁻¹ x - energy A⁻¹ y ∧
    slack A y H - slack B x H = energy B z ∧ 0 ≤ energy B z := by
  intro B A x y z
  have hb : B.PosDef := hg.submatrix u.injective
  have ha : A.PosDef := hb.submatrix j.injective
  refine ⟨(bordered_bessel B x H hb).1.mp (restrict_mark u hm), ?_, ?_,
    energy_nonneg hb.posSemidef z⟩
  · unfold slack
    ring
  let w := A⁻¹ *ᵥ y
  let a := B⁻¹ *ᵥ x
  let b := liftT j *ᵥ w
  have ba : B *ᵥ a = x := solve hb x
  have bj : (liftT j)ᵀ *ᵥ B *ᵥ b = y := by
    unfold b
    rw [mulVec_mulVec, mulVec_mulVec, restrict_gram]
    exact solve ha y
  have ortho : b ⬝ᵥ B *ᵥ b = w ⬝ᵥ y := by
    rw [← bj, dotProduct_mulVec w, vecMul_transpose]
  have cross : b ⬝ᵥ x = w ⬝ᵥ y := by
    rw [show y = (liftT j)ᵀ *ᵥ x from (restrict_values j x).symm,
      dotProduct_mulVec, vecMul_transpose]
  have sym : a ⬝ᵥ B *ᵥ b = w ⬝ᵥ y := by
    have tr : Bᵀ = B := hb.1
    rw [dotProduct_mulVec, ← mulVec_transpose, tr, ba, dotProduct_comm, cross]
  change H - y ⬝ᵥ w - (H - x ⬝ᵥ a) = (a - b) ⬝ᵥ B *ᵥ (a - b)
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, ortho, sym, ba, cross,
    dotProduct_comm a, dotProduct_comm w]
  ring
end Restrictions

/-- Thomson's square completion. For a shortest unit path flow f the
left side is precisely path length minus effective resistance. -/
theorem rayleigh_excess [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    (B : Matrix I N ℝ) (W : Matrix I I ℝ) (hw : W.PosDef)
    (hk : (Bᵀ * W * B).PosDef) (f : I → ℝ) :
    let b := Bᵀ *ᵥ f
    let G := (Bᵀ * W * B)⁻¹
    let c := f - W *ᵥ B *ᵥ G *ᵥ b
    Bᵀ *ᵥ c = 0 ∧ energy W⁻¹ f - energy G b = energy W⁻¹ c ∧
    0 ≤ energy W⁻¹ c := by
  intro b G c
  let p := G *ᵥ b
  let g := W *ᵥ B *ᵥ p
  have div : Bᵀ *ᵥ g = b := by
    unfold g
    rw [mulVec_mulVec, mulVec_mulVec]
    exact solve hk b
  have cur : W⁻¹ *ᵥ g = B *ᵥ p := by
    unfold g
    rw [mulVec_mulVec, nonsing_inv_mul W ((isUnit_iff_isUnit_det W).mp hw.isUnit), one_mulVec]
  have pair (a : I → ℝ) (ha : Bᵀ *ᵥ a = b) : a ⬝ᵥ W⁻¹ *ᵥ g = b ⬝ᵥ p := by
    rw [cur, dotProduct_mulVec, ← mulVec_transpose, ha]
  have sym : g ⬝ᵥ W⁻¹ *ᵥ f = b ⬝ᵥ p := by
    have tr : (W⁻¹)ᵀ = W⁻¹ := hw.inv.1
    rw [dotProduct_mulVec, ← mulVec_transpose, tr, dotProduct_comm, pair f rfl]
  refine ⟨?_, ?_, energy_nonneg hw.inv.posSemidef c⟩
  · change Bᵀ *ᵥ (f - g) = 0
    rw [mulVec_sub, div, show Bᵀ *ᵥ f = b from rfl, sub_self]
  · change f ⬝ᵥ W⁻¹ *ᵥ f - b ⬝ᵥ p = (f - g) ⬝ᵥ W⁻¹ *ᵥ (f - g)
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, pair f rfl, sym, pair g div]
    ring

/-! The ground is `none`. Path tables below give the distances from ground
and the distances within the remaining vertices separately. -/

def distances (r : T → ℝ) (d : Matrix T T ℝ) : Matrix (Option T) (Option T) ℝ :=
  Matrix.of fun i j => match i, j with
    | none, none => 0
    | none, some a | some a, none => r a
    | some a, some b => d a b

def resistance (G : Matrix T T ℝ) :=
  distances (fun i => G i i) (Matrix.of (separation G))

def anchor (d : Matrix (Option T) (Option T) ℝ) : Matrix T T ℝ :=
  Matrix.of fun i j => (d none (some i) + d none (some j) - d (some i) (some j)) / 2

def squareEntries (d : Matrix T T ℝ) := d.map (fun x => x^2)

def excess (G : Matrix T T ℝ) (d : Matrix (Option T) (Option T) ℝ) := d - resistance G

def point [DecidableEq T] (i : Option T) : T → ℝ :=
  match i with
  | none => 0
  | some a => Pi.single a 1

theorem pair_energy [Fintype T] [DecidableEq T] {G : Matrix T T ℝ}
    (hg : G.IsHermitian) (i j : Option T) :
    energy G (point i - point j) = resistance G i j := by
  have h (a b : T) : G b a = G a b := congrArg (fun M => M a b) (show Gᵀ = G from hg)
  cases i <;> cases j <;>
    simp [point, energy, mulVec_sub, sub_dotProduct, dotProduct_sub, resistance,
      distances, separation, mulVec_neg, mulVec_single, single_dotProduct, Matrix.col]
  rename_i a b
  rw [h a b]
  ring

/-- The pairwise bound in the residual quadratic form. The gain is optimal
among translations since the remaining cost is a square times H. -/
theorem pairwise_rigidity [Fintype T] [DecidableEq T] {G : Matrix T T ℝ} (hg : G.PosDef)
    {v : T → ℝ} {H : ℝ} (hp : 0 < H) (hm : (border G v H).PosSemidef)
    (h : T → ℝ) (L : ℝ) (i j : T)
    (translate : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (h i - h j)^2 ≤ L^2 * (separation G i j +
        2 * (a - b) * (v i - v j) + (a - b)^2 * H)) :
    let q := energy (residual G v H) (point (some i) - point (some j))
    (h i - h j)^2 ≤ L^2 * q ∧
    ∀ t : ℝ, separation G i j + 2*t*(v i - v j) + t^2*H =
      q + H * (t + (v i - v j)/H)^2 := by
  intro q
  have ps := (second_pivot G v H hg hp).1.mpr ((bordered_bessel G v H hg).1.mp hm)
  have eq : q = separation (residual G v H) i j := pair_energy ps.1 (some i) (some j)
  obtain ⟨bound, sep⟩ := height_rigidity G v h hp L i j translate
  rw [eq]
  refine ⟨bound, fun t => ?_⟩
  rw [sep]
  field_simp
  ring

/-- For a path with the specified endpoints and cost, the excess entry
is exactly the energy of its divergence-free part. -/
theorem path_excess [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    (B : Matrix I T ℝ) (W : Matrix I I ℝ) (hw : W.PosDef)
    (hk : (Bᵀ * W * B).PosDef) (d : Matrix (Option T) (Option T) ℝ)
    (i j : Option T) (f : I → ℝ) (ends : Bᵀ *ᵥ f = point i - point j)
    (cost : energy W⁻¹ f = d i j) :
    let G := (Bᵀ * W * B)⁻¹
    let c := f - W *ᵥ B *ᵥ G *ᵥ (point i - point j)
    Bᵀ *ᵥ c = 0 ∧ excess G d i j = energy W⁻¹ c ∧ 0 ≤ excess G d i j := by
  intro G c
  obtain ⟨div, eq, pos⟩ := rayleigh_excess B W hw hk f
  rw [ends] at div eq pos
  rw [cost, pair_energy hk.inv.1] at eq
  exact ⟨div, eq, pos.trans eq.ge⟩

/-- Theorem B. Linear anchoring separates the alternate route correction
from the subsequent change of units incurred by squaring. -/
theorem cycle_decomposition {G : Matrix T T ℝ} (hg : G.PosDef)
    (d : Matrix (Option T) (Option T) ℝ) :
    anchor (resistance G) = G ∧ (anchor (resistance G)).PosSemidef ∧
    anchor d = G + anchor (excess G d) ∧
    anchor (squareEntries d) = anchor d + anchor (squareEntries d - d) := by
  have eq : anchor (resistance G) = G := by
    ext i j
    simp [anchor, resistance, distances, separation]
  refine ⟨eq, eq.symm ▸ hg.posSemidef, ?_, ?_⟩
  · ext i j
    simp [anchor, excess, resistance, distances, separation]
    ring
  · ext i j
    simp [anchor]
    ring

section Examples

/-- A right inverse certifies full rank of the unit-conductance Laplacian. -/
theorem unit_green [Fintype I] [Fintype T] [DecidableEq T]
    (B : Matrix I T ℝ) (G : Matrix T T ℝ) (h : Bᵀ * B * G = 1) :
    (Bᵀ * B)⁻¹ = G ∧ G.PosDef := by
  have e := inv_eq_right_inv h
  have ps : (Bᵀ * B).PosSemidef := posSemidef_conjTranspose_mul_self B
  have hd : IsUnit ((Bᵀ * B).det * G.det) := by rw [← det_mul, h, det_one]; exact isUnit_one
  have pd := ps.posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
    (isUnit_of_mul_isUnit_left hd))
  exact ⟨e, e ▸ pd.inv⟩

def tripodPath := distances ![1,1,1] !![0,2,2; 2,0,2; 2,2,0]

theorem tripod :
    let G := ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1)⁻¹
    G.PosDef ∧ excess G tripodPath = 0 ∧ anchor tripodPath = G ∧
    energy (anchor (squareEntries tripodPath)) ![1,1,1] = -3 ∧
    (anchor (squareEntries tripodPath)).det = -4 := by
  intro G
  have g : G = 1 := by simp [G]
  rw [g]
  refine ⟨PosDef.one, ?_, ?_, ?_, ?_⟩
  · apply sub_eq_zero.mpr
    ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j)
    all_goals norm_num [tripodPath, resistance, distances, separation, Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [tripodPath, anchor, distances, Matrix.one_apply]
  · norm_num [energy, dotProduct, mulVec, Fin.sum_univ_three, anchor, squareEntries,
      tripodPath, distances]
  · norm_num [det_fin_three, anchor, squareEntries, tripodPath, distances]

def triangleB : Matrix (Fin 3) (Fin 2) ℝ := !![1,0; -1,1; 0,-1]
def trianglePath := distances ![1,1] !![0,1; 1,0]

theorem triangle :
    let G := (triangleBᵀ * triangleB)⁻¹
    G.PosDef ∧ excess G trianglePath = (1/3 : ℝ) • squareEntries trianglePath ∧
    anchor trianglePath ≠ G ∧ (anchor trianglePath).PosDef ∧
    anchor (squareEntries trianglePath) = anchor trianglePath := by
  intro G
  let g : Matrix (Fin 2) (Fin 2) ℝ := !![2/3,1/3; 1/3,2/3]
  obtain ⟨inv, pd⟩ := unit_green triangleB g (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [triangleB, g, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
        Matrix.one_apply])
  change G = g at inv
  rw [inv]
  refine ⟨pd, ?_, ?_, ?_, ?_⟩
  · ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j)
    all_goals norm_num [excess, g, trianglePath, squareEntries, resistance, distances, separation]
  · intro eq
    have := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 0 0) eq
    norm_num [anchor, trianglePath, distances, g] at this
  · have eq : anchor trianglePath = (3/2 : ℝ) • g := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [anchor, trianglePath, distances, g]
    rw [eq]
    exact pd.smul (by norm_num)
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [anchor, squareEntries, trianglePath, distances]

def squareB : Matrix (Fin 4) (Fin 3) ℝ := !![1,0,0; -1,1,0; 0,-1,1; 0,0,-1]
def squarePath := distances ![1,2,1] !![0,1,2; 1,0,1; 2,1,0]

/-- Recover unit edges from a grounded Laplacian. Its row sums give
conductances to ground. This graph records adjacency only. -/
def unitGraph [Fintype T] (K : Matrix T T ℝ) : SimpleGraph (Option T) :=
  SimpleGraph.fromRel fun i j => match i, j with
    | some a, some b => K a b < 0
    | some a, none => 0 < ∑ b, K a b
    | _, _ => False

def pathMetric [Fintype T] (K : Matrix T T ℝ) : Matrix (Option T) (Option T) ℝ :=
  Matrix.of fun i j => ((unitGraph K).dist i j : ℝ)

theorem dist_two {S : SimpleGraph T} {i j : T} (k : T)
    (ne : i ≠ j) (far : ¬ S.Adj i j) (ki : S.Adj i k) (kj : S.Adj j k) :
    (S.dist i j : ℝ) = 2 := by
  have h : S.edist i j = 2 :=
    SimpleGraph.edist_eq_two_iff.mpr ⟨ne, far, k, (S.mem_commonNeighbors).mpr ⟨ki, kj⟩⟩
  rw [SimpleGraph.dist, h]
  norm_num

theorem tripod_metric :
    pathMetric ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1) = tripodPath := by
  ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j)
  all_goals norm_num [pathMetric, tripodPath, distances]
  all_goals try apply dist_two none
  all_goals norm_num [unitGraph, SimpleGraph.fromRel_adj, Matrix.one_apply, Fin.sum_univ_three]

theorem triangle_metric : pathMetric (triangleBᵀ * triangleB) = trianglePath := by
  ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j)
  all_goals norm_num [pathMetric, trianglePath, distances]
  all_goals norm_num [unitGraph, SimpleGraph.fromRel_adj, triangleB, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_three]

theorem square_metric : pathMetric (squareBᵀ * squareB) = squarePath := by
  ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j)
  all_goals norm_num [pathMetric, squarePath, distances]
  all_goals try first
    | apply dist_two (some 0) (i := none)
    | apply dist_two (some 0) (j := none)
    | apply dist_two none
  all_goals norm_num [unitGraph, SimpleGraph.fromRel_adj, squareB, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_four]

theorem square :
    let G := (squareBᵀ * squareB)⁻¹
    G.PosDef ∧ excess G squarePath = (1/4 : ℝ) • squareEntries squarePath ∧
    (anchor squarePath).PosSemidef ∧ (anchor squarePath).det = 0 ∧
    energy (anchor (squareEntries squarePath)) ![1,-1,1] = -4 := by
  intro G
  let g : Matrix (Fin 3) (Fin 3) ℝ := !![3/4,1/2,1/4; 1/2,1,1/2; 1/4,1/2,3/4]
  obtain ⟨inv, pd⟩ := unit_green squareB g (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [squareB, g, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four,
        Matrix.one_apply])
  change G = g at inv
  rw [inv]
  refine ⟨pd, ?_, ?_, ?_, ?_⟩
  · ext (i | i) (j | j) <;> (try fin_cases i) <;> (try fin_cases j)
    all_goals norm_num [excess, g, squarePath, squareEntries, resistance, distances, separation]
  · let F : Matrix (Fin 3) (Fin 2) ℝ := !![1,0; 1,1; 0,1]
    have eq : anchor squarePath = F * Fᴴ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [F, Matrix.mul_apply, Fin.sum_univ_two, anchor, squarePath, distances]
    rw [eq]
    exact posSemidef_self_mul_conjTranspose F
  · norm_num [det_fin_three, anchor, squarePath, distances]
  · norm_num [energy, dotProduct, mulVec, Fin.sum_univ_three, anchor, squareEntries,
      squarePath, distances]

/-- Each column is a subset indicator with the last (marked) row equal to one. -/
def marked [Fintype I] (F : Matrix T I ℝ) (w : I → ℝ) [DecidableEq I] :=
  let A := fromRows F (Matrix.of (fun (_ : Unit) (_ : I) => (1 : ℝ)))
  A * diagonal w * Aᴴ

theorem marked_psd [Fintype I] [DecidableEq I] (F : Matrix T I ℝ) {w : I → ℝ}
    (hw : 0 ≤ w) : (marked F w).PosSemidef :=
  (PosSemidef.diagonal hw).mul_mul_conjTranspose_same _

def k4Precision : Matrix (Fin 3) (Fin 3) ℝ := !![3,-1,-1; -1,3,-1; -1,-1,3]
def forest : Matrix (Fin 3) (Fin 7) ℝ :=
  !![1,0,0,1,1,0,1; 0,1,0,1,0,1,1; 0,0,1,0,1,1,1]
def pairs : Matrix (Fin 3) (Fin 3) ℝ := !![1,1,0; 1,0,1; 0,1,1]

/-- Two joint Grams for the same grounded complete graph. The pair
presentation saturates the budget. The seven subsets leave slack 3/16. -/
theorem k4_presentations :
    let G := k4Precision⁻¹
    let v := ![(1/2 : ℝ),1/2,1/2]
    marked forest ![3/16,3/16,3/16,1/16,1/16,1/16,3/16] = border G v (15/16) ∧
    marked pairs ![1/4,1/4,1/4] = border G v (3/4) ∧
    slack G v (15/16) = 3/16 ∧ slack G v (3/4) = 0 ∧ (15/16 : ℝ) ≠ 3/4 := by
  intro G v
  let g : Matrix (Fin 3) (Fin 3) ℝ := !![1/2,1/4,1/4; 1/4,1/2,1/4; 1/4,1/4,1/2]
  have hg : k4Precision * g = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [g, k4Precision, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have eq : G = g := inv_eq_right_inv hg
  rw [eq]
  refine ⟨?_, ?_, ?_⟩
  · ext (i | ⟨⟩) (j | ⟨⟩) <;> (try fin_cases i) <;> (try fin_cases j)
    all_goals norm_num [marked, forest, border, column, Function.swap, vecMul, dotProduct, scalar, g, v,
      Matrix.mul_apply, Fin.sum_univ_succ, diagonal_apply]
  · ext (i | ⟨⟩) (j | ⟨⟩) <;> (try fin_cases i) <;> (try fin_cases j)
    all_goals norm_num [marked, pairs, border, column, Function.swap, vecMul, dotProduct, scalar, g, v,
      Matrix.mul_apply, Fin.sum_univ_three, diagonal_apply]
  · unfold slack
    rw [inv_eq_left_inv hg]
    norm_num [v, energy, k4Precision, mulVec, dotProduct, Fin.sum_univ_three]

end Examples
end SchurGreen
