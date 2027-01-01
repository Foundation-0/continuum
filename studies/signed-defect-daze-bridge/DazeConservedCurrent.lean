/-
DazeConservedCurrent.lean
Lean 4 formalization of the DAZE local conserved-current confinement layer,
the Julia-cell Möbius defect identity, and the Schur-inlet zero-division obstruction.
Extends the finite Cayley–scattering algebra with the half-density
Mellin mode z_p = p^{1/2-s}. All proofs complete.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.InfiniteSum.Order
open Complex Real Finset
open scoped ComplexConjugate
noncomputable section

/-! ## 1. Half-density norm rigidity: ‖p^{1/2-s}‖ = 1 ↔ re s = 1/2 -/

theorem half_density_norm_eq_one_iff {p : ℝ} (hp : 1 < p) (s : ℂ) :
    ‖(p : ℂ) ^ ((1 / 2 : ℂ) - s)‖ = 1 ↔ s.re = 1 / 2 := by
  have hp0 : 0 < p := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp0]
  have hre : (((1 / 2 : ℂ) - s)).re = 1 / 2 - s.re := by simp
  rw [hre]
  constructor
  · intro h
    by_contra! hne
    have hne' : 1 / 2 - s.re ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    rcases lt_or_gt_of_ne hne' with hneg | hpos
    · have hlt := Real.rpow_lt_rpow_of_exponent_lt hp hneg
      rw [Real.rpow_zero p] at hlt
      linarith
    · have hlt := Real.rpow_lt_rpow_of_exponent_lt hp hpos
      rw [Real.rpow_zero p] at hlt
      linarith
  · intro h
    have hz : 1 / 2 - s.re = 0 := by linarith
    rw [hz, Real.rpow_zero p]

theorem half_density_norm_lt_one_iff {p : ℝ} (hp : 1 < p) (s : ℂ) :
    ‖(p : ℂ) ^ ((1 / 2 : ℂ) - s)‖ < 1 ↔ 1 / 2 < s.re := by
  have hp0 : 0 < p := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp0]
  have hre : (((1 / 2 : ℂ) - s)).re = 1 / 2 - s.re := by simp
  rw [hre]
  constructor
  · intro h
    by_contra! hle
    have hnonneg : (0 : ℝ) ≤ 1 / 2 - s.re := by linarith
    have hge : (1 : ℝ) ≤ p ^ (1 / 2 - s.re) := by
      calc
        (1 : ℝ) = p ^ (0 : ℝ) := by simp
        _ ≤ p ^ (1 / 2 - s.re) := Real.rpow_le_rpow_of_exponent_le hp.le hnonneg
    linarith
  · intro h
    have hneg : 1 / 2 - s.re < (0 : ℝ) := by linarith
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hp hneg
    simpa [Real.rpow_zero] using hlt

theorem half_density_norm_gt_one_iff {p : ℝ} (hp : 1 < p) (s : ℂ) :
    1 < ‖(p : ℂ) ^ ((1 / 2 : ℂ) - s)‖ ↔ s.re < 1 / 2 := by
  have hp0 : 0 < p := by linarith
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hp0]
  have hre : (((1 / 2 : ℂ) - s)).re = 1 / 2 - s.re := by simp
  rw [hre]
  constructor
  · intro h
    by_contra! hle
    have hle' : 1 / 2 - s.re ≤ (0 : ℝ) := by linarith
    have hle'' : p ^ (1 / 2 - s.re) ≤ p ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hp.le hle'
    have hone : p ^ (0 : ℝ) = 1 := by simp
    rw [hone] at hle''
    linarith
  · intro h
    have hpos : (0 : ℝ) < 1 / 2 - s.re := by linarith
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hp hpos
    simpa [Real.rpow_zero] using hlt

/-! ## 2. Julia-cell Möbius defect identity -/

theorem julia_cell_mobius_defect {r : ℝ} (_hr : r ∈ Set.Ioo (-1 : ℝ) 1) (z : ℂ)
    (hden : 1 - (r : ℂ) * z ≠ 0) :
    1 - ‖(z - (r : ℂ)) / (1 - (r : ℂ) * z)‖ ^ 2 =
      (1 - r ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (r : ℂ) * z‖ ^ 2 := by
  have hkey : Complex.normSq (1 - (r : ℂ) * z) - Complex.normSq (z - (r : ℂ)) =
      (1 - r ^ 2) * (1 - Complex.normSq z) := by
    have h1 : Complex.normSq (1 - (r : ℂ) * z) =
        (1 - r * z.re) * (1 - r * z.re) + (r * z.im) * (r * z.im) := by
      simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    have h2 : Complex.normSq (z - (r : ℂ)) =
        (z.re - r) * (z.re - r) + z.im * z.im := by
      simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im]
    have h3 : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
    rw [h1, h2, h3]
    ring
  have hden_norm : ‖1 - (r : ℂ) * z‖ ≠ 0 := norm_ne_zero_iff.mpr hden
  have hden_sq_ne : ‖1 - (r : ℂ) * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 hden_norm
  have hkey_norm : ‖1 - (r : ℂ) * z‖ ^ 2 - ‖z - (r : ℂ)‖ ^ 2 =
      (1 - r ^ 2) * (1 - ‖z‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    exact hkey
  rw [norm_div, div_pow]
  set B := ‖1 - (r : ℂ) * z‖ ^ 2 with hBdef
  have hBne : B ≠ 0 := by rw [hBdef]; exact hden_sq_ne
  set A := ‖z - (r : ℂ)‖ ^ 2 with hAdef
  set C := (1 - r ^ 2) * (1 - ‖z‖ ^ 2) with hCdef
  field_simp [hBne]
  rw [hBdef, hAdef, hCdef]
  exact hkey_norm

/-- Specialization to the DAZE half-density cell `r = p^{-1/2}`, `z = p^{1/2-s}`,
recovering the defect `(1 - p⁻¹)(1 - p^{1-2σ}) / ‖1 - p^{-s}‖²`. -/
theorem julia_cell_half_density_defect {p : ℝ} (hp : 1 < p) (s : ℂ)
    (hden : 1 - (p : ℂ) ^ (-s) ≠ 0) :
    let r : ℝ := p ^ (-(1 / 2 : ℝ));
    let z : ℂ := (p : ℂ) ^ ((1 / 2 : ℂ) - s);
    1 - ‖(z - (r : ℂ)) / (1 - (r : ℂ) * z)‖ ^ 2 =
      (1 - p ^ (-1 : ℝ)) * (1 - p ^ (1 - 2 * s.re)) / ‖1 - (p : ℂ) ^ (-s)‖ ^ 2 := by
  intro r z
  have hp0 : 0 < p := by linarith
  have hp_ne_zero : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  have hrpos : 0 < r := Real.rpow_pos_of_pos hp0 _
  have hr_lt_one : r < 1 := by
    dsimp [r]
    have h := Real.rpow_lt_rpow_of_exponent_lt hp (by norm_num : (-(1 / 2 : ℝ)) < (0 : ℝ))
    simpa [Real.rpow_zero] using h
  have hr_mem : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, hr_lt_one⟩
  have hrz : (r : ℂ) * z = (p : ℂ) ^ (-s) := by
    dsimp [r, z]
    rw [Complex.ofReal_cpow (by linarith : 0 ≤ p) (-(1 / 2 : ℝ))]
    push_cast
    rw [← Complex.cpow_add (-(1 / 2 : ℂ)) ((1 / 2 : ℂ) - s) hp_ne_zero]
    congr 1
    ring
  have hden' : 1 - (r : ℂ) * z ≠ 0 := by rw [hrz]; exact hden
  have hdefect := julia_cell_mobius_defect hr_mem z hden'
  have hr_sq : r ^ 2 = p ^ (-1 : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_two, ← Real.rpow_mul hp0.le]
    congr 1
    ring
  have hnorm_z_sq : ‖z‖ ^ 2 = p ^ (1 - 2 * s.re) := by
    dsimp [z]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hp0]
    have hre : (((1 / 2 : ℂ) - s)).re = 1 / 2 - s.re := by simp
    rw [hre, ← Real.rpow_two, ← Real.rpow_mul hp0.le]
    congr 1
    ring
  rw [hr_sq, hnorm_z_sq] at hdefect
  rw [hrz] at hdefect ⊢
  exact hdefect

/-- A convergent current balance on any prime-indexed family forces confinement
    when at least one component is nonzero. Summability excludes a default
    value of zero for a divergent infinite sum. -/
theorem summable_current_balance_confinement {ι : Type*}
    (prime : ι → ℕ) (hprime : ∀ i, 1 < prime i) (s : ℂ) (η : ι → ℂ)
    (hs : Summable (fun i => (1 - (prime i : ℝ) ^ (1 - 2 * s.re)) *
      Complex.normSq (η i)))
    (hn : ∃ i, η i ≠ 0)
    (hbalance : ∑' i, (1 - (prime i : ℝ) ^ (1 - 2 * s.re)) *
      Complex.normSq (η i) = 0) : s.re = 1 / 2 := by
  let f : ι → ℝ := fun i => (1 - (prime i : ℝ) ^ (1 - 2 * s.re)) *
    Complex.normSq (η i)
  have hp (i : ι) : 1 < (prime i : ℝ) := by exact_mod_cast hprime i
  obtain ⟨j, hj⟩ := hn
  have hjpos : 0 < Complex.normSq (η j) := by
    exact lt_of_le_of_ne (Complex.normSq_nonneg _) (Ne.symm (fun h =>
      hj (Complex.normSq_eq_zero.mp h)))
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · have hfac (i : ι) : 1 - (prime i : ℝ) ^ (1 - 2 * s.re) < 0 := by
      have h := Real.rpow_lt_rpow_of_exponent_lt (hp i)
        (show (0 : ℝ) < 1 - 2 * s.re by linarith)
      rw [Real.rpow_zero] at h
      linarith
    have hnonpos (i : ι) : f i ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (hfac i).le (Complex.normSq_nonneg _)
    have hjneg : f j < 0 := mul_neg_of_neg_of_pos (hfac j) hjpos
    have hpos := hs.neg.tsum_pos (fun i => neg_nonneg.mpr (hnonpos i)) j
      (neg_pos.mpr hjneg)
    rw [tsum_neg, hbalance, neg_zero] at hpos
    exact (lt_irrefl _ hpos).elim
  · exact heq
  · have hfac (i : ι) : 0 < 1 - (prime i : ℝ) ^ (1 - 2 * s.re) := by
      have h := Real.rpow_lt_rpow_of_exponent_lt (hp i)
        (show 1 - 2 * s.re < (0 : ℝ) by linarith)
      rw [Real.rpow_zero] at h
      linarith
    have hnonneg (i : ι) : 0 ≤ f i :=
      mul_nonneg (hfac i).le (Complex.normSq_nonneg _)
    have hjpos' : 0 < f j := mul_pos (hfac j) hjpos
    have hpos := hs.tsum_pos hnonneg j hjpos'
    rw [hbalance] at hpos
    exact (lt_irrefl _ hpos).elim

/-! ## 3. Conserved-current confinement (finite-prime truncation) -/

theorem conserved_current_confinement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (prime : ι → ℕ) (hprime : ∀ i, 1 < prime i)
    (W : (ι → ℂ) → (ι → ℂ))
    (hW_iso : ∀ x : ι → ℂ, ∑ i, Complex.normSq (W x i) = ∑ i, Complex.normSq (x i))
    (s : ℂ) (η : ι → ℂ) (hη : η ≠ 0)
    (hclosed : W (fun i => (prime i : ℂ) ^ ((1 / 2 : ℂ) - s) * η i) = η) :
    s.re = 1 / 2 := by
  set Zη : ι → ℂ := fun i => (prime i : ℂ) ^ ((1 / 2 : ℂ) - s) * η i with hZη
  have hsum : ∑ i, Complex.normSq (η i) = ∑ i, Complex.normSq (Zη i) := by
    calc
      ∑ i, Complex.normSq (η i) = ∑ i, Complex.normSq (W Zη i) := by rw [hclosed]
      _ = ∑ i, Complex.normSq (Zη i) := by rw [hW_iso Zη]
  have hterm (i : ι) : Complex.normSq (Zη i) =
      ((prime i : ℝ) ^ (1 - 2 * s.re)) * Complex.normSq (η i) := by
    dsimp [Zη]
    rw [Complex.normSq_mul]
    have hp_pos : 0 < (prime i : ℝ) := by
      have h1 : 1 < (prime i : ℝ) := by exact_mod_cast hprime i
      linarith
    have hnorm_cpow : Complex.normSq ((prime i : ℂ) ^ ((1 / 2 : ℂ) - s)) =
        (prime i : ℝ) ^ (1 - 2 * s.re) := by
      rw [Complex.normSq_eq_norm_sq, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
      have hre : (((1 / 2 : ℂ) - s)).re = 1 / 2 - s.re := by simp
      rw [hre]
      calc
        ((prime i : ℝ) ^ (1 / 2 - s.re)) ^ 2 = (prime i : ℝ) ^ ((1 / 2 - s.re) * 2) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hp_pos.le]
        _ = (prime i : ℝ) ^ (1 - 2 * s.re) := by congr 1; ring
    rw [hnorm_cpow]
  have hsum2 : ∑ i, Complex.normSq (η i) =
      ∑ i, ((prime i : ℝ) ^ (1 - 2 * s.re)) * Complex.normSq (η i) := by
    rw [hsum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hterm i]
  have hsum_zero : ∑ i, (1 - (prime i : ℝ) ^ (1 - 2 * s.re)) * Complex.normSq (η i) = 0 := by
    have hdiff : ∑ i, (Complex.normSq (η i) -
        ((prime i : ℝ) ^ (1 - 2 * s.re)) * Complex.normSq (η i)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum2, sub_self]
    have hfactor : (fun i => Complex.normSq (η i) -
        ((prime i : ℝ) ^ (1 - 2 * s.re)) * Complex.normSq (η i)) =
        (fun i => (1 - (prime i : ℝ) ^ (1 - 2 * s.re)) * Complex.normSq (η i)) := by
      ext i; ring
    rw [hfactor] at hdiff
    exact hdiff
  have hs : Summable (fun i => (1 - (prime i : ℝ) ^ (1 - 2 * s.re)) *
      Complex.normSq (η i)) := (hasSum_fintype _).summable
  have hn : ∃ i, η i ≠ 0 := by
    by_contra! h
    apply hη
    funext i
    exact h i
  apply summable_current_balance_confinement prime hprime s η hs hn
  simpa [tsum_fintype] using hsum_zero

/-! ## 4. Schur-inlet zero-division obstruction -/

theorem schur_inlet_zero_division_obstruction {R : Type*} [CommRing R]
    {E : Type*} [AddCommGroup E] [Module R E]
    (B Q : E →ₗ[R] E) (x e0 : E) (E0 bstar : R)
    (hinlet : (B - Q) x = (E0 * bstar) • e0) (hb : bstar = 0) :
    (B - Q) x = 0 ∧ (x ≠ 0 → LinearMap.ker (B - Q) ≠ ⊥) := by
  have hzero : (B - Q) x = 0 := by
    rw [hinlet, hb]
    simp
  refine ⟨hzero, ?_⟩
  intro hx
  rw [Submodule.ne_bot_iff]
  exact ⟨x, by rw [LinearMap.mem_ker]; exact hzero, hx⟩


/-- With a finite inlet multiplier and an injective response, the homogeneous
    inlet equation has only the zero solution. -/
theorem schur_inlet_injective_zero {R : Type*} [CommRing R]
    {E : Type*} [AddCommGroup E] [Module R E]
    (B Q : E →ₗ[R] E) (x e0 : E) (E0 bstar : R)
    (hinlet : (B - Q) x = (E0 * bstar) • e0) (hb : bstar = 0)
    (hinj : Function.Injective (B - Q)) : x = 0 := by
  apply hinj
  rw [(schur_inlet_zero_division_obstruction B Q x e0 E0 bstar hinlet hb).1,
    map_zero]

#print axioms half_density_norm_eq_one_iff
#print axioms half_density_norm_lt_one_iff
#print axioms half_density_norm_gt_one_iff
#print axioms julia_cell_mobius_defect
#print axioms julia_cell_half_density_defect
#print axioms summable_current_balance_confinement
#print axioms conserved_current_confinement
#print axioms schur_inlet_zero_division_obstruction
#print axioms schur_inlet_injective_zero
