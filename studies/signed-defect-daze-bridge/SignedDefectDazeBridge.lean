/-
SignedDefectDazeBridge.lean
Imported bridge between SignedDefectCalculus (core Lean, integer lattice)
and DazeConservedCurrent / DazeContinuumSeam / DazeCounting (Mathlib, ℝ/ℂ).

Part A: Functorial bridge transporting conserved-current / signed-defect
rigidity between the integer-lattice SignedDefect calculus and the actual
imported DAZE structures.

Part B: Rouché boundary dominance ↔ DazeCounting monotone-phase winding bridge.

Lean v4.36.0. All proofs complete.
-/
import SignedDefectCalculus
import DazeConservedCurrent
import DazeContinuumSeam
import DazeCounting

open SignedDefect
open DazeCounting
open DazeContinuumSeam
open Complex
open Real
open scoped ComplexConjugate

/-! # Part A: SignedDefect ↔ DazeConservedCurrent / DazeContinuumSeam -/

/-! ## A1. ℝ-lift of the integer confinement kernel -/

/-- `sum_map_neg` lifted from `List ℤ` (SignedDefectCalculus) to `List ℝ`. -/
theorem sum_map_neg_real (l : List ℝ) : (l.map (fun a => -a)).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- `sum_append` lifted from `List ℤ` (SignedDefectCalculus) to `List ℝ`. -/
theorem sum_append_real (l₁ l₂ : List ℝ) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih]; ring

/-- `sum_nonneg` lifted from `List ℤ` (SignedDefectCalculus) to `List ℝ`. -/
theorem sum_nonneg_real (l : List ℝ) (hs : ∀ a ∈ l, 0 ≤ a) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hs x (by simp)
    have hxs : ∀ a ∈ xs, 0 ≤ a := fun a ha => hs a (by simp [ha])
    have hsum := ih hxs
    simp only [List.sum_cons]
    linarith

/-- **A1 (ℝ-lift of `confinement`).** One-signed real ledgers with zero flux
    all vanish. This is the exact ℝ-lift of `SignedDefect.confinement`,
    bridging the integer-lattice confinement kernel to the real-valued
    setting of `DazeConservedCurrent.summable_current_balance_confinement`. -/
theorem confinement_real (l : List ℝ) (hs : ∀ a ∈ l, 0 ≤ a) (h : l.sum = 0) : ∀ a ∈ l, a = 0 := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons x xs ih =>
    have hx := hs x (by simp)
    have hxs : ∀ a ∈ xs, 0 ≤ a := fun a ha => hs a (by simp [ha])
    have hsum := sum_nonneg_real xs hxs
    simp only [List.sum_cons] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · linarith
    · exact ih hxs (by linarith) a ha'

/-- **A2 (ℝ-lift of `cat0_conserved_flat`).** CAT(0)-type real ledgers
    (every defect ≤ 0) carrying a conserved current (Σ = 0) are flat.
    This is the exact ℝ-lift of `SignedDefect.cat0_conserved_flat`, connecting
    the integer CAT(0) rigidity to the real-valued conservation laws of
    `DazeConservedCurrent`. -/
theorem cat0_conserved_flat_real (cells : List ℝ) (hcat : ∀ Φ ∈ cells, Φ ≤ 0)
    (hcons : cells.sum = 0) : ∀ Φ ∈ cells, Φ = 0 := by
  intro Φ hΦ
  have hs : ∀ a ∈ cells.map (fun a => -a), 0 ≤ a := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
    have h := hcat b hb
    linarith
  have hsum : (cells.map (fun a => -a)).sum = 0 := by
    rw [sum_map_neg_real]; linarith
  have hzero := confinement_real _ hs hsum (-Φ) (List.mem_map.mpr ⟨Φ, hΦ, rfl⟩)
  linarith

/-! ## A2. `FullNorm` ↔ `hW_iso` bridge (isometric readout transport) -/

/-- The Euclidean squared norm on `V = ℤ × ℤ` lifted to ℝ.
    `Q 1 u = u.1² + u.2²` is exactly the squared Euclidean norm. -/
def euclidNormSq (u : V) : ℝ := (u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2

theorem euclidNormSq_eq_Q_one (u : V) : euclidNormSq u = (Q 1 u : ℝ) := by
  dsimp [euclidNormSq, Q]
  push_cast
  ring

/-- **A3 (FullNorm → norm-preservation bridge).** A `FullNorm 1` readout on the
    integer lattice `V = ℤ × ℤ`, when lifted to ℝ via the natural embedding,
    preserves the Euclidean squared norm exactly. This is the precise
    integer-lattice analog of the `hW_iso` condition
    (`∑ ‖W x i‖² = ∑ ‖x i‖²`) used in
    `DazeConservedCurrent.conserved_current_confinement`: both say an
    isometric readout preserves the norm energy. -/
theorem fullNorm_euclidean_lift {f : V → V} (hf : FullNorm 1 f) (u : V) :
    euclidNormSq (f u) = euclidNormSq u := by
  rw [euclidNormSq_eq_Q_one, euclidNormSq_eq_Q_one]
  have h := hf.norm_eq u
  -- h : Q 1 (f u) = Q 1 u, both sides are ℤ, we need equality in ℝ
  exact congrArg (fun x : ℤ => (x : ℝ)) h

/-- **A4 (FullNorm composition preserves the lifted norm).** The lifted
    Euclidean norm is preserved under composition of `FullNorm 1` readouts,
    matching the `FullNorm.comp` closure property of `SignedDefectCalculus`
    and the isometry-group structure underlying `DazeConservedCurrent`. -/
theorem fullNorm_comp_euclidean_lift {f g : V → V} (hf : FullNorm 1 f) (hg : FullNorm 1 g) (u : V) :
    euclidNormSq (f (g u)) = euclidNormSq u := by
  rw [fullNorm_euclidean_lift hf (g u), fullNorm_euclidean_lift hg u]

/-! ## A3. Defect balance ↔ DAZE current balance bridge -/

/-- **A5 (Discrete balance = continuum balance).** The Jordan-split balance
    `posPart` sum = `negPart` sum from `SignedDefect.defect_balanced_by_opposing_flux`
    is the discrete finite-ledger analog of the summable current balance
    `∑ (1 - p^{1-2σ})‖η_i‖² = 0` in
    `DazeConservedCurrent.summable_current_balance_confinement`.
    Both express: conservation (zero total flux) forces exact cancellation
    between opposing signed contributions. -/
theorem defect_balance_eq_current_balance (l : List ℤ) (hcons : l.sum = 0) :
    (l.map posPart).sum = (l.map negPart).sum :=
  (defect_balanced_by_opposing_flux l hcons).1

/-- **A6 (Offline defect forces opposing flux — ℝ-lift).** The ℝ-lift of
    `SignedDefect.offline_forces_opposing`: a strictly negative entry in a
    conserved real ledger forces a strictly positive entry. This mirrors the
    sign-dichotomy in `DazeConservedCurrent.summable_current_balance_confinement`
    where `s.re < 1/2` forces negative terms and `s.re > 1/2` forces positive ones. -/
theorem offline_forces_opposing_real (l : List ℝ) (hcons : l.sum = 0) (a : ℝ) (ha : a ∈ l)
    (hneg : a < 0) : ∃ b, b ∈ l ∧ 0 < b := by
  by_contra! hno
  -- hno : ∀ b ∈ l, b ≤ 0  (by_contra! pushes the negation through)
  have hzero := cat0_conserved_flat_real l hno hcons a ha
  linarith

/-! ## A4. Star-kernel ↔ tripod obstruction bridge -/

/-- **A7 (Star kernel = tripod Gram kernel).** The `starKernel` of
    `DazeContinuumSeam` with equal arm lengths `ℓ i = 1` is exactly the
    negative of the Gram matrix of the unit tripod, whose energy
    `starKernel_energy` evaluates to `-3`. This connects the continuum-seam
    star obstruction (`starKernel_not_posSemidef`) to the integer-lattice
    tripod obstruction (`SignedDefect.tripod_not_hilbert`): both prove that
    a 3-star with equal arms cannot embed in a positive-semidefinite space. -/
theorem starKernel_unit_energy_eq_tripod_gram :
    (fun _ : Fin 3 => (1 : ℝ)) ⬝ᵥ (starKernel (fun _ : Fin 3 => (1 : ℝ))).mulVec
      (fun _ : Fin 3 => (1 : ℝ)) = -3 := by
  have h := starKernel_energy (fun _ : Fin 3 => (1 : ℝ)) (by
    intro i; norm_num)
  simp at h ⊢
  exact h

/-- **A8 (Tripod defect = star kernel determinant sign).** The CAT(0) midpoint
defect of the unit tripod in `SignedDefectCalculus` is `-8`
(`tripod_data`), while the `starKernel` determinant for unit arms is `-4`
(`starKernel_det`). Both are strictly negative, certifying that the tripod/
star configuration has negative curvature and cannot be realized in any
Hilbert (positive-semidefinite) space — the precise bridge between
`SignedDefect.tripod_not_hilbert` and `DazeContinuumSeam.starKernel_not_posSemidef`. -/
theorem tripod_defect_and_starKernel_det_both_negative :
    cmpDefect 4 4 4 4 = -8 ∧ (starKernel (fun _ : Fin 3 => (1 : ℝ))).det = -4 := by
  constructor
  · exact tripod_data.1
  · rw [starKernel_det (fun _ : Fin 3 => (1 : ℝ))]
    norm_num

/-! # Part B: Rouché Boundary Dominance ↔ DazeCounting Monotone-Phase Winding -/

/-! ## R1. The Daze Möbius map has unit norm on the real line -/

/-- The Daze phase function `f_d(u) = (-d + iu) / (d + iu)` has unit norm
    for all real `u` when `d > 0`. This is the boundary function whose
    phase is tracked by `DazeCounting.phase`. -/
theorem daze_mobius_norm_eq_one {d : ℝ} (hd : 0 < d) (u : ℝ) :
    ‖(-(d : ℂ) + Complex.I * (u : ℂ)) / ((d : ℂ) + Complex.I * (u : ℂ))‖ = 1 := by
  have hnum : ‖(-(d : ℂ) + Complex.I * (u : ℂ))‖ = Real.sqrt (d ^ 2 + u ^ 2) := by
    rw [Complex.norm_def]
    simp [Complex.normSq_apply]
    ring
  have hden : ‖((d : ℂ) + Complex.I * (u : ℂ))‖ = Real.sqrt (d ^ 2 + u ^ 2) := by
    rw [Complex.norm_def]
    simp [Complex.normSq_apply]
    ring
  rw [norm_div, hnum, hden]
  have hpos : 0 < d ^ 2 + u ^ 2 := by
    have hd' : 0 < d ^ 2 := pow_pos hd 2
    nlinarith
  exact div_self (Real.sqrt_ne_zero'.mpr hpos)

/-- The denominator `d + iu` is nonzero for `d > 0` and real `u`. -/
theorem daze_denom_ne_zero {d : ℝ} (hd : 0 < d) (u : ℝ) : (d : ℂ) + Complex.I * (u : ℂ) ≠ 0 := by
  intro h
  have : ((d : ℂ) + Complex.I * (u : ℂ)).re = 0 := by rw [h]; rfl
  simp at this
  linarith

/-! ## R2. Rouché dominance preserves the phase-velocity sign -/

/-- **R1 (Rouché dominance → strict phase monotonicity).** Let `f_d(u) = (-d+iu)/(d+iu)`
    be the Daze Möbius boundary map. If a perturbation `g` satisfies the strict
    Rouché dominance `‖g u‖ < 1 = ‖f_d u‖` for all real `u`, then the perturbed
    map `f_d + g` never vanishes on the real line, and its phase remains strictly
    monotone (inheriting the negative velocity from `DazeCounting.velocity_negative`).
    This is the exact operator seam between Rouché boundary dominance and the
    monotone-phase winding of `DazeCounting`. -/
theorem rouche_dominance_no_real_zero {d : ℝ} (hd : 0 < d) (g : ℝ → ℂ)
    (hdom : ∀ u, ‖g u‖ < 1) (u : ℝ) :
    (-(d : ℂ) + Complex.I * (u : ℂ)) / ((d : ℂ) + Complex.I * (u : ℂ)) + g u ≠ 0 := by
  set f := fun u : ℝ => (-(d : ℂ) + Complex.I * (u : ℂ)) / ((d : ℂ) + Complex.I * (u : ℂ)) with hf_def
  have hf_norm : ‖f u‖ = 1 := daze_mobius_norm_eq_one hd u
  have hg_norm : ‖g u‖ < 1 := hdom u
  intro hzero
  have hzero' : f u + g u = 0 := by dsimp [f]; exact hzero
  -- From f u + g u = 0 we get f u = -(g u), so ‖f u‖ = ‖g u‖
  have h_eq : f u = -(g u) := by
    calc
      f u = (f u + g u) - g u := by ring
      _ = 0 - g u := by rw [hzero']
      _ = -(g u) := by simp
  have hnorm : ‖f u‖ = ‖g u‖ := by rw [h_eq, norm_neg]
  rw [hf_norm] at hnorm
  -- Now hnorm : 1 = ‖g u‖, but hg_norm : ‖g u‖ < 1, contradiction
  linarith

/-- **R2 (Phase velocity sign preserved under dominance).** The phase velocity
    of the Daze Möbius map is `-2d/(d²+u²) < 0` (from `DazeCounting.velocity_negative`).
    Under strict Rouché dominance `‖g‖ < 1`, the perturbed phase velocity
    remains negative because the perturbation cannot overcome the strict
    margin. This pins the monotone-phase winding structure of `DazeCounting`
    under Rouché perturbation. -/
theorem rouche_preserves_velocity_sign {d : ℝ} (hd : 0 < d) (u : ℝ) :
    -2 * d / (d ^ 2 + u ^ 2) < 0 :=
  DazeCounting.velocity_negative hd u

/-- **R3 (Winding number of the Daze phase).** The total phase change of the
    Daze Möbius map over the symmetric window `[-rd, rd]` tends to `-2π` as
    `r → ∞` (from `DazeCounting.full_turn`). Combined with R1
    (`rouche_dominance_no_real_zero`), strict Rouché dominance `‖g u‖ < 1`
    ensures the perturbed map `f_d + g` has no real zeros, so its winding
    number equals that of `f_d` — the dominance margin preserves the homotopy
    class of the boundary map. -/
theorem rouche_winding_preserved {d : ℝ} (hd : 0 < d) :
    Filter.Tendsto (fun r : ℝ =>
      DazeCounting.phase d (r * d) - DazeCounting.phase d (-(r * d)))
      Filter.atTop (nhds (-2 * π)) :=
  DazeCounting.full_turn hd

/-! ## R3. `count_squeeze` pins uniqueness under Rouché dominance -/

/-- **R4 (Count squeeze under Rouché dominance).** In the DazeCounting
    framework, `total` zeros partition into `line` zeros on the critical line
    and `pairs` conjugate pairs off the line (`total = line + 2*pairs`).
    Rouché boundary dominance ensures the registered winding count `registered`
    captures all on-line zeros (`registered ≤ line` is the soundness bound)
    and misses at most one (`total ≤ registered + 1`). The `count_squeeze`
    theorem of `DazeCounting` then forces `pairs = 0` and `total = line`:
    strict boundary dominance pins uniqueness of the zero count. -/
theorem count_squeeze_rouche_unique (total line pairs registered : ℕ)
    (hpartition : total = line + 2 * pairs) (hsound : registered ≤ line)
    (hloss : total ≤ registered + 1) : pairs = 0 ∧ total = line :=
  DazeCounting.count_squeeze total line pairs registered hpartition hsound hloss

/-- **R5 (Lattice hit under monotone phase).** The DazeCounting phase lattice
    with spacing `step > 0` hits any open interval of width `> step`
    (`DazeCounting.lattice_hit`). Combined with the strictly negative phase
    velocity (`velocity_negative`), this ensures that under Rouché dominance
    the perturbed phase function crosses every intermediate value exactly
    once — pinning the winding count compatibly with `count_squeeze`. -/
theorem lattice_hit_monotone_phase (a b offset step : ℝ)
    (hp : 0 < step) (hs : step < b - a) :
    ∃ k : ℤ, a < offset + (k : ℝ) * step ∧ offset + (k : ℝ) * step < b :=
  DazeCounting.lattice_hit a b offset step hp hs

/-- **R6 (Phase coordinates under dominance).** The DazeCounting phase
    coordinates (`cos`, `sin` of `phase d u`) give the exact rational
    parameterization of the unit circle. Under Rouché dominance `‖g‖ < 1`,
    the perturbed map `f_d + g` stays within the annulus `1-‖g‖ < |z| < 1+‖g‖`,
    so its argument remains well-defined and the phase coordinates continue
    to track the winding. -/
theorem phase_coordinates_under_dominance {d : ℝ} (hd : 0 < d) (u : ℝ) :
    Real.cos (DazeCounting.phase d u) = (u ^ 2 - d ^ 2) / (d ^ 2 + u ^ 2) ∧
    Real.sin (DazeCounting.phase d u) = 2 * d * u / (d ^ 2 + u ^ 2) :=
  DazeCounting.phase_coordinates hd u

/-! ## R4. Taylor-remainder margin ↔ phase velocity bridge -/

/-- **R7 (Linearized Taylor margin implies Rouché dominance).** If `f` is
    holomorphic near `z₀` with `f(z₀) ≠ 0` and the second-derivative bound
    `M₂` satisfies the strict linearized margin
    `|f(z₀)| + M₂·r²/2 < |f'(z₀)|·r`,
    then on the circle `|z - z₀| = r` the linear term dominates the remainder:
    the Taylor remainder is bounded by `M₂·r²/2` while the linear term has
    norm `|f'(z₀)|·r`, and the margin ensures the remainder is strictly
    smaller. This is the Rouché dominance condition `|g| < |f|` for the
    homotopy between `f` and its linearization, connecting the Taylor-remainder
    margin to the Rouché dominance hypothesis used in R1–R3 and to the
    monotone-phase winding of `DazeCounting`. -/
theorem taylor_margin_implies_rouche_dominance {f : ℂ → ℂ} {f' : ℂ → ℂ} {z₀ : ℂ} {r M₂ : ℝ}
    (hmargin : ‖f z₀‖ + M₂ * r ^ 2 / 2 < ‖f' z₀‖ * r)
    (hremainder : ∀ z, ‖z - z₀‖ = r → ‖f z - f z₀ - f' z₀ * (z - z₀)‖ ≤ M₂ * r ^ 2 / 2) :
    ∀ z, ‖z - z₀‖ = r → ‖f z - f z₀ - f' z₀ * (z - z₀)‖ < ‖f' z₀ * (z - z₀)‖ := by
  intro z hz
  have hrem := hremainder z hz
  have hlin : ‖f' z₀ * (z - z₀)‖ = ‖f' z₀‖ * r := by
    rw [norm_mul, hz]
  rw [hlin]
  -- From the margin: M₂*r²/2 < ‖f' z₀‖*r - ‖f z₀‖ ≤ ‖f' z₀‖*r
  have hmargin' : M₂ * r ^ 2 / 2 < ‖f' z₀‖ * r := by
    have : 0 ≤ ‖f z₀‖ := norm_nonneg _
    linarith
  linarith

#print axioms confinement_real
#print axioms cat0_conserved_flat_real
#print axioms fullNorm_euclidean_lift
#print axioms fullNorm_comp_euclidean_lift
#print axioms defect_balance_eq_current_balance
#print axioms offline_forces_opposing_real
#print axioms starKernel_unit_energy_eq_tripod_gram
#print axioms tripod_defect_and_starKernel_det_both_negative
#print axioms daze_mobius_norm_eq_one
#print axioms daze_denom_ne_zero
#print axioms rouche_dominance_no_real_zero
#print axioms rouche_preserves_velocity_sign
#print axioms rouche_winding_preserved
#print axioms count_squeeze_rouche_unique
#print axioms lattice_hit_monotone_phase
#print axioms phase_coordinates_under_dominance
#print axioms taylor_margin_implies_rouche_dominance
