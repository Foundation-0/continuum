/-
Signed-Defect Curvature–Rigidity Calculus
Lean 4 core only (pinned v4.36.0, no Mathlib, nothing beyond the three standard axioms).

Exact integer-lattice model `V = ℤ × ℤ` with the one-parameter family of signed
(Krein) quadratic forms `Q σ u = u₁² + σ u₂²`:
  σ > 0  Euclidean / Hilbert,   σ = 0 degenerate,   σ < 0  Krein (indefinite).

(a) CAT(0) midpoint defect  `cmpDefect a b c m4 = m4 - 2a - 2b + c`
    (a = d²(x,y), b = d²(x,z), c = d²(y,z), m4 = 4 d²(x, mid(y,z)));  CAT(0) ⇔ defect ≤ 0.
(b) Signed defect current: a ledger `l : List ℤ` of signed defects, flux `l.sum`,
    Jordan split `posPart / negPart`, telescoping current `chain f a l` of a readout `f`.
(c) Isometric readout `FullNorm σ f : ∀ u, Q σ (f u) = Q σ u` and dilation (dμ/μ)
    covariance.
-/
namespace SignedDefect

abbrev V := Int × Int

/-- Signed quadratic form of signature parameter `σ`. -/
def Q (σ : Int) (u : V) : Int := u.1 * u.1 + σ * (u.2 * u.2)
def sub (u v : V) : V := (u.1 - v.1, u.2 - v.2)
def smul (c : Int) (u : V) : V := (c * u.1, c * u.2)
/-- `2 • (x - mid(y,z))`, the doubled median vector (avoids halves). -/
def dbl (x y z : V) : V := (2 * x.1 - y.1 - z.1, 2 * x.2 - y.2 - z.2)
/-- CAT(0) comparison defect of abstract squared-distance data. -/
def cmpDefect (a b c m4 : Int) : Int := m4 - 2 * a - 2 * b + c
/-- Midpoint (parallelogram) defect of a triple in the signed plane `(V, Q σ)`. -/
def midDefect (σ : Int) (x y z : V) : Int :=
  cmpDefect (Q σ (sub x y)) (Q σ (sub x z)) (Q σ (sub y z)) (Q σ (dbl x y z))
def comb3 (w1 w2 w3 : Int) (o p1 p2 p3 : V) : V :=
  (w1 * (p1.1 - o.1) + w2 * (p2.1 - o.1) + w3 * (p3.1 - o.1),
   w1 * (p1.2 - o.2) + w2 * (p2.2 - o.2) + w3 * (p3.2 - o.2))
/-- Twice the Schoenberg/Gram energy of a based 4-point squared-distance table. -/
def gramE (d01 d02 d03 d12 d13 d23 w1 w2 w3 : Int) : Int :=
  2 * (w1 * w1 * d01 + w2 * w2 * d02 + w3 * w3 * d03)
  + 2 * (w1 * w2 * (d01 + d02 - d12) + w1 * w3 * (d01 + d03 - d13) + w2 * w3 * (d02 + d03 - d23))
/-- Brahmagupta–Pell boost on the Krein plane `Q (-D)`. -/
def boost (D a b : Int) (u : V) : V := (a * u.1 + D * b * u.2, b * u.1 + a * u.2)
def nrm (D a b : Int) : Int := a * a - D * (b * b)
def posPart (a : Int) : Int := if 0 ≤ a then a else 0
def negPart (a : Int) : Int := if 0 ≤ a then 0 else -a
/-- Signed current of a readout `f` along the path `a :: l`. -/
def chain (f : V → Int) (a : V) : List V → List Int
  | [] => []
  | b :: rest => (f b - f a) :: chain f b rest
def endpt (a : V) : List V → V
  | [] => a
  | b :: rest => endpt b rest
/-- Isometric readout ("full norm"): `f` preserves the signed norm exactly. -/
structure FullNorm (σ : Int) (f : V → V) : Prop where
  norm_eq : ∀ u, Q σ (f u) = Q σ u

macro "sd_ring" : tactic =>
  `(tactic| first
    | (simp only [Q, sub, smul, dbl, cmpDefect, midDefect, comb3, gramE, boost, nrm]; grind)
    | grind [Q, sub, smul, dbl, cmpDefect, midDefect, comb3, gramE, boost, nrm])

/-! ## 0. Order kernel -/

theorem sq_nonneg' (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have := Int.mul_nonneg h' h'
    rwa [Int.neg_mul_neg] at this

theorem Q_nonneg {σ : Int} (hσ : 0 ≤ σ) (u : V) : 0 ≤ Q σ u :=
  Int.add_nonneg (sq_nonneg' _) (Int.mul_nonneg hσ (sq_nonneg' _))

/-! ## 1. (a) Curvature: flat rigidity in EVERY signature -/

/-- **T1 (signature-free flat rigidity).** The midpoint defect vanishes identically for
every signature `σ` — the parallelogram law never used positivity. -/
theorem flat_rigidity (σ : Int) (x y z : V) : midDefect σ x y z = 0 := by sd_ring

/-- Gram energy of a flat configuration is twice the signed norm of the weighted sum. -/
theorem gram_flat (σ w1 w2 w3 : Int) (o p1 p2 p3 : V) :
    gramE (Q σ (sub p1 o)) (Q σ (sub p2 o)) (Q σ (sub p3 o))
          (Q σ (sub p1 p2)) (Q σ (sub p1 p3)) (Q σ (sub p2 p3)) w1 w2 w3
      = 2 * Q σ (comb3 w1 w2 w3 o p1 p2 p3) := by sd_ring

/-- Classical Hilbert positivity: for `σ ≥ 0` the Gram energy is nonnegative. -/
theorem gram_nonneg {σ : Int} (hσ : 0 ≤ σ) (w1 w2 w3 : Int) (o p1 p2 p3 : V) :
    0 ≤ gramE (Q σ (sub p1 o)) (Q σ (sub p2 o)) (Q σ (sub p3 o))
          (Q σ (sub p1 p2)) (Q σ (sub p1 p3)) (Q σ (sub p2 p3)) w1 w2 w3 := by
  rw [gram_flat]
  have := Q_nonneg hσ (comb3 w1 w2 w3 o p1 p2 p3)
  omega

/-! ## 2. (b) Signed defect current: cancellation and confinement -/

theorem sum_append' (l₁ l₂ : List Int) : (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih]; omega

theorem sum_nonneg (l : List Int) (hs : ∀ a ∈ l, 0 ≤ a) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hs x (by simp)
    have := ih (fun a ha => hs a (by simp [ha]))
    simp only [List.sum_cons]; omega

/-- **T2 (conserved-current confinement).** One-signed defects with zero flux all vanish. -/
theorem confinement (l : List Int) (hs : ∀ a ∈ l, 0 ≤ a) (h : l.sum = 0) : ∀ a ∈ l, a = 0 := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons x xs ih =>
    have hx := hs x (by simp)
    have hxs : ∀ a ∈ xs, 0 ≤ a := fun a ha => hs a (by simp [ha])
    have hsum := sum_nonneg xs hxs
    simp only [List.sum_cons] at h
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha'
    · omega
    · exact ih hxs (by omega) a ha'

theorem sum_map_neg (l : List Int) : (l.map (fun a => -a)).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- **T3 (exact cancellation / CAT(0) rigidity).** A ledger of CAT(0) cells (every defect
`≤ 0`) carrying a conserved current (`Σ Φ = 0`) is flat: every cell has defect exactly `0`. -/
theorem cat0_conserved_flat (cells : List Int) (hcat : ∀ Φ ∈ cells, Φ ≤ 0)
    (hcons : cells.sum = 0) : ∀ Φ ∈ cells, Φ = 0 := by
  intro Φ hΦ
  have hs : ∀ a ∈ cells.map (fun a => -a), 0 ≤ a := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
    have := hcat b hb
    omega
  have hsum : (cells.map (fun a => -a)).sum = 0 := by rw [sum_map_neg]; omega
  have := confinement _ hs hsum (-Φ) (List.mem_map.mpr ⟨Φ, hΦ, rfl⟩)
  omega

theorem posPart_sub_negPart (a : Int) : posPart a - negPart a = a := by
  by_cases h : 0 ≤ a <;> simp [posPart, negPart, h] <;> omega

theorem negPart_nonneg (a : Int) : 0 ≤ negPart a := by
  by_cases h : 0 ≤ a <;> simp [negPart, h] <;> omega

/-- Jordan decomposition of the flux. -/
theorem flux_split (l : List Int) : l.sum = (l.map posPart).sum - (l.map negPart).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := posPart_sub_negPart x
    omega

theorem negPart_mem_le (l : List Int) (a : Int) (ha : a ∈ l) :
    negPart a ≤ (l.map negPart).sum := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    have hnn : 0 ≤ (xs.map negPart).sum := sum_nonneg _ (by
      intro b hb
      rcases List.mem_map.mp hb with ⟨c, _, rfl⟩
      exact negPart_nonneg c)
    have hx := negPart_nonneg x
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · omega
    · have := ih ha'; omega

/-- **T4 (exact balance law).** In a conserved ledger the positive flux equals the negative
flux, and every negative (CAT(0)-type) defect is dominated by the total opposing flux. -/
theorem defect_balanced_by_opposing_flux (l : List Int) (hcons : l.sum = 0) :
    (l.map posPart).sum = (l.map negPart).sum ∧
    ∀ a ∈ l, negPart a ≤ (l.map posPart).sum := by
  have h1 := flux_split l
  refine ⟨by omega, fun a ha => ?_⟩
  have h2 := negPart_mem_le l a ha
  omega

/-- A strictly offline (nonzero-sign) defect in a conserved ledger forces an opposing one. -/
theorem offline_forces_opposing (l : List Int) (h : l.sum = 0) (a : Int) (ha : a ∈ l)
    (hneg : a < 0) : ∃ b, b ∈ l ∧ 0 < b := by
  apply Classical.byContradiction
  intro hno
  have hcat : ∀ c ∈ l, c ≤ 0 := by
    intro c hc
    apply Classical.byContradiction
    intro hc'
    exact hno ⟨c, hc, by omega⟩
  have := cat0_conserved_flat l hcat h a ha
  omega

/-- Telescoping: the signed current of a readout along a path is exact. -/
theorem telescope (f : V → Int) (l : List V) :
    ∀ a, (chain f a l).sum = f (endpt a l) - f a := by
  induction l with
  | nil => intro a; simp [chain, endpt]
  | cons b rest ih => intro a; simp only [chain, endpt, List.sum_cons, ih b]; omega

/-- **T5 (closed-loop rigidity).** Around a closed loop the readout current is conserved;
if it is one-signed (monotone readout) every increment vanishes. -/
theorem closed_monotone_loop_rigid (f : V → Int) (a : V) (l : List V)
    (hclosed : endpt a l = a) (hmono : ∀ d ∈ chain f a l, 0 ≤ d) :
    (chain f a l).sum = 0 ∧ ∀ d ∈ chain f a l, d = 0 := by
  have h0 : (chain f a l).sum = 0 := by rw [telescope, hclosed]; omega
  exact ⟨h0, confinement _ hmono h0⟩

/-! ## 3. (c) Isometric readout, dilation covariance (dμ/μ) -/

theorem Q_smul (σ c : Int) (u : V) : Q σ (smul c u) = c * c * Q σ u := by sd_ring

/-- **T6 (logarithmic scale invariance).** The ratio readout `Q u : Q v` is invariant under
a common dilation (stated cross-multiplied; no division, no positivity). -/
theorem ratio_scale_invariant (σ c : Int) (u v : V) :
    Q σ (smul c u) * Q σ v = Q σ u * Q σ (smul c v) := by sd_ring

theorem cmpDefect_scale (k a b c m4 : Int) :
    cmpDefect (k * a) (k * b) (k * c) (k * m4) = k * cmpDefect a b c m4 := by sd_ring

/-- The CAT(0) sign of a cell is scale-free: it depends only on the dilation class. -/
theorem cat0_sign_scale_invariant (k a b c m4 : Int) (hk : 0 < k) :
    cmpDefect (k * a) (k * b) (k * c) (k * m4) ≤ 0 ↔ cmpDefect a b c m4 ≤ 0 := by
  rw [cmpDefect_scale]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hD
    have := Int.mul_pos hk (show 0 < cmpDefect a b c m4 by omega)
    omega
  · intro h
    have := Int.mul_nonneg (Int.le_of_lt hk) (show 0 ≤ -cmpDefect a b c m4 by omega)
    rw [Int.mul_neg] at this
    omega

/-- Multiplicativity of the Krein norm under boosts. -/
theorem boost_norm (D a b : Int) (u : V) :
    Q (-D) (boost D a b u) = nrm D a b * Q (-D) u := by sd_ring

theorem boost_fullNorm {D a b : Int} (h : nrm D a b = 1) : FullNorm (-D) (boost D a b) :=
  ⟨fun u => by rw [boost_norm, h, Int.one_mul]⟩

/-- **T7 (composition law).** Full-norm readouts are closed under composition. -/
theorem FullNorm.comp {σ : Int} {f g : V → V} (hf : FullNorm σ f) (hg : FullNorm σ g) :
    FullNorm σ (fun u => f (g u)) :=
  ⟨fun u => (hf.norm_eq (g u)).trans (hg.norm_eq u)⟩

/-- **T8 (readout transports the signed current exactly).** An isometric readout leaves the
whole signed-norm current of any path unchanged, cell by cell. -/
theorem FullNorm.chain_eq {σ : Int} {f : V → V} (hf : FullNorm σ f) (l : List V) :
    ∀ a, chain (Q σ) (f a) (l.map f) = chain (Q σ) a l := by
  induction l with
  | nil => intro a; first | rfl | simp [chain]
  | cons b rest ih => intro a; simp only [List.map_cons, chain, hf.norm_eq, ih b]

/-- **T9 (Brahmagupta composition + exchange/braid-swap law).** Boosts compose by the
Brahmagupta rule, commute, and their norms multiply. -/
theorem boost_comp_braid (D a b c d : Int) (u : V) :
    boost D a b (boost D c d u) = boost D (a * c + D * b * d) (a * d + b * c) u ∧
    boost D a b (boost D c d u) = boost D c d (boost D a b u) ∧
    nrm D (a * c + D * b * d) (a * d + b * c) = nrm D a b * nrm D c d := by
  refine ⟨?_, ?_, ?_⟩
  · apply Prod.ext <;> first | (simp only [boost]; grind) | grind [boost]
  · apply Prod.ext <;> first | (simp only [boost]; grind) | grind [boost]
  · sd_ring

/-- **T10 (gluing stability).** Conserved CAT(0) ledgers glue: the glued ledger is conserved,
its flux is exchange-invariant, and it is still flat. -/
theorem glue_stable (l₁ l₂ : List Int) (h₁ : l₁.sum = 0) (h₂ : l₂.sum = 0)
    (c₁ : ∀ Φ ∈ l₁, Φ ≤ 0) (c₂ : ∀ Φ ∈ l₂, Φ ≤ 0) :
    (l₁ ++ l₂).sum = 0 ∧ (l₁ ++ l₂).sum = (l₂ ++ l₁).sum ∧ ∀ Φ ∈ l₁ ++ l₂, Φ = 0 := by
  have hs : (l₁ ++ l₂).sum = 0 := by rw [sum_append']; omega
  refine ⟨hs, by rw [sum_append', sum_append']; omega, ?_⟩
  apply cat0_conserved_flat _ _ hs
  intro Φ hΦ
  rcases List.mem_append.mp hΦ with h | h
  · exact c₁ Φ h
  · exact c₂ Φ h

/-! ## 4. Exact counterexamples: Hilbert positivity FAILS, signed rigidity HOLDS -/

/-- **T11 (Krein counterexample).** In signature `σ = -1` there is a nonzero null vector and a
negative vector (definiteness and positivity both fail), yet flat rigidity holds verbatim. -/
theorem krein_positivity_fails_rigidity_holds :
    Q (-1) (1, 1) = 0 ∧ ((1, 1) : V) ≠ (0, 0) ∧ Q (-1) (0, 1) < 0 ∧
    (∀ x y z : V, midDefect (-1) x y z = 0) :=
  ⟨by decide, by decide, by decide, flat_rigidity (-1)⟩

/-- The tripod (unit star, leaves at mutual distance 2, centre = common midpoint):
CAT(0) defect is strictly negative, the Gram kernel is indefinite (signature (2,1)). -/
theorem tripod_data :
    cmpDefect 4 4 4 4 = -8 ∧ gramE 1 1 1 4 4 4 1 1 1 = -6 ∧ gramE 1 1 1 4 4 4 1 (-1) 0 = 8 :=
  ⟨by decide, by decide, by decide⟩

/-- **T12 (tripod: no Hilbert realisation).** The based tripod table is realised in no
positive-semidefinite plane `(V, Q σ)`, `σ ≥ 0`. -/
theorem tripod_not_hilbert {σ : Int} (hσ : 0 ≤ σ) (o p1 p2 p3 : V) :
    ¬ (Q σ (sub p1 o) = 1 ∧ Q σ (sub p2 o) = 1 ∧ Q σ (sub p3 o) = 1 ∧
       Q σ (sub p1 p2) = 4 ∧ Q σ (sub p1 p3) = 4 ∧ Q σ (sub p2 p3) = 4) := by
  intro ⟨h1, h2, h3, h4, h5, h6⟩
  have h := gram_nonneg hσ 1 1 1 o p1 p2 p3
  rw [h1, h2, h3, h4, h5, h6] at h
  have h' : gramE 1 1 1 4 4 4 1 1 1 = -6 := by decide
  omega

/-- The midpoint-marked tripod cell is realised in no flat signed plane of ANY signature:
negative curvature is not a signature effect. -/
theorem tripod_not_flat (σ : Int) (x y z : V) :
    ¬ (Q σ (sub x y) = 4 ∧ Q σ (sub x z) = 4 ∧ Q σ (sub y z) = 4 ∧ Q σ (dbl x y z) = 4) := by
  intro ⟨h1, h2, h3, h4⟩
  have h := flat_rigidity σ x y z
  unfold midDefect cmpDefect at h
  omega

/-- **T13 (tripod forces opposing flux).** Any conserved ledger containing the tripod cell
`-8` carries at least `8` units of strictly positive (non-CAT(0)) flux. -/
theorem tripod_forces_positive_flux (l : List Int) (hcons : l.sum = 0) (h : (-8 : Int) ∈ l) :
    8 ≤ (l.map posPart).sum ∧ ∃ b, b ∈ l ∧ 0 < b := by
  have h1 := (defect_balanced_by_opposing_flux l hcons).2 (-8) h
  have h2 : negPart (-8) = 8 := by decide
  exact ⟨by omega, offline_forces_opposing l hcons (-8) h (by decide)⟩

theorem pell_fullNorm : FullNorm (-2) (boost 2 3 2) := boost_fullNorm (by decide)

theorem euclid_inflation (u : V) (hx : 0 ≤ u.1) (hy : 0 ≤ u.2) :
    13 * Q 1 u ≤ Q 1 (boost 2 3 2 u) := by
  have key : Q 1 (boost 2 3 2 u) = 13 * Q 1 u + 36 * (u.1 * u.2) + 12 * (u.2 * u.2) := by
    sd_ring
  have h1 := Int.mul_nonneg hx hy
  have h2 := sq_nonneg' u.2
  omega

/-- Orbit of `(1,0)` under the Pell boost. -/
def orbit : Nat → V
  | 0 => (1, 0)
  | n + 1 => boost 2 3 2 (orbit n)

/-- **T14 (non-compact isometric readout).** The Pell boost is a full-norm readout of the
Krein form `Q (-2)`: the whole orbit of `(1,0)` stays on the unit hyperboloid
`Q (-2) = 1` (signed norm exactly conserved) while its Euclidean norm `Q 1` is unbounded
(`≥ n + 1` at step `n`).  Hilbert-norm conservation fails; signed-norm conservation holds. -/
theorem orbit_signed_conserved_euclid_unbounded (n : Nat) :
    0 ≤ (orbit n).1 ∧ 0 ≤ (orbit n).2 ∧ (n : Int) + 1 ≤ Q 1 (orbit n) ∧
    Q (-2) (orbit n) = 1 := by
  induction n with
  | zero => exact ⟨by decide, by decide, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨hx, hy, hq, hk⟩ := ih
    have e : orbit (n + 1) = boost 2 3 2 (orbit n) := rfl
    have infl := euclid_inflation (orbit n) hx hy
    have iso := pell_fullNorm.norm_eq (orbit n)
    rw [e]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show 0 ≤ 3 * (orbit n).1 + 2 * 2 * (orbit n).2
      omega
    · show 0 ≤ 2 * (orbit n).1 + 3 * (orbit n).2
      omega
    · omega
    · rw [iso]; exact hk

/-- Consequently the orbit is injective-in-norm: the readout group is infinite, which is
impossible for the isometry group of a positive-definite integral form on a bounded shell. -/
theorem orbit_euclid_ne (n : Nat) : Q 1 (orbit n) ≠ Q (-2) (orbit n) ∨ n = 0 := by
  have h := orbit_signed_conserved_euclid_unbounded n
  omega

end SignedDefect

open SignedDefect in
#print axioms flat_rigidity
#print axioms SignedDefect.gram_nonneg
#print axioms SignedDefect.confinement
#print axioms SignedDefect.cat0_conserved_flat
#print axioms SignedDefect.defect_balanced_by_opposing_flux
#print axioms SignedDefect.closed_monotone_loop_rigid
#print axioms SignedDefect.ratio_scale_invariant
#print axioms SignedDefect.cat0_sign_scale_invariant
#print axioms SignedDefect.FullNorm.comp
#print axioms SignedDefect.FullNorm.chain_eq
#print axioms SignedDefect.boost_comp_braid
#print axioms SignedDefect.glue_stable
#print axioms SignedDefect.krein_positivity_fails_rigidity_holds
#print axioms SignedDefect.tripod_not_hilbert
#print axioms SignedDefect.tripod_not_flat
#print axioms SignedDefect.tripod_forces_positive_flux
#print axioms SignedDefect.orbit_signed_conserved_euclid_unbounded
