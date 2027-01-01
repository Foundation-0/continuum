import EntropicMadelung.Order

/-!
# Opposite signs of the two squared masses

Write `x, y, u` for the weights of the scalar, Ricci and two-form blocks in the quadratic part of the
action in four dimensions. After the Euler density is discarded the coefficients are
`a = x - u` for `R²`, `b = y + 4u` for `Ric²` and `c = x + y + u` for `R`. The flat propagator then has the
inverse factors `c - β (3a + b) z` (spin 0) and `c + β b z / 2` (spin 2), where `z` stands for `□`.

The derivation of these factors from the action is not formalized. It is Section S0 of the Track B report.
What follows from them is proved here over every ordered field, for all weights at once.
-/

namespace EntropicMadelung

open Lean.Grind Std

section Defs

variable {K : Type} [Field K]

/-- The coefficient of `R²`. -/
def coefA (x _y u : K) : K := x - u

/-- The coefficient of `Ric²`. -/
def coefB (_x y u : K) : K := y + 4 * u

/-- The coefficient of `R`. -/
def coefC (x y u : K) : K := x + y + u

/-- Inverse propagator factor of the scalar mode. -/
def spin0 (β x y u z : K) : K := coefC x y u - β * (3 * coefA x y u + coefB x y u) * z

/-- Inverse propagator factor of the spin-2 mode. -/
def spin2 (β x y u z : K) : K := coefC x y u + β * coefB x y u * z / 2

/-- `m₀² = c / (β (3a + b))`. -/
def m0sq (β x y u : K) : K := coefC x y u / (β * (3 * coefA x y u + coefB x y u))

/-- `m₂² = -2c / (β b)`. -/
def m2sq (β x y u : K) : K := -(2 * coefC x y u) / (β * coefB x y u)

/-- `3a + b = 3x + y + u`. -/
theorem three_a_add_b (x y u : K) : 3 * coefA x y u + coefB x y u = 3 * x + y + u := by
  unfold coefA coefB; grind

/-- `m₀²` is the only zero of the scalar factor. -/
theorem spin0_zero_iff {β x y u : K} (hβ : β ≠ 0) (h : 3 * coefA x y u + coefB x y u ≠ 0) (z : K) :
    spin0 β x y u z = 0 ↔ z = m0sq β x y u := by
  unfold spin0 m0sq
  generalize 3 * coefA x y u + coefB x y u = d at *
  generalize coefC x y u = c
  have hd : β * d ≠ 0 := by grind
  generalize β * d = e at *
  constructor <;> intro h1 <;> grind

/-- If the `R²` coefficient vanishes, the ratio of the squared masses is `-2`. -/
theorem ratio_of_a_zero {β x y u : K} (ha : coefA x y u = 0) :
    m2sq β x y u = -2 * m0sq β x y u := by
  unfold m2sq m0sq
  rw [ha]
  generalize coefB x y u = b at *
  generalize coefC x y u = c
  have h : 3 * 0 + b = b := by grind
  rw [h]
  grind

/-- The `4 × 4` Ricci model, `(x, y, u) = (0, 1, 0)`. -/
theorem ricci_masses (β : K) :
    coefC (0 : K) 1 0 = 1 ∧ coefA (0 : K) 1 0 = 0 ∧ coefB (0 : K) 1 0 = 1 ∧
      m0sq β 0 1 0 = 1 / β ∧ m2sq β 0 1 0 = -2 / β ∧ m2sq β 0 1 0 = -2 * m0sq β 0 1 0 := by
  have hc : coefC (0 : K) 1 0 = 1 := by unfold coefC; grind
  have ha : coefA (0 : K) 1 0 = 0 := by unfold coefA; grind
  have hb : coefB (0 : K) 1 0 = 1 := by unfold coefB; grind
  refine ⟨hc, ha, hb, ?_, ?_, ratio_of_a_zero ha⟩
  · unfold m0sq; rw [hc, ha, hb]; grind
  · unfold m2sq; rw [hc, hb]; grind

end Defs

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- `m₂²` is the only zero of the spin-2 factor. -/
theorem spin2_zero_iff {β x y u : K} (hβ : β ≠ 0) (h : coefB x y u ≠ 0) (z : K) :
    spin2 β x y u z = 0 ↔ z = m2sq β x y u := by
  unfold spin2 m2sq
  generalize coefB x y u = d at *
  generalize coefC x y u = c
  have hd : β * d ≠ 0 := by grind
  generalize β * d = e at *
  constructor <;> intro h1 <;> grind

/-- If `x, y ≥ 0` and `b > 0`, also `c > 0` and `3a + b > 0`. The condition `u ≥ 0` is not needed, here or in
the two theorems below. -/
theorem coef_pos {x y u : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 < y + 4 * u) :
    0 < coefC x y u ∧ 0 < coefB x y u ∧ 0 < 3 * coefA x y u + coefB x y u := by
  unfold coefA coefB coefC; grind

/-- `m₀² m₂² = -2c² / (β² b (3a + b))`. -/
theorem pole_product_eq {β x y u : K} (hβ : β ≠ 0) (hb : coefB x y u ≠ 0)
    (hd : 3 * coefA x y u + coefB x y u ≠ 0) :
    m0sq β x y u * m2sq β x y u =
      -(2 * (coefC x y u * coefC x y u)) / (β * β * (coefB x y u * (3 * coefA x y u + coefB x y u))) := by
  unfold m0sq m2sq
  generalize 3 * coefA x y u + coefB x y u = d at *
  generalize coefB x y u = b at *
  generalize coefC x y u = c
  grind

/-- **The product of the squared masses is negative** for all nonnegative weights with `y + 4u > 0` and
every nonzero coupling. -/
theorem pole_product_neg {β x y u : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 < y + 4 * u)
    (hβ : β ≠ 0) : m0sq β x y u * m2sq β x y u < 0 := by
  obtain ⟨h1, h2, h3⟩ := coef_pos hx hy hb
  rw [pole_product_eq hβ (by grind) (by grind)]
  have h4 := div_pos (OrderedRing.mul_pos (a := (2 : K)) (by grind) (OrderedRing.mul_pos h1 h1))
    (OrderedRing.mul_pos (mul_self_pos hβ) (OrderedRing.mul_pos h2 h3))
  grind

/-- **Exactly one of the two modes is tachyonic**, and the sign of the coupling decides which: the tensor
for `β > 0`, the scalar for `β < 0`. -/
theorem opposite_signs {β x y u : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 < y + 4 * u)
    (hβ : β ≠ 0) :
    (0 < β ∧ 0 < m0sq β x y u ∧ m2sq β x y u < 0) ∨
      (β < 0 ∧ m0sq β x y u < 0 ∧ 0 < m2sq β x y u) := by
  obtain ⟨h1, h2, h3⟩ := coef_pos hx hy hb
  have h := pole_product_neg hx hy hb hβ
  have hpos : 0 < β → 0 < m0sq β x y u := fun hb => div_pos h1 (OrderedRing.mul_pos hb h3)
  have hneg : β < 0 → m0sq β x y u < 0 := fun hb => by
    have h5 := div_pos h1 (OrderedRing.mul_pos (a := -β) (by grind) h3)
    unfold m0sq
    generalize 3 * coefA x y u + coefB x y u = d at *
    have : coefC x y u / (-β * d) = -(coefC x y u / (β * d)) := by grind
    grind
  have hs : 0 < β ∨ β < 0 := by grind
  rcases hs with hs | hs
  · refine .inl ⟨hs, hpos hs, ?_⟩
    have h0 := hpos hs
    rcases OrderedRing.mul_pos_iff.mp (show 0 < m0sq β x y u * -m2sq β x y u by grind) with h | h <;> grind
  · refine .inr ⟨hs, hneg hs, ?_⟩
    have h0 := hneg hs
    rcases OrderedRing.mul_pos_iff.mp (show 0 < m0sq β x y u * -m2sq β x y u by grind) with h | h <;> grind

/-- The unweighted three-block action, `(x, y, u) = (1, 1, 1)`. -/
theorem three_block_masses (β : K) :
    coefC (1 : K) 1 1 = 3 ∧ coefA (1 : K) 1 1 = 0 ∧ coefB (1 : K) 1 1 = 5 ∧
      m0sq β 1 1 1 = 3 / (5 * β) ∧ m2sq β 1 1 1 = -6 / (5 * β) ∧ m2sq β 1 1 1 = -2 * m0sq β 1 1 1 := by
  have hc : coefC (1 : K) 1 1 = 3 := by unfold coefC; grind
  have ha : coefA (1 : K) 1 1 = 0 := by unfold coefA; grind
  have hb : coefB (1 : K) 1 1 = 5 := by unfold coefB; grind
  refine ⟨hc, ha, hb, ?_, ?_, ratio_of_a_zero ha⟩
  · unfold m0sq; rw [hc, ha, hb]; grind
  · unfold m2sq; rw [hc, hb]; grind

/-- **The scalar escape.** With only the scalar block the spin-2 factor is the constant `c > 0`, so it has no
zero at all, and `m₀² = 1 / (3β)`. -/
theorem scalar_only {β x : K} (hx : 0 < x) (hβ : β ≠ 0) :
    coefB x 0 0 = 0 ∧ (∀ z, spin2 β x 0 0 z = x ∧ spin2 β x 0 0 z ≠ 0) ∧ m0sq β x 0 0 = 1 / (3 * β) := by
  have hc : coefC x 0 0 = x := by unfold coefC; grind
  have ha : coefA x 0 0 = x := by unfold coefA; grind
  have hb : coefB x 0 0 = 0 := by unfold coefB; grind
  refine ⟨hb, fun z => ?_, ?_⟩
  · have : spin2 β x 0 0 z = x := by unfold spin2; rw [hc, hb]; grind
    rw [this]; grind
  · have h1 : β * (3 * x + 0) = x * (3 * β) := by grind
    have h2 : (3 : K) * β ≠ 0 := by grind
    have h3 : x ≠ 0 := by grind
    unfold m0sq
    rw [hc, ha, hb, h1]
    generalize 3 * β = m at *
    grind

/-- **Dichotomy for nonnegative weights.** Either the two squared masses have opposite signs for every
coupling, or only the scalar block is present. There is no third way out. -/
theorem nonneg_dichotomy {x y u : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) :
    (∀ β : K, β ≠ 0 → m0sq β x y u * m2sq β x y u < 0) ∨ (y = 0 ∧ u = 0) := by
  by_cases hb : 0 < y + 4 * u
  · exact .inl fun β hβ => pole_product_neg hx hy hb hβ
  · exact .inr (by grind)

/-- **Nonnegativity is needed.** The weights `(1, -4, 1)` give the Euler density, with neither pole. The
weights `(2, -5, 1)` give two squared masses of the same sign. -/
theorem signed_weights_control :
    (coefB (1 : K) (-4) 1 = 0 ∧ 3 * coefA (1 : K) (-4) 1 + coefB (1 : K) (-4) 1 = 0) ∧
      (∀ β : K, β ≠ 0 → m0sq β 2 (-5) 1 = -1 / β ∧ m2sq β 2 (-5) 1 = -4 / β ∧
        0 < m0sq β 2 (-5) 1 * m2sq β 2 (-5) 1) := by
  refine ⟨by unfold coefA coefB; grind, fun β hβ => ?_⟩
  have hc : coefC (2 : K) (-5) 1 = -2 := by unfold coefC; grind
  have ha : coefA (2 : K) (-5) 1 = 1 := by unfold coefA; grind
  have hb : coefB (2 : K) (-5) 1 = -1 := by unfold coefB; grind
  have h0 : m0sq β 2 (-5) 1 = -1 / β := by unfold m0sq; rw [hc, ha, hb]; grind
  have h2 : m2sq β 2 (-5) 1 = -4 / β := by unfold m2sq; rw [hc, hb]; grind
  refine ⟨h0, h2, ?_⟩
  have h3 := mul_self_pos (a := 1 / β) (by grind)
  rw [h0, h2]
  have : -1 / β * (-4 / β) = 4 * (1 / β * (1 / β)) := by grind
  grind

end EntropicMadelung
