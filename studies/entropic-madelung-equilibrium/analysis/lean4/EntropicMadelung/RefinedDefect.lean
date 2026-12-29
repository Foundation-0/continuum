import EntropicMadelung.FiniteResolutionEquilibrium

/-!
# The one-step error of a coarse law depends only on the one-step refinement

Ported from continuum PR #104 (branch `bayan/hopeful-maxwell-dx5lud`, author `orda-aska`),
originally offered to this package when it sat at commit `59ac112`.
It uses this package's definitions `mass`, `avg`, `inner`, `Resolved` and its theorems
`inner_avg_left` and `avg_coarse_fine`. It imports only this package, and so only `Init`.

Setting: a finite weighted space, a coarse partition with labels `b`, an evolution `σ`, and a
finer partition with labels `c` whose cells determine the block now and the block after one step.
The one-step refinement `P ∨ Φ⁻¹P` is the coarsest such `c`.

For a density `f`, `inner w f (fun i => ind (b (σ i) = k))` is the mass that lands in block `k`
after one step. The coarse law replaces `f` by its block average `avg w b f`.
-/

namespace EntropicMadelung

open Lean.Grind Std

variable {K : Type} [Field K] {n : Nat} {w : Fin n → K} {b c : Fin n → Nat}

/-- The block average depends on the function only through its values. -/
theorem avg_congr (b : Fin n → Nat) (i : Fin n) {u u' : Fin n → K} (h : ∀ j, u j = u' j) :
    avg w b u i = avg w b u' i := by
  show (sum fun j => ind (b j = b i) * (w j * u j)) / mass w b i =
    (sum fun j => ind (b j = b i) * (w j * u' j)) / mass w b i
  rw [sum_congr fun j => by rw [h j]]

/-- The indicator of "lands in block `k` after one step" is constant on the cells of `c`. -/
theorem next_block_resolved {σ : Fin n → Fin n} (hσ : ∀ i j, c i = c j → b (σ i) = b (σ j)) (k : Nat) :
    Resolved c fun i => (ind (b (σ i) = k) : K) := fun i j h => by
  show ind (b (σ i) = k) = ind (b (σ j) = k)
  rw [hσ i j h]

/-- **The defect of the coarse law sees the density only through its average over the refinement.**
For every observable `g` that is constant on the cells of `c`,
`⟨f, g⟩ - ⟨Π_b f, g⟩ = ⟨Π_c f, g⟩ - ⟨Π_b f, g⟩`. -/
theorem defect_refined (hc : ∀ i, mass w c i ≠ 0) {g : Fin n → K} (hg : Resolved c g) (f : Fin n → K) :
    inner w f g - inner w (avg w b f) g = inner w (avg w c f) g - inner w (avg w b f) g := by
  rw [inner_avg_left hc hg]

/-- The same for the mass that lands in block `k` after one step of `σ`. -/
theorem one_step_defect_refined (hc : ∀ i, mass w c i ≠ 0) {σ : Fin n → Fin n}
    (hσ : ∀ i j, c i = c j → b (σ i) = b (σ j)) (k : Nat) (f : Fin n → K) :
    inner w f (fun i => ind (b (σ i) = k)) - inner w (avg w b f) (fun i => ind (b (σ i) = k)) =
      inner w (avg w c f) (fun i => ind (b (σ i) = k)) -
        inner w (avg w b f) (fun i => ind (b (σ i) = k)) :=
  defect_refined hc (next_block_resolved hσ k) f

/-- **Two densities with the same averages over the refinement have the same defect.** The part of
the hidden entropy below the refinement, `D(f ‖ Π_c f)`, therefore cannot enter any bound on it. -/
theorem defect_blind_below_refinement (hc : ∀ i, mass w c i ≠ 0) (hbc : ∀ i j, c i = c j → b i = b j)
    {g : Fin n → K} (hg : Resolved c g) {f f' : Fin n → K} (h : ∀ i, avg w c f i = avg w c f' i) :
    inner w f g - inner w (avg w b f) g = inner w f' g - inner w (avg w b f') g := by
  have e1 : inner w f g = inner w f' g := by
    rw [← inner_avg_left hc hg f, ← inner_avg_left hc hg f']
    exact sum_congr fun i => by rw [h i]
  have e2 : ∀ i, avg w b f i = avg w b f' i := fun i => by
    rw [← avg_coarse_fine hc hbc f i, ← avg_coarse_fine hc hbc f' i]
    exact avg_congr b i h
  rw [e1]
  exact congrArg _ (sum_congr fun i => by rw [e2 i])

end EntropicMadelung
