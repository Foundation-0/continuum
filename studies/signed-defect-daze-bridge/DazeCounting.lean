import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter Real
open scoped Topology
noncomputable section
namespace DazeCounting

/-- Continuous phase of (-d + iu)/(d + iu) for d > 0. -/
def phase (d u : ℝ) := -π - 2 * arctan (u / d)

theorem phase_coordinates {d : ℝ} (hd : 0 < d) (u : ℝ) :
    cos (phase d u) = (u^2 - d^2) / (d^2 + u^2) ∧
    sin (phase d u) = 2*d*u / (d^2 + u^2) := by
  have hs : 0 < (d^2 + u^2) / d^2 := by positivity
  have hr := Real.sq_sqrt hs.le
  simp only [phase, cos_sub, sin_sub, cos_neg, sin_neg, cos_pi, sin_pi,
    cos_two_mul, sin_two_mul, cos_arctan, sin_arctan]
  constructor <;> field_simp <;> rw [hr] <;> field_simp <;> ring

theorem phase_velocity {d : ℝ} (hd : 0 < d) (u : ℝ) :
    HasDerivAt (phase d) (-2 * d / (d ^ 2 + u ^ 2)) u := by
  have h := ((hasDerivAt_arctan (u / d)).comp u
    ((hasDerivAt_id' u).div_const d)).const_mul (2 : ℝ)
  convert h.const_sub (-π) using 1
  · rfl
  field_simp

theorem velocity_negative {d : ℝ} (hd : 0 < d) (u : ℝ) :
    -2 * d / (d ^ 2 + u ^ 2) < 0 := by
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Symmetric window in units of the distance from the line. -/
theorem full_turn {d : ℝ} (hd : 0 < d) :
    Tendsto (fun r : ℝ => phase d (r*d) - phase d (-(r*d))) atTop (𝓝 (-2*π)) := by
  have h : Tendsto arctan atTop (𝓝 (π / 2)) := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have he : (fun r : ℝ => phase d (r*d) - phase d (-(r*d))) =
      fun r => -4 * arctan r := by
    funext r
    simp only [phase, neg_div, mul_div_cancel_right₀ _ hd.ne', arctan_neg]
    ring
  rw [he, show -2*π = -4 * (π/2) by ring]
  exact tendsto_const_nhds.mul h

theorem count_squeeze (total line pairs registered : ℕ)
    (partition : total = line + 2 * pairs) (sound : registered ≤ line)
    (loss : total ≤ registered + 1) : pairs = 0 ∧ total = line := by
  omega

/-- A phase lattice of sufficiently small spacing hits any open interval. -/
theorem lattice_hit (a b offset step : ℝ) (hp : 0 < step) (hs : step < b-a) :
    ∃ k : ℤ, a < offset + k*step ∧ offset + k*step < b := by
  let x := (a-offset)/step
  refine ⟨⌊x⌋ + 1, ?_⟩
  have h₁ := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one x)
  have h₂ := (le_div_iff₀ hp).mp (Int.floor_le x)
  push_cast
  constructor <;> linarith

#print axioms lattice_hit
#print axioms phase_coordinates
#print axioms phase_velocity
#print axioms velocity_negative
#print axioms full_turn
#print axioms count_squeeze
end DazeCounting
