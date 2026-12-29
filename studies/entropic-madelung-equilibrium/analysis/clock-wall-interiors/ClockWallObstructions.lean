import Init

/-!
# Algebraic tests for the clock wall and static comparators

Status: compiled and kernel-verified. Toolchain v4.37.1.

The differential equations, sign choices and finite partitions enter as
hypotheses. We prove implications in the ordered field of the calculation.
The static surface gravity test requires a static horizon. In the homogeneous
clock continuation the relevant tests concern area and the norm of the
translation generator instead. Entropy uses equal-volume atoms.
-/

set_option autoImplicit false

namespace ClockWallObstructions

open Lean.Grind Std

section Geometry

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Static comparator f = 1 - r² ψ(H), H = 2M/r³, w = dψ/dH.
At a root, the signed gravity κ satisfies 2κ = f'. -/
theorem static_gravity_iff {r H dH ψ w κ : R} (hr : 0 < r)
    (hH : r * dH = -3 * H)
    (hk : 2 * κ = -2 * r * ψ - r * r * w * dH) :
    κ = 0 ↔ 3 * H * w = 2 * ψ := by
  have h : 2 * κ = r * (3 * H * w - 2 * ψ) := by
    calc
      2 * κ = -2 * r * ψ - r * w * (r * dH) := by rw [hk]; grind
      _ = r * (3 * H * w - 2 * ψ) := by rw [hH]; grind
  constructor
  · intro hz
    have hp : r * (3 * H * w - 2 * ψ) = 0 := by rw [← h, hz, Semiring.mul_zero]
    have hne : r ≠ 0 := by grind
    have he := (Field.of_mul_eq_zero hp).resolve_left hne
    grind
  · intro he
    rw [he] at h
    grind

/-- For a Reissner-Nordström inner root, the magnitude κ is strictly
positive whenever the two radii are distinct. -/
theorem rn_inner_gravity_pos {inner outer κ : R} (hr : 0 < inner) (hg : inner < outer)
    (h : inner * inner * (2 * κ) = outer - inner) : 0 < κ := by
  have hp := OrderedRing.mul_pos hr hr
  have ht : inner * inner * 0 < inner * inner * (2 * κ) := by
    rw [Semiring.mul_zero, h]
    grind
  have := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hp).mp ht
  grind

/-- With T = r/w, σ = -H w'/w, slope = r T'/T.
This uses the neutral law r H' = -3H. -/
theorem twist_threshold {H w dw σ slope : R} (hw : w ≠ 0)
    (hσ : w * σ = -(H * dw)) (hs : w * slope = w + 3 * H * dw) :
    slope = 1 - 3 * σ ∧ (0 ≤ slope ↔ 3 * σ ≤ 1) := by
  have hp : w * (slope - (1 - 3 * σ)) = 0 := by grind
  have he := (Field.of_mul_eq_zero hp).resolve_left hw
  grind

/-- For H = (2Mr-Q²)/r⁴, set A = 2Mr-Q², B = Q². The derivative of
log T has a charge correction even when the wall law is unchanged. -/
theorem charged_twist_threshold {A B σ slope : R} (ha : 0 < A)
    (hs : A * slope = A - σ * (3 * A - B)) :
    0 ≤ slope ↔ σ * (3 * A - B) ≤ A := by
  have h := Field.IsOrdered.mul_le_mul_iff_of_pos_left (a := 0) (b := slope) ha
  rw [Semiring.mul_zero, hs] at h
  grind

/-- A static zero with vanishing first derivative has f'' = -3Hw(1-3σ).
Requiring a third-order or higher zero pins the local exponent. -/
theorem second_derivative_iff {H w σ second : R} (hH : 0 < H) (hw : 0 < w)
    (hs : second = -(3 * H * w * (1 - 3 * σ))) :
    second = 0 ↔ 3 * σ = 1 := by
  have hp := OrderedRing.mul_pos hH hw
  constructor
  · intro hz
    have he : H * w * (1 - 3 * σ) = 0 := by grind
    have hne : H * w ≠ 0 := by grind
    have := (Field.of_mul_eq_zero he).resolve_left hne
    grind
  · intro he
    rw [he] at hs
    grind

/-- If σ ≥ 1, even the weak twist sign condition fails. -/
theorem hard_tail {σ slope : R} (hs : slope = 1 - 3 * σ) (ht : 1 ≤ σ) :
    slope ≤ -2 ∧ slope < 0 := by grind

/-- Turning point of the homogeneous clock law. K is the expansion,
and E and C denote the potential and its ceiling. -/
theorem expansion_cap {E C K : R} (hc : 0 < C)
    (hlaw : 2 * C * K ^ 2 = 3 * E * (C - E)) :
    8 * K ^ 2 ≤ 3 * C := by
  have hs : 0 ≤ (C - 2 * E) ^ 2 := OrderedRing.sq_nonneg
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hc).mp
  grind

/-- Constraint with u = 1/r², q = Q²u² and stream contribution d. -/
theorem charge_floor {u q d E C s : R} (hd : 0 ≤ d) (hc : E ≤ C)
    (h : 6 * s ^ 2 - 2 * u + 2 * q + 2 * d = E) :
    2 * q ≤ C + 2 * u := by
  have hs : 0 ≤ s ^ 2 := OrderedRing.sq_nonneg
  grind

/-- On a slice with nonzero volume coefficient a r² the z translation
has strictly positive squared norm. Global control of the volume requires
the evolution equations. -/
theorem translation_spacelike {a r : R} (hv : a * r ^ 2 ≠ 0) : 0 < a ^ 2 := by
  apply OrderedRing.sq_pos
  intro hz
  apply hv
  rw [hz, Semiring.zero_mul]

end Geometry

section Matter

variable {R : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Orthonormal type-I stress with two identical angular pressures. -/
def NEC (ρ pz pt : R) : Prop := 0 ≤ ρ + pz ∧ 0 ≤ ρ + pt
def WEC (ρ pz pt : R) : Prop := NEC ρ pz pt ∧ 0 ≤ ρ
def DEC (ρ pz pt : R) : Prop := WEC ρ pz pt ∧ pz ≤ ρ ∧ pt ≤ ρ
def SEC (ρ pz pt : R) : Prop := NEC ρ pz pt ∧ 0 ≤ ρ + pz + 2 * pt

/-- Physical Maxwell stress plus the two balanced null streams. -/
theorem matter_conditions {q d : R} (hq : 0 ≤ q) (hd : 0 ≤ d) :
    DEC (q + d) (-q + d) q ∧ SEC (q + d) (-q + d) q := by
  unfold DEC SEC WEC NEC
  grind

/-- For x = E/Ec, t = clock rate, 2D = xE and 3L = 4xt. -/
theorem clock_stress_bound {x E t D L : R} (hx : 0 ≤ x) (hE : 0 ≤ E)
    (ht : E ≤ t) (hD : 2 * D = x * E) (hL : 3 * L = 4 * x * t) :
    0 ≤ D ∧ 8 * D ≤ 3 * L ∧ 2 * D ≤ L := by
  have h₁ := OrderedRing.mul_nonneg hx hE
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left ht hx
  grind

/-- Effective Einstein stress. The transverse sum retains one copy of d. -/
theorem effective_nec (q d D L : R) :
    NEC (q + d - D) (-q + d + D - L) (q + D - L) ↔
      L ≤ 2 * d ∧ L ≤ 2 * q + d := by
  unfold NEC
  grind

theorem effective_sec (q d D L : R) :
    SEC (q + d - D) (-q + d + D - L) (q + D - L) ↔
      (L ≤ 2 * d ∧ L ≤ 2 * q + d) ∧ 3 * L ≤ 2 * (q + d + D) := by
  unfold SEC
  rw [effective_nec]
  grind

theorem effective_dec_iff {q d D L : R} (hq : 0 ≤ q) (hd : 0 ≤ d) (hb : 2 * D ≤ L) :
    DEC (q + d - D) (-q + d + D - L) (q + D - L) ↔
      NEC (q + d - D) (-q + d + D - L) (q + D - L) := by
  unfold DEC WEC NEC
  grind

theorem nec_failure_without_streams {q D L : R} (hL : 0 < L) :
    ¬ NEC (q + 0 - D) (-q + 0 + D - L) (q + D - L) := by
  rw [effective_nec]
  grind

/-- Even with streams, at E = Ec one has 3L > 4(q+d). -/
theorem peak_violation {E u s q d D L : R} (hE : 0 < E)
    (hc : 6 * s ^ 2 - 2 * u + 2 * q + 2 * d = E)
    (hL : 3 * L = 4 * (E + u + 3 * s ^ 2)) :
    ¬ NEC (q + d - D) (-q + d + D - L) (q + D - L) := by
  have hs : 0 ≤ s ^ 2 := OrderedRing.sq_nonneg
  rw [effective_nec]
  grind

/-- Already for x ≥ 1/2 the SEC trace term is strictly negative. -/
theorem sec_trace_negative {x E u s q d D L : R} (hx : 1 ≤ 2 * x)
    (hE : 0 < E) (hu : 0 ≤ u) (hc : 6 * s ^ 2 - 2 * u + 2 * q + 2 * d = E)
    (hD : 2 * D = x * E) (hL : 3 * L = 4 * x * (E + u + 3 * s ^ 2)) :
    q + d - D + (-q + d + D - L) + 2 * (q + D - L) < 0 := by
  have hs : 0 ≤ s ^ 2 := OrderedRing.sq_nonneg
  have h₁ := OrderedRing.mul_pos (a := 3 * x - 1) (by grind) hE
  have h₂ := OrderedRing.mul_nonneg (a := 4 * x - 2) (b := u + 3 * s ^ 2)
    (by grind) (by grind)
  grind

end Matter

section Entropy

variable {R : Type} [Field R]

/-- Additive score of a finite list. Entropy uses h(p) = -p log p. -/
def score (h : R → R) (xs : List R) : R := xs.foldr (fun p z => h p + z) 0

theorem score_perm (h : R → R) {xs ys : List R} (hp : xs.Perm ys) :
    score h xs = score h ys := by
  unfold score
  exact hp.foldr_eq' (f := fun (p z : R) => h p + z) (fun _ _ _ _ _ => by grind) 0

/-- One block of equal-volume atoms. Mass matching characterizes the
constant average q. The logarithm enters only through a function ℓ. -/
theorem block_gap (ℓ : R → R) (q : R) (xs : List R)
    (hm : score (fun p => p) xs = score (fun _ => q) xs) :
    score (fun _ => -q * ℓ q) xs - score (fun p => -p * ℓ p) xs =
      score (fun p => p * (ℓ p - ℓ q)) xs := by
  have h : ∀ ys : List R,
      score (fun _ => -q * ℓ q) ys - score (fun p => -p * ℓ p) ys =
        score (fun p => p * (ℓ p - ℓ q)) ys +
          (score (fun p => p) ys - score (fun _ => q) ys) * ℓ q := by
    intro ys
    induction ys with
    | nil => simp only [score, List.foldr_nil]; grind
    | cons p ys ih => simp only [score, List.foldr_cons] at ih ⊢; grind
  have he := h xs
  rw [hm] at he
  grind

/-- Gap between a law and its coarsening, including repetitions of the
block average at each atom. -/
def gap (h : R → R) (fine coarse : List R) : R := score h coarse - score h fine

/-- Reversible permutation gives zero fine change and leaves all apparent
change in the difference of the two coarse-graining gaps. -/
theorem reversible_change (h : R → R) {x y : List R} (hp : x.Perm y) (cx cy : List R) :
    score h y = score h x ∧ score h cy - score h cx = gap h y cy - gap h x cx := by
  unfold gap
  rw [score_perm h hp]
  grind

/-- j and k are the atomwise averages over the forward join and its
transported backward join. Transport is expressed by the second permutation.
The unresolved subcell score cancels exactly. -/
theorem refined_change (h : R → R) {x y j k : List R}
    (hp : x.Perm y) (hj : j.Perm k) (cx cy : List R) :
    gap h x j = gap h y k ∧
      score h cy - score h cx = gap h k cy - gap h j cx ∧
      score h cy - score h cx + gap h j cx + gap h x j = gap h y cy := by
  unfold gap
  rw [score_perm h hp, score_perm h hj]
  grind

/-- Sharp two-site remainder in the amplitude estimate. -/
theorem fisher_remainder (x y : R) :
    2 * (x ^ 2 + y ^ 2) * (x - y) ^ 2 - (x ^ 2 - y ^ 2) ^ 2 =
      ((x - y) ^ 2) ^ 2 := by grind

/-- Single undirected edge of the discrete integration by parts formula. -/
theorem bohm_edge (x y : R) :
    x * (y - x) + y * (x - y) = -((x - y) ^ 2) := by grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem fisher_bound (x y : R) :
    (x ^ 2 - y ^ 2) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) * (x - y) ^ 2 := by
  have hs : 0 ≤ ((x - y) ^ 2) ^ 2 := OrderedRing.sq_nonneg
  rw [← fisher_remainder] at hs
  grind

/-- Once the two directional Pinsker bounds and the two Fisher budgets
are supplied, the common unresolved gap U tightens both endpoints. -/
theorem apparent_change_bounds {δ mf mb U bf bb ef eb : R}
    (hδ : δ = mb - mf) (hf : mf + U ≤ bf) (hb : mb + U ≤ bb)
    (hpf : ef ^ 2 ≤ 2 * mf) (hpb : eb ^ 2 ≤ 2 * mb) :
    eb ^ 2 + 2 * U - 2 * bf ≤ 2 * δ ∧
      2 * δ ≤ 2 * bb - ef ^ 2 - 2 * U := by grind

end Entropy

end ClockWallObstructions
