/-
SPDX-License-Identifier: Apache-2.0
TraceOneGram.lean

Exact polynomial identities behind the trace-one Gram moment diagram
(E, F) = (e_2(S), e_3(S)) in dimension three, in pure `Init` Lean 4.36.0
(no Mathlib, no imports, no `sorry`, no `native_decide`).

Scope. Statements are over `Int` and are homogeneous in the trace
`s = a + b + c`. Scaling and clearing denominators therefore covers every
rational spectrum; the trace-one forms are the specialisation `s = 1`.
The square root `r = sqrt (1 - 3 E)` appears as a hypothesis
`r * r = q`, `0 ≤ r`, so no real-number library is needed.
The real-spectrum statement for symmetric matrices is NOT formalised here.

Notation. `a b c` are the eigenvalues of S, `s = a + b + c`,
`E = ab + bc + ca`, `F = abc`, `q = s^2 - 3 E`, and
`D = 27 F - 9 s E + 2 s^3 = (3a - s)(3b - s)(3c - s)`.
-/

namespace TraceOneGram

def e2 (a b c : Int) : Int := a * b + b * c + c * a
def e3 (a b c : Int) : Int := a * b * c
def qq (a b c : Int) : Int := (a + b + c) ^ 2 - 3 * e2 a b c
def detK (a b c : Int) : Int :=
  27 * e3 a b c - 9 * (a + b + c) * e2 a b c + 2 * (a + b + c) ^ 3

/-! ## Elementary order lemmas -/

theorem sq_lt_sq_of_lt (x y : Int) (hx : 0 ≤ x) (h : x < y) : x * x < y * y :=
  Int.mul_self_lt_mul_self hx h

theorem sq_nonneg' (x : Int) : 0 ≤ x ^ 2 := by
  have e : x ^ 2 = x * x := by grind
  rcases Int.le_total 0 x with h | h
  · rw [e]; exact Int.mul_nonneg h h
  · rw [e]; exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem abs_le_of_sq_le (D X : Int) (hX : 0 ≤ X) (h : D * D ≤ X * X) :
    -X ≤ D ∧ D ≤ X := by
  constructor
  · rcases Int.lt_or_le D (-X) with hc | hc
    · have h1 := sq_lt_sq_of_lt X (-D) hX (by omega)
      have e : (-D) * (-D) = D * D := by grind
      omega
    · exact hc
  · rcases Int.lt_or_le X D with hc | hc
    · have h1 := sq_lt_sq_of_lt X D hX hc
      omega
    · exact hc

theorem eq_of_sq_eq (r c : Int) (hr : 0 ≤ r) (hc : 0 ≤ c) (h : r * r = c * c) :
    r = c := by
  rcases Int.lt_trichotomy r c with h1 | h1 | h1
  · have h2 := sq_lt_sq_of_lt r c hr h1
    omega
  · exact h1
  · have h2 := sq_lt_sq_of_lt c r hc h1
    omega

/-! ## Determinant identity: det(3S - sI) = 27F - 9sE + 2s^3 -/

theorem det_identity (a b c : Int) :
    (3 * a - (a + b + c)) * (3 * b - (a + b + c)) * (3 * c - (a + b + c))
      = detK a b c := by
  unfold detK e2 e3; grind

/-- Trace-one form: `(3a-1)(3b-1)(3c-1) = 27F - 9E + 2`. -/
theorem det_identity_trace_one (a b c : Int) (h : a + b + c = 1) :
    (3 * a - 1) * (3 * b - 1) * (3 * c - 1)
      = 27 * e3 a b c - 9 * e2 a b c + 2 := by
  have h1 := det_identity a b c
  unfold detK at h1
  rw [h] at h1
  simpa using h1

/-- The determinant vanishes exactly when `3 * eigenvalue = trace` for some eigenvalue. -/
theorem detK_eq_zero_iff (a b c : Int) :
    detK a b c = 0 ↔
      (3 * a = a + b + c ∨ 3 * b = a + b + c ∨ 3 * c = a + b + c) := by
  rw [← det_identity]
  constructor
  · intro h
    rcases Int.mul_eq_zero.mp h with h1 | h1
    · rcases Int.mul_eq_zero.mp h1 with h2 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  · intro h
    rcases h with h | h | h
    · have e : 3 * a - (a + b + c) = 0 := by omega
      rw [e]; simp
    · have e : 3 * b - (a + b + c) = 0 := by omega
      rw [e]; simp
    · have e : 3 * c - (a + b + c) = 0 := by omega
      rw [e]; simp

/-- Singular segment: eigenvalues `(u, u+t, u-t)` always give `det = 0`
(trace `3u`, the middle eigenvalue equals the mean). -/
theorem segment_det_zero (u t : Int) : detK u (u + t) (u - t) = 0 := by
  unfold detK e2 e3; grind

/-! ## Variance bound: E ≤ 1/3 -/

theorem two_qq_eq (a b c : Int) :
    2 * qq a b c = (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by
  unfold qq e2; grind

theorem qq_nonneg (a b c : Int) : 0 ≤ qq a b c := by
  have h := two_qq_eq a b c
  have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg' _
  have h2 : 0 ≤ (b - c) ^ 2 := sq_nonneg' _
  have h3 : 0 ≤ (c - a) ^ 2 := sq_nonneg' _
  omega

/-- Homogeneous `3 E ≤ s^2`. -/
theorem three_e2_le (a b c : Int) : 3 * e2 a b c ≤ (a + b + c) ^ 2 := by
  have h := qq_nonneg a b c
  unfold qq at h
  omega

/-- Trace-one form: `1 - 3E = ((a-b)^2 + (b-c)^2 + (c-a)^2) / 2 ≥ 0`. -/
theorem one_sub_three_e2 (a b c : Int) (h : a + b + c = 1) :
    2 * (1 - 3 * e2 a b c) = (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by
  have h1 := two_qq_eq a b c
  unfold qq at h1
  rw [h] at h1
  simpa using h1

theorem three_e2_le_one (a b c : Int) (h : a + b + c = 1) : 3 * e2 a b c ≤ 1 := by
  have h1 := three_e2_le a b c
  rw [h] at h1
  simpa using h1

/-! ## Cubic discriminant factorisation and the sharp envelope -/

/-- `4 q^3 - D^2 = 27 ((a-b)(b-c)(c-a))^2`. -/
theorem disc_identity (a b c : Int) :
    4 * qq a b c ^ 3 - detK a b c ^ 2
      = 27 * ((a - b) * (b - c) * (c - a)) ^ 2 := by
  unfold qq detK e2 e3; grind

theorem detK_sq_le (a b c : Int) : detK a b c ^ 2 ≤ 4 * qq a b c ^ 3 := by
  have h := disc_identity a b c
  have h1 : 0 ≤ ((a - b) * (b - c) * (c - a)) ^ 2 := sq_nonneg' _
  omega

/-- Sharp envelope for `D`: `|D| ≤ 2 r^3` where `r * r = q`, `r ≥ 0`. -/
theorem detK_abs_le (a b c r : Int) (hr : 0 ≤ r) (hq : r * r = qq a b c) :
    -(2 * r ^ 3) ≤ detK a b c ∧ detK a b c ≤ 2 * r ^ 3 := by
  have h1 := detK_sq_le a b c
  have h2 : detK a b c * detK a b c ≤ (2 * r ^ 3) * (2 * r ^ 3) := by
    have e : qq a b c = r * r := hq.symm
    rw [e] at h1
    grind
  have h3 : 0 ≤ 2 * r ^ 3 := by
    have e : r ^ 3 = r * (r * r) := by grind
    have h4 : 0 ≤ r * (r * r) := Int.mul_nonneg hr (Int.mul_nonneg hr hr)
    omega
  exact abs_le_of_sq_le _ _ h3 h2

/-- Homogeneous envelope in `(E, F)` coordinates:
`s^3 - 3 s q - 2 r^3 ≤ 27 F ≤ s^3 - 3 s q + 2 r^3`. -/
theorem envelope (a b c r : Int) (hr : 0 ≤ r) (hq : r * r = qq a b c) :
    (a + b + c) ^ 3 - 3 * (a + b + c) * (r * r) - 2 * r ^ 3 ≤ 27 * e3 a b c ∧
    27 * e3 a b c ≤ (a + b + c) ^ 3 - 3 * (a + b + c) * (r * r) + 2 * r ^ 3 := by
  have h := detK_abs_le a b c r hr hq
  have e : detK a b c = 27 * e3 a b c - ((a + b + c) ^ 3 - 3 * (a + b + c) * (r * r)) := by
    rw [hq]; unfold detK qq e2 e3; grind
  omega

/-- Trace-one envelope: with `r^2 = 1 - 3E`,
`1 - 3 r^2 - 2 r^3 ≤ 27 F ≤ 1 - 3 r^2 + 2 r^3`. -/
theorem envelope_trace_one (a b c r : Int) (h : a + b + c = 1) (hr : 0 ≤ r)
    (hq : r * r = 1 - 3 * e2 a b c) :
    1 - 3 * (r * r) - 2 * r ^ 3 ≤ 27 * e3 a b c ∧
    27 * e3 a b c ≤ 1 - 3 * (r * r) + 2 * r ^ 3 := by
  have hq' : r * r = qq a b c := by
    unfold qq; rw [h]; simpa using hq
  have := envelope a b c r hr hq'
  rw [h] at this
  simpa using this

/-- Positivity branch of the lower envelope: `F ≥ 0` for non-negative eigenvalues. -/
theorem e3_nonneg (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ e3 a b c := by
  unfold e3
  exact Int.mul_nonneg (Int.mul_nonneg ha hb) hc

/-! ## Equality characterisation -/

/-- The envelope is attained (`D^2 = 4 q^3`) exactly on the double-eigenvalue locus. -/
theorem envelope_tight_iff (a b c : Int) :
    detK a b c ^ 2 = 4 * qq a b c ^ 3 ↔ (a = b ∨ b = c ∨ c = a) := by
  have h := disc_identity a b c
  constructor
  · intro he
    have h0 : 27 * ((a - b) * (b - c) * (c - a)) ^ 2 = 0 := by omega
    have h1 : ((a - b) * (b - c) * (c - a)) ^ 2 = 0 := by omega
    have h2 : (a - b) * (b - c) * (c - a) = 0 := by
      rcases Int.mul_eq_zero.mp (show ((a - b) * (b - c) * (c - a)) *
        ((a - b) * (b - c) * (c - a)) = 0 by grind) with h3 | h3 <;> exact h3
    rcases Int.mul_eq_zero.mp h2 with h3 | h3
    · rcases Int.mul_eq_zero.mp h3 with h4 | h4
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  · intro he
    have h0 : (a - b) * (b - c) * (c - a) = 0 := by
      rcases he with e | e | e
      · have : a - b = 0 := by omega
        rw [this]; simp
      · have : b - c = 0 := by omega
        rw [this]; simp
      · have : c - a = 0 := by omega
        rw [this]; simp
    rw [h0] at h
    omega

/-- Branch `a = b`, third eigenvalue above: `D = +2 r^3` (upper boundary). -/
theorem branch_upper (a c r : Int) (hr : 0 ≤ r) (hq : r * r = qq a a c) (hca : a ≤ c) :
    detK a a c = 2 * r ^ 3 := by
  have e : r * r = (c - a) * (c - a) := by
    rw [hq]; unfold qq e2; grind
  have h := eq_of_sq_eq r (c - a) hr (by omega) e
  subst h
  unfold detK e2 e3; grind

/-- Branch `a = b`, third eigenvalue below: `D = -2 r^3` (lower boundary). -/
theorem branch_lower (a c r : Int) (hr : 0 ≤ r) (hq : r * r = qq a a c) (hac : c ≤ a) :
    detK a a c = -(2 * r ^ 3) := by
  have e : r * r = (a - c) * (a - c) := by
    rw [hq]; unfold qq e2; grind
  have h := eq_of_sq_eq r (a - c) hr (by omega) e
  subst h
  unfold detK e2 e3; grind

end TraceOneGram
