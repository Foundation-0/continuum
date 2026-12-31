/-
SPDX-License-Identifier: Apache-2.0
TraceOneGram/Envelope.lean

Exact polynomial identities behind the trace-one Gram moment diagram
(E, F) = (e_2(S), e_3(S)) in dimension three, in pure `Init` Lean 4.36.0.

Scope. Statements are over `Int` and are homogeneous in the trace
`s = a + b + c`. The squared polynomial inequality detK_sq_le extends to rational spectra
by clearing denominators. The separate unsquared envelope requires an
integer r with `r * r = q`, `0 ≤ r`; not every integer or rational spectrum
has such a square root. The trace-one integer forms specialise to `s = 1`.
The real-spectrum statement for symmetric matrices is NOT formalised here.

Notation. `a b c` are the eigenvalues of S, `s = a + b + c`,
`E = ab + bc + ca`, `F = abc`, `q = s^2 - 3 E`, and
`D = 27 F - 9 s E + 2 s^3 = (3a - s)(3b - s)(3c - s)`.
-/

import TraceOneGram.Polynomial

namespace TraceOneGram
open Arith

def e2 (a b c : Int) : Int := a * b + b * c + c * a
def e3 (a b c : Int) : Int := a * b * c
def qq (a b c : Int) : Int := (a + b + c) ^ 2 - 3 * e2 a b c
def detK (a b c : Int) : Int :=
  27 * e3 a b c - 9 * (a + b + c) * e2 a b c + 2 * (a + b + c) ^ 3

/-! ## Elementary order lemmas -/

theorem sq_lt_sq_of_lt (x y : Int) (hx : 0 ≤ x) (h : x < y) : x * x < y * y := by
  obtain ⟨k,hk⟩ := (izdiff_le_iff_nonneg (x+1) y).mp h
  let z := Int.ofNat k
  have hz : 0 ≤ z := Int.natCast_nonneg k
  change x*x+1 ≤ y*y
  apply leOfSub
  change y = x+1+z at hk
  rw [hk, show (x+1+z)*(x+1+z)-(x*x+1) = (x+x)*(1+z)+(z+z)+z*z by poly [x, z]]
  exact nnAdd (nnAdd (imul_nonneg_af (nnAdd hx hx) (nnAdd (by decide) hz))
    (nnAdd hz hz)) (isq_nonneg_af _)

theorem sq_nonneg' (x : Int) : 0 ≤ x ^ 2 := by
  exact nnSquare x

theorem abs_le_of_sq_le (D X : Int) (hX : 0 ≤ X) (h : D * D ≤ X * X) :
    -X ≤ D ∧ D ≤ X := by
  have bound (y : Int) (hy : y*y ≤ X*X) : y ≤ X := by
    apply leOfSub
    have p := subNN hy
    rw [show X*X-y*y = (X+y)*(X-y) by poly [X, y]] at p
    have sign : (0 ≤ X+y ∧ X+y ≠ 0) ∨ 0 ≤ -(X+y) := by
      cases X+y with
      | ofNat n =>
        cases n with
        | zero => exact .inr (by decide)
        | succ k => exact .inl ⟨Int.natCast_nonneg _, fun e => Nat.noConfusion (Int.ofNat.inj e)⟩
      | negSucc n => exact .inr (Int.natCast_nonneg (n+1))
    rcases sign with ⟨hn,he⟩ | hn
    · exact cancelPositive hn he p
    · rw [show X-y = X+X + -(X+y) by poly [X, y]]
      exact nnAdd (nnAdd hX hX) hn
  refine ⟨leOfSub ?_, bound D h⟩
  rw [show D - -X = X - -D by poly [X, D]]
  exact subNN (bound (-D) (by rw [show -D * -D = D*D by poly [D]]; exact h))

theorem eq_of_sq_eq (r c : Int) (hr : 0 ≤ r) (hc : 0 ≤ c) (h : r * r = c * c) :
    r = c := by
  have e : (r+c)*(r-c) = 0 := by
    rw [show (r+c)*(r-c) = r*r-c*c by poly [r, c], h, isub_eq, iadd_neg_right]
  rcases mulZero e with z | z
  · obtain ⟨u,v⟩ := zeroParts hr hc z
    exact u.trans v.symm
  · exact subZero z

/-! ## Determinant identity: det(3S - sI) = 27F - 9sE + 2s^3 -/

theorem det_identity (a b c : Int) :
    (3 * a - (a + b + c)) * (3 * b - (a + b + c)) * (3 * c - (a + b + c))
      = detK a b c := by
  unfold detK e2 e3; poly [a, b, c]

/-- Trace-one form: `(3a-1)(3b-1)(3c-1) = 27F - 9E + 2`. -/
theorem det_identity_trace_one (a b c : Int) (h : a + b + c = 1) :
    (3 * a - 1) * (3 * b - 1) * (3 * c - 1)
      = 27 * e3 a b c - 9 * e2 a b c + 2 := by
  have h1 := det_identity a b c
  unfold detK at h1
  rw [h, imul_one 9] at h1
  exact h1

/-- The determinant vanishes exactly when `3 * eigenvalue = trace` for some eigenvalue. -/
theorem detK_eq_zero_iff (a b c : Int) :
    detK a b c = 0 ↔
      (3 * a = a + b + c ∨ 3 * b = a + b + c ∨ 3 * c = a + b + c) := by
  rw [← det_identity]
  constructor
  · intro h
    rcases mulZero h with e | e
    · rcases mulZero e with z | z
      · exact .inl (subZero z)
      · exact .inr (.inl (subZero z))
    · exact .inr (.inr (subZero e))
  · rintro (e | e | e)
    · rw [e, isub_eq, iadd_neg_right, izero_mul, izero_mul]
    · rw [e, isub_eq (a+b+c), iadd_neg_right, imul_zero, izero_mul]
    · rw [e, isub_eq (a+b+c), iadd_neg_right, imul_zero]

/-- Singular segment: eigenvalues `(u, u+t, u-t)` always give `det = 0`
(trace `3u`, the middle eigenvalue equals the mean). -/
theorem segment_det_zero (u t : Int) : detK u (u + t) (u - t) = 0 := by
  unfold detK e2 e3; poly [u, t]

/-! ## Variance bound: E ≤ 1/3 -/

theorem two_qq_eq (a b c : Int) :
    2 * qq a b c = (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by
  unfold qq e2; poly [a, b, c]

theorem qq_nonneg (a b c : Int) : 0 ≤ qq a b c := by
  apply cancelPositive (x := 2) (by decide) (by decide)
  rw [two_qq_eq]
  exact nnAdd (nnAdd (nnSquare _) (nnSquare _)) (nnSquare _)

/-- Homogeneous `3 E ≤ s^2`. -/
theorem three_e2_le (a b c : Int) : 3 * e2 a b c ≤ (a + b + c) ^ 2 := by
  exact leOfSub (qq_nonneg a b c)

/-- Trace-one form: `1 - 3E = ((a-b)^2 + (b-c)^2 + (c-a)^2) / 2 ≥ 0`. -/
theorem one_sub_three_e2 (a b c : Int) (h : a + b + c = 1) :
    2 * (1 - 3 * e2 a b c) = (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by
  have h1 := two_qq_eq a b c
  unfold qq at h1
  rw [h] at h1
  exact h1

theorem three_e2_le_one (a b c : Int) (h : a + b + c = 1) : 3 * e2 a b c ≤ 1 := by
  have h1 := three_e2_le a b c
  rw [h] at h1
  exact h1

/-! ## Cubic discriminant factorisation and the sharp envelope -/

/-- `4 q^3 - D^2 = 27 ((a-b)(b-c)(c-a))^2`. -/
theorem disc_identity (a b c : Int) :
    4 * qq a b c ^ 3 - detK a b c ^ 2
      = 27 * ((a - b) * (b - c) * (c - a)) ^ 2 := by
  unfold qq detK e2 e3; poly [a, b, c]

theorem detK_sq_le (a b c : Int) : detK a b c ^ 2 ≤ 4 * qq a b c ^ 3 := by
  apply leOfSub
  rw [disc_identity]
  exact imul_nonneg_af (by decide) (nnSquare _)

/-- Sharp envelope for `D`: `|D| ≤ 2 r^3` where `r * r = q`, `r ≥ 0`. -/
theorem detK_abs_le (a b c r : Int) (hr : 0 ≤ r) (hq : r * r = qq a b c) :
    -(2 * r ^ 3) ≤ detK a b c ∧ detK a b c ≤ 2 * r ^ 3 := by
  apply abs_le_of_sq_le
  · rw [cube]
    exact imul_nonneg_af (by decide) (imul_nonneg_af (nnSquare _) hr)
  · have h := detK_sq_le a b c
    rw [← hq, square (detK a b c),
      show 4*(r*r)^3 = (2*r^3)*(2*r^3) by poly [r]] at h
    exact h

/-- Homogeneous envelope in `(E, F)` coordinates:
`s^3 - 3 s q - 2 r^3 ≤ 27 F ≤ s^3 - 3 s q + 2 r^3`. -/
theorem envelope (a b c r : Int) (hr : 0 ≤ r) (hq : r * r = qq a b c) :
    (a + b + c) ^ 3 - 3 * (a + b + c) * (r * r) - 2 * r ^ 3 ≤ 27 * e3 a b c ∧
    27 * e3 a b c ≤ (a + b + c) ^ 3 - 3 * (a + b + c) * (r * r) + 2 * r ^ 3 := by
  have h := detK_abs_le a b c r hr hq
  let s := a+b+c
  let x := s^3 - 3*s*(r*r)
  let y := 27*e3 a b c
  let z := 2*r^3
  have e : detK a b c = y-x := by
    dsimp only [y, x, s]
    rw [hq]; unfold qq detK e2 e3; poly [a, b, c]
  rw [e] at h
  change x-z ≤ y ∧ y ≤ x+z
  have left (i j k : Int) : j-(i-k) = j-i - -k := by poly [i, j, k]
  have right (i j k : Int) : i+k-j = k-(j-i) := by poly [i, j, k]
  constructor <;> apply leOfSub
  · rw [left]; exact subNN h.1
  · rw [right]; exact subNN h.2

/-- Trace-one envelope: with `r^2 = 1 - 3E`,
`1 - 3 r^2 - 2 r^3 ≤ 27 F ≤ 1 - 3 r^2 + 2 r^3`. -/
theorem envelope_trace_one (a b c r : Int) (h : a + b + c = 1) (hr : 0 ≤ r)
    (hq : r * r = 1 - 3 * e2 a b c) :
    1 - 3 * (r * r) - 2 * r ^ 3 ≤ 27 * e3 a b c ∧
    27 * e3 a b c ≤ 1 - 3 * (r * r) + 2 * r ^ 3 := by
  have hq' : r * r = qq a b c := by
    unfold qq; rw [h]; exact hq
  have := envelope a b c r hr hq'
  rw [h, imul_one 3] at this
  exact this

/-- Positivity branch of the lower envelope: `F ≥ 0` for non-negative eigenvalues. -/
theorem e3_nonneg (a b c : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ e3 a b c := by
  unfold e3
  exact imul_nonneg_af (imul_nonneg_af ha hb) hc

/-! ## Equality characterisation -/

/-- The envelope is attained (`D^2 = 4 q^3`) exactly on the double-eigenvalue locus. -/
theorem envelope_tight_iff (a b c : Int) :
    detK a b c ^ 2 = 4 * qq a b c ^ 3 ↔ (a = b ∨ b = c ∨ c = a) := by
  have h := disc_identity a b c
  constructor
  · intro he
    rw [he, isub_eq, iadd_neg_right] at h
    have z := squareZero _ (strip (k := 27) (by decide) h.symm)
    rcases mulZero z with e | e
    · rcases mulZero e with u | u
      · exact .inl (subZero u)
      · exact .inr (.inl (subZero u))
    · exact .inr (.inr (subZero e))
  · intro he
    have z : (a-b)*(b-c)*(c-a) = 0 := by
      rcases he with e | e | e
      · rw [e]; poly [b, c]
      · rw [e]; poly [a, c]
      · rw [e]; poly [a, b]
    rw [z] at h
    exact (subZero h).symm

/-- Branch `a = b`, third eigenvalue above: `D = +2 r^3` (upper boundary). -/
theorem branch_upper (a c r : Int) (hr : 0 ≤ r) (hq : r * r = qq a a c) (hca : a ≤ c) :
    detK a a c = 2 * r ^ 3 := by
  have e : r * r = (c - a) * (c - a) := by
    rw [hq]; unfold qq e2; poly [a, c]
  have h := eq_of_sq_eq r (c - a) hr (subNN hca) e
  subst h
  unfold detK e2 e3; poly [a, c]

/-- Branch `a = b`, third eigenvalue below: `D = -2 r^3` (lower boundary). -/
theorem branch_lower (a c r : Int) (hr : 0 ≤ r) (hq : r * r = qq a a c) (hac : c ≤ a) :
    detK a a c = -(2 * r ^ 3) := by
  have e : r * r = (a - c) * (a - c) := by
    rw [hq]; unfold qq e2; poly [a, c]
  have h := eq_of_sq_eq r (a - c) hr (subNN hac) e
  subst h
  unfold detK e2 e3; poly [a, c]

end TraceOneGram
