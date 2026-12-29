import EntropicMadelung.Order

/-!
# Inner horizons under a small rotation

The horizon function is a polynomial, given by its list of coefficients. Three statements:

* to first order in `s = a²` a simple root moves by `-s Δ₂(r₀) / Δ₀'(r₀)`, and by nothing else;
* every root near `r₀` of the perturbed function has nonzero slope;
* with a positive centre and a sign change at the inner root, that root has odd multiplicity.

That the perturbed root exists needs the implicit function theorem over the reals, which is not in `Init`.
-/

namespace EntropicMadelung

open Lean.Grind Std

section Poly

variable {K : Type} [Field K]

/-- The value at `x` of the polynomial with coefficients `p`, constant term first. -/
def eval : List K → K → K
  | [], _ => 0
  | c :: q, x => c + x * eval q x

/-- The derivative at `x`. -/
def evalD : List K → K → K
  | [], _ => 0
  | _ :: q, x => eval q x + x * evalD q x

/-- The second-order remainder of the Taylor expansion at `x`. -/
def rem2 : List K → K → K → K
  | [], _, _ => 0
  | _ :: q, x, h => evalD q x + (x + h) * rem2 q x h

/-- The first-order remainder of the derivative. -/
def remD : List K → K → K → K
  | [], _, _ => 0
  | _ :: q, x, h => evalD q x + h * rem2 q x h + evalD q x + (x + h) * remD q x h

/-- Exact Taylor expansion to first order. -/
theorem eval_add (p : List K) (x h : K) :
    eval p (x + h) = eval p x + evalD p x * h + h * h * rem2 p x h := by
  induction p with
  | nil => simp only [eval, evalD, rem2]; grind
  | cons c q ih => simp only [eval, evalD, rem2, ih]; grind

theorem evalD_add (p : List K) (x h : K) : evalD p (x + h) = evalD p x + h * remD p x h := by
  induction p with
  | nil => simp only [evalD, remD]; grind
  | cons c q ih => simp only [evalD, remD, ih, eval_add]; grind

/-- `re + im ε` with `ε² = 0`. -/
structure Dual (K : Type) where
  re : K
  im : K

/-- The value of a polynomial at a dual number, by Horner's rule with `ε² = 0`. -/
def evalDual : List K → Dual K → Dual K
  | [], _ => ⟨0, 0⟩
  | c :: q, z => ⟨c + z.re * (evalDual q z).re, z.re * (evalDual q z).im + z.im * (evalDual q z).re⟩

theorem evalDual_eq (p : List K) (z : Dual K) : evalDual p z = ⟨eval p z.re, evalD p z.re * z.im⟩ := by
  induction p with
  | nil => simp only [evalDual, eval, evalD, Dual.mk.injEq]; grind
  | cons c q ih => simp only [evalDual, eval, evalD, ih, Dual.mk.injEq]; grind

/-- `Δ₀(z) + ε Δ₂(z)` at a dual number `z`, that is `Δ₀ + s Δ₂` modulo `s²`. -/
def perturbedDual (p0 p2 : List K) (z : Dual K) : Dual K :=
  ⟨(evalDual p0 z).re, (evalDual p0 z).im + (evalDual p2 z).re⟩

/-- **The first-order shift is unique.** Modulo `s²`, `r₀ + s d` is a root of `Δ₀ + s Δ₂` if and only if
`d = -Δ₂(r₀) / Δ₀'(r₀)`. -/
theorem root_shift_iff {p0 p2 : List K} {r0 : K} (h0 : eval p0 r0 = 0) (h1 : evalD p0 r0 ≠ 0) (d : K) :
    perturbedDual p0 p2 ⟨r0, d⟩ = ⟨0, 0⟩ ↔ d = -eval p2 r0 / evalD p0 r0 := by
  simp only [perturbedDual, evalDual_eq, Dual.mk.injEq, h0, true_and]
  generalize evalD p0 r0 = c at *
  generalize eval p2 r0 = e
  constructor <;> intro h <;> grind

/-- **The exact residual.** At `r₀ + s d` with that `d` the perturbed function is `s²` times an explicit
polynomial expression. -/
theorem root_shift_residual {p0 p2 : List K} {r0 d : K} (h0 : eval p0 r0 = 0) (h1 : evalD p0 r0 ≠ 0)
    (hd : d = -eval p2 r0 / evalD p0 r0) (s : K) :
    eval p0 (r0 + s * d) + s * eval p2 (r0 + s * d) =
      s * s * (d * d * rem2 p0 r0 (s * d) + evalD p2 r0 * d + s * (d * d) * rem2 p2 r0 (s * d)) := by
  have h2 : evalD p0 r0 * d = -eval p2 r0 := by grind
  rw [eval_add, eval_add, h0]
  grind

/-- Multiplication of `c + X q` by `X - r`, with the carry `k` added to the constant term. -/
def linMulAux (r : K) : K → List K → List K
  | k, [] => [k]
  | k, c :: q => (k - r * c) :: linMulAux r c q

/-- The coefficients of `(X - r) q`. -/
def linMul (r : K) (q : List K) : List K := linMulAux r 0 q

/-- The coefficients of `(X - r)^m g`. -/
def rootPow (r : K) : Nat → List K → List K
  | 0, g => g
  | m + 1, g => linMul r (rootPow r m g)

theorem eval_linMul (r : K) (q : List K) (x : K) : eval (linMul r q) x = (x - r) * eval q x := by
  have h : ∀ k, eval (linMulAux r k q) x = k + (x - r) * eval q x := by
    induction q with
    | nil => intro k; simp only [linMulAux, eval]; grind
    | cons c q ih => intro k; simp only [linMulAux, eval, ih]; grind
  rw [linMul, h]; grind

theorem evalD_linMul (r : K) (q : List K) (x : K) :
    evalD (linMul r q) x = eval q x + (x - r) * evalD q x := by
  have he : ∀ k (q : List K), eval (linMulAux r k q) x = k + (x - r) * eval q x := by
    intro k q
    induction q generalizing k with
    | nil => simp only [linMulAux, eval]; grind
    | cons c q ih => simp only [linMulAux, eval, ih]; grind
  have h : ∀ k, evalD (linMulAux r k q) x = eval q x + (x - r) * evalD q x := by
    induction q with
    | nil => intro k; simp only [linMulAux, eval, evalD]; grind
    | cons c q ih => intro k; simp only [linMulAux, eval, evalD, ih, he]; grind
  rw [linMul, h]

theorem eval_rootPow (r : K) (m : Nat) (g : List K) (x : K) :
    eval (rootPow r m g) x = (x - r) ^ m * eval g x := by
  induction m with
  | zero => rw [rootPow, Semiring.pow_zero, Semiring.one_mul]
  | succ m ih => rw [rootPow, eval_linMul, ih, pow_succ_left, Semiring.mul_assoc]

/-- The surface gravity `Δ'(r) / (2 (r² + s))` at a root vanishes only if the slope does. -/
theorem surface_gravity_ne_zero {slope r s : K} (h : slope ≠ 0) (h2 : (2 : K) * (r * r + s) ≠ 0) :
    slope / (2 * (r * r + s)) ≠ 0 := by
  generalize (2 : K) * (r * r + s) = m at *
  grind

end Poly

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- The two remainders are bounded for `-1 ≤ h ≤ 1`. -/
theorem rem_bounded (p : List K) (x : K) :
    ∃ B : K, 0 ≤ B ∧ ∀ h, Within 1 h → Within B (rem2 p x h) ∧ Within B (remD p x h) := by
  induction p with
  | nil => exact ⟨0, le_refl _, fun h _ => by simp only [rem2, remD, Within]; grind⟩
  | cons c q ih =>
    obtain ⟨B, hB, ih⟩ := ih
    obtain ⟨X, hX, hx⟩ := exists_within x
    obtain ⟨D, hD, hd⟩ := exists_within (evalD q x)
    have h1 := OrderedRing.mul_nonneg (a := X + 1) (b := B) (by grind) hB
    refine ⟨D + 1 * B + D + (X + 1) * B, by grind, fun h hh => ⟨?_, ?_⟩⟩
    · exact (hd.add ((hx.add hh).mul (ih h hh).1)).mono (by grind)
    · exact ((hd.add (hh.mul (ih h hh).1)).add hd).add ((hx.add hh).mul (ih h hh).2)

/-- If `y` is at most `B t` in size, `0 ≤ t` and `t (B + 1) ≤ e` with `e > 0`, then `y > -e`. -/
theorem small_of_bound {B t e y : K} (ht : 0 ≤ t) (he : 0 < e) (h : t * (B + 1) ≤ e)
    (hy : Within (t * B) y) : -e < y ∧ y < e := by
  unfold Within at hy
  have : t * (B + 1) = t * B + t := by grind
  by_cases h0 : t = 0
  · subst h0; grind
  · grind

/-- A positive radius that is at most one and at most `e / (B + 1)`. -/
theorem exists_radius {B e : K} (hB : 0 ≤ B) (he : 0 < e) :
    ∃ t : K, 0 < t ∧ t ≤ 1 ∧ t * (B + 1) ≤ e := by
  have h1 := div_pos he (show 0 < B + 1 by grind)
  have h2 : e / (B + 1) * (B + 1) = e := by grind
  rcases le_total (a := e / (B + 1)) (b := (1 : K)) with h | h
  · exact ⟨e / (B + 1), h1, h, by grind⟩
  · refine ⟨1, by grind, le_refl _, ?_⟩
    have := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ B + 1 by grind)
    grind

/-- A polynomial that is positive at `r` is positive near `r`. -/
theorem eval_pos_near {g : List K} {r : K} (h : 0 < eval g r) :
    ∃ t : K, 0 < t ∧ ∀ e, Within t e → 0 < eval g (r + e) := by
  obtain ⟨B, hB, hb⟩ := rem_bounded g r
  obtain ⟨D, hD, hd⟩ := exists_within (evalD g r)
  obtain ⟨t, h1, h2, h3⟩ := exists_radius (B := D + 1 * B) (by grind) h
  refine ⟨t, h1, fun e he => ?_⟩
  have he1 := he.mono h2
  have h4 := small_of_bound (by grind) h h3 (he.mul (hd.add (he1.mul (hb e he1).1)))
  rw [eval_add]
  grind

theorem eval_neg_near {g : List K} {r : K} (h : eval g r < 0) :
    ∃ t : K, 0 < t ∧ ∀ e, Within t e → eval g (r + e) < 0 := by
  obtain ⟨B, hB, hb⟩ := rem_bounded g r
  obtain ⟨D, hD, hd⟩ := exists_within (evalD g r)
  obtain ⟨t, h1, h2, h3⟩ := exists_radius (B := D + 1 * B) (e := -eval g r) (by grind) (by grind)
  refine ⟨t, h1, fun e he => ?_⟩
  have he1 := he.mono h2
  have h4 := small_of_bound (by grind) (by grind) h3 (he.mul (hd.add (he1.mul (hb e he1).1)))
  rw [eval_add]
  grind

/-- **A simple root stays simple.** The slope of `Δ₀ + s Δ₂` is nonzero at every point near `r₀` for every
small `s`, in particular at a perturbed root. -/
theorem slope_survives {p0 : List K} {r0 : K} (h1 : evalD p0 r0 ≠ 0) (p2 : List K) :
    ∃ t : K, 0 < t ∧ ∀ e s, Within t e → Within t s →
      evalD p0 (r0 + e) + s * evalD p2 (r0 + e) ≠ 0 := by
  obtain ⟨B0, hB0, hb0⟩ := rem_bounded p0 r0
  obtain ⟨B2, hB2, hb2⟩ := rem_bounded p2 r0
  obtain ⟨D, hD, hd⟩ := exists_within (evalD p2 r0)
  obtain ⟨c, hc, hcs⟩ : ∃ c : K, 0 < c ∧ (c = evalD p0 r0 ∨ c = -evalD p0 r0) := by
    rcases le_total (a := (0 : K)) (b := evalD p0 r0) with h | h
    · exact ⟨_, by grind, .inl rfl⟩
    · exact ⟨_, by grind, .inr rfl⟩
  obtain ⟨t, ht, ht1, ht2⟩ := exists_radius (B := B0 + (D + 1 * B2)) (by grind) hc
  refine ⟨t, ht, fun e s he hs => ?_⟩
  have he1 := he.mono ht1
  have h2 := (he.mul (hb0 e he1).2).add (hs.mul (hd.add (he1.mul (hb2 e he1).2)))
  have h3 := small_of_bound (by grind) hc ht2 (h2.mono (C := t * (B0 + (D + 1 * B2))) (by grind))
  rw [evalD_add, evalD_add]
  rcases hcs with h | h <;> grind

/-- The slope bound on an interval, for any two functions: if `Δ₀' ≤ -c` and `Δ₂' ≤ L` there, no root on the
interval is degenerate while `s L < c`. -/
theorem slope_stays {D0 D2 : K → K} {I : K → Prop} {c L s : K} (h0 : ∀ r, I r → D0 r ≤ -c)
    (h2 : ∀ r, I r → D2 r ≤ L) (hs : 0 ≤ s) (hsL : s * L < c) {r : K} (hr : I r) :
    D0 r + s * D2 r < 0 := by
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left (h2 r hr) hs
  have := h0 r hr
  grind

/-! ## Odd multiplicity -/

theorem pow_pos {x : K} (h : 0 < x) (m : Nat) : 0 < x ^ m := by
  induction m with
  | zero => rw [Semiring.pow_zero]; grind
  | succ m ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih h

/-- An even power of a nonzero number is positive. -/
theorem even_pow_pos {x : K} (h : x ≠ 0) {m : Nat} (hm : m % 2 = 0) : 0 < x ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + k := ⟨m / 2, by omega⟩
  have : x ^ (k + k) = (x * x) ^ k := by
    clear hm
    induction k with
    | zero => rw [Semiring.pow_zero, Semiring.pow_zero]
    | succ k ih =>
      have e : k + 1 + (k + 1) = (k + k) + 1 + 1 := by omega
      rw [e, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_succ, ih]; grind
  rw [this]
  exact pow_pos (mul_self_pos h) k

/-- The sign pattern of a horizon function with a regular centre: positive at the centre, a simple outer root
`rp`, one inner root `rm` in between, positive inside it and negative between the two. -/
structure HorizonProfile (p : List K) (rm rp : K) : Prop where
  center_pos : 0 < eval p 0
  inner_gt : 0 < rm
  inner_lt : rm < rp
  outer_root : eval p rp = 0
  outer_simple : evalD p rp ≠ 0
  pos_inside : ∀ r, 0 < r → r < rm → 0 < eval p r
  neg_between : ∀ r, rm < r → r < rp → eval p r < 0

/-- **The inner root has odd multiplicity.** -/
theorem inner_multiplicity_odd {rm rp : K} {m : Nat} {g : List K}
    (h : HorizonProfile (rootPow rm m g) rm rp) (hg : eval g rm ≠ 0) : m % 2 = 1 := by
  apply Classical.byContradiction
  intro hm
  have hm : m % 2 = 0 := by omega
  have h1 := h.inner_gt
  have h2 := h.inner_lt
  have key : ∀ e : K, e ≠ 0 → 0 < e ^ m := fun e he => even_pow_pos he hm
  -- a step that stays inside a given radius, below `rm` and below `rp - rm`
  have step : ∀ t : K, 0 < t → ∃ e : K, 0 < e ∧ Within t e ∧ Within t (-e) ∧ e < rm ∧ rm + e < rp := by
    intro t ht
    unfold Within
    rcases le_total (a := t) (b := rm) with a | a <;> rcases le_total (a := t) (b := rp - rm) with b | b
    · exact ⟨t / 2, by grind⟩
    · exact ⟨(rp - rm) / 2, by grind⟩
    · exact ⟨rm / 2, by grind⟩
    · rcases le_total (a := rm) (b := rp - rm) with c | c
      · exact ⟨rm / 2, by grind⟩
      · exact ⟨(rp - rm) / 2, by grind⟩
  have hs : 0 < eval g rm ∨ eval g rm < 0 := by grind
  rcases hs with hs | hs
  · obtain ⟨t, ht, hn⟩ := eval_pos_near hs
    obtain ⟨e, he, hw, _, _, hlt⟩ := step t ht
    have h3 := h.neg_between (rm + e) (by grind) hlt
    rw [eval_rootPow] at h3
    have h4 := OrderedRing.mul_pos (key (rm + e - rm) (by grind)) (hn e hw)
    grind
  · obtain ⟨t, ht, hn⟩ := eval_neg_near hs
    obtain ⟨e, he, _, hw, hlt, _⟩ := step t ht
    have h3 := h.pos_inside (rm + -e) (by grind) (by grind)
    rw [eval_rootPow] at h3
    have h4 := OrderedRing.mul_neg_of_pos_of_neg (key (rm + -e - rm) (by grind)) (hn (-e) hw)
    grind

/-- **A degenerate inner root has multiplicity at least three.** Here degenerate means that the slope, and with it
the surface gravity, vanishes. -/
theorem degenerate_inner_ge_three {rm rp : K} {m : Nat} {g : List K}
    (h : HorizonProfile (rootPow rm m g) rm rp) (hg : eval g rm ≠ 0)
    (hd : evalD (rootPow rm m g) rm = 0) : 3 ≤ m := by
  have hodd := inner_multiplicity_odd h hg
  have h1 : m ≠ 1 := by
    intro e
    subst e
    rw [rootPow, rootPow, evalD_linMul] at hd
    grind
  omega

/-- The multiplicity is never two. -/
theorem inner_not_double {rm rp : K} {g : List K} (hg : eval g rm ≠ 0) :
    ¬ HorizonProfile (rootPow rm 2 g) rm rp := fun h => by
  have := inner_multiplicity_odd h hg
  omega

/-- The sign at the centre alone already decides the parity, given the factorization. -/
theorem center_sign_parity {rp rm q : K} {m : Nat} (hp : 0 < rp) (hm : rm ≠ 0) (hq : 0 < q)
    (h : 0 < (0 - rp) * (0 - rm) ^ m * q) : m % 2 = 1 := by
  apply Classical.byContradiction
  intro hc
  have h1 := even_pow_pos (x := 0 - rm) (by grind) (m := m) (by omega)
  have h2 := OrderedRing.mul_pos (OrderedRing.mul_pos hp h1) hq
  grind

/-- **Three is attained.** `(r - 1)³ (r - 3)` has the required sign pattern, a triple inner root and slope
zero there. -/
theorem triple_inner_attained :
    HorizonProfile (rootPow (1 : Rat) 3 [-3, 1]) 1 3 ∧ evalD (rootPow (1 : Rat) 3 [-3, 1]) 1 = 0 := by
  have h2 : eval [-3, 1] = fun r : Rat => r - 3 := by funext r; simp only [eval]; grind
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun r h0 h1 => ?_, fun r h1 h3 => ?_⟩, by decide +kernel⟩
  · rw [eval_rootPow, h2]
    have h3 := OrderedRing.mul_pos (pow_pos (x := 1 - r) (by grind) 3) (show 0 < 3 - r by grind)
    grind
  · rw [eval_rootPow, h2]
    have h3 := OrderedRing.mul_pos (pow_pos (x := r - 1) (by grind) 3) (show 0 < 3 - r by grind)
    grind

end EntropicMadelung
