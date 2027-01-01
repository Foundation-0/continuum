# Lean 4 blueprint for the finite core of the entropic Madelung analysis

**Status: specification only. Zero Lean files are compiled in this draft commit.** Statements are final proposals. The proofs are written out as far as they can be taken by hand, and any of them may need repair at the first build. No theorem below may be reported as formally proved until it builds, passes a fresh kernel check, and its axioms are listed.

- Imports: none (`Init` only). Scalars: `Rat`.
- Toolchain: two companion packages use Lean 4.36.0 and 4.37.1. Pick one for this package. Sections 1 to 6 need neither project, so either works; Section 7 reuses definitions from the companion current study and needs 4.37.1.
- Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`.

- No `sorry`, no `native_decide`.
- Every theorem with a hypothesis has a named witness, so the hypotheses are shown to be satisfiable.

## Three traps to avoid

1. 1. **There is no rational logarithm.** The natural hypothesis "`l : Rat -> Rat` with `p - q <= p * (l p - l q)` for all positive `p q`" is unsatisfiable, so every theorem that assumes it is vacuous. Proof: apply it in both directions to neighbouring points of a fine subdivision of `[1,2]`. Upper and lower Riemann sums then squeeze `l 2 - l 1` to `ln 2`, which is irrational.

1. Section 2 assumes the inequality only at the finitely many values that occur, and gives a witness. 2. **`det > 0` and "no real logarithm" do not go together automatically.** `-I_2` has determinant `1`, both eigenvalues negative, and the real logarithm `pi * [[0,-1],[1,0]]`. The counterexample must use *distinct* negative eigenvalues. Section 4 uses `diag(-1,-2)`. 3.

1. **The root of a perturbed horizon function is usually irrational.** An existence statement over `Rat` would be false. Section 5 proves the slope bound on an interval and leaves existence to the real-analysis text.

## 1. Averaging identity and invariance

A partition is a list of blocks, as in the companion retrodiction package (`PhysicsRetrodictionS1.lean`).

```lean
namespace EntropicMadelung

def mass : List Rat → Rat
  | [] => 0
  | p :: r => p + mass r

/-- Entropy with an arbitrary function `ℓ` in the place of the logarithm. -/
def ent (ℓ : Rat → Rat) : List Rat → Rat
  | [] => 0
  | p :: r => -(p * ℓ p) + ent ℓ r

/-- Relative entropy of a block to the constant `c`. -/
def rel (ℓ : Rat → Rat) (c : Rat) : List Rat → Rat
  | [] => 0
  | p :: r => p * (ℓ p - ℓ c) + rel ℓ c r

def avg (b : List Rat) : Rat := mass b / (b.length : Rat)
def flat (b : List Rat) : List Rat := b.map fun _ => avg b

theorem ent_const (ℓ : Rat → Rat) (c : Rat) (b : List Rat) :
    ent ℓ (b.map fun _ => c) = -((b.length : Rat) * (c * ℓ c)) := by
  induction b with
  | nil => simp [ent]
  | cons p r ih =>
    simp only [List.map_cons, ent, ih, List.length_cons, Rat.natCast_add]
    grind

theorem rel_eq (ℓ : Rat → Rat) (c : Rat) (b : List Rat) :
    rel ℓ c b = -(ent ℓ b) - mass b * ℓ c := by
  induction b with
  | nil => simp [rel, ent, mass]
  | cons p r ih => simp only [rel, ent, mass, ih]; grind

theorem length_mul_avg {b : List Rat} (h : b ≠ []) : (b.length : Rat) * avg b = mass b := by
  have hb : (b.length : Rat) ≠ 0 := by
    have : 0 < b.length := List.length_pos_of_ne_nil h
    grind
  unfold avg; grind

/-- Coarse minus fine entropy is the relative entropy, one block, any `ℓ`. -/
theorem block_gap (ℓ : Rat → Rat) (b : List Rat) :
    ent ℓ (flat b) - ent ℓ b = rel ℓ (avg b) b := by
  by_cases h : b = []
  · subst h; simp [flat, ent, rel]
  · rw [flat, ent_const, rel_eq]
    have := length_mul_avg h
    grind

def entP (ℓ : Rat → Rat) : List (List Rat) → Rat
  | [] => 0
  | b :: r => ent ℓ b + entP ℓ r

def relP (ℓ : Rat → Rat) : List (List Rat) → Rat
  | [] => 0
  | b :: r => rel ℓ (avg b) b + relP ℓ r

/-- `H(Π μ) - H(μ) = D(μ ‖ Π μ)`. -/
theorem coarse_gap (ℓ : Rat → Rat) (P : List (List Rat)) :
    entP ℓ (P.map flat) - entP ℓ P = relP ℓ P := by
  induction P with
  | nil => simp [entP, relP]
  | cons b r ih =>
    have := block_gap ℓ b
    simp only [List.map_cons, entP, relP]; grind

/-- A rearrangement of the states does not change the fine entropy. -/
theorem ent_perm (ℓ : Rat → Rat) {a b : List Rat} (h : a.Perm b) : ent ℓ a = ent ℓ b := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [ent, ih]
  | swap x y l => simp only [ent]; grind
  | trans _ _ h1 h2 => exact h1.trans h2

theorem ent_append (ℓ : Rat → Rat) (a b : List Rat) : ent ℓ (a ++ b) = ent ℓ a + ent ℓ b := by
  induction a with
  | nil => simp [ent]
  | cons p r ih => simp only [List.cons_append, ent, ih]; grind

theorem entP_flatten (ℓ : Rat → Rat) (P : List (List Rat)) : entP ℓ P = ent ℓ P.flatten := by
  induction P with
  | nil => rfl
  | cons b r ih => simp only [entP, List.flatten_cons, ent_append, ih]

/-- Main identity. After any invertible rearrangement of the states, the entropy seen at finite
resolution exceeds the starting entropy by exactly the relative entropy to the averaged state. -/
theorem deterministic_gap (ℓ : Rat → Rat) (P Q : List (List Rat)) (h : P.flatten.Perm Q.flatten) :
    entP ℓ (Q.map flat) - entP ℓ P = relP ℓ Q := by
  have h1 := coarse_gap ℓ Q
  have h2 : entP ℓ P = entP ℓ Q := by rw [entP_flatten, entP_flatten, ent_perm ℓ h]
  grind
```

`deterministic_gap` has no hypothesis on `ℓ`. Its only hypothesis is the permutation, with witness `P = [[1,0],[0,0]]`, `Q = [[0,0],[1,0]]`.

## 2. Sign

```lean
theorem rel_lower (ℓ : Rat → Rat) (c : Rat) (b : List Rat)
    (h : ∀ p ∈ b, p - c ≤ p * (ℓ p - ℓ c)) : mass b - (b.length : Rat) * c ≤ rel ℓ c b := by
  induction b with
  | nil => simp [mass, rel]
  | cons p r ih =>
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    simp only [mass, rel, List.length_cons, Rat.natCast_add]; grind

/-- Relative entropy is nonnegative if `ℓ` obeys the tangent inequality at the values that occur. -/
theorem rel_nonneg (ℓ : Rat → Rat) {b : List Rat} (hb : b ≠ [])
    (h : ∀ p ∈ b, p - avg b ≤ p * (ℓ p - ℓ (avg b))) : 0 ≤ rel ℓ (avg b) b := by
  have h1 := rel_lower ℓ (avg b) b h
  have h2 := length_mul_avg hb
  grind

/-- Witness: block `(3/4, 1/4)`, values close to the logarithm. The gap is `1/8`. -/
def ℓ₀ (p : Rat) : Rat := if p = 3/4 then 2/5 else if p = 1/4 then -7/10 else 0

theorem rel_witness :
    (∀ p ∈ [(3/4 : Rat), 1/4], p - avg [3/4, 1/4] ≤ p * (ℓ₀ p - ℓ₀ (avg [3/4, 1/4]))) ∧
      rel ℓ₀ (avg [3/4, 1/4]) [3/4, 1/4] = 1/8 := by decide +kernel

/-- Quadratic twin. No logarithm, no hypothesis, and an exact equality case. -/
def sqs : List Rat → Rat
  | [] => 0
  | p :: r => p * p + sqs r

def spread (c : Rat) : List Rat → Rat
  | [] => 0
  | p :: r => (p - c) * (p - c) + spread c r

theorem spread_eq (c : Rat) (b : List Rat) :
    spread c b = sqs b - 2 * c * mass b + (b.length : Rat) * (c * c) := by
  induction b with
  | nil => simp [spread, sqs, mass]
  | cons p r ih => simp only [spread, sqs, mass, ih, List.length_cons, Rat.natCast_add]; grind

theorem spread_nonneg (c : Rat) (b : List Rat) : 0 ≤ spread c b
theorem spread_zero_iff (c : Rat) (b : List Rat) : spread c b = 0 ↔ ∀ p ∈ b, p = c

/-- `|μ|² - |Π μ|² = |μ - Π μ|²`, zero iff the block is already flat. -/
theorem block_gap_sq {b : List Rat} (hb : b ≠ []) :
    sqs b - (b.length : Rat) * (avg b * avg b) = spread (avg b) b := by
  have := length_mul_avg hb
  rw [spread_eq]; grind
```

`spread_nonneg` and `spread_zero_iff` go by induction on `b` with `0 ≤ x * x`.

## 3. Coarse dynamics

The companion retrodiction package assumes one bound `delta` for all states. The version below uses the defect along the orbit, which is what the finite-resolution report needs, because there the defect at time `t` is bounded by the entropy excess at time `t`. It keeps `NatMetric`, `iterMap` and `IsContraction` from that package.

```lean
def total (δ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | T + 1 => total δ T + δ T

theorem orbit_telescope {α β : Type} (M : NatMetric β) (π : α → β) (Φ : α → α) (Ψ : β → β)
    (δ : Nat → Nat) (hc : IsContraction M Ψ) (x : α)
    (hd : ∀ t, M.dist (π (Φ (iterMap Φ t x))) (Ψ (π (iterMap Φ t x))) ≤ δ t) (T : Nat) :
    M.dist (π (iterMap Φ T x)) (iterMap Ψ T (π x)) ≤ total δ T := by
  induction T with
  | zero => simp [iterMap, total, M.dist_self]
  | succ T ih =>
    have h1 := M.dist_tri (π (Φ (iterMap Φ T x))) (Ψ (π (iterMap Φ T x))) (Ψ (iterMap Ψ T (π x)))
    have h2 := hd T
    have h3 := hc (π (iterMap Φ T x)) (iterMap Ψ T (π x))
    simp only [iterMap, total]; omega
```

Witness: `Φ` is the 9-state permutation of Section 6, `π` is its block map with the metric that is `0` on equal blocks and `1` otherwise, `Ψ` is `(· + 1) mod 3`, `x = (0,0)`, `δ = 0`. The defect at `(0,2)` is `1`, so the general theorem is not trivially `δ = 0`.

```lean
/-- A quantity that repeats cannot increase along the way unless it is constant. -/
theorem no_arrow_if_periodic {S : Nat → Rat} {N : Nat} (hm : ∀ t, S t ≤ S (t + 1)) (hN : S N = S 0) :
    ∀ t, t ≤ N → S t = S 0 := by
  have up : ∀ s d, S s ≤ S (s + d) := fun s d => by
    induction d with
    | zero => exact Rat.le_refl
    | succ d ih => exact Rat.le_trans ih (hm (s + d))
  intro t ht
  have h1 := up 0 t
  have h2 := up t (N - t)
  rw [Nat.zero_add] at h1
  rw [Nat.add_sub_cancel' ht, hN] at h2
  grind
```

Witness: the constant sequence. It is used in contrapositive form: resolved entropy on a finite state space has a period, so if it ever rises it must also fall.

## 4. Matrix cone and the auxiliary action

```lean
/-- Positive determinant, but a negative direction. -/
theorem det_pos_not_pos : ((-1 : Rat) * (-2) - 0 * 0 = 2) ∧
    (1 * (-1) * 1 + 0 * (-2) * 0 : Rat) < 0 := by decide +kernel

/-- `diag(-1,-2)` has no square root over a field in which `-1` is not a square. A real logarithm `L`
would give the real square root `exp (L/2)`, so there is no real logarithm. -/
theorem no_sqrt {K : Type} [Lean.Grind.Field K] (h : ∀ x : K, x * x ≠ -1) (a b c d : K) :
    ¬ (a * a + b * c = -1 ∧ a * b + b * d = 0 ∧ c * a + d * c = 0 ∧ c * b + d * d = -2) := by
  rintro ⟨h1, h2, _, h4⟩
  by_cases hs : a + d = 0
  · -- d = -a, so the diagonal entries agree and -1 = -2
    have : (1 : K) = 0 := by grind
    grind
  · have hb : b = 0 := by grind
    exact h a (by grind)

/-- `-I₂` does have one, so the eigenvalues must be distinct. -/
theorem sqrt_neg_one : ((0 : Rat) * 0 + (-1) * 1 = -1) ∧ ((0 : Rat) * (-1) + (-1) * 0 = 0) ∧
    ((1 : Rat) * 0 + 0 * 1 = 0) ∧ ((1 : Rat) * (-1) + 0 * 0 = -1) := by decide +kernel

/-- Lorentzian escape path: `Y = [[c,-s],[s,c]]` is self-adjoint for `diag(-1,1)` and has determinant 1. -/
theorem lorentz_path {c s : Rat} (h : c * c + s * s = 1) :
    ((-1) * (-s) = 1 * s) ∧ c * c - (-s) * s = 1 := by grind
```

Witnesses for `lorentz_path`: `(c,s) = (1,0), (3/5,4/5), (0,1), (-1,0)`. The first is `I`, the last is `-I`. Witness for the hypothesis of `no_sqrt`: `K = Rat`, with `x * x ≠ -1` from `0 ≤ x * x`.

The logarithm drops out of the auxiliary identity: `Tr ln H` is the same term on both sides, so a free number `lam` stands for it.

```lean
/-- `Σ_i (H X)_ii`, with `sum` as in `Basic.lean`. -/
def trMul (H X : Grid n n) : Rat := sum fun i => sum fun j => H i j * X j i
def tr (H : Grid n n) : Rat := sum fun i => H i i

def repaired (lam : Rat) (H X : Grid n n) : Rat := lam - tr H + n - trMul H X
def printed (lam : Rat) (H X : Grid n n) : Rat := lam - tr H + n - (trMul H X - tr X)

/-- Stationary point `H (I + X) = I`, diagonal entries only. -/
def OnShell (H X : Grid n n) : Prop := ∀ i, H i i + sum (fun j => H i j * X j i) = 1

theorem repaired_on_shell {lam : Rat} {H X : Grid n n} (h : OnShell H X) : repaired lam H X = lam
theorem printed_on_shell {lam : Rat} {H X : Grid n n} (h : OnShell H X) : printed lam H X = lam + tr X
```

Proof of both: sum `h` over `i` with `sum_add` to get `tr H + trMul H X = n`, then `grind`. Witness: `n = 1`, `H = 1/2`, `X = 1`; the printed value is off by `1`.

```lean
/-- A nonnegative function that vanishes at 0 has no linear term there. -/
theorem no_linear_term {c K r : Rat} (hr : 0 < r)
    (h : ∀ x, -r ≤ x → x ≤ r → 0 ≤ c * x + K * (x * x)) : c = 0
```

Proof: suppose `c` is nonzero. Put `D = |c|/r + |K| + 1` and `x = -c/D`. Then `|x| ≤ r`, and `c*x + K*x*x = -(c*c/D)*(1 - K/D) < 0` because `K < D`. Witness: `c = 0`, `K = 1`, `r = 1`. This is the finite core of the obstruction in the report (Theorem 1.4).

## 5. Horizons

```lean
/-- If the unperturbed slope is at most `-c` and the perturbation is small, no root on the interval is degenerate. -/
theorem slope_stays {D0' D2' : Rat → Rat} {I : Rat → Prop} {c L s : Rat}
    (h0 : ∀ r, I r → D0' r ≤ -c) (h2 : ∀ r, I r → D2' r ≤ L) (hs : 0 ≤ s) (hsL : s * L < c) :
    ∀ r, I r → D0' r + s * D2' r < 0 := by
  intro r hr
  have h3 := Rat.mul_le_mul_of_nonneg_left (h2 r hr) hs
  have := h0 r hr
  grind

/-- The formal first-order root, stated without limits: the residual is divisible by `s²`. -/
theorem root_expansion {c1 c2 e0 e1 s : Rat} (h : c1 ≠ 0) :
    let d := -s * e0 / c1
    c1 * d + c2 * d * d / 2 + s * (e0 + e1 * d) = s * s * (c2 * e0 * e0 / (2 * c1 * c1) - e1 * e0 / c1) := by
  intro d; grind

/-- One simple outer root and a double inner root force a negative value at the centre. -/
theorem no_double_inner {rp rm q : Rat} (hp : 0 < rp) (hm : rm ≠ 0) (hq : 0 < q) :
    (0 - rp) * ((0 - rm) * (0 - rm)) * q < 0

/-- A triple root is compatible with a positive value. -/
theorem triple_inner_ok : (0 < (0 - (3 : Rat)) * ((0 - 1) * (0 - 1) * (0 - 1))) := by decide +kernel
```

Witness for `slope_stays`: `D0' r = 2*r - 4` on `r ≤ 3/2` (from `(r-1)(r-3)`), `D2' = 0`, `c = 1`, `L = 0`, any `s ≥ 0`. For `no_double_inner`: `0 < rm*rm` from `rm ≠ 0`, then two uses of `Rat.mul_pos`.

## 6. A deterministic map whose blocks are driven

```lean
def step9 (x : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  if x.2 = 2 then (x.1 - 1, x.2) else (x.1 + 1, x.2)

def flow9 (i j : Fin 3) : Nat :=
  ((List.finRange 3).filter fun k => decide ((step9 (i, k)).1 = j)).length

theorem step9_injective : ∀ x y, step9 x = step9 y → x = y := by decide
theorem flow9_driven : ∀ i, flow9 i (i + 1) = 2 ∧ flow9 (i + 1) i = 1 := by decide
```

The map is invertible and preserves the uniform measure, yet one step carries twice as many states forwards as backwards round the ring. This is one third of the driven ring in `Examples.lean`.

## 7. Skew against gradient

The companion current study proves the discrete statements `no_periodic_orbit`, `monotone_is_not_gradient` and `turn_is_not_a_flow` (`Flow.lean`, `Examples.lean`). Two additions carry the gradient-flow layer of the report.

```lean
/-- The oscillator matrix is not `M H` with `M` positive semidefinite and `H` symmetric. -/
theorem oscillator_not_gradient (a b c x y z : Rat) (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : b * b ≤ a * c) :
    ¬ (a * x + b * y = 0 ∧ a * y + b * z = 1 ∧ b * x + c * y = -1 ∧ b * y + c * z = 0) := by
  rintro ⟨h1, h2, h3, h4⟩
  have e1 : (a * c - b * b) * y = -a := by grind   -- a * h3 - b * h1
  have e2 : (a * c - b * b) * y = c := by grind    -- c * h2 - b * h4
  have h5 : a = 0 := by grind
  have h6 : c = 0 := by grind
  have h7 : b * b ≤ 0 := by grind
  have h8 : b = 0 := by grind   -- square of a rational
  grind

/-- It is one if `M` may be indefinite. -/
theorem oscillator_is_indefinite_gradient :
    ((1 : Rat) * 0 + 0 * 1 = 0) ∧ ((1 : Rat) * 1 + 0 * 0 = 1) ∧
    ((0 : Rat) * 0 + (-1) * 1 = -1) ∧ ((0 : Rat) * 1 + (-1) * 0 = 0) := by decide +kernel

end EntropicMadelung
```

The second theorem uses `M = diag(1,-1)` and `H = [[0,1],[1,0]]`, so it is also the control showing that the hypotheses `0 ≤ c` and `b*b ≤ a*c` of the first are needed.

## Build order and acceptance

1. 1. Sections 1, 2, 4 (scalar parts), 5 and 6. They depend on nothing. 2. Section 3, with `NatMetric` copied in from the companion retrodiction package (keep its attribution). 3. `repaired_on_shell`, `printed_on_shell` and Section 7, with `sum`, `Grid` and order lemmas from the companion current study. 4.

1. Acceptance criteria for a future commit: clean build with warnings as errors, `#print axioms` within the allowed list, fresh kernel checker pass, every witness above compiled as a theorem.

## What stays outside `Init`

- The implicit function theorem, the matrix logarithm and topological entropy need real analysis.
- The memory identity `P U^(t+1) = sum K_s P U^(t-s) + P U (Q U)^t Q` is purely algebraic and would fit, but needs matrix powers. Leave it for a second stage.
- The four field equations are not a finite statement.

- Their check is `verify_entropic_madelung.py`, sections `flrw` and `sph`.
