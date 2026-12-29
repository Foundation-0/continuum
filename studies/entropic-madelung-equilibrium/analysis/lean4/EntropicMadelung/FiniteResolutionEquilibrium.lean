import EntropicMadelung.Order

/-!
# Finite resolution, memory and equilibrium

1. The discrete Mori–Zwanzig identity, in any semiring and for additive maps.
2. The defect telescope between a fine and a coarse evolution (the bridge to `P11`).
3. The average over the blocks of a partition of a finite weighted space: projection, tower, Pythagoras,
   entropy gap and chain rule.
4. Time reversal.
5. Symmetric dissipation has no cycles, and the GENERIC identities.
6. Exact variations do not change a winding number.
-/

namespace EntropicMadelung

open Lean.Grind Std

/-! ## 1. Mori–Zwanzig -/

section MoriZwanzig

variable {R : Type} [Semiring R]

/-- **Discrete Mori–Zwanzig identity.** If `P + Q = 1`, then for every `t`
`P U^(t+1) = Σ_{s ≤ t} P U (Q U)^s P U^(t-s) + P U (Q U)^t Q`. -/
theorem mori_zwanzig {P Q : R} (h : P + Q = 1) (U : R) (t : Nat) :
    P * U ^ (t + 1) =
      sumTo (fun s => P * U * (Q * U) ^ s * P * U ^ (t - s)) (t + 1) + P * U * (Q * U) ^ t * Q := by
  induction t with
  | zero =>
    show _ = (0 + P * U * (Q * U) ^ 0 * P * U ^ 0) + _
    rw [zero_add (P * U * (Q * U) ^ 0 * P * U ^ 0), Semiring.pow_succ, Semiring.pow_zero, Semiring.pow_zero, Semiring.one_mul,
      Semiring.mul_one, Semiring.mul_one, ← Semiring.left_distrib, h, Semiring.mul_one]
  | succ t ih =>
    have h1 : ∀ s, s < t + 1 → P * U * (Q * U) ^ s * P * U ^ (t - s) * U =
        P * U * (Q * U) ^ s * P * U ^ (t + 1 - s) := fun s hs => by
      rw [succ_sub_of_le (Nat.le_of_lt_succ hs), Semiring.pow_succ, ← Semiring.mul_assoc]
    have h2 : P * U * (Q * U) ^ t * Q * U = P * U * (Q * U) ^ (t + 1) * P + P * U * (Q * U) ^ (t + 1) * Q := by
      rw [← Semiring.left_distrib, h, Semiring.mul_one, Semiring.pow_succ, Semiring.mul_assoc _ Q U,
        Semiring.mul_assoc]
    show _ = (sumTo _ (t + 1) + P * U * (Q * U) ^ (t + 1) * P * U ^ (t + 1 - (t + 1))) + _
    rw [Semiring.pow_succ U (t + 1), ← Semiring.mul_assoc, ih, Semiring.right_distrib, sumTo_mul,
      sumTo_congr (t + 1) h1, h2, Nat.sub_self, Semiring.pow_zero, Semiring.mul_one, Semiring.add_assoc]

/-- If the hidden part never feeds back, `P U Q = 0`, there is no memory: the resolved evolution is closed. -/
theorem no_memory {P Q : R} (h : P + Q = 1) {U : R} (hU : P * U * Q = 0) (t : Nat) :
    P * U ^ t = (P * U) ^ t * P := by
  have h1 : P * U = P * U * P := by
    have : P * U * (P + Q) = P * U * P + P * U * Q := Semiring.left_distrib _ _ _
    rw [h, hU, Semiring.mul_one, Semiring.add_zero] at this
    exact this
  induction t with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.mul_one, Semiring.one_mul]
  | succ t ih =>
    rw [Semiring.pow_succ, ← Semiring.mul_assoc, ih, Semiring.mul_assoc _ P U, Semiring.pow_succ,
      Semiring.mul_assoc _ (P * U) P, ← h1]

end MoriZwanzig

/-! ## 2. The defect telescope -/

/-- The `n`-fold iterate. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

section Telescope

variable {R : Type} [Ring R]

/-- **Defect telescope.** `p U^T - W^T p = Σ_{s < T} W^(T-1-s) (p U - W p) U^s`. -/
theorem defect_telescope (p U W : R) (T : Nat) :
    p * U ^ T - W ^ T * p = sumTo (fun s => W ^ (T - 1 - s) * (p * U - W * p) * U ^ s) T := by
  induction T with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.mul_one, Semiring.one_mul, sub_self]; rfl
  | succ T ih =>
    have h1 : ∀ s, s < T → W * (W ^ (T - 1 - s) * (p * U - W * p) * U ^ s) =
        W ^ (T + 1 - 1 - s) * (p * U - W * p) * U ^ s := fun s hs => by
      have e : T + 1 - 1 - s = (T - 1 - s) + 1 := by
        match T with
        | 0 => exact absurd hs (Nat.not_succ_le_zero s)
        | T + 1 => exact succ_sub_of_le (Nat.le_of_lt_succ hs)
      rw [e, pow_succ_left, Semiring.mul_assoc W, Semiring.mul_assoc, Semiring.mul_assoc, Semiring.mul_assoc]
    have h2 : W ^ (T + 1 - 1 - T) = 1 := by
      show W ^ (T - T) = 1
      rw [Nat.sub_self, Semiring.pow_zero]
    show _ = sumTo _ T + W ^ (T + 1 - 1 - T) * (p * U - W * p) * U ^ T
    rw [← sumTo_congr T h1, ← mul_sumTo, ← ih, h2, Semiring.one_mul, mul_sub, sub_mul,
      sub_split (p * U ^ (T + 1)) (W * p * U ^ T), pow_succ_left, pow_succ_left, Semiring.add_comm,
      Semiring.mul_assoc p, Semiring.mul_assoc W p, Semiring.mul_assoc W (W ^ T)]

/-- The same for the closed coarse evolution `P U` of a projected system: its only source of error is the
hidden feedback `P U Q`. -/
theorem closure_defect {P Q : R} (h : P + Q = 1) (U : R) (T : Nat) :
    P * U ^ T - (P * U) ^ T * P = sumTo (fun s => (P * U) ^ (T - 1 - s) * (P * U * Q) * U ^ s) T := by
  have h1 : P * U - P * U * P = P * U * Q := by
    refine (eq_sub_of_add ?_).symm
    rw [Semiring.add_comm, ← Semiring.left_distrib, h, Semiring.mul_one]
  rw [defect_telescope, h1]

end Telescope

section Order

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- The accumulated error for a coarse map with Lipschitz constant `l`: `e (T+1) = l e(T) + δ T`. -/
def accumulated (l : K) (δ : Nat → K) : Nat → K
  | 0 => 0
  | T + 1 => l * accumulated l δ T + δ T

/-- **Error of a coarse law along an orbit.** `δ t` bounds the one-step defect at time `t` only, not
uniformly. The maps `π` and `Φ` are arbitrary. -/
theorem orbit_telescope {α β : Type} {dist : β → β → K} {l : K} {δ : Nat → K} {π : α → β} {Φ : α → α}
    {Ψ : β → β} {x : α} (hself : ∀ a, dist a a = 0) (htri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (hl : 0 ≤ l) (hΨ : ∀ a b, dist (Ψ a) (Ψ b) ≤ l * dist a b)
    (hd : ∀ t, dist (π (Φ (iter Φ t x))) (Ψ (π (iter Φ t x))) ≤ δ t) (T : Nat) :
    dist (π (iter Φ T x)) (iter Ψ T (π x)) ≤ accumulated l δ T := by
  induction T with
  | zero => simp only [iter, accumulated, hself]; exact le_refl _
  | succ T ih =>
    have h1 := htri (π (Φ (iter Φ T x))) (Ψ (π (iter Φ T x))) (Ψ (iter Ψ T (π x)))
    have h2 := hd T
    have h3 := hΨ (π (iter Φ T x)) (iter Ψ T (π x))
    have h4 := OrderedRing.mul_le_mul_of_nonneg_left ih hl
    simp only [iter, accumulated]; grind

end Order

/-! ## 3. Averaging over the blocks of a partition -/

/-- The sum over a finite space does not change under an invertible rearrangement of the states. -/
theorem sum_perm {R : Type} [Semiring R] {n : Nat} {σ τ : Fin n → Fin n} (h1 : ∀ i, τ (σ i) = i)
    (h2 : ∀ i, σ (τ i) = i) (f : Fin n → R) : (sum fun i => f (σ i)) = sum f := by
  have e1 : ∀ i, f (σ i) = sum fun j => ind (j.1 = (σ i).1) * f j := fun i => (sum_ind_mul (σ i) f).symm
  have e2 : ∀ j, (sum fun i => ind (j.1 = (σ i).1) * f j) = f j := fun j => by
    have e3 : ∀ i, ind (j.1 = (σ i).1) * f j = ind (i.1 = (τ j).1) * f j := fun i => by
      by_cases e : i.1 = (τ j).1
      · have : i = τ j := Fin.eq_of_val_eq e
        rw [ind_true e, ind_true (by rw [this, h2])]
      · have : ¬ j.1 = (σ i).1 := fun e' => e (by rw [Fin.eq_of_val_eq e', h1])
        rw [ind_false e, ind_false this]
    rw [sum_congr e3, sum_ind_mul (τ j) fun _ => f j]
  rw [sum_congr e1, sum_swap, sum_congr e2]

section Average

variable {K : Type} [Field K] {n : Nat}

/-- The weight of the block of the state `i`. States with the same label form a block. -/
def mass (w : Fin n → K) (b : Fin n → Nat) (i : Fin n) : K := sum fun j => ind (b j = b i) * w j

/-- The average over the block of `i`. -/
def avg (w : Fin n → K) (b : Fin n → Nat) (f : Fin n → K) (i : Fin n) : K :=
  (sum fun j => ind (b j = b i) * (w j * f j)) / mass w b i

/-- The weighted inner product. -/
def inner (w f g : Fin n → K) : K := sum fun i => w i * (f i * g i)

/-- `f` takes one value on each block. -/
def Resolved (b : Fin n → Nat) (f : Fin n → K) : Prop := ∀ i j, b i = b j → f i = f j

variable {w : Fin n → K} {b : Fin n → Nat}

theorem mass_resolved (w : Fin n → K) (b : Fin n → Nat) : Resolved b (mass w b) := fun i j h => by
  unfold mass; rw [h]

/-- An average takes one value on each block. -/
theorem avg_resolved (w : Fin n → K) (b : Fin n → Nat) (f : Fin n → K) : Resolved b (avg w b f) :=
  fun i j h => by unfold avg mass; rw [h]

/-- Averaging leaves a resolved function as it is. -/
theorem avg_of_resolved (hm : ∀ i, mass w b i ≠ 0) {f : Fin n → K} (hf : Resolved b f) (i : Fin n) :
    avg w b f i = f i := by
  have h : ∀ j, ind (b j = b i) * (w j * f j) = ind (b j = b i) * w j * f i := fun j => by
    by_cases e : b j = b i
    · rw [hf j i e, Semiring.mul_assoc]
    · rw [ind_false e, Semiring.zero_mul, Semiring.zero_mul, Semiring.zero_mul]
  unfold avg
  rw [sum_congr h, ← sum_mul]
  exact mul_div_cancel_left (hm i) (f i)

/-- `Π² = Π`. -/
theorem avg_idem (hm : ∀ i, mass w b i ≠ 0) (f : Fin n → K) (i : Fin n) :
    avg w b (avg w b f) i = avg w b f i := avg_of_resolved hm (avg_resolved w b f) i

/-- `⟨Π f, g⟩ = ⟨f, Π g⟩`. -/
theorem avg_symm (w : Fin n → K) (b : Fin n → Nat) (f g : Fin n → K) :
    inner w (avg w b f) g = inner w f (avg w b g) := by
  have h1 : ∀ i, w i * (avg w b f i * g i) =
      sum fun j => ind (b j = b i) * (w j * f j) * (w i * g i * (mass w b i)⁻¹) := fun i => by
    rw [← sum_mul, avg, Field.div_eq_mul_inv]
    generalize (sum fun j => ind (b j = b i) * (w j * f j)) = z
    generalize (mass w b i)⁻¹ = m
    ac_mul
  have h2 : ∀ j, w j * (f j * avg w b g j) =
      sum fun i => ind (b i = b j) * (w i * g i) * (w j * f j * (mass w b j)⁻¹) := fun j => by
    rw [← sum_mul, avg, Field.div_eq_mul_inv]
    generalize (sum fun i => ind (b i = b j) * (w i * g i)) = z
    generalize (mass w b j)⁻¹ = m
    ac_mul
  have h3 : ∀ j i, ind (b j = b i) * (w j * f j) * (w i * g i * (mass w b i)⁻¹) =
      ind (b i = b j) * (w i * g i) * (w j * f j * (mass w b j)⁻¹) := fun j i => by
    by_cases e : b i = b j
    · rw [ind_true e, ind_true e.symm, mass_resolved w b i j e, Semiring.one_mul, Semiring.one_mul]
      ac_mul
    · rw [ind_false e, ind_false fun e' => e e'.symm, Semiring.zero_mul, Semiring.zero_mul,
        Semiring.zero_mul, Semiring.zero_mul]
  unfold inner
  rw [sum_congr h1, sum_congr h2, sum_swap]
  exact sum_congr fun j => sum_congr fun i => h3 j i

/-- A resolved function sees `f` only through its average. -/
theorem inner_avg_left (hm : ∀ i, mass w b i ≠ 0) {g : Fin n → K} (hg : Resolved b g) (f : Fin n → K) :
    inner w (avg w b f) g = inner w f g := by
  rw [avg_symm]
  exact sum_congr fun i => by rw [avg_of_resolved hm hg]

/-- **Tower, fine after coarse:** `Π₁ Π₂ = Π₂` if the blocks `c` of `Π₂` are unions of blocks `b` of `Π₁`. -/
theorem avg_fine_coarse (hm : ∀ i, mass w b i ≠ 0) {c : Fin n → Nat} (hc : ∀ i j, b i = b j → c i = c j)
    (f : Fin n → K) (i : Fin n) : avg w b (avg w c f) i = avg w c f i :=
  avg_of_resolved hm (fun i j h => avg_resolved w c f i j (hc i j h)) i

/-- **Tower, coarse after fine:** `Π₂ Π₁ = Π₂`. -/
theorem avg_coarse_fine (hm : ∀ i, mass w b i ≠ 0) {c : Fin n → Nat} (hc : ∀ i j, b i = b j → c i = c j)
    (f : Fin n → K) (i : Fin n) : avg w c (avg w b f) i = avg w c f i := by
  have hr : Resolved b fun j => (ind (c j = c i) : K) := fun j k h => by
    show ind (c j = c i) = ind (c k = c i); rw [hc j k h]
  have e : ∀ g : Fin n → K, (sum fun j => ind (c j = c i) * (w j * g j)) =
      inner w g fun j => ind (c j = c i) := fun g => sum_congr fun j => by ac_mul
  unfold avg
  rw [e, e]
  exact congrArg (· / mass w c i) (inner_avg_left hm hr f)

theorem inner_comm (w f g : Fin n → K) : inner w f g = inner w g f :=
  sum_congr fun i => by rw [CommSemiring.mul_comm (f i)]

theorem inner_sub_left (w f g h : Fin n → K) :
    inner w (fun i => f i - g i) h = inner w f h - inner w g h := by
  unfold inner
  rw [← sum_sub]
  exact sum_congr fun i => by rw [sub_mul, mul_sub]

/-- **Pythagoras for nested resolutions:**
`‖f - Π₂ f‖² = ‖f - Π₁ f‖² + ‖Π₁ f - Π₂ f‖²`. -/
theorem pythagoras (hm : ∀ i, mass w b i ≠ 0) {c : Fin n → Nat} (hc : ∀ i j, b i = b j → c i = c j)
    (f : Fin n → K) :
    (inner w (fun i => f i - avg w c f i) fun i => f i - avg w c f i) =
      (inner w (fun i => f i - avg w b f i) fun i => f i - avg w b f i) +
        inner w (fun i => avg w b f i - avg w c f i) fun i => avg w b f i - avg w c f i := by
  have hr : Resolved b fun i => avg w b f i - avg w c f i := fun i j h => by
    show avg w b f i - avg w c f i = avg w b f j - avg w c f j
    rw [avg_resolved w b f i j h, avg_resolved w c f i j (hc i j h)]
  -- the cross term
  have h0 : (inner w (fun i => f i - avg w b f i) fun i => avg w b f i - avg w c f i) = 0 := by
    rw [inner_sub_left, inner_avg_left hm hr, sub_self]
  have h1 : ∀ i, w i * ((f i - avg w c f i) * (f i - avg w c f i)) =
      w i * ((f i - avg w b f i) * (f i - avg w b f i)) +
        w i * ((avg w b f i - avg w c f i) * (avg w b f i - avg w c f i)) +
        (w i * ((f i - avg w b f i) * (avg w b f i - avg w c f i)) +
          w i * ((f i - avg w b f i) * (avg w b f i - avg w c f i))) := fun i => by
    rw [sub_split (f i) (avg w b f i) (avg w c f i)]
    generalize f i - avg w b f i = x
    generalize avg w b f i - avg w c f i = y
    rw [← Semiring.left_distrib, ← Semiring.left_distrib, ← Semiring.left_distrib, Semiring.left_distrib (x + y),
      Semiring.right_distrib, Semiring.right_distrib, CommSemiring.mul_comm y x, Semiring.add_comm (x * y) (y * y),
      add_add_add_comm]
  have h2 := sum_congr h1
  rw [sum_add, sum_add, sum_add] at h2
  unfold inner at *
  rw [h2, h0, Semiring.add_zero, Semiring.add_zero]

/-- The entropy `-Σ w f l(f)` of the density `f`. The function `l` takes the place of the logarithm and is
arbitrary. -/
def ent (l : K → K) (w f : Fin n → K) : K := -inner w f fun i => l (f i)

/-- The relative entropy `Σ w f (l(f) - l(g))`. -/
def rel (l : K → K) (w f g : Fin n → K) : K := inner w f fun i => l (f i) - l (g i)

theorem rel_eq (l : K → K) (w f g : Fin n → K) : rel l w f g = -ent l w f - inner w f fun i => l (g i) := by
  unfold rel ent
  rw [neg_neg, inner_comm, inner_sub_left, inner_comm, inner_comm w _ f]

/-- **Averaging raises the entropy by the relative entropy to the average:** `H(Πf) - H(f) = D(f ‖ Πf)`. -/
theorem coarse_gap (hm : ∀ i, mass w b i ≠ 0) (l : K → K) (f : Fin n → K) :
    ent l w (avg w b f) - ent l w f = rel l w f (avg w b f) := by
  have hr : Resolved b fun i => l (avg w b f i) := fun i j h => congrArg l (avg_resolved w b f i j h)
  rw [rel_eq, ent, inner_avg_left hm hr, Ring.sub_eq_add_neg, Ring.sub_eq_add_neg, Semiring.add_comm]

/-- **Chain rule:** `D(f ‖ Π₂f) = D(f ‖ Π₁f) + D(Π₁f ‖ Π₂f)` for nested resolutions. -/
theorem rel_chain (hm : ∀ i, mass w b i ≠ 0) {c : Fin n → Nat} (hc : ∀ i j, b i = b j → c i = c j)
    (l : K → K) (f : Fin n → K) :
    rel l w f (avg w c f) = rel l w f (avg w b f) + rel l w (avg w b f) (avg w c f) := by
  have hr : Resolved b fun i => l (avg w b f i) - l (avg w c f i) := fun i j h => by
    show l (avg w b f i) - l (avg w c f i) = l (avg w b f j) - l (avg w c f j)
    rw [avg_resolved w b f i j h, avg_resolved w c f i j (hc i j h)]
  unfold rel
  rw [inner_avg_left hm hr]
  unfold inner
  rw [← sum_add]
  exact sum_congr fun i => by
    rw [← Semiring.left_distrib, ← Semiring.left_distrib, ← sub_split]

/-- An invertible map that preserves the weights preserves the entropy. -/
theorem ent_perm {σ τ : Fin n → Fin n} (h1 : ∀ i, τ (σ i) = i) (h2 : ∀ i, σ (τ i) = i)
    (hw : ∀ i, w (σ i) = w i) (l : K → K) (f : Fin n → K) : ent l w (fun i => f (σ i)) = ent l w f := by
  unfold ent inner
  rw [← sum_perm h1 h2 fun i => w i * (f i * l (f i))]
  exact congrArg _ (sum_congr fun i => by rw [hw])

/-- **After any invertible weight-preserving evolution, the resolved entropy exceeds the initial entropy by
exactly the relative entropy to the average.** -/
theorem deterministic_gap (hm : ∀ i, mass w b i ≠ 0) {σ τ : Fin n → Fin n} (h1 : ∀ i, τ (σ i) = i)
    (h2 : ∀ i, σ (τ i) = i) (hw : ∀ i, w (σ i) = w i) (l : K → K) (f : Fin n → K) :
    ent l w (avg w b fun i => f (σ i)) - ent l w f =
      rel l w (fun i => f (σ i)) (avg w b fun i => f (σ i)) := by
  rw [← ent_perm h1 h2 hw l f, coarse_gap hm]

end Average

section Positive

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] {n : Nat}

/-- With positive weights every block has positive mass, which is the hypothesis of the theorems above. -/
theorem mass_ne_zero {w : Fin n → K} (hw : ∀ i, 0 < w i) (b : Fin n → Nat) (i : Fin n) : mass w b i ≠ 0 := by
  have h0 : ∀ j, 0 ≤ ind (b j = b i) * w j := fun j => by
    have := hw j
    by_cases e : b j = b i
    · rw [ind_true e]; grind
    · rw [ind_false e]; grind
  have h1 := le_sum h0 i
  have h2 := hw i
  rw [ind_true rfl] at h1
  unfold mass
  grind

/-- Relative entropy is nonnegative if `l` obeys the tangent inequality of the logarithm at the values that
occur. No rational function obeys it at all rationals, so the hypothesis is restricted to those values. -/
theorem rel_nonneg {w : Fin n → K} (hw : ∀ i, 0 < w i) (b : Fin n → Nat) {l : K → K} {f : Fin n → K}
    (h : ∀ i, f i - avg w b f i ≤ f i * (l (f i) - l (avg w b f i))) : 0 ≤ rel l w f (avg w b f) := by
  have h1 : ∀ i, 0 ≤ w i * (f i * (l (f i) - l (avg w b f i))) - w i * ((f i - avg w b f i) * 1) := fun i => by
    have := OrderedRing.mul_le_mul_of_nonneg_left (h i) (show 0 ≤ w i by have := hw i; grind)
    grind
  have h2 := sum_nonneg h1
  rw [sum_sub] at h2
  have h3 := inner_sub_left w f (avg w b f) fun _ => 1
  rw [inner_avg_left (mass_ne_zero hw b) (fun _ _ _ => rfl), sub_self] at h3
  unfold inner at h3
  unfold rel inner
  grind

end Positive

/-! ## 4. Time reversal -/

/-- An invertible evolution with a reversal: `J² = 1` and `J Φ = Φ⁻¹ J`. -/
structure Reversible (α : Type) where
  step : α → α
  back : α → α
  rev : α → α
  back_step : ∀ x, back (step x) = x
  step_back : ∀ x, step (back x) = x
  rev_rev : ∀ x, rev (rev x) = x
  rev_step : ∀ x, rev (step x) = back (rev x)

theorem rev_iter {α : Type} (S : Reversible α) (t : Nat) (x : α) :
    S.rev (iter S.step t x) = iter S.back t (S.rev x) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iter]; rw [S.rev_step, ih]

/-- **Resolved evolution is symmetric in time.** If `Π` commutes with the reversal and the start is fixed by
it, the resolved state at time `-t` is the reversed resolved state at time `t`, and every observable that the
reversal leaves unchanged agrees at `t` and `-t`. -/
theorem resolved_even {α γ : Type} (S : Reversible α) {P : α → α} (hP : ∀ x, S.rev (P x) = P (S.rev x))
    {x : α} (hx : S.rev x = x) {A : α → γ} (hA : ∀ y, A (S.rev y) = A y) (t : Nat) :
    P (iter S.back t x) = S.rev (P (iter S.step t x)) ∧
      A (P (iter S.back t x)) = A (P (iter S.step t x)) := by
  have h : P (iter S.back t x) = S.rev (P (iter S.step t x)) := by rw [hP, rev_iter, hx]
  exact ⟨h, by rw [h, hA]⟩

/-- The rotation of four states with the reversal `x ↦ -x`. -/
def ring4 : Reversible (Fin 4) where
  step x := x + 1
  back x := x - 1
  rev x := -x
  back_step := by decide
  step_back := by decide
  rev_rev := by decide
  rev_step := by decide

/-- The condition on the observable is needed: the position itself is not even in time. -/
theorem odd_observable_control : ring4.rev 0 = 0 ∧ iter ring4.back 1 0 ≠ iter ring4.step 1 0 := by decide

/-- A quantity that never falls and returns to its starting value is constant in between. -/
theorem no_arrow_if_periodic {K : Type} [LE K] [IsLinearOrder K] {S : Nat → K} {N : Nat}
    (hm : ∀ t, S t ≤ S (t + 1)) (hN : S N = S 0) {t : Nat} (ht : t ≤ N) : S t = S 0 := by
  have up : ∀ s d, S s ≤ S (s + d) := fun s d => by
    induction d with
    | zero => exact (le_total (a := S s) (b := S s)).elim id id
    | succ d ih => exact le_trans ih (hm (s + d))
  obtain ⟨d, hd⟩ := Nat.le.dest ht
  have h1 := up 0 t
  have h2 := up t d
  rw [Nat.zero_add] at h1
  rw [hd, hN] at h2
  exact le_antisymm h2 h1

/-! ### Fine equilibrium without coarse detailed balance -/

/-- Nine states in three blocks: two of three move forwards, one backwards. -/
def step9 (x : Fin 3 × Fin 3) : Fin 3 × Fin 3 := if x.2 = 2 then (x.1 - 1, x.2) else (x.1 + 1, x.2)

/-- The number of states that go from block `i` to block `j`. -/
def flow9 (i j : Fin 3) : Nat := ((List.finRange 3).filter fun k => (step9 (i, k)).1 = j).length

/-- The map is injective, and still carries twice as many states forwards as backwards. -/
theorem step9_driven : (∀ a b c d, step9 (a, b) = step9 (c, d) → a = c ∧ b = d) ∧
    ∀ i, flow9 i (i + 1) = 2 ∧ flow9 (i + 1) i = 1 := by decide

/-! ## 5. Symmetric dissipation -/

section Generic

variable {K : Type} [Field K] {n : Nat}

/-- The standard inner product. -/
def dot (v u : Fin n → K) : K := sum fun i => v i * u i

/-- A matrix applied to a vector. -/
def app (M : Fin n → Fin n → K) (v : Fin n → K) : Fin n → K := fun i => sum fun j => M i j * v j

theorem dot_comm (v u : Fin n → K) : dot v u = dot u v := sum_congr fun _ => CommSemiring.mul_comm _ _

theorem dot_add_right (v u z : Fin n → K) : (dot v fun i => u i + z i) = dot v u + dot v z := by
  unfold dot
  rw [← sum_add]
  exact sum_congr fun i => Semiring.left_distrib _ _ _

theorem dot_smul_right (a : K) (v u : Fin n → K) : (dot v fun i => a * u i) = a * dot v u := by
  unfold dot
  rw [mul_sum]
  exact sum_congr fun i => mul_left_comm _ _ _

theorem app_add (M : Fin n → Fin n → K) (v u : Fin n → K) (i : Fin n) :
    app M (fun j => v j + u j) i = app M v i + app M u i := dot_add_right (M i) v u

theorem app_smul (M : Fin n → Fin n → K) (a : K) (v : Fin n → K) (i : Fin n) :
    app M (fun j => a * v j) i = a * app M v i := dot_smul_right a (M i) v

/-- `⟨v, M u⟩ = ⟨Mᵀ v, u⟩`. -/
theorem dot_app (M : Fin n → Fin n → K) (v u : Fin n → K) :
    dot v (app M u) = dot (app (fun i j => M j i) v) u := by
  have h1 : ∀ i, v i * app M u i = sum fun j => v i * (M i j * u j) := fun i => mul_sum _ _
  have h2 : ∀ j, app (fun i j => M j i) v j * u j = sum fun i => M i j * v i * u j := fun j => sum_mul _ _
  unfold dot
  rw [sum_congr h1, sum_congr h2, sum_swap]
  exact sum_congr fun j => sum_congr fun i => by ac_mul

/-- `⟨v, L u⟩ = -⟨L v, u⟩` for `Lᵀ = -L`. -/
theorem dot_skew {L : Fin n → Fin n → K} (hL : ∀ i j, L j i = -L i j) (v u : Fin n → K) :
    dot v (app L u) = -dot (app L v) u := by
  rw [dot_app]
  unfold dot
  rw [← sum_neg]
  exact sum_congr fun i => by
    rw [← neg_mul]
    refine congrArg (· * u i) ?_
    show (sum fun j => L j i * v j) = -sum fun j => L i j * v j
    rw [← sum_neg]
    exact sum_congr fun j => by rw [hL i j, neg_mul]

end Generic

section GenericOrder

variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] {n : Nat}

/-- For positive semidefinite `M`, a vector `e` with `⟨e, M e⟩ = 0` has `⟨e, M v⟩ + ⟨v, M e⟩ = 0` for all
`v`. -/
theorem psd_cross {M : Fin n → Fin n → K} (hM : ∀ v, 0 ≤ dot v (app M v)) {e : Fin n → K}
    (he : dot e (app M e) = 0) (v : Fin n → K) : dot e (app M v) + dot v (app M e) = 0 := by
  refine no_linear_term (k := dot v (app M v)) fun x => ?_
  have h := hM fun i => e i + x * v i
  have h1 : app M (fun i => e i + x * v i) = fun i => app M e i + x * app M v i := by
    funext i; rw [app_add, app_smul]
  rw [h1, dot_add_right, dot_smul_right, dot_comm _ (app M e), dot_comm _ (app M v), dot_add_right,
    dot_add_right, dot_smul_right, dot_smul_right, dot_comm _ e, dot_comm _ v, dot_comm _ e, dot_comm _ v,
    he] at h
  grind

/-- For symmetric positive semidefinite `M`, no dissipation means no force: `⟨v, M v⟩ = 0` gives `M v = 0`. -/
theorem psd_kernel {M : Fin n → Fin n → K} (hS : ∀ i j, M i j = M j i) (hM : ∀ v, 0 ≤ dot v (app M v))
    {v : Fin n → K} (hv : dot v (app M v) = 0) (i : Fin n) : app M v i = 0 := by
  have hT : (fun i j => M j i) = M := by funext i j; exact hS j i
  have h1 := psd_cross hM hv (app M v)
  rw [dot_app, hT] at h1
  have h2 := le_sum (fun j => mul_self_nonneg (app M v j)) i
  apply Classical.byContradiction
  intro h
  have h3 := mul_self_pos h
  unfold dot at h1
  grind

/-- **A symmetric gradient flow has no cycle.** If `x_{k+1} = x_k + M(x_k) ∇S(x_k)` with `M` symmetric and
positive semidefinite, and `S` rises by at least `⟨∇S, M ∇S⟩` in each step, then an orbit that returns after `N`
steps never moved. -/
theorem gradient_flow_no_cycle {S : (Fin n → K) → K} {dS : (Fin n → K) → Fin n → K}
    {M : (Fin n → K) → Fin n → Fin n → K} {x : Nat → Fin n → K} {N : Nat}
    (hS : ∀ y i j, M y i j = M y j i) (hM : ∀ y v, 0 ≤ dot v (app (M y) v))
    (hx : ∀ k i, x (k + 1) i = x k i + app (M (x k)) (dS (x k)) i)
    (hup : ∀ k, dot (dS (x k)) (app (M (x k)) (dS (x k))) ≤ S (x (k + 1)) - S (x k))
    (hN : ∀ i, x N i = x 0 i) {k : Nat} (hk : k ≤ N) (i : Fin n) : x k i = x 0 i := by
  have hmono : ∀ k, S (x k) ≤ S (x (k + 1)) := fun k => by
    have := hM (x k) (dS (x k)); have := hup k; grind
  have hxN : x N = x 0 := funext hN
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := no_arrow_if_periodic (S := fun k => S (x k)) hmono (congrArg S hxN) hk
    have h2 := no_arrow_if_periodic (S := fun k => S (x k)) hmono (congrArg S hxN) (Nat.le_of_succ_le hk)
    have h3 : dot (dS (x k)) (app (M (x k)) (dS (x k))) = 0 := by
      have := hM (x k) (dS (x k)); have := hup k; grind
    rw [hx, psd_kernel (hS _) (hM _) h3, Semiring.add_zero, ih (Nat.le_of_succ_le hk)]

/-- **Strict drift excludes a return.** If the drift is nonnegative and positive at one step before `N`, then
`x N ≠ x 0`. Any state space. -/
theorem strict_drift_no_return {α : Type} {S : α → K} {D : α → K} {x : Nat → α} (hD : ∀ y, 0 ≤ D y)
    (hup : ∀ k, D (x k) ≤ S (x (k + 1)) - S (x k)) {k N : Nat} (hk : k < N) (hpos : 0 < D (x k)) :
    x N ≠ x 0 := by
  intro hN
  have hmono : ∀ k, S (x k) ≤ S (x (k + 1)) := fun k => by have := hD (x k); have := hup k; grind
  have h1 := no_arrow_if_periodic (S := fun k => S (x k)) hmono (congrArg S hN) hk
  have h2 := no_arrow_if_periodic (S := fun k => S (x k)) hmono (congrArg S hN) (Nat.le_of_lt hk)
  have := hup k
  grind

/-- **The GENERIC identities.** With `Lᵀ = -L`, `M` positive semidefinite, `L ∇S = 0` and `M ∇E = 0`, the flow
`L ∇E + M ∇S` conserves the energy exactly and never lowers the entropy. `M` need not be symmetric. -/
theorem generic_flow {L M : Fin n → Fin n → K} {dE dS : Fin n → K} (hL : ∀ i j, L j i = -L i j)
    (hM : ∀ v, 0 ≤ dot v (app M v)) (hLS : ∀ i, app L dS i = 0) (hME : ∀ i, app M dE i = 0) :
    (dot dE fun i => app L dE i + app M dS i) = 0 ∧
      (dot dS fun i => app L dE i + app M dS i) = dot dS (app M dS) ∧ 0 ≤ dot dS (app M dS) := by
  have zero : ∀ {f : Fin n → K} (v : Fin n → K), (∀ i, f i = 0) → dot v f = 0 := fun {f} v h =>
    (sum_congr fun i => by rw [h i, Semiring.mul_zero]).trans (sum_zero n)
  have h1 : dot dE (app L dE) = 0 := by
    have := dot_skew hL dE dE
    rw [dot_comm (app L dE)] at this
    grind
  have h2 := psd_cross hM (zero dE hME) dS
  rw [zero dS hME, Semiring.add_zero] at h2
  have h3 : dot dS (app L dE) = 0 := by rw [dot_skew hL, dot_comm, zero dE hLS, neg_zero]
  refine ⟨by rw [dot_add_right, h1, h2, Semiring.add_zero], ?_, hM dS⟩
  rw [dot_add_right, h3, zero_add]

/-- Symmetry is needed in `psd_kernel`: the quarter turn never dissipates, and still moves every nonzero
vector. -/
theorem skew_moves_without_dissipation (v0 v1 : K) (h : v0 ≠ 0 ∨ v1 ≠ 0) :
    v0 * (0 * v0 + -1 * v1) + v1 * (1 * v0 + 0 * v1) = 0 ∧
      (0 * v0 + -1 * v1 ≠ 0 ∨ 1 * v0 + 0 * v1 ≠ 0) := by
  constructor
  · grind
  · rcases h with h | h
    · exact .inr (by grind)
    · exact .inl (by grind)

/-- **An oscillator is not a gradient flow.** The matrix `[[0, 1], [-1, 0]]` is not `M H` with
`M = [[a, b], [b, c]]` positive semidefinite and `H = [[x, y], [y, z]]` symmetric. -/
theorem oscillator_not_gradient {a b c : K} (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : b * b ≤ a * c) (x y z : K) :
    ¬ (a * x + b * y = 0 ∧ a * y + b * z = 1 ∧ b * x + c * y = -1 ∧ b * y + c * z = 0) := by
  rintro ⟨h1, h2, h3, h4⟩
  have e1 : (a * c - b * b) * y = -a := by
    have : (a * c - b * b) * y = a * (b * x + c * y) - b * (a * x + b * y) := by grind
    rw [this, h1, h3]; grind
  have e2 : (a * c - b * b) * y = c := by
    have : (a * c - b * b) * y = c * (a * y + b * z) - b * (b * y + c * z) := by grind
    rw [this, h2, h4]; grind
  have h5 : a = 0 := by grind
  have h6 : c = 0 := by grind
  subst h5; subst h6
  have h7 : b = 0 := by
    apply Classical.byContradiction
    intro h
    have := mul_self_pos h
    grind
  subst h7
  grind

/-- It is one if `M` may be indefinite: `M = diag(1, -1)`, `H = [[0, 1], [1, 0]]`. -/
theorem oscillator_indefinite_gradient : ((1 : K) * 0 + 0 * 1 = 0) ∧ ((1 : K) * 1 + 0 * 0 = 1) ∧
    ((0 : K) * 0 + -1 * 1 = -1) ∧ ((0 : K) * 1 + -1 * 0 = 0) := by grind

end GenericOrder

/-! ## 6. Winding -/

section Winding

/-- The next site on the cycle `ℤ/N`. -/
def next {N : Nat} (i : Fin N) : Fin N :=
  if h : i.1 + 1 < N then ⟨i.1 + 1, h⟩ else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.2⟩

/-- The previous site. -/
def prev : {N : Nat} → Fin N → Fin N
  | _ + 1, ⟨0, _⟩ => ⟨_, Nat.lt_succ_self _⟩
  | _ + 1, ⟨k + 1, h⟩ => ⟨k, Nat.lt_of_succ_lt h⟩

theorem prev_next {N : Nat} (i : Fin N) : prev (next i) = i := by
  match N, i with
  | m + 1, ⟨i, hi⟩ =>
    unfold next
    split
    · rfl
    · next h =>
      refine Fin.eq_of_val_eq (Nat.le_antisymm ?_ (Nat.le_of_lt_succ hi))
      exact (Nat.lt_or_ge (i + 1) (m + 1)).elim (fun e => absurd e h) Nat.le_of_succ_le_succ

theorem next_prev {N : Nat} (i : Fin N) : next (prev i) = i := by
  match N, i with
  | m + 1, ⟨0, _⟩ =>
    unfold next
    split
    · next h => exact absurd h (Nat.lt_irrefl _)
    · rfl
  | m + 1, ⟨k + 1, h⟩ =>
    unfold next
    split
    · rfl
    · next e => exact absurd h e

variable {R : Type} [Ring R]

/-- **An exact variation does not change the winding.** On `ℤ/N`, adding `θ(i+1) - θ(i)` to `ω` leaves the sum
round the cycle as it was. -/
theorem winding_invariant {N : Nat} (ω θ : Fin N → R) :
    (sum fun i => ω i + (θ (next i) - θ i)) = sum ω := by
  rw [sum_add, sum_sub, sum_perm prev_next next_prev, sub_self, Semiring.add_zero]

/-- A form with nonzero winding is not exact, and no exact variation removes its winding. -/
theorem winding_obstruction {N : Nat} {ω : Fin N → R} (h : sum ω ≠ 0) (θ : Fin N → R) :
    (sum fun i => ω i + (θ (next i) - θ i)) ≠ 0 ∧ ¬ ∀ i, ω i = θ (next i) - θ i := by
  refine ⟨by rw [winding_invariant]; exact h, fun e => h ?_⟩
  have h1 := winding_invariant (fun _ => 0) θ
  rw [sum_zero] at h1
  rw [← h1]
  exact sum_congr fun i => by rw [e i, zero_add]

end Winding

end EntropicMadelung
