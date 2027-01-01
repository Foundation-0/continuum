import Init

/-!
# DSS fractional criticality engine (Init only)

Scope. This file proves ORDERED-FIELD ALGEBRA and abstract normed-group recursions. It does not
define the Navier-Stokes equations, and it does not prove blow-up, existence of a profile, or
global regularity. `K` is any linearly ordered field, so every generic theorem can be used at the reals.

Part A: scaling exponents and the energy wall at alpha = 5/4.
Part B: stable/unstable closure, trapping, certificate absorption, free-unknown elimination.
Part C: transfer criterion for PDE families.
-/

open Lean.Grind Std

set_option linter.unusedSectionVars false

namespace DSSEngine

universe u v

section Generic

variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-! ## Ordered-field helpers -/

theorem mul_le_left {a b c : K} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  OrderedRing.mul_le_mul_of_nonneg_left h hc

theorem mul_lt_left {a b c : K} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have := OrderedRing.mul_pos (show (0 : K) < b - a by grind) hc
  grind

theorem mul_nn {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have := mul_le_left hb ha
  grind

theorem pos_of_mul {a b : K} (hb : 0 < b) (h : 0 < a * b) : 0 < a := by
  by_cases ha : 0 < a
  · exact ha
  · have := mul_nn (show (0 : K) ≤ -a by grind) (show (0 : K) ≤ b by grind)
    grind

theorem mul_self_le {a b : K} (ha : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b := by
  have h1 := mul_le_left h ha
  have h2 := mul_le_left h (show (0 : K) ≤ b by grind)
  grind

theorem lt_of_mul_self {a b : K} (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  by_cases hab : a < b
  · exact hab
  · have := mul_self_le hb (show b ≤ a by grind)
    grind

/-- Sign of a quotient with positive denominator, in product form. -/
theorem sign_of_mul {x d n : K} (hd : 0 < d) (h : x * d = n) :
    (x < 0 ↔ n < 0) ∧ (x = 0 ↔ n = 0) ∧ (0 < x ↔ 0 < n) := by
  have p : 0 < x → 0 < n := fun hx => by have := OrderedRing.mul_pos hx hd; grind
  have q : x < 0 → n < 0 := fun hx => by
    have := OrderedRing.mul_pos (show (0 : K) < -x by grind) hd; grind
  have z : x = 0 → n = 0 := fun hx => by subst hx; grind
  grind

theorem pow_pos' {a : K} (h : 0 < a) : ∀ n : Nat, 0 < a ^ n
  | 0 => by rw [Semiring.pow_zero]; grind
  | n + 1 => by rw [Semiring.pow_succ]; exact OrderedRing.mul_pos (pow_pos' h n) h

theorem pow_nn {a : K} (h : 0 ≤ a) : ∀ n : Nat, 0 ≤ a ^ n
  | 0 => by rw [Semiring.pow_zero]; grind
  | n + 1 => by rw [Semiring.pow_succ]; exact mul_nn (pow_nn h n) h

theorem mul_pow' (a b : K) : ∀ n : Nat, a ^ n * b ^ n = (a * b) ^ n
  | 0 => by simp only [Semiring.pow_zero]; grind
  | n + 1 => by simp only [Semiring.pow_succ]; rw [← mul_pow' a b n]; grind

theorem one_le_pow' {a : K} (h : 1 ≤ a) : ∀ n : Nat, 1 ≤ a ^ n
  | 0 => by rw [Semiring.pow_zero]; grind
  | n + 1 => by
    rw [Semiring.pow_succ]
    have ih := one_le_pow' h n
    have := mul_le_left h (show (0 : K) ≤ a ^ n by grind)
    grind

theorem pow_succ_lt_one {a : K} (h0 : 0 < a) (h1 : a < 1) : ∀ n : Nat, a ^ (n + 1) < 1
  | 0 => by rw [Semiring.pow_succ, Semiring.pow_zero]; grind
  | n + 1 => by
    rw [Semiring.pow_succ]
    have ih := pow_succ_lt_one h0 h1 n
    have := mul_lt_left h1 (pow_pos' h0 (n + 1))
    grind

theorem pow_strict_anti {a : K} (h0 : 0 < a) (h1 : a < 1) {m n : Nat} (h : m < n) :
    a ^ n < a ^ m := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + (d + 1) := ⟨n - m - 1, by omega⟩
  rw [Semiring.pow_add]
  have := mul_lt_left (pow_succ_lt_one h0 h1 d) (pow_pos' h0 m)
  grind

theorem pow_anti {a : K} (h0 : 0 < a) (h1 : a < 1) {m n : Nat} (h : m ≤ n) :
    a ^ n ≤ a ^ m := by
  by_cases e : m = n
  · subst e; grind
  · have := pow_strict_anti h0 h1 (show m < n by omega); grind

/-! ## Part A. Scaling exponents -/

/-- Self-similar damping of the homogeneous Sobolev norm of order `s` for dissipation `(-Δ)^α`
in dimension three. In self-similar time `s_time = -log (T - t)` the free linear flow contracts
that norm by `exp (-damp s α * s_time)`, and the norm of a profile grows like
`(T - t)^(-damp s α)`. -/
def damp (s α : K) : K := (4 * α - 5 + 2 * s) / (4 * α)

/-- Critical Sobolev index `s_c = (5 - 4α)/2`. -/
def critIndex (α : K) : K := (5 - 4 * α) / 2

/-- Exponent of the time singularity of the Duhamel kernel on the space of order `s`:
`‖K(τ)(u,v)‖ ≤ C τ^(-duhamel s α) ‖u‖ ‖v‖`. For `s = 1`, `α = 1` it is the `3/4` of (3.7). -/
def duhamel (s α : K) : K := (5 - 2 * s) / (4 * α)

/-- Exponent `p` such that the energy inequality forces `∫ (T-t)^(-p) dt < ∞` when `‖∇u‖` blows up
at the profile rate: `p = 2 α * damp 1 α`. -/
def enstrophyLoad (α : K) : K := 2 * α * damp 1 α

theorem damp_mul {s α : K} (h : 0 < α) : damp s α * (4 * α) = 4 * α - 5 + 2 * s := by
  unfold damp; grind

/-- The L2 coefficient changes sign exactly at 5/4: this is the energy wall. -/
theorem energy_sign {α : K} (h : 0 < α) :
    (damp 0 α < 0 ↔ α < 5 / 4) ∧ (damp 0 α = 0 ↔ α = 5 / 4) ∧ (0 < damp 0 α ↔ 5 / 4 < α) := by
  have := sign_of_mul (show (0 : K) < 4 * α by grind) (damp_mul (s := 0) h)
  grind

/-- The contraction used by the engine (order one) is `1 - 3/(4α)`, the `dilExponent` of the
repository, and it is positive iff `α > 3/4`. It does NOT vanish at 5/4. -/
theorem h1_damp {α : K} (h : 0 < α) :
    damp 1 α = 1 - 3 / (4 * α) ∧ (0 < damp 1 α ↔ 3 / 4 < α) := by
  have := sign_of_mul (show (0 : K) < 4 * α by grind) (damp_mul (s := 1) h)
  refine ⟨?_, by grind⟩
  unfold damp; grind

theorem h1_damp_values :
    damp (1 : K) 1 = 1 / 4 ∧ damp (1 : K) (501 / 500) = 42 / 167 ∧ damp (1 : K) (5 / 4) = 2 / 5 := by
  unfold damp; grind

/-- Linear decay plus kernel singularity is exactly one, for every `s`. Hence the kernel is
integrable in time iff the free flow contracts. -/
theorem duhamel_damp {s α : K} (h : 0 < α) :
    duhamel s α + damp s α = 1 ∧ (duhamel s α < 1 ↔ 0 < damp s α) := by
  have e : duhamel s α + damp s α = 1 := by unfold duhamel damp; grind
  exact ⟨e, by grind⟩

theorem damp_pos_iff {s α : K} (h : 0 < α) : 0 < damp s α ↔ critIndex α < s := by
  have := sign_of_mul (show (0 : K) < 4 * α by grind) (damp_mul (s := s) h)
  unfold critIndex; grind

/-- A Sobolev index at which the semilinear argument closes (`s_c < s < 3/2`) exists iff `α > 1/2`. -/
theorem engine_index_exists {α : K} : (∃ s : K, critIndex α < s ∧ s < 3 / 2) ↔ 1 / 2 < α := by
  unfold critIndex
  constructor
  · rintro ⟨s, h1, h2⟩; grind
  · intro h
    exact ⟨((5 - 4 * α) / 2 + 3 / 2) / 2, by grind, by grind⟩

/-- Divergence of the dissipation budget: the load reaches one exactly at 5/4. -/
theorem enstrophy_wall {α : K} (h : 0 < α) :
    enstrophyLoad α = (4 * α - 3) / 2 ∧ (enstrophyLoad α < 1 ↔ α < 5 / 4) ∧
      (enstrophyLoad α = 1 ↔ α = 5 / 4) := by
  have e : enstrophyLoad α = (4 * α - 3) / 2 := by unfold enstrophyLoad damp; grind
  rw [e]; grind

/-- The literal use of `α < 5/4` in `radial_le` (TorusCutoffMass): decay `p = 2α - 1 < 3/2`. -/
theorem cutoff_mass_exponent {α : K} :
    (2 * α - 1 < 3 / 2 ↔ α < 5 / 4) ∧ 3 - 2 * (2 * α - 1) = 5 - 4 * α := by grind

/-- Direct exclusion on the far side: the period mean of the `L²` identity of a profile reads
`damp 0 α * X + Y = 0` with `X = mean ‖W‖²` and `Y = mean ‖(-Δ)^(α/2) W‖²`. -/
theorem l2_profile_trivial {α X Y : K} (h : 5 / 4 < α) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hid : damp 0 α * X + Y = 0) : X = 0 := by
  have hd := (energy_sign (show 0 < α by grind)).2.2.mpr h
  by_cases c : X = 0
  · exact c
  · have := OrderedRing.mul_pos hd (show 0 < X by grind); grind

/-! ### The energy ledger of a discretely self-similar orbit -/

/-- Dissipation spent in the first `n` periods when period `k` costs `D * r^k`. -/
def ledger (r D : K) : Nat → K
  | 0 => 0
  | n + 1 => ledger r D n + D * r ^ n

/-- `n` equal payments. -/
def rep (D : K) : Nat → K
  | 0 => 0
  | n + 1 => rep D n + D

theorem ledger_closed (r D : K) (n : Nat) : ledger r D n * (1 - r) = D * (1 - r ^ n) := by
  induction n with
  | zero => simp only [ledger, Semiring.pow_zero]; grind
  | succ n ih => simp only [ledger, Semiring.pow_succ]; grind

theorem ledger_bounded {r D : K} (hr : 0 < r) (hr1 : r < 1) (hD : 0 ≤ D) (n : Nat) :
    ledger r D n ≤ D / (1 - r) := by
  have h := ledger_closed r D n
  have hp := mul_nn hD (show (0 : K) ≤ r ^ n by have := pow_pos' hr n; grind)
  have e : (D / (1 - r) - ledger r D n) * (1 - r) = D * r ^ n := by grind
  by_cases c : ledger r D n ≤ D / (1 - r)
  · exact c
  · have := OrderedRing.mul_pos (show (0 : K) < ledger r D n - D / (1 - r) by grind)
      (show (0 : K) < 1 - r by grind)
    grind

theorem rep_le_ledger {r D : K} (hr : 1 ≤ r) (hD : 0 ≤ D) : ∀ n, rep D n ≤ ledger r D n
  | 0 => by simp only [rep, ledger]; grind
  | n + 1 => by
    have ih := rep_le_ledger hr hD n
    have := mul_le_left (one_le_pow' hr n) hD
    simp only [rep, ledger]; grind

/-- Exact wall for the per-period ratio. For `α = m/n` the ratio `r = λ^((5-4α)/(2α))` is the
positive solution of `r^(2m) λ^(4m) = λ^(5n)`; it is below one iff `4m < 5n`, i.e. `α < 5/4`. -/
theorem period_ratio_wall {r l : K} {m n : Nat} (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (hl1 : l < 1)
    (h : r ^ (2 * m) * l ^ (4 * m) = l ^ (5 * n)) : r < 1 ↔ 4 * m < 5 * n := by
  have hp := pow_pos' hl (4 * m)
  constructor
  · intro hr1
    by_cases c : 4 * m < 5 * n
    · exact c
    · have h1 := pow_anti hl hl1 (show 5 * n ≤ 4 * m by omega)
      obtain ⟨d, hd⟩ : ∃ d, 2 * m = d + 1 := ⟨2 * m - 1, by omega⟩
      have h2 := pow_succ_lt_one hr hr1 d
      rw [← hd] at h2
      have := mul_lt_left h2 hp
      grind
  · intro c
    by_cases hr1 : r < 1
    · exact hr1
    · have h1 := pow_strict_anti hl hl1 c
      have h2 := one_le_pow' (show 1 ≤ r by grind) (2 * m)
      have := mul_le_left h2 (show (0 : K) ≤ l ^ (4 * m) by grind)
      grind

/-- **Energy wall.** In an Archimedean field, a nonzero orbit whose `k`-th period dissipates
`D r^k` with the DSS ratio at `α = m/n` fits inside SOME finite energy budget iff `α < 5/4`. -/
theorem energy_wall (arch : ∀ x D : K, 0 < D → ∃ n, x < rep D n)
    {r l D : K} {m n : Nat} (hm : 0 < m) (hr : 0 < r) (hl : 0 < l) (hl1 : l < 1) (hD : 0 < D)
    (h : r ^ (2 * m) * l ^ (4 * m) = l ^ (5 * n)) :
    (∃ E, ∀ k, ledger r D k ≤ E) ↔ 4 * m < 5 * n := by
  rw [← period_ratio_wall hm hr hl hl1 h]
  constructor
  · rintro ⟨E, hE⟩
    by_cases c : r < 1
    · exact c
    · obtain ⟨k, hk⟩ := arch E D hD
      have h1 := rep_le_ledger (show 1 ≤ r by grind) (show 0 ≤ D by grind) k
      have h2 := hE k
      grind
  · intro c
    exact ⟨D / (1 - r), ledger_bounded hr c (by grind)⟩

/-! ## Part B. Periodic orbit: stable part, finite-rank unstable part, closure -/

section Group
variable {V : Type v} [AddCommGroup V]

theorem g_sub_zero (x : V) : x - 0 = x := by
  have h : (-0 : V) = 0 := by rw [← AddCommMonoid.add_zero (-0 : V), AddCommGroup.neg_add_cancel]
  rw [AddCommGroup.sub_eq_add_neg, h, AddCommMonoid.add_zero]

theorem g_sub_add (x y : V) : x - y + y = x := by
  rw [AddCommGroup.sub_eq_add_neg, AddCommMonoid.add_assoc, AddCommGroup.neg_add_cancel,
    AddCommMonoid.add_zero]

theorem g_cancel {x y z : V} (h : x + z = y + z) : x = y := by
  have h2 := congrArg (fun t => t + -z) h
  simp only [AddCommMonoid.add_assoc] at h2
  rwa [AddCommMonoid.add_comm z (-z), AddCommGroup.neg_add_cancel, AddCommMonoid.add_zero,
    AddCommMonoid.add_zero] at h2

theorem g_neg_sub (x y : V) : -(x - y) = y - x := by
  apply g_cancel (z := x - y)
  rw [AddCommGroup.neg_add_cancel]
  apply g_cancel (z := y)
  rw [AddCommMonoid.add_assoc, g_sub_add, g_sub_add, AddCommMonoid.add_comm, AddCommMonoid.add_zero]

theorem g_add_sub_add (x y z : V) : x + z - (y + z) = x - y := by
  apply g_cancel (z := y + z)
  rw [g_sub_add, ← AddCommMonoid.add_assoc, g_sub_add]

end Group

/-- A norm with values in `K` on an abelian group. -/
structure GNorm (K : Type u) (V : Type v) [Field K] [LE K] [AddCommGroup V] where
  n : V → K
  nonneg : ∀ x, 0 ≤ n x
  zero : n 0 = 0
  tri : ∀ x y, n (x + y) ≤ n x + n y
  neg : ∀ x, n (-x) = n x

section Dynamics

variable {V : Type v} [AddCommGroup V] (N : GNorm K V)

theorem GNorm.sub_le (x y : V) : N.n (x - y) ≤ N.n x + N.n y := by
  have h := N.tri x (-y)
  rw [N.neg] at h
  rw [AddCommGroup.sub_eq_add_neg]; exact h

/-- Forced recursion `x_{k+1} = A x_k + f_k`, equation (4.14) of the paper. -/
def traj (A : V → V) (f : Nat → V) (x0 : V) : Nat → V
  | 0 => x0
  | k + 1 => A (traj A f x0 k) + f k

/-- Stable part: contraction rate `a`, target rate `Θ`, and any `B` with `a B + C ≤ Θ B`. -/
theorem stable_bound {A : V → V} {f : Nat → V} {x0 : V} {a Θ B C : K} (ha : 0 ≤ a) (hΘ : 0 ≤ Θ)
    (hA : ∀ x, N.n (A x) ≤ a * N.n x) (hf : ∀ k, N.n (f k) ≤ C * Θ ^ k)
    (hx : N.n x0 ≤ B) (hB : a * B + C ≤ Θ * B) :
    ∀ k, N.n (traj A f x0 k) ≤ B * Θ ^ k
  | 0 => by simp only [traj, Semiring.pow_zero]; grind
  | k + 1 => by
    have ih := stable_bound ha hΘ hA hf hx hB k
    have h1 := N.tri (A (traj A f x0 k)) (f k)
    have h2 := hA (traj A f x0 k)
    have h3 := mul_le_left ih ha
    have h4 := hf k
    have h5 := mul_le_left hB (pow_nn hΘ k)
    simp only [traj, Semiring.pow_succ]; grind

/-- Unstable part (Lyapunov-Perron, finite horizon). `M` has right inverse `Mi` of norm at most
`q`, and `q (Θ B + C) ≤ B`. For every horizon `L` some solution ends at zero and obeys the bound
`c B Θ^k`, with `B` independent of `L` and of the rank. -/
theorem unstable_horizon {M Mi : V → V} {q Θ B C : K} (hq : 0 ≤ q) (hΘ : 0 ≤ Θ)
    (hMi : ∀ x, M (Mi x) = x) (hn : ∀ x, N.n (Mi x) ≤ q * N.n x) (hB0 : 0 ≤ B)
    (hB : q * (Θ * B + C) ≤ B) :
    ∀ (L : Nat) (f : Nat → V) (c : K), 0 ≤ c → (∀ k, N.n (f k) ≤ c * C * Θ ^ k) →
      ∃ x : Nat → V, x L = 0 ∧ (∀ k, k < L → x (k + 1) = M (x k) + f k) ∧
        ∀ k, k ≤ L → N.n (x k) ≤ c * B * Θ ^ k
  | 0, f, c, hc, hf => by
    refine ⟨fun _ => 0, rfl, fun k hk => absurd hk (Nat.not_lt_zero k), fun k _ => ?_⟩
    simp only [N.zero]
    exact mul_nn (mul_nn hc hB0) (pow_nn hΘ k)
  | L + 1, f, c, hc, hf => by
    obtain ⟨x, hL, hx, hb⟩ := unstable_horizon hq hΘ hMi hn hB0 hB L (fun k => f (k + 1))
      (c * Θ) (mul_nn hc hΘ) (fun k => by have := hf (k + 1); rw [Semiring.pow_succ] at this; grind)
    refine ⟨fun k => match k with | 0 => Mi (x 0 - f 0) | k + 1 => x k, hL, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => simp only [hMi, g_sub_add]
      | succ k => exact hx k (by omega)
    · intro k hk
      cases k with
      | zero =>
        have h0 := hb 0 (by omega)
        have h1 := hf 0
        have h2 := hn (x 0 - f 0)
        have h3 := N.sub_le (x 0) (f 0)
        have h4 := mul_le_left (show N.n (x 0 - f 0) ≤ c * (Θ * B + C) by
          rw [Semiring.pow_zero] at h0 h1; grind) hq
        have h5 := mul_le_left hB hc
        simp only [Semiring.pow_zero]; grind
      | succ k =>
        have := hb k (by omega)
        simp only [Semiring.pow_succ]; grind

/-- Two admissible corrections for horizon `L` differ by at most `q^L` times the size allowed at
time `L`. With size `B Θ^L` this is `2 B (q Θ)^L`, so the corrections form a Cauchy sequence. -/
theorem correction_rigid {M : V → V} {q : K} (hq : 0 ≤ q) (hsub : ∀ x y, M (x - y) = M x - M y)
    (hexp : ∀ x, N.n x ≤ q * N.n (M x)) (f : Nat → V) :
    ∀ (L : Nat) (x y : Nat → V), (∀ k, k < L → x (k + 1) = M (x k) + f k) →
      (∀ k, k < L → y (k + 1) = M (y k) + f k) → N.n (x 0 - y 0) ≤ q ^ L * (N.n (x L) + N.n (y L))
  | 0, x, y, _, _ => by rw [Semiring.pow_zero]; have := N.sub_le (x 0) (y 0); grind
  | L + 1, x, y, hx, hy => by
    have key : ∀ k, k ≤ L + 1 → N.n (x 0 - y 0) ≤ q ^ k * N.n (x k - y k) := by
      intro k
      induction k with
      | zero => intro _; rw [Semiring.pow_zero]; grind
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hexp (x k - y k)
        have e : M (x k - y k) = x (k + 1) - y (k + 1) := by
          rw [hsub, hx k (by omega), hy k (by omega), g_add_sub_add]
        rw [e] at h2
        have h3 := mul_le_left h2 (pow_nn hq k)
        rw [Semiring.pow_succ]; grind
    have h1 := key (L + 1) (Nat.le_refl _)
    have h2 := mul_le_left (N.sub_le (x (L + 1)) (y (L + 1))) (pow_nn hq (L + 1))
    grind

theorem GNorm.sub_comm (x y : V) : N.n (x - y) = N.n (y - x) := by
  rw [← N.neg (x - y), g_neg_sub]

theorem traj_of_rec {M : V → V} {f x : Nat → V} {L : Nat} (hx : ∀ k, k < L → x (k + 1) = M (x k) + f k) :
    ∀ k, k ≤ L → x k = traj M f (x 0) k
  | 0, _ => rfl
  | k + 1, hk => by rw [hx k (by omega), traj_of_rec hx k (by omega)]; rfl

theorem traj_diff {M : V → V} {m : K} (hm0 : 0 ≤ m) (hsub : ∀ x y, M (x - y) = M x - M y)
    (hm : ∀ x, N.n (M x) ≤ m * N.n x) (f : Nat → V) (a b : V) :
    ∀ k, N.n (traj M f a k - traj M f b k) ≤ m ^ k * N.n (a - b)
  | 0 => by simp only [traj, Semiring.pow_zero]; grind
  | k + 1 => by
    have h1 := mul_le_left (traj_diff hm0 hsub hm f a b k) hm0
    have h2 := hm (traj M f a k - traj M f b k)
    simp only [traj, g_add_sub_add, ← hsub, Semiring.pow_succ]; grind

theorem select_aux {n p t T P B : K} (h1 : n ≤ p * (0 + t)) (h2 : p * t ≤ p * (1 * B * T))
    (h3 : p * T = P) : n ≤ B * P := by subst h3; grind

theorem select_aux2 {n p d T P B : K} (h1 : n ≤ p * d) (h2 : p * d ≤ p * (2 * B * T))
    (h3 : p * T = P) : ¬ 2 * B * P < n := by subst h3; grind

/-- **Infinite-horizon Lyapunov-Perron selection** (the unstable half of Proposition 4.3).
`small` is the Archimedean fact `D (qΘ)^L → 0`, and `complete` is completeness for geometric
Cauchy sequences; both hold for a finite-dimensional real unstable space when `q Θ < 1`.
There is a datum `w` whose whole forced unstable orbit decays like `Θ^k`, and it is unique. -/
theorem unstable_selection {M Mi : V → V} {q Θ B C m : K} (hq : 0 ≤ q) (hΘ : 0 ≤ Θ) (hm0 : 0 ≤ m)
    (hsub : ∀ x y, M (x - y) = M x - M y) (hMi : ∀ x, M (Mi x) = x) (hiM : ∀ x, Mi (M x) = x)
    (hn : ∀ x, N.n (Mi x) ≤ q * N.n x) (hm : ∀ x, N.n (M x) ≤ m * N.n x)
    (hB0 : 0 ≤ B) (hB : q * (Θ * B + C) ≤ B)
    (small : ∀ D e : K, 0 < e → ∃ L0 : Nat, ∀ L : Nat, L0 ≤ L → D * (q * Θ) ^ L < e)
    (complete : ∀ (z : Nat → V) (D : K), (∀ i j, i ≤ j → N.n (z i - z j) ≤ D * (q * Θ) ^ i) →
      ∃ w, ∀ i, N.n (z i - w) ≤ D * (q * Θ) ^ i)
    (f : Nat → V) (hf : ∀ k, N.n (f k) ≤ C * Θ ^ k) :
    ∃ w, (∀ k, N.n (traj M f w k) ≤ B * Θ ^ k) ∧
      ∀ w', (∀ k, N.n (traj M f w' k) ≤ B * Θ ^ k) → N.n (w - w') = 0 := by
  have hexp : ∀ x, N.n x ≤ q * N.n (M x) := fun x => by have := hn (M x); rwa [hiM] at this
  have hor := fun L => unstable_horizon N hq hΘ hMi hn hB0 hB L f 1 (by grind)
    (fun k => by have := hf k; grind)
  let x := fun L => Classical.choose (hor L)
  have hx0 : ∀ L, x L L = 0 := fun L => (Classical.choose_spec (hor L)).1
  have hxr : ∀ L k, k < L → x L (k + 1) = M (x L k) + f k := fun L => (Classical.choose_spec (hor L)).2.1
  have hxb : ∀ L k, k ≤ L → N.n (x L k) ≤ 1 * B * Θ ^ k := fun L => (Classical.choose_spec (hor L)).2.2
  obtain ⟨w, hw⟩ := complete (fun L => x L 0) B (by
    intro i j hij
    have h1 := correction_rigid N hq hsub hexp f i (x i) (x j) (hxr i)
      (fun k hk => hxr j k (by omega))
    rw [hx0, N.zero] at h1
    have h2 := mul_le_left (hxb j i hij) (pow_nn hq i)
    have h3 := mul_pow' q Θ i
    exact select_aux h1 h2 h3)
  have hwb : ∀ k, N.n (traj M f w k) ≤ B * Θ ^ k := fun k => by
    by_cases c : N.n (traj M f w k) ≤ B * Θ ^ k
    · exact c
    · obtain ⟨L0, hL⟩ := small (m ^ k * B) (N.n (traj M f w k) - B * Θ ^ k) (by grind)
      have h1 := hL (L0 + k) (by omega)
      have h2 := traj_diff N hm0 hsub hm f w (x (L0 + k) 0) k
      have h3 := hxb (L0 + k) k (by omega)
      rw [traj_of_rec (hxr (L0 + k)) k (by omega)] at h3
      have h4 := N.tri (traj M f w k - traj M f (x (L0 + k) 0) k) (traj M f (x (L0 + k) 0) k)
      rw [g_sub_add] at h4
      have h5 := hw (L0 + k)
      rw [N.sub_comm] at h5
      have h6 := mul_le_left h5 (pow_nn hm0 k)
      grind
  refine ⟨w, hwb, fun w' hw' => ?_⟩
  by_cases c : N.n (w - w') ≤ 0
  · have := N.nonneg (w - w'); grind
  · -- compare the two orbits at a late time
    obtain ⟨L0, hL⟩ := small (2 * B) (N.n (w - w')) (by grind)
    have h1 := hL L0 (Nat.le_refl _)
    have hkey : ∀ L, N.n (w - w') ≤ q ^ L * N.n (traj M f w L - traj M f w' L) := by
      intro L
      induction L with
      | zero => simp only [traj, Semiring.pow_zero]; grind
      | succ L ih =>
        have h2 := mul_le_left (hexp (traj M f w L - traj M f w' L)) (pow_nn hq L)
        simp only [traj, g_add_sub_add, ← hsub, Semiring.pow_succ]; grind
    have h3 := N.sub_le (traj M f w L0) (traj M f w' L0)
    have h4 := hwb L0
    have h5 := hw' L0
    have h6 := mul_le_left (show N.n (traj M f w L0 - traj M f w' L0) ≤ 2 * B * Θ ^ L0 by grind)
      (pow_nn hq L0)
    exact absurd h1 (select_aux2 (hkey L0) h6 (mul_pow' q Θ L0))

end Dynamics

/-- **Finite-codimension closure.** Stable component in `V`, unstable component in `U` (any rank).
For every stable datum and every horizon there is an unstable datum for which the whole orbit is
trapped in the envelope `B Θ^k`. This is the finite-horizon form of Proposition 4.3. -/
theorem dss_codim_closure {V : Type v} {U : Type v} [AddCommGroup V] [AddCommGroup U]
    (NV : GNorm K V) (NU : GNorm K U) {A : V → V} {M Mi : U → U} {a q Θ B C : K}
    (ha : 0 ≤ a) (hq : 0 ≤ q) (hΘ : 0 < Θ) (hB0 : 0 ≤ B)
    (hA : ∀ x, NV.n (A x) ≤ a * NV.n x) (hMi : ∀ x, M (Mi x) = x)
    (hn : ∀ x, NU.n (Mi x) ≤ q * NU.n x)
    (hs : a * B + C ≤ Θ * B) (hu : q * (Θ * B + C) ≤ B)
    {f : Nat → V} {g : Nat → U} (hf : ∀ k, NV.n (f k) ≤ C * Θ ^ k) (hg : ∀ k, NU.n (g k) ≤ C * Θ ^ k)
    (v0 : V) (hv : NV.n v0 ≤ B) (L : Nat) :
    ∃ z : Nat → U, z L = 0 ∧ (∀ k, k < L → z (k + 1) = M (z k) + g k) ∧
      ∀ k, k ≤ L → NV.n (traj A f v0 k) ≤ B * Θ ^ k ∧ NU.n (z k) ≤ B * Θ ^ k := by
  obtain ⟨z, h1, h2, h3⟩ := unstable_horizon NU hq (show 0 ≤ Θ by grind) hMi hn hB0 hu L g 1
    (by grind) (fun k => by have := hg k; grind)
  refine ⟨z, h1, h2, fun k hk => ⟨stable_bound NV ha (by grind) hA hf hv hs k, ?_⟩⟩
  have := h3 k hk; grind

/-- The constants exist precisely because of the spectral gap `a < Θ` and `q Θ < 1`. -/
theorem closure_constants {a q Θ C x : K} (ha : a < Θ) (hq0 : 0 ≤ q) (hq : q * Θ < 1) (hC : 0 ≤ C)
    (hx : 0 ≤ x) : ∃ B, 0 ≤ B ∧ x ≤ B ∧ a * B + C ≤ Θ * B ∧ q * (Θ * B + C) ≤ B := by
  have e1 : C / (Θ - a) * (Θ - a) = C := by grind
  have e2 : q * C / (1 - q * Θ) * (1 - q * Θ) = q * C := by grind
  have n1 : 0 ≤ C / (Θ - a) := by
    have := sign_of_mul (show (0 : K) < Θ - a by grind) e1; grind
  have n2 : 0 ≤ q * C / (1 - q * Θ) := by
    have := sign_of_mul (show (0 : K) < 1 - q * Θ by grind) e2
    have := mul_nn hq0 hC; grind
  refine ⟨x + C / (Θ - a) + q * C / (1 - q * Θ), by grind, by grind, ?_, ?_⟩
  · have := mul_nn (show (0 : K) ≤ x + q * C / (1 - q * Θ) by grind) (show (0 : K) ≤ Θ - a by grind)
    grind
  · have := mul_nn (show (0 : K) ≤ x + C / (Θ - a) by grind) (show (0 : K) ≤ 1 - q * Θ by grind)
    grind

/-- Without correction a mode of multiplier `μ ≥ 1` never decays. -/
theorem uncorrected_mode_persists {μ x : K} (hμ : 1 ≤ μ) (hx : 0 ≤ x) (k : Nat) : x ≤ μ ^ k * x := by
  have := mul_le_left (one_le_pow' hμ k) hx
  grind

/-! ### Nonlinear trapping -/

/-- Lemma 4.8: with `8 C CR² e ≤ 1` the ball of radius `2 CR e` is invariant and the Lipschitz
constant `2 C CR δ` is at most one half. -/
theorem quadratic_trap {CR C e w : K} (hR : 0 ≤ CR) (hC : 0 ≤ C) (he : 0 ≤ e)
    (h : 8 * C * (CR * CR) * e ≤ 1) (hw0 : 0 ≤ w) (hw : w ≤ 2 * CR * e) :
    CR * (e + C * (w * w)) ≤ 2 * CR * e ∧ 2 * (2 * C * CR * (2 * CR * e)) ≤ 1 := by
  have h1 := mul_le_left (mul_self_le hw0 hw) (mul_nn hR hC)
  have h2 := mul_le_left h (mul_nn hR he)
  grind

/-- The whole contraction range: `4 C CR² e < 1` already gives an invariant ball and a Lipschitz
constant below one. -/
theorem quadratic_trap_full {CR C e w : K} (hR : 0 ≤ CR) (hC : 0 ≤ C) (he : 0 ≤ e)
    (h : 4 * C * (CR * CR) * e < 1) (hw0 : 0 ≤ w) (hw : w ≤ 2 * CR * e) :
    CR * (e + C * (w * w)) ≤ 2 * CR * e ∧ 2 * C * CR * (2 * CR * e) < 1 := by
  have h1 := mul_le_left (mul_self_le hw0 hw) (mul_nn hR hC)
  have h2 := mul_le_left (show 4 * C * (CR * CR) * e ≤ 1 by grind) (mul_nn hR he)
  grind

/-- That range is sharp: if `4 C CR² e > 1`, the scalar majorant
`y = CR (e + C y²)` has no solution at all. -/
theorem quadratic_trap_sharp {CR C e : K} (h : 1 < 4 * C * (CR * CR) * e) (y : K) :
    CR * (e + C * (y * y)) ≠ y := by
  intro hy
  have hs := OrderedRing.sq_nonneg (a := 2 * C * CR * y - 1)
  have e1 : (2 * C * CR * y - 1) ^ 2 =
      4 * C * CR * (CR * (e + C * (y * y)) - y) + 1 - 4 * C * (CR * CR) * e := by grind
  rw [e1, hy] at hs
  grind

section Picard
variable {V : Type v} [AddCommGroup V] (N : GNorm K V)

def picard (Φ : V → V) : Nat → V
  | 0 => 0
  | k + 1 => Φ (picard Φ k)

/-- Picard iterates stay in the ball and have increments at most `δ / 2^k`. -/
theorem picard_trapped {Φ : V → V} {δ : K} (hδ : 0 ≤ δ) (hself : ∀ x, N.n x ≤ δ → N.n (Φ x) ≤ δ)
    (hlip : ∀ x y, N.n x ≤ δ → N.n y ≤ δ → 2 * N.n (Φ x - Φ y) ≤ N.n (x - y)) :
    ∀ k, N.n (picard Φ k) ≤ δ ∧ (2 : K) ^ k * N.n (picard Φ (k + 1) - picard Φ k) ≤ δ
  | 0 => by
    have h0 : N.n (0 : V) ≤ δ := by rw [N.zero]; exact hδ
    refine ⟨h0, ?_⟩
    have e : Φ 0 - 0 = Φ 0 := g_sub_zero _
    simp only [picard, Semiring.pow_zero, e]
    have := hself 0 h0; grind
  | k + 1 => by
    obtain ⟨h1, h2⟩ := picard_trapped hδ hself hlip k
    have h3 := hself _ h1
    refine ⟨h3, ?_⟩
    have h4 := hlip _ _ h3 h1
    have h5 := mul_le_left h4 (show (0 : K) ≤ 2 ^ k by have := pow_pos' (show (0 : K) < 2 by grind) k; grind)
    simp only [picard, Semiring.pow_succ] at *; grind

end Picard

/-! ### Certificate inequalities of Section 7 and Appendix B -/

/-- (7.52): passing from the reference profile to the approximate one costs the factor `1 - θ`. -/
theorem reference_absorption {n c1 c0 cr F f p g sg : K} (hc1 : 0 ≤ c1) (hg : g ≤ cr * n)
    (hsg : sg ≤ c0 * g) (hc0 : 0 ≤ c0) (h : n ≤ c1 * (F + g) + (f + sg) + p) :
    (1 - (c1 + c0) * cr) * n ≤ c1 * F + f + p := by
  have h1 := mul_le_left hg hc1
  have h2 := mul_le_left hg hc0
  grind

/-- Lemma B.2: multiplier bound to a priori estimate. -/
theorem multiplier_absorption {P a Q : K} (ha : 0 ≤ a) (hQ : 0 ≤ Q) (h : P * P ≤ a * P + Q * Q) :
    P ≤ a + Q := by
  by_cases c : P ≤ a + Q
  · exact c
  · have h1 := OrderedRing.mul_pos (show (0 : K) < P - a - Q by grind) (show (0 : K) < P by grind)
    have h2 := mul_nn hQ (show (0 : K) ≤ P - Q by grind)
    grind

/-- First half of (7.59): size of the perturbation, from (7.24), (7.21), (7.25). -/
theorem certificate_size {n θ ε cL cw M : K} (hθ : θ < 1) (hε : 0 ≤ ε) (hM : 2 * cL * cw * M ≤ 1)
    (h : (1 - θ) * n ≤ (1 - θ) * ε + 2 * ((1 - θ) * cL) * cw * ε * M) : n ≤ 2 * ε := by
  have h1 := mul_le_left hM hε
  by_cases c : n ≤ 2 * ε
  · exact c
  · have h2 := OrderedRing.mul_pos (show (0 : K) < n - 2 * ε by grind) (show (0 : K) < 1 - θ by grind)
    have h3 := mul_le_left h1 (show (0 : K) ≤ 1 - θ by grind)
    grind

/-- Second half of (7.59): (7.55) with the size bounds is the left side of (7.27).
`iw = 1/w_*`, `s = 2 S/m`, `b = b_*/ω`. -/
theorem certificate_sup {E n F bt iw s c3 b ε M δ cw : K} (hiw : 0 ≤ iw) (hs : 0 ≤ s) (hc3 : 0 ≤ c3)
    (hb : 0 ≤ b) (hn0 : 0 ≤ n) (hn : n ≤ 2 * ε) (hF0 : 0 ≤ F)
    (hF : F ≤ δ + 2 * cw * ε * M) (hbt0 : 0 ≤ bt) (hbt : bt ≤ 2 * ε)
    (hE : E ≤ (iw + s * c3) * (n * n) + s * ((F + b * bt) * n))
    (h727 : 4 * (ε * ε) * (iw + s * c3) + 2 * s * ε * (δ + 2 * cw * ε * M + 2 * b * ε) ≤ M * M) :
    E ≤ M * M := by
  have h1 := mul_le_left (mul_self_le hn0 hn) (show 0 ≤ iw + s * c3 by have := mul_nn hs hc3; grind)
  have h2 := mul_le_left hbt hb
  have h3 := mul_le_left hn (show 0 ≤ F + b * bt by have := mul_nn hb hbt0; grind)
  have h4 := mul_le_left (show F + b * bt ≤ δ + 2 * cw * ε * M + 2 * b * ε by grind)
    (show 0 ≤ 2 * ε by grind)
  have h5 := mul_le_left (show (F + b * bt) * n ≤ 2 * ε * (δ + 2 * cw * ε * M + 2 * b * ε) by grind) hs
  grind

/-- The numerical consequences of (B.22) stated after Proposition B.14: `M < 0.01695` and
`ε < 0.0075`. `p` stands for `4π`, `r0` for `sqrt w_*` with `w_* = 39/50`. -/
theorem appendixB_constants {p r0 cw c1 c0 cL M ε : K} (hp : p < 125664 / 10000) (hp0 : 0 < p)
    (hr : 0 < r0) (hr2 : r0 * r0 = 39 / 50) (hcw0 : 0 < cw) (hcw : cw * cw * (p * r0) = 1)
    (hc1 : 50 / 3 ≤ c1) (hc0 : 0 ≤ c0) (hc02 : 50 / 3 * 400 * (1 + 1 / 262144) ≤ c0 * c0)
    (hcL : c1 + c0 ≤ cL) (hM0 : 0 < M) (hM : 2 * cL * cw * M < 1)
    (hε : 4 * (ε * ε) ≤ 39 / 50 * (M * M)) : M < 1695 / 100000 ∧ ε < 75 / 10000 := by
  have a1 : 8164 / 100 < c0 := lt_of_mul_self hc0 (by grind)
  have a2 : r0 < 8832 / 10000 := lt_of_mul_self (by grind) (by grind)
  have a3 : p * r0 < 11099 / 1000 := by
    have h1 := mul_lt_left a2 hp0
    grind
  have a4 : 3001 / 10000 < cw := by
    by_cases c : 3001 / 10000 < cw
    · exact c
    · have h1 := mul_self_le (show 0 ≤ cw by grind) (show cw ≤ 3001 / 10000 by grind)
      have h2 := mul_le_left h1 (show 0 ≤ p * r0 by have := OrderedRing.mul_pos hp0 hr; grind)
      grind
  have a5 : (590 : K) / 10 < 2 * cL * cw := by
    have h1 := mul_lt_left a4 (show 0 < cL by grind)
    grind
  have a6 : M < 1695 / 100000 := by
    have := mul_lt_left a5 hM0
    grind
  refine ⟨a6, lt_of_mul_self (by grind) ?_⟩
  have := mul_self_le (show 0 ≤ M by grind) (show M ≤ 1695 / 100000 by grind)
  grind

/-! ### Free unknowns and the count of negative squares -/

/-- One negative square against one free unknown: the form is nonnegative after the best choice
of the free unknown iff its Schur complement is. -/
theorem schur_free_unknown {a b c : K} (hc : 0 < c) :
    (∀ x, ∃ z, 0 ≤ a * x ^ 2 + 2 * b * x * z - c * z ^ 2) ↔ 0 ≤ a * c + b ^ 2 := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h 1
    have h1 := mul_nn (show 0 ≤ c by grind) hz
    have h2 := OrderedRing.sq_nonneg (a := c * z - b)
    grind
  · intro h x
    refine ⟨b * x / c, ?_⟩
    have h1 := mul_nn h (OrderedRing.sq_nonneg (a := x))
    have e : (a * x ^ 2 + 2 * b * x * (b * x / c) - c * (b * x / c) ^ 2) * c = (a * c + b ^ 2) * x ^ 2 := by
      grind
    have := sign_of_mul hc e
    grind

/-- Abstract form of Proposition B.8. `F` = free vectors, `Y` = vectors orthogonal to the negative
columns. If every vector can be moved into `Y` by a free vector, positivity on `Y` and an upper
bound valid for every free choice give positivity of the bound. -/
theorem free_unknown_closure {V : Type v} [AddCommGroup V] {F Y : V → Prop} {Q R : V → K}
    (span : ∀ x, ∃ f, F f ∧ Y (x + f)) (pos : ∀ y, Y y → 0 ≤ Q y)
    (ub : ∀ x f, F f → Q (x + f) ≤ R x) (x : V) : 0 ≤ R x := by
  obtain ⟨f, hf, hy⟩ := span x
  have h1 := pos _ hy
  have h2 := ub x f hf
  grind

/-- Transversality used for the count: nonpositive on `F`, positive on `Y` off zero. -/
theorem free_transversal {V : Type v} [AddCommGroup V] {F Y : V → Prop} {Q : V → K}
    (hF : ∀ f, F f → Q f ≤ 0) (hY : ∀ y, Y y → y ≠ 0 → 0 < Q y) (x : V) (h1 : F x) (h2 : Y x) :
    x = 0 := by
  by_cases c : x = 0
  · exact c
  · have := hF x h1; have := hY x h2 c; grind

/-! ### The parameter step: a fixed point of the clamped Newton map has zero force -/

open Classical in
noncomputable def clamp (ρ x : K) : K := if x < -ρ then -ρ else if ρ < x then ρ else x

/-- (7.29)-(7.30), box coordinates. The existence of the fixed point is Schauder-Tychonoff in the
paper and a box fixed-point theorem in the repository; it is a hypothesis here. -/
theorem clamped_newton_kills_force {ι : Type v} {α g d ρ : ι → K} (hd : ∀ j, 0 < d j)
    (hfix : ∀ j, α j = clamp (ρ j) (α j - g j / d j))
    (hin : ∀ j, -(d j * ρ j) ≤ g j - d j * α j ∧ g j - d j * α j ≤ d j * ρ j) : ∀ j, g j = 0 := by
  intro j
  have hdj := hd j
  have e : (α j - g j / d j) * d j = d j * α j - g j := by grind
  have h := hin j
  have u : α j - g j / d j ≤ ρ j := by
    by_cases c : α j - g j / d j ≤ ρ j
    · exact c
    · have := OrderedRing.mul_pos (show 0 < α j - g j / d j - ρ j by grind) hdj; grind
  have l : -ρ j ≤ α j - g j / d j := by
    by_cases c : -ρ j ≤ α j - g j / d j
    · exact c
    · have := OrderedRing.mul_pos (show 0 < -ρ j - (α j - g j / d j) by grind) hdj; grind
  have hf := hfix j
  unfold clamp at hf
  rw [ite_eq_right (by grind), ite_eq_right (by grind)] at hf
  have : g j / d j = 0 := by grind
  have : g j / d j * d j = g j := by grind
  grind

/-! ## Part C. Transfer criterion -/

/-- Scaling data of `∂_t u + B(u,u) + (-Δ)^(diss/2) u = 0` in dimension `dim`, where `B` loses
`loss` derivatives. `extras` lists the exponents of further quantities that are controlled from
above by their initial value, normalised so that the quantity of `u_μ` is `μ^e` times that of `u`. -/
structure Family (K : Type u) where
  dim : K
  diss : K
  loss : K
  extras : List K

namespace Family

/-- Amplitude exponent of the scaling. -/
def amp (F : Family K) : K := F.diss - F.loss
/-- Exponent of `‖u‖_{L²}²`. -/
def energy (F : Family K) : K := 2 * F.amp - F.dim

/-- Necessary scaling conditions for the semilinear DSS engine: the dissipation beats the
derivative loss, and no coercive controlled quantity is critical or subcritical. -/
def EngineOpen (F : Family K) : Prop :=
  F.loss < F.diss ∧ F.energy < 0 ∧ ∀ e, e ∈ F.extras → e < 0

end Family

open Family

/-- Fractional Navier-Stokes in dimension `d`. MHD with equal dissipations has the same data: its
total energy has the same exponent, and its helicities are not coercive. -/
def nsFamily (d α : K) : Family K := ⟨d, 2 * α, 1, []⟩
/-- Viscous 3D Boussinesq with nonzero temperature: `‖θ‖_∞` is nonincreasing, exponent `4α - 1`. -/
def boussinesqFamily (α : K) : Family K := ⟨3, 2 * α, 1, [4 * α - 1]⟩
/-- SQG with dissipation order `γ`: `‖θ‖_∞` is nonincreasing, exponent `γ - 1`. -/
def sqgFamily (γ : K) : Family K := ⟨2, γ, 1, [γ - 1]⟩
/-- 2D Navier-Stokes: `‖ω‖_∞` is nonincreasing, exponent `2α`. -/
def ns2dFamily (α : K) : Family K := ⟨2, 2 * α, 1, [2 * α]⟩
/-- Inviscid 3D Euler: no dissipation. -/
def eulerFamily : Family K := ⟨3, 0, 1, []⟩

theorem ns_window (d α : K) :
    (nsFamily d α).EngineOpen ↔ 1 / 2 < α ∧ α < (d + 2) / 4 := by
  simp only [EngineOpen, nsFamily, energy, amp, List.not_mem_nil]
  grind

theorem ns3_window (α : K) : (nsFamily 3 α).EngineOpen ↔ 1 / 2 < α ∧ α < 5 / 4 := by
  rw [ns_window]; grind

/-- The family exponent and the Part A coefficient are the same number. -/
theorem energy_eq_damp {α : K} (h : 0 < α) : (nsFamily 3 α).energy = damp 0 α * (4 * α) := by
  rw [damp_mul h]; simp only [nsFamily, energy, amp]; grind

theorem ns3_examples :
    (nsFamily (3 : K) 1).EngineOpen ∧ (nsFamily (3 : K) (501 / 500)).EngineOpen ∧
      (nsFamily (3 : K) (9 / 10)).EngineOpen ∧ ¬ (nsFamily (3 : K) (5 / 4)).EngineOpen ∧
      ¬ (nsFamily (3 : K) (1 / 2)).EngineOpen := by
  simp only [ns3_window]; grind

/-- A nonzero temperature profile is excluded for every `α > 1/2`. -/
theorem boussinesq_temperature_closed (α : K) : ¬ (boussinesqFamily α).EngineOpen := by
  simp only [EngineOpen, boussinesqFamily, energy, amp, List.mem_singleton]
  rintro ⟨h1, -, h3⟩
  have := h3 _ rfl
  grind

/-- SQG: the semilinear range `γ > 1` and the supercritical range `γ < 1` are disjoint. -/
theorem sqg_closed (γ : K) : ¬ (sqgFamily γ).EngineOpen := by
  simp only [EngineOpen, sqgFamily, energy, amp, List.mem_singleton]
  rintro ⟨h1, -, h3⟩
  have := h3 _ rfl
  grind

theorem ns2d_closed (α : K) : ¬ (ns2dFamily α).EngineOpen := by
  simp only [EngineOpen, ns2dFamily, energy, amp, List.mem_singleton]
  rintro ⟨h1, -, h3⟩
  have := h3 _ rfl
  grind

/-- Euler fails only the smoothing test; its energy is supercritical for this normalisation. -/
theorem euler_closed : ¬ (eulerFamily : Family K).EngineOpen ∧ (eulerFamily : Family K).energy < 0 := by
  simp only [EngineOpen, eulerFamily, energy, amp]; grind

/-- A linear lower-order term of order `j` has relative weight `λ^((diss - j)/diss)` per period.
Its exponent is positive iff `j < diss`; the Coriolis term has `j = 0`. -/
theorem lower_order_fades {m j : K} (hm : 0 < m) : 0 < (m - j) / m ↔ j < m := by
  have := sign_of_mul hm (show (m - j) / m * m = m - j by grind)
  grind

end Generic

/-! ## Instances at the rationals: the hypotheses are satisfiable -/

theorem rep_rat (D : Rat) : ∀ n : Nat, rep D n = (n : Rat) * D
  | 0 => by simp only [rep]; grind
  | n + 1 => by simp only [rep, rep_rat D n]; grind

theorem rat_arch (x D : Rat) (hD : 0 < D) : ∃ n, x < rep D n := by
  refine ⟨((x / D).ceil + 1).toNat, ?_⟩
  rw [rep_rat]
  have h1 : x / D ≤ ((x / D).ceil : Rat) := Rat.le_ceil
  have h2 : (x / D).ceil + 1 ≤ (((x / D).ceil + 1).toNat : Int) := Int.self_le_toNat _
  have h3 : (((x / D).ceil + 1 : Int) : Rat) ≤ ((((x / D).ceil + 1).toNat : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr h2
  have h4 : x / D < ((((x / D).ceil + 1).toNat : Nat) : Rat) := by grind
  have h5 := mul_lt_left h4 hD
  have h6 : D * (x / D) = x := by grind
  grind

/-- The absolute value as a `GNorm`. -/
def absNorm : GNorm Rat Rat where
  n x := if 0 ≤ x then x else -x
  nonneg x := by grind
  zero := by grind
  tri x y := by grind
  neg x := by grind

/-- All hypotheses of the closure theorem hold for a stable factor `1/2` and an unstable
multiplier `2`, with decay `Θ = 3/4` and `B = 4 C`. -/
theorem closure_instance {f g : Nat → Rat} (hf : ∀ k, absNorm.n (f k) ≤ 1 * (3 / 4) ^ k)
    (hg : ∀ k, absNorm.n (g k) ≤ 1 * (3 / 4) ^ k) (L : Nat) :
    ∃ z : Nat → Rat, z L = 0 ∧ (∀ k, k < L → z (k + 1) = 2 * z k + g k) ∧
      ∀ k, k ≤ L → absNorm.n (traj (fun x => x / 2) f 1 k) ≤ 4 * (3 / 4) ^ k ∧
        absNorm.n (z k) ≤ 4 * (3 / 4) ^ k :=
  dss_codim_closure absNorm absNorm (A := fun x => x / 2) (M := fun x => 2 * x) (Mi := fun x => x / 2)
    (a := 1 / 2) (q := 1 / 2) (by grind) (by grind) (by grind) (by grind)
    (fun x => by simp only [absNorm]; grind) (fun x => by grind)
    (fun x => by simp only [absNorm]; grind) (by grind) (by grind) hf hg 1
    (by simp only [absNorm]; grind) L

/-- The threshold of `quadratic_trap` is attained: `CR = C = 1`, `e = 1/8`. -/
theorem trap_instance : (1 : Rat) * (1 / 8 + 1 * (1 / 4 * (1 / 4))) ≤ 2 * 1 * (1 / 8) :=
  (quadratic_trap (by grind) (by grind) (by grind) (by grind) (w := 1 / 4) (by grind) (by grind)).1

/-- `α = 1`, `λ = 1/4`: the ratio is `1/2`, and the total dissipation stays below `2 D`. -/
theorem ledger_at_one (k : Nat) : ledger (1 / 2 : Rat) 1 k ≤ 2 := by
  have := ledger_bounded (r := (1 / 2 : Rat)) (D := 1) (by grind) (by grind) (by grind) k
  grind

/-- `α = 5/4`: the ratio is one, and no budget suffices. -/
theorem ledger_at_wall : ¬ ∃ E : Rat, ∀ k, ledger (1 : Rat) 1 k ≤ E := by
  have h := energy_wall (K := Rat) rat_arch (r := 1) (l := 1 / 4) (D := 1) (m := 5) (n := 4)
    (by omega) (by grind) (by grind) (by grind) (by grind) (by grind)
  rw [h]; omega

end DSSEngine
