-- SPDX-License-Identifier: Apache-2.0
-- W1b: Bruhat-Tits W^{1,r} tree equilibrium, exact rational resistance formula
-- R_{p,r}^{(L)} = (1 - p^{-L r*}) / (1 - p^{-r*}), and p-adic critical wall theorem.
-- Pure Init Lean 4.36.0 (0 Mathlib, 0 Classical.choice, 0 sorry).

namespace WallBreakerA

-- ==========================================================================
-- Part 1: Bruhat-Tits Geometric Resistance Numerator & Exact Sum Identity
-- ==========================================================================

/-- Cleared-denominator numerator of `R_{p,r}^{(L)} = sum_{k=0}^{L-1} p^{-k * r*}`,
    defined as `btGeomNum p rs L = sum_{j=0}^{L-1} p^{j * rs}`, so that
    `R_{p,r}^{(L)} = btGeomNum p rs L / p^{(L-1) * rs}`. -/
def btGeomNum (p rs : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => btGeomNum p rs L + p ^ (L * rs)

/-- Helper: `1 ≤ p^k` whenever `1 ≤ p`. -/
theorem one_le_pow_of_pos (p k : Nat) (hp : 1 ≤ p) : 1 ≤ p ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    rw [Nat.pow_succ]
    have hmul : 1 * 1 ≤ p ^ m * p := Nat.mul_le_mul ih hp
    omega

/-- Helper: `p ^ k < p ^ m` whenever `2 ≤ p` and `k < m`. -/
theorem pow_lt_pow_of_lt (p k m : Nat) (hp : 2 ≤ p) (hkm : k < m) : p ^ k < p ^ m := by
  induction m with
  | zero => omega
  | succ j ih =>
    have hpos : 1 ≤ p ^ j := one_le_pow_of_pos p j (by omega)
    have hstep : p ^ j < p ^ (j + 1) := by
      rw [Nat.pow_succ]
      have h2 : p ^ j * 2 ≤ p ^ j * p := Nat.mul_le_mul_left (p ^ j) hp
      omega
    have hcases : k < j ∨ k = j := by omega
    cases hcases with
    | inl hlt => exact Nat.lt_trans (ih hlt) hstep
    | inr heq =>
      rw [heq]
      exact hstep

/-- Exact geometric-series identity over `Nat`:
    `(p^rs - 1) * btGeomNum p rs L = p^(L * rs) - 1` for all `p ≥ 1`, `rs ≥ 0`, `L ≥ 0`. -/
theorem w1b_bt_geom_identity (p rs L : Nat) (hp : 1 ≤ p) :
    (p ^ rs - 1) * btGeomNum p rs L = p ^ (L * rs) - 1 := by
  induction L with
  | zero =>
    unfold btGeomNum
    rw [Nat.mul_zero, Nat.zero_mul, Nat.pow_zero]
  | succ m ih =>
    unfold btGeomNum
    rw [Nat.mul_add, ih]
    have h1 : 1 ≤ p ^ rs := one_le_pow_of_pos p rs hp
    have h2 : 1 ≤ p ^ (m * rs) := one_le_pow_of_pos p (m * rs) hp
    have hsub : (p ^ rs - 1) * p ^ (m * rs) = p ^ rs * p ^ (m * rs) - p ^ (m * rs) := by
      rw [Nat.sub_mul, Nat.one_mul]
    have hexp : p ^ rs * p ^ (m * rs) = p ^ ((m + 1) * rs) := by
      rw [← Nat.pow_add]
      have hidx : rs + m * rs = (m + 1) * rs := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hidx]
    have hle : p ^ (m * rs) ≤ p ^ ((m + 1) * rs) := by
      rw [← hexp]
      have hm : 1 * p ^ (m * rs) ≤ p ^ rs * p ^ (m * rs) := Nat.mul_le_mul_right _ h1
      omega
    rw [hsub, hexp]
    omega

/-- Strict positivity of `btGeomNum p rs L` for `p ≥ 1` and `L ≥ 1`. -/
theorem w1b_bt_geom_pos (p rs L : Nat) (hp : 1 ≤ p) (hL : 1 ≤ L) :
    0 < btGeomNum p rs L := by
  cases L with
  | zero => omega
  | succ m =>
    unfold btGeomNum
    have h1 : 1 ≤ p ^ (m * rs) := one_le_pow_of_pos p (m * rs) hp
    omega

-- ==========================================================================
-- Part 2: Exact Kirchhoff Equilibrium & Uniqueness on L-Level p-ary Tree
-- ==========================================================================

/-- Scaled equilibrium potential numerator at level `k ∈ {0, ..., L}`
    (common denominator `D = btGeomNum p rs L`): `u_k = btPotentialNum p rs L k / D`. -/
def btPotentialNum (p rs L k : Nat) : Nat :=
  btGeomNum p rs (L - k)

/-- Boundary conditions for `p ≥ 1, L ≥ 1`: common denominator `D = btGeomNum p rs L ≥ 1`
    is strictly positive, `u_0 = D / D = 1` (`btPotentialNum = D`), and `u_L = 0 / D = 0`. -/
theorem w1b_bt_boundary_conditions (p rs L : Nat) (hp : 1 ≤ p) (hL : 1 ≤ L) :
    1 ≤ btGeomNum p rs L ∧
    btPotentialNum p rs L 0 = btGeomNum p rs L ∧
    btPotentialNum p rs L L = 0 := by
  refine ⟨w1b_bt_geom_pos p rs L hp hL, ?_, ?_⟩
  · unfold btPotentialNum
    rw [Nat.sub_zero]
  · unfold btPotentialNum
    rw [Nat.sub_self]
    rfl

/-- Exact level-`k` potential drop `uNum(k) - uNum(k+1) = p^((L - 1 - k) * rs)` for `k < L`. -/
theorem w1b_bt_level_drop (p rs L k : Nat) (hk : k < L) :
    btPotentialNum p rs L (k + 1) ≤ btPotentialNum p rs L k ∧
    btPotentialNum p rs L k - btPotentialNum p rs L (k + 1) = p ^ ((L - 1 - k) * rs) := by
  unfold btPotentialNum
  have hstep : L - k = (L - (k + 1)) + 1 := by omega
  have hidx : L - (k + 1) = L - 1 - k := by omega
  have hrec : btGeomNum p rs ((L - (k + 1)) + 1) =
      btGeomNum p rs (L - (k + 1)) + p ^ ((L - (k + 1)) * rs) := rfl
  rw [hstep, hrec, hidx]
  constructor
  · omega
  · omega

/-- Exact `q`-th power `W^{1,r}` Kirchhoff flux at EVERY level `k < L`:
    `a_k * (uNum(k) - uNum(k+1)) = p^((L - 1) * rs)` (constant across all layers!). -/
theorem w1b_bt_kirchhoff_flux_constant (p rs L k : Nat) (hk : k < L) :
    p ^ (k * rs) * (btPotentialNum p rs L k - btPotentialNum p rs L (k + 1)) =
      p ^ ((L - 1) * rs) := by
  have hdrop := (w1b_bt_level_drop p rs L k hk).2
  rw [hdrop, ← Nat.pow_add]
  have hsum : k * rs + (L - 1 - k) * rs = (L - 1) * rs := by
    rw [← Nat.add_mul]
    have hadd : k + (L - 1 - k) = L - 1 := by omega
    rw [hadd]
  rw [hsum]

/-- Exact interior Kirchhoff conservation at EVERY interior node `0 < k < L`:
    `a_{k-1} * (uNum(k-1) - uNum(k)) = a_k * (uNum(k) - uNum(k+1))`. -/
theorem w1b_bt_kirchhoff_interior_balance (p rs L k : Nat) (hk0 : 0 < k) (hkL : k < L) :
    p ^ ((k - 1) * rs) * (btPotentialNum p rs L (k - 1) - btPotentialNum p rs L k) =
      p ^ (k * rs) * (btPotentialNum p rs L k - btPotentialNum p rs L (k + 1)) := by
  have hprev : k - 1 + 1 = k := by omega
  have h1 := w1b_bt_kirchhoff_flux_constant p rs L (k - 1) (by omega)
  rw [hprev] at h1
  have h2 := w1b_bt_kirchhoff_flux_constant p rs L k hkL
  rw [h1, h2]

/-- Induction helper for uniqueness: any monotone profile `v` with `v L = 0` and constant
    scaled flux `F` satisfies `p^((L-1)*rs) * v(L - m) = F * btGeomNum p rs m`. -/
theorem w1b_bt_uniqueness_aux (p rs L F : Nat) (v : Nat → Nat)
    (hvL : v L = 0)
    (hmono : ∀ k, k < L → v (k + 1) ≤ v k)
    (hflux : ∀ k, k < L → p ^ (k * rs) * (v k - v (k + 1)) = F) :
    ∀ m, m ≤ L → p ^ ((L - 1) * rs) * v (L - m) = F * btGeomNum p rs m := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [Nat.sub_zero, hvL, Nat.mul_zero]
    unfold btGeomNum
    rw [Nat.mul_zero]
  | succ j ih =>
    intro hle
    have hlt : L - (j + 1) < L := by omega
    have hsucc : L - (j + 1) + 1 = L - j := by omega
    have hdiff_le : v (L - j) ≤ v (L - (j + 1)) := by
      have hm := hmono (L - (j + 1)) hlt
      rw [hsucc] at hm
      exact hm
    have hv_split : v (L - (j + 1)) = v (L - j) + (v (L - (j + 1)) - v (L - j)) := by omega
    have hfl : p ^ ((L - (j + 1)) * rs) * (v (L - (j + 1)) - v (L - j)) = F := by
      have hf := hflux (L - (j + 1)) hlt
      rw [hsucc] at hf
      exact hf
    have hexp : p ^ ((L - 1) * rs) = p ^ (j * rs) * p ^ ((L - (j + 1)) * rs) := by
      rw [← Nat.pow_add, ← Nat.add_mul]
      have hidx : j + (L - (j + 1)) = L - 1 := by omega
      rw [hidx]
    unfold btGeomNum
    rw [Nat.mul_add, ← ih (by omega)]
    rw [hv_split, Nat.mul_add]
    have hterm : p ^ ((L - 1) * rs) * (v (L - (j + 1)) - v (L - j)) = F * p ^ (j * rs) := by
      rw [hexp, Nat.mul_assoc, hfl, Nat.mul_comm]
    rw [hterm]

/-- Exact uniqueness of the Bruhat-Tits equilibrium potential and effective resistance:
    any boundary-matched Kirchhoff solution `(v, F)` with `v 0 = D = btGeomNum p rs L`, `v L = 0`
    must have `F = p^((L-1)*rs)` (hence `R_{p,r}^{(L)} = D / F = btGeomNum p rs L / p^((L-1)*rs)`)
    and `v k = btPotentialNum p rs L k` for all `k ≤ L`. -/
theorem w1b_bt_equilibrium_unique (p rs L F : Nat) (v : Nat → Nat)
    (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hv0 : v 0 = btGeomNum p rs L) (hvL : v L = 0)
    (hmono : ∀ k, k < L → v (k + 1) ≤ v k)
    (hflux : ∀ k, k < L → p ^ (k * rs) * (v k - v (k + 1)) = F) :
    F = p ^ ((L - 1) * rs) ∧ ∀ k, k ≤ L → v k = btPotentialNum p rs L k := by
  have hall := w1b_bt_uniqueness_aux p rs L F v hvL hmono hflux
  have htop := hall L (Nat.le_refl L)
  rw [Nat.sub_self, hv0] at htop
  have hDpos : 0 < btGeomNum p rs L := w1b_bt_geom_pos p rs L hp hL
  have hF : F = p ^ ((L - 1) * rs) := by
    have hmul : F * btGeomNum p rs L = p ^ ((L - 1) * rs) * btGeomNum p rs L := htop.symm
    exact Nat.eq_of_mul_eq_mul_right hDpos hmul
  constructor
  · exact hF
  · intro k hk
    have hstep := hall (L - k) (by omega)
    have hkk : L - (L - k) = k := by omega
    rw [hkk, hF] at hstep
    have hPpos : 0 < p ^ ((L - 1) * rs) := one_le_pow_of_pos p ((L - 1) * rs) hp
    exact Nat.eq_of_mul_eq_mul_left hPpos hstep

/-- Exact rational closed-form identity for `R_{p,r}^{(L)} = (1 - p^{-L*r*}) / (1 - p^{-r*})`
    specialized to integer Holder conjugates `r* ∈ {2, 3, 4}` (i.e. `r ∈ {2, 3/2, 4/3}`),
    plus strict uniform Euler-factor upper bound `R_{p,r}^{(L)} < (1 - p^{-r*})^{-1}`. -/
theorem w1b_bt_exact_rs234 (p L : Nat) (hp : 2 ≤ p) :
    ((p ^ 2 - 1) * btGeomNum p 2 L = p ^ (L * 2) - 1) ∧
    ((p ^ 3 - 1) * btGeomNum p 3 L = p ^ (L * 3) - 1) ∧
    ((p ^ 4 - 1) * btGeomNum p 4 L = p ^ (L * 4) - 1) ∧
    ((p ^ 2 - 1) * btGeomNum p 2 L < p ^ (L * 2)) ∧
    ((p ^ 3 - 1) * btGeomNum p 3 L < p ^ (L * 3)) ∧
    ((p ^ 4 - 1) * btGeomNum p 4 L < p ^ (L * 4)) := by
  have hp1 : 1 ≤ p := by omega
  have h2 := w1b_bt_geom_identity p 2 L hp1
  have h3 := w1b_bt_geom_identity p 3 L hp1
  have h4 := w1b_bt_geom_identity p 4 L hp1
  have hp2 : 1 ≤ p ^ (L * 2) := one_le_pow_of_pos p (L * 2) hp1
  have hp3 : 1 ≤ p ^ (L * 3) := one_le_pow_of_pos p (L * 3) hp1
  have hp4 : 1 ≤ p ^ (L * 4) := one_le_pow_of_pos p (L * 4) hp1
  refine ⟨h2, h3, h4, ?_, ?_, ?_⟩ <;> omega

-- ==========================================================================
-- Part 3: Exact p-Adic Critical Wall Theorem lambda_c(p, r) = p^{1/(r-1)}
-- ==========================================================================

/-- Subcritical condition `lambda < p^{1/(r-1)}`, encoded without irrational powers
    for rational `r - 1 = a / b > 0` and rational `lambda = u / v > 0`:
    `(u / v)^a < p^b  <=>  u^a < p^b * v^a`. -/
def isSubcritical (p a b u v : Nat) : Prop :=
  u ^ a < p ^ b * v ^ a

/-- Critical wall condition `lambda = p^{1/(r-1)}`: `u^a = p^b * v^a`. -/
def isCritical (p a b u v : Nat) : Prop :=
  u ^ a = p ^ b * v ^ a

/-- Supercritical condition `lambda > p^{1/(r-1)}`: `p^b * v^a < u^a`. -/
def isSupercritical (p a b u v : Nat) : Prop :=
  p ^ b * v ^ a < u ^ a

/-- Exact mutually exclusive trichotomy at the p-adic critical wall `lambda_c(p, r) = p^{1/(r-1)}`
    under valid domain parameters (`p ≥ 2`, `r - 1 = a/b > 0`, `lambda = u/v > 0`):
    both cleared sides `p^b * v^a` and `u^a` are strictly positive and satisfy exactly one regime. -/
theorem w1b_critical_wall_trichotomy (p a b u v : Nat)
    (hp : 2 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    1 ≤ p ^ b * v ^ a ∧ 1 ≤ u ^ a ∧
    ((isSubcritical p a b u v ∧ ¬isCritical p a b u v ∧ ¬isSupercritical p a b u v) ∨
     (¬isSubcritical p a b u v ∧ isCritical p a b u v ∧ ¬isSupercritical p a b u v) ∨
     (¬isSubcritical p a b u v ∧ ¬isCritical p a b u v ∧ isSupercritical p a b u v)) := by
  have hp_pos : 1 ≤ p ^ b := one_le_pow_of_pos p b (by omega)
  have hv_pos : 1 ≤ v ^ a := one_le_pow_of_pos v a hv
  have hu_pos : 1 ≤ u ^ a := one_le_pow_of_pos u a hu
  have hden_pos : 1 ≤ p ^ b * v ^ a := Nat.mul_le_mul hp_pos hv_pos
  have _ := ha
  have _ := hb
  refine ⟨hden_pos, hu_pos, ?_⟩
  unfold isSubcritical isCritical isSupercritical
  rcases Nat.lt_trichotomy (u ^ a) (p ^ b * v ^ a) with hlt | heq | hgt
  · exact Or.inl ⟨hlt, Nat.ne_of_lt hlt, Nat.not_lt.mpr (Nat.le_of_lt hlt)⟩
  · exact Or.inr (Or.inl ⟨by rw [heq]; exact Nat.lt_irrefl _, heq, by rw [heq]; exact Nat.lt_irrefl _⟩)
  · exact Or.inr (Or.inr ⟨Nat.not_lt.mpr (Nat.le_of_lt hgt), Nat.ne_of_gt hgt, hgt⟩)

/-- Bruhat-Tits metric (`lambda = 1/p`, i.e., `u = 1, v = p`) is STRICTLY subcritical
    for EVERY prime/branching `p ≥ 2` and EVERY rational exponent `r - 1 = a/b > 0`. -/
theorem w1b_bruhat_tits_always_subcritical (p a b : Nat) (hp : 2 ≤ p) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    isSubcritical p a b 1 p := by
  unfold isSubcritical
  rw [Nat.one_pow]
  have h1 : 2 ≤ p ^ b := by
    have hlt := pow_lt_pow_of_lt p 0 b hp hb
    rw [Nat.pow_zero] at hlt
    omega
  have h2 : 2 ≤ p ^ a := by
    have hlt := pow_lt_pow_of_lt p 0 a hp ha
    rw [Nat.pow_zero] at hlt
    omega
  have hmul : 2 * 2 ≤ p ^ b * p ^ a := Nat.mul_le_mul h1 h2
  omega

/-- Exact rational geometric resistance numerator for general `a = 1` (`r = 1 + 1/b`),
    where each level scales by `rho = u / (p^b * v)`:
    `R^{(L)} = treeSeriesNum (p^b * v) u L / (p^b * v)^(L - 1)`. -/
def treeSeriesNum (den num : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => den * treeSeriesNum den num L + num ^ L

/-- Subcritical finite-depth resistance identity & uniform upper bound (`1 ≤ u < D = p^b * v`):
    `(D - u) * treeSeriesNum D u L = D^L - u^L < D^L`, so `R^{(L)} < 1 / (1 - u/D)` for all `L`. -/
theorem w1b_subcritical_series_bound (D u L : Nat) (hu : 1 ≤ u) (hsub : u < D) :
    (D - u) * treeSeriesNum D u L = D ^ L - u ^ L ∧
    (D - u) * treeSeriesNum D u L < D ^ L := by
  have hmain : (D - u) * treeSeriesNum D u L = D ^ L - u ^ L := by
    induction L with
    | zero =>
      unfold treeSeriesNum
      rw [Nat.mul_zero, Nat.pow_zero, Nat.pow_zero]
    | succ m ih =>
      unfold treeSeriesNum
      rw [Nat.mul_add]
      have hcomm : (D - u) * (D * treeSeriesNum D u m) = D * ((D - u) * treeSeriesNum D u m) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (D - u) D, Nat.mul_assoc]
      rw [hcomm, ih]
      have hle_pow : u ^ m ≤ D ^ m := Nat.pow_le_pow_left (by omega) m
      have h1 : D * (D ^ m - u ^ m) = D * D ^ m - D * u ^ m := Nat.mul_sub_left_distrib D (D ^ m) (u ^ m)
      have h2 : (D - u) * u ^ m = D * u ^ m - u * u ^ m := Nat.sub_mul D u (u ^ m)
      have h3 : u * u ^ m ≤ D * u ^ m := Nat.mul_le_mul_right (u ^ m) (by omega)
      have h4 : D * u ^ m ≤ D * D ^ m := Nat.mul_le_mul_left D hle_pow
      rw [h1, h2]
      have hDs : D ^ (m + 1) = D * D ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hus : u ^ (m + 1) = u * u ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hDs, hus]
      omega
  have hupos : 1 ≤ u ^ L := one_le_pow_of_pos u L hu
  have hDpos : 1 ≤ D ^ L := one_le_pow_of_pos D L (by omega)
  have hle : u ^ L ≤ D ^ L := Nat.pow_le_pow_left (by omega) L
  constructor
  · exact hmain
  · rw [hmain]
    omega

/-- Critical wall exact linear divergence (`u = D = p^b * v`):
    `treeSeriesNum D D L = L * D^(L - 1)`, i.e. `R^{(L)} = L` for all `L ≥ 1`. -/
theorem w1b_critical_linear_divergence (D L : Nat) :
    L ≥ 1 → treeSeriesNum D D L = L * D ^ (L - 1) := by
  induction L with
  | zero =>
    intro h
    omega
  | succ m ih =>
    intro _
    cases m with
    | zero =>
      change D * 0 + D ^ 0 = 1 * D ^ 0
      rw [Nat.mul_zero, Nat.zero_add, Nat.one_mul]
    | succ k =>
      have hprev := ih (by omega)
      have hsub1 : k + 1 - 1 = k := by omega
      have hsub2 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hsub1] at hprev
      change D * treeSeriesNum D D (k + 1) + D ^ (k + 1) = (k + 1 + 1) * D ^ (k + 1 + 1 - 1)
      rw [hprev, hsub2]
      have hpow : D * D ^ k = D ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hstep : D * ((k + 1) * D ^ k) = (k + 1) * D ^ (k + 1) := by
        rw [Nat.mul_left_comm, hpow]
      rw [hstep, Nat.add_mul (k + 1) 1 (D ^ (k + 1)), Nat.one_mul]

/-- Subcritical strict sublinear bound (`u < D`, `L ≥ 2`):
    `treeSeriesNum D u L < L * D^(L - 1)`, i.e., `R^{(L)} < L` strictly below the critical wall. -/
theorem w1b_subcritical_lt_linear (D u L : Nat) (hsub : u < D) (hL : 2 ≤ L) :
    treeSeriesNum D u L < L * D ^ (L - 1) := by
  induction L with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        change D * (D * 0 + u ^ 0) + u ^ 1 < 2 * D ^ 1
        rw [Nat.mul_zero, Nat.pow_zero, Nat.zero_add, Nat.mul_one, Nat.pow_one, Nat.pow_one]
        omega
      | succ j =>
        have hprev : treeSeriesNum D u (j + 2) < (j + 2) * D ^ (j + 1) := ih (by omega)
        change D * treeSeriesNum D u (j + 2) + u ^ (j + 2) < (j + 3) * D ^ (j + 2)
        have hDpos : 0 < D := by omega
        have hmul : D * treeSeriesNum D u (j + 2) < D * ((j + 2) * D ^ (j + 1)) :=
          Nat.mul_lt_mul_of_pos_left hprev hDpos
        have hpow_simple : D * ((j + 2) * D ^ (j + 1)) = (j + 2) * D ^ (j + 2) := by
          have hstep : D * D ^ (j + 1) = D ^ (j + 2) := by
            rw [Nat.mul_comm D (D ^ (j + 1))]
            rfl
          rw [Nat.mul_left_comm, hstep]
        rw [hpow_simple] at hmul
        have hule : u ^ (j + 2) ≤ D ^ (j + 2) := Nat.pow_le_pow_left (by omega) (j + 2)
        have hsplit : (j + 3) * D ^ (j + 2) = (j + 2) * D ^ (j + 2) + D ^ (j + 2) := by
          rw [Nat.add_mul (j + 2) 1 (D ^ (j + 2)), Nat.one_mul]
        rw [hsplit]
        omega

/-- Supercritical exact identity & strict superlinear bound (`1 ≤ D < u`):
    `(u - D) * treeSeriesNum D u L = u^L - D^L`, AND `L * D^(L - 1) < treeSeriesNum D u L`
    (i.e. `R^{(L)} > L`) for all `L ≥ 2`. -/
theorem w1b_supercritical_divergence (D u L : Nat) (hD : 1 ≤ D) (hsup : D < u) :
    (u - D) * treeSeriesNum D u L = u ^ L - D ^ L ∧
    (2 ≤ L → L * D ^ (L - 1) < treeSeriesNum D u L) := by
  have hid : (u - D) * treeSeriesNum D u L = u ^ L - D ^ L := by
    induction L with
    | zero =>
      unfold treeSeriesNum
      rw [Nat.mul_zero, Nat.pow_zero, Nat.pow_zero]
    | succ m ih =>
      unfold treeSeriesNum
      rw [Nat.mul_add]
      have hcomm : (u - D) * (D * treeSeriesNum D u m) = D * ((u - D) * treeSeriesNum D u m) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (u - D) D, Nat.mul_assoc]
      rw [hcomm, ih]
      have hle_pow : D ^ m ≤ u ^ m := Nat.pow_le_pow_left (by omega) m
      have h1 : D * (u ^ m - D ^ m) = D * u ^ m - D * D ^ m := Nat.mul_sub_left_distrib D (u ^ m) (D ^ m)
      have h2 : (u - D) * u ^ m = u * u ^ m - D * u ^ m := Nat.sub_mul u D (u ^ m)
      have h3 : D * D ^ m ≤ D * u ^ m := Nat.mul_le_mul_left D hle_pow
      have h4 : D * u ^ m ≤ u * u ^ m := Nat.mul_le_mul_right (u ^ m) (by omega)
      rw [h1, h2]
      have hDs : D ^ (m + 1) = D * D ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have hus : u ^ (m + 1) = u * u ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hDs, hus]
      omega
  have hgt : 2 ≤ L → L * D ^ (L - 1) < treeSeriesNum D u L := by
    clear hid
    induction L with
    | zero => intro h; omega
    | succ m ih =>
      intro hL
      cases m with
      | zero => omega
      | succ k =>
        cases k with
        | zero =>
          change 2 * D ^ 1 < D * (D * 0 + u ^ 0) + u ^ 1
          rw [Nat.mul_zero, Nat.pow_zero, Nat.zero_add, Nat.mul_one, Nat.pow_one, Nat.pow_one]
          omega
        | succ j =>
          have hprev : (j + 2) * D ^ (j + 1) < treeSeriesNum D u (j + 2) := ih (by omega)
          change (j + 3) * D ^ (j + 2) < D * treeSeriesNum D u (j + 2) + u ^ (j + 2)
          have hmul : D * ((j + 2) * D ^ (j + 1)) < D * treeSeriesNum D u (j + 2) :=
            Nat.mul_lt_mul_of_pos_left hprev (by omega)
          have hpow : D * ((j + 2) * D ^ (j + 1)) = (j + 2) * D ^ (j + 2) := by
            have hstep : D * D ^ (j + 1) = D ^ (j + 2) := by
              rw [Nat.mul_comm D (D ^ (j + 1))]
              rfl
            rw [Nat.mul_left_comm, hstep]
          rw [hpow] at hmul
          have hle : D ^ (j + 2) ≤ u ^ (j + 2) := Nat.pow_le_pow_left (by omega) (j + 2)
          have hsplit : (j + 3) * D ^ (j + 2) = (j + 2) * D ^ (j + 2) + D ^ (j + 2) := by
            rw [Nat.add_mul (j + 2) 1 (D ^ (j + 2)), Nat.one_mul]
          rw [hsplit]
          omega
  exact ⟨hid, hgt⟩

/-- Three-regime resistance phase transition for `r = 1 + 1/b` (`a = 1`, `D = p^b * v`, `L ≥ 2`):
    subcritical gives `R^{(L)} < L` and uniform bound; critical gives `R^{(L)} = L`;
    supercritical gives `R^{(L)} > L`. -/
theorem w1b_regime_phase_transition (p b u v L : Nat)
    (hp : 2 ≤ p) (hb : 1 ≤ b) (hu : 1 ≤ u) (hv : 1 ≤ v) (hL : 2 ≤ L) :
    let D := p ^ b * v
    (isSubcritical p 1 b u v →
      treeSeriesNum D u L < L * D ^ (L - 1) ∧ (D - u) * treeSeriesNum D u L < D ^ L) ∧
    (isCritical p 1 b u v → treeSeriesNum D u L = L * D ^ (L - 1)) ∧
    (isSupercritical p 1 b u v → L * D ^ (L - 1) < treeSeriesNum D u L) := by
  have hD : 1 ≤ p ^ b * v := Nat.mul_le_mul (one_le_pow_of_pos p b (by omega)) hv
  have _ := hb
  refine ⟨?_, ?_, ?_⟩
  · intro hsub
    unfold isSubcritical at hsub
    rw [Nat.pow_one, Nat.pow_one] at hsub
    exact ⟨w1b_subcritical_lt_linear (p ^ b * v) u L hsub hL,
           (w1b_subcritical_series_bound (p ^ b * v) u L hu hsub).2⟩
  · intro hcrit
    unfold isCritical at hcrit
    rw [Nat.pow_one, Nat.pow_one] at hcrit
    rw [hcrit]
    exact w1b_critical_linear_divergence (p ^ b * v) L (by omega)
  · intro hsup
    unfold isSupercritical at hsup
    rw [Nat.pow_one, Nat.pow_one] at hsup
    exact (w1b_supercritical_divergence (p ^ b * v) u L hD hsup).2 hL

/-- Monotonicity of the p-adic critical wall in `r`: if `r1 - 1 = a1/b1 < a2/b2 = r2 - 1`,
    then `p^(b2 * a1) < p^(b1 * a2)`, i.e. `lambda_c(p, r2) < lambda_c(p, r1)`. -/
theorem w1b_critical_wall_monotone_in_r (p a1 b1 a2 b2 : Nat)
    (hp : 2 ≤ p) (hlt : a1 * b2 < a2 * b1) :
    p ^ (b2 * a1) < p ^ (b1 * a2) := by
  have hcomm : b2 * a1 < b1 * a2 := by
    rw [Nat.mul_comm b2 a1, Nat.mul_comm b1 a2]
    exact hlt
  exact pow_lt_pow_of_lt p (b2 * a1) (b1 * a2) hp hcomm

/-- Certified rescue witnesses across the p-adic critical wall:
    1) `p=2, lambda=3`: supercritical at `r=2` (`a=1,b=1`), rescued at `r=3/2` (`a=1,b=2`);
    2) `p=2, lambda=5`: supercritical at `r=2` and `r=3/2`, rescued at `r=4/3` (`a=1,b=3`);
    3) `p=3, lambda=4`: supercritical at `r=2`, rescued at `r=3/2`. -/
theorem w1b_critical_wall_rescue_witnesses :
    (isSupercritical 2 1 1 3 1 ∧ isSubcritical 2 1 2 3 1) ∧
    (isSupercritical 2 1 1 5 1 ∧ isSupercritical 2 1 2 5 1 ∧ isSubcritical 2 1 3 5 1) ∧
    (isSupercritical 3 1 1 4 1 ∧ isSubcritical 3 1 2 4 1) := by
  unfold isSupercritical isSubcritical
  decide

end WallBreakerA
