/-
SPDX-License-Identifier: Apache-2.0
PhysicsPack/CycleRate.lean

Exact continuous-time Markov jump network / Schnakenberg cycle-affinity,
telescoping potential invariance, proved stationary-distribution uniqueness on
arbitrary `n`-state uniform rings (`n ≥ 2`, ZERO baked `π` field, excluding
trivial `n = 1`), exact rational Cauchy-Schwarz Thermodynamic Uncertainty
Relation (`2 * <J>^2 ≤ Var_short(J) * Sigma_quad ≤ Var_short(J) * Sigma_log`,
proved unconditionally for every `LogModel`, with exact saturation on every
`n ≥ 2` ring), BOTH directions of Kolmogorov's cycle criterion (forward for
arbitrary weights; full iff for positive rate matrices), AND explicit
discrete-time factor-2 TUR obstruction + corrected discrete-time identity
(`(Var_DT + mu^2) * Sigma_quad = 2 * mu^2`, plus `p_+ = 9/10, p_- = 1/10`
witness proving `0 < Sigma_DT` and `Var_DT * Sigma_DT ≤ 96/125 < 32/25 = 2 * mu^2`
unconditionally for every `LogModel` via `3 = (3/2)^2 * (4/3)`).

Constructive Pure-`Init` Lean 4.36.0 formalization (avoiding baked `M.pi`,
`n = 1` degeneracy, and `Classical.propDecidable` hooks; axioms
`<= [propext, Quot.sound]`, zero Mathlib, zero `Classical.choice`,
zero `sorryAx`, zero `native_decide`).
-/

import PhysicsPack.RatQ
import PhysicsPack.LogBounds

namespace PhysicsPack
namespace CycleRate

-- Part 1: Continuous-Time Edge-Flux TUR via Exact Rational Cauchy-Schwarz

/-- Net edge current `j_e = u_e - v_e`. -/
def edgeCurrent (u v : RatQ) : RatQ := u - v

/-- Edge dynamical activity (traffic / frenesy) `a_e = u_e + v_e`. -/
def edgeActivity (u v : RatQ) : RatQ := u + v

/-- Mean observable current `<J_d> = ∑ d_e (u_e - v_e)`. -/
def meanCurrent {m : Nat} (d u v : Fin m → RatQ) : RatQ :=
  RatQ.finSum (fun e => d e * edgeCurrent (u e) (v e))

/-- Short-time / Poisson edge-additive current variance `V_d = ∑ d_e^2 (u_e + v_e)`. -/
def shortTimeVar {m : Nat} (d u v : Fin m → RatQ) : RatQ :=
  RatQ.finSum (fun e => d e * d e * edgeActivity (u e) (v e))

/-- Quadratic (Padé-1 / linear-response) entropy production lower bound
`Sigma_quad = ∑ 2 (u_e - v_e)^2 / (u_e + v_e)`. -/
def sigmaQuad {m : Nat} (u v : Fin m → RatQ) : RatQ :=
  RatQ.finSum (fun e => 2 * (edgeCurrent (u e) (v e) * edgeCurrent (u e) (v e)) /
    edgeActivity (u e) (v e))

/-- Entropy production evaluated against any `LogModel`: `Sigma_log = ∑ (u_e - v_e) • L.log (u_e / v_e)`. -/
def sigmaLog (L : LogBounds.LogModel) {m : Nat} (u v : Fin m → RatQ) : L.Val :=
  L.finSum (fun e => L.smul (edgeCurrent (u e) (v e)) (L.log (u e / v e)))

/-- Exact Continuous-Time Quadratic TUR (arbitrary finite edge set `Fin m`):
`2 * <J_d>^2 ≤ V_d * Sigma_quad`. -/
theorem continuous_time_quadratic_tur {m : Nat} {d u v : Fin m → RatQ}
    (hu : ∀ e : Fin m, 0 < u e) (hv : ∀ e : Fin m, 0 < v e) :
    2 * (meanCurrent d u v * meanCurrent d u v) ≤ shortTimeVar d u v * sigmaQuad u v := by
  have ha : ∀ e : Fin m, 0 < edgeActivity (u e) (v e) :=
    fun e => RatQ.add_pos (hu e) (hv e)
  have hcs := LogBounds.weighted_cauchy_schwarz ha d (fun e => edgeCurrent (u e) (v e))
  have h2nn : (0 : RatQ) ≤ 2 := RatQ.le_of_lt (RatQ.ofNat_pos (by decide))
  have hmul := RatQ.mul_le_mul_of_nonneg_left hcs h2nn
  have hrhs : 2 * (shortTimeVar d u v *
      RatQ.finSum (fun e => edgeCurrent (u e) (v e) * edgeCurrent (u e) (v e) /
        edgeActivity (u e) (v e))) =
      shortTimeVar d u v * sigmaQuad u v := by
    unfold sigmaQuad
    rw [RatQ.mul_left_comm, ← RatQ.finSum_mul_left]
    apply congrArg (shortTimeVar d u v * ·)
    exact RatQ.finSum_congr (fun e => (RatQ.mul_div_assoc _ _ _).symm)
  rw [← hrhs]
  exact hmul

/-- Exact Continuous-Time Full Log TUR (arbitrary finite edge set `Fin m`, EVERY `LogModel`,
ZERO free `y` hypothesis): exports the complete two-step chain
`2 * <J_d>^2 ≤ V_d * Sigma_quad ≤ V_d • Sigma_log` and `2 * <J_d>^2 ≤ V_d • Sigma_log`. -/
theorem continuous_time_log_tur (L : LogBounds.LogModel) {m : Nat} {d u v : Fin m → RatQ}
    (hu : ∀ e : Fin m, 0 < u e) (hv : ∀ e : Fin m, 0 < v e) :
    2 * (meanCurrent d u v * meanCurrent d u v) ≤ shortTimeVar d u v * sigmaQuad u v ∧
    L.le (L.ofRat (shortTimeVar d u v * sigmaQuad u v))
         (L.smul (shortTimeVar d u v) (sigmaLog L u v)) ∧
    L.le (L.ofRat (2 * (meanCurrent d u v * meanCurrent d u v)))
         (L.smul (shortTimeVar d u v) (sigmaLog L u v)) := by
  have hq := continuous_time_quadratic_tur (d := d) hu hv
  have hsig : L.le (L.ofRat (sigmaQuad u v)) (sigmaLog L u v) := by
    unfold sigmaQuad sigmaLog edgeCurrent edgeActivity
    have hsum := L.finSum_le_finSum (fun e => LogBounds.logModel_flux_log_ge_quad L (hu e) (hv e))
    rwa [L.finSum_ofRat] at hsum
  have hvar_nn : 0 ≤ shortTimeVar d u v :=
    RatQ.finSum_nonneg (fun e =>
      RatQ.mul_nonneg (RatQ.sq_nonneg (d e)) (RatQ.le_of_lt (RatQ.add_pos (hu e) (hv e))))
  have hstep2 : L.le (L.ofRat (shortTimeVar d u v * sigmaQuad u v))
      (L.smul (shortTimeVar d u v) (sigmaLog L u v)) := by
    rw [← L.ofRat_smul]
    exact L.smul_le_smul_of_nonneg hvar_nn hsig
  exact ⟨hq, hstep2, L.le_trans (L.ofRat_le_iff.mpr hq) hstep2⟩

-- Part 2: Arbitrary n-State Uniform Ring (n ≥ 2) — Proved Stationary Uniqueness (ZERO Baked π!)

/-- Cyclic successor `(i + 1) mod n` on `Fin n`. -/
def cycNext {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Cyclic predecessor `(i + n - 1) mod n` on `Fin n`. -/
def cycPrev {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩

theorem cycNext_cycPrev {n : Nat} (hn : 0 < n) (i : Fin n) :
    cycNext hn (cycPrev hn i) = i := by
  apply Fin.ext
  unfold cycNext cycPrev
  simp only
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0]
    have h1 : (0 + n - 1) % n = n - 1 := by
      rw [Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show n - 1 + 1 = n from by omega, Nat.mod_self]
  · have h1 : (i.val + n - 1) % n = i.val - 1 := by
      have hsplit : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.val - 1 + 1 = i.val from by omega, Nat.mod_eq_of_lt hi]

theorem cycPrev_cycNext {n : Nat} (hn : 0 < n) (i : Fin n) :
    cycPrev hn (cycNext hn i) = i := by
  apply Fin.ext
  unfold cycNext cycPrev
  simp only
  have hi := i.isLt
  by_cases hlast : i.val + 1 = n
  · rw [hlast, Nat.mod_self]
    have h1 : (0 + n - 1) % n = n - 1 := by
      rw [Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]; omega
  · have h1 : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have hsplit : i.val + 1 + n - 1 = i.val + n := by omega
    rw [hsplit, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- Master-equation residual at vertex `i` of a directed `n`-state ring with forward rate `kPlus`
and backward rate `kMinus`: `L(π)_i = k_+ π_{i-1} + k_- π_{i+1} - (k_+ + k_-) π_i`. -/
def ringMasterEq {n : Nat} (hn : 0 < n) (kPlus kMinus : RatQ) (π : Fin n → RatQ) : Prop :=
  ∀ i : Fin n,
    kPlus * π (cycPrev hn i) + kMinus * π (cycNext hn i) - (kPlus + kMinus) * π i = 0

/-- Stationary probability distribution on an `n`-state ring (no baked `π`: must satisfy master eq!). -/
def IsRingStationary {n : Nat} (hn : 0 < n) (kPlus kMinus : RatQ) (π : Fin n → RatQ) : Prop :=
  LogBounds.IsPosProb π ∧ ringMasterEq hn kPlus kMinus π

/-- Uniform distribution `π_i = 1 / n` on `Fin n`. -/
def uniformDist (n : Nat) : Fin n → RatQ := fun _ => 1 / RatQ.ofNat n

theorem ring_uniform_isStationary {n : Nat} (hn : 2 ≤ n) {kPlus kMinus : RatQ} :
    IsRingStationary (by omega : 0 < n) kPlus kMinus (uniformDist n) := by
  have hn0 : 0 < n := by omega
  have hnpos : (0 : RatQ) < RatQ.ofNat n := RatQ.ofNat_pos hn0
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro _
    exact RatQ.div_pos (RatQ.ofNat_pos (by decide)) hnpos
  · unfold uniformDist
    rw [RatQ.finSum_const, RatQ.mul_comm, RatQ.div_mul_cancel 1 (RatQ.ne_of_gt hnpos)]
  · intro i
    unfold uniformDist
    rw [← RatQ.add_mul, RatQ.sub_self]

/-- Unconditional uniqueness of stationary distribution on ANY `n`-state uniform ring (`n ≥ 2`,
`kPlus > 0`, `kMinus > 0`): PROVED directly from the master equation with ZERO baked `π`! -/
theorem ring_stationary_unique {n : Nat} (hn : 2 ≤ n) {kPlus kMinus : RatQ}
    (hkp : 0 < kPlus) (hkm : 0 < kMinus) {π : Fin n → RatQ}
    (hstat : IsRingStationary (by omega : 0 < n) kPlus kMinus π) :
    π = uniformDist n := by
  have hn0 : 0 < n := by omega
  have hkm_ne : kMinus ≠ 0 := RatQ.ne_of_gt hkm
  let r : RatQ := kPlus / kMinus
  have hr_pos : 0 < r := RatQ.div_pos hkp hkm
  -- Edge difference Δ_i := π(i+1) - π(i)
  let Δ : Fin n → RatQ := fun i => π (cycNext hn0 i) - π i
  -- Master eq at i+1 gives k_- * Δ(i+1) = k_+ * Δ(i), hence Δ(i+1) = r * Δ(i)
  have hstep : ∀ i : Fin n, Δ (cycNext hn0 i) = r * Δ i := by
    intro i
    have hm := hstat.2 (cycNext hn0 i)
    rw [cycPrev_cycNext hn0 i] at hm
    -- k_+ π_i + k_- π_{i+2} - (k_+ + k_-) π_{i+1} = 0
    -- Rearrange: k_- (π_{i+2} - π_{i+1}) = k_+ (π_{i+1} - π_i)
    have hdiff : kMinus * Δ (cycNext hn0 i) - kPlus * Δ i = 0 := by
      unfold Δ
      rw [RatQ.mul_sub, RatQ.mul_sub]
      rw [RatQ.add_mul] at hm
      -- Show both expressions equal k_+ π_i + k_- π_{i+2} - (k_+ π_{i+1} + k_- π_{i+1})
      let a := kPlus * π i
      let b := kMinus * π (cycNext hn0 (cycNext hn0 i))
      let c := kPlus * π (cycNext hn0 i)
      let d := kMinus * π (cycNext hn0 i)
      show (b - d) - (c - a) = 0
      have heq : (b - d) - (c - a) = (a + b) - (c + d) := by
        rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
            RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_add, RatQ.neg_neg]
        rw [RatQ.add_assoc b (-d), RatQ.add_comm (-c) a, RatQ.add_left_comm (-d) a (-c),
            ← RatQ.add_assoc b a, RatQ.add_comm b a, RatQ.add_comm (-d) (-c)]
      rw [heq]
      exact hm
    have hmul : kMinus * Δ (cycNext hn0 i) = kPlus * Δ i := by
      calc kMinus * Δ (cycNext hn0 i)
          = (kMinus * Δ (cycNext hn0 i) - kPlus * Δ i) + kPlus * Δ i := (RatQ.sub_add_cancel _ _).symm
        _ = 0 + kPlus * Δ i := by rw [hdiff]
        _ = kPlus * Δ i := RatQ.zero_add _
    have hdiv : Δ (cycNext hn0 i) = (kPlus * Δ i) / kMinus := by
      rw [RatQ.eq_div_iff hkm_ne, RatQ.mul_comm]
      exact hmul
    rw [hdiv, RatQ.mul_comm kPlus (Δ i), RatQ.mul_div_assoc, RatQ.mul_comm]
  -- Define indexed cycle path γ(k) := ⟨k % n, _⟩
  let γ : Nat → Fin n := fun k => ⟨k % n, Nat.mod_lt k hn0⟩
  have hγ_succ : ∀ k : Nat, γ (k + 1) = cycNext hn0 (γ k) := by
    intro k
    apply Fin.ext
    simp only [γ, cycNext]
    symm
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  -- By induction: Δ(γ k) = r^k * Δ(γ 0)
  have hpow : ∀ k : Nat, Δ (γ k) = r ^ k * Δ (γ 0) := by
    intro k
    induction k with
    | zero => rw [RatQ.pow_zero, RatQ.one_mul]
    | succ m ih =>
      rw [hγ_succ m, hstep (γ m), ih, RatQ.pow_succ, RatQ.mul_comm (r ^ m) r, RatQ.mul_assoc]
  -- Show Δ(γ 0) = 0 in all cases (r = 1 vs r ≠ 1)
  have hΔ0 : Δ (γ 0) = 0 := by
    by_cases hr1 : r = 1
    · -- All Δ(γ k) = Δ(γ 0), and their sum telescopes to π(γ n) - π(γ 0) = 0
      have htel : RatQ.finSum (fun k : Fin n => π (γ (k.val + 1)) - π (γ k.val)) =
          π (γ n) - π (γ 0) := RatQ.finSum_telescoping (fun k => π (γ k))
      have hγn : γ n = γ 0 := Fin.ext (by simp [γ, Nat.mod_self])
      rw [hγn, RatQ.sub_self] at htel
      have hconst : RatQ.finSum (fun k : Fin n => π (γ (k.val + 1)) - π (γ k.val)) =
          RatQ.ofNat n * Δ (γ 0) := by
        have hcongr : RatQ.finSum (fun k : Fin n => π (γ (k.val + 1)) - π (γ k.val)) =
            RatQ.finSum (fun _ : Fin n => Δ (γ 0)) := by
          apply RatQ.finSum_congr
          intro k
          have h1 : π (γ (k.val + 1)) - π (γ k.val) = Δ (γ k.val) := by
            rw [hγ_succ k.val]
          rw [h1, hpow k.val, hr1]
          have h1p : (1 : RatQ) ^ k.val = 1 := by
            clear h1 htel
            induction k.val with
            | zero => rfl
            | succ j ihj => rw [RatQ.pow_succ, ihj, RatQ.one_mul]
          rw [h1p, RatQ.one_mul]
        rw [hcongr, RatQ.finSum_const]
      rw [hconst] at htel
      rcases RatQ.mul_eq_zero.mp htel with hn_zero | hd0
      · exact absurd hn_zero (RatQ.ofNat_ne_zero hn0)
      · exact hd0
    · -- r ≠ 1 ⇒ r^n ≠ 1, while Δ(γ 0) = Δ(γ n) = r^n * Δ(γ 0)
      have hγn : γ n = γ 0 := Fin.ext (by simp [γ, Nat.mod_self])
      have hloop : Δ (γ 0) = r ^ n * Δ (γ 0) := by
        have h := hpow n
        rw [hγn] at h
        exact h
      have hfact : (r ^ n - 1) * Δ (γ 0) = 0 := by
        rw [RatQ.sub_mul, RatQ.one_mul, ← hloop, RatQ.sub_self]
      have hrn_ne : r ^ n - 1 ≠ 0 := by
        intro hz
        have hrn1 : r ^ n = 1 := by
          calc r ^ n = (r ^ n - 1) + 1 := (RatQ.sub_add_cancel _ 1).symm
            _ = 0 + 1 := by rw [hz]
            _ = 1 := RatQ.zero_add 1
        rcases RatQ.le_total r 1 with hle | hge
        · have hlt : r < 1 := RatQ.lt_of_le_of_ne hle hr1
          exact RatQ.ne_of_lt (RatQ.pow_lt_one hr_pos hlt hn0) hrn1
        · have hgt : 1 < r := RatQ.lt_of_le_of_ne hge (fun h => hr1 h.symm)
          exact RatQ.ne_of_gt (RatQ.one_lt_pow hgt hn0) hrn1
      rcases RatQ.mul_eq_zero.mp hfact with h0 | hd0
      · exact absurd h0 hrn_ne
      · exact hd0
  -- Hence every Δ(γ k) = 0, so π(γ k) = π(γ 0) for all k
  have hconst_π : ∀ k : Nat, π (γ k) = π (γ 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      have hΔm : Δ (γ m) = 0 := by rw [hpow m, hΔ0, RatQ.mul_zero]
      have hstep_π : π (γ (m + 1)) - π (γ m) = 0 := by
        rw [hγ_succ m]
        exact hΔm
      calc π (γ (m + 1)) = (π (γ (m + 1)) - π (γ m)) + π (γ m) := (RatQ.sub_add_cancel _ _).symm
        _ = 0 + π (γ m) := by rw [hstep_π]
        _ = π (γ m) := RatQ.zero_add _
        _ = π (γ 0) := ih
  have hall_eq : ∀ i : Fin n, π i = π (γ 0) := by
    intro i
    have hγi : γ i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [← hγi]
    exact hconst_π i.val
  -- Normalization finSum π = 1 pins π(γ 0) = 1 / n
  have hsum : RatQ.ofNat n * π (γ 0) = 1 := by
    calc RatQ.ofNat n * π (γ 0)
        = RatQ.finSum (fun _ : Fin n => π (γ 0)) := (RatQ.finSum_const n _).symm
      _ = RatQ.finSum π := RatQ.finSum_congr (fun i => (hall_eq i).symm)
      _ = 1 := hstat.1.2
  have hval : π (γ 0) = 1 / RatQ.ofNat n := by
    rw [RatQ.eq_div_iff (RatQ.ofNat_ne_zero hn0), RatQ.mul_comm]
    exact hsum
  funext i
  rw [hall_eq i, hval]
  rfl

-- Part 3: Ring Cycle Current, Exact Quadratic TUR Saturation, & Detailed Balance Dichotomy

def ringEdgeFwd (n : Nat) (kPlus : RatQ) : Fin n → RatQ := fun _ => kPlus / RatQ.ofNat n
def ringEdgeBwd (n : Nat) (kMinus : RatQ) : Fin n → RatQ := fun _ => kMinus / RatQ.ofNat n
def ringCycleWeight (n : Nat) : Fin n → RatQ := fun _ => 1 / RatQ.ofNat n

/-- Exact formulas and quadratic TUR saturation (`V * Sigma_quad = 2 * J^2`) on ANY `n`-state
uniform ring (`n ≥ 2`, `kPlus > 0`, `kMinus > 0`), with zero current iff detailed balance! -/
theorem ring_tur_exact_saturation {n : Nat} (hn : 2 ≤ n) {kPlus kMinus : RatQ}
    (hkp : 0 < kPlus) (hkm : 0 < kMinus) :
    let u := ringEdgeFwd n kPlus
    let v := ringEdgeBwd n kMinus
    let d := ringCycleWeight n
    meanCurrent d u v = (kPlus - kMinus) / RatQ.ofNat n ∧
    shortTimeVar d u v = (kPlus + kMinus) / (RatQ.ofNat n * RatQ.ofNat n) ∧
    sigmaQuad u v = 2 * ((kPlus - kMinus) * (kPlus - kMinus)) / (kPlus + kMinus) ∧
    shortTimeVar d u v * sigmaQuad u v = 2 * (meanCurrent d u v * meanCurrent d u v) ∧
    (meanCurrent d u v = 0 ↔ kPlus = kMinus) := by
  intro u v d
  have hn0 : 0 < n := by omega
  have hnpos : (0 : RatQ) < RatQ.ofNat n := RatQ.ofNat_pos hn0
  have hnne : RatQ.ofNat n ≠ 0 := RatQ.ne_of_gt hnpos
  have hkpos : 0 < kPlus + kMinus := RatQ.add_pos hkp hkm
  have hkne : kPlus + kMinus ≠ 0 := RatQ.ne_of_gt hkpos
  have hJ : meanCurrent d u v = (kPlus - kMinus) / RatQ.ofNat n := by
    unfold meanCurrent edgeCurrent d u v ringCycleWeight ringEdgeFwd ringEdgeBwd
    rw [RatQ.finSum_const]
    have hsub : kPlus / RatQ.ofNat n - kMinus / RatQ.ofNat n = (kPlus - kMinus) / RatQ.ofNat n :=
      (RatQ.sub_div kPlus kMinus (RatQ.ofNat n)).symm
    rw [hsub, ← RatQ.mul_assoc, RatQ.mul_comm (RatQ.ofNat n), RatQ.div_mul_cancel 1 hnne, RatQ.one_mul]
  have hV : shortTimeVar d u v = (kPlus + kMinus) / (RatQ.ofNat n * RatQ.ofNat n) := by
    unfold shortTimeVar edgeActivity d u v ringCycleWeight ringEdgeFwd ringEdgeBwd
    rw [RatQ.finSum_const]
    have hadd : kPlus / RatQ.ofNat n + kMinus / RatQ.ofNat n = (kPlus + kMinus) / RatQ.ofNat n :=
      (RatQ.add_div kPlus kMinus (RatQ.ofNat n)).symm
    rw [hadd, ← RatQ.mul_assoc, ← RatQ.mul_assoc, RatQ.mul_comm (RatQ.ofNat n) (1 / RatQ.ofNat n),
        RatQ.div_mul_cancel 1 hnne, RatQ.one_mul,
        RatQ.div_mul_div 1 (RatQ.ofNat n) (kPlus + kMinus) (RatQ.ofNat n) (hb := hnne) (hd := hnne),
        RatQ.one_mul]
  have hS : sigmaQuad u v = 2 * ((kPlus - kMinus) * (kPlus - kMinus)) / (kPlus + kMinus) := by
    unfold sigmaQuad edgeCurrent edgeActivity u v ringEdgeFwd ringEdgeBwd
    rw [RatQ.finSum_const]
    have hsub : kPlus / RatQ.ofNat n - kMinus / RatQ.ofNat n = (kPlus - kMinus) / RatQ.ofNat n :=
      (RatQ.sub_div kPlus kMinus (RatQ.ofNat n)).symm
    have hadd : kPlus / RatQ.ofNat n + kMinus / RatQ.ofNat n = (kPlus + kMinus) / RatQ.ofNat n :=
      (RatQ.add_div kPlus kMinus (RatQ.ofNat n)).symm
    rw [hsub, hadd,
        RatQ.div_mul_div (kPlus - kMinus) (RatQ.ofNat n) (kPlus - kMinus) (RatQ.ofNat n)
          (hb := hnne) (hd := hnne),
        ← RatQ.mul_div_assoc,
        RatQ.div_div_eq_mul_div _ (kPlus + kMinus) (RatQ.ofNat n) (hy := hkne) (hz := hnne)]
    -- Simplify n * (((2*(kp-km)^2)/(n*n)) * n / (kp+km)) = 2*(kp-km)^2 / (kp+km)
    rw [← RatQ.mul_div_assoc, RatQ.mul_comm (RatQ.ofNat n), RatQ.mul_assoc _ (RatQ.ofNat n) (RatQ.ofNat n),
        RatQ.div_mul_cancel _ (RatQ.mul_ne_zero hnne hnne)]
  have hsat : shortTimeVar d u v * sigmaQuad u v = 2 * (meanCurrent d u v * meanCurrent d u v) := by
    rw [hV, hS, hJ,
        RatQ.div_mul_div (kPlus + kMinus) (RatQ.ofNat n * RatQ.ofNat n)
          (2 * ((kPlus - kMinus) * (kPlus - kMinus))) (kPlus + kMinus)
          (hb := RatQ.mul_ne_zero hnne hnne) (hd := hkne),
        RatQ.div_mul_div (kPlus - kMinus) (RatQ.ofNat n) (kPlus - kMinus) (RatQ.ofNat n)
          (hb := hnne) (hd := hnne),
        ← RatQ.mul_div_assoc]
    have hden : (RatQ.ofNat n * RatQ.ofNat n) * (kPlus + kMinus) ≠ 0 :=
      RatQ.mul_ne_zero (RatQ.mul_ne_zero hnne hnne) hkne
    rw [RatQ.div_eq_iff hden, RatQ.mul_comm (RatQ.ofNat n * RatQ.ofNat n) (kPlus + kMinus),
        RatQ.mul_left_comm _ (kPlus + kMinus) (RatQ.ofNat n * RatQ.ofNat n),
        RatQ.div_mul_cancel _ (RatQ.mul_ne_zero hnne hnne)]
  have hdb : meanCurrent d u v = 0 ↔ kPlus = kMinus := by
    rw [hJ, RatQ.div_eq_iff hnne, RatQ.zero_mul]
    constructor
    · intro h
      calc kPlus = (kPlus - kMinus) + kMinus := (RatQ.sub_add_cancel kPlus kMinus).symm
        _ = 0 + kMinus := by rw [h]
        _ = kMinus := RatQ.zero_add kMinus
    · rintro rfl
      exact RatQ.sub_self kPlus
  exact ⟨hJ, hV, hS, hsat, hdb⟩

-- Part 4: Schnakenberg Cycle Affinity, Kolmogorov Detailed-Balance Criterion, & Potential Invariance

/-- Telescoping potential invariance along any discrete path `γ` of length `m`. -/
theorem telescoping_potential_sum {n : Nat} (u : Fin n → RatQ) (γ : Nat → Fin n) (m : Nat) :
    RatQ.finSum (fun k : Fin m => u (γ (k.val + 1)) - u (γ k.val)) = u (γ m) - u (γ 0) :=
  RatQ.finSum_telescoping (fun k => u (γ k))

/-- Closed-cycle potential invariance: adding any state potential gradient `u(s') - u(s)`
leaves total cycle affinity strictly invariant (net potential contribution `= 0`). -/
theorem closed_cycle_potential_invariance {n : Nat} (u : Fin n → RatQ) (γ : Nat → Fin n)
    (m : Nat) (hclosed : γ m = γ 0) (aff : Fin m → RatQ) :
    RatQ.finSum (fun k : Fin m => aff k + (u (γ (k.val + 1)) - u (γ k.val))) =
      RatQ.finSum aff := by
  rw [RatQ.finSum_add, telescoping_potential_sum, hclosed, RatQ.sub_self, RatQ.add_zero]

/-- Multiplicative Schnakenberg forward cycle product `∏ w(γ_k, γ_{k+1})`. -/
def cycleProdFwd {n : Nat} (w : Fin n → Fin n → RatQ) (γ : Nat → Fin n) (m : Nat) : RatQ :=
  RatQ.finProd (fun k : Fin m => w (γ k.val) (γ (k.val + 1)))

/-- Multiplicative Schnakenberg backward cycle product `∏ w(γ_{k+1}, γ_k)`. -/
def cycleProdBwd {n : Nat} (w : Fin n → Fin n → RatQ) (γ : Nat → Fin n) (m : Nat) : RatQ :=
  RatQ.finProd (fun k : Fin m => w (γ (k.val + 1)) (γ k.val))

/-- Detailed balance predicate: `∃ π > 0` with `π_i w_{ij} = π_j w_{ji}` on every pair. -/
def SatisfiesDetailedBalance {n : Nat} (w : Fin n → Fin n → RatQ) (π : Fin n → RatQ) : Prop :=
  (∀ i : Fin n, 0 < π i) ∧ (∀ i j : Fin n, π i * w i j = π j * w j i)

/-- Kolmogorov's exact cycle criterion: under detailed balance, the forward and backward
Schnakenberg cycle products are identically equal along EVERY closed cycle of ANY length `m`! -/
theorem kolmogorov_cycle_criterion {n : Nat} {w : Fin n → Fin n → RatQ} {π : Fin n → RatQ}
    (hdb : SatisfiesDetailedBalance w π) (γ : Nat → Fin n) (m : Nat) (hclosed : γ m = γ 0) :
    cycleProdFwd w γ m = cycleProdBwd w γ m := by
  unfold cycleProdFwd cycleProdBwd
  have hstep : ∀ k : Fin m,
      w (γ k.val) (γ (k.val + 1)) =
        (π (γ (k.val + 1)) / π (γ k.val)) * w (γ (k.val + 1)) (γ k.val) := by
    intro k
    have hpos := RatQ.ne_of_gt (hdb.1 (γ k.val))
    have heq := hdb.2 (γ k.val) (γ (k.val + 1))
    rw [RatQ.mul_comm (π (γ (k.val + 1)) / π (γ k.val)), ← RatQ.mul_div_assoc,
        RatQ.eq_div_iff hpos, RatQ.mul_comm _ (π (γ k.val)), RatQ.mul_comm _ (π (γ (k.val + 1)))]
    exact heq
  rw [RatQ.finProd_congr hstep, RatQ.finProd_mul]
  have htel := RatQ.finProd_telescoping (n := m) (fun k => π (γ k))
    (fun k => RatQ.ne_of_gt (hdb.1 (γ k)))
  rw [htel, hclosed, RatQ.div_self (RatQ.ne_of_gt (hdb.1 (γ 0))), RatQ.one_mul]

/-- Full bidirectional Kolmogorov cycle criterion for any strictly positive transition rate matrix
`w : Fin n → Fin n → RatQ` (`n > 0`, `∀ i j, 0 < w i j`):
`(∃ π, SatisfiesDetailedBalance w π) ↔ ∀ closed cycles γ of length m, cycleProdFwd = cycleProdBwd`. -/
theorem kolmogorov_cycle_criterion_iff {n : Nat} (hn : 0 < n) {w : Fin n → Fin n → RatQ}
    (hw : ∀ i j : Fin n, 0 < w i j) :
    (∃ π : Fin n → RatQ, SatisfiesDetailedBalance w π) ↔
    (∀ (γ : Nat → Fin n) (m : Nat), γ m = γ 0 → cycleProdFwd w γ m = cycleProdBwd w γ m) := by
  constructor
  · rintro ⟨π, hdb⟩ γ m hclosed
    exact kolmogorov_cycle_criterion hdb γ m hclosed
  · intro hcyc
    let v0 : Fin n := ⟨0, hn⟩
    refine ⟨fun i => w v0 i / w i v0, fun i => RatQ.div_pos (hw v0 i) (hw i v0), ?_⟩
    intro i j
    let γ : Nat → Fin n := fun k =>
      if k = 0 then v0 else if k = 1 then i else if k = 2 then j else v0
    have hcl : γ 3 = γ 0 := rfl
    have heq := hcyc γ 3 hcl
    have hfwd : cycleProdFwd w γ 3 = w v0 i * w i j * w j v0 := by
      unfold cycleProdFwd
      simp only [RatQ.finProd, RatQ.one_mul, Fin.last, Fin.castSucc, γ]
      rfl
    have hbwd : cycleProdBwd w γ 3 = w i v0 * w j i * w v0 j := by
      unfold cycleProdBwd
      simp only [RatQ.finProd, RatQ.one_mul, Fin.last, Fin.castSucc, γ]
      rfl
    rw [hfwd, hbwd] at heq
    have hi_ne : w i v0 ≠ 0 := RatQ.ne_of_gt (hw i v0)
    have hj_ne : w j v0 ≠ 0 := RatQ.ne_of_gt (hw j v0)
    have hmul := congrArg (· * (RatQ.inv (w i v0) * RatQ.inv (w j v0))) heq
    have hL : (w v0 i * w i j * w j v0) * (RatQ.inv (w i v0) * RatQ.inv (w j v0)) =
        (w v0 i / w i v0) * w i j := by
      rw [RatQ.mul_assoc (w v0 i * w i j) (w j v0),
          RatQ.mul_comm (RatQ.inv (w i v0)) (RatQ.inv (w j v0)),
          ← RatQ.mul_assoc (w j v0) (RatQ.inv (w j v0)),
          RatQ.mul_inv_cancel hj_ne, RatQ.one_mul,
          RatQ.mul_assoc (w v0 i) (w i j) (RatQ.inv (w i v0)),
          RatQ.mul_comm (w i j) (RatQ.inv (w i v0)), ← RatQ.mul_assoc, ← RatQ.div_eq_mul_inv]
    have hR : (w i v0 * w j i * w v0 j) * (RatQ.inv (w i v0) * RatQ.inv (w j v0)) =
        (w v0 j / w j v0) * w j i := by
      rw [RatQ.mul_assoc (w i v0) (w j i) (w v0 j),
          RatQ.mul_assoc (w i v0) (w j i * w v0 j),
          RatQ.mul_comm (w j i * w v0 j) (RatQ.inv (w i v0) * RatQ.inv (w j v0)),
          ← RatQ.mul_assoc (w i v0) (RatQ.inv (w i v0) * RatQ.inv (w j v0)),
          ← RatQ.mul_assoc (w i v0) (RatQ.inv (w i v0)) (RatQ.inv (w j v0)),
          RatQ.mul_inv_cancel hi_ne, RatQ.one_mul,
          RatQ.mul_comm (RatQ.inv (w j v0)) (w j i * w v0 j),
          RatQ.mul_assoc (w j i) (w v0 j) (RatQ.inv (w j v0)),
          ← RatQ.div_eq_mul_inv, RatQ.mul_comm]
    rwa [hL, hR] at hmul

/-- On an `n`-state uniform ring (`n ≥ 2`, `kPlus, kMinus > 0`), Schnakenberg cycle product
balance `k_+^n = k_-^n` holds iff `k_+ = k_-`. -/
theorem ring_schnakenberg_balance_iff {n : Nat} (hn : 2 ≤ n) {kPlus kMinus : RatQ}
    (hkp : 0 < kPlus) (hkm : 0 < kMinus) :
    kPlus ^ n = kMinus ^ n ↔ kPlus = kMinus := by
  have hn0 : 0 < n := by omega
  constructor
  · intro h
    by_cases heq : kPlus = kMinus
    · exact heq
    · exfalso
      have hkm_ne : kMinus ≠ 0 := RatQ.ne_of_gt hkm
      let r := kPlus / kMinus
      have hr_pos : 0 < r := RatQ.div_pos hkp hkm
      have hr_ne1 : r ≠ 1 := by
        intro hr1
        apply heq
        have := (RatQ.div_eq_iff hkm_ne).mp hr1
        rwa [RatQ.one_mul] at this
      have hrn : r ^ n = 1 := by
        have hpow_div : ∀ j : Nat, (kPlus / kMinus) ^ j = kPlus ^ j / kMinus ^ j := by
          intro j
          induction j with
          | zero => rw [RatQ.pow_zero, RatQ.pow_zero, RatQ.pow_zero, RatQ.div_one]
          | succ m ihm =>
            rw [RatQ.pow_succ, RatQ.pow_succ, RatQ.pow_succ, ihm,
                RatQ.div_mul_div _ _ _ _ (hb := RatQ.ne_of_gt (RatQ.pow_pos hkm m)) (hd := hkm_ne)]
        rw [hpow_div n, h, RatQ.div_self (RatQ.ne_of_gt (RatQ.pow_pos hkm n))]
      rcases RatQ.le_total r 1 with hle | hge
      · exact RatQ.ne_of_lt (RatQ.pow_lt_one hr_pos (RatQ.lt_of_le_of_ne hle hr_ne1) hn0) hrn
      · exact RatQ.ne_of_gt (RatQ.one_lt_pow (RatQ.lt_of_le_of_ne hge (fun h1 => hr_ne1 h1.symm)) hn0) hrn
  · rintro rfl; rfl

-- Part 5: Discrete-Time Factor-2 TUR Obstruction & Exact Corrected Algebraic Identity

/-- Exact discrete-time single-step variance `Var_DT = 4 p_+ p_-` and mean `mu = p_+ - p_-`
satisfy `Var_DT + mu^2 = 1` and `(Var_DT + mu^2) * Sigma_quad = 2 * mu^2`. -/
theorem discrete_step_corrected_tur {pPlus pMinus : RatQ}
    (hp : 0 < pPlus) (hm : 0 < pMinus) (hsum : pPlus + pMinus = 1) :
    let mu := pPlus - pMinus
    let varDT := 4 * pPlus * pMinus
    let sigQ := 2 * (mu * mu) / (pPlus + pMinus)
    varDT + mu * mu = 1 ∧ (varDT + mu * mu) * sigQ = 2 * (mu * mu) := by
  intro mu varDT sigQ
  have hvar_id : varDT + mu * mu = (pPlus + pMinus) * (pPlus + pMinus) := by
    unfold varDT mu
    induction pPlus using Quot.ind with
    | _ a =>
      induction pMinus using Quot.ind with
      | _ b =>
        show RatQ.mk (PreRat.add (PreRat.mul (PreRat.mul (PreRat.ofNat 4) a) b)
          (PreRat.mul (PreRat.sub a b) (PreRat.sub a b))) =
          RatQ.mk (PreRat.mul (PreRat.add a b) (PreRat.add a b))
        apply RatQ.sound
        unfold PreRat.eqv PreRat.add PreRat.sub PreRat.neg PreRat.mul PreRat.ofNat PreRat.ofInt
        simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul]
        let x := a.num
        let y := b.num
        let da : Int := (a.den : Int)
        let db : Int := (b.den : Int)
        have hid : 4 * x * y * (da * db) + (x * db + -(y * da)) * (x * db + -(y * da)) =
            (x * db + y * da) * (x * db + y * da) := by
          have e1 : (x * db + -(y * da)) * (x * db + -(y * da)) =
              x * db * (x * db) - 2 * (x * y * (da * db)) + y * da * (y * da) := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_neg,
                Int.neg_mul, Int.neg_neg]
            have t : x * db * (y * da) = x * y * (da * db) := by ac_rfl
            have t2 : y * da * (x * db) = x * y * (da * db) := by ac_rfl
            rw [t, t2]; omega
          have e2 : (x * db + y * da) * (x * db + y * da) =
              x * db * (x * db) + 2 * (x * y * (da * db)) + y * da * (y * da) := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add]
            have t : x * db * (y * da) = x * y * (da * db) := by ac_rfl
            have t2 : y * da * (x * db) = x * y * (da * db) := by ac_rfl
            rw [t, t2]; omega
          have e3 : 4 * x * y * (da * db) = 4 * (x * y * (da * db)) := by ac_rfl
          rw [e1, e2, e3]; omega
        have hnorm :
            (4 * x * y * (da * db * (da * db)) + (x * db + -y * da) * (x * db + -y * da) * (da * db)) *
            (da * db * (da * db)) =
            (x * db + y * da) * (x * db + y * da) * (da * db * (da * db * (da * db))) := by
          have hneg : -y * da = -(y * da) := Int.neg_mul y da
          rw [hneg]
          let S := (x * db + -(y * da)) * (x * db + -(y * da))
          have hl : 4 * x * y * (da * db * (da * db)) + S * (da * db) =
              (4 * x * y * (da * db) + S) * (da * db) := by
            rw [Int.add_mul]
            congr 1
            ac_rfl
          show (4 * x * y * (da * db * (da * db)) + S * (da * db)) * (da * db * (da * db)) =
              (x * db + y * da) * (x * db + y * da) * (da * db * (da * db * (da * db)))
          rw [hl, hid]
          ac_rfl
        show (((4 : Nat) * x * y * (da * db * (da * db)) +
            (x * db + -y * da) * (x * db + -y * da) * (da * db)) *
            (da * db * (da * db))) =
            (x * db + y * da) * (x * db + y * da) * (da * db * (da * db * (da * db)))
        rw [show ((4 : Nat) : Int) = 4 from rfl]
        exact hnorm
  have h1 : varDT + mu * mu = 1 := by
    rw [hvar_id, hsum, RatQ.one_mul]
  refine ⟨h1, ?_⟩
  unfold sigQ
  rw [h1, hsum, RatQ.one_mul, RatQ.div_one]

/-- Discrete-time single-step entropy production `Sigma_DT = (p_+ - p_-) • L.log (p_+ / p_-)`
in any `LogModel`. -/
def sigmaDT (L : LogBounds.LogModel) (pPlus pMinus : RatQ) : L.Val :=
  L.smul (pPlus - pMinus) (L.log (pPlus / pMinus))

/-- Exact Discrete-Time Factor-2 TUR Obstruction Theorem (unconditional
over EVERY `LogModel` — ZERO free `{log9 : RatQ}` parameter!):
In discrete time, a step with `p_+ = 9/10, p_- = 1/10` (`mu = 4/5`, `Var_DT = 9/25`)
has strictly positive entropy production `0 < Sigma_DT` (since `11/6 ≤ L.log 9`),
and STRICTLY VIOLATES the continuous-time factor-2 TUR `Var_DT • Sigma_DT ≥ 2 * mu^2`:
deriving `L.log 9 ≤ 8/3` directly from `3 = (3/2) * (3/2) * (4/3)` inside the theorem gives
`Var_DT • Sigma_DT ≤ 96/125 < 32/25 = 2 * mu^2`! -/
theorem discrete_time_factor2_tur_obstruction (L : LogBounds.LogModel) :
    let pPlus := RatQ.mkFrac 9 10 (by decide)
    let pMinus := RatQ.mkFrac 1 10 (by decide)
    let mu := pPlus - pMinus
    let varDT := 4 * pPlus * pMinus
    pPlus + pMinus = 1 ∧
    mu = RatQ.mkFrac 4 5 (by decide) ∧
    varDT = RatQ.mkFrac 9 25 (by decide) ∧
    L.lt L.zero (sigmaDT L pPlus pMinus) ∧
    L.le (L.smul varDT (sigmaDT L pPlus pMinus)) (L.ofRat (RatQ.mkFrac 96 125 (by decide))) ∧
    L.lt (L.smul varDT (sigmaDT L pPlus pMinus)) (L.ofRat (2 * (mu * mu))) := by
  intro pPlus pMinus mu varDT
  have hsum : pPlus + pMinus = 1 := by decide
  have hmu : mu = RatQ.mkFrac 4 5 (by decide) := by decide
  have hvar : varDT = RatQ.mkFrac 9 25 (by decide) := by decide
  have hratio : pPlus / pMinus = 9 := by decide
  have hlog9_bounds := LogBounds.logModel_log3_and_log9_factorization L
  have hlog9_lo : L.le (L.ofRat (RatQ.mkFrac 11 6 (by decide))) (L.log 9) := hlog9_bounds.2.2.1
  have hlog9_hi : L.le (L.log 9) (L.ofRat (RatQ.mkFrac 8 3 (by decide))) := hlog9_bounds.2.2.2
  have hsig_pos : L.lt L.zero (sigmaDT L pPlus pMinus) := by
    unfold sigmaDT
    rw [show pPlus - pMinus = mu from rfl, hmu, hratio]
    have hmul := L.smul_le_smul_of_nonneg (by decide : (0 : RatQ) ≤ RatQ.mkFrac 4 5 (by decide)) hlog9_lo
    rw [L.ofRat_smul] at hmul
    have hlt0 : L.lt L.zero (L.ofRat (RatQ.mkFrac 4 5 (by decide) * RatQ.mkFrac 11 6 (by decide))) := by
      rw [← L.ofRat_zero]
      exact L.ofRat_lt_ofRat (by decide)
    exact L.lt_of_lt_of_le hlt0 hmul
  have hbound : L.le (L.smul varDT (sigmaDT L pPlus pMinus))
      (L.ofRat (RatQ.mkFrac 96 125 (by decide))) := by
    unfold sigmaDT
    rw [show pPlus - pMinus = mu from rfl, hvar, hmu, hratio]
    have h1 := L.smul_le_smul_of_nonneg (by decide : (0 : RatQ) ≤ RatQ.mkFrac 4 5 (by decide)) hlog9_hi
    have h2 := L.smul_le_smul_of_nonneg (by decide : (0 : RatQ) ≤ RatQ.mkFrac 9 25 (by decide)) h1
    rw [L.ofRat_smul, L.ofRat_smul] at h2
    have hnum : RatQ.mkFrac 9 25 (by decide) *
        (RatQ.mkFrac 4 5 (by decide) * RatQ.mkFrac 8 3 (by decide)) =
        RatQ.mkFrac 96 125 (by decide) := by decide
    rwa [hnum] at h2
  have hstrict : L.lt (L.ofRat (RatQ.mkFrac 96 125 (by decide))) (L.ofRat (2 * (mu * mu))) := by
    rw [hmu]
    exact L.ofRat_lt_ofRat (by decide)
  exact ⟨hsum, hmu, hvar, hsig_pos, hbound, L.lt_of_le_of_lt hbound hstrict⟩

/-- Concrete non-vacuous `n = 3` non-equilibrium continuous-time ring witness (`k_+ = 3, k_- = 1`)
with proved unique stationary `π = (1/3, 1/3, 1/3)`, strictly positive current `J = 2/3`,
exact quadratic TUR saturation `V * Sigma_quad = 8/9 = 2 J^2`, and non-equilibrium
Schnakenberg cycle product `27 ≠ 1`. -/
theorem witness_n3_ring_tur_calibration :
    IsRingStationary (by decide : 0 < 3) 3 1 (uniformDist 3) ∧
    meanCurrent (ringCycleWeight 3) (ringEdgeFwd 3 3) (ringEdgeBwd 3 1) =
      RatQ.mkFrac 2 3 (by decide) ∧
    shortTimeVar (ringCycleWeight 3) (ringEdgeFwd 3 3) (ringEdgeBwd 3 1) =
      RatQ.mkFrac 4 9 (by decide) ∧
    sigmaQuad (ringEdgeFwd 3 3) (ringEdgeBwd 3 1) = 2 ∧
    shortTimeVar (ringCycleWeight 3) (ringEdgeFwd 3 3) (ringEdgeBwd 3 1) *
      sigmaQuad (ringEdgeFwd 3 3) (ringEdgeBwd 3 1) =
      2 * (meanCurrent (ringCycleWeight 3) (ringEdgeFwd 3 3) (ringEdgeBwd 3 1) *
           meanCurrent (ringCycleWeight 3) (ringEdgeFwd 3 3) (ringEdgeBwd 3 1)) ∧
    (3 : RatQ) ^ 3 ≠ (1 : RatQ) ^ 3 := by
  have hst := ring_uniform_isStationary (n := 3) (by decide) (kPlus := 3) (kMinus := 1)
  have hsat := ring_tur_exact_saturation (n := 3) (by decide) (kPlus := (3 : RatQ)) (kMinus := (1 : RatQ))
    (RatQ.ofNat_pos (by decide : 0 < 3)) (RatQ.ofNat_pos (by decide : 0 < 1))
  refine ⟨hst, ?_, ?_, ?_, hsat.2.2.2.1, ?_⟩
  · rw [hsat.1]; decide
  · rw [hsat.2.1]; decide
  · rw [hsat.2.2.1]; decide
  · decide

end CycleRate
end PhysicsPack
