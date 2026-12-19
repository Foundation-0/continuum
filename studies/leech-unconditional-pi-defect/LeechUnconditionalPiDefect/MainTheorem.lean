-- SPDX-License-Identifier: Apache-2.0
/-
LeechUnconditionalPiDefect/MainTheorem.lean
Pure-Init Lean 4.36.0 (permitted axioms: [], [propext], [Quot.sound], [propext, Quot.sound]).

Unconditional formalization of the spherical covering pi-defect of the 196,560-vector
Leech minimal shell `Lambda_24(4)` on `S^23`, discharging every classical geometric
hypothesis of `PiDichotomy.Leech.leech_conditional_spherical_pi_defect` and
`CoxeterPiDichotomy.PiDichotomyUpgrade.leech_conditional_spherical_creal_pi_defect`:

  1. Unconditional Spherical 11-Design Theorem on `Lambda_24(4)` (`leech_shell_11design_ring`):
     All odd moments vanish (via global antipodality `negAuto`) and all even moments
     `k = 1..5` match `S^23` over any commutative ring `RingView α` (`Int`, `RatQ`, `CReal`),
     with sharpness (`k = 6` fails: `leechShell_pair6_ne`).
  2. Direct Unconditional Discharge of `hdesign` (`leech_conditional_hdesign_discharged`):
     For every `wInt : Fin 24 → Int` and `b : Int` with `b * b = 32 * ‖wInt‖^2`,
     `momentL * sumCertExpanded b (leechShell.map (dotI wInt)) =
       |leechShell| * b^9 * certPolySphereExpectationScaled`.
  3. Unconditional Global `CReal` Polar-Polytope Rationality & Minimax Optimality
     (`leech_polar_max_unconditional`, `leech_unconditional_spherical_creal_pi_defect`):
     There exist an exact rational polar maximizer `w* ∈ P°(Lambda_24(4)) ∩ Q^24`,
     exact integers `pCov, qCov` with `qCov > 0`, `qCov < pCov`, `2 * pCov ≤ 3 * qCov`
     (`1 < pCov / qCov ≤ 3/2 < 2`), and an exact constructive real covering radius
     `θ_cov ∈ [0, π/2]` attaining global covering minimax optimality over ALL `p : Fin 24 → CReal`,
     with `RealDichotomyClass (piDiv 3) θ_cov .classII_packRational_covDefect` (`θ_cov ∉ πℚ`).
  4. Honest Scope Boundary:
     This formalization proves unconditionally the spherical 11-design, exact polar-polytope
     rationality, global `CReal` spherical covering pi-defect of the 196,560-vector minimal shell
     `Lambda_24(4)`, and explicit 24×24 integral Cramer certificates for the deep-hole witness
     `qDeepHole` (`t_deep^2 = 2`, `θ_deep = π/4`) and Type-3 witness `qType3` (`t_T3^2 = 3/2`).
     It does NOT enumerate the ~1.197 × 10^21 facets of `conv(Lambda_24(4))` and does NOT
     formalize the Conway-Parker-Sloane 23-orbit classification of deep holes of the infinite
     Euclidean lattice `Lambda_24` (neither is needed for the minimal-shell spherical theorem).
-/

import LeechUnconditionalPiDefect.Co0Transitivity
import PiDichotomy.LeechDecoupling
import CoxeterPiDichotomy.PiDichotomyUpgrade

namespace LeechUnconditionalPiDefect

open TrigCReal
open PiDichotomy.Chebyshev
open PiDichotomy.Polytopes
open PiDichotomy.Leech
open CoxeterPiDichotomy.PiDichotomyUpgrade

/-! ## Section 1: Antipodality & Unconditional Spherical 11-Design of `leechShell` -/

theorem leechShell_isAntipodal : IsAntipodal leechShell := by
  intro v hv
  have hv' := (mem_leechShell_iff v).1 hv
  have hnegL : InLeech (fun i => -v i) := by
    rw [← negAuto_apply v]
    exact negAuto.preserves_inLeech v hv'.1
  have hnegN : normSqI (fun i => -v i) = 32 := by
    unfold normSqI
    rw [← negAuto_apply v, negAuto.preserves_dot v v hv'.1 hv'.1]
    exact hv'.2
  exact (mem_leechShell_iff (fun i => -v i)).2 ⟨hnegL, hnegN⟩

theorem leechShell_normSq_all : ∀ v ∈ leechShell, normSqI v = 32 :=
  fun v hv => ((mem_leechShell_iff v).1 hv).2

private theorem ringView_pow_neg_odd {α : Type} (rv : RingView α) (t : α) :
    ∀ m : Nat, rv.pow (rv.neg t) (2 * m + 1) = rv.neg (rv.pow t (2 * m + 1))
  | 0 => by
    change rv.mul rv.one (rv.neg t) = rv.neg (rv.mul rv.one t)
    rw [rv.one_mul, rv.one_mul]
  | m + 1 => by
    have hidx : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hidx]
    change rv.mul (rv.mul (rv.pow (rv.neg t) (2 * m + 1)) (rv.neg t)) (rv.neg t) =
      rv.neg (rv.mul (rv.mul (rv.pow t (2 * m + 1)) t) t)
    rw [ringView_pow_neg_odd rv t m]
    rw [rv.neg_mul_neg, rv.mul_neg]

private theorem intRingView_sumFinR_eq {n : Nat} (f : Fin n → Int) :
    intRingView.sumFinR f = sumFin f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [RingView.sumFinR, sumFin]
    change intRingView.sumFinR (fun i => f i.castSucc) + f (Fin.last k) =
      sumFin (fun i => f i.castSucc) + f (Fin.last k)
    rw [ih]

private theorem intRingView_pow_eq (x : Int) (n : Nat) :
    intRingView.pow x n = x ^ n := by
  induction n with
  | zero =>
    change (1 : Int) = x ^ 0
    rw [Int.pow_zero]
  | succ k ih =>
    simp only [RingView.pow, Int.pow_succ]
    change intRingView.pow x k * x = x ^ k * x
    rw [ih]

private theorem int_pow2 (x : Int) : x * x = x ^ 2 := by
  rw [Int.pow_succ, Int.pow_one]

private theorem int_pow_add2 (x : Int) (n : Nat) : x ^ n * (x * x) = x ^ (n + 2) := by
  rw [← Int.mul_assoc, ← Int.pow_succ, ← Int.pow_succ]

private theorem creal_mul_le_mul_of_nonneg_left {c a b : CReal}
    (hc : (0 : CReal) ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have hba : (0 : CReal) ≤ b - a := creal_sub_nonneg_iff.mpr hab
  have hm := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hc (CReal.le_refl 0) hba
  rw [CReal.zero_mul, CReal.sub_eq_add_neg, CReal.mul_add, CReal.mul_neg, ← CReal.sub_eq_add_neg] at hm
  exact creal_sub_nonneg_iff.mp hm

private theorem ringView_dotR_neg_int {α : Type} (rv : RingView α)
    (x : Fin 24 → α) (v : Fin 24 → Int) :
    rv.dotR x (fun i => rv.ofInt (-v i)) = rv.neg (rv.dotR x (fun i => rv.ofInt (v i))) := by
  unfold RingView.dotR
  rw [← rv.sumFinR_neg]
  apply rv.sumFinR_congr
  intro i
  dsimp only
  rw [rv.ofInt_neg, rv.mul_neg]

/-- All odd moments of `leechShell` vanish identically (`S + S = 0`) over any `RingView α`. -/
theorem leechShell_odd_moment_twice_zero {α : Type} (rv : RingView α)
    (x : Fin 24 → α) (m : Nat) :
    let S := rv.sumListR leechShell (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (v i))) (2 * m + 1))
    rv.add S S = rv.zero := by
  intro S
  have hanti := leechShell_antipodal_sumListR rv
    (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (v i))) (2 * m + 1))
  dsimp only at hanti
  have hneg : rv.sumListR leechShell
      (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (-v i))) (2 * m + 1)) = rv.neg S := by
    dsimp only [S]
    rw [← rv.sumListR_neg]
    apply rv.sumListR_congr
    intro v _
    rw [ringView_dotR_neg_int, ringView_pow_neg_odd]
  have hSeq : S = rv.neg S := by
    dsimp only [S]
    exact hanti.symm.trans hneg
  calc rv.add S S
      = rv.add S (rv.neg S) := congrArg (rv.add S) hSeq
    _ = rv.zero := rv.add_neg_cancel S

theorem leechShell_odd_moment_int (x : Fin 24 → Int) (m : Nat) :
    sumList leechShell (fun v => (dotI x v) ^ (2 * m + 1)) = 0 := by
  have h := leechShell_odd_moment_twice_zero intRingView x m
  have hconv : intRingView.sumListR leechShell
      (fun v => intRingView.pow (intRingView.dotR x (fun i => intRingView.ofInt (v i))) (2 * m + 1)) =
      sumList leechShell (fun v => (dotI x v) ^ (2 * m + 1)) := by
    rw [intRingView_sumListR_eq]
    apply sumList_congr
    intro v _
    have hdot : intRingView.dotR x (fun i => intRingView.ofInt (v i)) = dotI x v := by
      unfold RingView.dotR dotI
      exact intRingView_sumFinR_eq _
    rw [hdot, intRingView_pow_eq]
  rw [hconv] at h
  change sumList leechShell (fun v => (dotI x v) ^ (2 * m + 1)) +
    sumList leechShell (fun v => (dotI x v) ^ (2 * m + 1)) = 0 at h
  omega

theorem leechShell_odd_moment_rat (x : Fin 24 → RatQ) (m : Nat) :
    sumListQ leechShell (fun v => ratQRingView.pow (dotQI x v) (2 * m + 1)) = 0 := by
  have h := leechShell_odd_moment_twice_zero ratQRingView x m
  change sumListQ leechShell (fun v => ratQRingView.pow (dotQI x v) (2 * m + 1)) +
    sumListQ leechShell (fun v => ratQRingView.pow (dotQI x v) (2 * m + 1)) = 0 at h
  let S := sumListQ leechShell (fun v => ratQRingView.pow (dotQI x v) (2 * m + 1))
  have h2 : RatQ.ofInt 2 * S = 0 := by
    have h2def : RatQ.ofInt 2 = (1 : RatQ) + 1 := by decide
    rw [h2def, RatQ.add_mul, RatQ.one_mul]
    exact h
  have hinv := congrArg (fun z => RatQ.inv (RatQ.ofInt 2) * z) h2
  rw [← RatQ.mul_assoc, RatQ.inv_mul_cancel (RatQ.ofInt_ne_zero (by decide)),
      RatQ.one_mul, RatQ.mul_zero] at hinv
  exact hinv

theorem leechShell_odd_moment_creal (x : Fin 24 → CReal) (m : Nat) :
    sumListC leechShell (fun v => crealRingView.pow (dotCI x v) (2 * m + 1)) = 0 := by
  have h := leechShell_odd_moment_twice_zero crealRingView x m
  change sumListC leechShell (fun v => crealRingView.pow (dotCI x v) (2 * m + 1)) +
    sumListC leechShell (fun v => crealRingView.pow (dotCI x v) (2 * m + 1)) = 0 at h
  let S := sumListC leechShell (fun v => crealRingView.pow (dotCI x v) (2 * m + 1))
  have h2 : CReal.ofRat (RatQ.ofInt 2) * S = 0 := by
    have h2def : CReal.ofRat (RatQ.ofInt 2) = (1 : CReal) + 1 := by
      have : RatQ.ofInt 2 = (1 : RatQ) + 1 := by decide
      rw [this, CReal.ofRat_add]; rfl
    rw [h2def, CReal.add_mul, CReal.one_mul]
    exact h
  have hinv := congrArg (fun z => CReal.ofRat (RatQ.inv (RatQ.ofInt 2)) * z) h2
  rw [← CReal.mul_assoc, ← CReal.ofRat_mul,
      RatQ.inv_mul_cancel (RatQ.ofInt_ne_zero (by decide)), CReal.mul_zero] at hinv
  change (1 : CReal) * S = 0 at hinv
  rwa [CReal.one_mul] at hinv

/-- **Unconditional Spherical 11-Design Theorem for `Lambda_24(4)` over ANY `RingView α`:**
    all even moments `k = 1..5` (degrees 2, 4, 6, 8, 10) match `S^23` for every `x : Fin 24 → α`,
    all odd moments `2m + 1` satisfy `S + S = 0`, and degree 12 (`k = 6`) strictly fails
    (`leechShell_pair6_ne`). -/
theorem leech_shell_11design_ring {α : Type} (rv : RingView α) (x : Fin 24 → α) :
    (rv.mul (rv.ofInt (pochhammerEven 24 1))
      (rv.sumListR leechShell (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (v i))) 2)) =
     rv.mul (rv.ofInt (doubleFact 1 * (leechShell.length : Int) * (32 : Int) ^ 1))
      (rv.pow (rv.normSqR x) 1)) ∧
    (rv.mul (rv.ofInt (pochhammerEven 24 2))
      (rv.sumListR leechShell (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (v i))) 4)) =
     rv.mul (rv.ofInt (doubleFact 2 * (leechShell.length : Int) * (32 : Int) ^ 2))
      (rv.pow (rv.normSqR x) 2)) ∧
    (rv.mul (rv.ofInt (pochhammerEven 24 3))
      (rv.sumListR leechShell (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (v i))) 6)) =
     rv.mul (rv.ofInt (doubleFact 3 * (leechShell.length : Int) * (32 : Int) ^ 3))
      (rv.pow (rv.normSqR x) 3)) ∧
    (rv.mul (rv.ofInt (pochhammerEven 24 4))
      (rv.sumListR leechShell (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (v i))) 8)) =
     rv.mul (rv.ofInt (doubleFact 4 * (leechShell.length : Int) * (32 : Int) ^ 4))
      (rv.pow (rv.normSqR x) 4)) ∧
    (rv.mul (rv.ofInt (pochhammerEven 24 5))
      (rv.sumListR leechShell (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (v i))) 10)) =
     rv.mul (rv.ofInt (doubleFact 5 * (leechShell.length : Int) * (32 : Int) ^ 5))
      (rv.pow (rv.normSqR x) 5)) ∧
    (∀ m : Nat,
      let S := rv.sumListR leechShell (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (v i))) (2 * m + 1))
      rv.add S S = rv.zero) :=
  ⟨rv.sidelnikov_moment_eq_ring (d := 24) (k := 1) (R := 32) leechShell_normSq_all leechShell_pair1 x,
   rv.sidelnikov_moment_eq_ring (d := 24) (k := 2) (R := 32) leechShell_normSq_all leechShell_pair2 x,
   rv.sidelnikov_moment_eq_ring (d := 24) (k := 3) (R := 32) leechShell_normSq_all leechShell_pair3 x,
   rv.sidelnikov_moment_eq_ring (d := 24) (k := 4) (R := 32) leechShell_normSq_all leechShell_pair4 x,
   rv.sidelnikov_moment_eq_ring (d := 24) (k := 5) (R := 32) leechShell_normSq_all leechShell_pair5 x,
   fun m => leechShell_odd_moment_twice_zero rv x m⟩

/-! ## Section 2: Unconditional Discharge of `hdesign` in `PiDichotomy` & `CoxeterPiDichotomy` -/

private theorem foldl_add_map_eq_sumList {β : Type} (f : β → Int) (h : Int → Int) :
    ∀ (xs : List β) (init : Int),
      (xs.map f).foldl (fun acc a => acc + h a) init = init + sumList xs (fun v => h (f v))
  | [], init => by simp [sumList]
  | x :: rest, init => by
    simp only [List.map_cons, List.foldl_cons, sumList]
    rw [foldl_add_map_eq_sumList f h rest (init + h (f x))]
    omega

private theorem sumCertExpanded_map_eq_sumList {β : Type} (b : Int) (xs : List β) (f : β → Int) :
    sumCertExpanded b (xs.map f) = sumList xs (fun v => certPolyExpanded (f v) b) := by
  unfold sumCertExpanded
  rw [foldl_add_map_eq_sumList f (fun a => certPolyExpanded a b) xs 0, Int.zero_add]

private theorem certPolyExpanded_split_even_odd (a b : Int) :
    certPolyExpanded a b =
      (800 * a ^ 9 - 272 * a ^ 7 * b ^ 2 + 18 * a ^ 5 * b ^ 4) +
      b * intRingView.certEvenG (a * a) (b * b) := by
  unfold certPolyExpanded
  have hceg : intRingView.certEvenG (a * a) (b * b) =
      560 * ((((a * a) * (a * a)) * (a * a)) * (a * a)) +
        -(232 * ((((a * a) * (a * a)) * (a * a)) * (b * b))) +
      27 * (((a * a) * (a * a)) * ((b * b) * (b * b))) +
        -((a * a) * (((b * b) * (b * b)) * (b * b))) := rfl
  rw [hceg]
  have ha2 : a * a = a ^ 2 := int_pow2 a
  have ha4 : (a * a) * (a * a) = a ^ 4 :=
    (congrArg (· * (a * a)) ha2).trans (int_pow_add2 a 2)
  have ha6 : ((a * a) * (a * a)) * (a * a) = a ^ 6 := by rw [ha4, int_pow_add2]
  have ha8 : (((a * a) * (a * a)) * (a * a)) * (a * a) = a ^ 8 := by rw [ha6, int_pow_add2]
  have hb2 : b * b = b ^ 2 := int_pow2 b
  have hb3 : b * (b * b) = b ^ 3 := by rw [Int.mul_comm b, hb2, ← Int.pow_succ]
  have hb4 : (b * b) * (b * b) = b ^ 4 :=
    (congrArg (· * (b * b)) hb2).trans (int_pow_add2 b 2)
  have hb5 : b * ((b * b) * (b * b)) = b ^ 5 := by rw [Int.mul_comm b, hb4, ← Int.pow_succ]
  have hb6 : ((b * b) * (b * b)) * (b * b) = b ^ 6 := by rw [hb4, int_pow_add2]
  have hb7 : b * (((b * b) * (b * b)) * (b * b)) = b ^ 7 := by rw [Int.mul_comm b, hb6, ← Int.pow_succ]
  rw [ha8, ha6, ha4, ha2]
  have hmul : b * (560 * a ^ 8 + -(232 * (a ^ 6 * (b * b))) +
      27 * (a ^ 4 * ((b * b) * (b * b))) + -(a ^ 2 * (((b * b) * (b * b)) * (b * b)))) =
      560 * a ^ 8 * b - 232 * a ^ 6 * b ^ 3 + 27 * a ^ 4 * b ^ 5 - a ^ 2 * b ^ 7 := by
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_neg, Int.mul_neg]
    have t1 : b * (560 * a ^ 8) = 560 * a ^ 8 * b := by rw [Int.mul_comm]
    have t2 : b * (232 * (a ^ 6 * (b * b))) = 232 * a ^ 6 * b ^ 3 := by
      calc b * (232 * (a ^ 6 * (b * b)))
          = 232 * a ^ 6 * (b * (b * b)) := by ac_rfl
        _ = 232 * a ^ 6 * b ^ 3 := by rw [hb3]
    have t3 : b * (27 * (a ^ 4 * ((b * b) * (b * b)))) = 27 * a ^ 4 * b ^ 5 := by
      calc b * (27 * (a ^ 4 * ((b * b) * (b * b))))
          = 27 * a ^ 4 * (b * ((b * b) * (b * b))) := by ac_rfl
        _ = 27 * a ^ 4 * b ^ 5 := by rw [hb5]
    have t4 : b * (a ^ 2 * (((b * b) * (b * b)) * (b * b))) = a ^ 2 * b ^ 7 := by
      calc b * (a ^ 2 * (((b * b) * (b * b)) * (b * b)))
          = a ^ 2 * (b * (((b * b) * (b * b)) * (b * b))) := by ac_rfl
        _ = a ^ 2 * b ^ 7 := by rw [hb7]
    rw [t1, t2, t3, t4]
    omega
  rw [hmul]
  omega

private theorem sumList_add_int {β : Type} (l : List β) (f g : β → Int) :
    sumList l (fun v => f v + g v) = sumList l f + sumList l g := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih]; omega

private theorem sumList_sub_int {β : Type} (l : List β) (f g : β → Int) :
    sumList l (fun v => f v - g v) = sumList l f - sumList l g := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih]; omega

private theorem sumList_mul_left_int {β : Type} (l : List β) (c : Int) (f : β → Int) :
    sumList l (fun v => c * f v) = c * sumList l f := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.mul_add]

private theorem sumList_mul_right_int {β : Type} (l : List β) (f : β → Int) (c : Int) :
    sumList l (fun v => f v * c) = sumList l f * c := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.add_mul]

/-- **Unconditional Discharge of `hdesign`:**
    For EVERY `wInt : Fin 24 → Int` and `b : Int` with `b * b = 32 * ‖wInt‖^2`,
    the degree-9 certificate sum over the full 196,560-vector `leechShell` satisfies
    the exact `S^23` moment equation required by `PiDichotomy` and `CoxeterPiDichotomy`. -/
theorem leech_conditional_hdesign_discharged (wInt : Fin 24 → Int) (b : Int)
    (hb2 : b * b = 32 * normSqI wInt) :
    momentL * sumCertExpanded b (leechShell.map (fun v => dotI wInt v)) =
      ((leechShell.map (fun v => dotI wInt v)).length : Int) * b ^ 9 *
        certPolySphereExpectationScaled := by
  rw [List.length_map, sumCertExpanded_map_eq_sumList]
  have hsplit : sumList leechShell (fun v => certPolyExpanded (dotI wInt v) b) =
      sumList leechShell (fun v =>
        800 * (dotI wInt v) ^ 9 - 272 * (dotI wInt v) ^ 7 * b ^ 2 +
          18 * (dotI wInt v) ^ 5 * b ^ 4) +
      b * sumList leechShell (fun v => intRingView.certEvenG (dotI wInt v * dotI wInt v) (b * b)) := by
    rw [← sumList_mul_left_int, ← sumList_add_int]
    apply sumList_congr
    intro v _
    exact certPolyExpanded_split_even_odd (dotI wInt v) b
  have hodd : sumList leechShell (fun v =>
      800 * (dotI wInt v) ^ 9 - 272 * (dotI wInt v) ^ 7 * b ^ 2 +
        18 * (dotI wInt v) ^ 5 * b ^ 4) = 0 := by
    rw [sumList_add_int, sumList_sub_int]
    rw [sumList_mul_left_int, sumList_mul_right_int, sumList_mul_left_int,
        sumList_mul_right_int, sumList_mul_left_int]
    have ho9 : sumList leechShell (fun v => (dotI wInt v) ^ 9) = 0 :=
      leechShell_odd_moment_int wInt 4
    have ho7 : sumList leechShell (fun v => (dotI wInt v) ^ 7) = 0 :=
      leechShell_odd_moment_int wInt 3
    have ho5 : sumList leechShell (fun v => (dotI wInt v) ^ 5) = 0 :=
      leechShell_odd_moment_int wInt 2
    rw [ho9, ho7, ho5]
    omega
  rw [hsplit, hodd, Int.zero_add]
  have heven := design8_S23_certEvenG_sum_ring intRingView leechShell_normSq_all
    leechShell_pair1 leechShell_pair2 leechShell_pair3 leechShell_pair4 wInt
  have hnorm_eq : intRingView.normSqR wInt = normSqI wInt := by
    unfold RingView.normSqR RingView.dotR normSqI dotI
    exact intRingView_sumFinR_eq _
  have hsum_eq : intRingView.sumListR leechShell (fun v =>
      let t := intRingView.dotR wInt (fun i => intRingView.ofInt (v i))
      intRingView.certEvenG (intRingView.mul t t) (intRingView.mul (intRingView.ofInt 32) (intRingView.normSqR wInt))) =
      sumList leechShell (fun v => intRingView.certEvenG (dotI wInt v * dotI wInt v) (b * b)) := by
    rw [intRingView_sumListR_eq]
    apply sumList_congr
    intro v _
    have hdot : intRingView.dotR wInt (fun i => intRingView.ofInt (v i)) = dotI wInt v := by
      unfold RingView.dotR dotI; exact intRingView_sumFinR_eq _
    change intRingView.certEvenG
      (intRingView.dotR wInt (fun i => intRingView.ofInt (v i)) *
        intRingView.dotR wInt (fun i => intRingView.ofInt (v i)))
      (32 * intRingView.normSqR wInt) = _
    rw [hdot, hnorm_eq, ← hb2]
  have heven' : (524160 : Int) * sumList leechShell
      (fun v => intRingView.certEvenG (dotI wInt v * dotI wInt v) (b * b)) =
      600 * (leechShell.length : Int) * (((b * b) * (b * b)) * ((b * b) * (b * b))) := by
    change (524160 : Int) * intRingView.sumListR leechShell (fun v =>
        let t := intRingView.dotR wInt (fun i => intRingView.ofInt (v i))
        intRingView.certEvenG (intRingView.mul t t) (intRingView.mul (intRingView.ofInt 32) (intRingView.normSqR wInt))) =
      (600 * (leechShell.length : Int)) *
        (((32 * intRingView.normSqR wInt) * (32 * intRingView.normSqR wInt)) *
         ((32 * intRingView.normSqR wInt) * (32 * intRingView.normSqR wInt))) at heven
    rw [hsum_eq, hnorm_eq, ← hb2] at heven
    exact heven
  have hb8 : ((b * b) * (b * b)) * ((b * b) * (b * b)) = b ^ 8 := by
    have h2 : b * b = b ^ 2 := int_pow2 b
    have h4 : (b * b) * (b * b) = b ^ 4 :=
      (congrArg (· * (b * b)) h2).trans (int_pow_add2 b 2)
    have h6 : b ^ 4 * (b * b) = b ^ 6 := int_pow_add2 b 4
    calc ((b * b) * (b * b)) * ((b * b) * (b * b))
        = b ^ 4 * ((b * b) * (b * b)) := by rw [h4]
      _ = (b ^ 4 * (b * b)) * (b * b) := (Int.mul_assoc _ _ _).symm
      _ = b ^ 6 * (b * b) := by rw [h6]
      _ = b ^ 8 := int_pow_add2 b 6
  rw [hb8] at heven'
  have h15 : (15 : Int) * (momentL * (b * sumList leechShell
      (fun v => intRingView.certEvenG (dotI wInt v * dotI wInt v) (b * b)))) =
      (15 : Int) * ((leechShell.length : Int) * b ^ 9 * certPolySphereExpectationScaled) := by
    have hc1 : (15 : Int) * momentL = 32 * 524160 := rfl
    have hc2 : (32 : Int) * 600 = 15 * certPolySphereExpectationScaled := rfl
    have hb9 : b * b ^ 8 = b ^ 9 := by rw [Int.mul_comm, ← Int.pow_succ]
    calc (15 : Int) * (momentL * (b * sumList leechShell
            (fun v => intRingView.certEvenG (dotI wInt v * dotI wInt v) (b * b))))
        = (32 * b) * (524160 * sumList leechShell
            (fun v => intRingView.certEvenG (dotI wInt v * dotI wInt v) (b * b))) := by
            rw [← Int.mul_assoc, hc1]; ac_rfl
      _ = (32 * b) * (600 * (leechShell.length : Int) * b ^ 8) := by rw [heven']
      _ = (32 * 600) * ((leechShell.length : Int) * (b * b ^ 8)) := by ac_rfl
      _ = (15 * certPolySphereExpectationScaled) * ((leechShell.length : Int) * b ^ 9) := by
            rw [hc2, hb9]
      _ = (15 : Int) * ((leechShell.length : Int) * b ^ 9 * certPolySphereExpectationScaled) := by
            ac_rfl
  omega

/-- Direct corollary: `PiDichotomy.Leech.leech_conditional_spherical_pi_defect` with
    `hdesign` and `hne` unconditionally discharged for every `wInt` with `b^2 = 32 ‖wInt‖^2`. -/
theorem leech_conditional_spherical_pi_defect_hdesign_discharged
    (wInt : Fin 24 → Int) (b : Int) (hb : b > 0) (hb2 : b * b = 32 * normSqI wInt)
    (c : Int) (hmax : ∀ v ∈ leechShell, dotI wInt v ≤ c)
    (pNum q : Int) (hq : q > 0) (hrat : pNum * (b * b) = 4 * (c * c) * q)
    (hhi : 2 * pNum ≤ 3 * q) :
    HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat pNum q)
      .classII_packRational_covDefect := by
  apply leech_conditional_spherical_pi_defect b hb (leechShell.map (fun v => dotI wInt v))
  · rw [List.length_map, leechShell_length]; decide
  · exact leech_conditional_hdesign_discharged wInt b hb2
  · intro a ha
    rcases List.mem_map.mp ha with ⟨v, hv, rfl⟩
    exact hmax v hv
  · exact hq
  · exact hrat
  · exact hhi

/-- Direct corollary: `CoxeterPiDichotomy.PiDichotomyUpgrade.leech_conditional_spherical_creal_pi_defect`
    with `hdesign` and `hne` unconditionally discharged for every `wInt` with `b^2 = 32 ‖wInt‖^2`. -/
theorem leech_conditional_spherical_creal_pi_defect_hdesign_discharged
    (wInt : Fin 24 → Int) (b : Int) (hb : b > 0) (hb2 : b * b = 32 * normSqI wInt)
    (c : Int) (hmax : ∀ v ∈ leechShell, dotI wInt v ≤ c)
    (pNum q : Int) (hq : q > 0) (hrat : pNum * (b * b) = 4 * (c * c) * q)
    (hhi : 2 * pNum ≤ 3 * q)
    (θ_cov : CReal) (h0 : (0 : CReal) ≤ θ_cov) (hpi : θ_cov ≤ piCReal)
    (hcos : CReal.ofRat (RatQ.ofInt q) * (4 * cosCReal θ_cov * cosCReal θ_cov) =
      CReal.ofRat (RatQ.ofInt pNum)) :
    RealDichotomyClass (piDiv 3) θ_cov .classII_packRational_covDefect := by
  apply leech_conditional_spherical_creal_pi_defect b hb (leechShell.map (fun v => dotI wInt v))
  · rw [List.length_map, leechShell_length]; decide
  · exact leech_conditional_hdesign_discharged wInt b hb2
  · intro a ha
    rcases List.mem_map.mp ha with ⟨v, hv, rfl⟩
    exact hmax v hv
  · exact hq
  · exact hrat
  · exact hhi
  · exact h0
  · exact hpi
  · exact hcos

/-! ## Section 3: Unconditional Global `CReal` Polar-Polytope Max & Homogeneous Covering Bound -/

/-- **Unconditional Global Polar-Polytope Rationality & Bounds for `Lambda_24(4)`:**
    There exists an exact rational extreme point `w* ∈ P°(leechShell) ∩ Q^24` globally
    maximizing `‖q‖^2` over ALL `q : Fin 24 → RatQ` and ALL `q : Fin 24 → CReal` in
    `P°(leechShell)`, with exact bounds `1/12 ≤ ‖w*‖^2 < 1/8` (`1 < t_cov^2 ≤ 3/2`). -/
theorem leech_polar_max_unconditional :
    ∃ wstar : Fin 24 → RatQ,
      InPolarQ leechShell wstar ∧
      (∀ q : Fin 24 → RatQ, InPolarQ leechShell q → normSqQ q ≤ normSqQ wstar) ∧
      (∀ q : Fin 24 → CReal, InPolarC leechShell q → normSqC q ≤ CReal.ofRat (normSqQ wstar)) ∧
      RatQ.ofInt 1 / RatQ.ofInt 12 ≤ normSqQ wstar ∧
      RatQ.ofInt 8 * normSqQ wstar < 1 := by
  rcases polar_max_is_rational leechShell_isAntipodal leechShell_spansQ with ⟨wstar, hwpol, hwmaxQ⟩
  have hwmaxC : ∀ q : Fin 24 → CReal, InPolarC leechShell q → normSqC q ≤ CReal.ofRat (normSqQ wstar) :=
    polar_max_extends_to_creal (normSqQ_nonneg wstar) hwmaxQ
  have hlo : RatQ.ofInt 1 / RatQ.ofInt 12 ≤ normSqQ wstar := by
    rw [← normSqQ_qType3]
    exact hwmaxQ qType3 qType3_inPolarQ
  have hhi : RatQ.ofInt 8 * normSqQ wstar < 1 :=
    design8_S23_polar_normSq_lt_one_eighth_rat
      (by rw [leechShell_length]; decide)
      leechShell_normSq_all
      leechShell_pair1 leechShell_pair2 leechShell_pair3 leechShell_pair4
      wstar hwpol
  exact ⟨wstar, hwpol, hwmaxQ, hwmaxC, hlo, hhi⟩

private theorem dotCI_smul {d : Nat} (s : CReal) (p : Fin d → CReal) (v : Fin d → Int) :
    dotCI (fun i => s * p i) v = s * dotCI p v := by
  unfold dotCI dotC RingView.dotR
  change crealRingView.sumFinR (fun i => (s * p i) * CReal.ofRat (RatQ.ofInt (v i))) =
    crealRingView.mul s (crealRingView.sumFinR (fun i => p i * CReal.ofRat (RatQ.ofInt (v i))))
  rw [← crealRingView.sumFinR_mul_left]
  exact crealRingView.sumFinR_congr (fun i => CReal.mul_assoc s (p i) _)

private theorem normSqC_smul {d : Nat} (s : CReal) (p : Fin d → CReal) :
    normSqC (fun i => s * p i) = (s * s) * normSqC p := by
  unfold normSqC RingView.normSqR RingView.dotR
  change crealRingView.sumFinR (fun i => (s * p i) * (s * p i)) =
    crealRingView.mul (s * s) (crealRingView.sumFinR (fun i => p i * p i))
  rw [← crealRingView.sumFinR_mul_left]
  apply crealRingView.sumFinR_congr
  intro i
  calc (s * p i) * (s * p i)
      = s * (p i * (s * p i)) := CReal.mul_assoc s (p i) _
    _ = s * (s * (p i * p i)) := by rw [CReal.mul_left_comm (p i) s (p i)]
    _ = (s * s) * (p i * p i) := (CReal.mul_assoc s s _).symm

/-- Homogeneous `CReal` polar scaling (zero `CReal.inv`, zero `Classical.choice`):
    if `W ≥ 0` bounds `‖q‖^2` over all `q ∈ P°(X) ⊂ CReal^d`, then for EVERY `p : Fin d → CReal`
    and EVERY `c : CReal` with `0 ≤ c` satisfying `∀ v ∈ X, -c ≤ ⟨p, v⟩ ≤ c`,
    we have `‖p‖^2 ≤ W * c^2`. -/
theorem polar_bound_homogeneous_creal {d : Nat} {X : List (Fin d → Int)} {W : RatQ}
    (hWnn : (0 : RatQ) ≤ W)
    (hmaxC : ∀ q : Fin d → CReal, InPolarC X q → normSqC q ≤ CReal.ofRat W)
    (p : Fin d → CReal) (c : CReal) (hc0 : (0 : CReal) ≤ c)
    (hbound : ∀ v ∈ X, -c ≤ dotCI p v ∧ dotCI p v ≤ c) :
    normSqC p ≤ CReal.ofRat W * (c * c) := by
  rcases fin_creal_approx 1 (fun _ => c) 0 with ⟨a0, ha0⟩
  let B : RatQ := a0 ⟨0, by decide⟩ + RatQ.invNat 1
  have hc_le_B : c ≤ CReal.ofRat B := (ha0 ⟨0, by decide⟩).2
  have hB_nn : (0 : RatQ) ≤ B := CReal.ofRat_le_ofRat.mp (CReal.le_trans hc0 hc_le_B)
  let Cconst : RatQ := W * (RatQ.ofInt 6 * B + RatQ.ofInt 9)
  have hCnn : (0 : RatQ) ≤ Cconst := by
    have h6B : (0 : RatQ) ≤ RatQ.ofInt 6 * B + RatQ.ofInt 9 := by
      have := RatQ.add_le_add
        (RatQ.mul_nonneg (by decide : (0 : RatQ) ≤ RatQ.ofInt 6) hB_nn)
        (by decide : (0 : RatQ) ≤ RatQ.ofInt 9)
      rwa [RatQ.add_zero] at this
    exact RatQ.mul_nonneg hWnn h6B
  apply creal_le_of_forall_add_invNat hCnn
  intro k
  let ε : RatQ := RatQ.invNat (k + 1)
  have hε_pos : (0 : RatQ) < ε := RatQ.invNat_pos (Nat.succ_pos k)
  have hε_nn : (0 : RatQ) ≤ ε := RatQ.le_of_lt hε_pos
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [RatQ.invNat_eq_one_div (k + 1) (Nat.succ_pos k),
        RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos k)), RatQ.one_mul]
    show RatQ.ofNat 1 ≤ RatQ.ofNat (k + 1)
    exact RatQ.ofNat_le_ofNat (Nat.succ_le_succ (Nat.zero_le k))
  rcases fin_creal_approx 1 (fun _ => c) k with ⟨ak, hak⟩
  let r : RatQ := ak ⟨0, by decide⟩ + ε
  have hc_le_r : c ≤ CReal.ofRat r := (hak ⟨0, by decide⟩).2
  let r' : RatQ := r + ε
  have hr'_pos : (0 : RatQ) < r' := by
    have hr_nn : (0 : RatQ) ≤ r := CReal.ofRat_le_ofRat.mp (CReal.le_trans hc0 hc_le_r)
    have h1 := RatQ.add_le_add_left hr_nn ε
    rw [RatQ.add_zero, RatQ.add_comm] at h1
    exact RatQ.lt_of_lt_of_le hε_pos h1
  have hr'_nn : (0 : RatQ) ≤ r' := RatQ.le_of_lt hr'_pos
  have hr'_ne : r' ≠ 0 := fun hz => by
    rw [hz] at hr'_pos
    exact ((RatQ.lt_iff_le_not_le 0 0).mp hr'_pos).2 (RatQ.le_refl 0)
  have hinv_nn : (0 : RatQ) ≤ RatQ.inv r' := RatQ.le_of_lt (RatQ.inv_pos hr'_pos)
  have hc_le_r' : c ≤ CReal.ofRat r' := by
    apply CReal.le_trans hc_le_r
    apply CReal.ofRat_le_ofRat.mpr
    have := RatQ.add_le_add_left hε_nn r
    rwa [RatQ.add_zero] at this
  have hr'_le_c3ε : CReal.ofRat r' ≤ c + CReal.ofRat (RatQ.ofInt 3 * ε) := by
    have hlo := (hak ⟨0, by decide⟩).1
    have hadd := creal_add_le_add hlo (CReal.le_refl (CReal.ofRat (RatQ.ofInt 3 * ε)))
    rw [← CReal.ofRat_add] at hadd
    have hident : (ak ⟨0, by decide⟩ - ε) + RatQ.ofInt 3 * ε = r' := by
      dsimp only [r', r]
      have h3 : RatQ.ofInt 3 = (1 : RatQ) + 1 + 1 := by decide
      rw [h3, RatQ.add_mul, RatQ.add_mul, RatQ.one_mul]
      rw [RatQ.sub_eq_add_neg, RatQ.add_assoc (ak ⟨0, by decide⟩),
          ← RatQ.add_assoc (-ε) (ε + ε) ε, ← RatQ.add_assoc (-ε) ε ε,
          RatQ.neg_add_cancel, RatQ.zero_add, ← RatQ.add_assoc]
    rwa [hident] at hadd
  -- Scale `p` into `P°(X)` via `1 / r' > 0`
  let q : Fin d → CReal := fun i => CReal.ofRat (RatQ.inv r') * p i
  have hqpol : InPolarC X q := by
    intro v hv
    have hbv := hbound v hv
    have hlo_v : -CReal.ofRat r' ≤ dotCI p v := CReal.le_trans (creal_neg_le_neg hc_le_r') hbv.1
    have hhi_v : dotCI p v ≤ CReal.ofRat r' := CReal.le_trans hbv.2 hc_le_r'
    have hinv_c_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.inv r') := CReal.ofRat_le_ofRat.mpr hinv_nn
    rw [dotCI_smul]
    constructor
    · have h1 := creal_mul_le_mul_of_nonneg_left hinv_c_nn hlo_v
      rw [CReal.mul_neg, ← CReal.ofRat_mul, RatQ.inv_mul_cancel hr'_ne] at h1
      exact h1
    · have h1 := creal_mul_le_mul_of_nonneg_left hinv_c_nn hhi_v
      rw [← CReal.ofRat_mul, RatQ.inv_mul_cancel hr'_ne] at h1
      exact h1
  have hqnorm := hmaxC q hqpol
  rw [normSqC_smul] at hqnorm
  have hr2_nn : (0 : CReal) ≤ CReal.ofRat (r' * r') :=
    CReal.ofRat_le_ofRat.mpr (RatQ.mul_nonneg hr'_nn hr'_nn)
  have hmul := creal_mul_le_mul_of_nonneg_left hr2_nn hqnorm
  have hcancel : CReal.ofRat (r' * r') *
      (CReal.ofRat (RatQ.inv r') * CReal.ofRat (RatQ.inv r')) = (1 : CReal) := by
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]
    have hq1 : (r' * r') * (RatQ.inv r' * RatQ.inv r') = (1 : RatQ) := by
      calc (r' * r') * (RatQ.inv r' * RatQ.inv r')
          = (r' * RatQ.inv r') * (r' * RatQ.inv r') := by
              rw [RatQ.mul_assoc r' r', RatQ.mul_left_comm r' (RatQ.inv r'), ← RatQ.mul_assoc]
        _ = 1 * 1 := by rw [RatQ.mul_inv_cancel hr'_ne]
        _ = 1 := RatQ.one_mul 1
    rw [hq1]; rfl
  rw [← CReal.mul_assoc, hcancel, CReal.one_mul] at hmul
  -- Bound `r'^2 ≤ c^2 + (6 B + 9) ε`
  have hr'sq_le : CReal.ofRat (r' * r') ≤
      c * c + CReal.ofRat ((RatQ.ofInt 6 * B + RatQ.ofInt 9) * ε) := by
    rw [CReal.ofRat_mul]
    have h3ε_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt 3 * ε) :=
      CReal.ofRat_le_ofRat.mpr (RatQ.mul_nonneg (by decide) hε_nn)
    have hc3ε_nn : (0 : CReal) ≤ c + CReal.ofRat (RatQ.ofInt 3 * ε) := by
      have := creal_add_le_add hc0 h3ε_nn; rwa [CReal.add_zero] at this
    have hr'_c_nn : (0 : CReal) ≤ CReal.ofRat r' := CReal.ofRat_le_ofRat.mpr hr'_nn
    have hsq := creal_mul_le_mul_of_nonneg hr'_c_nn hr'_le_c3ε hr'_c_nn hr'_le_c3ε
    have hexp : (c + CReal.ofRat (RatQ.ofInt 3 * ε)) * (c + CReal.ofRat (RatQ.ofInt 3 * ε)) =
        c * c + (CReal.ofRat (RatQ.ofInt 6 * ε) * c + CReal.ofRat (RatQ.ofInt 9 * (ε * ε))) := by
      rw [CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.mul_comm c (CReal.ofRat (RatQ.ofInt 3 * ε))]
      rw [CReal.add_assoc, ← CReal.add_assoc (CReal.ofRat (RatQ.ofInt 3 * ε) * c)]
      rw [← CReal.add_mul, ← CReal.ofRat_add, ← RatQ.add_mul, ← CReal.ofRat_mul]
      have h33 : RatQ.ofInt 3 + RatQ.ofInt 3 = RatQ.ofInt 6 := by decide
      have h9 : (RatQ.ofInt 3 * ε) * (RatQ.ofInt 3 * ε) = RatQ.ofInt 9 * (ε * ε) := by
        have h39 : RatQ.ofInt 3 * RatQ.ofInt 3 = RatQ.ofInt 9 := by decide
        calc (RatQ.ofInt 3 * ε) * (RatQ.ofInt 3 * ε)
            = (RatQ.ofInt 3 * RatQ.ofInt 3) * (ε * ε) := by
                rw [RatQ.mul_assoc, RatQ.mul_left_comm ε (RatQ.ofInt 3), ← RatQ.mul_assoc]
          _ = RatQ.ofInt 9 * (ε * ε) := by rw [h39]
      rw [h33, h9]
    rw [hexp] at hsq
    apply CReal.le_trans hsq
    apply creal_add_le_add (CReal.le_refl (c * c))
    have ht1 : CReal.ofRat (RatQ.ofInt 6 * ε) * c ≤ CReal.ofRat (RatQ.ofInt 6 * B * ε) := by
      have h6ε_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt 6 * ε) :=
        CReal.ofRat_le_ofRat.mpr (RatQ.mul_nonneg (by decide) hε_nn)
      have hm := creal_mul_le_mul_of_nonneg_left h6ε_nn hc_le_B
      rw [← CReal.ofRat_mul] at hm
      have hcomm : (RatQ.ofInt 6 * ε) * B = RatQ.ofInt 6 * B * ε := by
        rw [RatQ.mul_assoc, RatQ.mul_comm ε B, ← RatQ.mul_assoc]
      rwa [hcomm] at hm
    have ht2 : CReal.ofRat (RatQ.ofInt 9 * (ε * ε)) ≤ CReal.ofRat (RatQ.ofInt 9 * ε) := by
      apply CReal.ofRat_le_ofRat.mpr
      have hε2 : ε * ε ≤ ε := by
        have := RatQ.mul_le_mul_of_nonneg_left hε_le1 hε_nn
        rwa [RatQ.mul_one] at this
      exact RatQ.mul_le_mul_of_nonneg_left hε2 (by decide)
    have hsum := creal_add_le_add ht1 ht2
    rwa [← CReal.ofRat_add, ← RatQ.add_mul] at hsum
  have hW_c_nn : (0 : CReal) ≤ CReal.ofRat W := CReal.ofRat_le_ofRat.mpr hWnn
  have hfin := CReal.le_trans hmul
    (by rw [CReal.mul_comm (CReal.ofRat (r' * r')) (CReal.ofRat W)]
        exact creal_mul_le_mul_of_nonneg_left hW_c_nn hr'sq_le)
  rw [CReal.mul_add, ← CReal.ofRat_mul, ← RatQ.mul_assoc] at hfin
  exact hfin

/-! ## Section 4: Unconditional Leech Spherical Covering π-Defect (`PiDichotomy` & `CReal`) -/

private theorem extract_tCov_rat_from_normSq {W : RatQ}
    (hlo : RatQ.ofInt 1 / RatQ.ofInt 12 ≤ W)
    (hhi : RatQ.ofInt 8 * W < 1) :
    ∃ (pCov qCov : Int),
      qCov > 0 ∧ pCov > qCov ∧ 2 * pCov ≤ 3 * qCov ∧
      RatQ.ofInt qCov = RatQ.ofInt pCov * (RatQ.ofInt 8 * W) ∧
      RatQ.ofInt pCov / RatQ.ofInt qCov = (1 : RatQ) / (RatQ.ofInt 8 * W) := by
  induction W using Quot.ind with
  | _ a =>
    have hden_pos : (0 : Int) < (a.den : Int) := a.den_int_pos
    have h12 : (1 : RatQ) ≤ RatQ.ofInt 12 * RatQ.mk a := by
      have hm := RatQ.mul_le_mul_of_nonneg_left hlo (by decide : (0 : RatQ) ≤ RatQ.ofInt 12)
      have h12c : RatQ.ofInt 12 * (RatQ.ofInt 1 / RatQ.ofInt 12) = 1 := by
        rw [RatQ.mul_comm, RatQ.div_mul_cancel _ (RatQ.ofInt_ne_zero (by decide))]; rfl
      rwa [h12c] at hm
    have hle_int : (a.den : Int) ≤ 12 * a.num := by
      change PreRat.le (PreRat.ofInt 1) (PreRat.mul (PreRat.ofInt 12) a) at h12
      unfold PreRat.le PreRat.mul PreRat.ofInt at h12
      dsimp only at h12
      omega
    have hlt_int : 8 * a.num < (a.den : Int) := by
      change PreRat.lt (PreRat.mul (PreRat.ofInt 8) a) (PreRat.ofInt 1) at hhi
      unfold PreRat.lt PreRat.mul PreRat.ofInt at hhi
      dsimp only at hhi
      omega
    let pCov : Int := (a.den : Int)
    let qCov : Int := 8 * a.num
    have hq_pos : qCov > 0 := by dsimp [qCov]; omega
    have hp_gt_q : pCov > qCov := by dsimp [pCov, qCov]; omega
    have h2p_le_3q : 2 * pCov ≤ 3 * qCov := by dsimp [pCov, qCov]; omega
    have hmul_eq : RatQ.ofInt qCov = RatQ.ofInt pCov * (RatQ.ofInt 8 * RatQ.mk a) := by
      apply RatQ.sound
      unfold PreRat.eqv PreRat.mul PreRat.ofInt
      dsimp only [pCov, qCov]
      have : (8 * a.num) * ((1 * (1 * a.den) : Nat) : Int) =
          (a.den : Int) * (8 * a.num) * (1 : Int) := by
        simp only [Nat.one_mul, Int.mul_one]
        rw [Int.mul_comm]
      exact this
    have hq_ne : RatQ.ofInt qCov ≠ 0 := RatQ.ofInt_ne_zero (by omega)
    have h8W_ne : RatQ.ofInt 8 * RatQ.mk a ≠ 0 := by
      intro hz
      rw [hz, RatQ.mul_zero] at hmul_eq
      exact hq_ne hmul_eq
    have hdiv_eq : RatQ.ofInt pCov / RatQ.ofInt qCov = (1 : RatQ) / (RatQ.ofInt 8 * RatQ.mk a) := by
      have h1 : RatQ.ofInt pCov / RatQ.ofInt qCov * (RatQ.ofInt 8 * RatQ.mk a) = 1 := by
        change RatQ.ofInt pCov * RatQ.inv (RatQ.ofInt qCov) * (RatQ.ofInt 8 * RatQ.mk a) = 1
        rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.inv (RatQ.ofInt qCov)),
            ← RatQ.mul_assoc, ← hmul_eq, RatQ.mul_inv_cancel hq_ne]
      have h2 := congrArg (fun z => z / (RatQ.ofInt 8 * RatQ.mk a)) h1
      change (RatQ.ofInt pCov / RatQ.ofInt qCov * (RatQ.ofInt 8 * RatQ.mk a)) *
          RatQ.inv (RatQ.ofInt 8 * RatQ.mk a) = (1 : RatQ) / (RatQ.ofInt 8 * RatQ.mk a) at h2
      rw [RatQ.mul_assoc, RatQ.mul_inv_cancel h8W_ne, RatQ.mul_one] at h2
      exact h2
    exact ⟨pCov, qCov, hq_pos, hp_gt_q, h2p_le_3q, hmul_eq, hdiv_eq⟩

/-- **UNCONDITIONAL LEECH MINIMAL-SHELL SPHERICAL COVERING π-DEFECT THEOREM (`CReal` + `PiDichotomy`):**
    Zero unproved hypotheses, zero `Classical.choice`, zero `sorry`.
    There exist an exact rational extreme polar point `w* ∈ P°(Lambda_24(4)) ∩ Q^24`,
    exact positive integers `pCov, qCov` with `1 < pCov / qCov ≤ 3/2 < 2`, and an exact
    constructive real spherical covering radius `θ_cov ∈ [0, π/2]` such that:
      1. `θ_cov` achieves global spherical covering minimax optimality over ALL `p : Fin 24 → CReal`:
         for every `p : Fin 24 → CReal` and `c ≥ 0` with `∀ v ∈ leechShell, -c ≤ ⟨p, v⟩ ≤ c`,
         `cos²(θ_cov) * (32 ‖p‖^2) ≤ c^2`, with equality attained at `w*` (`c = 1`).
      2. `4 cos²(θ_cov) = pCov / qCov = 1 / (8 ‖w*‖^2) ∈ (1, 3/2]`.
      3. `HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat pCov qCov) .classII_packRational_covDefect`.
      4. `RealDichotomyClass (piDiv 3) θ_cov .classII_packRational_covDefect`
         (so packing angle `π/3 ∈ πℚ`, while the exact minimal-shell covering angle `θ_cov ∉ πℚ`). -/
theorem leech_unconditional_spherical_creal_pi_defect :
    ∃ (wstar : Fin 24 → RatQ) (pCov qCov : Int) (θ_cov : CReal),
      InPolarQ leechShell wstar ∧
      qCov > 0 ∧ pCov > qCov ∧ 2 * pCov ≤ 3 * qCov ∧
      RatQ.ofInt pCov / RatQ.ofInt qCov = (1 : RatQ) / (RatQ.ofInt 8 * normSqQ wstar) ∧
      (0 : CReal) ≤ θ_cov ∧ θ_cov ≤ piHalf ∧
      CReal.ofRat (RatQ.ofInt qCov) * (4 * cosCReal θ_cov * cosCReal θ_cov) =
        CReal.ofRat (RatQ.ofInt pCov) ∧
      (∀ (p : Fin 24 → CReal) (c : CReal), (0 : CReal) ≤ c →
        (∀ v ∈ leechShell, -c ≤ dotCI p v ∧ dotCI p v ≤ c) →
        (cosCReal θ_cov * cosCReal θ_cov) * (CReal.ofRat (RatQ.ofInt 32) * normSqC p) ≤ c * c) ∧
      (cosCReal θ_cov * cosCReal θ_cov) *
        (CReal.ofRat (RatQ.ofInt 32) * normSqC (fun i => CReal.ofRat (wstar i))) = 1 ∧
      HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat pCov qCov)
        .classII_packRational_covDefect ∧
      RealDichotomyClass (piDiv 3) θ_cov .classII_packRational_covDefect := by
  rcases leech_polar_max_unconditional with ⟨wstar, hwpol, _, hwmaxC, hlo, hhi⟩
  rcases extract_tCov_rat_from_normSq hlo hhi with ⟨pCov, qCov, hq_pos, hp_gt_q, h2p_le_3q, hmul_eq, hdiv_eq⟩
  let qNat : Nat := qCov.toNat
  have hqNat_cast : (qNat : Int) = qCov := Int.toNat_of_nonneg (by omega)
  have hqNat_pos : 0 < qNat := by omega
  have hp_nn : 0 ≤ pCov := by omega
  have hp_hi : pCov ≤ 4 * (qNat : Int) := by omega
  let θ_cov : CReal := arccosSqRat pCov qNat hqNat_pos hp_nn hp_hi
  have hspec := arccosSqRat_mul_spec pCov qNat hqNat_pos hp_nn hp_hi
  rw [hqNat_cast] at hspec
  have hcos_eq : CReal.ofRat (RatQ.ofInt qCov) * (4 * cosCReal θ_cov * cosCReal θ_cov) =
      CReal.ofRat (RatQ.ofInt pCov) := hspec.2.2.2
  -- Derive `(cosCReal θ_cov * cosCReal θ_cov) * (32 * normSqQ wstar) = 1`
  have hunit : (cosCReal θ_cov * cosCReal θ_cov) *
      (CReal.ofRat (RatQ.ofInt 32) * CReal.ofRat (normSqQ wstar)) = 1 := by
    have hmul_c : CReal.ofRat (RatQ.ofInt qCov) =
        CReal.ofRat (RatQ.ofInt pCov) * CReal.ofRat (RatQ.ofInt 8 * normSqQ wstar) := by
      rw [← CReal.ofRat_mul, ← hmul_eq]
    rw [hmul_c, CReal.mul_assoc] at hcos_eq
    have hp_ne : RatQ.ofInt pCov ≠ 0 := RatQ.ofInt_ne_zero (by omega)
    have hinv := congrArg (fun z => CReal.ofRat (RatQ.inv (RatQ.ofInt pCov)) * z) hcos_eq
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul,
        RatQ.inv_mul_cancel hp_ne] at hinv
    change (1 : CReal) * (CReal.ofRat (RatQ.ofInt 8 * normSqQ wstar) *
      (4 * cosCReal θ_cov * cosCReal θ_cov)) = (1 : CReal) at hinv
    rw [CReal.one_mul] at hinv
    have h4eq : (4 : CReal) = CReal.ofRat (RatQ.ofInt 4) := rfl
    have h32eq : CReal.ofRat (RatQ.ofInt 32) * CReal.ofRat (normSqQ wstar) =
        CReal.ofRat (RatQ.ofInt 4) * CReal.ofRat (RatQ.ofInt 8 * normSqQ wstar) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← RatQ.mul_assoc]
      have : RatQ.ofInt 4 * RatQ.ofInt 8 = RatQ.ofInt 32 := by decide
      rw [this]
    rw [h32eq]
    calc (cosCReal θ_cov * cosCReal θ_cov) *
            (CReal.ofRat (RatQ.ofInt 4) * CReal.ofRat (RatQ.ofInt 8 * normSqQ wstar))
        = CReal.ofRat (RatQ.ofInt 8 * normSqQ wstar) *
            ((CReal.ofRat (RatQ.ofInt 4) * cosCReal θ_cov) * cosCReal θ_cov) := by
              rw [CReal.mul_comm (cosCReal θ_cov * cosCReal θ_cov),
                  CReal.mul_comm (CReal.ofRat (RatQ.ofInt 4)),
                  CReal.mul_assoc, CReal.mul_assoc]
      _ = CReal.ofRat (RatQ.ofInt 8 * normSqQ wstar) * (4 * cosCReal θ_cov * cosCReal θ_cov) := by
            rw [← h4eq]
      _ = 1 := hinv
  have hcos_sq_nn : (0 : CReal) ≤ cosCReal θ_cov * cosCReal θ_cov := by
    have hcos_nn : (0 : CReal) ≤ cosCReal θ_cov := cosCReal_nonneg_on_0_piHalf hspec.1 hspec.2.1
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hcos_nn (CReal.le_refl 0) hcos_nn
    rwa [CReal.zero_mul] at h
  have hminimax : ∀ (p : Fin 24 → CReal) (c : CReal), (0 : CReal) ≤ c →
      (∀ v ∈ leechShell, -c ≤ dotCI p v ∧ dotCI p v ≤ c) →
      (cosCReal θ_cov * cosCReal θ_cov) * (CReal.ofRat (RatQ.ofInt 32) * normSqC p) ≤ c * c := by
    intro p c hc0 hb
    have hhom := polar_bound_homogeneous_creal (normSqQ_nonneg wstar) hwmaxC p c hc0 hb
    have hfac_nn : (0 : CReal) ≤ (cosCReal θ_cov * cosCReal θ_cov) * CReal.ofRat (RatQ.ofInt 32) := by
      have h32_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt 32) := CReal.ofRat_le_ofRat.mpr (by decide)
      have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hcos_sq_nn (CReal.le_refl 0) h32_nn
      rwa [CReal.zero_mul] at this
    have hm := creal_mul_le_mul_of_nonneg_left hfac_nn hhom
    rw [CReal.mul_assoc] at hm
    have hrhs : ((cosCReal θ_cov * cosCReal θ_cov) * CReal.ofRat (RatQ.ofInt 32)) *
        (CReal.ofRat (normSqQ wstar) * (c * c)) = c * c := by
      calc ((cosCReal θ_cov * cosCReal θ_cov) * CReal.ofRat (RatQ.ofInt 32)) *
              (CReal.ofRat (normSqQ wstar) * (c * c))
          = ((cosCReal θ_cov * cosCReal θ_cov) *
              (CReal.ofRat (RatQ.ofInt 32) * CReal.ofRat (normSqQ wstar))) * (c * c) := by
                rw [CReal.mul_assoc (cosCReal θ_cov * cosCReal θ_cov),
                    ← CReal.mul_assoc (CReal.ofRat (RatQ.ofInt 32)),
                    ← CReal.mul_assoc (cosCReal θ_cov * cosCReal θ_cov)]
        _ = 1 * (c * c) := by rw [hunit]
        _ = c * c := CReal.one_mul _
    rwa [hrhs] at hm
  have hattain : (cosCReal θ_cov * cosCReal θ_cov) *
      (CReal.ofRat (RatQ.ofInt 32) * normSqC (fun i => CReal.ofRat (wstar i))) = 1 := by
    rw [normSqC_ofRat]; exact hunit
  have hPD : HasDichotomyClass (IsPiRationalRat 1 1) (IsPiRationalSqRat pCov qCov)
      .classII_packRational_covDefect :=
    leech_euclidean_vs_spherical_split.2.2 pCov qCov hq_pos hp_gt_q h2p_le_3q
  have hCR : RealDichotomyClass (piDiv 3) θ_cov .classII_packRational_covDefect :=
    leech_euclidean_vs_spherical_creal_split.2.2 θ_cov pCov qCov hspec.1 hspec.2.2.1
      hq_pos hp_gt_q h2p_le_3q hcos_eq
  exact ⟨wstar, pCov, qCov, θ_cov, hwpol, hq_pos, hp_gt_q, h2p_le_3q, hdiv_eq,
         hspec.1, hspec.2.1, hcos_eq, hminimax, hattain, hPD, hCR⟩

/-! ## Section 5: Euclidean Deep-Hole Witness vs Spherical Minimal-Shell Decoupling & Non-Vacuity -/

/-- **Unconditional Decoupling & Cramer Simplex Summary:**
    Separates explicitly what is proved unconditionally here:
    1. Explicit deep-hole polar witness `qDeepHole` (`t_deep^2 = 2`, `θ_deep = π/4`),
       uniquely certified over `CReal` by `B_deep * A_deep = 8 * I` (`cramer_deepHole_unique`).
    2. Explicit Type-3 polar witness `qType3` (`t_T3^2 = 3/2`, `θ_T3 ∉ πℚ`),
       uniquely certified over `CReal` by `B_type3 * A_type3 = 24 * I` (`cramer_type3_unique`),
       strictly dominating `qDeepHole` (`1/16 < 1/12`, `3/2 < 2`).
    3. Global minimal-shell covering radius `θ_cov` strictly decoupled from `π/4`
       (`1 < 4 cos² θ_cov ≤ 3/2 < 2`) and unconditionally Class II on `CReal`. -/
theorem leech_euclidean_vs_spherical_unconditional_split :
    -- 1. Explicit deep-hole witness in P°(leechShell) with exact Cramer uniqueness & t_deep^2 = 2
    (InPolarQ leechShell qDeepHole ∧
     normSqQ qDeepHole = RatQ.ofInt 1 / RatQ.ofInt 16 ∧
     (∀ q : Fin 24 → CReal,
       (∀ k : Fin 24, dotCI q (A_deep k) = CReal.ofRat (RatQ.ofInt 1)) →
       (∀ i : Fin 24, q i = CReal.ofRat (qDeepHole i)) ∧
       normSqC q = CReal.ofRat (RatQ.ofInt 1 / RatQ.ofInt 16)) ∧
     RealDichotomyClass (piDiv 3) (piDiv 4) .classI_dualRational) ∧
    -- 2. Explicit Type-3 witness in P°(leechShell) with exact Cramer uniqueness & t_T3^2 = 3/2 < 2
    (InPolarQ leechShell qType3 ∧
     normSqQ qType3 = RatQ.ofInt 1 / RatQ.ofInt 12 ∧
     normSqQ qDeepHole < normSqQ qType3 ∧
     (∀ q : Fin 24 → CReal,
       (∀ k : Fin 24, dotCI q (A_type3 k) = CReal.ofRat (RatQ.ofInt 1)) →
       (∀ i : Fin 24, q i = CReal.ofRat (qType3 i)) ∧
       normSqC q = CReal.ofRat (RatQ.ofInt 1 / RatQ.ofInt 12)) ∧
     ¬ IsRealPiRational thetaLeechType3) ∧
    -- 3. Unconditional minimal-shell global covering π-defect (`1 < 4 cos² θ_cov ≤ 3/2 < 2`)
    (∃ (pCov qCov : Int) (θ_cov : CReal),
      qCov > 0 ∧ pCov > qCov ∧ 2 * pCov ≤ 3 * qCov ∧ pCov < 2 * qCov ∧
      CReal.ofRat (RatQ.ofInt qCov) * (4 * cosCReal θ_cov * cosCReal θ_cov) =
        CReal.ofRat (RatQ.ofInt pCov) ∧
      RealDichotomyClass (piDiv 3) θ_cov .classII_packRational_covDefect) := by
  refine ⟨⟨qDeepHole_inPolarQ, normSqQ_qDeepHole, cramer_deepHole_unique,
           leech_euclidean_vs_spherical_creal_split.1⟩,
          ⟨qType3_inPolarQ, normSqQ_qType3, ?_, cramer_type3_unique,
           leech_euclidean_vs_spherical_creal_split.2.1.2⟩,
          ?_⟩
  · rw [normSqQ_qDeepHole, normSqQ_qType3]; decide
  · rcases leech_unconditional_spherical_creal_pi_defect with
      ⟨_, pCov, qCov, θ_cov, _, hq, hlo, hhi, _, _, _, hcos, _, _, _, hCR⟩
    exact ⟨pCov, qCov, θ_cov, hq, hlo, hhi, by omega, hcos, hCR⟩

/-- Non-vacuity certificate verifying cardinality, uniqueness, exact 11-design moments &
    degree-12 sharpness, both 24×24 Cramer certificates, and unconditional Class II verdict. -/
theorem nonvacuity_leech_unconditional :
    golayList.length = 4096 ∧
    octadList.length = 759 ∧
    leechShell.length = 196560 ∧
    leechShell.Nodup ∧
    (∀ u ∈ leechShell, ∃ g : LeechAuto, g.apply u = u0Vec) ∧
    (pochhammerEven 24 5 *
      sumList leechShell (fun u => sumList leechShell (fun v => (dotI u v) ^ 10)) =
     doubleFact 5 * ((leechShell.length : Int) * (leechShell.length : Int)) * (32 : Int) ^ 10) ∧
    (pochhammerEven 24 6 *
      sumList leechShell (fun u => sumList leechShell (fun v => (dotI u v) ^ 12)) ≠
     doubleFact 6 * ((leechShell.length : Int) * (leechShell.length : Int)) * (32 : Int) ^ 12) ∧
    (∀ i j : Fin 24, sumFin (fun k => B_deep i k * A_deep k j) = if i = j then 8 else 0) ∧
    (∀ i j : Fin 24, sumFin (fun k => B_type3 i k * A_type3 k j) = if i = j then 24 else 0) ∧
    (∃ (pCov qCov : Int) (θ_cov : CReal),
      qCov > 0 ∧ pCov > qCov ∧ 2 * pCov ≤ 3 * qCov ∧
      RealDichotomyClass (piDiv 3) θ_cov .classII_packRational_covDefect) := by
  refine ⟨golayList_length, octadList_length, leechShell_length, leechShell_nodup,
          co0_transitive_on_leechShell, leechShell_pair5, leechShell_pair6_ne,
          B_deep_mul_A_deep, B_type3_mul_A_type3, ?_⟩
  rcases leech_unconditional_spherical_creal_pi_defect with
    ⟨_, pCov, qCov, θ_cov, _, hq, hlo, hhi, _, _, _, _, _, _, _, hCR⟩
  exact ⟨pCov, qCov, θ_cov, hq, hlo, hhi, hCR⟩

end LeechUnconditionalPiDefect
