/-
SPDX-License-Identifier: MIT
SchurLatticeUpgrade/CRealComplexCore.lean

Pure-Init constructive CReal analytic core for unconditional `TrigCReal` upgrades:
  1. Constructive reciprocal `crealInvPos` for positive CReal numbers (`0 < q <= x`).
  2. Continuity-lifted `sinCReal` Taylor sandwich and positive lower bounds on `(0, pi)`.
  3. Constructive complex ring `CComplex = CReal x CReal` instantiating
     `SchurSteklov.PolyIdentity.CRing` with De Moivre's theorem and norm-squared cancellativity.

Axioms used: `[propext, Quot.sound]` only (zero `Classical.choice`, zero `sorryAx`, zero Mathlib).
-/

import TrigCReal
import SchurSteklov.PolyIdentity
import SchurSteklov.GaloisDescent

namespace SchurLatticeUpgrade.Core

open TrigCReal
open SchurSteklov.PolyIdentity
open SchurSteklov.GaloisDescent

/-! ### Part 1: Rational Helpers (`ratMax`, `ratClamp`) and `CReal` Order Utilities -/

def ratMax (a b : RatQ) : RatQ :=
  if a ≤ b then b else a

theorem le_ratMax_left (a b : RatQ) : a ≤ ratMax a b := by
  unfold ratMax
  split
  · assumption
  · exact RatQ.le_refl a

theorem le_ratMax_right (a b : RatQ) : b ≤ ratMax a b := by
  unfold ratMax
  split
  · exact RatQ.le_refl b
  · rename_i h
    exact (RatQ.le_total a b).resolve_left h

theorem ratMax_eq_right_of_le {a b : RatQ} (h : a ≤ b) : ratMax a b = b := by
  unfold ratMax
  simp only [h, ↓reduceIte]

theorem abs_ratMax_sub_le (c a b : RatQ) :
    RatQ.abs (ratMax c a - ratMax c b) ≤ RatQ.abs (a - b) := by
  unfold ratMax
  by_cases ha : c ≤ a <;> by_cases hb : c ≤ b
  · simp only [ha, hb, ↓reduceIte]; exact RatQ.le_refl _
  · simp only [ha, hb, ↓reduceIte]
    have hbc : b ≤ c := (RatQ.le_total c b).resolve_left hb
    have h1 : 0 ≤ a - c := RatQ.sub_nonneg_iff.mpr ha
    have h2 : a - c ≤ a - b := RatQ.sub_le_sub (RatQ.le_refl a) hbc
    rw [RatQ.abs_of_nonneg h1]
    exact RatQ.le_trans h2 (RatQ.le_abs_self _)
  · simp only [ha, hb, ↓reduceIte]
    have hac : a ≤ c := (RatQ.le_total c a).resolve_left ha
    have h1 : 0 ≤ b - c := RatQ.sub_nonneg_iff.mpr hb
    have h2 : b - c ≤ b - a := RatQ.sub_le_sub (RatQ.le_refl b) hac
    rw [RatQ.abs_sub_comm, RatQ.abs_of_nonneg h1, RatQ.abs_sub_comm]
    exact RatQ.le_trans h2 (RatQ.le_abs_self _)
  · simp only [ha, hb, ↓reduceIte, RatQ.sub_self, RatQ.abs_zero]
    exact RatQ.abs_nonneg _

def ratClamp (lo hi x : RatQ) : RatQ :=
  if x ≤ lo then lo else if hi ≤ x then hi else x

theorem ratClamp_bounds {lo hi : RatQ} (h : lo ≤ hi) (x : RatQ) :
    lo ≤ ratClamp lo hi x ∧ ratClamp lo hi x ≤ hi := by
  unfold ratClamp
  by_cases h1 : x ≤ lo
  · simp only [h1, ↓reduceIte]; exact ⟨RatQ.le_refl lo, h⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : hi ≤ x
    · simp only [h2, ↓reduceIte]; exact ⟨h, RatQ.le_refl hi⟩
    · simp only [h2, ↓reduceIte]
      exact ⟨(RatQ.le_total x lo).resolve_left h1, (RatQ.le_total hi x).resolve_left h2⟩

theorem abs_sub_ratClamp_le {lo hi x : RatQ} (_h : lo ≤ hi) {d : RatQ} (hd : 0 ≤ d)
    (hlo : lo - d ≤ x) (hhi : x ≤ hi + d) :
    RatQ.abs (x - ratClamp lo hi x) ≤ d := by
  unfold ratClamp
  by_cases h1 : x ≤ lo
  · simp only [h1, ↓reduceIte]
    rw [RatQ.abs_sub_comm]
    have hnn : 0 ≤ lo - x := RatQ.sub_nonneg_iff.mpr h1
    rw [RatQ.abs_of_nonneg hnn]
    have hadd := RatQ.add_le_add_right hlo d
    rw [RatQ.sub_add_cancel] at hadd
    have hsub := RatQ.sub_le_sub hadd (RatQ.le_refl x)
    rw [RatQ.add_comm x d, RatQ.add_sub_cancel] at hsub
    exact hsub
  · simp only [h1, ↓reduceIte]
    by_cases h2 : hi ≤ x
    · simp only [h2, ↓reduceIte]
      have hnn : 0 ≤ x - hi := RatQ.sub_nonneg_iff.mpr h2
      rw [RatQ.abs_of_nonneg hnn]
      have hsub := RatQ.sub_le_sub hhi (RatQ.le_refl hi)
      rw [RatQ.add_comm hi d, RatQ.add_sub_cancel] at hsub
      exact hsub
    · simp only [h2, ↓reduceIte, RatQ.sub_self, RatQ.abs_zero]
      exact hd

theorem ratQ_sub_pos_of_lt {a b : RatQ} (h : a < b) : 0 < b - a := by
  rw [RatQ.lt_iff_le_not_le] at h ⊢
  constructor
  · exact RatQ.sub_nonneg_iff.mpr h.1
  · intro hle
    have h1 := RatQ.add_le_add_right hle a
    rw [RatQ.sub_add_cancel, RatQ.zero_add] at h1
    exact h.2 h1

theorem invNat_le_of_ceilNat_le {eps : RatQ} (heps : 0 < eps) {m : Nat}
    (hm : RatQ.ceilNat (1 / eps) ≤ m) :
    RatQ.invNat (m + 1) ≤ eps := by
  rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m),
      RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
  have hM : 1 / eps ≤ RatQ.ofNat (m + 1) :=
    RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
  have := (RatQ.div_le_iff heps).mp hM
  rwa [RatQ.mul_comm] at this

private theorem creal_sub_trans_sum (x y z : CReal) : (x - y) + (y - z) = x - z := by
  rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.add_assoc,
      ← CReal.add_assoc (-y), CReal.neg_add_cancel, CReal.zero_add, ← CReal.sub_eq_add_neg]

theorem creal_le_of_forall_add_ofRat {a b : CReal}
    (h : ∀ eps : RatQ, 0 < eps → a ≤ b + CReal.ofRat eps) : a ≤ b := by
  induction a using Quot.ind with
  | _ u =>
    induction b using Quot.ind with
    | _ v =>
      refine ⟨?_⟩
      change RegReal.le u v
      apply RegReal.le_of_forall_eps
      intro eps heps
      have heps4 : 0 < eps / 4 := RatQ.div_pos heps (by decide : (0 : RatQ) < 4)
      have hle : RegReal.le u (RegReal.add v (RegReal.ofRat (eps / 4))) := (h (eps / 4) heps4).raw
      let M := RatQ.ceilNat (1 / (eps / 20))
      refine ⟨M, ?_⟩
      intro m hm
      have hstep := hle m
      have hadd_app := RegReal.approx_add_sub_le v (RegReal.ofRat (eps / 4)) m
      have hadd_le : (RegReal.add v (RegReal.ofRat (eps / 4))).approx m ≤
          v.approx m + eps / 4 + RatQ.ofNat 3 * RatQ.invNat (m + 1) := by
        have ha : (RegReal.add v (RegReal.ofRat (eps / 4))).approx m - (v.approx m + eps / 4) ≤
            RatQ.ofNat 3 * RatQ.invNat (m + 1) := (RatQ.abs_le_iff.mp hadd_app).2
        have hb := RatQ.add_le_add_right ha (v.approx m + eps / 4)
        rw [RatQ.sub_add_cancel, RatQ.add_comm] at hb
        exact hb
      have h1 : u.approx m ≤
          v.approx m + eps / 4 + RatQ.ofNat 5 * RatQ.invNat (m + 1) := by
        have hcomb := RatQ.le_trans hstep (RatQ.add_le_add_right hadd_le _)
        have h5 : v.approx m + eps / 4 + RatQ.ofNat 3 * RatQ.invNat (m + 1) +
            RatQ.ofNat 2 * RatQ.invNat (m + 1) =
            v.approx m + eps / 4 + RatQ.ofNat 5 * RatQ.invNat (m + 1) := by
          rw [RatQ.add_assoc (v.approx m + eps / 4), ← RatQ.add_mul]
          have h32 : RatQ.ofNat 3 + RatQ.ofNat 2 = RatQ.ofNat 5 := by decide
          rw [h32]
        rwa [h5] at hcomb
      have hinv : RatQ.invNat (m + 1) ≤ eps / 20 :=
        invNat_le_of_ceilNat_le (RatQ.div_pos heps (by decide : (0 : RatQ) < 20)) hm
      have h5inv : RatQ.ofNat 5 * RatQ.invNat (m + 1) ≤ eps / 4 := by
        have hm5 := RatQ.mul_le_mul_of_nonneg_left hinv (RatQ.ofNat_nonneg 5)
        have h520 : RatQ.ofNat 5 * (eps / 20) = eps / 4 := by
          rw [← RatQ.mul_div_assoc, RatQ.mul_comm (RatQ.ofNat 5) eps, RatQ.mul_div_assoc]
          have hq : RatQ.ofNat 5 / 20 = 1 / 4 := by decide
          rw [hq, ← RatQ.mul_div_assoc, RatQ.mul_one]
        rwa [h520] at hm5
      have h2 := RatQ.le_trans h1 (RatQ.add_le_add_left h5inv (v.approx m + eps / 4))
      have hsum : eps / 4 + eps / 4 ≤ eps := by
        rw [RatQ.div_add_div_same]
        have h2e : eps + eps = eps * 2 := by
          have : (2 : RatQ) = 1 + 1 := by decide
          rw [this, RatQ.mul_add, RatQ.mul_one]
        rw [h2e, RatQ.mul_div_assoc]
        have h24 : (2 : RatQ) / 4 = 1 / 2 := by decide
        rw [h24]
        have h12 : (1 : RatQ) / 2 ≤ 1 := by decide
        have := RatQ.mul_le_mul_of_nonneg_left h12 (RatQ.le_of_lt heps)
        rwa [RatQ.mul_one] at this
      rw [RatQ.add_assoc] at h2
      exact RatQ.le_trans h2 (RatQ.add_le_add_left hsum (v.approx m))

theorem creal_rat_approx_in_bounds {x : CReal} {lo hi : RatQ} (hlo : CReal.ofRat lo ≤ x)
    (hhi : x ≤ CReal.ofRat hi) (eps : RatQ) (heps : 0 < eps) :
    ∃ q : RatQ, lo ≤ q ∧ q ≤ hi ∧
      x - CReal.ofRat eps ≤ CReal.ofRat q ∧ CReal.ofRat q ≤ x + CReal.ofRat eps := by
  have hlohi : lo ≤ hi := CReal.ofRat_le_ofRat.mp (CReal.le_trans hlo hhi)
  induction x using Quot.ind with
  | _ u =>
    let k := RatQ.ceilNat (1 / (eps / 4))
    have hinv : RatQ.invNat (k + 1) ≤ eps / 4 :=
      invNat_le_of_ceilNat_le (RatQ.div_pos heps (by decide : (0 : RatQ) < 4)) (Nat.le_refl k)
    have hbd := regReal_approx_bounds u k
    have hu_lo : lo - RatQ.invNat (k + 1) ≤ u.approx k := by
      have h1 : CReal.ofRat lo ≤ CReal.ofRat (u.approx k + RatQ.invNat (k + 1)) :=
        CReal.le_trans hlo hbd.2
      have h2 := CReal.ofRat_le_ofRat.mp h1
      have h3 := RatQ.sub_le_sub h2 (RatQ.le_refl (RatQ.invNat (k + 1)))
      rwa [RatQ.add_sub_cancel] at h3
    have hu_hi : u.approx k ≤ hi + RatQ.invNat (k + 1) := by
      have h1 : CReal.ofRat (u.approx k - RatQ.invNat (k + 1)) ≤ CReal.ofRat hi :=
        CReal.le_trans hbd.1 hhi
      have h2 := CReal.ofRat_le_ofRat.mp h1
      have h3 := RatQ.add_le_add_right h2 (RatQ.invNat (k + 1))
      rwa [RatQ.sub_add_cancel] at h3
    let q := ratClamp lo hi (u.approx k)
    have hq_bd := ratClamp_bounds hlohi (u.approx k)
    have hdist : RatQ.abs (u.approx k - q) ≤ RatQ.invNat (k + 1) :=
      abs_sub_ratClamp_le hlohi (RatQ.invNat_nonneg (Nat.succ_pos k)) hu_lo hu_hi
    have hdist_lr := RatQ.abs_le_iff.mp hdist
    have h2inv : RatQ.invNat (k + 1) + RatQ.invNat (k + 1) ≤ eps := by
      have hsum := RatQ.add_le_add hinv hinv
      have hhalf : eps / 4 + eps / 4 ≤ eps := by
        rw [RatQ.div_add_div_same]
        have h2e : eps + eps = eps * 2 := by
          have : (2 : RatQ) = 1 + 1 := by decide
          rw [this, RatQ.mul_add, RatQ.mul_one]
        rw [h2e, RatQ.mul_div_assoc]
        have h24 : (2 : RatQ) / 4 = 1 / 2 := by decide
        rw [h24]
        have h12 : (1 : RatQ) / 2 ≤ 1 := by decide
        have := RatQ.mul_le_mul_of_nonneg_left h12 (RatQ.le_of_lt heps)
        rwa [RatQ.mul_one] at this
      exact RatQ.le_trans hsum hhalf
    refine ⟨q, hq_bd.1, hq_bd.2, ?_, ?_⟩
    · have hq1 : u.approx k - RatQ.invNat (k + 1) ≤ q := by
        have h1 := RatQ.add_le_add_right hdist_lr.2 q
        rw [RatQ.sub_add_cancel] at h1
        have h2 := RatQ.sub_le_sub h1 (RatQ.le_refl (RatQ.invNat (k + 1)))
        rwa [RatQ.add_comm (RatQ.invNat (k + 1)) q, RatQ.add_sub_cancel] at h2
      have hq2 : u.approx k + RatQ.invNat (k + 1) - eps ≤ q := by
        have hsub := RatQ.sub_le_sub (RatQ.le_refl (u.approx k + RatQ.invNat (k + 1))) h2inv
        have hsimp : u.approx k + RatQ.invNat (k + 1) - (RatQ.invNat (k + 1) + RatQ.invNat (k + 1)) =
            u.approx k - RatQ.invNat (k + 1) := by
          rw [RatQ.sub_eq_add_neg, RatQ.neg_add, ← RatQ.add_assoc, RatQ.add_assoc (u.approx k),
              RatQ.add_neg_cancel, RatQ.add_zero, ← RatQ.sub_eq_add_neg]
        rw [hsimp] at hsub
        exact RatQ.le_trans hsub hq1
      have hstep := creal_sub_le_sub hbd.2 (CReal.le_refl (CReal.ofRat eps))
      rw [← CReal.ofRat_sub] at hstep
      exact CReal.le_trans hstep (CReal.ofRat_le_ofRat.mpr hq2)
    · have hq1 : q ≤ u.approx k + RatQ.invNat (k + 1) := by
        have h1 := RatQ.neg_le_neg hdist_lr.1
        rw [RatQ.neg_neg, RatQ.neg_sub] at h1
        have h2 := RatQ.add_le_add_right h1 (u.approx k)
        rwa [RatQ.sub_add_cancel, RatQ.add_comm] at h2
      have hq2 : q ≤ u.approx k - RatQ.invNat (k + 1) + eps := by
        have hadd := RatQ.add_le_add_left h2inv (u.approx k - RatQ.invNat (k + 1))
        have hsimp : u.approx k - RatQ.invNat (k + 1) + (RatQ.invNat (k + 1) + RatQ.invNat (k + 1)) =
            u.approx k + RatQ.invNat (k + 1) := by
          rw [← RatQ.add_assoc, RatQ.sub_add_cancel]
        rw [hsimp] at hadd
        exact RatQ.le_trans hq1 hadd
      have hstep := creal_add_le_add hbd.1 (CReal.le_refl (CReal.ofRat eps))
      rw [← CReal.ofRat_add] at hstep
      exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr hq2) hstep

/-! ### Part 2: Constructive Reciprocal `crealInvPos` for Positive `CReal` -/

private theorem abs_inv_sub_inv_le {c a b : RatQ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    RatQ.abs (1 / a - 1 / b) ≤ (1 / (c * c)) * RatQ.abs (a - b) := by
  have ha_pos : 0 < a := RatQ.lt_of_lt_of_le hc ha
  have hb_pos : 0 < b := RatQ.lt_of_lt_of_le hc hb
  have hab_pos : 0 < a * b := RatQ.mul_pos ha_pos hb_pos
  have hcc_pos : 0 < c * c := RatQ.mul_pos hc hc
  have hdiff : 1 / a - 1 / b = (b - a) / (a * b) := by
    have h1 : 1 / a = b / (a * b) := by
      calc 1 / a = (1 / a) * 1 := (RatQ.mul_one _).symm
        _ = (1 / a) * (b / b) := by rw [RatQ.div_self (RatQ.ne_of_gt hb_pos)]
        _ = (1 * b) / (a * b) := RatQ.div_mul_div 1 a b b (RatQ.ne_of_gt ha_pos) (RatQ.ne_of_gt hb_pos)
        _ = b / (a * b) := by rw [RatQ.one_mul]
    have h2 : 1 / b = a / (a * b) := by
      calc 1 / b = (1 / b) * 1 := (RatQ.mul_one _).symm
        _ = (1 / b) * (a / a) := by rw [RatQ.div_self (RatQ.ne_of_gt ha_pos)]
        _ = (1 * a) / (b * a) := RatQ.div_mul_div 1 b a a (RatQ.ne_of_gt hb_pos) (RatQ.ne_of_gt ha_pos)
        _ = a / (a * b) := by rw [RatQ.one_mul, RatQ.mul_comm b a]
    rw [h1, h2, RatQ.div_sub_div_same]
  rw [hdiff, RatQ.abs_div (b - a) (a * b) hab_pos, RatQ.abs_sub_comm b a]
  rw [RatQ.div_le_iff hab_pos, RatQ.mul_comm (1 / (c * c)), RatQ.mul_assoc]
  have hprod : c * c ≤ a * b :=
    RatQ.mul_le_mul_of_nonneg (RatQ.le_of_lt hc) ha (RatQ.le_of_lt hc) hb
  have h1le : 1 ≤ (1 / (c * c)) * (a * b) := by
    rw [RatQ.div_mul_eq_mul_div, RatQ.one_mul, RatQ.le_div_iff hcc_pos, RatQ.one_mul]
    exact hprod
  have := RatQ.mul_le_mul_of_nonneg_left h1le (RatQ.abs_nonneg (a - b))
  rwa [RatQ.mul_one] at this

private def invScale (q : RatQ) : Nat :=
  Nat.max 1 (RatQ.ceilNat (4 / (q * q)))

private theorem invScale_pos (q : RatQ) : 0 < invScale q := by
  unfold invScale; exact Nat.lt_of_lt_of_le (by omega) (Nat.le_max_left _ _)

private theorem invScale_bound {q : RatQ} (hq : 0 < q) :
    1 / ((q / 2) * (q / 2)) ≤ RatQ.ofNat (invScale q) := by
  have hqq : 0 < q * q := RatQ.mul_pos hq hq
  have heq : 1 / ((q / 2) * (q / 2)) = 4 / (q * q) := by
    rw [RatQ.div_mul_div q 2 q 2 (by decide) (by decide)]
    have h4 : (2 : RatQ) * 2 = 4 := by decide
    rw [h4]
    have hne : q * q / 4 ≠ 0 := RatQ.ne_of_gt (RatQ.div_pos hqq (by decide : (0 : RatQ) < 4))
    have hne_qq : q * q ≠ 0 := RatQ.ne_of_gt hqq
    have hmul : (4 / (q * q)) * (q * q / 4) = 1 := by
      rw [RatQ.div_mul_div 4 (q * q) (q * q) 4 hne_qq (by decide),
          RatQ.mul_comm 4 (q * q),
          RatQ.div_self (RatQ.ne_of_gt (RatQ.mul_pos hqq (by decide : (0 : RatQ) < 4)))]
    have hinv := congrArg (fun t => t * RatQ.inv (q * q / 4)) hmul
    rw [RatQ.mul_assoc, RatQ.mul_inv_cancel hne, RatQ.mul_one, RatQ.one_mul] at hinv
    change (1 : RatQ) * RatQ.inv (q * q / 4) = 4 / (q * q)
    rw [RatQ.one_mul]
    exact hinv.symm
  rw [heq]
  exact RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (Nat.le_max_right _ _))

private theorem invScale_invNat_le {q : RatQ} (hq : 0 < q) (n : Nat) :
    (1 / ((q / 2) * (q / 2))) * RatQ.invNat (invScale q * (n + 1) + 1) ≤ RatQ.invNat (n + 1) := by
  have hKpos : 0 < invScale q := invScale_pos q
  have h1 : RatQ.invNat (invScale q * (n + 1) + 1) ≤ RatQ.invNat (invScale q * (n + 1)) :=
    RatQ.invNat_le_invNat (Nat.mul_pos hKpos (Nat.succ_pos n)) (by omega)
  have hc_pos : 0 < 1 / ((q / 2) * (q / 2)) :=
    RatQ.div_pos (by decide : (0 : RatQ) < 1)
      (RatQ.mul_pos (RatQ.div_pos hq (by decide)) (RatQ.div_pos hq (by decide)))
  have h2 := RatQ.mul_le_mul_of_nonneg_left h1 (RatQ.le_of_lt hc_pos)
  have h3 := RatQ.mul_le_mul_of_nonneg_right (invScale_bound hq)
    (RatQ.invNat_nonneg (Nat.mul_pos hKpos (Nat.succ_pos n)))
  have h4 : RatQ.ofNat (invScale q) * RatQ.invNat (invScale q * (n + 1)) = RatQ.invNat (n + 1) := by
    rw [RatQ.invNat_eq_one_div (invScale q * (n + 1)) (Nat.mul_pos hKpos (Nat.succ_pos n)),
        RatQ.invNat_eq_one_div (n + 1) (Nat.succ_pos n),
        RatQ.ofNat_mul, ← RatQ.mul_div_assoc]
    have hKne : RatQ.ofNat (invScale q) ≠ 0 := RatQ.ofNat_ne_zero (by omega)
    have hn_ne : RatQ.ofNat (n + 1) ≠ 0 := RatQ.ofNat_ne_zero (by omega)
    rw [← RatQ.div_mul_div (RatQ.ofNat (invScale q)) (RatQ.ofNat (invScale q)) 1 (RatQ.ofNat (n + 1)) hKne hn_ne,
        RatQ.div_self hKne, RatQ.one_mul]
  exact RatQ.le_trans h2 (h4 ▸ h3)

def clampedInvReg (u : RegReal) (q : RatQ) (hq : 0 < q) : RegReal where
  approx n := 1 / ratMax (q / 2) (u.approx (invScale q * (n + 1)))
  regular m n := by
    have hc : 0 < q / 2 := RatQ.div_pos hq (by decide : (0 : RatQ) < 2)
    have h1 := abs_inv_sub_inv_le hc
      (le_ratMax_left (q / 2) (u.approx (invScale q * (m + 1))))
      (le_ratMax_left (q / 2) (u.approx (invScale q * (n + 1))))
    have h2 := abs_ratMax_sub_le (q / 2) (u.approx (invScale q * (m + 1))) (u.approx (invScale q * (n + 1)))
    have h3 := u.regular (invScale q * (m + 1)) (invScale q * (n + 1))
    have hc2_nn : 0 ≤ 1 / ((q / 2) * (q / 2)) :=
      RatQ.le_of_lt (RatQ.div_pos (by decide : (0 : RatQ) < 1) (RatQ.mul_pos hc hc))
    have h4 := RatQ.mul_le_mul_of_nonneg_left (RatQ.le_trans h2 h3) hc2_nn
    rw [RatQ.mul_add] at h4
    exact RatQ.le_trans h1 (RatQ.le_trans h4
      (RatQ.add_le_add (invScale_invNat_le hq m) (invScale_invNat_le hq n)))

theorem clampedInvReg_resp_equiv {u v : RegReal} {q : RatQ} (hq : 0 < q) (h : RegReal.equiv u v) :
    RegReal.equiv (clampedInvReg u q hq) (clampedInvReg v q hq) := by
  intro n
  have hc : 0 < q / 2 := RatQ.div_pos hq (by decide : (0 : RatQ) < 2)
  have hc2_nn : 0 ≤ 1 / ((q / 2) * (q / 2)) :=
    RatQ.le_of_lt (RatQ.div_pos (by decide : (0 : RatQ) < 1) (RatQ.mul_pos hc hc))
  have h1 := abs_inv_sub_inv_le hc
    (le_ratMax_left (q / 2) (u.approx (invScale q * (n + 1))))
    (le_ratMax_left (q / 2) (v.approx (invScale q * (n + 1))))
  have h2 := abs_ratMax_sub_le (q / 2) (u.approx (invScale q * (n + 1))) (v.approx (invScale q * (n + 1)))
  have h3 := h (invScale q * (n + 1))
  have h4 := RatQ.mul_le_mul_of_nonneg_left (RatQ.le_trans h2 h3) hc2_nn
  have h5 : (1 / ((q / 2) * (q / 2))) * (RatQ.ofNat 2 * RatQ.invNat (invScale q * (n + 1) + 1)) =
      RatQ.ofNat 2 * ((1 / ((q / 2) * (q / 2))) * RatQ.invNat (invScale q * (n + 1) + 1)) := by
    rw [RatQ.mul_left_comm]
  rw [h5] at h4
  exact RatQ.le_trans h1 (RatQ.le_trans h4
    (RatQ.mul_le_mul_of_nonneg_left (invScale_invNat_le hq n) (RatQ.ofNat_nonneg 2)))

def crealInvPos (x : CReal) (q : RatQ) (hq : 0 < q) : CReal :=
  Quot.lift (fun u => CReal.mk (clampedInvReg u q hq))
    (fun _ _ h => CReal.sound (clampedInvReg_resp_equiv hq h)) x

theorem mul_crealInvPos {x : CReal} {q : RatQ} (hq : 0 < q) (hx : CReal.ofRat q ≤ x) :
    x * crealInvPos x q hq = 1 := by
  induction x using Quot.ind with
  | _ u =>
    change CReal.mk (RegReal.mul u (clampedInvReg u q hq)) = CReal.mk (RegReal.ofRat 1)
    apply CReal.sound
    apply RegReal.equiv_of_forall_eps
    intro eps heps
    have hq2 : 0 < q / 2 := RatQ.div_pos hq (by decide : (0 : RatQ) < 2)
    have hle_u : RegReal.le (RegReal.ofRat q) u := hx.raw
    let N0 := RatQ.ceilNat (1 / (q / 4))
    have hu_ge : ∀ j : Nat, N0 ≤ j → q / 2 ≤ u.approx j := by
      intro j hj
      have h1 : q ≤ u.approx j + RatQ.ofNat 2 * RatQ.invNat (j + 1) := hle_u j
      have hinv := invNat_le_of_ceilNat_le (RatQ.div_pos hq (by decide : (0 : RatQ) < 4)) hj
      have h2inv : RatQ.ofNat 2 * RatQ.invNat (j + 1) ≤ q / 2 := by
        have hm := RatQ.mul_le_mul_of_nonneg_left hinv (RatQ.ofNat_nonneg 2)
        have h24 : RatQ.ofNat 2 * (q / 4) = q / 2 := by
          rw [← RatQ.mul_div_assoc, RatQ.mul_comm (RatQ.ofNat 2) q, RatQ.mul_div_assoc]
          have : RatQ.ofNat 2 / 4 = 1 / 2 := by decide
          rw [this, ← RatQ.mul_div_assoc, RatQ.mul_one]
        rwa [h24] at hm
      have h2 := RatQ.le_trans h1 (RatQ.add_le_add_left h2inv (u.approx j))
      have h3 := RatQ.sub_le_sub h2 (RatQ.le_refl (q / 2))
      rw [RatQ.add_sub_cancel] at h3
      have hqq2 : q - q / 2 = q / 2 := by
        have h2q : q = q / 2 + q / 2 := by
          rw [RatQ.div_add_div_same]
          have : q + q = q * 2 := by
            have h2 : (2 : RatQ) = 1 + 1 := by decide
            rw [h2, RatQ.mul_add, RatQ.mul_one]
          rw [this, RatQ.mul_div_cancel q (by decide)]
        calc q - q / 2 = (q / 2 + q / 2) - q / 2 := by rw [← h2q]
          _ = q / 2 := RatQ.add_sub_cancel _ _
      rwa [hqq2] at h3
    let B4 := 4 * Nat.max (RegReal.boundNat u) (RegReal.boundNat (clampedInvReg u q hq))
    let C := RatQ.ofNat B4 + 4 / q
    let M := Nat.max N0 (RatQ.ceilNat (C / eps))
    refine ⟨M, ?_⟩
    intro m hm
    have hmN : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hmM : RatQ.ceilNat (C / eps) ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
    have hKpos : 0 < invScale q := invScale_pos q
    let idx := invScale q * (m + 1)
    have hidx_ge_m : m + 1 ≤ idx := by
      calc m + 1 = 1 * (m + 1) := (Nat.one_mul _).symm
        _ ≤ invScale q * (m + 1) := Nat.mul_le_mul_right _ hKpos
    have hidxN : N0 ≤ idx := Nat.le_trans hmN (by omega)
    have hge_idx : q / 2 ≤ u.approx idx := hu_ge idx hidxN
    have hpos_idx : 0 < u.approx idx := RatQ.lt_of_lt_of_le hq2 hge_idx
    have hne_idx : u.approx idx ≠ 0 := RatQ.ne_of_gt hpos_idx
    have happ_inv : (clampedInvReg u q hq).approx m = 1 / u.approx idx := by
      change 1 / ratMax (q / 2) (u.approx idx) = 1 / u.approx idx
      rw [ratMax_eq_right_of_le hge_idx]
    have hmul_bd := RegReal.approx_mul_sub_le u (clampedInvReg u q hq) m
    have hterm2 : RatQ.abs (u.approx m * (clampedInvReg u q hq).approx m - 1) ≤
        (4 / q) * RatQ.invNat (m + 1) := by
      rw [happ_inv]
      have hdiff : u.approx m * (1 / u.approx idx) - 1 = (u.approx m - u.approx idx) / u.approx idx := by
        rw [← RatQ.mul_div_assoc, RatQ.mul_one, ← RatQ.div_self hne_idx, RatQ.div_sub_div_same]
      rw [hdiff, RatQ.abs_div _ _ hpos_idx]
      have hreg := u.regular m idx
      have hinv_le : RatQ.invNat (idx + 1) ≤ RatQ.invNat (m + 1) :=
        RatQ.invNat_le_invNat (Nat.succ_pos m) (by omega)
      have h2inv : RatQ.abs (u.approx m - u.approx idx) ≤ RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
        have h2 : RatQ.invNat (m + 1) + RatQ.invNat (m + 1) = RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
          have : RatQ.ofNat 2 = 1 + 1 := by decide
          rw [this, RatQ.add_mul, RatQ.one_mul]
        exact RatQ.le_trans hreg (by rw [← h2]; exact RatQ.add_le_add_left hinv_le _)
      rw [RatQ.div_le_iff hpos_idx]
      have h4q : (4 / q) * (q / 2) = RatQ.ofNat 2 := by
        rw [RatQ.div_mul_div 4 q q 2 (RatQ.ne_of_gt hq) (by decide),
            RatQ.mul_comm 4 q, ← RatQ.div_mul_div q q 4 2 (RatQ.ne_of_gt hq) (by decide),
            RatQ.div_self (RatQ.ne_of_gt hq), RatQ.one_mul]
        decide
      have hprod_le : RatQ.ofNat 2 * RatQ.invNat (m + 1) ≤
          (4 / q) * RatQ.invNat (m + 1) * u.approx idx := by
        rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.invNat (m + 1)) (u.approx idx), ← RatQ.mul_assoc]
        have hm1 : (4 / q) * (q / 2) ≤ (4 / q) * u.approx idx :=
          RatQ.mul_le_mul_of_nonneg_left hge_idx (RatQ.le_of_lt (RatQ.div_pos (by decide) hq))
        rw [h4q] at hm1
        exact RatQ.mul_le_mul_of_nonneg_right hm1 (RatQ.invNat_nonneg (Nat.succ_pos m))
      exact RatQ.le_trans h2inv hprod_le
    have htri := RatQ.abs_sub_le ((RegReal.mul u (clampedInvReg u q hq)).approx m)
      (u.approx m * (clampedInvReg u q hq).approx m) 1
    have hsum := RatQ.le_trans htri (RatQ.add_le_add hmul_bd hterm2)
    rw [← RatQ.add_mul] at hsum
    have hCinv : C * RatQ.invNat (m + 1) ≤ eps := by
      rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
          RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
      have h1 : C / eps ≤ RatQ.ofNat (m + 1) :=
        RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
      have h2 := (RatQ.div_le_iff heps).mp h1
      rwa [RatQ.mul_comm] at h2
    exact RatQ.le_trans hsum hCinv

theorem crealInvPos_mul {x : CReal} {q : RatQ} (hq : 0 < q) (hx : CReal.ofRat q ≤ x) :
    crealInvPos x q hq * x = 1 := by
  rw [CReal.mul_comm]; exact mul_crealInvPos hq hx

theorem crealInvPos_nonneg (x : CReal) (q : RatQ) (hq : 0 < q) :
    (0 : CReal) ≤ crealInvPos x q hq := by
  induction x using Quot.ind with
  | _ u =>
    refine ⟨?_⟩
    change RegReal.le (RegReal.ofRat 0) (clampedInvReg u q hq)
    intro n
    have hc : 0 < q / 2 := RatQ.div_pos hq (by decide : (0 : RatQ) < 2)
    have hpos : 0 < ratMax (q / 2) (u.approx (invScale q * (n + 1))) :=
      RatQ.lt_of_lt_of_le hc (le_ratMax_left _ _)
    have h1 : (0 : RatQ) ≤ 1 / ratMax (q / 2) (u.approx (invScale q * (n + 1))) :=
      RatQ.le_of_lt (RatQ.div_pos (by decide : (0 : RatQ) < 1) hpos)
    have h2 : (0 : RatQ) ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1) :=
      RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) (RatQ.invNat_nonneg (Nat.succ_pos n))
    have hsum := RatQ.add_le_add h1 h2
    rwa [RatQ.add_zero] at hsum

theorem creal_pos_mul_cancel_left {x y z : CReal} {q : RatQ} (hq : 0 < q)
    (hx : CReal.ofRat q ≤ x) (heq : x * y = x * z) : y = z := by
  have h1 := congrArg (fun t => crealInvPos x q hq * t) heq
  rw [← CReal.mul_assoc, ← CReal.mul_assoc, crealInvPos_mul hq hx, CReal.one_mul, CReal.one_mul] at h1
  exact h1

theorem creal_pos_mul_eq_zero {x y : CReal} {q : RatQ} (hq : 0 < q)
    (hx : CReal.ofRat q ≤ x) (heq : x * y = 0) : y = 0 := by
  apply creal_pos_mul_cancel_left hq hx
  rw [heq, CReal.mul_zero]

theorem creal_le_of_mul_pos_left {c a b : CReal} {q : RatQ} (hq : 0 < q)
    (hc : CReal.ofRat q ≤ c) (h : c * a ≤ c * b) : a ≤ b := by
  have h0 : 0 ≤ c * (b - a) := by
    rw [CReal.mul_sub]; exact creal_sub_nonneg_iff.mpr h
  have hinv_nn : (0 : CReal) ≤ crealInvPos c q hq := crealInvPos_nonneg c q hq
  have hprod := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hinv_nn (CReal.le_refl 0) h0
  rw [CReal.zero_mul, ← CReal.mul_assoc, crealInvPos_mul hq hc, CReal.one_mul] at hprod
  exact creal_sub_nonneg_iff.mp hprod

theorem creal_sq_eq_cancel_of_pos {a b : CReal} {q : RatQ} (hq : 0 < q)
    (ha : 0 ≤ a) (hb : CReal.ofRat q ≤ b) (hsq : a * a = b * b) : a = b := by
  have hdiff : (a + b) * (a - b) = 0 := by
    rw [CReal.add_mul, CReal.mul_sub, CReal.mul_sub, CReal.mul_comm b a, hsq]
    rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.add_assoc,
        ← CReal.add_assoc (-(a * b)), CReal.neg_add_cancel, CReal.zero_add, CReal.add_neg_cancel]
  have hab_pos : CReal.ofRat q ≤ a + b := by
    have h1 := creal_add_le_add ha hb
    rwa [CReal.zero_add] at h1
  have hsub0 : a - b = 0 := creal_pos_mul_eq_zero hq hab_pos hdiff
  have h := congrArg (fun t => t + b) hsub0
  rwa [CReal.sub_add_cancel, CReal.zero_add] at h

theorem creal_mul_le_mul_of_nonneg_left {c a b : CReal} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have hba : 0 ≤ b - a := creal_sub_nonneg_iff.mpr hab
  have hprod := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hc (CReal.le_refl 0) hba
  rw [CReal.zero_mul, CReal.mul_sub] at hprod
  exact creal_sub_nonneg_iff.mp hprod

theorem creal_mul_le_mul_of_nonneg_right {c a b : CReal} (hc : 0 ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  rw [CReal.mul_comm a c, CReal.mul_comm b c]
  exact creal_mul_le_mul_of_nonneg_left hc hab

theorem creal_inv_antitone {a b : CReal} {qa qb : RatQ} (hqa : 0 < qa) (hqb : 0 < qb)
    (ha : CReal.ofRat qa ≤ a) (hb : CReal.ofRat qb ≤ b) (hab : a ≤ b) :
    crealInvPos b qb hqb ≤ crealInvPos a qa hqa := by
  apply creal_le_of_mul_pos_left hqa ha
  rw [mul_crealInvPos hqa ha]
  apply creal_le_of_mul_pos_left hqb hb
  rw [CReal.mul_one, CReal.mul_left_comm, mul_crealInvPos hqb hb, CReal.mul_one]
  exact hab

theorem crealInvPos_unique {x y : CReal} {q : RatQ} (hq : 0 < q)
    (hx : CReal.ofRat q ≤ x) (hxy : x * y = 1) : y = crealInvPos x q hq := by
  apply creal_pos_mul_cancel_left hq hx
  rw [hxy, mul_crealInvPos hq hx]

/-! ### Part 3: Constructive `sinCReal` Taylor Sandwich and Positive Bounds on `(0, pi)` -/

theorem sinCReal_lipschitz_le {a b : CReal} {d : RatQ} (h0 : 0 ≤ d)
    (hab : a ≤ b) (hbd : b - a ≤ CReal.ofRat d) :
    sinCReal a - sinCReal b ≤ CReal.ofRat (3 * d) ∧
    sinCReal b - sinCReal a ≤ CReal.ofRat (3 * d) := by
  induction a using Quot.ind with
  | _ xa =>
    induction b using Quot.ind with
    | _ xb =>
      have hab_raw : RegReal.le xa xb := hab.raw
      have hbd_raw : RegReal.le (RegReal.sub xb xa) (RegReal.ofRat d) := hbd.raw
      have hboth : ∀ (u v : RegReal),
          (∀ eps : RatQ, 0 < eps → ∃ N0 : Nat, ∀ m : Nat, N0 ≤ m →
            RatQ.abs (u.approx m - v.approx m) ≤ d + eps) →
          RegReal.le (RegReal.sub (sinRegC u) (sinRegC v)) (RegReal.ofRat (3 * d)) := by
        intro u v huv
        apply RegReal.le_of_forall_eps
        intro eps heps
        let eps4 := eps / 4
        have heps4 : 0 < eps4 := RatQ.div_pos heps (RatQ.ofNat_pos (n := 4) (by decide))
        obtain ⟨N0, hN0⟩ := huv eps4 heps4
        let M := Nat.max N0 (RatQ.ceilNat (RatQ.ofNat 20 / eps))
        refine ⟨M, ?_⟩
        intro m hm
        have hmM : RatQ.ceilNat (RatQ.ofNat 20 / eps) ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
        have hsub_app := RegReal.approx_add_sub_le (sinRegC u) (RegReal.neg (sinRegC v)) m
        have hsub_le : (RegReal.sub (sinRegC u) (sinRegC v)).approx m ≤
            ((sinRegC u).approx m - (sinRegC v).approx m) + RatQ.ofNat 3 * RatQ.invNat (m + 1) := by
          have ha := (RatQ.abs_le_iff.mp hsub_app).2
          change (RegReal.sub (sinRegC u) (sinRegC v)).approx m -
            ((sinRegC u).approx m + -(sinRegC v).approx m) ≤ _ at ha
          rw [← RatQ.sub_eq_add_neg] at ha
          have hb := RatQ.add_le_add_right ha ((sinRegC u).approx m - (sinRegC v).approx m)
          rwa [RatQ.sub_add_cancel, RatQ.add_comm] at hb
        let idx := 6 * m + 5
        have hidx_ge : N0 ≤ idx := by
          have : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
          omega
        have huv_idx := hN0 idx hidx_ge
        have hlip := sinRegQ_lipschitz (u.approx idx) (v.approx idx) idx
        have hlip_le : (sinRegC u).approx m - (sinRegC v).approx m ≤
            3 * RatQ.abs (u.approx idx - v.approx idx) + RatQ.ofNat 2 * RatQ.invNat (idx + 1) :=
          RatQ.le_trans (RatQ.le_abs_self _) hlip
        have h3uv : 3 * RatQ.abs (u.approx idx - v.approx idx) ≤ 3 * d + 3 * eps4 := by
          have h := RatQ.mul_le_mul_of_nonneg_left huv_idx (RatQ.ofNat_nonneg 3)
          rwa [RatQ.mul_add] at h
        have hinv_le : RatQ.invNat (idx + 1) ≤ RatQ.invNat (m + 1) :=
          RatQ.invNat_le_invNat (Nat.succ_pos m) (by omega)
        have h2inv : RatQ.ofNat 2 * RatQ.invNat (idx + 1) ≤ RatQ.ofNat 2 * RatQ.invNat (m + 1) :=
          RatQ.mul_le_mul_of_nonneg_left hinv_le (RatQ.ofNat_nonneg 2)
        have h5inv : RatQ.ofNat 5 * RatQ.invNat (m + 1) ≤ eps4 := by
          have h20 : RatQ.ofNat 20 * RatQ.invNat (m + 1) ≤ eps := by
            rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
                RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
            have hM2 : RatQ.ofNat 20 / eps ≤ RatQ.ofNat (m + 1) :=
              RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
            have := (RatQ.div_le_iff heps).mp hM2
            rwa [RatQ.mul_comm] at this
          change RatQ.ofNat 5 * RatQ.invNat (m + 1) ≤ eps / 4
          rw [RatQ.le_div_iff (by decide : (0 : RatQ) < 4)]
          have h54 : RatQ.ofNat 5 * RatQ.invNat (m + 1) * 4 = RatQ.ofNat 20 * RatQ.invNat (m + 1) := by
            rw [RatQ.mul_assoc, RatQ.mul_comm (RatQ.invNat (m + 1)) 4, ← RatQ.mul_assoc]
            have : RatQ.ofNat 5 * 4 = RatQ.ofNat 20 := by decide
            rw [this]
          rwa [h54]
        have h3eps4 : 3 * eps4 + eps4 = eps := by
          change 3 * (eps / 4) + eps / 4 = eps
          have h1 : 3 * (eps / 4) + eps / 4 = (3 + 1) * (eps / 4) := by
            rw [RatQ.add_mul, RatQ.one_mul]
          rw [h1]
          have h4 : (3 : RatQ) + 1 = 4 := by decide
          rw [h4, RatQ.mul_comm 4, RatQ.div_mul_cancel eps (by decide)]
        have hcomb1 : (sinRegC u).approx m - (sinRegC v).approx m ≤
            3 * d + 3 * eps4 + RatQ.ofNat 2 * RatQ.invNat (m + 1) :=
          RatQ.le_trans hlip_le (RatQ.add_le_add h3uv h2inv)
        have hcomb2 : (RegReal.sub (sinRegC u) (sinRegC v)).approx m ≤
            3 * d + 3 * eps4 + RatQ.ofNat 5 * RatQ.invNat (m + 1) := by
          have h := RatQ.le_trans hsub_le (RatQ.add_le_add_right hcomb1 _)
          have h5 : 3 * d + 3 * eps4 + RatQ.ofNat 2 * RatQ.invNat (m + 1) +
              RatQ.ofNat 3 * RatQ.invNat (m + 1) =
              3 * d + 3 * eps4 + RatQ.ofNat 5 * RatQ.invNat (m + 1) := by
            rw [RatQ.add_assoc (3 * d + 3 * eps4), ← RatQ.add_mul]
            have : RatQ.ofNat 2 + RatQ.ofNat 3 = RatQ.ofNat 5 := by decide
            rw [this]
          rwa [h5] at h
        have hcomb3 := RatQ.le_trans hcomb2 (RatQ.add_le_add_left h5inv (3 * d + 3 * eps4))
        rwa [RatQ.add_assoc (3 * d), h3eps4] at hcomb3
      have hab_dist : ∀ eps : RatQ, 0 < eps → ∃ N0 : Nat, ∀ m : Nat, N0 ≤ m →
          RatQ.abs (xa.approx m - xb.approx m) ≤ d + eps := by
        intro eps heps
        let M := RatQ.ceilNat (1 / (eps / 5))
        refine ⟨M, ?_⟩
        intro m hm
        have hinv := invNat_le_of_ceilNat_le (RatQ.div_pos heps (by decide : (0 : RatQ) < 5)) hm
        have h1 : xa.approx m - xb.approx m ≤ RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
          have h := hab_raw m
          have hs := RatQ.sub_le_sub h (RatQ.le_refl (xb.approx m))
          rwa [RatQ.add_comm (xb.approx m), RatQ.add_sub_cancel] at hs
        have h2 : xb.approx m - xa.approx m ≤ d + RatQ.ofNat 5 * RatQ.invNat (m + 1) := by
          have h : (RegReal.sub xb xa).approx m ≤ d + RatQ.ofNat 2 * RatQ.invNat (m + 1) := hbd_raw m
          have happ := RegReal.approx_add_sub_le xb (RegReal.neg xa) m
          have ha := (RatQ.abs_le_iff.mp happ).1
          change -(RatQ.ofNat 3 * RatQ.invNat (m + 1)) ≤
            (RegReal.sub xb xa).approx m - (xb.approx m + -xa.approx m) at ha
          rw [← RatQ.sub_eq_add_neg] at ha
          have hb := RatQ.add_le_add_right ha (xb.approx m - xa.approx m)
          rw [RatQ.sub_add_cancel] at hb
          have hc := RatQ.add_le_add_left hb (RatQ.ofNat 3 * RatQ.invNat (m + 1))
          rw [← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add] at hc
          have hd_step := RatQ.le_trans hc (RatQ.add_le_add_left h (RatQ.ofNat 3 * RatQ.invNat (m + 1)))
          have h5 : RatQ.ofNat 3 * RatQ.invNat (m + 1) + (d + RatQ.ofNat 2 * RatQ.invNat (m + 1)) =
              d + RatQ.ofNat 5 * RatQ.invNat (m + 1) := by
            rw [RatQ.add_left_comm, ← RatQ.add_mul]
            have : RatQ.ofNat 3 + RatQ.ofNat 2 = RatQ.ofNat 5 := by decide
            rw [this]
          rwa [h5] at hd_step
        have h5eps : RatQ.ofNat 5 * RatQ.invNat (m + 1) ≤ eps := by
          have hm5 := RatQ.mul_le_mul_of_nonneg_left hinv (RatQ.ofNat_nonneg 5)
          have h55 : RatQ.ofNat 5 * (eps / 5) = eps := by
            have h5eq : RatQ.ofNat 5 = 5 := by decide
            rw [h5eq, RatQ.mul_comm, RatQ.div_mul_cancel eps (by decide)]
          rwa [h55] at hm5
        have h2eps : RatQ.ofNat 2 * RatQ.invNat (m + 1) ≤ eps :=
          RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right (by decide : RatQ.ofNat 2 ≤ RatQ.ofNat 5)
            (RatQ.invNat_nonneg (Nat.succ_pos m))) h5eps
        rw [RatQ.abs_le_iff]
        constructor
        · have hneg := RatQ.neg_le_neg (RatQ.le_trans h2 (RatQ.add_le_add_left h5eps d))
          rwa [RatQ.neg_sub] at hneg
        · have h0d : RatQ.ofNat 2 * RatQ.invNat (m + 1) ≤ d + eps := by
            have := RatQ.add_le_add h0 h2eps
            rwa [RatQ.zero_add] at this
          exact RatQ.le_trans h1 h0d
      constructor
      · exact ⟨hboth xa xb hab_dist⟩
      · exact ⟨hboth xb xa (fun eps heps => by
          obtain ⟨N0, hN0⟩ := hab_dist eps heps
          exact ⟨N0, fun m hm => by rw [RatQ.abs_sub_comm]; exact hN0 m hm⟩)⟩

theorem sinCReal_lipschitz_dist {a b : CReal} {d : RatQ} (h0 : 0 ≤ d)
    (h1 : a - CReal.ofRat d ≤ b) (h2 : b ≤ a + CReal.ofRat d) :
    sinCReal a - sinCReal b ≤ CReal.ofRat (9 * d) ∧
    sinCReal b - sinCReal a ≤ CReal.ofRat (9 * d) := by
  have hb_w : b - (a - CReal.ofRat d) ≤ CReal.ofRat (2 * d) := by
    have heq : b - (a - CReal.ofRat d) = (b - a) + CReal.ofRat d := by
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
          ← CReal.add_assoc, ← CReal.sub_eq_add_neg]
    rw [heq]
    have hba : b - a ≤ CReal.ofRat d := by
      have := creal_sub_le_sub h2 (CReal.le_refl a)
      rwa [CReal.add_comm a, CReal.add_sub_cancel] at this
    have hsum := creal_add_le_add hba (CReal.le_refl (CReal.ofRat d))
    rw [← CReal.ofRat_add] at hsum
    have h2d : d + d = 2 * d := by
      have : (2 : RatQ) = 1 + 1 := by decide
      rw [this, RatQ.add_mul, RatQ.one_mul]
    rwa [h2d] at hsum
  have ha_le : a - CReal.ofRat d ≤ a := by
    have h := creal_sub_le_sub (CReal.le_refl a) (CReal.ofRat_le_ofRat.mpr h0)
    change a - CReal.ofRat d ≤ a - 0 at h
    rwa [CReal.sub_zero] at h
  have ha_w : a - (a - CReal.ofRat d) ≤ CReal.ofRat d := by
    have : a - (a - CReal.ofRat d) = CReal.ofRat d := by
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
          ← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add]
    rw [this]; exact CReal.le_refl _
  have h2d_nn : 0 ≤ 2 * d := RatQ.mul_nonneg (by decide) h0
  have hlipB := sinCReal_lipschitz_le h2d_nn h1 hb_w
  have hlipA := sinCReal_lipschitz_le h0 ha_le ha_w
  have h9 : 3 * (2 * d) + 3 * d = 9 * d := by
    rw [← RatQ.mul_assoc, ← RatQ.add_mul]
    have : (3 : RatQ) * 2 + 3 = 9 := by decide
    rw [this]
  constructor
  · have hsum := creal_add_le_add hlipB.1 hlipA.2
    rw [← CReal.ofRat_add, h9, CReal.add_comm, creal_sub_trans_sum] at hsum
    exact hsum
  · have hsum := creal_add_le_add hlipB.2 hlipA.1
    rw [← CReal.ofRat_add, h9, creal_sub_trans_sum] at hsum
    exact hsum

private theorem sinTermQ_even_four_local (x : RatQ) (j : Nat) :
    sinTermQ x (4 * j) = 0 ∧
    sinTermQ x (4 * j + 1) = expTerm x (4 * j + 1) ∧
    sinTermQ x (4 * j + 2) = 0 ∧
    sinTermQ x (4 * j + 3) = -expTerm x (4 * j + 3) := by
  unfold sinTermQ trigCoefSin
  have h0 : (4 * j) % 4 = 0 := by omega
  have h1 : (4 * j + 1) % 4 = 1 := by omega
  have h2 : (4 * j + 2) % 4 = 2 := by omega
  have h3 : (4 * j + 3) % 4 = 3 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; change (0 : RatQ) * _ = 0; exact RatQ.zero_mul _
  · rw [h1]; change RatQ.ofNat 1 * expTerm x (4 * j + 1) = _; exact RatQ.one_mul _
  · rw [h2]; change (0 : RatQ) * _ = 0; exact RatQ.zero_mul _
  · rw [h3]; change (-(1 : RatQ)) * expTerm x (4 * j + 3) = _; rw [RatQ.neg_mul, RatQ.one_mul]

private theorem ratQ_pow_nonneg {x : RatQ} (hx0 : 0 ≤ x) : ∀ k : Nat, 0 ≤ x ^ k
  | 0 => by rw [RatQ.pow_zero]; decide
  | k + 1 => by rw [RatQ.pow_succ]; exact RatQ.mul_nonneg (ratQ_pow_nonneg hx0 k) hx0

private theorem expTerm_pair_step_sin_local {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (m : Nat) :
    expTerm x (2 * m + 3) ≤ expTerm x (2 * m + 1) := by
  unfold expTerm
  have hf3 : fact (2 * m + 3) = (2 * m + 3) * ((2 * m + 2) * fact (2 * m + 1)) := by
    simp only [fact]
  have hden1_pos : (0 : RatQ) < RatQ.ofNat (fact (2 * m + 1)) :=
    RatQ.ofNat_pos (fact_pos (2 * m + 1))
  have hden3_pos : (0 : RatQ) < RatQ.ofNat (fact (2 * m + 3)) :=
    RatQ.ofNat_pos (fact_pos (2 * m + 3))
  rw [RatQ.div_le_iff hden3_pos, RatQ.div_mul_eq_mul_div, RatQ.le_div_iff hden1_pos]
  have hpow : x ^ (2 * m + 3) = x ^ (2 * m + 1) * (x * x) := by
    rw [RatQ.pow_succ, RatQ.pow_succ, RatQ.mul_assoc]
  rw [hpow, hf3, RatQ.ofNat_mul, RatQ.ofNat_mul]
  let P := x ^ (2 * m + 1)
  let F := RatQ.ofNat (fact (2 * m + 1))
  let A := RatQ.ofNat (2 * m + 3)
  let B := RatQ.ofNat (2 * m + 2)
  have hL : P * (x * x) * F = (P * F) * (x * x) := by
    rw [RatQ.mul_assoc, RatQ.mul_comm (x * x) F, ← RatQ.mul_assoc]
  have hR : P * (A * (B * F)) = (P * F) * (A * B) := by
    rw [← RatQ.mul_assoc A B F, RatQ.mul_comm (A * B) F, ← RatQ.mul_assoc]
  change P * (x * x) * F ≤ P * (A * (B * F))
  rw [hL, hR]
  have hfac_nn : 0 ≤ P * F := RatQ.mul_nonneg (ratQ_pow_nonneg hx0 (2 * m + 1)) (RatQ.le_of_lt hden1_pos)
  have hxx : x * x ≤ RatQ.ofNat 4 := by
    have h4 : (2 : RatQ) * 2 = RatQ.ofNat 4 := by decide
    rw [← h4]; exact RatQ.mul_le_mul_of_nonneg hx0 hx2 hx0 hx2
  have hprod_ge : RatQ.ofNat 4 ≤ A * B := by
    change RatQ.ofNat 4 ≤ RatQ.ofNat (2 * m + 3) * RatQ.ofNat (2 * m + 2)
    rw [← RatQ.ofNat_mul]
    exact RatQ.ofNat_le_ofNat (by
      have h1 : 2 ≤ 2 * m + 3 := by omega
      have h2 : 2 ≤ 2 * m + 2 := by omega
      exact Nat.mul_le_mul h1 h2)
  exact RatQ.mul_le_mul_of_nonneg_left (RatQ.le_trans hxx hprod_ge) hfac_nn

private theorem sin_block4_shift2_nonpos {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (j : Nat) :
    sumN (fun i => sinTermQ x (4 * j + 2 + i)) 4 ≤ 0 := by
  have ha := sinTermQ_even_four_local x j
  have hb := sinTermQ_even_four_local x (j + 1)
  rw [sumN_succ, sumN_succ, sumN_succ, sumN_succ, sumN_zero, RatQ.zero_add]
  have e1 : 4 * j + 2 + 1 = 4 * j + 3 := by omega
  have e2 : 4 * j + 2 + 2 = 4 * (j + 1) := by omega
  have e3 : 4 * j + 2 + 3 = 4 * (j + 1) + 1 := by omega
  rw [Nat.add_zero, e1, e2, e3, ha.2.2.1, ha.2.2.2, hb.1, hb.2.1, RatQ.zero_add, RatQ.add_zero]
  have hstep := expTerm_pair_step_sin_local hx0 hx2 (2 * j + 1)
  have he1 : 2 * (2 * j + 1) + 3 = 4 * (j + 1) + 1 := by omega
  have he2 : 2 * (2 * j + 1) + 1 = 4 * j + 3 := by omega
  rw [he1, he2] at hstep
  rw [RatQ.add_comm]
  have h1 := RatQ.sub_nonneg_iff.mpr hstep
  have h2 := RatQ.neg_le_neg h1
  rw [RatQ.neg_zero, RatQ.neg_sub] at h2
  exact h2

theorem sinPartialQ_le_of_four_mul_add_two {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (k : Nat) :
    ∀ t : Nat, sinPartialQ x (4 * (k + t) + 2) ≤ sinPartialQ x (4 * k + 2)
  | 0 => by rw [Nat.add_zero]; exact RatQ.le_refl _
  | t + 1 => by
    have ih := sinPartialQ_le_of_four_mul_add_two hx0 hx2 k t
    unfold sinPartialQ at ih ⊢
    have he : 4 * (k + (t + 1)) + 2 = (4 * (k + t) + 2) + 4 := by omega
    rw [he, sumN_add_split]
    have hblk := sin_block4_shift2_nonpos hx0 hx2 (k + t)
    have h1 := RatQ.add_le_add_left hblk (sumN (sinTermQ x) (4 * (k + t) + 2))
    rw [RatQ.add_zero] at h1
    exact RatQ.le_trans h1 ih

theorem sinQ_le_partial_four_mul_add_two {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) (k : Nat) :
    sinQ x ≤ CReal.ofRat (sinPartialQ x (4 * k + 2)) := by
  refine ⟨?_⟩
  change RegReal.le (sinRegQ x) (RegReal.ofRat (sinPartialQ x (4 * k + 2)))
  apply RegReal.le_of_forall_eps
  intro eps heps
  let M := RatQ.ceilNat (1 / eps)
  refine ⟨M, ?_⟩
  intro m hm
  let N := trigSteps (RatQ.abs x) m
  let t := N + 1
  have hleN : N ≤ 4 * (k + t) + 2 := by omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hleN
  have hmono := sinPartialQ_le_of_four_mul_add_two hx0 hx2 k t
  have hcauchy : RatQ.abs ((sinRegQ x).approx m - sinPartialQ x (4 * (k + t) + 2)) ≤ RatQ.invNat (m + 1) := by
    rw [RatQ.abs_sub_comm]
    change RatQ.abs (sinPartialQ x (4 * (k + t) + 2) - sinPartialQ x N) ≤ _
    rw [hd]; exact sinPartialQ_cauchy x m (Nat.le_refl _) d
  have h1 : (sinRegQ x).approx m ≤ sinPartialQ x (4 * (k + t) + 2) + RatQ.invNat (m + 1) := by
    have ha := (RatQ.abs_le_iff.mp hcauchy).2
    have hb := RatQ.add_le_add_right ha (sinPartialQ x (4 * (k + t) + 2))
    rwa [RatQ.sub_add_cancel, RatQ.add_comm] at hb
  have hinv := invNat_le_of_ceilNat_le heps hm
  exact RatQ.le_trans h1 (RatQ.add_le_add hmono hinv)

theorem sinPartialQ_4_eq_local (x : RatQ) : sinPartialQ x 4 = x - x * x * x / 6 := by
  unfold sinPartialQ
  rw [sumN_succ, sumN_succ, sumN_succ, sumN_succ, sumN_zero, RatQ.zero_add]
  unfold sinTermQ trigCoefSin expTerm fact
  change (0 : RatQ) * _ + (1 : RatQ) * (x ^ 1 / 1) + (0 : RatQ) * _ + (-(1 : RatQ)) * (x ^ 3 / 6) = _
  rw [RatQ.zero_mul, RatQ.zero_add, RatQ.one_mul, RatQ.pow_one, RatQ.div_one,
      RatQ.zero_mul, RatQ.add_zero, RatQ.neg_mul, RatQ.one_mul, ← RatQ.sub_eq_add_neg,
      RatQ.pow_succ, RatQ.pow_succ, RatQ.pow_one]

theorem sinPartialQ_6_eq_local (x : RatQ) :
    sinPartialQ x 6 = x - x * x * x / 6 + x * x * x * x * x / 120 := by
  unfold sinPartialQ
  rw [sumN_succ, sumN_succ]
  have h4 : sumN (sinTermQ x) 4 = x - x * x * x / 6 := sinPartialQ_4_eq_local x
  rw [h4]
  unfold sinTermQ trigCoefSin expTerm fact
  change x - x * x * x / 6 + (0 : RatQ) * _ + (1 : RatQ) * (x ^ 5 / 120) = _
  rw [RatQ.zero_mul, RatQ.add_zero, RatQ.one_mul,
      RatQ.pow_succ, RatQ.pow_succ, RatQ.pow_succ, RatQ.pow_succ, RatQ.pow_one]

private theorem creal_pow3_diff_le {a b : CReal} {d : RatQ} (hd : 0 ≤ d)
    (ha0 : 0 ≤ a) (ha2 : a ≤ CReal.ofRat 2) (hb0 : 0 ≤ b) (hb2 : b ≤ CReal.ofRat 2)
    (h1 : a - CReal.ofRat d ≤ b) (h2 : b ≤ a + CReal.ofRat d) :
    a * a * a - b * b * b ≤ CReal.ofRat (12 * d) ∧
    b * b * b - a * a * a ≤ CReal.ofRat (12 * d) := by
  have hsq_bd : ∀ u v : CReal, 0 ≤ u → u ≤ CReal.ofRat 2 → 0 ≤ v → v ≤ CReal.ofRat 2 →
      u * u + u * v + v * v ≤ CReal.ofRat 12 := by
    intro u v hu0 hu2 hv0 hv2
    have h1 := creal_mul_le_mul_of_nonneg hu0 hu2 hu0 hu2
    have h2 := creal_mul_le_mul_of_nonneg hu0 hu2 hv0 hv2
    have h3 := creal_mul_le_mul_of_nonneg hv0 hv2 hv0 hv2
    have hs := creal_add_le_add (creal_add_le_add h1 h2) h3
    rw [← CReal.ofRat_mul, ← CReal.ofRat_add, ← CReal.ofRat_add] at hs
    exact CReal.le_trans hs (CReal.ofRat_le_ofRat.mpr (by decide))
  have hsq_nn : ∀ u v : CReal, 0 ≤ u → 0 ≤ v → 0 ≤ u * u + u * v + v * v := by
    intro u v hu0 hv0
    have h1 := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hu0 (CReal.le_refl 0) hu0
    have h2 := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hu0 (CReal.le_refl 0) hv0
    have h3 := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hv0 (CReal.le_refl 0) hv0
    rw [CReal.zero_mul] at h1 h2 h3
    have hs := creal_add_le_add (creal_add_le_add h1 h2) h3
    rwa [CReal.add_zero, CReal.add_zero] at hs
  have hfac : ∀ u v : CReal, u * u * u - v * v * v = (u - v) * (u * u + u * v + v * v) := by
    intro u v
    rw [CReal.mul_add, CReal.mul_add, CReal.sub_mul, CReal.sub_mul, CReal.sub_mul]
    have e1 : u * (u * u) = u * u * u := (CReal.mul_assoc u u u).symm
    have e2 : v * (u * u) = u * (u * v) := by rw [CReal.mul_comm v, CReal.mul_assoc]
    have e3 : v * (u * v) = u * (v * v) := by rw [CReal.mul_left_comm v u v]
    have e4 : v * (v * v) = v * v * v := (CReal.mul_assoc v v v).symm
    rw [e1, e2, e3, e4, creal_sub_trans_sum, creal_sub_trans_sum]
  have hab_d : a - b ≤ CReal.ofRat d := by
    have h := creal_add_le_add h1 (CReal.le_refl (CReal.ofRat d))
    rw [CReal.sub_add_cancel] at h
    have h' := creal_sub_le_sub h (CReal.le_refl b)
    rwa [CReal.add_comm b, CReal.add_sub_cancel] at h'
  have hba_d : b - a ≤ CReal.ofRat d := by
    have h' := creal_sub_le_sub h2 (CReal.le_refl a)
    rwa [CReal.add_comm a, CReal.add_sub_cancel] at h'
  constructor
  · rw [hfac a b]
    have hm1 := creal_mul_le_mul_of_nonneg_right (hsq_nn a b ha0 hb0) hab_d
    have hm2 := creal_mul_le_mul_of_nonneg_left (CReal.ofRat_le_ofRat.mpr hd) (hsq_bd a b ha0 ha2 hb0 hb2)
    rw [← CReal.ofRat_mul, RatQ.mul_comm d 12] at hm2
    exact CReal.le_trans hm1 hm2
  · rw [hfac b a]
    have hm1 := creal_mul_le_mul_of_nonneg_right (hsq_nn b a hb0 ha0) hba_d
    have hm2 := creal_mul_le_mul_of_nonneg_left (CReal.ofRat_le_ofRat.mpr hd) (hsq_bd b a hb0 hb2 ha0 ha2)
    rw [← CReal.ofRat_mul, RatQ.mul_comm d 12] at hm2
    exact CReal.le_trans hm1 hm2

private theorem creal_pow5_diff_le {a b : CReal} {d : RatQ} (hd : 0 ≤ d)
    (ha0 : 0 ≤ a) (ha2 : a ≤ CReal.ofRat 2) (hb0 : 0 ≤ b) (hb2 : b ≤ CReal.ofRat 2)
    (h1 : a - CReal.ofRat d ≤ b) (h2 : b ≤ a + CReal.ofRat d) :
    a * a * a * a * a - b * b * b * b * b ≤ CReal.ofRat (80 * d) ∧
    b * b * b * b * b - a * a * a * a * a ≤ CReal.ofRat (80 * d) := by
  have hstep : ∀ u v : CReal, 0 ≤ u → u ≤ CReal.ofRat 2 → 0 ≤ v → v ≤ CReal.ofRat 2 →
      u - v ≤ CReal.ofRat d →
      u * u * u * u * u - v * v * v * v * v ≤ CReal.ofRat (80 * d) := by
    intro u v hu0 hu2 hv0 hv2 huv
    have hu2' : 0 ≤ u * u ∧ u * u ≤ CReal.ofRat 4 := by
      refine ⟨?_, ?_⟩
      · have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hu0 (CReal.le_refl 0) hu0
        rwa [CReal.zero_mul] at this
      · have := creal_mul_le_mul_of_nonneg hu0 hu2 hu0 hu2
        rw [← CReal.ofRat_mul] at this
        exact CReal.le_trans this (CReal.ofRat_le_ofRat.mpr (by decide))
    have hv2' : 0 ≤ v * v ∧ v * v ≤ CReal.ofRat 4 := by
      refine ⟨?_, ?_⟩
      · have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hv0 (CReal.le_refl 0) hv0
        rwa [CReal.zero_mul] at this
      · have := creal_mul_le_mul_of_nonneg hv0 hv2 hv0 hv2
        rw [← CReal.ofRat_mul] at this
        exact CReal.le_trans this (CReal.ofRat_le_ofRat.mpr (by decide))
    have h4bd : u * u * u * u + u * u * u * v + u * u * v * v + u * v * v * v + v * v * v * v ≤
        CReal.ofRat 80 := by
      have t1 : u * u * u * u ≤ CReal.ofRat 16 := by
        have h := creal_mul_le_mul_of_nonneg hu2'.1 hu2'.2 hu2'.1 hu2'.2
        rw [← CReal.ofRat_mul, ← CReal.mul_assoc] at h
        exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
      have t2 : u * u * u * v ≤ CReal.ofRat 16 := by
        have hu3 := creal_mul_le_mul_of_nonneg hu2'.1 hu2'.2 hu0 hu2
        have h := creal_mul_le_mul_of_nonneg
          (by have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hu2'.1 (CReal.le_refl 0) hu0; rwa [CReal.zero_mul] at this)
          hu3 hv0 hv2
        rw [← CReal.ofRat_mul, ← CReal.ofRat_mul] at h
        exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
      have t3 : u * u * v * v ≤ CReal.ofRat 16 := by
        have h := creal_mul_le_mul_of_nonneg hu2'.1 hu2'.2 hv2'.1 hv2'.2
        rw [← CReal.ofRat_mul, ← CReal.mul_assoc] at h
        exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
      have t4 : u * v * v * v ≤ CReal.ofRat 16 := by
        have huv2 := creal_mul_le_mul_of_nonneg hu0 hu2 hv2'.1 hv2'.2
        have h := creal_mul_le_mul_of_nonneg
          (by have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hu0 (CReal.le_refl 0) hv2'.1; rwa [CReal.zero_mul] at this)
          huv2 hv0 hv2
        rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.mul_assoc u v v] at h
        exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
      have t5 : v * v * v * v ≤ CReal.ofRat 16 := by
        have h := creal_mul_le_mul_of_nonneg hv2'.1 hv2'.2 hv2'.1 hv2'.2
        rw [← CReal.ofRat_mul, ← CReal.mul_assoc] at h
        exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
      have hs := creal_add_le_add (creal_add_le_add (creal_add_le_add (creal_add_le_add t1 t2) t3) t4) t5
      rw [← CReal.ofRat_add, ← CReal.ofRat_add, ← CReal.ofRat_add, ← CReal.ofRat_add] at hs
      exact CReal.le_trans hs (CReal.ofRat_le_ofRat.mpr (by decide))
    have h4nn : 0 ≤ u * u * u * u + u * u * u * v + u * u * v * v + u * v * v * v + v * v * v * v := by
      have n1 : 0 ≤ u * u * u * u := by
        have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hu2'.1 (CReal.le_refl 0) hu2'.1
        rwa [CReal.zero_mul, ← CReal.mul_assoc] at this
      have n2 : 0 ≤ u * u * u * v := by
        have hu3 : 0 ≤ u * u * u := by
          have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hu2'.1 (CReal.le_refl 0) hu0
          rwa [CReal.zero_mul] at this
        have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hu3 (CReal.le_refl 0) hv0
        rwa [CReal.zero_mul] at this
      have n3 : 0 ≤ u * u * v * v := by
        have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hu2'.1 (CReal.le_refl 0) hv2'.1
        rwa [CReal.zero_mul, ← CReal.mul_assoc] at this
      have n4 : 0 ≤ u * v * v * v := by
        have huv1 : 0 ≤ u * v := by
          have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hu0 (CReal.le_refl 0) hv0
          rwa [CReal.zero_mul] at this
        have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) huv1 (CReal.le_refl 0) hv2'.1
        rwa [CReal.zero_mul, ← CReal.mul_assoc] at this
      have n5 : 0 ≤ v * v * v * v := by
        have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hv2'.1 (CReal.le_refl 0) hv2'.1
        rwa [CReal.zero_mul, ← CReal.mul_assoc] at this
      have hs := creal_add_le_add (creal_add_le_add (creal_add_le_add (creal_add_le_add n1 n2) n3) n4) n5
      rwa [CReal.add_zero, CReal.add_zero, CReal.add_zero, CReal.add_zero] at hs
    have hfac : u * u * u * u * u - v * v * v * v * v =
        (u - v) * (u * u * u * u + u * u * u * v + u * u * v * v + u * v * v * v + v * v * v * v) := by
      rw [CReal.mul_add, CReal.mul_add, CReal.mul_add, CReal.mul_add]
      simp only [CReal.sub_mul]
      have e1 : u * (u * u * u * u) = u * u * u * u * u := by
        rw [← CReal.mul_assoc, ← CReal.mul_assoc, ← CReal.mul_assoc]
      have e2 : v * (u * u * u * u) = u * (u * u * u * v) := by
        calc v * (u * u * u * u) = u * u * u * u * v := CReal.mul_comm _ _
          _ = ((u * (u * u)) * u) * v := by rw [CReal.mul_assoc u u u]
          _ = (u * (u * u * u)) * v := by rw [CReal.mul_assoc u (u * u) u]
          _ = u * (u * u * u * v) := CReal.mul_assoc u (u * u * u) v
      have e3 : v * (u * u * u * v) = u * (u * u * v * v) := by
        rw [CReal.mul_left_comm v (u * u * u) v, ← CReal.mul_assoc (u * u * u) v v,
            CReal.mul_assoc u u u, CReal.mul_assoc u (u * u) v,
            CReal.mul_assoc u (u * u * v) v, CReal.mul_assoc u u v]
      have e4 : v * (u * u * v * v) = u * (u * v * v * v) := by
        rw [CReal.mul_assoc (u * u) v v, CReal.mul_left_comm v (u * u) (v * v),
            CReal.mul_assoc u u (v * (v * v)), ← CReal.mul_assoc u v (v * v),
            ← CReal.mul_assoc (u * v) v v]
      have e5 : v * (u * v * v * v) = u * (v * v * v * v) := by
        rw [CReal.mul_assoc u v v, CReal.mul_assoc u (v * v) v,
            CReal.mul_left_comm v u ((v * v) * v), ← CReal.mul_assoc v (v * v) v,
            ← CReal.mul_assoc v v v]
      have e6 : v * (v * v * v * v) = v * v * v * v * v := by
        rw [← CReal.mul_assoc, ← CReal.mul_assoc, ← CReal.mul_assoc]
      rw [e1, e2, e3, e4, e5, e6,
          creal_sub_trans_sum, creal_sub_trans_sum, creal_sub_trans_sum, creal_sub_trans_sum]
    rw [hfac]
    have hm1 := creal_mul_le_mul_of_nonneg_right h4nn huv
    have hm2 := creal_mul_le_mul_of_nonneg_left (CReal.ofRat_le_ofRat.mpr hd) h4bd
    rw [← CReal.ofRat_mul, RatQ.mul_comm d 80] at hm2
    exact CReal.le_trans hm1 hm2
  have hab_d : a - b ≤ CReal.ofRat d := by
    have h := creal_add_le_add h1 (CReal.le_refl (CReal.ofRat d))
    rw [CReal.sub_add_cancel] at h
    have h' := creal_sub_le_sub h (CReal.le_refl b)
    rwa [CReal.add_comm b, CReal.add_sub_cancel] at h'
  have hba_d : b - a ≤ CReal.ofRat d := by
    have h' := creal_sub_le_sub h2 (CReal.le_refl a)
    rwa [CReal.add_comm a, CReal.add_sub_cancel] at h'
  exact ⟨hstep a b ha0 ha2 hb0 hb2 hab_d, hstep b a hb0 hb2 ha0 ha2 hba_d⟩

theorem sinCReal_taylor_bounds_on_0_2 {x : CReal} (hx0 : 0 ≤ x) (hx2 : x ≤ CReal.ofRat 2) :
    x - x * x * x * CReal.ofRat ((1 : RatQ) / 6) ≤ sinCReal x ∧
    sinCReal x ≤ x - x * x * x * CReal.ofRat ((1 : RatQ) / 6) +
      x * x * x * x * x * CReal.ofRat ((1 : RatQ) / 120) := by
  constructor
  · apply creal_le_of_forall_add_ofRat
    intro eps heps
    have hd_pos : 0 < eps / 16 := RatQ.div_pos heps (by decide : (0 : RatQ) < 16)
    obtain ⟨q, hq0, hq2, hlo, hhi⟩ := creal_rat_approx_in_bounds hx0 hx2 (eps / 16) hd_pos
    have hsin_q := sinQ_ge_partial_four_mul hq0 hq2 1
    rw [sinPartialQ_4_eq_local, ← sinCReal_ofRat] at hsin_q
    have hlip_sin := (sinCReal_lipschitz_dist (RatQ.le_of_lt hd_pos) hlo hhi).2
    have hlip_p3 := (creal_pow3_diff_le (RatQ.le_of_lt hd_pos) hx0 hx2
      (CReal.ofRat_le_ofRat.mpr hq0) (CReal.ofRat_le_ofRat.mpr hq2) hlo hhi).2
    have hxq : x - CReal.ofRat q ≤ CReal.ofRat (eps / 16) := by
      have h := creal_add_le_add hlo (CReal.le_refl (CReal.ofRat (eps / 16)))
      rw [CReal.sub_add_cancel] at h
      have h' := creal_sub_le_sub h (CReal.le_refl (CReal.ofRat q))
      rwa [CReal.add_comm (CReal.ofRat q), CReal.add_sub_cancel] at h'
    have hp3_s : (CReal.ofRat q * CReal.ofRat q * CReal.ofRat q - x * x * x) *
        CReal.ofRat ((1 : RatQ) / 6) ≤ CReal.ofRat (2 * (eps / 16)) := by
      have hm := creal_mul_le_mul_of_nonneg_right
        (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 6)) hlip_p3
      rw [← CReal.ofRat_mul (12 * (eps / 16)) ((1 : RatQ) / 6)] at hm
      have h126 : 12 * (eps / 16) * (1 / 6) = 2 * (eps / 16) := by
        rw [RatQ.mul_comm (12 : RatQ), RatQ.mul_assoc, RatQ.mul_comm (eps / 16)]
        have : (12 : RatQ) * (1 / 6) = 2 := by decide
        rw [this]
      rwa [h126] at hm
    have hq_poly : CReal.ofRat (q - q * q * q / 6) =
        CReal.ofRat q - CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat ((1 : RatQ) / 6) := by
      have hd6 : q * q * q / 6 = q * q * q * (1 / 6) := by
        rw [← RatQ.mul_div_assoc, RatQ.mul_one]
      rw [hd6, CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_mul]
    rw [hq_poly] at hsin_q
    have hdiff_poly : (x - x * x * x * CReal.ofRat ((1 : RatQ) / 6)) -
        (CReal.ofRat q - CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat ((1 : RatQ) / 6)) =
        (x - CReal.ofRat q) +
        (CReal.ofRat q * CReal.ofRat q * CReal.ofRat q - x * x * x) * CReal.ofRat ((1 : RatQ) / 6) := by
      rw [CReal.sub_mul]
      simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
      rw [CReal.add_assoc x,
          CReal.add_left_comm (-(x * x * x * CReal.ofRat ((1 : RatQ) / 6))) (-CReal.ofRat q),
          ← CReal.add_assoc x,
          CReal.add_comm (-(x * x * x * CReal.ofRat ((1 : RatQ) / 6)))]
    have h12 : (x - x * x * x * CReal.ofRat ((1 : RatQ) / 6)) - sinCReal x ≤
        CReal.ofRat (12 * (eps / 16)) := by
      have hsplit : (x - x * x * x * CReal.ofRat ((1 : RatQ) / 6)) - sinCReal x =
          ((x - x * x * x * CReal.ofRat ((1 : RatQ) / 6)) -
            (CReal.ofRat q - CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat ((1 : RatQ) / 6))) +
          ((CReal.ofRat q - CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat ((1 : RatQ) / 6)) -
            sinCReal (CReal.ofRat q)) +
          (sinCReal (CReal.ofRat q) - sinCReal x) := by
        rw [creal_sub_trans_sum, creal_sub_trans_sum]
      rw [hsplit, hdiff_poly]
      have hmid : (CReal.ofRat q - CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat ((1 : RatQ) / 6)) -
          sinCReal (CReal.ofRat q) ≤ 0 := by
        have h := creal_sub_le_sub hsin_q (CReal.le_refl (sinCReal (CReal.ofRat q)))
        rwa [CReal.sub_self] at h
      have htot := creal_add_le_add (creal_add_le_add (creal_add_le_add hxq hp3_s) hmid) hlip_sin
      rw [CReal.add_zero, ← CReal.ofRat_add, ← CReal.ofRat_add] at htot
      have h12e : eps / 16 + 2 * (eps / 16) + 9 * (eps / 16) = 12 * (eps / 16) := by
        have h1 : eps / 16 + 2 * (eps / 16) = 3 * (eps / 16) := by
          have : (3 : RatQ) = 1 + 2 := by decide
          rw [this, RatQ.add_mul, RatQ.one_mul]
        rw [h1, ← RatQ.add_mul]
        have : (3 : RatQ) + 9 = 12 := by decide
        rw [this]
      rwa [h12e] at htot
    have h12le : 12 * (eps / 16) ≤ eps := by
      have heq : 12 * (eps / 16) = (12 / 16) * eps := by
        rw [← RatQ.mul_div_assoc, RatQ.mul_comm 12 eps, RatQ.mul_div_assoc, RatQ.mul_comm eps]
      rw [heq]
      have h1216 : (12 : RatQ) / 16 ≤ 1 := by decide
      have := RatQ.mul_le_mul_of_nonneg_right h1216 (RatQ.le_of_lt heps)
      rwa [RatQ.one_mul] at this
    have hstep := creal_add_le_add (CReal.le_trans h12 (CReal.ofRat_le_ofRat.mpr h12le))
      (CReal.le_refl (sinCReal x))
    rwa [CReal.sub_add_cancel, CReal.add_comm (CReal.ofRat eps)] at hstep
  · apply creal_le_of_forall_add_ofRat
    intro eps heps
    have hd_pos : 0 < eps / 16 := RatQ.div_pos heps (by decide : (0 : RatQ) < 16)
    obtain ⟨q, hq0, hq2, hlo, hhi⟩ := creal_rat_approx_in_bounds hx0 hx2 (eps / 16) hd_pos
    have hsin_q := sinQ_le_partial_four_mul_add_two hq0 hq2 1
    rw [sinPartialQ_6_eq_local, ← sinCReal_ofRat] at hsin_q
    have hlip_sin := (sinCReal_lipschitz_dist (RatQ.le_of_lt hd_pos) hlo hhi).1
    have hlip_p3 := (creal_pow3_diff_le (RatQ.le_of_lt hd_pos) hx0 hx2
      (CReal.ofRat_le_ofRat.mpr hq0) (CReal.ofRat_le_ofRat.mpr hq2) hlo hhi).1
    have hlip_p5 := (creal_pow5_diff_le (RatQ.le_of_lt hd_pos) hx0 hx2
      (CReal.ofRat_le_ofRat.mpr hq0) (CReal.ofRat_le_ofRat.mpr hq2) hlo hhi).2
    have hqx : CReal.ofRat q - x ≤ CReal.ofRat (eps / 16) := by
      have h' := creal_sub_le_sub hhi (CReal.le_refl x)
      rwa [CReal.add_comm x, CReal.add_sub_cancel] at h'
    have hp3_s : (x * x * x - CReal.ofRat q * CReal.ofRat q * CReal.ofRat q) *
        CReal.ofRat ((1 : RatQ) / 6) ≤ CReal.ofRat (2 * (eps / 16)) := by
      have hm := creal_mul_le_mul_of_nonneg_right
        (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 6)) hlip_p3
      rw [← CReal.ofRat_mul (12 * (eps / 16)) ((1 : RatQ) / 6)] at hm
      have h126 : 12 * (eps / 16) * (1 / 6) = 2 * (eps / 16) := by
        rw [RatQ.mul_comm (12 : RatQ), RatQ.mul_assoc, RatQ.mul_comm (eps / 16)]
        have : (12 : RatQ) * (1 / 6) = 2 := by decide
        rw [this]
      rwa [h126] at hm
    have hp5_s : (CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat q -
        x * x * x * x * x) * CReal.ofRat ((1 : RatQ) / 120) ≤ CReal.ofRat (eps / 16) := by
      have hm := creal_mul_le_mul_of_nonneg_right
        (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 120)) hlip_p5
      rw [← CReal.ofRat_mul (80 * (eps / 16)) ((1 : RatQ) / 120)] at hm
      have h80 : 80 * (eps / 16) * (1 / 120) ≤ eps / 16 := by
        rw [RatQ.mul_comm (80 : RatQ), RatQ.mul_assoc, RatQ.mul_comm (eps / 16)]
        have hle : (80 : RatQ) * (1 / 120) ≤ 1 := by decide
        have := RatQ.mul_le_mul_of_nonneg_right hle (RatQ.le_of_lt hd_pos)
        rwa [RatQ.one_mul] at this
      exact CReal.le_trans hm (CReal.ofRat_le_ofRat.mpr h80)
    have hq_poly : CReal.ofRat (q - q * q * q / 6 + q * q * q * q * q / 120) =
        CReal.ofRat q - CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat ((1 : RatQ) / 6) +
        CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat ((1 : RatQ) / 120) := by
      have hd6 : q * q * q / 6 = q * q * q * (1 / 6) := by rw [← RatQ.mul_div_assoc, RatQ.mul_one]
      have hd120 : q * q * q * q * q / 120 = q * q * q * q * q * (1 / 120) := by
        rw [← RatQ.mul_div_assoc, RatQ.mul_one]
      rw [hd6, hd120, CReal.ofRat_add, CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_mul,
          CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_mul, CReal.ofRat_mul]
    rw [hq_poly] at hsin_q
    let Px := x - x * x * x * CReal.ofRat ((1 : RatQ) / 6) +
      x * x * x * x * x * CReal.ofRat ((1 : RatQ) / 120)
    let Pq := CReal.ofRat q - CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat ((1 : RatQ) / 6) +
      CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat ((1 : RatQ) / 120)
    have hdiff_poly : Pq - Px =
        (CReal.ofRat q - x) +
        (x * x * x - CReal.ofRat q * CReal.ofRat q * CReal.ofRat q) * CReal.ofRat ((1 : RatQ) / 6) +
        (CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat q * CReal.ofRat q - x * x * x * x * x) *
          CReal.ofRat ((1 : RatQ) / 120) := by
      dsimp only [Px, Pq]
      rw [CReal.sub_mul, CReal.sub_mul]
      simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
      have h6 : ∀ a b c d e f : CReal,
          ((a + b) + c) + ((d + e) + f) = ((a + d) + (e + b)) + (c + f) := by
        intro a b c d e f
        rw [CReal.add_assoc (a + b), CReal.add_left_comm c (d + e),
            ← CReal.add_assoc (a + b), CReal.add_assoc a b,
            CReal.add_left_comm b d, ← CReal.add_assoc a d,
            CReal.add_comm b e, CReal.add_assoc (a + d)]
      exact h6 _ _ _ _ _ _
    have h13 : sinCReal x - Px ≤ CReal.ofRat (13 * (eps / 16)) := by
      have hsplit : sinCReal x - Px =
          (sinCReal x - sinCReal (CReal.ofRat q)) +
          (sinCReal (CReal.ofRat q) - Pq) +
          (Pq - Px) := by
        rw [creal_sub_trans_sum, creal_sub_trans_sum]
      rw [hsplit, hdiff_poly]
      have hmid : sinCReal (CReal.ofRat q) - Pq ≤ 0 := by
        have h := creal_sub_le_sub hsin_q (CReal.le_refl Pq)
        rwa [CReal.sub_self] at h
      have htot := creal_add_le_add (creal_add_le_add hlip_sin hmid)
        (creal_add_le_add (creal_add_le_add hqx hp3_s) hp5_s)
      rw [CReal.add_zero, ← CReal.ofRat_add, ← CReal.ofRat_add, ← CReal.ofRat_add] at htot
      have h13e : 9 * (eps / 16) + (eps / 16 + 2 * (eps / 16) + eps / 16) = 13 * (eps / 16) := by
        have h1 : eps / 16 + 2 * (eps / 16) = 3 * (eps / 16) := by
          have : (3 : RatQ) = 1 + 2 := by decide
          rw [this, RatQ.add_mul, RatQ.one_mul]
        have h2 : 3 * (eps / 16) + eps / 16 = 4 * (eps / 16) := by
          have : (4 : RatQ) = 3 + 1 := by decide
          rw [this, RatQ.add_mul, RatQ.one_mul]
        rw [h1, h2, ← RatQ.add_mul]
        have : (9 : RatQ) + 4 = 13 := by decide
        rw [this]
      rwa [h13e] at htot
    have h13le : 13 * (eps / 16) ≤ eps := by
      have heq : 13 * (eps / 16) = (13 / 16) * eps := by
        rw [← RatQ.mul_div_assoc, RatQ.mul_comm 13 eps, RatQ.mul_div_assoc, RatQ.mul_comm eps]
      rw [heq]
      have h1316 : (13 : RatQ) / 16 ≤ 1 := by decide
      have := RatQ.mul_le_mul_of_nonneg_right h1316 (RatQ.le_of_lt heps)
      rwa [RatQ.one_mul] at this
    have hstep := creal_add_le_add (CReal.le_trans h13 (CReal.ofRat_le_ofRat.mpr h13le))
      (CReal.le_refl Px)
    rwa [CReal.sub_add_cancel, CReal.add_comm (CReal.ofRat eps)] at hstep

theorem sinCReal_ge_half_on_0_8_5 {x : CReal} (hx0 : 0 ≤ x)
    (hx1 : x ≤ CReal.ofRat ((8 : RatQ) / 5)) :
    CReal.ofRat ((1 : RatQ) / 2) * x ≤ sinCReal x := by
  have hx2 : x ≤ CReal.ofRat 2 := CReal.le_trans hx1 (CReal.ofRat_le_ofRat.mpr (by decide))
  have ht := (sinCReal_taylor_bounds_on_0_2 hx0 hx2).1
  refine CReal.le_trans ?_ ht
  have hsq : x * x ≤ CReal.ofRat ((64 : RatQ) / 25) := by
    have h := creal_mul_le_mul_of_nonneg hx0 hx1 hx0 hx1
    rw [← CReal.ofRat_mul] at h
    exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
  have hsq_le3 : x * x * CReal.ofRat ((1 : RatQ) / 6) ≤ CReal.ofRat ((1 : RatQ) / 2) := by
    have h := creal_mul_le_mul_of_nonneg_right
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 6)) hsq
    rw [← CReal.ofRat_mul] at h
    exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
  have hmul := creal_mul_le_mul_of_nonneg_left hx0 hsq_le3
  have hL : x * (x * x * CReal.ofRat ((1 : RatQ) / 6)) = x * x * x * CReal.ofRat ((1 : RatQ) / 6) := by
    simp only [CReal.mul_assoc]
  rw [hL, CReal.mul_comm x (CReal.ofRat ((1 : RatQ) / 2))] at hmul
  have hsub := creal_sub_le_sub (CReal.le_refl x) hmul
  have hhalf : x - CReal.ofRat ((1 : RatQ) / 2) * x = CReal.ofRat ((1 : RatQ) / 2) * x := by
    have h1 : x = CReal.ofRat ((1 : RatQ) / 2) * x + CReal.ofRat ((1 : RatQ) / 2) * x := by
      rw [← CReal.add_mul, ← CReal.ofRat_add]
      have : (1 : RatQ) / 2 + 1 / 2 = 1 := by decide
      rw [this]; exact (CReal.one_mul x).symm
    calc x - CReal.ofRat ((1 : RatQ) / 2) * x
        = (CReal.ofRat ((1 : RatQ) / 2) * x + CReal.ofRat ((1 : RatQ) / 2) * x) -
            CReal.ofRat ((1 : RatQ) / 2) * x := by rw [← h1]
      _ = CReal.ofRat ((1 : RatQ) / 2) * x := CReal.add_sub_cancel _ _
  rwa [hhalf] at hsub

/-- WHNF-safe wrapper around `CReal` inequality `a ≤ b` preventing kernel reduction
    through `RegReal.add` into `trisectIter` when `piCReal = piHalf + piHalf` appears. -/
structure SafeLe (a b : CReal) : Prop where
  le : a ≤ b

theorem piHalf_bounds :
    SafeLe (CReal.ofRat ((3 : RatQ) / 2)) piHalf ∧ SafeLe piHalf (CReal.ofRat ((8 : RatQ) / 5)) :=
  ⟨⟨NestedTower.lo_le_toCReal (trisectTower piHalfBox) 0⟩,
   ⟨NestedTower.toCReal_le_hi (trisectTower piHalfBox) 0⟩⟩

private theorem piCReal_bounds_from_half {p : CReal}
    (hlo : SafeLe (CReal.ofRat ((3 : RatQ) / 2)) p) (hhi : SafeLe p (CReal.ofRat ((8 : RatQ) / 5))) :
    SafeLe (CReal.ofRat 3) (p + p) ∧ SafeLe (p + p) (CReal.ofRat ((16 : RatQ) / 5)) := by
  constructor
  · have hsum := creal_add_le_add hlo.le hlo.le
    rw [← CReal.ofRat_add] at hsum
    have hq : (3 : RatQ) ≤ (3 : RatQ) / 2 + (3 : RatQ) / 2 := by decide
    exact ⟨CReal.le_trans (CReal.ofRat_le_ofRat.mpr hq) hsum⟩
  · have hsum := creal_add_le_add hhi.le hhi.le
    rw [← CReal.ofRat_add] at hsum
    have hq : (8 : RatQ) / 5 + (8 : RatQ) / 5 ≤ (16 : RatQ) / 5 := by decide
    exact ⟨CReal.le_trans hsum (CReal.ofRat_le_ofRat.mpr hq)⟩

theorem piCReal_bounds_coarse :
    SafeLe (CReal.ofRat 3) piCReal ∧ SafeLe piCReal (CReal.ofRat ((16 : RatQ) / 5)) := by
  have hpi : piCReal = piHalf + piHalf := rfl
  rw [hpi]
  exact piCReal_bounds_from_half piHalf_bounds.1 piHalf_bounds.2

theorem core_sinCReal_pi_sub (x : CReal) : sinCReal (piCReal - x) = sinCReal x := by
  rw [CReal.sub_eq_add_neg, sinCReal_add, sinCReal_pi, cosCReal_pi, sinCReal_neg,
      CReal.zero_mul, CReal.zero_add, CReal.mul_neg]
  change -(CReal.ofRat (-1) * sinCReal x) = sinCReal x
  rw [CReal.ofRat_neg, CReal.neg_mul, CReal.neg_neg]
  exact CReal.one_mul (sinCReal x)

theorem core_cosCReal_pi_sub (x : CReal) : cosCReal (piCReal - x) = -cosCReal x := by
  rw [CReal.sub_eq_add_neg, cosCReal_add, cosCReal_pi, sinCReal_pi, cosCReal_neg,
      CReal.zero_mul, CReal.sub_zero, CReal.ofRat_neg, CReal.neg_mul]
  exact congrArg (- ·) (CReal.one_mul (cosCReal x))

def sinPiRatLower (r : RatQ) : RatQ :=
  if r ≤ (1 : RatQ) / 2 then ((3 : RatQ) / 2) * r else ((3 : RatQ) / 2) * (1 - r)

theorem sinPiRatLower_pos {r : RatQ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < sinPiRatLower r := by
  unfold sinPiRatLower
  split
  · exact RatQ.mul_pos (by decide) hr0
  · exact RatQ.mul_pos (by decide) (ratQ_sub_pos_of_lt hr1)

private theorem sinCReal_rat_mul_ge_lower_aux {p : CReal}
    (hp_lo : SafeLe (CReal.ofRat 3) p) (hp_hi : SafeLe p (CReal.ofRat ((16 : RatQ) / 5)))
    (hsym_fn : ∀ x : CReal, sinCReal (p - x) = sinCReal x)
    {r : RatQ} (hr0 : 0 < r) (hr1 : r < 1) :
    SafeLe (CReal.ofRat (sinPiRatLower r)) (sinCReal (CReal.ofRat r * p)) := by
  have hpi_nn : (0 : CReal) ≤ p :=
    CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 3)) hp_lo.le
  unfold sinPiRatLower
  by_cases hhalf : r ≤ (1 : RatQ) / 2
  · simp only [hhalf, ↓reduceIte]
    have hx0 : 0 ≤ CReal.ofRat r * p := by
      have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0)
        (CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt hr0)) (CReal.le_refl 0) hpi_nn
      rwa [CReal.zero_mul] at this
    have hx1 : CReal.ofRat r * p ≤ CReal.ofRat ((8 : RatQ) / 5) := by
      have h1 := creal_mul_le_mul_of_nonneg_right hpi_nn (CReal.ofRat_le_ofRat.mpr hhalf)
      have h2 := creal_mul_le_mul_of_nonneg_left
        (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 2)) hp_hi.le
      rw [← CReal.ofRat_mul] at h2
      have hq : ((1 : RatQ) / 2) * ((16 : RatQ) / 5) ≤ (8 : RatQ) / 5 := by decide
      exact CReal.le_trans (CReal.le_trans h1 h2) (CReal.ofRat_le_ofRat.mpr hq)
    have hs := sinCReal_ge_half_on_0_8_5 hx0 hx1
    have hlow : CReal.ofRat (((3 : RatQ) / 2) * r) ≤ CReal.ofRat ((1 : RatQ) / 2) * (CReal.ofRat r * p) := by
      have h1 := creal_mul_le_mul_of_nonneg_left (CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt hr0)) hp_lo.le
      have h2 := creal_mul_le_mul_of_nonneg_left
        (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 2)) h1
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul] at h2
      have hq : ((3 : RatQ) / 2) * r = (1 / 2) * (r * 3) := by
        rw [RatQ.mul_comm r 3, ← RatQ.mul_assoc]
        have : (1 : RatQ) / 2 * 3 = 3 / 2 := by decide
        rw [this]
      rwa [hq]
    exact ⟨CReal.le_trans hlow hs⟩
  · simp only [hhalf, ↓reduceIte]
    have h1r0 : 0 < 1 - r := ratQ_sub_pos_of_lt hr1
    have h1rh : 1 - r ≤ (1 : RatQ) / 2 := by
      have hge : (1 : RatQ) / 2 ≤ r := (RatQ.le_total r (1 / 2)).resolve_left hhalf
      have hsub := RatQ.sub_le_sub (RatQ.le_refl 1) hge
      exact RatQ.le_trans hsub (by decide)
    have hsym : sinCReal (CReal.ofRat r * p) = sinCReal (CReal.ofRat (1 - r) * p) := by
      rw [← hsym_fn (CReal.ofRat r * p)]
      congr 1
      rw [CReal.ofRat_sub, CReal.sub_mul]
      change p - CReal.ofRat r * p = (1 : CReal) * p - CReal.ofRat r * p
      rw [CReal.one_mul]
    rw [hsym]
    have hx0 : 0 ≤ CReal.ofRat (1 - r) * p := by
      have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0)
        (CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt h1r0)) (CReal.le_refl 0) hpi_nn
      rwa [CReal.zero_mul] at this
    have hx1 : CReal.ofRat (1 - r) * p ≤ CReal.ofRat ((8 : RatQ) / 5) := by
      have h1 := creal_mul_le_mul_of_nonneg_right hpi_nn (CReal.ofRat_le_ofRat.mpr h1rh)
      have h2 := creal_mul_le_mul_of_nonneg_left
        (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 2)) hp_hi.le
      rw [← CReal.ofRat_mul] at h2
      have hq : ((1 : RatQ) / 2) * ((16 : RatQ) / 5) ≤ (8 : RatQ) / 5 := by decide
      exact CReal.le_trans (CReal.le_trans h1 h2) (CReal.ofRat_le_ofRat.mpr hq)
    have hs := sinCReal_ge_half_on_0_8_5 hx0 hx1
    have hlow : CReal.ofRat (((3 : RatQ) / 2) * (1 - r)) ≤
        CReal.ofRat ((1 : RatQ) / 2) * (CReal.ofRat (1 - r) * p) := by
      have h1 := creal_mul_le_mul_of_nonneg_left (CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt h1r0)) hp_lo.le
      have h2 := creal_mul_le_mul_of_nonneg_left
        (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 2)) h1
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul] at h2
      have hq : ((3 : RatQ) / 2) * (1 - r) = (1 / 2) * ((1 - r) * 3) := by
        rw [RatQ.mul_comm (1 - r) 3, ← RatQ.mul_assoc]
        have : (1 : RatQ) / 2 * 3 = 3 / 2 := by decide
        rw [this]
      rwa [hq]
    exact ⟨CReal.le_trans hlow hs⟩

theorem sinCReal_rat_mul_pi_ge_lower {r : RatQ} (hr0 : 0 < r) (hr1 : r < 1) :
    SafeLe (CReal.ofRat (sinPiRatLower r)) (sinCReal (CReal.ofRat r * piCReal)) :=
  @sinCReal_rat_mul_ge_lower_aux piCReal piCReal_bounds_coarse.1 piCReal_bounds_coarse.2 core_sinCReal_pi_sub r hr0 hr1

/-! ### Part 4: Constructive Complex Ring `CComplex = CReal x CReal` & De Moivre -/

abbrev CComplex : Type := CReal × CReal

def cComplexAdd (a b : CComplex) : CComplex := (a.1 + b.1, a.2 + b.2)
def cComplexNeg (a : CComplex) : CComplex := (-a.1, -a.2)
def cComplexMul (a b : CComplex) : CComplex :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)
def cComplexConj (a : CComplex) : CComplex := (a.1, -a.2)
def cComplexNormSq (a : CComplex) : CReal := a.1 * a.1 + a.2 * a.2

def cComplexCRing : CRing CComplex where
  zero := (0, 0)
  one := (1, 0)
  add := cComplexAdd
  neg := cComplexNeg
  mul := cComplexMul
  add_assoc a b c := Prod.ext (CReal.add_assoc a.1 b.1 c.1) (CReal.add_assoc a.2 b.2 c.2)
  add_comm a b := Prod.ext (CReal.add_comm a.1 b.1) (CReal.add_comm a.2 b.2)
  zero_add a := Prod.ext (CReal.zero_add a.1) (CReal.zero_add a.2)
  add_neg a := Prod.ext (CReal.add_neg_cancel a.1) (CReal.add_neg_cancel a.2)
  mul_assoc a b c := by
    apply Prod.ext
    · simp only [cComplexMul, CReal.sub_mul, CReal.add_mul, CReal.mul_sub, CReal.mul_add, CReal.mul_assoc]
      simp only [CReal.sub_eq_add_neg, CReal.neg_add]
      rw [CReal.add_assoc (a.1 * (b.1 * c.1)),
          CReal.add_left_comm (-(a.2 * (b.2 * c.1))) (-(a.1 * (b.2 * c.2))),
          ← CReal.add_assoc (a.1 * (b.1 * c.1)),
          CReal.add_comm (-(a.2 * (b.2 * c.1))) (-(a.2 * (b.1 * c.2)))]
    · simp only [cComplexMul, CReal.sub_mul, CReal.add_mul, CReal.mul_sub, CReal.mul_add, CReal.mul_assoc]
      simp only [CReal.sub_eq_add_neg]
      rw [CReal.add_assoc (a.1 * (b.1 * c.2)),
          CReal.add_left_comm (-(a.2 * (b.2 * c.2))) (a.1 * (b.2 * c.1)),
          CReal.add_assoc (a.1 * (b.1 * c.2)),
          CReal.add_comm (-(a.2 * (b.2 * c.2))) (a.2 * (b.1 * c.1)),
          ← CReal.add_assoc (a.1 * (b.1 * c.2))]
  mul_comm a b := by
    apply Prod.ext
    · simp only [cComplexMul, CReal.mul_comm]
    · simp only [cComplexMul, CReal.mul_comm, CReal.add_comm]
  one_mul a := by
    apply Prod.ext
    · simp only [cComplexMul, CReal.one_mul, CReal.zero_mul, CReal.sub_zero]
    · simp only [cComplexMul, CReal.one_mul, CReal.zero_mul, CReal.add_zero]
  left_distrib a b c := by
    apply Prod.ext
    · simp only [cComplexMul, cComplexAdd, CReal.mul_add, CReal.sub_eq_add_neg, CReal.neg_add]
      rw [CReal.add_assoc (a.1 * b.1), CReal.add_left_comm (a.1 * c.1) (-(a.2 * b.2)),
          ← CReal.add_assoc (a.1 * b.1)]
    · simp only [cComplexMul, cComplexAdd, CReal.mul_add]
      rw [CReal.add_assoc (a.1 * b.2), CReal.add_left_comm (a.1 * c.2) (a.2 * b.1),
          ← CReal.add_assoc (a.1 * b.2)]

theorem cComplex_ofNat (n : Nat) :
    ofNat cComplexCRing n = (CReal.ofRat (RatQ.ofNat n), 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ofNat]
    rw [ih]
    apply Prod.ext
    · change CReal.ofRat (RatQ.ofNat n) + CReal.ofRat (RatQ.ofNat 1) = CReal.ofRat (RatQ.ofNat (n + 1))
      rw [← CReal.ofRat_add, ← RatQ.ofNat_add]
    · exact CReal.add_zero 0

theorem cComplex_ofInt (z : Int) :
    ofInt cComplexCRing z = (CReal.ofRat (RatQ.ofInt z), 0) := by
  cases z with
  | ofNat n => exact cComplex_ofNat n
  | negSucc n =>
    simp only [ofInt]
    rw [cComplex_ofNat (n + 1)]
    apply Prod.ext
    · change -CReal.ofRat (RatQ.ofNat (n + 1)) = CReal.ofRat (RatQ.ofInt (Int.negSucc n))
      rw [← CReal.ofRat_neg, RatQ.ofNat_eq_ofInt, ← RatQ.ofInt_neg]
      rfl
    · exact CReal.neg_zero

theorem cComplex_one_ne_zero : cComplexCRing.one ≠ cComplexCRing.zero := by
  intro h
  have h1 : (1 : CReal) = 0 := congrArg Prod.fst h
  have hq : (1 : RatQ) = 0 := CReal.ofRat_injective h1
  exact absurd hq (by decide)

theorem cComplex_torsion_free (n : Nat) (hn : 0 < n) (z : CComplex)
    (hz : cComplexCRing.mul (ofNat cComplexCRing n) z = cComplexCRing.zero) :
    z = cComplexCRing.zero := by
  rw [cComplex_ofNat n] at hz
  have h1 : CReal.ofRat (RatQ.ofNat n) * z.1 = 0 := by
    have := congrArg Prod.fst hz
    simpa [cComplexCRing, cComplexMul, CReal.zero_mul, CReal.sub_zero] using this
  have h2 : CReal.ofRat (RatQ.ofNat n) * z.2 = 0 := by
    have := congrArg Prod.snd hz
    simpa [cComplexCRing, cComplexMul, CReal.zero_mul, CReal.add_zero] using this
  have hpos : (0 : RatQ) < RatQ.ofNat n := RatQ.ofNat_pos hn
  exact Prod.ext
    (creal_pos_mul_eq_zero hpos (CReal.le_refl _) h1)
    (creal_pos_mul_eq_zero hpos (CReal.le_refl _) h2)

theorem cComplex_mul_conj (z : CComplex) :
    cComplexCRing.mul (cComplexConj z) z = (cComplexNormSq z, 0) := by
  apply Prod.ext
  · simp only [cComplexCRing, cComplexMul, cComplexConj, cComplexNormSq,
               CReal.neg_mul, CReal.sub_eq_add_neg, CReal.neg_neg]
  · simp only [cComplexCRing, cComplexMul, cComplexConj, CReal.neg_mul, CReal.mul_comm z.2 z.1,
               CReal.add_neg_cancel]

theorem cComplex_cancel_of_normSq_pos {z : CComplex} {q : RatQ} (hq : 0 < q)
    (hnorm : CReal.ofRat q ≤ cComplexNormSq z) :
    ∀ w : CComplex, cComplexCRing.mul z w = cComplexCRing.zero → w = cComplexCRing.zero := by
  intro w hw
  have h1 := congrArg (cComplexCRing.mul (cComplexConj z)) hw
  rw [← cComplexCRing.mul_assoc, cComplex_mul_conj, mul_zero] at h1
  have hf : cComplexNormSq z * w.1 = 0 := by
    have := congrArg Prod.fst h1
    simpa [cComplexCRing, cComplexMul, CReal.zero_mul, CReal.sub_zero] using this
  have hs : cComplexNormSq z * w.2 = 0 := by
    have := congrArg Prod.snd h1
    simpa [cComplexCRing, cComplexMul, CReal.zero_mul, CReal.add_zero] using this
  exact Prod.ext
    (creal_pos_mul_eq_zero hq hnorm hf)
    (creal_pos_mul_eq_zero hq hnorm hs)

theorem cComplex_cancel_eq_of_zero_cancel {u : CComplex}
    (hc : ∀ z : CComplex, cComplexCRing.mul u z = cComplexCRing.zero → z = cComplexCRing.zero)
    (a b : CComplex) (h : cComplexCRing.mul u a = cComplexCRing.mul u b) : a = b := by
  have hsub : cComplexCRing.mul u (rsub cComplexCRing a b) = cComplexCRing.zero := by
    rw [mul_rsub, h]; exact cComplexCRing.add_neg _
  have h0 := hc (rsub cComplexCRing a b) hsub
  have hadd := congrArg (fun t => cComplexCRing.add t b) h0
  simp only [rsub] at hadd
  rw [cComplexCRing.add_assoc, neg_add, add_zero, cComplexCRing.zero_add] at hadd
  exact hadd

/-- Constructive unit-circle point `e^{i theta} = (cos theta, sin theta)` in `CComplex`. -/
def unitVec (θ : CReal) : CComplex := (cosCReal θ, sinCReal θ)

theorem unitVec_zero : unitVec 0 = cComplexCRing.one :=
  Prod.ext cosCReal_zero sinCReal_zero

theorem unitVec_add (a b : CReal) :
    cComplexCRing.mul (unitVec a) (unitVec b) = unitVec (a + b) := by
  apply Prod.ext
  · exact (cosCReal_add a b).symm
  · change cosCReal a * sinCReal b + sinCReal a * cosCReal b = sinCReal (a + b)
    rw [CReal.add_comm]
    exact (sinCReal_add a b).symm

theorem unitVec_mul_neg (θ : CReal) :
    cComplexCRing.mul (unitVec θ) (unitVec (-θ)) = cComplexCRing.one := by
  rw [unitVec_add, CReal.add_neg_cancel, unitVec_zero]

theorem unitVec_rpow (θ : CReal) (n : Nat) :
    rpow cComplexCRing (unitVec θ) n = unitVec (CReal.ofRat (RatQ.ofNat n) * θ) := by
  induction n with
  | zero =>
    simp only [rpow]
    change cComplexCRing.one = unitVec (0 * θ)
    rw [CReal.zero_mul, unitVec_zero]
  | succ n ih =>
    simp only [rpow]
    rw [ih, unitVec_add]
    congr 1
    rw [RatQ.ofNat_add, CReal.ofRat_add, CReal.add_mul]
    change CReal.ofRat (RatQ.ofNat n) * θ + θ = CReal.ofRat (RatQ.ofNat n) * θ + (1 : CReal) * θ
    rw [CReal.one_mul]

theorem unitVec_add_neg (θ : CReal) :
    cComplexCRing.add (unitVec θ) (unitVec (-θ)) = (CReal.ofRat 2 * cosCReal θ, 0) := by
  apply Prod.ext
  · simp only [cComplexCRing, cComplexAdd, unitVec, cosCReal_neg]
    have h2 : CReal.ofRat 2 = (1 : CReal) + 1 := by
      change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rw [h2, CReal.add_mul, CReal.one_mul]
  · simp only [cComplexCRing, cComplexAdd, unitVec, sinCReal_neg, CReal.add_neg_cancel]

/-- Constructive rationality predicate on `CReal`. -/
def IsRationalCReal (x : CReal) : Prop :=
  ∃ q : RatQ, x = CReal.ofRat q

theorem isRationalInCComplex_real_iff (x : CReal) :
    IsRationalInRing cComplexCRing (x, 0) ↔ IsRationalCReal x := by
  constructor
  · intro ⟨a, b, hb, hbx⟩
    rw [cComplex_ofNat b, cComplex_ofInt a] at hbx
    have hf : CReal.ofRat (RatQ.ofNat b) * x = CReal.ofRat (RatQ.ofInt a) := by
      have := congrArg Prod.fst hbx
      simpa [cComplexCRing, cComplexMul, CReal.zero_mul, CReal.sub_zero] using this
    refine ⟨RatQ.ofInt a / RatQ.ofNat b, ?_⟩
    have hb_ne : RatQ.ofNat b ≠ 0 := RatQ.ofNat_ne_zero (by omega)
    have hmul := congrArg (fun t => CReal.ofRat (1 / RatQ.ofNat b) * t) hf
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul, ← CReal.ofRat_mul] at hmul
    have h1 : (1 / RatQ.ofNat b) * RatQ.ofNat b = 1 := RatQ.div_mul_cancel 1 hb_ne
    have h2 : (1 / RatQ.ofNat b) * RatQ.ofInt a = RatQ.ofInt a / RatQ.ofNat b := by
      rw [RatQ.mul_comm, ← RatQ.mul_div_assoc, RatQ.mul_one]
    rw [h1, h2] at hmul
    change (1 : CReal) * x = _ at hmul
    rwa [CReal.one_mul] at hmul
  · intro ⟨q, hq⟩
    subst hq
    induction q using Quot.ind with
    | _ r =>
      refine ⟨r.num, r.den, r.den_pos, ?_⟩
      rw [cComplex_ofNat r.den, cComplex_ofInt r.num]
      apply Prod.ext
      · change CReal.ofRat (RatQ.ofNat r.den) * CReal.ofRat (RatQ.mk r) - 0 * 0 = CReal.ofRat (RatQ.ofInt r.num)
        rw [CReal.zero_mul, CReal.sub_zero, ← CReal.ofRat_mul]
        apply congrArg CReal.ofRat
        apply Quot.sound
        change PreRat.eqv (PreRat.mul (PreRat.ofNat r.den) r) (PreRat.ofInt r.num)
        simp only [PreRat.eqv, PreRat.mul, PreRat.ofNat, PreRat.ofInt, Nat.one_mul]
        change (r.den : Int) * r.num * 1 = r.num * (r.den : Int)
        rw [Int.mul_one, Int.mul_comm]
      · simp only [cComplexCRing, cComplexMul, CReal.mul_zero, CReal.zero_mul, CReal.add_zero]

end SchurLatticeUpgrade.Core
