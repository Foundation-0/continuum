/-
SPDX-License-Identifier: MIT
SchurLatticeUpgrade/SchurUpgrade.lean

Unconditional Pure-Init Constructive `CReal` Upgrade of `SchurSteklov`:
  1. Instantiates `SchurSteklov.GaloisDescent.OddHarmonicRingData` directly on the
     constructive complex unit circle `CComplex = CReal x CReal` for EVERY `M >= 1`,
     with `zeta = (cos(pi/M), sin(pi/M))`, `xi = (cos(2*pi/M), sin(2*pi/M))`, and
     exact analytic couplings `c_j = csc^2(pi*(2j+1)/(2M))` on `CReal`.
  2. Upgrades all 10 main theorems of `SchurSteklov.GaloisDescent` to unconditional
     `CReal` circle-cosine and Schur-complement Galois-descent theorems.
  3. Upgrades all 10 concrete ring theorems of `SchurSteklov.ConcreteRings` (`N = 2,4,6,8,10,12`)
     directly to `CReal` via exact cyclotomic ring homomorphisms into `CComplex` (including
     explicit constructive irrationality of `S_10(0,1)` on `CReal`).
  4. Upgrades `SchurSteklov.SteklovEnvelope` (`steklov_defect_ratio_sandwich`, finite-sum
     Cauchy-Basel order lemma, and Archimedes `piCReal` envelopes).

Axioms used: `[propext, Quot.sound]` only (zero `Classical.choice`, zero `sorryAx`, zero Mathlib).
-/

import TrigCReal
import SchurSteklov
import SchurLatticeUpgrade.CRealComplexCore

namespace SchurLatticeUpgrade.Schur

open TrigCReal
open SchurSteklov.PolyIdentity
open SchurSteklov.GaloisDescent
open SchurSteklov.ConcreteRings
open SchurSteklov.SteklovEnvelope
open SchurLatticeUpgrade.Core

/-! ### Part 1: Unit-Circle Identities & Analytic `OddHarmonicRingData` on `CComplex` -/

theorem unitVec_two_mul_normSq (α : CReal) :
    cComplexNormSq (rsub cComplexCRing cComplexCRing.one (unitVec (α + α))) =
      CReal.ofRat 4 * (sinCReal α * sinCReal α) := by
  have hcos : cosCReal (α + α) = 1 - CReal.ofRat 2 * (sinCReal α * sinCReal α) := by
    rw [cosCReal_double]
    have hpyth := cosCReal_sq_add_sinCReal_sq α
    have hc2 : cosCReal α * cosCReal α = 1 - sinCReal α * sinCReal α := by
      have h := congrArg (fun t => t - sinCReal α * sinCReal α) hpyth
      rwa [CReal.add_sub_cancel] at h
    have h2 : (2 : CReal) = CReal.ofRat 2 := rfl
    rw [CReal.mul_assoc, hc2, h2, CReal.mul_sub, CReal.mul_one]
    have h2sub1 : CReal.ofRat 2 - 1 = (1 : CReal) := by
      change CReal.ofRat 2 - CReal.ofRat 1 = CReal.ofRat 1
      rw [← CReal.ofRat_sub]; exact congrArg CReal.ofRat (by decide)
    rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.add_comm _ (-(1 : CReal)),
        ← CReal.add_assoc, ← CReal.sub_eq_add_neg (CReal.ofRat 2) 1, h2sub1, ← CReal.sub_eq_add_neg]
  have hsin : sinCReal (α + α) = CReal.ofRat 2 * (sinCReal α * cosCReal α) := by
    rw [sinCReal_add]
    have hcomm : cosCReal α * sinCReal α = sinCReal α * cosCReal α := CReal.mul_comm _ _
    rw [hcomm]
    have h2 : CReal.ofRat 2 = (1 : CReal) + 1 := by
      change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rw [h2, CReal.add_mul, CReal.one_mul]
  have h1c : (1 : CReal) + -(cosCReal (α + α)) = CReal.ofRat 2 * (sinCReal α * sinCReal α) := by
    rw [hcos, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
        ← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add]
  have h0s : (0 : CReal) + -(sinCReal (α + α)) = -(CReal.ofRat 2 * (sinCReal α * cosCReal α)) := by
    rw [hsin, CReal.zero_add]
  change ((1 : CReal) + -(cosCReal (α + α))) * ((1 : CReal) + -(cosCReal (α + α))) +
      ((0 : CReal) + -(sinCReal (α + α))) * ((0 : CReal) + -(sinCReal (α + α))) =
      CReal.ofRat 4 * (sinCReal α * sinCReal α)
  rw [h1c, h0s, CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]
  have h4 : CReal.ofRat 2 * CReal.ofRat 2 = CReal.ofRat 4 := by
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  let s := sinCReal α
  let c := cosCReal α
  have t1 : (CReal.ofRat 2 * (s * s)) * (CReal.ofRat 2 * (s * s)) =
      (CReal.ofRat 4 * (s * s)) * (s * s) := by
    calc (CReal.ofRat 2 * (s * s)) * (CReal.ofRat 2 * (s * s))
        = (CReal.ofRat 2 * CReal.ofRat 2) * ((s * s) * (s * s)) := by
            rw [CReal.mul_assoc, CReal.mul_left_comm (s * s) (CReal.ofRat 2), ← CReal.mul_assoc]
      _ = CReal.ofRat 4 * ((s * s) * (s * s)) := by rw [h4]
      _ = (CReal.ofRat 4 * (s * s)) * (s * s) := (CReal.mul_assoc _ _ _).symm
  have t2 : (CReal.ofRat 2 * (s * c)) * (CReal.ofRat 2 * (s * c)) =
      (CReal.ofRat 4 * (s * s)) * (c * c) := by
    have hsc : (s * c) * (s * c) = (s * s) * (c * c) := by
      rw [CReal.mul_assoc s c, CReal.mul_left_comm c s c, ← CReal.mul_assoc s s]
    calc (CReal.ofRat 2 * (s * c)) * (CReal.ofRat 2 * (s * c))
        = (CReal.ofRat 2 * CReal.ofRat 2) * ((s * c) * (s * c)) := by
            rw [CReal.mul_assoc, CReal.mul_left_comm (s * c) (CReal.ofRat 2), ← CReal.mul_assoc]
      _ = CReal.ofRat 4 * ((s * s) * (c * c)) := by rw [h4, hsc]
      _ = (CReal.ofRat 4 * (s * s)) * (c * c) := (CReal.mul_assoc _ _ _).symm
  change (CReal.ofRat 2 * (s * s)) * (CReal.ofRat 2 * (s * s)) +
      (CReal.ofRat 2 * (s * c)) * (CReal.ofRat 2 * (s * c)) = CReal.ofRat 4 * (s * s)
  rw [t1, t2, ← CReal.mul_add, CReal.add_comm (s * s) (c * c), cosCReal_sq_add_sinCReal_sq α, CReal.mul_one]

theorem unitVec_two_mul_one_sub_sq (α : CReal) :
    cComplexCRing.mul (rsub cComplexCRing cComplexCRing.one (unitVec (α + α)))
                      (rsub cComplexCRing cComplexCRing.one (unitVec (α + α))) =
      cComplexCRing.mul (-(CReal.ofRat 4 * (sinCReal α * sinCReal α)), 0) (unitVec (α + α)) := by
  have hcos : cosCReal (α + α) = cosCReal α * cosCReal α - sinCReal α * sinCReal α := cosCReal_add α α
  have hcos2 : cosCReal (α + α) = 1 - CReal.ofRat 2 * (sinCReal α * sinCReal α) := by
    rw [cosCReal_double]
    have hpyth := cosCReal_sq_add_sinCReal_sq α
    have hc2 : cosCReal α * cosCReal α = 1 - sinCReal α * sinCReal α := by
      have h := congrArg (fun t => t - sinCReal α * sinCReal α) hpyth
      rwa [CReal.add_sub_cancel] at h
    have h2 : (2 : CReal) = CReal.ofRat 2 := rfl
    rw [CReal.mul_assoc, hc2, h2, CReal.mul_sub, CReal.mul_one]
    have h2sub1 : CReal.ofRat 2 - 1 = (1 : CReal) := by
      change CReal.ofRat 2 - CReal.ofRat 1 = CReal.ofRat 1
      rw [← CReal.ofRat_sub]; exact congrArg CReal.ofRat (by decide)
    rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.add_comm _ (-(1 : CReal)),
        ← CReal.add_assoc, ← CReal.sub_eq_add_neg (CReal.ofRat 2) 1, h2sub1, ← CReal.sub_eq_add_neg]
  have hsin : sinCReal (α + α) = CReal.ofRat 2 * (sinCReal α * cosCReal α) := by
    rw [sinCReal_add, CReal.mul_comm (cosCReal α) (sinCReal α)]
    have h2 : CReal.ofRat 2 = (1 : CReal) + 1 := by
      change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rw [h2, CReal.add_mul, CReal.one_mul]
  have h1c : (1 : CReal) + -(cosCReal (α + α)) = CReal.ofRat 2 * (sinCReal α * sinCReal α) := by
    rw [hcos2, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
        ← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add]
  have h0s : (0 : CReal) + -(sinCReal (α + α)) = -(CReal.ofRat 2 * (sinCReal α * cosCReal α)) := by
    rw [hsin, CReal.zero_add]
  have h4 : CReal.ofRat 2 * CReal.ofRat 2 = CReal.ofRat 4 := by
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  let s := sinCReal α
  let c := cosCReal α
  apply Prod.ext
  · change ((1 : CReal) + -(cosCReal (α + α))) * ((1 : CReal) + -(cosCReal (α + α))) -
        ((0 : CReal) + -(sinCReal (α + α))) * ((0 : CReal) + -(sinCReal (α + α))) =
        -(CReal.ofRat 4 * (s * s)) * cosCReal (α + α) - 0 * sinCReal (α + α)
    rw [h1c, h0s, hcos, CReal.zero_mul, CReal.sub_zero, CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]
    have t1 : (CReal.ofRat 2 * (s * s)) * (CReal.ofRat 2 * (s * s)) =
        (CReal.ofRat 4 * (s * s)) * (s * s) := by
      calc (CReal.ofRat 2 * (s * s)) * (CReal.ofRat 2 * (s * s))
          = (CReal.ofRat 2 * CReal.ofRat 2) * ((s * s) * (s * s)) := by
              rw [CReal.mul_assoc, CReal.mul_left_comm (s * s) (CReal.ofRat 2), ← CReal.mul_assoc]
        _ = CReal.ofRat 4 * ((s * s) * (s * s)) := by rw [h4]
        _ = (CReal.ofRat 4 * (s * s)) * (s * s) := (CReal.mul_assoc _ _ _).symm
    have t2 : (CReal.ofRat 2 * (s * c)) * (CReal.ofRat 2 * (s * c)) =
        (CReal.ofRat 4 * (s * s)) * (c * c) := by
      have hsc : (s * c) * (s * c) = (s * s) * (c * c) := by
        rw [CReal.mul_assoc s c, CReal.mul_left_comm c s c, ← CReal.mul_assoc s s]
      calc (CReal.ofRat 2 * (s * c)) * (CReal.ofRat 2 * (s * c))
          = (CReal.ofRat 2 * CReal.ofRat 2) * ((s * c) * (s * c)) := by
              rw [CReal.mul_assoc, CReal.mul_left_comm (s * c) (CReal.ofRat 2), ← CReal.mul_assoc]
        _ = CReal.ofRat 4 * ((s * s) * (c * c)) := by rw [h4, hsc]
        _ = (CReal.ofRat 4 * (s * s)) * (c * c) := (CReal.mul_assoc _ _ _).symm
    change (CReal.ofRat 2 * (s * s)) * (CReal.ofRat 2 * (s * s)) -
        (CReal.ofRat 2 * (s * c)) * (CReal.ofRat 2 * (s * c)) =
        -(CReal.ofRat 4 * (s * s)) * (c * c - s * s)
    rw [t1, t2, ← CReal.mul_sub, CReal.neg_mul, ← CReal.mul_neg, CReal.neg_sub]
  · change ((1 : CReal) + -(cosCReal (α + α))) * ((0 : CReal) + -(sinCReal (α + α))) +
        ((0 : CReal) + -(sinCReal (α + α))) * ((1 : CReal) + -(cosCReal (α + α))) =
        -(CReal.ofRat 4 * (s * s)) * sinCReal (α + α) + 0 * cosCReal (α + α)
    rw [h1c, h0s, hsin, CReal.zero_mul, CReal.add_zero]
    have h2eq : (CReal.ofRat 2 * (s * s)) * -(CReal.ofRat 2 * (s * c)) +
        -(CReal.ofRat 2 * (s * c)) * (CReal.ofRat 2 * (s * s)) =
        -(CReal.ofRat 4 * (s * s)) * (CReal.ofRat 2 * (s * c)) := by
      have hcomm : -(CReal.ofRat 2 * (s * c)) * (CReal.ofRat 2 * (s * s)) =
          (CReal.ofRat 2 * (s * s)) * -(CReal.ofRat 2 * (s * c)) := CReal.mul_comm _ _
      rw [hcomm, ← CReal.add_mul, ← CReal.add_mul]
      have h22 : CReal.ofRat 2 + CReal.ofRat 2 = CReal.ofRat 4 := by
        rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
      rw [h22, CReal.mul_neg, CReal.neg_mul]
    exact h2eq

def oddHalfRat (M j : Nat) : RatQ :=
  RatQ.ofNat (2 * j + 1) / RatQ.ofNat (2 * M)

theorem oddHalfRat_bounds {M j : Nat} (hM : 1 ≤ M) (hj : j < M) :
    0 < oddHalfRat M j ∧ oddHalfRat M j < 1 := by
  unfold oddHalfRat
  have hden : (0 : RatQ) < RatQ.ofNat (2 * M) := RatQ.ofNat_pos (by omega)
  have hnum : (0 : RatQ) < RatQ.ofNat (2 * j + 1) := RatQ.ofNat_pos (by omega)
  constructor
  · exact RatQ.div_pos hnum hden
  · rw [RatQ.lt_iff_le_not_le]
    constructor
    · rw [RatQ.div_le_iff hden, RatQ.one_mul]
      exact RatQ.ofNat_le_ofNat (by omega)
    · intro hle
      have h1 := (RatQ.le_div_iff hden).mp hle
      rw [RatQ.one_mul] at h1
      have hlt : RatQ.ofNat (2 * j + 1) < RatQ.ofNat (2 * M) := RatQ.ofNat_lt_ofNat (by omega)
      exact ((RatQ.lt_iff_le_not_le _ _).mp hlt).2 h1

def oddHalfLowerSq (M j : Nat) : RatQ :=
  sinPiRatLower (oddHalfRat M j) * sinPiRatLower (oddHalfRat M j)

theorem oddHalfLowerSq_pos {M j : Nat} (hM : 1 ≤ M) (hj : j < M) :
    0 < oddHalfLowerSq M j := by
  have hb := oddHalfRat_bounds hM hj
  have hs := sinPiRatLower_pos hb.1 hb.2
  exact RatQ.mul_pos hs hs

/-- Analytic constructive `CReal` odd-harmonic coupling `c_j = csc^2(pi*(2j+1)/(2M))`. -/
def oddCouplingCReal (M : Nat) (hM : 1 ≤ M) (j : Nat) : CReal :=
  if hj : j < M then
    let s := sinCReal (CReal.ofRat (oddHalfRat M j) * piCReal)
    crealInvPos (s * s) (oddHalfLowerSq M j) (oddHalfLowerSq_pos hM hj)
  else 0

theorem sin_oddHalf_sq_ge_lower {M j : Nat} (hM : 1 ≤ M) (hj : j < M) :
    SafeLe (CReal.ofRat (oddHalfLowerSq M j))
      (sinCReal (CReal.ofRat (oddHalfRat M j) * piCReal) *
       sinCReal (CReal.ofRat (oddHalfRat M j) * piCReal)) := by
  have hb := oddHalfRat_bounds hM hj
  have hs_pos := sinPiRatLower_pos hb.1 hb.2
  have hs_le := sinCReal_rat_mul_pi_ge_lower hb.1 hb.2
  have hgen : ∀ (x : CReal) (q : RatQ), 0 < q → SafeLe (CReal.ofRat q) x →
      SafeLe (CReal.ofRat (q * q)) (x * x) := by
    intro x q hq hx
    have hq_nn : (0 : CReal) ≤ CReal.ofRat q := CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt hq)
    have hprod := creal_mul_le_mul_of_nonneg hq_nn hx.le hq_nn hx.le
    rw [← CReal.ofRat_mul] at hprod
    exact ⟨hprod⟩
  exact hgen _ _ hs_pos hs_le

theorem oddCouplingCReal_mul_sin_sq {M j : Nat} (hM : 1 ≤ M) (hj : j < M) :
    let s := sinCReal (CReal.ofRat (oddHalfRat M j) * piCReal)
    (s * s) * oddCouplingCReal M hM j = 1 := by
  intro s
  unfold oddCouplingCReal
  simp only [hj, ↓reduceDIte]
  have hge := sin_oddHalf_sq_ge_lower hM hj
  have hgen : ∀ (y : CReal) (q : RatQ) (hq : 0 < q), SafeLe (CReal.ofRat q) y →
      y * crealInvPos y q hq = 1 := fun y q hq hy => mul_crealInvPos hq hy.le
  exact hgen (s * s) (oddHalfLowerSq M j) (oddHalfLowerSq_pos hM hj) hge

/-- Helper: `cComplex` ring cancellation from `SafeLe` lower bound on `sin^2(r * pi)`. -/
private theorem cComplex_one_sub_unitVec_cancel_aux {r : RatQ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ z : CComplex,
      cComplexCRing.mul (rsub cComplexCRing cComplexCRing.one
        (unitVec (CReal.ofRat r * piCReal + CReal.ofRat r * piCReal))) z = cComplexCRing.zero →
      z = cComplexCRing.zero := by
  have hs_pos := sinPiRatLower_pos hr0 hr1
  have hs_le := sinCReal_rat_mul_pi_ge_lower hr0 hr1
  have hgen : ∀ (α : CReal) (q : RatQ), 0 < q → SafeLe (CReal.ofRat q) (sinCReal α) →
      ∀ z : CComplex,
        cComplexCRing.mul (rsub cComplexCRing cComplexCRing.one (unitVec (α + α))) z = cComplexCRing.zero →
        z = cComplexCRing.zero := by
    intro α q hq hsin
    have hq4_pos : 0 < 4 * (q * q) := RatQ.mul_pos (by decide) (RatQ.mul_pos hq hq)
    have hnorm : CReal.ofRat (4 * (q * q)) ≤
        cComplexNormSq (rsub cComplexCRing cComplexCRing.one (unitVec (α + α))) := by
      rw [unitVec_two_mul_normSq α, CReal.ofRat_mul, CReal.ofRat_mul]
      have hq_nn : (0 : CReal) ≤ CReal.ofRat q := CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt hq)
      have hsq := creal_mul_le_mul_of_nonneg hq_nn hsin.le hq_nn hsin.le
      exact creal_mul_le_mul_of_nonneg_left (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 4)) hsq
    exact cComplex_cancel_of_normSq_pos hq4_pos hnorm
  exact hgen (CReal.ofRat r * piCReal) (sinPiRatLower r) hs_pos hs_le

/-- Complete analytic constructive instantiation of `OddHarmonicRingData` on `CComplex`
    for EVERY `M >= 1` (`zeta = e^{i*pi/M}`, `xi = e^{2i*pi/M}`, `c_j = csc^2(pi*(2j+1)/(2M))`). -/
def crealOddHarmonicRingData (M : Nat) (hM : 1 ≤ M) : OddHarmonicRingData cComplexCRing M where
  hM := hM
  hone_ne_zero := cComplex_one_ne_zero
  htorsion_free := cComplex_torsion_free
  zeta := unitVec (CReal.ofRat (1 / RatQ.ofNat M) * piCReal)
  xi := unitVec (CReal.ofRat (2 / RatQ.ofNat M) * piCReal)
  c j := (oddCouplingCReal M hM j, 0)
  rinv j := unitVec (-(CReal.ofRat (RatQ.ofNat (2 * j + 1) / RatQ.ofNat M) * piCReal))
  hxi := by
    rw [unitVec_add]
    apply congrArg unitVec
    rw [← CReal.add_mul, ← CReal.ofRat_add, RatQ.div_add_div_same]
    have h2 : (1 : RatQ) + 1 = 2 := by decide
    rw [h2]
  hzetaM := by
    rw [unitVec_rpow, ← CReal.mul_assoc, ← CReal.ofRat_mul]
    have hMne : RatQ.ofNat M ≠ 0 := RatQ.ofNat_ne_zero (by omega)
    have h1 : RatQ.ofNat M * (1 / RatQ.ofNat M) = 1 := by
      rw [RatQ.mul_comm, RatQ.div_mul_cancel 1 hMne]
    rw [h1]
    change unitVec (1 * piCReal) = (-1, -0)
    rw [CReal.one_mul, CReal.neg_zero]
    apply Prod.ext
    · exact cosCReal_pi
    · exact sinCReal_pi
  hxi_cancel := by
    intro d hd0 hdM z hz
    rw [unitVec_rpow, ← CReal.mul_assoc, ← CReal.ofRat_mul] at hz
    have hMpos : (0 : RatQ) < RatQ.ofNat M := RatQ.ofNat_pos (by omega)
    have hdpos : (0 : RatQ) < RatQ.ofNat d := RatQ.ofNat_pos (by omega)
    have hr0 : 0 < RatQ.ofNat d / RatQ.ofNat M := RatQ.div_pos hdpos hMpos
    have hr1 : RatQ.ofNat d / RatQ.ofNat M < 1 := by
      rw [RatQ.lt_iff_le_not_le]
      constructor
      · rw [RatQ.div_le_iff hMpos, RatQ.one_mul]; exact RatQ.ofNat_le_ofNat (by omega)
      · intro hle
        have h1 := (RatQ.le_div_iff hMpos).mp hle
        rw [RatQ.one_mul] at h1
        have hlt : RatQ.ofNat d < RatQ.ofNat M := RatQ.ofNat_lt_ofNat hdM
        exact ((RatQ.lt_iff_le_not_le _ _).mp hlt).2 h1
    have harg : CReal.ofRat (RatQ.ofNat d * (2 / RatQ.ofNat M)) * piCReal =
        CReal.ofRat (RatQ.ofNat d / RatQ.ofNat M) * piCReal +
        CReal.ofRat (RatQ.ofNat d / RatQ.ofNat M) * piCReal := by
      rw [← CReal.add_mul, ← CReal.ofRat_add, RatQ.div_add_div_same]
      have h2d : RatQ.ofNat d + RatQ.ofNat d = RatQ.ofNat d * 2 := by
        have h2 : (2 : RatQ) = 1 + 1 := by decide
        rw [h2, RatQ.mul_add, RatQ.mul_one]
      rw [h2d, RatQ.mul_div_assoc]
    rw [harg] at hz
    exact cComplex_one_sub_unitVec_cancel_aux hr0 hr1 z hz
  hr_cancel := by
    intro j hj a b
    dsimp only
    rw [unitVec_rpow, unitVec_add]
    have harg : CReal.ofRat (1 / RatQ.ofNat M) * piCReal +
        CReal.ofRat (RatQ.ofNat j) * (CReal.ofRat (2 / RatQ.ofNat M) * piCReal) =
        CReal.ofRat (oddHalfRat M j) * piCReal + CReal.ofRat (oddHalfRat M j) * piCReal := by
      rw [← CReal.mul_assoc, ← CReal.ofRat_mul, ← CReal.add_mul, ← CReal.ofRat_add,
          ← CReal.add_mul, ← CReal.ofRat_add]
      congr 2
      unfold oddHalfRat
      rw [RatQ.div_add_div_same, ← RatQ.mul_div_assoc, RatQ.div_add_div_same]
      have hnum : 1 + RatQ.ofNat j * 2 = RatQ.ofNat (2 * j + 1) := by
        rw [RatQ.ofNat_add, RatQ.ofNat_mul, RatQ.add_comm]
        have h2 : RatQ.ofNat 2 = 2 := by decide
        have h1 : RatQ.ofNat 1 = 1 := by decide
        rw [h2, h1, RatQ.mul_comm]
      have hnum2 : RatQ.ofNat (2 * j + 1) + RatQ.ofNat (2 * j + 1) = RatQ.ofNat (2 * j + 1) * 2 := by
        have h2 : (2 : RatQ) = 1 + 1 := by decide
        rw [h2, RatQ.mul_add, RatQ.mul_one]
      have hden2 : RatQ.ofNat (2 * M) = RatQ.ofNat M * 2 := by
        rw [RatQ.ofNat_mul, RatQ.mul_comm]
        have : RatQ.ofNat 2 = 2 := by decide
        rw [this]
      rw [hnum, hnum2, hden2]
      have hMne : RatQ.ofNat M ≠ 0 := RatQ.ofNat_ne_zero (by omega)
      have h2ne : (2 : RatQ) ≠ 0 := by decide
      calc RatQ.ofNat (2 * j + 1) / RatQ.ofNat M
          = (RatQ.ofNat (2 * j + 1) / RatQ.ofNat M) * (2 / 2) := by
              rw [RatQ.div_self h2ne, RatQ.mul_one]
        _ = (RatQ.ofNat (2 * j + 1) * 2) / (RatQ.ofNat M * 2) :=
              RatQ.div_mul_div _ _ _ _ hMne h2ne
    rw [harg]
    have hb := oddHalfRat_bounds hM hj
    have h1 := cComplex_one_sub_unitVec_cancel_aux hb.1 hb.2
    intro heq
    apply cComplex_cancel_eq_of_zero_cancel _ a b heq
    intro z hz
    rw [cComplexCRing.mul_assoc] at hz
    exact h1 z (h1 _ hz)
  hc := by
    intro j hj
    dsimp only
    rw [unitVec_rpow, unitVec_add]
    have harg : CReal.ofRat (1 / RatQ.ofNat M) * piCReal +
        CReal.ofRat (RatQ.ofNat j) * (CReal.ofRat (2 / RatQ.ofNat M) * piCReal) =
        CReal.ofRat (oddHalfRat M j) * piCReal + CReal.ofRat (oddHalfRat M j) * piCReal := by
      rw [← CReal.mul_assoc, ← CReal.ofRat_mul, ← CReal.add_mul, ← CReal.ofRat_add,
          ← CReal.add_mul, ← CReal.ofRat_add]
      congr 2
      unfold oddHalfRat
      rw [RatQ.div_add_div_same, ← RatQ.mul_div_assoc, RatQ.div_add_div_same]
      have hnum : 1 + RatQ.ofNat j * 2 = RatQ.ofNat (2 * j + 1) := by
        rw [RatQ.ofNat_add, RatQ.ofNat_mul, RatQ.add_comm]
        have h2 : RatQ.ofNat 2 = 2 := by decide
        have h1 : RatQ.ofNat 1 = 1 := by decide
        rw [h2, h1, RatQ.mul_comm]
      have hnum2 : RatQ.ofNat (2 * j + 1) + RatQ.ofNat (2 * j + 1) = RatQ.ofNat (2 * j + 1) * 2 := by
        have h2 : (2 : RatQ) = 1 + 1 := by decide
        rw [h2, RatQ.mul_add, RatQ.mul_one]
      have hden2 : RatQ.ofNat (2 * M) = RatQ.ofNat M * 2 := by
        rw [RatQ.ofNat_mul, RatQ.mul_comm]
        have : RatQ.ofNat 2 = 2 := by decide
        rw [this]
      rw [hnum, hnum2, hden2]
      have hMne : RatQ.ofNat M ≠ 0 := RatQ.ofNat_ne_zero (by omega)
      have h2ne : (2 : RatQ) ≠ 0 := by decide
      calc RatQ.ofNat (2 * j + 1) / RatQ.ofNat M
          = (RatQ.ofNat (2 * j + 1) / RatQ.ofNat M) * (2 / 2) := by
              rw [RatQ.div_self h2ne, RatQ.mul_one]
        _ = (RatQ.ofNat (2 * j + 1) * 2) / (RatQ.ofNat M * 2) :=
              RatQ.div_mul_div _ _ _ _ hMne h2ne
    rw [harg, unitVec_two_mul_one_sub_sq, cComplexCRing.mul_comm _ (unitVec _),
        cComplexCRing.mul_assoc, cComplexCRing.mul_comm (unitVec _)]
    have hmul_s := oddCouplingCReal_mul_sin_sq hM hj
    have hcoef : cComplexCRing.mul (-(CReal.ofRat 4 * (sinCReal (CReal.ofRat (oddHalfRat M j) * piCReal) *
        sinCReal (CReal.ofRat (oddHalfRat M j) * piCReal))), 0) (oddCouplingCReal M hM j, 0) =
        cComplexCRing.neg (ofInt cComplexCRing 4) := by
      rw [cComplex_ofInt 4]
      apply Prod.ext
      · change -(CReal.ofRat 4 * (sinCReal (CReal.ofRat (oddHalfRat M j) * piCReal) *
            sinCReal (CReal.ofRat (oddHalfRat M j) * piCReal))) * oddCouplingCReal M hM j - 0 * 0 =
            -(CReal.ofRat (RatQ.ofInt 4))
        rw [CReal.zero_mul, CReal.sub_zero, CReal.neg_mul, CReal.mul_assoc, hmul_s, CReal.mul_one]
        rfl
      · change -(CReal.ofRat 4 * _) * 0 + 0 * _ = -0
        rw [CReal.mul_zero, CReal.zero_mul, CReal.add_zero, CReal.neg_zero]
    rw [hcoef, neg_mul]
  hrinv := by
    intro j _hj
    rw [unitVec_rpow, unitVec_add, unitVec_add]
    have hsum : CReal.ofRat (1 / RatQ.ofNat M) * piCReal +
        CReal.ofRat (RatQ.ofNat j) * (CReal.ofRat (2 / RatQ.ofNat M) * piCReal) +
        -(CReal.ofRat (RatQ.ofNat (2 * j + 1) / RatQ.ofNat M) * piCReal) = 0 := by
      rw [← CReal.mul_assoc, ← CReal.ofRat_mul, ← CReal.add_mul, ← CReal.ofRat_add,
          ← CReal.neg_mul, ← CReal.add_mul, ← CReal.ofRat_neg, ← CReal.ofRat_add]
      have hnum : 1 / RatQ.ofNat M + RatQ.ofNat j * (2 / RatQ.ofNat M) =
          RatQ.ofNat (2 * j + 1) / RatQ.ofNat M := by
        rw [← RatQ.mul_div_assoc, RatQ.div_add_div_same, RatQ.ofNat_add, RatQ.ofNat_mul, RatQ.add_comm]
        have h2 : RatQ.ofNat 2 = 2 := by decide
        have h1 : RatQ.ofNat 1 = 1 := by decide
        rw [h2, h1, RatQ.mul_comm]
      rw [hnum, RatQ.add_neg_cancel]
      change 0 * piCReal = 0
      exact CReal.zero_mul piCReal
    rw [hsum, unitVec_zero]

/-- Real part of the analytic `M x M` cleared Schur complement matrix on `CReal`. -/
def clearedSchurMatCReal (M : Nat) (hM : 1 ≤ M) (i j : Nat) : CReal :=
  (clearedSchurMat cComplexCRing M (crealOddHarmonicRingData M hM).c i j).1

private theorem rsum_imag_zero (n : Nat) (f : Nat → CComplex) (hf : ∀ k, (f k).2 = 0) :
    (rsum cComplexCRing n f).2 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (rsum cComplexCRing n f).2 + (f n).2 = 0
    rw [ih, hf n, CReal.add_zero]

private theorem matMul_imag_zero (M : Nat) (A B : Nat → Nat → CComplex)
    (hA : ∀ i j, (A i j).2 = 0) (hB : ∀ i j, (B i j).2 = 0) (i j : Nat) :
    (matMul cComplexCRing M A B i j).2 = 0 := by
  apply rsum_imag_zero
  intro k
  change (A i k).1 * (B k j).2 + (A i k).2 * (B k j).1 = 0
  rw [hA i k, hB k j, CReal.mul_zero, CReal.zero_mul, CReal.add_zero]

theorem clearedSchurMatCReal_eq_pair (M : Nat) (hM : 1 ≤ M) (i j : Nat) :
    clearedSchurMat cComplexCRing M (crealOddHarmonicRingData M hM).c i j =
      (clearedSchurMatCReal M hM i j, 0) := by
  apply Prod.ext
  · rfl
  · unfold clearedSchurMat
    have hreal_c : ∀ k, ((crealOddHarmonicRingData M hM).c k).2 = 0 := fun _ => rfl
    have hAEE : ∀ a b, (blockDiagA cComplexCRing M a b).2 = 0 := by
      intro a b
      unfold blockDiagA
      split
      · rw [cComplex_ofNat]
      · rfl
    have hAOE : ∀ a b, (blockAOE cComplexCRing M (crealOddHarmonicRingData M hM).c a b).2 = 0 := by
      intro a b
      unfold blockAOE
      change -((crealOddHarmonicRingData M hM).c _).2 = 0
      rw [hreal_c, CReal.neg_zero]
    have hAEO : ∀ a b, (blockAEO cComplexCRing M (crealOddHarmonicRingData M hM).c a b).2 = 0 := by
      intro a b; exact hAOE b a
    have hmat := matMul_imag_zero M _ _ hAEO hAOE i j
    change ((ofNat cComplexCRing (M * (M + 1))).1 * (blockDiagA cComplexCRing M i j).2 +
        (ofNat cComplexCRing (M * (M + 1))).2 * (blockDiagA cComplexCRing M i j).1) +
        -(matMul cComplexCRing M _ _ i j).2 = 0
    rw [cComplex_ofNat, hAEE i j, hmat, CReal.mul_zero, CReal.zero_mul, CReal.add_zero, CReal.neg_zero, CReal.add_zero]

/-! ### Part 2: Complete 1-to-1 Unconditional `CReal` Upgrade of `SchurSteklov.GaloisDescent` (10 Theorems) -/

/-- Exact circle cosine `2 * cosCReal (2 * piCReal / M)` on `CReal`. -/
def circleTwoCos (M : Nat) : CReal :=
  CReal.ofRat 2 * cosCReal (CReal.ofRat (2 / RatQ.ofNat M) * piCReal)

/-- Exact half-step circle cosine `2 * cosCReal (piCReal / M)` on `CReal`. -/
def halfCircleTwoCos (M : Nat) : CReal :=
  CReal.ofRat 2 * cosCReal (CReal.ofRat (1 / RatQ.ofNat M) * piCReal)

/-- Upgrade 1 (`unit_sum_exact_cheb_order_of_rational`):
    If `2 * cosCReal (2 * piCReal / K)` is rational on `CReal` (`K >= 1`), then `HasRationalChebOrder K`. -/
theorem creal_unit_sum_exact_cheb_order_of_rational (K : Nat) (hK : 1 ≤ K)
    (hrat : IsRationalCReal (circleTwoCos K)) :
    HasRationalChebOrder K := by
  let D := crealOddHarmonicRingData K hK
  let xiInv := unitVec (-(CReal.ofRat (2 / RatQ.ofNat K) * piCReal))
  have hinv : cComplexCRing.mul D.xi xiInv = cComplexCRing.one :=
    unitVec_mul_neg (CReal.ofRat (2 / RatQ.ofNat K) * piCReal)
  have hpowK : rpow cComplexCRing D.xi K = cComplexCRing.one := by
    rw [D.hxi, mul_rpow, D.hzetaM, neg_mul, mul_neg, cComplexCRing.one_mul, neg_neg]
  have hsum : cComplexCRing.add D.xi xiInv = (circleTwoCos K, 0) :=
    unitVec_add_neg (CReal.ofRat (2 / RatQ.ofNat K) * piCReal)
  have hrat_ring : IsRationalInRing cComplexCRing (cComplexCRing.add D.xi xiInv) := by
    rw [hsum]
    exact (isRationalInCComplex_real_iff (circleTwoCos K)).mpr hrat
  exact unit_sum_exact_cheb_order_of_rational cComplexCRing K hK
    cComplex_one_ne_zero cComplex_torsion_free D.xi xiInv hinv hpowK D.hxi_cancel hrat_ring

/-- Helper: converse direction — for `M in {1, 2, 3, 4, 6}`, `circleTwoCos M` is explicitly rational on `CReal`. -/
theorem creal_circleTwoCos_rational_of_mem (M : Nat)
    (hM : M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 6) :
    IsRationalCReal (circleTwoCos M) := by
  have hM1 : 1 ≤ M := by rcases hM with rfl | rfl | rfl | rfl | rfl <;> omega
  let D := crealOddHarmonicRingData M hM1
  let xiInv := unitVec (-(CReal.ofRat (2 / RatQ.ofNat M) * piCReal))
  have hinv : cComplexCRing.mul D.xi xiInv = cComplexCRing.one :=
    unitVec_mul_neg (CReal.ofRat (2 / RatQ.ofNat M) * piCReal)
  have hpowM : rpow cComplexCRing D.xi M = cComplexCRing.one := by
    rw [D.hxi, mul_rpow, D.hzetaM, neg_mul, mul_neg, cComplexCRing.one_mul, neg_neg]
  have hunit := unit_sum_int_of_order_1_2_3_4_6 cComplexCRing M
    D.xi xiInv hinv hpowM D.hxi_cancel
  have hsum : cComplexCRing.add D.xi xiInv = (circleTwoCos M, 0) :=
    unitVec_add_neg (CReal.ofRat (2 / RatQ.ofNat M) * piCReal)
  have hrat_ring : IsRationalInRing cComplexCRing (circleTwoCos M, 0) := by
    rw [← hsum]
    have h1mul : ∀ z : CComplex, cComplexCRing.mul (ofNat cComplexCRing 1) z = z := by
      intro z
      change cComplexCRing.mul (cComplexCRing.add cComplexCRing.zero cComplexCRing.one) z = z
      rw [cComplexCRing.zero_add, cComplexCRing.one_mul]
    rcases hM with rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, 1, by omega, by rw [h1mul]; exact hunit.1 rfl⟩
    · exact ⟨-2, 1, by omega, by rw [h1mul]; exact hunit.2.1 rfl⟩
    · exact ⟨-1, 1, by omega, by rw [h1mul]; exact hunit.2.2.1 rfl⟩
    · exact ⟨0, 1, by omega, by rw [h1mul]; exact hunit.2.2.2.1 rfl⟩
    · exact ⟨1, 1, by omega, by rw [h1mul]; exact hunit.2.2.2.2 rfl⟩
  exact (isRationalInCComplex_real_iff (circleTwoCos M)).mp hrat_ring

/-- Upgrade 2 (`galois_descent_iff_1_2_3_4_6`):
    Unconditionally on constructive `CReal`, for every `M >= 1`:
      `2 * cosCReal (2 * piCReal / M)` is rational  <->  `M in {1, 2, 3, 4, 6}`! -/
theorem creal_galois_descent_iff_1_2_3_4_6 (M : Nat) (hM : 1 ≤ M) :
    IsRationalCReal (circleTwoCos M) ↔ (M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 6) := by
  constructor
  · intro hrat
    exact (galois_descent_iff_1_2_3_4_6 M).mp (creal_unit_sum_exact_cheb_order_of_rational M hM hrat)
  · exact creal_circleTwoCos_rational_of_mem M

/-- Upgrade 3 (`niven_chebyshev_finiteness`):
    For `M >= 1`, if `2 * cosCReal (2 * piCReal / M) = p / q` in lowest terms on `CReal`,
    then `q = 1`, `p in {-2, -1, 0, 1, 2}`, and `M in {1, 2, 3, 4, 6}`! -/
theorem creal_niven_circle_cosine_finiteness (M : Nat) (hM : 1 ≤ M)
    (p : Int) (q : Nat) (hq : 0 < q) (hcop : Nat.Coprime p.natAbs q)
    (heq : circleTwoCos M = CReal.ofRat (RatQ.ofInt p / RatQ.ofNat q)) :
    q = 1 ∧ (p = -2 ∨ p = -1 ∨ p = 0 ∨ p = 1 ∨ p = 2) ∧
    (M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 6) := by
  have hMset := (creal_galois_descent_iff_1_2_3_4_6 M hM).mp ⟨RatQ.ofInt p / RatQ.ofNat q, heq⟩
  let D := crealOddHarmonicRingData M hM
  let xiInv := unitVec (-(CReal.ofRat (2 / RatQ.ofNat M) * piCReal))
  have hinv : cComplexCRing.mul D.xi xiInv = cComplexCRing.one :=
    unitVec_mul_neg (CReal.ofRat (2 / RatQ.ofNat M) * piCReal)
  have hpowM : rpow cComplexCRing D.xi M = cComplexCRing.one := by
    rw [D.hxi, mul_rpow, D.hzetaM, neg_mul, mul_neg, cComplexCRing.one_mul, neg_neg]
  have hunit := unit_sum_int_of_order_1_2_3_4_6 cComplexCRing M
    D.xi xiInv hinv hpowM D.hxi_cancel
  have hsum : cComplexCRing.add D.xi xiInv = (circleTwoCos M, 0) :=
    unitVec_add_neg (CReal.ofRat (2 / RatQ.ofNat M) * piCReal)
  have hcheck : ∀ z : Int, circleTwoCos M = CReal.ofRat (RatQ.ofInt z) →
      q = 1 ∧ p = z := by
    intro z hz
    have hr : RatQ.ofInt p / RatQ.ofNat q = RatQ.ofInt z := CReal.ofRat_injective (heq.symm.trans hz)
    have hq_ne : RatQ.ofNat q ≠ 0 := RatQ.ofNat_ne_zero (by omega)
    have hmul : RatQ.ofInt p = RatQ.ofInt z * RatQ.ofNat q := by
      have h := congrArg (fun t => t * RatQ.ofNat q) hr
      rwa [RatQ.div_mul_cancel _ hq_ne] at h
    rw [RatQ.ofNat_eq_ofInt, ← RatQ.ofInt_mul] at hmul
    have hint : p = z * (q : Int) := RatQ.ofInt_inj hmul
    have hdvd : q ∣ p.natAbs := by
      have hna : p.natAbs = z.natAbs * q := by
        have h1 := congrArg Int.natAbs hint
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
        exact h1
      exact ⟨z.natAbs, by rw [hna, Nat.mul_comm]⟩
    have hq1 : q = 1 := by
      have hg : q ∣ Nat.gcd p.natAbs q := Nat.dvd_gcd hdvd (Nat.dvd_refl q)
      rw [hcop.gcd_eq_one] at hg
      exact Nat.eq_one_of_dvd_one hg
    subst hq1
    exact ⟨rfl, by omega⟩
  have hfrom_ring : ∀ z : Int, cComplexCRing.add D.xi xiInv = ofInt cComplexCRing z →
      circleTwoCos M = CReal.ofRat (RatQ.ofInt z) := by
    intro z hz
    rw [hsum, cComplex_ofInt z] at hz
    exact congrArg Prod.fst hz
  rcases hMset with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hq1, hp⟩ := hcheck 2 (hfrom_ring 2 (hunit.1 rfl))
    exact ⟨hq1, Or.inr (Or.inr (Or.inr (Or.inr hp))), Or.inl rfl⟩
  · obtain ⟨hq1, hp⟩ := hcheck (-2) (hfrom_ring (-2) (hunit.2.1 rfl))
    exact ⟨hq1, Or.inl hp, Or.inr (Or.inl rfl)⟩
  · obtain ⟨hq1, hp⟩ := hcheck (-1) (hfrom_ring (-1) (hunit.2.2.1 rfl))
    exact ⟨hq1, Or.inr (Or.inl hp), Or.inr (Or.inr (Or.inl rfl))⟩
  · obtain ⟨hq1, hp⟩ := hcheck 0 (hfrom_ring 0 (hunit.2.2.2.1 rfl))
    exact ⟨hq1, Or.inr (Or.inr (Or.inl hp)), Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  · obtain ⟨hq1, hp⟩ := hcheck 1 (hfrom_ring 1 (hunit.2.2.2.2 rfl))
    exact ⟨hq1, Or.inr (Or.inr (Or.inr (Or.inl hp))), Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩

/-- Upgrade 4 (`galois_descent_even_n_max_12`):
    If `M >= 1` and `2 * cosCReal (2 * piCReal / M)` is rational on `CReal`,
    then `2*M in {2, 4, 6, 8, 12}` and `2*M <= 12`. -/
theorem creal_galois_descent_even_n_max_12 (M : Nat) (hM : 1 ≤ M)
    (h : IsRationalCReal (circleTwoCos M)) :
    (2 * M = 2 ∨ 2 * M = 4 ∨ 2 * M = 6 ∨ 2 * M = 8 ∨ 2 * M = 12) ∧ 2 * M ≤ 12 :=
  galois_descent_even_n_max_12 M (creal_unit_sum_exact_cheb_order_of_rational M hM h)

/-- Upgrade 5 (`strict_galois_descent_iff_8_or_12`):
    For every `M >= 1`, on constructive `CReal`:
      `2*cos(2*pi/M)` is rational AND `2*cos(pi/M)` is irrational  <->  `M in {4, 6}`! -/
theorem creal_strict_galois_descent_iff_8_or_12 (M : Nat) (hM : 1 ≤ M) :
    (IsRationalCReal (circleTwoCos M) ∧ ¬ IsRationalCReal (halfCircleTwoCos M)) ↔
      (M = 4 ∨ M = 6) := by
  have h2M : halfCircleTwoCos M = circleTwoCos (2 * M) := by
    unfold halfCircleTwoCos circleTwoCos
    apply congrArg (fun t => CReal.ofRat 2 * cosCReal (CReal.ofRat t * piCReal))
    rw [RatQ.ofNat_mul]
    have h2 : RatQ.ofNat 2 = 2 := by decide
    have h2ne : (2 : RatQ) ≠ 0 := by decide
    have hMne : RatQ.ofNat M ≠ 0 := RatQ.ofNat_ne_zero (by omega)
    rw [h2]
    calc 1 / RatQ.ofNat M = (2 / 2) * (1 / RatQ.ofNat M) := by rw [RatQ.div_self h2ne, RatQ.one_mul]
      _ = (2 * 1) / (2 * RatQ.ofNat M) := RatQ.div_mul_div 2 2 1 (RatQ.ofNat M) h2ne hMne
      _ = 2 / (2 * RatQ.ofNat M) := by rw [RatQ.mul_one]
  rw [h2M, creal_galois_descent_iff_1_2_3_4_6 M hM,
      creal_galois_descent_iff_1_2_3_4_6 (2 * M) (by omega)]
  constructor
  · intro ⟨h1, h2⟩
    rcases h1 with rfl | rfl | rfl | rfl | rfl
    · exact absurd (Or.inr (Or.inl rfl)) h2
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h2
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h2
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h
    rcases h with rfl | rfl
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      intro h8; rcases h8 with h | h | h | h | h <;> exact absurd h (by decide)
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
      intro h12; rcases h12 with h | h | h | h | h <;> exact absurd h (by decide)

/-- Upgrade 6 (`schur_matrix_rational_iff_1_2_3_4_6`):
    For EVERY `M >= 1`, every entry of the analytic `M x M` `CReal` Schur complement matrix
    `clearedSchurMatCReal M hM i j` is rational on `CReal` IFF `M in {1, 2, 3, 4, 6}`! -/
theorem creal_schur_matrix_rational_iff_1_2_3_4_6 (M : Nat) (hM : 1 ≤ M) :
    (∀ i j : Nat, i < M → j < M → IsRationalCReal (clearedSchurMatCReal M hM i j)) ↔
      (M = 1 ∨ M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 6) := by
  have hiff := schur_matrix_rational_iff_1_2_3_4_6 (crealOddHarmonicRingData M hM)
  rw [← hiff]
  constructor
  · intro hall i j hi hj
    rw [clearedSchurMatCReal_eq_pair M hM i j]
    exact (isRationalInCComplex_real_iff _).mpr (hall i j hi hj)
  · intro hall i j hi hj
    have h := hall i j hi hj
    rw [clearedSchurMatCReal_eq_pair M hM i j] at h
    exact (isRationalInCComplex_real_iff _).mp h

/-- Upgrade 7 (`schur_entry_s1_rational_forces_2_3_4_6`):
    For every `M >= 2`, rationality of the single off-diagonal analytic `CReal` Schur entry
    `clearedSchurMatCReal M hM 0 1` already forces `M in {2, 3, 4, 6}`! -/
theorem creal_schur_entry_s1_rational_forces_2_3_4_6 (M : Nat) (hM2 : 2 ≤ M)
    (hrat01 : IsRationalCReal (clearedSchurMatCReal M (by omega) 0 1)) :
    M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 6 := by
  have hM1 : 1 ≤ M := by omega
  let D := crealOddHarmonicRingData M hM1
  have hM_cancel : ∀ z : CComplex, cComplexCRing.mul (ofNat cComplexCRing M) z = cComplexCRing.zero →
      z = cComplexCRing.zero := cComplex_torsion_free M (by omega)
  have ⟨_, hSk, _⟩ := all_even_n_schur_entry_closed_form cComplexCRing M hM1 D.zeta D.xi D.c D.rinv
    D.hxi D.hzetaM D.hxi_cancel D.hr_cancel D.hc D.hrinv hM_cancel
  have hrel1 := hSk 1 (by decide) (by omega)
  have hmod1 : (1 + M - 0) % M = 1 := by
    have ha : 1 + M - 0 = 1 + M := by omega
    rw [ha, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h01_eq : clearedSchurMat cComplexCRing M D.c 0 1 = clearedSchurRowC cComplexCRing M D.c 1 := by
    rw [clearedSchurMat_eq_circulant cComplexCRing M D.c 0 1 (by omega) (by omega), hmod1]
  have hrat_ring : IsRationalInRing cComplexCRing (clearedSchurRowC cComplexCRing M D.c 1) := by
    rw [← h01_eq, clearedSchurMatCReal_eq_pair M hM1 0 1]
    exact (isRationalInCComplex_real_iff _).mpr hrat01
  obtain ⟨a, b, hb, hbs1⟩ := hrat_ring
  -- Multiply `(2 - (xi + xiInv)) * tildeS_1 = -8*M^2` by `b`:
  let zetaInv := D.rinv 0
  let xiInv := cComplexCRing.mul zetaInv zetaInv
  have hxiInv_eq : xiInv = unitVec (-(CReal.ofRat (2 / RatQ.ofNat M) * piCReal)) := by
    dsimp only [xiInv, zetaInv, D, crealOddHarmonicRingData]
    rw [unitVec_add]
    apply congrArg unitVec
    rw [← CReal.neg_add, ← CReal.add_mul, ← CReal.ofRat_add, RatQ.div_add_div_same]
    have h11 : RatQ.ofNat (2 * 0 + 1) + RatQ.ofNat (2 * 0 + 1) = 2 := by decide
    rw [h11]
  have h1 : cComplexCRing.mul (rsub cComplexCRing (ofInt cComplexCRing 2) (cComplexCRing.add D.xi xiInv))
      (ofInt cComplexCRing a) = ofInt cComplexCRing (-(8 * ((M * M : Nat) : Int)) * (b : Int)) := by
    have hstep := congrArg (fun z => cComplexCRing.mul z (ofNat cComplexCRing b)) hrel1
    simp only [rpow, cComplexCRing.one_mul] at hstep
    rw [cComplexCRing.mul_assoc, cComplexCRing.mul_comm (clearedSchurRowC cComplexCRing M D.c 1), hbs1] at hstep
    rw [hstep]
    change cComplexCRing.mul (ofInt cComplexCRing (-(8 * ((M * M : Nat) : Int)))) (ofInt cComplexCRing (b : Int)) = _
    rw [← ofInt_mul]
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, ofInt_zero, mul_zero] at h1
    have h0 := ofInt_injective_of_torsion_free cComplexCRing cComplex_one_ne_zero cComplex_torsion_free 0 _ h1
    have hMM : 0 < M * M := Nat.mul_pos (by omega) (by omega)
    have hprod : 0 < (8 * ((M * M : Nat) : Int)) * (b : Int) :=
      Int.mul_pos (by omega) (by omega)
    rw [Int.neg_mul] at h0
    omega
  -- Hence `a * (xi + xiInv) = 2*a + 8*M^2*b`, so `xi + xiInv = circleTwoCos M` is rational!
  have hxi_rat : IsRationalInRing cComplexCRing (cComplexCRing.add D.xi xiInv) := by
    have h2 : cComplexCRing.mul (ofInt cComplexCRing a) (cComplexCRing.add D.xi xiInv) =
        ofInt cComplexCRing (2 * a + 8 * ((M * M : Nat) : Int) * (b : Int)) := by
      rw [rsub_mul, ← ofInt_mul, cComplexCRing.mul_comm (cComplexCRing.add D.xi xiInv)] at h1
      have h3 := congrArg (fun z => cComplexCRing.add z (cComplexCRing.mul (ofInt cComplexCRing a) (cComplexCRing.add D.xi xiInv))) h1
      simp only [rsub] at h3
      rw [cComplexCRing.add_assoc, neg_add, add_zero] at h3
      have h4 := congrArg (fun z => cComplexCRing.add z (cComplexCRing.neg (ofInt cComplexCRing (-(8 * ((M * M : Nat) : Int)) * (b : Int))))) h3
      rw [cComplexCRing.add_comm (ofInt cComplexCRing (-(8 * ((M * M : Nat) : Int)) * (b : Int))),
          cComplexCRing.add_assoc (cComplexCRing.mul (ofInt cComplexCRing a) (cComplexCRing.add D.xi xiInv)),
          cComplexCRing.add_comm (ofInt cComplexCRing (-(8 * ((M * M : Nat) : Int)) * (b : Int))),
          neg_add, add_zero, ← ofInt_neg, ← ofInt_add] at h4
      have hint : 2 * a + -(-(8 * ((M * M : Nat) : Int)) * (b : Int)) =
          2 * a + 8 * ((M * M : Nat) : Int) * (b : Int) := by
        rw [Int.neg_mul, Int.neg_neg]
      rw [hint] at h4
      exact h4.symm
    by_cases hpos : 0 < a
    · refine ⟨2 * a + 8 * ((M * M : Nat) : Int) * (b : Int), a.natAbs, Int.natAbs_pos.mpr ha_ne, ?_⟩
      have ha_cast : ofNat cComplexCRing a.natAbs = ofInt cComplexCRing a := by
        have : ((a.natAbs : Nat) : Int) = a := Int.natAbs_of_nonneg (by omega)
        change ofInt cComplexCRing ((a.natAbs : Nat) : Int) = ofInt cComplexCRing a
        rw [this]
      rw [ha_cast, h2]
    · refine ⟨-(2 * a + 8 * ((M * M : Nat) : Int) * (b : Int)), a.natAbs, Int.natAbs_pos.mpr ha_ne, ?_⟩
      have ha_cast : ofNat cComplexCRing a.natAbs = ofInt cComplexCRing (-a) := by
        have : ((a.natAbs : Nat) : Int) = -a := by
          rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg (by omega)
        change ofInt cComplexCRing ((a.natAbs : Nat) : Int) = ofInt cComplexCRing (-a)
        rw [this]
      rw [ha_cast, ofInt_neg, neg_mul, h2, ← ofInt_neg]
  have hsum_xi : cComplexCRing.add D.xi xiInv = (circleTwoCos M, 0) := by
    rw [hxiInv_eq]
    exact unitVec_add_neg (CReal.ofRat (2 / RatQ.ofNat M) * piCReal)
  rw [hsum_xi] at hxi_rat
  have hMset := (creal_galois_descent_iff_1_2_3_4_6 M hM1).mp
    ((isRationalInCComplex_real_iff (circleTwoCos M)).mp hxi_rat)
  rcases hMset with rfl | h2 | h3 | h4 | h6
  · omega
  · exact Or.inl h2
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr (Or.inl h4))
  · exact Or.inr (Or.inr (Or.inr h6))

/-- Upgrade 8 (`odd_ring_couplings_rational_iff_1_2_3`):
    For EVERY `M >= 1`, every analytic `CReal` coupling `csc^2(pi*(2j+1)/(2M))` (`0 <= j < M`)
    is rational on `CReal` IFF `M in {1, 2, 3}` (i.e. `N in {2, 4, 6}`)! -/
theorem creal_odd_ring_couplings_rational_iff_1_2_3 (M : Nat) (hM : 1 ≤ M) :
    (∀ j : Nat, j < M → IsRationalCReal (oddCouplingCReal M hM j)) ↔
      (M = 1 ∨ M = 2 ∨ M = 3) := by
  have hiff := odd_ring_couplings_rational_iff_1_2_3 (crealOddHarmonicRingData M hM)
  rw [← hiff]
  constructor
  · intro hall j hj
    exact (isRationalInCComplex_real_iff (oddCouplingCReal M hM j)).mpr (hall j hj)
  · intro hall j hj
    exact (isRationalInCComplex_real_iff (oddCouplingCReal M hM j)).mp (hall j hj)

/-- Upgrade 9 (`strict_schur_galois_descent_iff_8_or_12`):
    For EVERY `M >= 1`, strict analytic `CReal` Galois descent — the `M x M` Schur matrix `S_{2M}`
    is entrywise rational on `CReal` while the odd-harmonic couplings `c_j = csc^2(pi*(2j+1)/(2M))`
    are NOT all rational on `CReal` — holds IFF `M in {4, 6}` (`N in {8, 12}`)! -/
theorem creal_strict_schur_galois_descent_iff_8_or_12 (M : Nat) (hM : 1 ≤ M) :
    ((∀ i j : Nat, i < M → j < M → IsRationalCReal (clearedSchurMatCReal M hM i j)) ∧
     ¬ (∀ j : Nat, j < M → IsRationalCReal (oddCouplingCReal M hM j))) ↔
      (M = 4 ∨ M = 6) := by
  rw [creal_schur_matrix_rational_iff_1_2_3_4_6 M hM,
      creal_odd_ring_couplings_rational_iff_1_2_3 M hM]
  constructor
  · intro ⟨hS, hnotA⟩
    rcases hS with rfl | rfl | rfl | rfl | rfl
    · exact absurd (Or.inl rfl) hnotA
    · exact absurd (Or.inr (Or.inl rfl)) hnotA
    · exact absurd (Or.inr (Or.inr rfl)) hnotA
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h
    rcases h with rfl | rfl
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
      intro hA; rcases hA with h | h | h <;> exact absurd h (by decide)
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
      intro hA; rcases hA with h | h | h <;> exact absurd h (by decide)

/-- Upgrade 10 (`nonvacuity_galois_descent`):
    Constructive `CReal` nonvacuity witness: `N=12` (`M=6`) exhibits strict analytic Galois descent,
    while `N=10` (`M=5`) and `N=14` (`M=7`) fail Schur-matrix rationality on `CReal`. -/
theorem creal_nonvacuity_galois_descent :
    ((∀ i j : Nat, i < 6 → j < 6 → IsRationalCReal (clearedSchurMatCReal 6 (by omega) i j)) ∧
     ¬ (∀ j : Nat, j < 6 → IsRationalCReal (oddCouplingCReal 6 (by omega) j))) ∧
    ¬ IsRationalCReal (circleTwoCos 5) ∧
    ¬ IsRationalCReal (circleTwoCos 7) := by
  refine ⟨(creal_strict_schur_galois_descent_iff_8_or_12 6 (by omega)).mpr (Or.inr rfl), ?_, ?_⟩
  · intro h5
    have h := (creal_galois_descent_iff_1_2_3_4_6 5 (by omega)).mp h5
    rcases h with h | h | h | h | h <;> exact absurd h (by decide)
  · intro h7
    have h := (creal_galois_descent_iff_1_2_3_4_6 7 (by omega)).mp h7
    rcases h with h | h | h | h | h <;> exact absurd h (by decide)

/-! ### Part 3: Cyclotomic Ring Homomorphism Lift & Concrete Rings (`N = 2, 4, 6, 8, 10, 12`) -/

/-- Minimal ring homomorphism bundle from any `SchurSteklov` `CRing R` into `cComplexCRing`. -/
structure ToCComplexHom {R : Type} (C : CRing R) where
  fn : R → CComplex
  map_zero : fn C.zero = cComplexCRing.zero
  map_one : fn C.one = cComplexCRing.one
  map_add : ∀ x y, fn (C.add x y) = cComplexCRing.add (fn x) (fn y)
  map_neg : ∀ x, fn (C.neg x) = cComplexCRing.neg (fn x)
  map_mul : ∀ x y, fn (C.mul x y) = cComplexCRing.mul (fn x) (fn y)

theorem ToCComplexHom.map_rsub {R : Type} {C : CRing R} (H : ToCComplexHom C) (x y : R) :
    H.fn (rsub C x y) = rsub cComplexCRing (H.fn x) (H.fn y) := by
  simp only [rsub, H.map_add, H.map_neg]

theorem ToCComplexHom.map_ofNat {R : Type} {C : CRing R} (H : ToCComplexHom C) (n : Nat) :
    H.fn (ofNat C n) = ofNat cComplexCRing n := by
  induction n with
  | zero => exact H.map_zero
  | succ n ih => simp only [ofNat, H.map_add, ih, H.map_one]

theorem ToCComplexHom.map_ofInt {R : Type} {C : CRing R} (H : ToCComplexHom C) (z : Int) :
    H.fn (ofInt C z) = ofInt cComplexCRing z := by
  cases z with
  | ofNat n => exact H.map_ofNat n
  | negSucc n => simp only [ofInt, H.map_neg, H.map_ofNat]

theorem ToCComplexHom.map_rpow {R : Type} {C : CRing R} (H : ToCComplexHom C) (x : R) (n : Nat) :
    H.fn (rpow C x n) = rpow cComplexCRing (H.fn x) n := by
  induction n with
  | zero => exact H.map_one
  | succ n ih => simp only [rpow, H.map_mul, ih]

theorem ToCComplexHom.map_rsum {R : Type} {C : CRing R} (H : ToCComplexHom C) (n : Nat) (f : Nat → R) :
    H.fn (rsum C n f) = rsum cComplexCRing n (fun k => H.fn (f k)) := by
  induction n with
  | zero => exact H.map_zero
  | succ n ih => simp only [rsum, H.map_add, ih]

/-- Universal Transfer Theorem: any ring hom `H : R -> CComplex` mapping `D.zeta` to
    `e^{i*pi/M}` automatically maps EVERY derived coupling `D.c j`, sum rule, and
    `clearedSchurMat` entry identically to the analytic `CReal` Schur matrix! -/
theorem creal_odd_ring_hom_transfer {R : Type} {C : CRing R} {M : Nat} (hM : 1 ≤ M)
    (D : OddHarmonicRingData C M) (H : ToCComplexHom C)
    (hzeta : H.fn D.zeta = (crealOddHarmonicRingData M hM).zeta) :
    (∀ j : Nat, j < M → H.fn (D.c j) = (crealOddHarmonicRingData M hM).c j) ∧
    (∀ j : Nat, j < M → H.fn (D.rinv j) = (crealOddHarmonicRingData M hM).rinv j) ∧
    (H.fn (rsum C M D.c) = rsum cComplexCRing M (crealOddHarmonicRingData M hM).c) ∧
    (∀ i j : Nat, i < M → j < M →
      H.fn (clearedSchurMat C M D.c i j) =
        clearedSchurMat cComplexCRing M (crealOddHarmonicRingData M hM).c i j) := by
  let Dc := crealOddHarmonicRingData M hM
  have hxi : H.fn D.xi = Dc.xi := by
    rw [D.hxi, H.map_mul, hzeta, ← Dc.hxi]
  have hc_eq : ∀ j : Nat, j < M → H.fn (D.c j) = Dc.c j := by
    intro j hj
    have h1 := congrArg H.fn (D.hc j hj)
    simp only [H.map_mul, H.map_rsub, H.map_one, H.map_rpow, H.map_neg, H.map_ofInt, hzeta, hxi] at h1
    exact Dc.hr_cancel j hj (H.fn (D.c j)) (Dc.c j) (h1.trans (Dc.hc j hj).symm)
  have hrinv_eq : ∀ j : Nat, j < M → H.fn (D.rinv j) = Dc.rinv j := by
    intro j hj
    let rj := cComplexCRing.mul Dc.zeta (rpow cComplexCRing Dc.xi j)
    have h1 : cComplexCRing.mul rj (H.fn (D.rinv j)) = cComplexCRing.one := by
      have h := congrArg H.fn (D.hrinv j hj)
      simp only [H.map_mul, H.map_rpow, H.map_one, hzeta, hxi] at h
      exact h
    have h2 : cComplexCRing.mul rj (Dc.rinv j) = cComplexCRing.one := Dc.hrinv j hj
    calc H.fn (D.rinv j)
        = cComplexCRing.mul cComplexCRing.one (H.fn (D.rinv j)) := (cComplexCRing.one_mul _).symm
      _ = cComplexCRing.mul (cComplexCRing.mul (Dc.rinv j) rj) (H.fn (D.rinv j)) := by
          rw [cComplexCRing.mul_comm (Dc.rinv j) rj, h2]
      _ = cComplexCRing.mul (Dc.rinv j) (cComplexCRing.mul rj (H.fn (D.rinv j))) :=
          cComplexCRing.mul_assoc _ _ _
      _ = cComplexCRing.mul (Dc.rinv j) cComplexCRing.one := by rw [h1]
      _ = Dc.rinv j := mul_one cComplexCRing (Dc.rinv j)
  have hsum_eq : H.fn (rsum C M D.c) = rsum cComplexCRing M Dc.c := by
    rw [H.map_rsum]
    exact rsum_congr cComplexCRing M _ _ hc_eq
  have hschur_eq : ∀ i j : Nat, i < M → j < M →
      H.fn (clearedSchurMat C M D.c i j) = clearedSchurMat cComplexCRing M Dc.c i j := by
    intro i j _hi _hj
    unfold clearedSchurMat
    rw [H.map_rsub, H.map_mul, H.map_ofNat]
    have hAEE : H.fn (blockDiagA C M i j) = blockDiagA cComplexCRing M i j := by
      unfold blockDiagA
      split
      · exact H.map_ofNat _
      · exact H.map_zero
    have hAOE : ∀ a b : Nat, H.fn (blockAOE C M D.c a b) = blockAOE cComplexCRing M Dc.c a b := by
      intro a b
      unfold blockAOE
      rw [H.map_neg, hc_eq _ (Nat.mod_lt _ (by omega))]
    have hAEO : ∀ a b : Nat, H.fn (blockAEO C M D.c a b) = blockAEO cComplexCRing M Dc.c a b := by
      intro a b
      unfold blockAEO
      rw [H.map_neg, hc_eq _ (Nat.mod_lt _ (by omega))]
    have hmat : H.fn (matMul C M (blockAEO C M D.c) (blockAOE C M D.c) i j) =
        matMul cComplexCRing M (blockAEO cComplexCRing M Dc.c) (blockAOE cComplexCRing M Dc.c) i j := by
      unfold matMul
      rw [H.map_rsum]
      apply rsum_congr
      intro k _hk
      rw [H.map_mul, hAEO i k, hAOE k j]
    rw [hAEE, hmat]
  exact ⟨hc_eq, hrinv_eq, hsum_eq, hschur_eq⟩

/-! #### Explicit Cyclotomic Ring Homomorphisms `R_N -> CComplex` for `N = 2, 4, 6, 8, 10, 12` -/

private def homN2 : ToCComplexHom intCRing where
  fn z := ofInt cComplexCRing z
  map_zero := ofInt_zero cComplexCRing
  map_one := ofInt_one cComplexCRing
  map_add x y := ofInt_add cComplexCRing x y
  map_neg x := ofInt_neg cComplexCRing x
  map_mul x y := ofInt_mul cComplexCRing x y

private theorem homN2_zeta : homN2.fn ringDataN2.zeta = (crealOddHarmonicRingData 1 (by omega)).zeta := by
  change ofInt cComplexCRing (-1) = unitVec (CReal.ofRat (1 / RatQ.ofNat 1) * piCReal)
  have h1 : (1 : RatQ) / RatQ.ofNat 1 = 1 := RatQ.div_one 1
  rw [h1, cComplex_ofInt (-1)]
  change (CReal.ofRat (-1), 0) = unitVec (1 * piCReal)
  rw [CReal.one_mul]
  exact Prod.ext cosCReal_pi.symm sinCReal_pi.symm

/-- Constructive `sinCReal piHalf = 1`. -/
theorem sinCReal_piHalf : sinCReal piHalf = 1 := by
  have hsq : sinCReal piHalf * sinCReal piHalf = 1 * 1 := by
    have hpyth := cosCReal_sq_add_sinCReal_sq piHalf
    rw [cosCReal_piHalf, CReal.mul_zero, CReal.zero_add] at hpyth
    rw [hpyth, CReal.one_mul]
  have hsin_nn : (0 : CReal) ≤ sinCReal piHalf := by
    have hgen : ∀ p : CReal, SafeLe (CReal.ofRat ((3 : RatQ) / 2)) p →
        SafeLe p (CReal.ofRat ((8 : RatQ) / 5)) → SafeLe 0 (sinCReal p) := by
      intro p hlo hhi
      have hp0 : (0 : CReal) ≤ p :=
        CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 3 / 2)) hlo.le
      have hhalf := sinCReal_ge_half_on_0_8_5 hp0 hhi.le
      have h0 : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 2) * p := by
        have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0)
          (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 2)) (CReal.le_refl 0) hp0
        rwa [CReal.zero_mul] at this
      exact ⟨CReal.le_trans h0 hhalf⟩
    exact (hgen piHalf piHalf_bounds.1 piHalf_bounds.2).le
  exact creal_sq_eq_cancel_of_pos (by decide : (0 : RatQ) < 1) hsin_nn (CReal.le_refl 1) hsq

private def homN4 : ToCComplexHom (zSqrtCRing (-1)) where
  fn x := (CReal.ofRat (RatQ.ofInt x.1), CReal.ofRat (RatQ.ofInt x.2))
  map_zero := rfl
  map_one := rfl
  map_add x y := Prod.ext
    (by simp only [zSqrtCRing, zadd, RatQ.ofInt_add, CReal.ofRat_add]; rfl)
    (by simp only [zSqrtCRing, zadd, RatQ.ofInt_add, CReal.ofRat_add]; rfl)
  map_neg x := Prod.ext
    (by simp only [zSqrtCRing, zneg, RatQ.ofInt_neg, CReal.ofRat_neg]; rfl)
    (by simp only [zSqrtCRing, zneg, RatQ.ofInt_neg, CReal.ofRat_neg]; rfl)
  map_mul x y := by
    apply Prod.ext
    · simp only [zSqrtCRing, zmul, cComplexCRing, cComplexMul]
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_sub,
          ← RatQ.ofInt_mul, ← RatQ.ofInt_mul, ← RatQ.ofInt_sub]
      congr 2
      rw [Int.neg_mul, Int.one_mul, Int.sub_eq_add_neg, Int.neg_mul]
    · simp only [zSqrtCRing, zmul, cComplexCRing, cComplexMul]
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_add,
          ← RatQ.ofInt_mul, ← RatQ.ofInt_mul, ← RatQ.ofInt_add]

private theorem homN4_zeta : homN4.fn ringDataN4.zeta = (crealOddHarmonicRingData 2 (by omega)).zeta := by
  change (0, 1) = unitVec (CReal.ofRat (1 / RatQ.ofNat 2) * piCReal)
  have hpi : CReal.ofRat (1 / RatQ.ofNat 2) * piCReal = piHalf := by
    unfold piCReal
    rw [CReal.mul_add, ← CReal.add_mul, ← CReal.ofRat_add]
    have h1 : (1 : RatQ) / RatQ.ofNat 2 + 1 / RatQ.ofNat 2 = 1 := by decide
    rw [h1]; exact CReal.one_mul piHalf
  rw [hpi]
  exact Prod.ext cosCReal_piHalf.symm sinCReal_piHalf.symm

/-- Helper: general quadratic cyclotomic ring hom from `zCyc6CRing` (`w^2 - w + 1 = 0`). -/
private theorem zetaN6_poly :
    let w := (crealOddHarmonicRingData 3 (by omega)).zeta
    cComplexCRing.mul w w = rsub cComplexCRing w cComplexCRing.one := by
  intro w
  let D := crealOddHarmonicRingData 3 (by omega)
  have hw3 : cComplexCRing.mul (cComplexCRing.mul w w) w = cComplexCRing.neg cComplexCRing.one := by
    have h := D.hzetaM
    simp only [rpow, cComplexCRing.one_mul] at h
    exact h
  -- `(w + 1) * (w^2 - w + 1) = w^3 + 1 = 0`
  have hprod : cComplexCRing.mul (cComplexCRing.add w cComplexCRing.one)
      (cComplexCRing.add (rsub cComplexCRing (cComplexCRing.mul w w) w) cComplexCRing.one) =
      cComplexCRing.zero := by
    rw [right_distrib, cComplexCRing.one_mul, cComplexCRing.left_distrib, mul_rsub,
        cComplexCRing.mul_comm w (cComplexCRing.mul w w), hw3, mul_one]
    -- `((-1 - w^2) + w) + ((w^2 - w) + 1) = 0`
    simp only [rsub]
    have hre : ∀ a b c : CComplex,
        cComplexCRing.add
          (cComplexCRing.add (cComplexCRing.add (cComplexCRing.neg a) (cComplexCRing.neg b)) c)
          (cComplexCRing.add (cComplexCRing.add b (cComplexCRing.neg c)) a) = cComplexCRing.zero := by
      intro a b c
      rw [add_four cComplexCRing (cComplexCRing.add (cComplexCRing.neg a) (cComplexCRing.neg b)) c
            (cComplexCRing.add b (cComplexCRing.neg c)) a,
          cComplexCRing.add_comm (cComplexCRing.neg a) (cComplexCRing.neg b),
          add_four cComplexCRing (cComplexCRing.neg b) (cComplexCRing.neg a) b (cComplexCRing.neg c),
          neg_add, cComplexCRing.zero_add,
          cComplexCRing.add_comm (cComplexCRing.neg a) (cComplexCRing.neg c),
          add_four cComplexCRing (cComplexCRing.neg c) (cComplexCRing.neg a) c a,
          neg_add, neg_add, cComplexCRing.zero_add]
    exact hre cComplexCRing.one (cComplexCRing.mul w w) w
  -- `w + 1 = 1 - (-w) = 1 - e^{i*4*pi/3}` has normSq = 4 sin^2(2*pi/3) > 0, so cancellative!
  have hw_plus_1_eq : cComplexCRing.add w cComplexCRing.one =
      rsub cComplexCRing cComplexCRing.one
        (unitVec (CReal.ofRat ((2 : RatQ) / 3) * piCReal + CReal.ofRat ((2 : RatQ) / 3) * piCReal)) := by
    have h43 : CReal.ofRat ((2 : RatQ) / 3) * piCReal + CReal.ofRat ((2 : RatQ) / 3) * piCReal =
        piCReal + CReal.ofRat (1 / RatQ.ofNat 3) * piCReal := by
      calc CReal.ofRat ((2 : RatQ) / 3) * piCReal + CReal.ofRat ((2 : RatQ) / 3) * piCReal
          = CReal.ofRat ((2 : RatQ) / 3 + (2 : RatQ) / 3) * piCReal := by rw [← CReal.add_mul, ← CReal.ofRat_add]
        _ = CReal.ofRat (1 + 1 / RatQ.ofNat 3) * piCReal := by
            apply congrArg (fun t => CReal.ofRat t * piCReal); decide
        _ = (1 : CReal) * piCReal + CReal.ofRat (1 / RatQ.ofNat 3) * piCReal := by
            rw [CReal.ofRat_add, CReal.add_mul]; rfl
        _ = piCReal + CReal.ofRat (1 / RatQ.ofNat 3) * piCReal := by rw [CReal.one_mul]
    rw [h43, ← unitVec_add]
    have hpi : unitVec piCReal = cComplexCRing.neg cComplexCRing.one :=
      Prod.ext cosCReal_pi sinCReal_pi
    rw [hpi, neg_mul, cComplexCRing.one_mul]
    simp only [rsub, neg_neg, cComplexCRing.add_comm]
    rfl
  have hcancel : ∀ z : CComplex,
      cComplexCRing.mul (cComplexCRing.add w cComplexCRing.one) z = cComplexCRing.zero →
      z = cComplexCRing.zero := by
    rw [hw_plus_1_eq]
    exact cComplex_one_sub_unitVec_cancel_aux (by decide : (0 : RatQ) < 2 / 3) (by decide : (2 : RatQ) / 3 < 1)
  have hzero := hcancel _ hprod
  -- From `(w^2 - w) + 1 = 0`, conclude `w^2 = w - 1`
  have hstep := congrArg (fun t => cComplexCRing.add t (rsub cComplexCRing w cComplexCRing.one)) hzero
  simp only [rsub] at hstep ⊢
  rw [cComplexCRing.zero_add] at hstep
  have hL : cComplexCRing.add
      (cComplexCRing.add (cComplexCRing.add (cComplexCRing.mul w w) (cComplexCRing.neg w)) cComplexCRing.one)
      (cComplexCRing.add w (cComplexCRing.neg cComplexCRing.one)) = cComplexCRing.mul w w := by
    rw [cComplexCRing.add_assoc (cComplexCRing.add (cComplexCRing.mul w w) (cComplexCRing.neg w)),
        cComplexCRing.add_comm cComplexCRing.one (cComplexCRing.add w (cComplexCRing.neg cComplexCRing.one)),
        cComplexCRing.add_assoc w, neg_add, add_zero, cComplexCRing.add_assoc, neg_add, add_zero]
  rwa [hL] at hstep

private def homN6 : ToCComplexHom zCyc6CRing where
  fn x :=
    let w := (crealOddHarmonicRingData 3 (by omega)).zeta
    cComplexCRing.add (ofInt cComplexCRing x.1) (cComplexCRing.mul (ofInt cComplexCRing x.2) w)
  map_zero := by
    change cComplexCRing.add (ofInt cComplexCRing 0) (cComplexCRing.mul (ofInt cComplexCRing 0) _) = _
    rw [ofInt_zero, zero_mul, cComplexCRing.zero_add]
  map_one := by
    change cComplexCRing.add (ofInt cComplexCRing 1) (cComplexCRing.mul (ofInt cComplexCRing 0) _) = _
    rw [ofInt_one, ofInt_zero, zero_mul, add_zero]
  map_add x y := by
    dsimp only [zCyc6CRing, zadd]
    rw [ofInt_add, ofInt_add, right_distrib, add_four]
  map_neg x := by
    dsimp only [zCyc6CRing, zneg]
    rw [ofInt_neg, ofInt_neg, neg_mul, neg_add_distrib]
  map_mul x y := by
    dsimp only [zCyc6CRing, zmulCyc6]
    let w := (crealOddHarmonicRingData 3 (by omega)).zeta
    have hw2 : cComplexCRing.mul w w = rsub cComplexCRing w cComplexCRing.one := zetaN6_poly
    simp only [ofInt_sub, ofInt_add, ofInt_mul, right_distrib, cComplexCRing.left_distrib]
    have hm1 : cComplexCRing.mul (ofInt cComplexCRing x.1) (cComplexCRing.mul (ofInt cComplexCRing y.2) w) =
        cComplexCRing.mul (cComplexCRing.mul (ofInt cComplexCRing x.1) (ofInt cComplexCRing y.2)) w :=
      (cComplexCRing.mul_assoc _ _ _).symm
    have hm2 : cComplexCRing.mul (cComplexCRing.mul (ofInt cComplexCRing x.2) w) (ofInt cComplexCRing y.1) =
        cComplexCRing.mul (cComplexCRing.mul (ofInt cComplexCRing x.2) (ofInt cComplexCRing y.1)) w := by
      rw [cComplexCRing.mul_assoc, cComplexCRing.mul_comm w, ← cComplexCRing.mul_assoc]
    have hm3 : cComplexCRing.mul (cComplexCRing.mul (ofInt cComplexCRing x.2) w) (cComplexCRing.mul (ofInt cComplexCRing y.2) w) =
        cComplexCRing.mul (cComplexCRing.mul (ofInt cComplexCRing x.2) (ofInt cComplexCRing y.2))
          (rsub cComplexCRing w cComplexCRing.one) := by
      rw [← hw2, cComplexCRing.mul_assoc (ofInt cComplexCRing x.2),
          ← cComplexCRing.mul_assoc w (ofInt cComplexCRing y.2), cComplexCRing.mul_comm w (ofInt cComplexCRing y.2),
          cComplexCRing.mul_assoc (ofInt cComplexCRing y.2), ← cComplexCRing.mul_assoc (ofInt cComplexCRing x.2)]
    rw [hm1, hm2, hm3, mul_rsub, mul_one]
    simp only [rsub]
    -- Rearrange 5 terms identically
    let a := cComplexCRing.mul (ofInt cComplexCRing x.1) (ofInt cComplexCRing y.1)
    let b := cComplexCRing.mul (cComplexCRing.mul (ofInt cComplexCRing x.2) (ofInt cComplexCRing y.2)) w
    let c := cComplexCRing.neg (cComplexCRing.mul (ofInt cComplexCRing x.2) (ofInt cComplexCRing y.2))
    let d := cComplexCRing.mul (cComplexCRing.mul (ofInt cComplexCRing x.1) (ofInt cComplexCRing y.2)) w
    let e := cComplexCRing.mul (cComplexCRing.mul (ofInt cComplexCRing x.2) (ofInt cComplexCRing y.1)) w
    change cComplexCRing.add (cComplexCRing.add a c) (cComplexCRing.add (cComplexCRing.add d e) b) =
        cComplexCRing.add (cComplexCRing.add a e) (cComplexCRing.add d (cComplexCRing.add b c))
    rw [cComplexCRing.add_comm d e, cComplexCRing.add_comm b c, ← cComplexCRing.add_assoc d c b,
        cComplexCRing.add_comm d c, cComplexCRing.add_assoc c d b,
        add_four cComplexCRing a e c (cComplexCRing.add d b),
        cComplexCRing.add_assoc e d b]

private theorem homN6_zeta : homN6.fn ringDataN6.zeta = (crealOddHarmonicRingData 3 (by omega)).zeta := by
  change cComplexCRing.add (ofInt cComplexCRing 0) (cComplexCRing.mul (ofInt cComplexCRing 1) _) = _
  rw [ofInt_zero, ofInt_one, cComplexCRing.one_mul, cComplexCRing.zero_add]

/-- Generic `ZQuad` -> `CComplex` ring homomorphism builder given the degree-4 polynomial
    `w^4 = c0 + c1*w + c2*w^2 + c3*w^3` satisfied by `w : CComplex`. -/
private def zQuadEval (w : CComplex) (x : ZQuad) : CComplex :=
  cComplexCRing.add
    (cComplexCRing.add (ofInt cComplexCRing x.a0) (cComplexCRing.mul (ofInt cComplexCRing x.a1) w))
    (cComplexCRing.add (cComplexCRing.mul (ofInt cComplexCRing x.a2) (rpow cComplexCRing w 2))
                       (cComplexCRing.mul (ofInt cComplexCRing x.a3) (rpow cComplexCRing w 3)))

private theorem zQuadEval_zero (w : CComplex) : zQuadEval w qzZero = cComplexCRing.zero := by
  unfold zQuadEval qzZero
  simp only [ofInt_zero, zero_mul, cComplexCRing.zero_add]

private theorem zQuadEval_one (w : CComplex) : zQuadEval w qzOne = cComplexCRing.one := by
  unfold zQuadEval qzOne
  simp only [ofInt_one, ofInt_zero, zero_mul, add_zero]

private theorem zQuadEval_add (w : CComplex) (x y : ZQuad) :
    zQuadEval w (qzAdd x y) = cComplexCRing.add (zQuadEval w x) (zQuadEval w y) := by
  unfold zQuadEval qzAdd
  simp only [ofInt_add, right_distrib]
  symm
  rw [add_four cComplexCRing (cComplexCRing.add _ _) _ (cComplexCRing.add _ _) _,
      add_four cComplexCRing (ofInt cComplexCRing x.a0) _ (ofInt cComplexCRing y.a0) _,
      add_four cComplexCRing (cComplexCRing.mul (ofInt cComplexCRing x.a2) _) _
        (cComplexCRing.mul (ofInt cComplexCRing y.a2) _) _]

private theorem zQuadEval_neg (w : CComplex) (x : ZQuad) :
    zQuadEval w (qzNeg x) = cComplexCRing.neg (zQuadEval w x) := by
  unfold zQuadEval qzNeg
  simp only [ofInt_neg, neg_mul, neg_add_distrib]

private theorem zQuadEval_X (w : CComplex) : zQuadEval w qzX = w := by
  unfold zQuadEval qzX
  simp only [ofInt_zero, ofInt_one, zero_mul, cComplexCRing.one_mul, cComplexCRing.zero_add, add_zero]

/-- Helper: `cComplex` addition rearrangement of 4 pairs. -/
private theorem cComplex_linear_comb4 (w : CComplex) (a0 a1 a2 a3 b0 b1 b2 b3 : Int)
    (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) :
    zQuadEval w ⟨a0, a1, a2, a3⟩ = zQuadEval w ⟨b0, b1, b2, b3⟩ := by
  subst h0; subst h1; subst h2; subst h3; rfl

/-- Generic `ZQuad` multiplication hom check given `w^4`, `w^5`, `w^6` expansions. -/
private theorem zQuadEval_mul_general (w : CComplex)
    (c40 c41 c42 c43 c50 c51 c52 c53 c60 c61 c62 c63 : Int)
    (hw4 : rpow cComplexCRing w 4 = zQuadEval w ⟨c40, c41, c42, c43⟩)
    (hw5 : rpow cComplexCRing w 5 = zQuadEval w ⟨c50, c51, c52, c53⟩)
    (hw6 : rpow cComplexCRing w 6 = zQuadEval w ⟨c60, c61, c62, c63⟩)
    (x y : ZQuad) :
    cComplexCRing.mul (zQuadEval w x) (zQuadEval w y) =
      zQuadEval w
        ⟨x.a0 * y.a0 + (x.a1 * y.a3 + x.a2 * y.a2 + x.a3 * y.a1) * c40 +
           (x.a2 * y.a3 + x.a3 * y.a2) * c50 + (x.a3 * y.a3) * c60,
         x.a0 * y.a1 + x.a1 * y.a0 + (x.a1 * y.a3 + x.a2 * y.a2 + x.a3 * y.a1) * c41 +
           (x.a2 * y.a3 + x.a3 * y.a2) * c51 + (x.a3 * y.a3) * c61,
         x.a0 * y.a2 + x.a1 * y.a1 + x.a2 * y.a0 + (x.a1 * y.a3 + x.a2 * y.a2 + x.a3 * y.a1) * c42 +
           (x.a2 * y.a3 + x.a3 * y.a2) * c52 + (x.a3 * y.a3) * c62,
         x.a0 * y.a3 + x.a1 * y.a2 + x.a2 * y.a1 + x.a3 * y.a0 +
           (x.a1 * y.a3 + x.a2 * y.a2 + x.a3 * y.a1) * c43 +
           (x.a2 * y.a3 + x.a3 * y.a2) * c53 + (x.a3 * y.a3) * c63⟩ := by
  have hscale : ∀ (k : Int) (q : ZQuad),
      cComplexCRing.mul (ofInt cComplexCRing k) (zQuadEval w q) =
        zQuadEval w ⟨k * q.a0, k * q.a1, k * q.a2, k * q.a3⟩ := by
    intro k q
    unfold zQuadEval
    simp only [cComplexCRing.left_distrib, ← cComplexCRing.mul_assoc, ← ofInt_mul]
  have hterm : ∀ (a b : Int) (m n : Nat),
      cComplexCRing.mul (cComplexCRing.mul (ofInt cComplexCRing a) (rpow cComplexCRing w m))
                        (cComplexCRing.mul (ofInt cComplexCRing b) (rpow cComplexCRing w n)) =
        cComplexCRing.mul (ofInt cComplexCRing (a * b)) (rpow cComplexCRing w (m + n)) := by
    intro a b m n
    rw [ofInt_mul, rpow_add, cComplexCRing.mul_assoc (ofInt cComplexCRing a),
        ← cComplexCRing.mul_assoc (rpow cComplexCRing w m), cComplexCRing.mul_comm (rpow cComplexCRing w m) (ofInt cComplexCRing b),
        cComplexCRing.mul_assoc (ofInt cComplexCRing b), ← cComplexCRing.mul_assoc (ofInt cComplexCRing a)]
  have hw0 : rpow cComplexCRing w 0 = cComplexCRing.one := rfl
  have hw1 : rpow cComplexCRing w 1 = w := cComplexCRing.one_mul w
  -- Write zQuadEval as sum of 4 powers: a0*w^0 + a1*w^1 + a2*w^2 + a3*w^3
  have hexp : ∀ z : ZQuad, zQuadEval w z =
      cComplexCRing.add
        (cComplexCRing.add (cComplexCRing.mul (ofInt cComplexCRing z.a0) (rpow cComplexCRing w 0))
                           (cComplexCRing.mul (ofInt cComplexCRing z.a1) (rpow cComplexCRing w 1)))
        (cComplexCRing.add (cComplexCRing.mul (ofInt cComplexCRing z.a2) (rpow cComplexCRing w 2))
                           (cComplexCRing.mul (ofInt cComplexCRing z.a3) (rpow cComplexCRing w 3))) := by
    intro z; unfold zQuadEval; rw [hw0, hw1, mul_one]
  -- Expand product into powers 0..6
  have hmon : ∀ (k : Int) (n : Nat),
      (n = 0 → cComplexCRing.mul (ofInt cComplexCRing k) (rpow cComplexCRing w n) = zQuadEval w ⟨k, 0, 0, 0⟩) ∧
      (n = 1 → cComplexCRing.mul (ofInt cComplexCRing k) (rpow cComplexCRing w n) = zQuadEval w ⟨0, k, 0, 0⟩) ∧
      (n = 2 → cComplexCRing.mul (ofInt cComplexCRing k) (rpow cComplexCRing w n) = zQuadEval w ⟨0, 0, k, 0⟩) ∧
      (n = 3 → cComplexCRing.mul (ofInt cComplexCRing k) (rpow cComplexCRing w n) = zQuadEval w ⟨0, 0, 0, k⟩) := by
    intro k n
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h
    · unfold zQuadEval; simp only [rpow, mul_one, ofInt_zero, zero_mul, add_zero]
    · unfold zQuadEval; simp only [rpow, cComplexCRing.one_mul, ofInt_zero, zero_mul, cComplexCRing.zero_add, add_zero]
    · unfold zQuadEval; simp only [ofInt_zero, zero_mul, cComplexCRing.zero_add, add_zero]
    · unfold zQuadEval; simp only [ofInt_zero, zero_mul, cComplexCRing.zero_add]
  rw [hexp x, hexp y]
  simp only [right_distrib, cComplexCRing.left_distrib, hterm]
  rw [(hmon _ 0).1 rfl, (hmon _ 1).2.1 rfl, (hmon _ 2).2.2.1 rfl, (hmon _ 3).2.2.2 rfl,
      (hmon _ 1).2.1 rfl, (hmon _ 2).2.2.1 rfl, (hmon _ 3).2.2.2 rfl,
      (hmon _ 2).2.2.1 rfl, (hmon _ 3).2.2.2 rfl, (hmon _ 3).2.2.2 rfl]
  simp only [hw4, hw5, hw6, hscale, ← zQuadEval_add, qzAdd]
  apply cComplex_linear_comb4 <;>
    (simp only [Int.add_zero, Int.zero_add, Int.add_mul, Int.mul_assoc]; omega)

private theorem zetaN8_pows :
    let w := (crealOddHarmonicRingData 4 (by omega)).zeta
    rpow cComplexCRing w 4 = zQuadEval w ⟨-1, 0, 0, 0⟩ ∧
    rpow cComplexCRing w 5 = zQuadEval w ⟨0, -1, 0, 0⟩ ∧
    rpow cComplexCRing w 6 = zQuadEval w ⟨0, 0, -1, 0⟩ := by
  intro w
  have hw4 : rpow cComplexCRing w 4 = cComplexCRing.neg cComplexCRing.one :=
    (crealOddHarmonicRingData 4 (by omega)).hzetaM
  refine ⟨?_, ?_, ?_⟩
  · rw [hw4]; unfold zQuadEval; simp only [ofInt_neg, ofInt_one, ofInt_zero, zero_mul, add_zero]
  · change cComplexCRing.mul (rpow cComplexCRing w 4) w = _
    rw [hw4, neg_mul, cComplexCRing.one_mul]
    unfold zQuadEval; simp only [ofInt_zero, ofInt_neg, ofInt_one, zero_mul, neg_mul, cComplexCRing.one_mul, cComplexCRing.zero_add, add_zero]
  · change cComplexCRing.mul (cComplexCRing.mul (rpow cComplexCRing w 4) w) w = _
    rw [hw4, neg_mul, cComplexCRing.one_mul, neg_mul]
    unfold zQuadEval; simp only [ofInt_zero, ofInt_neg, ofInt_one, zero_mul, neg_mul, cComplexCRing.one_mul, cComplexCRing.zero_add, add_zero, rpow]

private def homN8 : ToCComplexHom zCyc8CRing where
  fn x := zQuadEval (crealOddHarmonicRingData 4 (by omega)).zeta x
  map_zero := zQuadEval_zero _
  map_one := zQuadEval_one _
  map_add := zQuadEval_add _
  map_neg := zQuadEval_neg _
  map_mul x y := by
    have hp := zetaN8_pows
    have h := zQuadEval_mul_general _ (-1) 0 0 0 0 (-1) 0 0 0 0 (-1) 0 hp.1 hp.2.1 hp.2.2 x y
    rw [h]
    dsimp only [zCyc8CRing, qzMul8]
    apply cComplex_linear_comb4 <;> omega

private theorem homN8_zeta : homN8.fn ringDataN8.zeta = (crealOddHarmonicRingData 4 (by omega)).zeta :=
  zQuadEval_X _

private theorem zetaN12_pows :
    let w := (crealOddHarmonicRingData 6 (by omega)).zeta
    rpow cComplexCRing w 4 = zQuadEval w ⟨-1, 0, 1, 0⟩ ∧
    rpow cComplexCRing w 5 = zQuadEval w ⟨0, -1, 0, 1⟩ ∧
    rpow cComplexCRing w 6 = zQuadEval w ⟨-1, 0, 0, 0⟩ := by
  intro w
  let D := crealOddHarmonicRingData 6 (by omega)
  have hw6 : rpow cComplexCRing w 6 = cComplexCRing.neg cComplexCRing.one := D.hzetaM
  -- Show `(w^2 + 1) * (w^4 - w^2 + 1) = w^6 + 1 = 0`
  have hw2 : rpow cComplexCRing w 2 = D.xi := by
    simp only [rpow, cComplexCRing.one_mul, D.hxi]; rfl
  have hw4_eq_xi2 : rpow cComplexCRing w 4 = rpow cComplexCRing D.xi 2 := by
    rw [← hw2, ← rpow_mul]
  have hprod : cComplexCRing.mul (cComplexCRing.add D.xi cComplexCRing.one)
      (cComplexCRing.add (rsub cComplexCRing (rpow cComplexCRing D.xi 2) D.xi) cComplexCRing.one) =
      cComplexCRing.zero := by
    have hxi3 : rpow cComplexCRing D.xi 3 = cComplexCRing.neg cComplexCRing.one := by
      rw [← hw2, ← rpow_mul]; exact hw6
    rw [right_distrib, cComplexCRing.one_mul, cComplexCRing.left_distrib, mul_rsub, mul_one]
    have hcube : cComplexCRing.mul D.xi (rpow cComplexCRing D.xi 2) = cComplexCRing.neg cComplexCRing.one := by
      rw [cComplexCRing.mul_comm]; exact hxi3
    have hsq : cComplexCRing.mul D.xi D.xi = rpow cComplexCRing D.xi 2 := by
      simp only [rpow, cComplexCRing.one_mul]
    rw [hcube, hsq]
    simp only [rsub]
    have hre : ∀ a b c : CComplex,
        cComplexCRing.add
          (cComplexCRing.add (cComplexCRing.add (cComplexCRing.neg a) (cComplexCRing.neg b)) c)
          (cComplexCRing.add (cComplexCRing.add b (cComplexCRing.neg c)) a) = cComplexCRing.zero := by
      intro a b c
      rw [add_four cComplexCRing (cComplexCRing.add (cComplexCRing.neg a) (cComplexCRing.neg b)) c
            (cComplexCRing.add b (cComplexCRing.neg c)) a,
          cComplexCRing.add_comm (cComplexCRing.neg a) (cComplexCRing.neg b),
          add_four cComplexCRing (cComplexCRing.neg b) (cComplexCRing.neg a) b (cComplexCRing.neg c),
          neg_add, cComplexCRing.zero_add,
          cComplexCRing.add_comm (cComplexCRing.neg a) (cComplexCRing.neg c),
          add_four cComplexCRing (cComplexCRing.neg c) (cComplexCRing.neg a) c a,
          neg_add, neg_add, cComplexCRing.zero_add]
    exact hre cComplexCRing.one (rpow cComplexCRing D.xi 2) D.xi
  -- `xi + 1 = e^{i*pi/3} + 1 = 1 - e^{i*4*pi/3}` is cancellative!
  have hxi_plus_1_eq : cComplexCRing.add D.xi cComplexCRing.one =
      rsub cComplexCRing cComplexCRing.one
        (unitVec (CReal.ofRat ((2 : RatQ) / 3) * piCReal + CReal.ofRat ((2 : RatQ) / 3) * piCReal)) := by
    have h43 : CReal.ofRat ((2 : RatQ) / 3) * piCReal + CReal.ofRat ((2 : RatQ) / 3) * piCReal =
        piCReal + CReal.ofRat (2 / RatQ.ofNat 6) * piCReal := by
      calc CReal.ofRat ((2 : RatQ) / 3) * piCReal + CReal.ofRat ((2 : RatQ) / 3) * piCReal
          = CReal.ofRat ((2 : RatQ) / 3 + (2 : RatQ) / 3) * piCReal := by rw [← CReal.add_mul, ← CReal.ofRat_add]
        _ = CReal.ofRat (1 + 2 / RatQ.ofNat 6) * piCReal := by
            apply congrArg (fun t => CReal.ofRat t * piCReal); decide
        _ = (1 : CReal) * piCReal + CReal.ofRat (2 / RatQ.ofNat 6) * piCReal := by
            rw [CReal.ofRat_add, CReal.add_mul]; rfl
        _ = piCReal + CReal.ofRat (2 / RatQ.ofNat 6) * piCReal := by rw [CReal.one_mul]
    rw [h43, ← unitVec_add]
    have hpi : unitVec piCReal = cComplexCRing.neg cComplexCRing.one :=
      Prod.ext cosCReal_pi sinCReal_pi
    rw [hpi, neg_mul, cComplexCRing.one_mul]
    simp only [rsub, neg_neg, cComplexCRing.add_comm]
    rfl
  have hcancel : ∀ z : CComplex,
      cComplexCRing.mul (cComplexCRing.add D.xi cComplexCRing.one) z = cComplexCRing.zero →
      z = cComplexCRing.zero := by
    rw [hxi_plus_1_eq]
    exact cComplex_one_sub_unitVec_cancel_aux (by decide : (0 : RatQ) < 2 / 3) (by decide : (2 : RatQ) / 3 < 1)
  have hzero := hcancel _ hprod
  have hw4_val : rpow cComplexCRing w 4 = rsub cComplexCRing (rpow cComplexCRing w 2) cComplexCRing.one := by
    rw [hw4_eq_xi2, hw2]
    have hstep := congrArg (fun t => cComplexCRing.add t (rsub cComplexCRing D.xi cComplexCRing.one)) hzero
    simp only [rsub] at hstep ⊢
    rw [cComplexCRing.zero_add] at hstep
    have hL : cComplexCRing.add
        (cComplexCRing.add (cComplexCRing.add (rpow cComplexCRing D.xi 2) (cComplexCRing.neg D.xi)) cComplexCRing.one)
        (cComplexCRing.add D.xi (cComplexCRing.neg cComplexCRing.one)) = rpow cComplexCRing D.xi 2 := by
      rw [cComplexCRing.add_assoc (cComplexCRing.add (rpow cComplexCRing D.xi 2) (cComplexCRing.neg D.xi)),
          cComplexCRing.add_comm cComplexCRing.one (cComplexCRing.add D.xi (cComplexCRing.neg cComplexCRing.one)),
          cComplexCRing.add_assoc D.xi, neg_add, add_zero, cComplexCRing.add_assoc, neg_add, add_zero]
    rwa [hL] at hstep
  refine ⟨?_, ?_, ?_⟩
  · rw [hw4_val]; unfold zQuadEval
    simp only [rsub, ofInt_neg, ofInt_one, ofInt_zero, zero_mul, cComplexCRing.one_mul,
               cComplexCRing.zero_add, cComplexCRing.add_comm]
  · change cComplexCRing.mul (rpow cComplexCRing w 4) w = _
    rw [hw4_val, rsub_mul, cComplexCRing.one_mul]
    unfold zQuadEval
    simp only [rsub, ofInt_neg, ofInt_one, ofInt_zero, zero_mul, neg_mul, cComplexCRing.one_mul,
               cComplexCRing.zero_add, rpow, cComplexCRing.add_comm]
  · rw [hw6]; unfold zQuadEval; simp only [ofInt_neg, ofInt_one, ofInt_zero, zero_mul, add_zero]

private def homN12 : ToCComplexHom zCyc12CRing where
  fn x := zQuadEval (crealOddHarmonicRingData 6 (by omega)).zeta x
  map_zero := zQuadEval_zero _
  map_one := zQuadEval_one _
  map_add := zQuadEval_add _
  map_neg := zQuadEval_neg _
  map_mul x y := by
    have hp := zetaN12_pows
    have h := zQuadEval_mul_general _ (-1) 0 1 0 0 (-1) 0 1 (-1) 0 0 0 hp.1 hp.2.1 hp.2.2 x y
    rw [h]
    dsimp only [zCyc12CRing, qzMul12]
    apply cComplex_linear_comb4 <;> omega

private theorem homN12_zeta : homN12.fn ringDataN12.zeta = (crealOddHarmonicRingData 6 (by omega)).zeta :=
  zQuadEval_X _

private theorem zetaN10_pows :
    let w := (crealOddHarmonicRingData 5 (by omega)).zeta
    rpow cComplexCRing w 4 = zQuadEval w ⟨-1, 1, -1, 1⟩ ∧
    rpow cComplexCRing w 5 = zQuadEval w ⟨-1, 0, 0, 0⟩ ∧
    rpow cComplexCRing w 6 = zQuadEval w ⟨0, -1, 0, 0⟩ := by
  intro w
  let D := crealOddHarmonicRingData 5 (by omega)
  have hw5 : rpow cComplexCRing w 5 = cComplexCRing.neg cComplexCRing.one := D.hzetaM
  -- Show `(w + 1) * (w^4 - w^3 + w^2 - w + 1) = w^5 + 1 = 0`
  have hw4_poly : rpow cComplexCRing w 4 = zQuadEval w ⟨-1, 1, -1, 1⟩ := by
    let P := rsub cComplexCRing (rpow cComplexCRing w 4) (zQuadEval w ⟨-1, 1, -1, 1⟩)
    have hP_mul : cComplexCRing.mul (cComplexCRing.add w cComplexCRing.one) P = cComplexCRing.zero := by
      -- Rewrite `P` as `(w^4 + w^2 + 1) - (w^3 + w)`, so `(w + 1) * P = (w^5 + 1) + S - S = w^5 + 1 = 0`
      let w0 := cComplexCRing.one
      let w1 := w
      let w2 := rpow cComplexCRing w 2
      let w3 := rpow cComplexCRing w 3
      let w4 := rpow cComplexCRing w 4
      let w5 := rpow cComplexCRing w 5
      have hm0 : cComplexCRing.mul w w0 = w1 := mul_one cComplexCRing w
      have hm1 : cComplexCRing.mul w w1 = w2 := by
        dsimp only [w1, w2]; change cComplexCRing.mul w w = cComplexCRing.mul (cComplexCRing.mul cComplexCRing.one w) w
        rw [cComplexCRing.one_mul]
      have hm2 : cComplexCRing.mul w w2 = w3 := by
        dsimp only [w2, w3]; change cComplexCRing.mul w (rpow cComplexCRing w 2) = cComplexCRing.mul (rpow cComplexCRing w 2) w
        exact cComplexCRing.mul_comm _ _
      have hm3 : cComplexCRing.mul w w3 = w4 := by
        dsimp only [w3, w4]; change cComplexCRing.mul w (rpow cComplexCRing w 3) = cComplexCRing.mul (rpow cComplexCRing w 3) w
        exact cComplexCRing.mul_comm _ _
      have hm4 : cComplexCRing.mul w w4 = w5 := by
        dsimp only [w4, w5]; change cComplexCRing.mul w (rpow cComplexCRing w 4) = cComplexCRing.mul (rpow cComplexCRing w 4) w
        exact cComplexCRing.mul_comm _ _
      have hP_split : P = rsub cComplexCRing
          (cComplexCRing.add w0 (cComplexCRing.add w4 w2))
          (cComplexCRing.add w3 w1) := by
        dsimp only [P, zQuadEval, w0, w1, w2, w3, w4]
        simp only [ofInt_neg, ofInt_one, neg_mul, cComplexCRing.one_mul, rsub, neg_add_distrib, neg_neg]
        -- Goal: w4 + ((w0 + -w1) + (w2 + -w3)) = (w0 + (w4 + w2)) + (-w3 + -w1)
        rw [add_four cComplexCRing w0 (cComplexCRing.neg w1) w2 (cComplexCRing.neg w3),
            cComplexCRing.add_comm (cComplexCRing.neg w1) (cComplexCRing.neg w3),
            ← cComplexCRing.add_assoc w4,
            cComplexCRing.add_comm w4 (cComplexCRing.add w0 w2),
            cComplexCRing.add_assoc w0 w2 w4,
            cComplexCRing.add_comm w2 w4]
      rw [hP_split, rsub, cComplexCRing.left_distrib, mul_neg]
      let S := cComplexCRing.add (cComplexCRing.add w3 w1) (cComplexCRing.add w4 w2)
      have hpos : cComplexCRing.mul (cComplexCRing.add w cComplexCRing.one)
            (cComplexCRing.add w0 (cComplexCRing.add w4 w2)) =
          cComplexCRing.add (cComplexCRing.add w5 w0) S := by
        dsimp only [S]
        rw [right_distrib, cComplexCRing.one_mul,
            cComplexCRing.left_distrib, cComplexCRing.left_distrib, hm0, hm4, hm2]
        -- (w1 + (w5 + w3)) + (w0 + (w4 + w2)) = (w5 + w0) + ((w3 + w1) + (w4 + w2))
        have hL : cComplexCRing.add w1 (cComplexCRing.add w5 w3) =
            cComplexCRing.add w5 (cComplexCRing.add w3 w1) := by
          rw [cComplexCRing.add_comm w1 (cComplexCRing.add w5 w3),
              cComplexCRing.add_assoc w5 w3 w1]
        rw [hL]
        exact add_four cComplexCRing w5 (cComplexCRing.add w3 w1) w0 (cComplexCRing.add w4 w2)
      have hneg : cComplexCRing.mul (cComplexCRing.add w cComplexCRing.one)
            (cComplexCRing.add w3 w1) = S := by
        dsimp only [S]
        rw [right_distrib, cComplexCRing.one_mul, cComplexCRing.left_distrib, hm3, hm1,
            cComplexCRing.add_comm]
      rw [hpos, hneg, cComplexCRing.add_assoc, cComplexCRing.add_comm S, neg_add, add_zero]
      dsimp only [w5, w0]
      rw [hw5, neg_add]
    have hw_plus_1_eq : cComplexCRing.add w cComplexCRing.one =
        rsub cComplexCRing cComplexCRing.one
          (unitVec (CReal.ofRat ((3 : RatQ) / 5) * piCReal + CReal.ofRat ((3 : RatQ) / 5) * piCReal)) := by
      have h65 : CReal.ofRat ((3 : RatQ) / 5) * piCReal + CReal.ofRat ((3 : RatQ) / 5) * piCReal =
          piCReal + CReal.ofRat (1 / RatQ.ofNat 5) * piCReal := by
        calc CReal.ofRat ((3 : RatQ) / 5) * piCReal + CReal.ofRat ((3 : RatQ) / 5) * piCReal
            = CReal.ofRat ((3 : RatQ) / 5 + (3 : RatQ) / 5) * piCReal := by rw [← CReal.add_mul, ← CReal.ofRat_add]
          _ = CReal.ofRat (1 + 1 / RatQ.ofNat 5) * piCReal := by
              apply congrArg (fun t => CReal.ofRat t * piCReal); decide
          _ = (1 : CReal) * piCReal + CReal.ofRat (1 / RatQ.ofNat 5) * piCReal := by
              rw [CReal.ofRat_add, CReal.add_mul]; rfl
          _ = piCReal + CReal.ofRat (1 / RatQ.ofNat 5) * piCReal := by rw [CReal.one_mul]
      rw [h65, ← unitVec_add]
      have hpi : unitVec piCReal = cComplexCRing.neg cComplexCRing.one :=
        Prod.ext cosCReal_pi sinCReal_pi
      rw [hpi, neg_mul, cComplexCRing.one_mul]
      simp only [rsub, neg_neg, cComplexCRing.add_comm]
      rfl
    have hcancel : ∀ z : CComplex,
        cComplexCRing.mul (cComplexCRing.add w cComplexCRing.one) z = cComplexCRing.zero →
        z = cComplexCRing.zero := by
      rw [hw_plus_1_eq]
      exact cComplex_one_sub_unitVec_cancel_aux (by decide : (0 : RatQ) < 3 / 5) (by decide : (3 : RatQ) / 5 < 1)
    have hP0 := hcancel P hP_mul
    have hadd := congrArg (fun t => cComplexCRing.add t (zQuadEval w ⟨-1, 1, -1, 1⟩)) hP0
    dsimp only [P, rsub] at hadd
    rw [cComplexCRing.add_assoc, neg_add, add_zero, cComplexCRing.zero_add] at hadd
    exact hadd
  refine ⟨hw4_poly, ?_, ?_⟩
  · rw [hw5]; unfold zQuadEval; simp only [ofInt_neg, ofInt_one, ofInt_zero, zero_mul, add_zero]
  · change cComplexCRing.mul (rpow cComplexCRing w 5) w = _
    rw [hw5, neg_mul, cComplexCRing.one_mul]
    unfold zQuadEval; simp only [ofInt_zero, ofInt_neg, ofInt_one, zero_mul, neg_mul, cComplexCRing.one_mul, cComplexCRing.zero_add, add_zero]

private def homN10 : ToCComplexHom zCyc10CRing where
  fn x := zQuadEval (crealOddHarmonicRingData 5 (by omega)).zeta x
  map_zero := zQuadEval_zero _
  map_one := zQuadEval_one _
  map_add := zQuadEval_add _
  map_neg := zQuadEval_neg _
  map_mul x y := by
    have hp := zetaN10_pows
    have h := zQuadEval_mul_general _ (-1) 1 (-1) 1 (-1) 0 0 0 0 (-1) 0 0 hp.1 hp.2.1 hp.2.2 x y
    rw [h]
    dsimp only [zCyc10CRing, qzMul10]
    apply cComplex_linear_comb4 <;>
      simp only [Int.add_zero, Int.mul_zero, Int.mul_one, Int.mul_neg, Int.sub_eq_add_neg]

private theorem homN10_zeta : homN10.fn ringDataN10.zeta = (crealOddHarmonicRingData 5 (by omega)).zeta :=
  zQuadEval_X _

/-! #### Exact `CReal` Sum Helper and Radical Bridges (`sqrt2CReal`, `sqrt3CReal`, `sqrt5CReal`) -/

/-- Real-valued finite sum `sum_{k=0}^{n-1} f k` on `CReal`. -/
def crealSum (n : Nat) (f : Nat → CReal) : CReal :=
  match n with
  | 0 => 0
  | k + 1 => crealSum k f + f k

theorem crealSum_eq_rsum_fst (n : Nat) (f : Nat → CComplex) :
    crealSum n (fun k => (f k).1) = (rsum cComplexCRing n f).1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change crealSum k (fun j => (f j).1) + (f k).1 = (rsum cComplexCRing k f).1 + (f k).1
    rw [ih]

theorem cosCReal_eq_sinCReal_piHalf_sub (x : CReal) : cosCReal x = sinCReal (piHalf - x) := by
  rw [CReal.sub_eq_add_neg, sinCReal_add, sinCReal_piHalf, cosCReal_piHalf, cosCReal_neg,
      CReal.one_mul, CReal.zero_mul, CReal.add_zero]

private theorem cosCReal_rat_mul_pi_nonneg {r : RatQ} (hr0 : 0 < r) (hrh : r < (1 : RatQ) / 2) :
    (0 : CReal) ≤ cosCReal (CReal.ofRat r * piCReal) := by
  rw [cosCReal_eq_sinCReal_piHalf_sub]
  have harg : piHalf - CReal.ofRat r * piCReal = CReal.ofRat ((1 : RatQ) / 2 - r) * piCReal := by
    have hhalf : piHalf = CReal.ofRat ((1 : RatQ) / 2) * piCReal := by
      unfold piCReal
      rw [CReal.mul_add, ← CReal.add_mul, ← CReal.ofRat_add]
      have : (1 : RatQ) / 2 + 1 / 2 = 1 := by decide
      rw [this]; exact (CReal.one_mul piHalf).symm
    rw [hhalf, CReal.ofRat_sub, CReal.sub_mul]
  rw [harg]
  have h1 : 0 < (1 : RatQ) / 2 - r := ratQ_sub_pos_of_lt hrh
  have h2 : (1 : RatQ) / 2 - r < 1 := by
    have hsub := RatQ.sub_le_sub (RatQ.le_refl ((1 : RatQ) / 2)) (RatQ.le_of_lt hr0)
    rw [RatQ.sub_zero] at hsub
    exact RatQ.lt_of_le_of_lt hsub (by decide)
  have hlo := (sinCReal_rat_mul_pi_ge_lower h1 h2).le
  have hpos := sinPiRatLower_pos h1 h2
  exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt hpos)) hlo

private theorem homN8_embedSqrt2_unit :
    homN8.fn (embedSqrt2ToCyc8 (0, 1)) = (sqrt2CReal, 0) := by
  let w := (crealOddHarmonicRingData 4 (by omega)).zeta
  have hw3 : rpow cComplexCRing w 3 = unitVec (CReal.ofRat ((3 : RatQ) / 4) * piCReal) := by
    dsimp only [w, crealOddHarmonicRingData]
    rw [unitVec_rpow, ← CReal.mul_assoc, ← CReal.ofRat_mul]
    apply congrArg (fun t => unitVec (CReal.ofRat t * piCReal))
    decide
  have h34 : CReal.ofRat ((3 : RatQ) / 4) * piCReal = piCReal - CReal.ofRat ((1 : RatQ) / 4) * piCReal := by
    have h1 : (1 : RatQ) - 1 / 4 = 3 / 4 := by decide
    rw [← h1, CReal.ofRat_sub, CReal.sub_mul]
    change (1 : CReal) * piCReal - _ = _
    rw [CReal.one_mul]
  have hval : homN8.fn (embedSqrt2ToCyc8 (0, 1)) =
      (CReal.ofRat 2 * cosCReal (CReal.ofRat ((1 : RatQ) / 4) * piCReal), 0) := by
    change zQuadEval w ⟨0, 1, 0, -1⟩ = _
    unfold zQuadEval
    simp only [ofInt_zero, ofInt_one, ofInt_neg, zero_mul, cComplexCRing.one_mul, neg_mul,
               cComplexCRing.zero_add]
    rw [hw3, h34]
    have hw1 : w = unitVec (CReal.ofRat ((1 : RatQ) / 4) * piCReal) := by
      dsimp only [w, crealOddHarmonicRingData]
      apply congrArg (fun t => unitVec (CReal.ofRat t * piCReal)); decide
    rw [hw1]
    apply Prod.ext
    · dsimp only [cComplexCRing, cComplexAdd, cComplexNeg, unitVec]
      rw [core_cosCReal_pi_sub, CReal.neg_neg]
      have h2 : CReal.ofRat 2 = (1 : CReal) + 1 := by
        change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
        rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
      rw [h2, CReal.add_mul, CReal.one_mul]
    · dsimp only [cComplexCRing, cComplexAdd, cComplexNeg, unitVec]
      rw [core_sinCReal_pi_sub, CReal.add_neg_cancel]
  have hsq_c : cComplexCRing.mul (homN8.fn (embedSqrt2ToCyc8 (0, 1))) (homN8.fn (embedSqrt2ToCyc8 (0, 1))) =
      ofInt cComplexCRing 2 := by
    rw [← homN8.map_mul]
    have hm := (embed_sqrt_ring_homs (0, 1) (0, 1)).1
    change homN8.fn (qzMul8 (embedSqrt2ToCyc8 (0, 1)) (embedSqrt2ToCyc8 (0, 1))) = _
    rw [← hm]
    change homN8.fn ⟨2, 0, 0, 0⟩ = _
    unfold homN8 zQuadEval
    simp only [ofInt_zero, zero_mul, cComplexCRing.zero_add, add_zero]
  rw [hval] at hsq_c ⊢
  have hsq_r : (CReal.ofRat 2 * cosCReal (CReal.ofRat ((1 : RatQ) / 4) * piCReal)) *
      (CReal.ofRat 2 * cosCReal (CReal.ofRat ((1 : RatQ) / 4) * piCReal)) =
      sqrt2CReal * sqrt2CReal := by
    have hf := congrArg Prod.fst hsq_c
    rw [cComplex_ofInt 2] at hf
    change _ * _ - 0 * 0 = CReal.ofRat (RatQ.ofInt 2) at hf
    rw [CReal.zero_mul, CReal.sub_zero] at hf
    rw [hf, sqrt2CReal_sq]; rfl
  have hnn : (0 : CReal) ≤ CReal.ofRat 2 * cosCReal (CReal.ofRat ((1 : RatQ) / 4) * piCReal) := by
    have h := creal_mul_le_mul_of_nonneg_left
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 2))
      (cosCReal_rat_mul_pi_nonneg (by decide : (0 : RatQ) < 1 / 4) (by decide : (1 : RatQ) / 4 < 1 / 2))
    rwa [CReal.mul_zero] at h
  have heq := creal_eq_of_sq_eq_of_nonneg hnn sqrt2CReal_nonneg hsq_r
  rw [heq]

theorem homN8_embedSqrt2 (a b : Int) :
    homN8.fn (embedSqrt2ToCyc8 (a, b)) =
      (CReal.ofRat (RatQ.ofInt a) + CReal.ofRat (RatQ.ofInt b) * sqrt2CReal, 0) := by
  have hsplit : embedSqrt2ToCyc8 (a, b) =
      zCyc8CRing.add (ofInt zCyc8CRing a) (zCyc8CRing.mul (ofInt zCyc8CRing b) (embedSqrt2ToCyc8 (0, 1))) := by
    have ha : ofInt zCyc8CRing a = ⟨a, 0, 0, 0⟩ := by
      cases a with
      | ofNat n => exact zCyc8CRing_ofNat n
      | negSucc n =>
        change qzNeg (ofNat zCyc8CRing (n + 1)) = _
        rw [zCyc8CRing_ofNat (n + 1)]
        apply ZQuad.ext <;> simp only [qzNeg] <;> omega
    have hb : ofInt zCyc8CRing b = ⟨b, 0, 0, 0⟩ := by
      cases b with
      | ofNat n => exact zCyc8CRing_ofNat n
      | negSucc n =>
        change qzNeg (ofNat zCyc8CRing (n + 1)) = _
        rw [zCyc8CRing_ofNat (n + 1)]
        apply ZQuad.ext <;> simp only [qzNeg] <;> omega
    rw [ha, hb]
    apply ZQuad.ext <;> simp only [embedSqrt2ToCyc8, zCyc8CRing, qzAdd, qzMul8] <;> omega
  rw [hsplit, homN8.map_add, homN8.map_mul, homN8.map_ofInt, homN8.map_ofInt, homN8_embedSqrt2_unit,
      cComplex_ofInt a, cComplex_ofInt b]
  apply Prod.ext
  · change CReal.ofRat (RatQ.ofInt a) + (CReal.ofRat (RatQ.ofInt b) * sqrt2CReal - 0 * 0) = _
    rw [CReal.zero_mul, CReal.sub_zero]
  · change 0 + (CReal.ofRat (RatQ.ofInt b) * 0 + 0 * sqrt2CReal) = 0
    rw [CReal.mul_zero, CReal.zero_mul, CReal.add_zero, CReal.add_zero]

private theorem homN12_embedSqrt3_unit :
    homN12.fn (embedSqrt3ToCyc12 (0, 1)) = (sqrt3CReal, 0) := by
  let w := (crealOddHarmonicRingData 6 (by omega)).zeta
  have hw3 : rpow cComplexCRing w 3 = (0, 1) := by
    dsimp only [w, crealOddHarmonicRingData]
    rw [unitVec_rpow, ← CReal.mul_assoc, ← CReal.ofRat_mul]
    have hhalf : CReal.ofRat (RatQ.ofNat 3 * (1 / RatQ.ofNat 6)) * piCReal = piHalf := by
      have hq : RatQ.ofNat 3 * (1 / RatQ.ofNat 6) = 1 / 2 := by decide
      rw [hq]
      unfold piCReal
      rw [CReal.mul_add, ← CReal.add_mul, ← CReal.ofRat_add]
      have : (1 : RatQ) / 2 + 1 / 2 = 1 := by decide
      rw [this]; exact CReal.one_mul piHalf
    rw [hhalf]
    exact Prod.ext cosCReal_piHalf sinCReal_piHalf
  -- From `w^3 = i`, we get `sin(pi/6) = 1/2` via `cos(pi/3) = 1/2` (already proved for `K=6`!)
  have hcos_pi3 : cosCReal (CReal.ofRat ((1 : RatQ) / 3) * piCReal) = CReal.ofRat ((1 : RatQ) / 2) := by
    let D6 := crealOddHarmonicRingData 6 (by omega)
    let xiInv := unitVec (-(CReal.ofRat (2 / RatQ.ofNat 6) * piCReal))
    have hinv : cComplexCRing.mul D6.xi xiInv = cComplexCRing.one := unitVec_mul_neg _
    have hpow6 : rpow cComplexCRing D6.xi 6 = cComplexCRing.one := by
      rw [D6.hxi, mul_rpow, D6.hzetaM, neg_mul, mul_neg, cComplexCRing.one_mul, neg_neg]
    have h6 := (unit_sum_int_of_order_1_2_3_4_6 cComplexCRing 6 D6.xi xiInv hinv hpow6 D6.hxi_cancel).2.2.2.2 rfl
    have hsum : cComplexCRing.add D6.xi xiInv =
        (CReal.ofRat 2 * cosCReal (CReal.ofRat (2 / RatQ.ofNat 6) * piCReal), 0) := unitVec_add_neg _
    rw [hsum, cComplex_ofInt 1] at h6
    have hf := congrArg Prod.fst h6
    have harg : (2 : RatQ) / RatQ.ofNat 6 = 1 / 3 := by decide
    rw [harg] at hf
    have hm := congrArg (fun t => CReal.ofRat ((1 : RatQ) / 2) * t) hf
    rw [← CReal.mul_assoc, ← CReal.ofRat_mul] at hm
    have h1 : ((1 : RatQ) / 2) * 2 = 1 := by decide
    rw [h1] at hm
    change (1 : CReal) * cosCReal _ = CReal.ofRat ((1 : RatQ) / 2) * 1 at hm
    rw [CReal.one_mul, CReal.mul_one] at hm
    exact hm
  have hsin_pi6 : sinCReal (CReal.ofRat ((1 : RatQ) / 6) * piCReal) = CReal.ofRat ((1 : RatQ) / 2) := by
    have hdbl : CReal.ofRat ((1 : RatQ) / 3) * piCReal =
        CReal.ofRat ((1 : RatQ) / 6) * piCReal + CReal.ofRat ((1 : RatQ) / 6) * piCReal := by
      rw [← CReal.add_mul, ← CReal.ofRat_add]
      apply congrArg (fun t => CReal.ofRat t * piCReal); decide
    have hcos_dbl : cosCReal (CReal.ofRat ((1 : RatQ) / 3) * piCReal) =
        1 - CReal.ofRat 2 * (sinCReal (CReal.ofRat ((1 : RatQ) / 6) * piCReal) *
          sinCReal (CReal.ofRat ((1 : RatQ) / 6) * piCReal)) := by
      rw [hdbl, cosCReal_double]
      let α := CReal.ofRat ((1 : RatQ) / 6) * piCReal
      have hpyth := cosCReal_sq_add_sinCReal_sq α
      have hc2 : cosCReal α * cosCReal α = 1 - sinCReal α * sinCReal α := by
        have h := congrArg (fun t => t - sinCReal α * sinCReal α) hpyth
        rwa [CReal.add_sub_cancel] at h
      have h2 : (2 : CReal) = CReal.ofRat 2 := rfl
      rw [CReal.mul_assoc]
      change 2 * (cosCReal α * cosCReal α) - 1 = 1 - CReal.ofRat 2 * (sinCReal α * sinCReal α)
      rw [hc2, h2, CReal.mul_sub, CReal.mul_one]
      have h2sub1 : CReal.ofRat 2 - 1 = (1 : CReal) := by
        change CReal.ofRat 2 - CReal.ofRat 1 = CReal.ofRat 1
        rw [← CReal.ofRat_sub]; exact congrArg CReal.ofRat (by decide)
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.add_assoc, CReal.add_comm _ (-(1 : CReal)),
          ← CReal.add_assoc, ← CReal.sub_eq_add_neg (CReal.ofRat 2) 1, h2sub1, ← CReal.sub_eq_add_neg]
    rw [hcos_pi3] at hcos_dbl
    have hsq : sinCReal (CReal.ofRat ((1 : RatQ) / 6) * piCReal) *
        sinCReal (CReal.ofRat ((1 : RatQ) / 6) * piCReal) =
        CReal.ofRat ((1 : RatQ) / 2) * CReal.ofRat ((1 : RatQ) / 2) := by
      have h1 := congrArg (fun t => 1 - t) hcos_dbl
      have hsub1 : (1 : CReal) - (1 - CReal.ofRat 2 * (sinCReal (CReal.ofRat ((1 : RatQ) / 6) * piCReal) *
          sinCReal (CReal.ofRat ((1 : RatQ) / 6) * piCReal))) =
          CReal.ofRat 2 * (sinCReal (CReal.ofRat ((1 : RatQ) / 6) * piCReal) *
            sinCReal (CReal.ofRat ((1 : RatQ) / 6) * piCReal)) := by
        rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
            ← CReal.add_assoc, CReal.add_neg_cancel, CReal.zero_add]
      rw [hsub1] at h1
      have h2 := congrArg (fun t => CReal.ofRat ((1 : RatQ) / 2) * t) h1.symm
      rw [← CReal.mul_assoc, ← CReal.ofRat_mul] at h2
      have hq1 : ((1 : RatQ) / 2) * 2 = 1 := by decide
      rw [hq1] at h2
      change (1 : CReal) * _ = CReal.ofRat ((1 : RatQ) / 2) * (CReal.ofRat 1 - CReal.ofRat ((1 : RatQ) / 2)) at h2
      rw [CReal.one_mul, ← CReal.ofRat_sub] at h2
      rw [h2]; apply congrArg (fun t => CReal.ofRat ((1 : RatQ) / 2) * CReal.ofRat t); decide
    have hsnn : (0 : CReal) ≤ sinCReal (CReal.ofRat ((1 : RatQ) / 6) * piCReal) :=
      CReal.le_trans (CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt (sinPiRatLower_pos (by decide) (by decide))))
        (sinCReal_rat_mul_pi_ge_lower (by decide : (0 : RatQ) < 1 / 6) (by decide : (1 : RatQ) / 6 < 1)).le
    exact creal_eq_of_sq_eq_of_nonneg hsnn (CReal.ofRat_le_ofRat.mpr (by decide)) hsq
  have hval : homN12.fn (embedSqrt3ToCyc12 (0, 1)) =
      (CReal.ofRat 2 * cosCReal (CReal.ofRat ((1 : RatQ) / 6) * piCReal), 0) := by
    change zQuadEval w ⟨0, 2, 0, -1⟩ = _
    unfold zQuadEval
    simp only [ofInt_zero, ofInt_neg, ofInt_one, zero_mul, neg_mul, cComplexCRing.one_mul,
               cComplexCRing.zero_add]
    rw [hw3]
    have hw1 : w = unitVec (CReal.ofRat ((1 : RatQ) / 6) * piCReal) := by
      dsimp only [w, crealOddHarmonicRingData]
      apply congrArg (fun t => unitVec (CReal.ofRat t * piCReal)); decide
    rw [hw1, cComplex_ofInt 2]
    apply Prod.ext
    · dsimp only [cComplexCRing, cComplexAdd, cComplexMul, cComplexNeg, unitVec]
      rw [CReal.zero_mul, CReal.sub_zero, CReal.neg_zero, CReal.add_zero]; rfl
    · dsimp only [cComplexCRing, cComplexAdd, cComplexMul, cComplexNeg, unitVec]
      rw [CReal.zero_mul, CReal.add_zero, hsin_pi6, ← CReal.ofRat_mul]
      have h2h : RatQ.ofInt 2 * ((1 : RatQ) / 2) = 1 := by decide
      rw [h2h]; exact CReal.add_neg_cancel 1
  have hsq_c : cComplexCRing.mul (homN12.fn (embedSqrt3ToCyc12 (0, 1))) (homN12.fn (embedSqrt3ToCyc12 (0, 1))) =
      ofInt cComplexCRing 3 := by
    rw [← homN12.map_mul]
    have hm := (embed_sqrt_ring_homs (0, 1) (0, 1)).2.1
    change homN12.fn (qzMul12 (embedSqrt3ToCyc12 (0, 1)) (embedSqrt3ToCyc12 (0, 1))) = _
    rw [← hm]
    change homN12.fn ⟨3, 0, 0, 0⟩ = _
    unfold homN12 zQuadEval
    simp only [ofInt_zero, zero_mul, cComplexCRing.zero_add, add_zero]
  rw [hval] at hsq_c ⊢
  have hsq_r : (CReal.ofRat 2 * cosCReal (CReal.ofRat ((1 : RatQ) / 6) * piCReal)) *
      (CReal.ofRat 2 * cosCReal (CReal.ofRat ((1 : RatQ) / 6) * piCReal)) =
      sqrt3CReal * sqrt3CReal := by
    have hf := congrArg Prod.fst hsq_c
    rw [cComplex_ofInt 3] at hf
    change _ * _ - 0 * 0 = CReal.ofRat (RatQ.ofInt 3) at hf
    rw [CReal.zero_mul, CReal.sub_zero] at hf
    rw [hf, sqrt3CReal_sq]; rfl
  have hnn : (0 : CReal) ≤ CReal.ofRat 2 * cosCReal (CReal.ofRat ((1 : RatQ) / 6) * piCReal) := by
    have h := creal_mul_le_mul_of_nonneg_left
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 2))
      (cosCReal_rat_mul_pi_nonneg (by decide : (0 : RatQ) < 1 / 6) (by decide : (1 : RatQ) / 6 < 1 / 2))
    rwa [CReal.mul_zero] at h
  rw [creal_eq_of_sq_eq_of_nonneg hnn sqrt3CReal_nonneg hsq_r]

theorem homN12_embedSqrt3 (a b : Int) :
    homN12.fn (embedSqrt3ToCyc12 (a, b)) =
      (CReal.ofRat (RatQ.ofInt a) + CReal.ofRat (RatQ.ofInt b) * sqrt3CReal, 0) := by
  have hsplit : embedSqrt3ToCyc12 (a, b) =
      zCyc12CRing.add (ofInt zCyc12CRing a) (zCyc12CRing.mul (ofInt zCyc12CRing b) (embedSqrt3ToCyc12 (0, 1))) := by
    have ha : ofInt zCyc12CRing a = ⟨a, 0, 0, 0⟩ := by
      cases a with
      | ofNat n => exact zCyc12CRing_ofNat n
      | negSucc n =>
        change qzNeg (ofNat zCyc12CRing (n + 1)) = _
        rw [zCyc12CRing_ofNat (n + 1)]
        apply ZQuad.ext <;> simp only [qzNeg] <;> omega
    have hb : ofInt zCyc12CRing b = ⟨b, 0, 0, 0⟩ := by
      cases b with
      | ofNat n => exact zCyc12CRing_ofNat n
      | negSucc n =>
        change qzNeg (ofNat zCyc12CRing (n + 1)) = _
        rw [zCyc12CRing_ofNat (n + 1)]
        apply ZQuad.ext <;> simp only [qzNeg] <;> omega
    rw [ha, hb]
    apply ZQuad.ext <;> simp only [embedSqrt3ToCyc12, zCyc12CRing, qzAdd, qzMul12] <;> omega
  rw [hsplit, homN12.map_add, homN12.map_mul, homN12.map_ofInt, homN12.map_ofInt, homN12_embedSqrt3_unit,
      cComplex_ofInt a, cComplex_ofInt b]
  apply Prod.ext
  · change CReal.ofRat (RatQ.ofInt a) + (CReal.ofRat (RatQ.ofInt b) * sqrt3CReal - 0 * 0) = _
    rw [CReal.zero_mul, CReal.sub_zero]
  · change 0 + (CReal.ofRat (RatQ.ofInt b) * 0 + 0 * sqrt3CReal) = 0
    rw [CReal.mul_zero, CReal.zero_mul, CReal.add_zero, CReal.add_zero]

private theorem homN10_embedSqrt5_unit :
    homN10.fn (embedSqrt5ToCyc10 (0, 1)) = (sqrt5CReal, 0) := by
  let w := (crealOddHarmonicRingData 5 (by omega)).zeta
  have hw2 : rpow cComplexCRing w 2 = unitVec (CReal.ofRat ((2 : RatQ) / 5) * piCReal) := by
    dsimp only [w, crealOddHarmonicRingData]
    rw [unitVec_rpow, ← CReal.mul_assoc, ← CReal.ofRat_mul]
    apply congrArg (fun t => unitVec (CReal.ofRat t * piCReal)); decide
  have hw3 : rpow cComplexCRing w 3 = unitVec (piCReal - CReal.ofRat ((2 : RatQ) / 5) * piCReal) := by
    dsimp only [w, crealOddHarmonicRingData]
    rw [unitVec_rpow, ← CReal.mul_assoc, ← CReal.ofRat_mul]
    apply congrArg unitVec
    have hq : RatQ.ofNat 3 * (1 / RatQ.ofNat 5) = 1 - (2 : RatQ) / 5 := by decide
    rw [hq, CReal.ofRat_sub, CReal.sub_mul]
    change (1 : CReal) * piCReal - _ = _
    rw [CReal.one_mul]
  have hval : homN10.fn (embedSqrt5ToCyc10 (0, 1)) =
      (1 + CReal.ofRat 4 * cosCReal (CReal.ofRat ((2 : RatQ) / 5) * piCReal), 0) := by
    change zQuadEval w ⟨1, 0, 2, -2⟩ = _
    unfold zQuadEval
    simp only [ofInt_zero, ofInt_one, zero_mul, add_zero]
    rw [hw2, hw3, cComplex_ofInt 2, cComplex_ofInt (-2)]
    apply Prod.ext
    · dsimp only [cComplexCRing, cComplexAdd, cComplexMul, unitVec]
      rw [CReal.zero_mul, CReal.zero_mul, CReal.sub_zero, CReal.sub_zero,
          core_cosCReal_pi_sub, CReal.mul_neg]
      have hn : CReal.ofRat (RatQ.ofInt (-2)) = -(CReal.ofRat 2) := by
        rw [← CReal.ofRat_neg]; exact congrArg CReal.ofRat (by decide)
      have h22 : CReal.ofRat (RatQ.ofInt 2) = CReal.ofRat 2 := congrArg CReal.ofRat (by decide)
      rw [hn, h22, CReal.neg_mul, CReal.neg_neg, ← CReal.add_mul, ← CReal.ofRat_add]
      have h4 : (2 : RatQ) + 2 = 4 := by decide
      rw [h4]
    · dsimp only [cComplexCRing, cComplexAdd, cComplexMul, unitVec]
      rw [CReal.zero_mul, CReal.zero_mul, CReal.add_zero, CReal.add_zero, CReal.zero_add,
          core_sinCReal_pi_sub, ← CReal.add_mul, ← CReal.ofRat_add]
      have h0 : RatQ.ofInt 2 + RatQ.ofInt (-2) = 0 := by decide
      rw [h0]; exact CReal.zero_mul _
  have hsq_c : cComplexCRing.mul (homN10.fn (embedSqrt5ToCyc10 (0, 1))) (homN10.fn (embedSqrt5ToCyc10 (0, 1))) =
      ofInt cComplexCRing 5 := by
    rw [← homN10.map_mul]
    have hm := (embed_sqrt_ring_homs (0, 1) (0, 1)).2.2
    change homN10.fn (qzMul10 (embedSqrt5ToCyc10 (0, 1)) (embedSqrt5ToCyc10 (0, 1))) = _
    rw [← hm]
    change homN10.fn ⟨5, 0, 0, 0⟩ = _
    unfold homN10 zQuadEval
    simp only [ofInt_zero, zero_mul, cComplexCRing.zero_add, add_zero]
  rw [hval] at hsq_c ⊢
  have hsq_r : (1 + CReal.ofRat 4 * cosCReal (CReal.ofRat ((2 : RatQ) / 5) * piCReal)) *
      (1 + CReal.ofRat 4 * cosCReal (CReal.ofRat ((2 : RatQ) / 5) * piCReal)) =
      sqrt5CReal * sqrt5CReal := by
    have hf := congrArg Prod.fst hsq_c
    rw [cComplex_ofInt 5] at hf
    change _ * _ - 0 * 0 = CReal.ofRat (RatQ.ofInt 5) at hf
    rw [CReal.zero_mul, CReal.sub_zero] at hf
    rw [hf, sqrt5CReal_sq]; rfl
  have hnn : (0 : CReal) ≤ 1 + CReal.ofRat 4 * cosCReal (CReal.ofRat ((2 : RatQ) / 5) * piCReal) := by
    have h4c : (0 : CReal) ≤ CReal.ofRat 4 * cosCReal (CReal.ofRat ((2 : RatQ) / 5) * piCReal) := by
      have h := creal_mul_le_mul_of_nonneg_left
        (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 4))
        (cosCReal_rat_mul_pi_nonneg (by decide : (0 : RatQ) < 2 / 5) (by decide : (2 : RatQ) / 5 < 1 / 2))
      rwa [CReal.mul_zero] at h
    have h01 : (0 : CReal) ≤ 1 := CReal.ofRat_le_ofRat.mpr (by decide)
    have hsum := creal_add_le_add h01 h4c
    rwa [CReal.zero_add] at hsum
  rw [creal_eq_of_sq_eq_of_nonneg hnn sqrt5CReal_nonneg hsq_r]

theorem homN10_embedSqrt5 (a b : Int) :
    homN10.fn (embedSqrt5ToCyc10 (a, b)) =
      (CReal.ofRat (RatQ.ofInt a) + CReal.ofRat (RatQ.ofInt b) * sqrt5CReal, 0) := by
  have hsplit : embedSqrt5ToCyc10 (a, b) =
      zCyc10CRing.add (ofInt zCyc10CRing a) (zCyc10CRing.mul (ofInt zCyc10CRing b) (embedSqrt5ToCyc10 (0, 1))) := by
    have ha : ofInt zCyc10CRing a = ⟨a, 0, 0, 0⟩ := by
      cases a with
      | ofNat n => exact zCyc10CRing_ofNat n
      | negSucc n =>
        change qzNeg (ofNat zCyc10CRing (n + 1)) = _
        rw [zCyc10CRing_ofNat (n + 1)]
        apply ZQuad.ext <;> simp only [qzNeg] <;> omega
    have hb : ofInt zCyc10CRing b = ⟨b, 0, 0, 0⟩ := by
      cases b with
      | ofNat n => exact zCyc10CRing_ofNat n
      | negSucc n =>
        change qzNeg (ofNat zCyc10CRing (n + 1)) = _
        rw [zCyc10CRing_ofNat (n + 1)]
        apply ZQuad.ext <;> simp only [qzNeg] <;> omega
    rw [ha, hb]
    apply ZQuad.ext <;> simp only [embedSqrt5ToCyc10, zCyc10CRing, qzAdd, qzMul10] <;> omega
  rw [hsplit, homN10.map_add, homN10.map_mul, homN10.map_ofInt, homN10.map_ofInt, homN10_embedSqrt5_unit,
      cComplex_ofInt a, cComplex_ofInt b]
  apply Prod.ext
  · change CReal.ofRat (RatQ.ofInt a) + (CReal.ofRat (RatQ.ofInt b) * sqrt5CReal - 0 * 0) = _
    rw [CReal.zero_mul, CReal.sub_zero]
  · change 0 + (CReal.ofRat (RatQ.ofInt b) * 0 + 0 * sqrt5CReal) = 0
    rw [CReal.mul_zero, CReal.zero_mul, CReal.add_zero, CReal.add_zero]

/-! #### Complete 1-to-1 Unconditional `CReal` Upgrade of `SchurSteklov.ConcreteRings` (10 Theorems) -/

/-- Upgrade 11 (`concrete_sum_rule_instances`):
    Exact analytic `CReal` cosecant sum rules `sum_{j=0}^{M-1} csc^2(pi*(2j+1)/(2M)) = M^2`
    for all six concrete even-`N` cases `N in {2, 4, 6, 8, 10, 12}` (`M in {1, 2, 3, 4, 5, 6}`). -/
theorem creal_concrete_sum_rule_instances :
    (crealSum 1 (oddCouplingCReal 1 (by omega)) = 1) ∧
    (crealSum 2 (oddCouplingCReal 2 (by omega)) = 4) ∧
    (crealSum 3 (oddCouplingCReal 3 (by omega)) = 9) ∧
    (crealSum 4 (oddCouplingCReal 4 (by omega)) = 16) ∧
    (crealSum 5 (oddCouplingCReal 5 (by omega)) = 25) ∧
    (crealSum 6 (oddCouplingCReal 6 (by omega)) = 36) := by
  have hsrc := concrete_sum_rule_instances
  have ht2 := creal_odd_ring_hom_transfer (by omega) ringDataN2 homN2 homN2_zeta
  have ht4 := creal_odd_ring_hom_transfer (by omega) ringDataN4 homN4 homN4_zeta
  have ht6 := creal_odd_ring_hom_transfer (by omega) ringDataN6 homN6 homN6_zeta
  have ht8 := creal_odd_ring_hom_transfer (by omega) ringDataN8 homN8 homN8_zeta
  have ht10 := creal_odd_ring_hom_transfer (by omega) ringDataN10 homN10 homN10_zeta
  have ht12 := creal_odd_ring_hom_transfer (by omega) ringDataN12 homN12 homN12_zeta
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change crealSum 1 (fun k => ((crealOddHarmonicRingData 1 (by omega)).c k).1) = 1
    rw [crealSum_eq_rsum_fst, ← ht2.2.2.1, hsrc.1, homN2.map_ofNat, cComplex_ofNat]; rfl
  · change crealSum 2 (fun k => ((crealOddHarmonicRingData 2 (by omega)).c k).1) = 4
    rw [crealSum_eq_rsum_fst, ← ht4.2.2.1, hsrc.2.1, homN4.map_ofNat, cComplex_ofNat]; rfl
  · change crealSum 3 (fun k => ((crealOddHarmonicRingData 3 (by omega)).c k).1) = 9
    rw [crealSum_eq_rsum_fst, ← ht6.2.2.1, hsrc.2.2.2.1, homN6.map_ofNat, cComplex_ofNat]; rfl
  · change crealSum 4 (fun k => ((crealOddHarmonicRingData 4 (by omega)).c k).1) = 16
    rw [crealSum_eq_rsum_fst, ← ht8.2.2.1, hsrc.2.2.2.2.1, homN8.map_ofNat, cComplex_ofNat]; rfl
  · change crealSum 5 (fun k => ((crealOddHarmonicRingData 5 (by omega)).c k).1) = 25
    rw [crealSum_eq_rsum_fst, ← ht10.2.2.1, hsrc.2.2.2.2.2.2, homN10.map_ofNat, cComplex_ofNat]; rfl
  · change crealSum 6 (fun k => ((crealOddHarmonicRingData 6 (by omega)).c k).1) = 36
    rw [crealSum_eq_rsum_fst, ← ht12.2.2.1, hsrc.2.2.2.2.2.1, homN12.map_ofNat, cComplex_ofNat]; rfl

/-- Upgrade 12 (`ring_n2_exact`):
    Exact analytic `N = 2` (`M = 1`) couplings and cleared Schur entry `clearedSchurMatCReal 1 _ 0 0 = 3`. -/
theorem creal_ring_n2_exact :
    (oddCouplingCReal 1 (by omega) 0 = 1) ∧
    (crealSum 1 (oddCouplingCReal 1 (by omega)) = 1) ∧
    (clearedSchurMatCReal 1 (by omega) 0 0 = 3) ∧
    (∀ i j, i < 1 → j < 1 → IsRationalCReal (clearedSchurMatCReal 1 (by omega) i j)) := by
  have ht := creal_odd_ring_hom_transfer (by omega) ringDataN2 homN2 homN2_zeta
  have hsrc := ring_n2_exact
  refine ⟨?_, creal_concrete_sum_rule_instances.1, ?_,
          (creal_schur_matrix_rational_iff_1_2_3_4_6 1 (by omega)).mpr (Or.inl rfl)⟩
  · have h := congrArg Prod.fst (ht.1 0 (by omega))
    rw [hsrc.1] at h
    exact h.symm.trans (congrArg Prod.fst (cComplex_ofInt 1))
  · have h := congrArg Prod.fst (ht.2.2.2 0 0 (by omega) (by omega))
    rw [hsrc.2.2.2] at h
    exact h.symm.trans (congrArg Prod.fst (cComplex_ofInt 3))

/-- Upgrade 13 (`ring_n4_exact`):
    Exact analytic `N = 4` (`M = 2`) couplings `c = [2, 2]` and cleared Schur row `[28, -8]`. -/
theorem creal_ring_n4_exact :
    (oddCouplingCReal 2 (by omega) 0 = 2 ∧ oddCouplingCReal 2 (by omega) 1 = 2) ∧
    (crealSum 2 (oddCouplingCReal 2 (by omega)) = 4) ∧
    (clearedSchurMatCReal 2 (by omega) 0 0 = 28) ∧
    (clearedSchurMatCReal 2 (by omega) 0 1 = CReal.ofRat (-8)) ∧
    (∀ i j, i < 2 → j < 2 → IsRationalCReal (clearedSchurMatCReal 2 (by omega) i j)) := by
  have ht := creal_odd_ring_hom_transfer (by omega) ringDataN4 homN4 homN4_zeta
  have hsrc := ring_n4_exact
  refine ⟨⟨?_, ?_⟩, creal_concrete_sum_rule_instances.2.1, ?_, ?_,
          (creal_schur_matrix_rational_iff_1_2_3_4_6 2 (by omega)).mpr (Or.inr (Or.inl rfl))⟩
  · have h := congrArg Prod.fst (ht.1 0 (by omega)); rw [hsrc.1.1] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.1 1 (by omega)); rw [hsrc.1.2] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 0 (by omega) (by omega)); rw [hsrc.2.2.2.1] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 1 (by omega) (by omega)); rw [hsrc.2.2.2.2.1] at h; exact h.symm

/-- Upgrade 14 (`ring_n6_exact`):
    Exact analytic `N = 6` (`M = 3`) couplings `c = [4, 1, 4]` and cleared Schur row `[111, -24, -24]`. -/
theorem creal_ring_n6_exact :
    (oddCouplingCReal 3 (by omega) 0 = 4 ∧ oddCouplingCReal 3 (by omega) 1 = 1 ∧
     oddCouplingCReal 3 (by omega) 2 = 4) ∧
    (crealSum 3 (oddCouplingCReal 3 (by omega)) = 9) ∧
    (clearedSchurMatCReal 3 (by omega) 0 0 = 111) ∧
    (clearedSchurMatCReal 3 (by omega) 0 1 = CReal.ofRat (-24)) ∧
    (clearedSchurMatCReal 3 (by omega) 0 2 = CReal.ofRat (-24)) ∧
    (∀ i j, i < 3 → j < 3 → IsRationalCReal (clearedSchurMatCReal 3 (by omega) i j)) := by
  have ht := creal_odd_ring_hom_transfer (by omega) ringDataN6 homN6 homN6_zeta
  have hsrc := ring_n6_exact
  have hhom_int : ∀ k : Int, (homN6.fn (k, 0)).1 = CReal.ofRat (RatQ.ofInt k) := by
    intro k
    change (cComplexCRing.add (ofInt cComplexCRing k) (cComplexCRing.mul (ofInt cComplexCRing 0) _)).1 = _
    rw [ofInt_zero, zero_mul, add_zero, cComplex_ofInt k]
  refine ⟨⟨?_, ?_, ?_⟩, creal_concrete_sum_rule_instances.2.2.1, ?_, ?_, ?_,
          (creal_schur_matrix_rational_iff_1_2_3_4_6 3 (by omega)).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  · have h := congrArg Prod.fst (ht.1 0 (by omega)); rw [hsrc.1.1, hhom_int 4] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.1 1 (by omega)); rw [hsrc.1.2.1, hhom_int 1] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.1 2 (by omega)); rw [hsrc.1.2.2, hhom_int 4] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 0 (by omega) (by omega)); rw [hsrc.2.2.2.1, hhom_int 111] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 1 (by omega) (by omega)); rw [hsrc.2.2.2.2.1, hhom_int (-24)] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 2 (by omega) (by omega)); rw [hsrc.2.2.2.2.2.1, hhom_int (-24)] at h; exact h.symm

/-- Upgrade 15 (`ring_n8_galois_descent`):
    Exact analytic `N = 8` (`M = 4`) couplings `4 ± 2*sqrt2CReal`, cleared Schur row
    `[304, -64, -32, -64]`, and strict `CReal` Galois descent! -/
theorem creal_ring_n8_galois_descent :
    (oddCouplingCReal 4 (by omega) 0 = 4 + 2 * sqrt2CReal ∧
     oddCouplingCReal 4 (by omega) 1 = 4 - 2 * sqrt2CReal ∧
     oddCouplingCReal 4 (by omega) 2 = 4 - 2 * sqrt2CReal ∧
     oddCouplingCReal 4 (by omega) 3 = 4 + 2 * sqrt2CReal) ∧
    (crealSum 4 (oddCouplingCReal 4 (by omega)) = 16) ∧
    (clearedSchurMatCReal 4 (by omega) 0 0 = 304) ∧
    (clearedSchurMatCReal 4 (by omega) 0 1 = CReal.ofRat (-64)) ∧
    (clearedSchurMatCReal 4 (by omega) 0 2 = CReal.ofRat (-32)) ∧
    (clearedSchurMatCReal 4 (by omega) 0 3 = CReal.ofRat (-64)) ∧
    ((∀ i j, i < 4 → j < 4 → IsRationalCReal (clearedSchurMatCReal 4 (by omega) i j)) ∧
     ¬ (∀ j, j < 4 → IsRationalCReal (oddCouplingCReal 4 (by omega) j))) := by
  have ht := creal_odd_ring_hom_transfer (by omega) ringDataN8 homN8 homN8_zeta
  have hsrc := ring_n8_galois_descent
  have hneg2 : CReal.ofRat (RatQ.ofInt 4) + CReal.ofRat (RatQ.ofInt (-2)) * sqrt2CReal = 4 - 2 * sqrt2CReal := by
    have hq : RatQ.ofInt (-2) = -(2 : RatQ) := by decide
    rw [hq, CReal.ofRat_neg, CReal.neg_mul, ← CReal.sub_eq_add_neg]; rfl
  have hhom_int : ∀ k : Int, (homN8.fn ⟨k, 0, 0, 0⟩).1 = CReal.ofRat (RatQ.ofInt k) := by
    intro k
    have h := congrArg Prod.fst (homN8_embedSqrt2 k 0)
    change (homN8.fn ⟨k, 0, 0, 0⟩).1 = CReal.ofRat (RatQ.ofInt k) + (0 : CReal) * sqrt2CReal at h
    rw [CReal.zero_mul, CReal.add_zero] at h
    exact h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, creal_concrete_sum_rule_instances.2.2.2.1, ?_, ?_, ?_, ?_,
          (creal_strict_schur_galois_descent_iff_8_or_12 4 (by omega)).mpr (Or.inl rfl)⟩
  · have h := congrArg Prod.fst (ht.1 0 (by omega)); rw [hsrc.1.1, homN8_embedSqrt2] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.1 1 (by omega)); rw [hsrc.1.2.1, homN8_embedSqrt2, hneg2] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.1 2 (by omega)); rw [hsrc.1.2.2.1, homN8_embedSqrt2, hneg2] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.1 3 (by omega)); rw [hsrc.1.2.2.2, homN8_embedSqrt2] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 0 (by omega) (by omega)); rw [hsrc.2.2.2.1, hhom_int 304] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 1 (by omega) (by omega)); rw [hsrc.2.2.2.2.1, hhom_int (-64)] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 2 (by omega) (by omega)); rw [hsrc.2.2.2.2.2.1, hhom_int (-32)] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 3 (by omega) (by omega)); rw [hsrc.2.2.2.2.2.2.1, hhom_int (-64)] at h; exact h.symm

/-- Analytic `CReal` odd-spectrum eigenvalue `6 * lambda_m(A_12)` on the constructive unit circle. -/
def sixLamA12CReal (m : Nat) : CReal :=
  (rsub cComplexCRing (ofNat cComplexCRing 42)
    (rsum cComplexCRing 6 (fun j =>
      cComplexCRing.mul ((crealOddHarmonicRingData 6 (by omega)).c j)
                        (rpow cComplexCRing ((crealOddHarmonicRingData 6 (by omega)).rinv j) m)))).1

/-- Upgrade 16 (`ring_n12_A12_odd_spectrum`):
    Exact analytic `CReal` odd-integer spectrum `{1,3,5,7,9,11,13}` (cleared by `M=6`) of `A_12`. -/
theorem creal_ring_n12_A12_odd_spectrum :
    (sixLamA12CReal 0 = 6) ∧ (sixLamA12CReal 1 = 18) ∧ (sixLamA12CReal 2 = 30) ∧
    (sixLamA12CReal 3 = 42) ∧ (sixLamA12CReal 4 = 54) ∧ (sixLamA12CReal 5 = 66) ∧
    (sixLamA12CReal 6 = 78) ∧ (sixLamA12CReal 7 = 66) ∧ (sixLamA12CReal 8 = 54) ∧
    (sixLamA12CReal 9 = 42) ∧ (sixLamA12CReal 10 = 30) ∧ (sixLamA12CReal 11 = 18) := by
  have ht := creal_odd_ring_hom_transfer (by omega) ringDataN12 homN12 homN12_zeta
  have hbridge : ∀ m : Nat, (homN12.fn (sixLamA12Cyc m)).1 = sixLamA12CReal m := by
    intro m
    unfold sixLamA12Cyc sixLamA12CReal
    rw [homN12.map_rsub, homN12.map_ofNat, homN12.map_rsum]
    have hsum : rsum cComplexCRing 6 (fun j => homN12.fn (zCyc12CRing.mul (ringDataN12.c j)
        (rpow zCyc12CRing (ringDataN12.rinv j) m))) =
        rsum cComplexCRing 6 (fun j => cComplexCRing.mul ((crealOddHarmonicRingData 6 (by omega)).c j)
          (rpow cComplexCRing ((crealOddHarmonicRingData 6 (by omega)).rinv j) m)) := by
      apply rsum_congr
      intro j hj
      rw [homN12.map_mul, homN12.map_rpow, ht.1 j hj, ht.2.1 j hj]
    rw [hsum]
  have hhom_int : ∀ k : Int, (homN12.fn ⟨k, 0, 0, 0⟩).1 = CReal.ofRat (RatQ.ofInt k) := by
    intro k
    have h := congrArg Prod.fst (homN12_embedSqrt3 k 0)
    change (homN12.fn ⟨k, 0, 0, 0⟩).1 = CReal.ofRat (RatQ.ofInt k) + (0 : CReal) * sqrt3CReal at h
    rw [CReal.zero_mul, CReal.add_zero] at h
    exact h
  have hsrc := ring_n12_A12_odd_spectrum
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hbridge 0, hsrc.1, hhom_int 6]; rfl
  · rw [← hbridge 1, hsrc.2.1, hhom_int 18]; rfl
  · rw [← hbridge 2, hsrc.2.2.1, hhom_int 30]; rfl
  · rw [← hbridge 3, hsrc.2.2.2.1, hhom_int 42]; rfl
  · rw [← hbridge 4, hsrc.2.2.2.2.1, hhom_int 54]; rfl
  · rw [← hbridge 5, hsrc.2.2.2.2.2.1, hhom_int 66]; rfl
  · rw [← hbridge 6, hsrc.2.2.2.2.2.2.1, hhom_int 78]; rfl
  · rw [← hbridge 7, hsrc.2.2.2.2.2.2.2.1, hhom_int 66]; rfl
  · rw [← hbridge 8, hsrc.2.2.2.2.2.2.2.2.1, hhom_int 54]; rfl
  · rw [← hbridge 9, hsrc.2.2.2.2.2.2.2.2.2.1, hhom_int 42]; rfl
  · rw [← hbridge 10, hsrc.2.2.2.2.2.2.2.2.2.2.1, hhom_int 30]; rfl
  · rw [← hbridge 11, hsrc.2.2.2.2.2.2.2.2.2.2.2, hhom_int 18]; rfl

/-- Upgrade 17 (`ring_n12_galois_descent`):
    Exact analytic `N = 12` (`M = 6`) maximal Galois descent on `CReal`:
    analytic couplings `8 ± 4*sqrt3CReal, 2`, exact rational cleared Schur row
    `[1308, -288, -96, -72, -96, -288] = 12 * [109, -24, -8, -6, -8, -24]`,
    and strict `CReal` Galois descent! -/
theorem creal_ring_n12_galois_descent :
    (oddCouplingCReal 6 (by omega) 0 = 8 + 4 * sqrt3CReal ∧
     oddCouplingCReal 6 (by omega) 1 = 2 ∧
     oddCouplingCReal 6 (by omega) 2 = 8 - 4 * sqrt3CReal ∧
     oddCouplingCReal 6 (by omega) 3 = 8 - 4 * sqrt3CReal ∧
     oddCouplingCReal 6 (by omega) 4 = 2 ∧
     oddCouplingCReal 6 (by omega) 5 = 8 + 4 * sqrt3CReal) ∧
    (crealSum 6 (oddCouplingCReal 6 (by omega)) = 36) ∧
    (clearedSchurMatCReal 6 (by omega) 0 0 = 1308) ∧
    (clearedSchurMatCReal 6 (by omega) 0 1 = CReal.ofRat (-288)) ∧
    (clearedSchurMatCReal 6 (by omega) 0 2 = CReal.ofRat (-96)) ∧
    (clearedSchurMatCReal 6 (by omega) 0 3 = CReal.ofRat (-72)) ∧
    (clearedSchurMatCReal 6 (by omega) 0 4 = CReal.ofRat (-96)) ∧
    (clearedSchurMatCReal 6 (by omega) 0 5 = CReal.ofRat (-288)) ∧
    ((∀ i j, i < 6 → j < 6 → IsRationalCReal (clearedSchurMatCReal 6 (by omega) i j)) ∧
     ¬ (∀ j, j < 6 → IsRationalCReal (oddCouplingCReal 6 (by omega) j))) := by
  have ht := creal_odd_ring_hom_transfer (by omega) ringDataN12 homN12 homN12_zeta
  have hsrc := ring_n12_galois_descent
  have hneg4 : CReal.ofRat (RatQ.ofInt 8) + CReal.ofRat (RatQ.ofInt (-4)) * sqrt3CReal = 8 - 4 * sqrt3CReal := by
    have hq : RatQ.ofInt (-4) = -(4 : RatQ) := by decide
    rw [hq, CReal.ofRat_neg, CReal.neg_mul, ← CReal.sub_eq_add_neg]; rfl
  have hzero3 : CReal.ofRat (RatQ.ofInt 2) + CReal.ofRat (RatQ.ofInt 0) * sqrt3CReal = 2 := by
    change (2 : CReal) + 0 * sqrt3CReal = 2
    rw [CReal.zero_mul, CReal.add_zero]
  have hhom_int : ∀ k : Int, (homN12.fn ⟨k, 0, 0, 0⟩).1 = CReal.ofRat (RatQ.ofInt k) := by
    intro k
    have h := congrArg Prod.fst (homN12_embedSqrt3 k 0)
    change (homN12.fn ⟨k, 0, 0, 0⟩).1 = CReal.ofRat (RatQ.ofInt k) + (0 : CReal) * sqrt3CReal at h
    rw [CReal.zero_mul, CReal.add_zero] at h
    exact h
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, creal_concrete_sum_rule_instances.2.2.2.2.2,
          ?_, ?_, ?_, ?_, ?_, ?_,
          (creal_strict_schur_galois_descent_iff_8_or_12 6 (by omega)).mpr (Or.inr rfl)⟩
  · have h := congrArg Prod.fst (ht.1 0 (by omega)); rw [hsrc.1.1, homN12_embedSqrt3] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.1 1 (by omega)); rw [hsrc.1.2.1, homN12_embedSqrt3, hzero3] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.1 2 (by omega)); rw [hsrc.1.2.2.1, homN12_embedSqrt3, hneg4] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.1 3 (by omega)); rw [hsrc.1.2.2.2.1, homN12_embedSqrt3, hneg4] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.1 4 (by omega)); rw [hsrc.1.2.2.2.2.1, homN12_embedSqrt3, hzero3] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.1 5 (by omega)); rw [hsrc.1.2.2.2.2.2, homN12_embedSqrt3] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 0 (by omega) (by omega)); rw [hsrc.2.2.2.1, hhom_int 1308] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 1 (by omega) (by omega)); rw [hsrc.2.2.2.2.1, hhom_int (-288)] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 2 (by omega) (by omega)); rw [hsrc.2.2.2.2.2.1, hhom_int (-96)] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 3 (by omega) (by omega)); rw [hsrc.2.2.2.2.2.2.1, hhom_int (-72)] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 4 (by omega) (by omega)); rw [hsrc.2.2.2.2.2.2.2.1, hhom_int (-96)] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 5 (by omega) (by omega)); rw [hsrc.2.2.2.2.2.2.2.2.1, hhom_int (-288)] at h; exact h.symm

/-- Upgrade 18 (`ring_n12_schur_eigenbasis`):
    Complete 6-dimensional exact analytic `CReal` eigenbasis of the analytic cleared Schur
    complement matrix `clearedSchurMatCReal 6 _`, with eigenvalues `12 * {39, 99, 99, 135, 135, 147}`! -/
theorem creal_ring_n12_schur_eigenbasis :
    let v0 : Nat → Int := fun _ => 1
    let v1c : Nat → Int := fun i => match i with | 0 => 2 | 1 => 1 | 2 => -1 | 3 => -2 | 4 => -1 | _ => 1
    let v1s : Nat → Int := fun i => match i with | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => -1 | _ => -1
    let v2c : Nat → Int := fun i => match i with | 0 => 2 | 1 => -1 | 2 => -1 | 3 => 2 | 4 => -1 | _ => -1
    let v2s : Nat → Int := fun i => match i with | 0 => 0 | 1 => 1 | 2 => -1 | 3 => 0 | 4 => 1 | _ => -1
    let v3 : Nat → Int := fun i => if i % 2 = 0 then 1 else -1
    let matVecCReal (v : Nat → Int) (i : Nat) : CReal :=
      crealSum 6 (fun j => clearedSchurMatCReal 6 (by omega) i j * CReal.ofRat (RatQ.ofInt (v j)))
    (∀ i, i < 6 → matVecCReal v0 i = CReal.ofRat (RatQ.ofInt (12 * (39 * v0 i)))) ∧
    (∀ i, i < 6 → matVecCReal v1c i = CReal.ofRat (RatQ.ofInt (12 * (99 * v1c i)))) ∧
    (∀ i, i < 6 → matVecCReal v1s i = CReal.ofRat (RatQ.ofInt (12 * (99 * v1s i)))) ∧
    (∀ i, i < 6 → matVecCReal v2c i = CReal.ofRat (RatQ.ofInt (12 * (135 * v2c i)))) ∧
    (∀ i, i < 6 → matVecCReal v2s i = CReal.ofRat (RatQ.ofInt (12 * (135 * v2s i)))) ∧
    (∀ i, i < 6 → matVecCReal v3 i = CReal.ofRat (RatQ.ofInt (12 * (147 * v3 i)))) := by
  intro v0 v1c v1s v2c v2s v3 matVecCReal
  have h12 := creal_ring_n12_galois_descent
  have hrow0 : ∀ k, k < 6 → clearedSchurMatCReal 6 (by omega) 0 k = CReal.ofRat (RatQ.ofInt (12 * s12Entry k)) := by
    intro k hk
    match k with
    | 0 => exact h12.2.2.1
    | 1 => exact h12.2.2.2.1
    | 2 => exact h12.2.2.2.2.1
    | 3 => exact h12.2.2.2.2.2.1
    | 4 => exact h12.2.2.2.2.2.2.1
    | 5 => exact h12.2.2.2.2.2.2.2.1
    | n + 6 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 6 n) hk)
  have hentry : ∀ i j, i < 6 → j < 6 →
      clearedSchurMatCReal 6 (by omega) i j = CReal.ofRat (RatQ.ofInt (12 * s12Entry ((j + 6 - i) % 6))) := by
    intro i j hi hj
    unfold clearedSchurMatCReal
    rw [clearedSchurMat_eq_circulant cComplexCRing 6 _ i j hi hj]
    have hk : (j + 6 - i) % 6 < 6 := Nat.mod_lt _ (by decide)
    have h0 := hrow0 ((j + 6 - i) % 6) hk
    unfold clearedSchurMatCReal at h0
    rw [clearedSchurMat_eq_circulant cComplexCRing 6 _ 0 ((j + 6 - i) % 6) (by decide) hk] at h0
    have hmod : ((j + 6 - i) % 6 + 6 - 0) % 6 = (j + 6 - i) % 6 := by omega
    rwa [hmod] at h0
  have hmv : ∀ (v : Nat → Int) (i : Nat), i < 6 →
      matVecCReal v i = CReal.ofRat (RatQ.ofInt (12 * matVecS12 v i)) := by
    intro v i hi
    dsimp only [matVecCReal, crealSum]
    rw [hentry i 0 hi (by decide), hentry i 1 hi (by decide), hentry i 2 hi (by decide),
        hentry i 3 hi (by decide), hentry i 4 hi (by decide), hentry i 5 hi (by decide)]
    rw [CReal.zero_add]
    simp only [← CReal.ofRat_mul, ← CReal.ofRat_add, ← RatQ.ofInt_mul, ← RatQ.ofInt_add]
    apply congrArg (fun z => CReal.ofRat (RatQ.ofInt z))
    have hmod_i : i % 6 = i := Nat.mod_eq_of_lt hi
    unfold matVecS12
    rw [hmod_i]
    have e0 : (0 + 6 - i) % 6 = (6 - i) % 6 := by omega
    have e1 : (1 + 6 - i) % 6 = (7 - i) % 6 := by omega
    have e2 : (2 + 6 - i) % 6 = (8 - i) % 6 := by omega
    have e3 : (3 + 6 - i) % 6 = (9 - i) % 6 := by omega
    have e4 : (4 + 6 - i) % 6 = (10 - i) % 6 := by omega
    have e5 : (5 + 6 - i) % 6 = (11 - i) % 6 := by omega
    rw [e0, e1, e2, e3, e4, e5]
    simp only [Int.mul_add, Int.mul_assoc]
  have hcheck : ∀ (v : Nat → Int) (lam : Int),
      vecEq6 (matVecS12 v) (fun i => lam * v i) →
      ∀ i, i < 6 → matVecCReal v i = CReal.ofRat (RatQ.ofInt (12 * (lam * v i))) := by
    intro v lam hvec i hi
    rw [hmv v i hi]
    match i with
    | 0 => rw [hvec.1]
    | 1 => rw [hvec.2.1]
    | 2 => rw [hvec.2.2.1]
    | 3 => rw [hvec.2.2.2.1]
    | 4 => rw [hvec.2.2.2.2.1]
    | 5 => rw [hvec.2.2.2.2.2]
    | n + 6 => exact False.elim (Nat.not_lt.mpr (Nat.le_add_left 6 n) hi)
  have hsrc := ring_n12_schur_eigenbasis
  exact ⟨hcheck v0 39 hsrc.1, hcheck v1c 99 hsrc.2.1, hcheck v1s 99 hsrc.2.2.1,
         hcheck v2c 135 hsrc.2.2.2.1, hcheck v2s 135 hsrc.2.2.2.2.1, hcheck v3 147 hsrc.2.2.2.2.2⟩

/-- Upgrade 19 (`ring_n10_galois_obstruction`):
    Exact analytic `N = 10` (`M = 5`) Galois obstruction on `CReal`:
    analytic couplings `6 ± 2*sqrt5CReal, 1`, cleared diagonal `675`, irrational off-diagonal
    `-100 ± 20*sqrt5CReal`, AND direct proof `¬ IsRationalCReal (clearedSchurMatCReal 5 _ 0 1)`! -/
theorem creal_ring_n10_galois_obstruction :
    (oddCouplingCReal 5 (by omega) 0 = 6 + 2 * sqrt5CReal ∧
     oddCouplingCReal 5 (by omega) 1 = 6 - 2 * sqrt5CReal ∧
     oddCouplingCReal 5 (by omega) 2 = 1 ∧
     oddCouplingCReal 5 (by omega) 3 = 6 - 2 * sqrt5CReal ∧
     oddCouplingCReal 5 (by omega) 4 = 6 + 2 * sqrt5CReal) ∧
    (crealSum 5 (oddCouplingCReal 5 (by omega)) = 25) ∧
    (clearedSchurMatCReal 5 (by omega) 0 0 = 675) ∧
    (clearedSchurMatCReal 5 (by omega) 0 1 = CReal.ofRat (-100) - 20 * sqrt5CReal) ∧
    (clearedSchurMatCReal 5 (by omega) 0 2 = CReal.ofRat (-100) + 20 * sqrt5CReal) ∧
    (¬ IsRationalCReal (clearedSchurMatCReal 5 (by omega) 0 1)) ∧
    ¬ (∀ i j, i < 5 → j < 5 → IsRationalCReal (clearedSchurMatCReal 5 (by omega) i j)) := by
  have ht := creal_odd_ring_hom_transfer (by omega) ringDataN10 homN10 homN10_zeta
  have hsrc := ring_n10_galois_obstruction
  have hneg2 : CReal.ofRat (RatQ.ofInt 6) + CReal.ofRat (RatQ.ofInt (-2)) * sqrt5CReal = 6 - 2 * sqrt5CReal := by
    have hq : RatQ.ofInt (-2) = -(2 : RatQ) := by decide
    rw [hq, CReal.ofRat_neg, CReal.neg_mul, ← CReal.sub_eq_add_neg]; rfl
  have hzero1 : CReal.ofRat (RatQ.ofInt 1) + CReal.ofRat (RatQ.ofInt 0) * sqrt5CReal = 1 := by
    change (1 : CReal) + 0 * sqrt5CReal = 1
    rw [CReal.zero_mul, CReal.add_zero]
  have hzero675 : CReal.ofRat (RatQ.ofInt 675) + CReal.ofRat (RatQ.ofInt 0) * sqrt5CReal = 675 := by
    change (675 : CReal) + 0 * sqrt5CReal = 675
    rw [CReal.zero_mul, CReal.add_zero]
  have hneg20 : CReal.ofRat (RatQ.ofInt (-100)) + CReal.ofRat (RatQ.ofInt (-20)) * sqrt5CReal =
      CReal.ofRat (-100) - 20 * sqrt5CReal := by
    have hq : RatQ.ofInt (-20) = -(20 : RatQ) := by decide
    rw [hq, CReal.ofRat_neg, CReal.neg_mul, ← CReal.sub_eq_add_neg]; rfl
  have hirr01 : ¬ IsRationalCReal (clearedSchurMatCReal 5 (by omega) 0 1) := by
    intro hrat
    have h := creal_schur_entry_s1_rational_forces_2_3_4_6 5 (by omega) hrat
    rcases h with h | h | h | h <;> exact absurd h (by decide)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, creal_concrete_sum_rule_instances.2.2.2.2.1,
          ?_, ?_, ?_, hirr01, fun hall => hirr01 (hall 0 1 (by decide) (by decide))⟩
  · have h := congrArg Prod.fst (ht.1 0 (by omega)); rw [hsrc.1.1, homN10_embedSqrt5] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.1 1 (by omega)); rw [hsrc.1.2.1, homN10_embedSqrt5, hneg2] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.1 2 (by omega)); rw [hsrc.1.2.2.1, homN10_embedSqrt5, hzero1] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.1 3 (by omega)); rw [hsrc.1.2.2.2.1, homN10_embedSqrt5, hneg2] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.1 4 (by omega)); rw [hsrc.1.2.2.2.2, homN10_embedSqrt5] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 0 (by omega) (by omega)); rw [hsrc.2.2.1, homN10_embedSqrt5, hzero675] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 1 (by omega) (by omega)); rw [hsrc.2.2.2.1, homN10_embedSqrt5, hneg20] at h; exact h.symm
  · have h := congrArg Prod.fst (ht.2.2.2 0 2 (by omega) (by omega)); rw [hsrc.2.2.2.2.1, homN10_embedSqrt5] at h; exact h.symm

/-- Upgrade 20 (`nonvacuity_concrete_rings`):
    Constructive `CReal` non-vacuity witness confirming analytic `S_12`, `S_8`, and `S_10` obstruction. -/
theorem creal_nonvacuity_concrete_rings :
    (clearedSchurMatCReal 6 (by omega) 0 0 = 1308 ∧
     clearedSchurMatCReal 6 (by omega) 0 1 = CReal.ofRat (-288) ∧
     clearedSchurMatCReal 6 (by omega) 0 2 = CReal.ofRat (-96) ∧
     clearedSchurMatCReal 6 (by omega) 0 3 = CReal.ofRat (-72)) ∧
    (clearedSchurMatCReal 4 (by omega) 0 0 = 304) ∧
    (clearedSchurMatCReal 5 (by omega) 0 1 = CReal.ofRat (-100) - 20 * sqrt5CReal) ∧
    (¬ IsRationalCReal (clearedSchurMatCReal 5 (by omega) 0 1)) :=
  ⟨⟨creal_ring_n12_galois_descent.2.2.1, creal_ring_n12_galois_descent.2.2.2.1,
    creal_ring_n12_galois_descent.2.2.2.2.1, creal_ring_n12_galois_descent.2.2.2.2.2.1⟩,
   creal_ring_n8_galois_descent.2.2.1,
   creal_ring_n10_galois_obstruction.2.2.2.1,
   creal_ring_n10_galois_obstruction.2.2.2.2.2.1⟩

/-! ### Part 4: Complete 1-to-1 Unconditional `CReal` Upgrade of `SchurSteklov.SteklovEnvelope` (8 Theorems) -/

/-- Exact `QRat -> CReal` embedding bridging `SchurSteklov.SteklovEnvelope.QRat` to `CReal`. -/
def qRatToCReal (q : QRat) : CReal :=
  CReal.ofRat (RatQ.ofInt q.num / RatQ.ofNat q.den)

private theorem ratQ_ofInt_le_ofInt {a b : Int} (h : a ≤ b) : RatQ.ofInt a ≤ RatQ.ofInt b := by
  change a * (1 : Nat) ≤ b * (1 : Nat)
  omega

private theorem ratQ_div_le_div_cross {a b : Int} {da db : Nat} (hda : 0 < da) (hdb : 0 < db)
    (h : a * (db : Int) ≤ b * (da : Int)) :
    RatQ.ofInt a / RatQ.ofNat da ≤ RatQ.ofInt b / RatQ.ofNat db := by
  have hda_pos : (0 : RatQ) < RatQ.ofNat da := RatQ.ofNat_pos hda
  have hdb_pos : (0 : RatQ) < RatQ.ofNat db := RatQ.ofNat_pos hdb
  rw [RatQ.div_le_iff hda_pos, RatQ.div_mul_eq_mul_div, RatQ.le_div_iff hdb_pos]
  rw [RatQ.ofNat_eq_ofInt, RatQ.ofNat_eq_ofInt, ← RatQ.ofInt_mul, ← RatQ.ofInt_mul]
  exact ratQ_ofInt_le_ofInt h

private theorem ratQ_div_eq_of_eq_mul {a b c : RatQ} (hb : b ≠ 0) (h : a = c * b) : a / b = c := by
  rw [h, RatQ.mul_div_cancel _ hb]

private theorem ratQ_div_lt_div_cross {a b : Int} {da db : Nat} (hda : 0 < da) (hdb : 0 < db)
    (h : a * (db : Int) < b * (da : Int)) :
    RatQ.ofInt a / RatQ.ofNat da < RatQ.ofInt b / RatQ.ofNat db := by
  rw [RatQ.lt_iff_le_not_le]
  refine ⟨ratQ_div_le_div_cross hda hdb (Int.le_of_lt h), ?_⟩
  intro hge
  have hda_pos : (0 : RatQ) < RatQ.ofNat da := RatQ.ofNat_pos hda
  have hdb_pos : (0 : RatQ) < RatQ.ofNat db := RatQ.ofNat_pos hdb
  rw [RatQ.div_le_iff hdb_pos, RatQ.div_mul_eq_mul_div, RatQ.le_div_iff hda_pos,
      RatQ.ofNat_eq_ofInt, RatQ.ofNat_eq_ofInt, ← RatQ.ofInt_mul, ← RatQ.ofInt_mul] at hge
  have hle_int : b * (da : Int) ≤ a * (db : Int) := by
    change b * (da : Int) * (1 : Nat) ≤ a * (db : Int) * (1 : Nat) at hge
    omega
  omega

theorem qRatToCReal_le_of_qle {a b : QRat} (h : qle a b) : qRatToCReal a ≤ qRatToCReal b :=
  CReal.ofRat_le_ofRat.mpr (ratQ_div_le_div_cross a.den_pos b.den_pos h)

theorem qRatToCReal_lt_of_qlt {a b : QRat} (h : qlt a b) : CReal.lt (qRatToCReal a) (qRatToCReal b) :=
  creal_lt_of_ofRat_lt (ratQ_div_lt_div_cross a.den_pos b.den_pos h)

theorem qRatToCReal_add (a b : QRat) :
    qRatToCReal (qadd a b) = qRatToCReal a + qRatToCReal b := by
  unfold qRatToCReal qadd
  rw [← CReal.ofRat_add]
  apply congrArg CReal.ofRat
  have hda : RatQ.ofNat a.den ≠ 0 := RatQ.ofNat_ne_zero (Nat.ne_of_gt a.den_pos)
  have hdb : RatQ.ofNat b.den ≠ 0 := RatQ.ofNat_ne_zero (Nat.ne_of_gt b.den_pos)
  have hdd : RatQ.ofNat (a.den * b.den) ≠ 0 := RatQ.ofNat_ne_zero (Nat.ne_of_gt (Nat.mul_pos a.den_pos b.den_pos))
  apply ratQ_div_eq_of_eq_mul hdd
  rw [RatQ.add_mul, RatQ.ofNat_mul, RatQ.ofInt_add, RatQ.ofInt_mul, RatQ.ofInt_mul,
      ← RatQ.ofNat_eq_ofInt a.den, ← RatQ.ofNat_eq_ofInt b.den,
      ← RatQ.mul_assoc (RatQ.ofInt a.num / RatQ.ofNat a.den), RatQ.div_mul_cancel _ hda,
      RatQ.mul_comm (RatQ.ofNat a.den) (RatQ.ofNat b.den),
      ← RatQ.mul_assoc (RatQ.ofInt b.num / RatQ.ofNat b.den), RatQ.div_mul_cancel _ hdb]

theorem qRatToCReal_mul (a b : QRat) :
    qRatToCReal (qmul a b) = qRatToCReal a * qRatToCReal b := by
  unfold qRatToCReal qmul
  rw [← CReal.ofRat_mul]
  apply congrArg CReal.ofRat
  have hda : RatQ.ofNat a.den ≠ 0 := RatQ.ofNat_ne_zero (Nat.ne_of_gt a.den_pos)
  have hdb : RatQ.ofNat b.den ≠ 0 := RatQ.ofNat_ne_zero (Nat.ne_of_gt b.den_pos)
  rw [RatQ.div_mul_div _ _ _ _ hda hdb, RatQ.ofInt_mul, RatQ.ofNat_mul]

theorem qRatToCReal_neg (a : QRat) : qRatToCReal (qneg a) = -(qRatToCReal a) := by
  unfold qRatToCReal qneg
  rw [← CReal.ofRat_neg]
  apply congrArg CReal.ofRat
  have hda : RatQ.ofNat a.den ≠ 0 := RatQ.ofNat_ne_zero (Nat.ne_of_gt a.den_pos)
  apply ratQ_div_eq_of_eq_mul hda
  rw [RatQ.ofInt_neg, RatQ.neg_mul, RatQ.div_mul_cancel _ hda]

theorem qRatToCReal_sub (a b : QRat) : qRatToCReal (qsub a b) = qRatToCReal a - qRatToCReal b := by
  unfold qsub
  rw [qRatToCReal_add, qRatToCReal_neg, ← CReal.sub_eq_add_neg]

theorem qRatToCReal_qsum (n : Nat) (f : Nat → QRat) :
    qRatToCReal (qsum n f) = crealSum n (fun k => qRatToCReal (f k)) := by
  induction n with
  | zero =>
    change CReal.ofRat (RatQ.ofInt 0 / RatQ.ofNat 1) = 0
    have h0 : RatQ.ofInt 0 / RatQ.ofNat 1 = 0 := by decide
    rw [h0]; rfl
  | succ k ih =>
    change qRatToCReal (qadd (qsum k f) (f k)) = crealSum k (fun j => qRatToCReal (f j)) + qRatToCReal (f k)
    rw [qRatToCReal_add, ih]

/-- Constructive `CReal` Euler odd-Basel partial sum `B_K = sum_{j=0}^{K-1} 1 / (2j + 1)^2`. -/
def oddBaselPartialCReal (K : Nat) : CReal :=
  crealSum K (fun j => CReal.ofRat (1 / RatQ.ofNat ((2 * j + 1) * (2 * j + 1))))

theorem qRatToCReal_oddBaselPartial (K : Nat) :
    qRatToCReal (oddBaselPartial K) = oddBaselPartialCReal K := by
  unfold oddBaselPartial oddBaselPartialCReal
  rw [qRatToCReal_qsum]
  rfl

/-- Unconditional `CReal` `sin^2(theta)` Taylor sandwich on `[0, piHalf]`:
    discharges the rational Taylor hypothesis of `SchurSteklov.SteklovEnvelope` directly from
    `sinCReal_taylor_bounds_on_0_2`! -/
theorem sinCReal_sq_taylor_bounds {θ : CReal} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ piHalf) :
    let t := θ * θ
    t * (1 - t * CReal.ofRat ((1 : RatQ) / 3)) ≤ sinCReal θ * sinCReal θ ∧
    sinCReal θ * sinCReal θ ≤
      t * (1 - t * CReal.ofRat ((1 : RatQ) / 3) + t * t * CReal.ofRat ((2 : RatQ) / 45)) := by
  intro t
  have hθ85 : θ ≤ CReal.ofRat ((8 : RatQ) / 5) := CReal.le_trans hθpi piHalf_le_eight_fifths
  have hθ2 : θ ≤ CReal.ofRat 2 := CReal.le_trans hθ85 (CReal.ofRat_le_ofRat.mpr (by decide))
  have ht_nn : (0 : CReal) ≤ t := by
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hθ0 (CReal.le_refl 0) hθ0
    rwa [CReal.zero_mul] at h
  have ht_le : t ≤ CReal.ofRat ((64 : RatQ) / 25) := by
    have h := creal_mul_le_mul_of_nonneg hθ0 hθ85 hθ0 hθ85
    rw [← CReal.ofRat_mul] at h
    exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
  have hsin_bounds := sinCReal_taylor_bounds_on_0_2 hθ0 hθ2
  have hsin_nn : (0 : CReal) ≤ sinCReal θ := by
    have h1 := sinCReal_ge_half_on_0_8_5 hθ0 hθ85
    have h2 := creal_mul_le_mul_of_nonneg_left
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 2)) hθ0
    rw [CReal.mul_zero] at h2
    exact CReal.le_trans h2 h1
  -- Factor `θ - θ^3/6 = θ * (1 - t/6)` and `θ - θ^3/6 + θ^5/120 = θ * (1 - t/6 + t^2/120)`
  have hfacL : θ - θ * θ * θ * CReal.ofRat ((1 : RatQ) / 6) =
      θ * (1 - t * CReal.ofRat ((1 : RatQ) / 6)) := by
    rw [CReal.mul_sub, CReal.mul_one]
    congr 1
    dsimp only [t]; simp only [CReal.mul_assoc]
  have hfacU : θ - θ * θ * θ * CReal.ofRat ((1 : RatQ) / 6) +
      θ * θ * θ * θ * θ * CReal.ofRat ((1 : RatQ) / 120) =
      θ * (1 - t * CReal.ofRat ((1 : RatQ) / 6) + t * t * CReal.ofRat ((1 : RatQ) / 120)) := by
    rw [CReal.mul_add, ← hfacL]
    congr 1
    dsimp only [t]; simp only [CReal.mul_assoc]
  -- Positivity of `1 - t/6 >= 1 - 64/150 > 0`
  have h1t6_nn : (0 : CReal) ≤ 1 - t * CReal.ofRat ((1 : RatQ) / 6) := by
    have h1 := creal_mul_le_mul_of_nonneg_right
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 6)) ht_le
    rw [← CReal.ofRat_mul] at h1
    have h2 := CReal.le_trans h1 (CReal.ofRat_le_ofRat.mpr (by decide : ((64 : RatQ) / 25) * (1 / 6) ≤ 1))
    exact creal_sub_nonneg_iff.mpr h2
  have hA_nn : (0 : CReal) ≤ θ * (1 - t * CReal.ofRat ((1 : RatQ) / 6)) := by
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hθ0 (CReal.le_refl 0) h1t6_nn
    rwa [CReal.zero_mul] at h
  constructor
  · -- Lower: `t*(1 - t/3) <= t*(1 - t/6)^2 <= sin^2 θ`
    have hsbL : θ * (1 - t * CReal.ofRat ((1 : RatQ) / 6)) ≤ sinCReal θ := by
      have h := hsin_bounds.1; rwa [hfacL] at h
    have hsqL := creal_mul_le_mul_of_nonneg hA_nn hsbL hA_nn hsbL
    refine CReal.le_trans ?_ hsqL
    have heq : (θ * (1 - t * CReal.ofRat ((1 : RatQ) / 6))) * (θ * (1 - t * CReal.ofRat ((1 : RatQ) / 6))) =
        t * ((1 - t * CReal.ofRat ((1 : RatQ) / 3)) +
             (t * CReal.ofRat ((1 : RatQ) / 6)) * (t * CReal.ofRat ((1 : RatQ) / 6))) := by
      have hcomm : (θ * (1 - t * CReal.ofRat ((1 : RatQ) / 6))) * (θ * (1 - t * CReal.ofRat ((1 : RatQ) / 6))) =
          t * ((1 - t * CReal.ofRat ((1 : RatQ) / 6)) * (1 - t * CReal.ofRat ((1 : RatQ) / 6))) := by
        dsimp only [t]
        rw [CReal.mul_assoc θ, CReal.mul_left_comm (1 - t * CReal.ofRat ((1 : RatQ) / 6)) θ, ← CReal.mul_assoc θ θ]
      rw [hcomm]; congr 1
      let u := t * CReal.ofRat ((1 : RatQ) / 6)
      have hu2 : u + u = t * CReal.ofRat ((1 : RatQ) / 3) := by
        dsimp only [u]; rw [← CReal.mul_add, ← CReal.ofRat_add]
        apply congrArg (fun q => t * CReal.ofRat q); decide
      rw [CReal.sub_mul, CReal.one_mul, CReal.mul_sub, CReal.mul_one]
      rw [← hu2]
      simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_assoc]; rfl
    rw [heq]
    apply creal_mul_le_mul_of_nonneg_left ht_nn
    have hsq_nn : (0 : CReal) ≤ (t * CReal.ofRat ((1 : RatQ) / 6)) * (t * CReal.ofRat ((1 : RatQ) / 6)) := by
      have hu_nn : (0 : CReal) ≤ t * CReal.ofRat ((1 : RatQ) / 6) := by
        have h := creal_mul_le_mul_of_nonneg_right
          (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 6)) ht_nn
        rwa [CReal.zero_mul] at h
      have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hu_nn (CReal.le_refl 0) hu_nn
      rwa [CReal.zero_mul] at h
    have hadd := creal_add_le_add (CReal.le_refl (1 - t * CReal.ofRat ((1 : RatQ) / 3))) hsq_nn
    rwa [CReal.add_zero] at hadd
  · -- Upper: `sin^2 θ <= t*(1 - t/6 + t^2/120)^2 <= t*(1 - t/3 + (2/45)*t^2)`
    have hsbU : sinCReal θ ≤ θ * (1 - t * CReal.ofRat ((1 : RatQ) / 6) + t * t * CReal.ofRat ((1 : RatQ) / 120)) := by
      have h := hsin_bounds.2; rwa [hfacU] at h
    have hsqU := creal_mul_le_mul_of_nonneg hsin_nn hsbU hsin_nn hsbU
    refine CReal.le_trans hsqU ?_
    let a := 1 - t * CReal.ofRat ((1 : RatQ) / 6)
    let b := t * t * CReal.ofRat ((1 : RatQ) / 120)
    have hcomm : (θ * (a + b)) * (θ * (a + b)) = t * ((a + b) * (a + b)) := by
      dsimp only [t]
      rw [CReal.mul_assoc θ, CReal.mul_left_comm (a + b) θ, ← CReal.mul_assoc θ θ]
    rw [hcomm]
    apply creal_mul_le_mul_of_nonneg_left ht_nn
    -- `(a + b)^2 = (1 - t/3 + (2/45)*t^2) - t^3/14400 * (40 - t)`
    have hrem_nn : (0 : CReal) ≤ (t * t * t * CReal.ofRat ((1 : RatQ) / 14400)) * (CReal.ofRat 40 - t) := by
      have ht2_nn : (0 : CReal) ≤ t * t := by
        have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) ht_nn (CReal.le_refl 0) ht_nn
        rwa [CReal.zero_mul] at h
      have ht3_nn : (0 : CReal) ≤ t * t * t := by
        have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) ht2_nn (CReal.le_refl 0) ht_nn
        rwa [CReal.zero_mul] at h
      have hfac1 : (0 : CReal) ≤ t * t * t * CReal.ofRat ((1 : RatQ) / 14400) := by
        have h := creal_mul_le_mul_of_nonneg_right
          (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 14400)) ht3_nn
        rwa [CReal.zero_mul] at h
      have h40 : t ≤ CReal.ofRat 40 :=
        CReal.le_trans ht_le (CReal.ofRat_le_ofRat.mpr (by decide))
      have hfac2 : (0 : CReal) ≤ CReal.ofRat 40 - t := creal_sub_nonneg_iff.mpr h40
      have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hfac1 (CReal.le_refl 0) hfac2
      rwa [CReal.zero_mul] at h
    have hexp : (a + b) * (a + b) + (t * t * t * CReal.ofRat ((1 : RatQ) / 14400)) * (CReal.ofRat 40 - t) =
        1 - t * CReal.ofRat ((1 : RatQ) / 3) + t * t * CReal.ofRat ((2 : RatQ) / 45) := by
      -- Prove polynomial identity in `t`:
      -- `a^2 = 1 - t/3 + t^2/36`, `2*a*b = t^2/60 - t^3/360`, `b^2 = t^4/14400`
      -- `(t^3/14400)*(40 - t) = t^3/360 - t^4/14400`!
      have ha2 : a * a = 1 - t * CReal.ofRat ((1 : RatQ) / 3) + t * t * CReal.ofRat ((1 : RatQ) / 36) := by
        dsimp only [a]
        have hu2 : t * CReal.ofRat ((1 : RatQ) / 6) + t * CReal.ofRat ((1 : RatQ) / 6) =
            t * CReal.ofRat ((1 : RatQ) / 3) := by
          rw [← CReal.mul_add, ← CReal.ofRat_add]
          apply congrArg (fun q => t * CReal.ofRat q); decide
        have husq : (t * CReal.ofRat ((1 : RatQ) / 6)) * (t * CReal.ofRat ((1 : RatQ) / 6)) =
            t * t * CReal.ofRat ((1 : RatQ) / 36) := by
          rw [CReal.mul_assoc t, CReal.mul_left_comm (CReal.ofRat ((1 : RatQ) / 6)) t,
              ← CReal.mul_assoc t t, ← CReal.ofRat_mul]
          apply congrArg (fun q => t * t * CReal.ofRat q); decide
        rw [CReal.sub_mul, CReal.one_mul, CReal.mul_sub, CReal.mul_one, husq, ← hu2]
        simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg, CReal.add_assoc]
      have hab2 : a * b + b * a = t * t * CReal.ofRat ((1 : RatQ) / 60) - t * t * t * CReal.ofRat ((1 : RatQ) / 360) := by
        rw [CReal.mul_comm b a]
        dsimp only [a, b]
        rw [CReal.sub_mul, CReal.one_mul]
        have h2b : t * t * CReal.ofRat ((1 : RatQ) / 120) + t * t * CReal.ofRat ((1 : RatQ) / 120) =
            t * t * CReal.ofRat ((1 : RatQ) / 60) := by
          rw [← CReal.mul_add, ← CReal.ofRat_add]
          apply congrArg (fun q => t * t * CReal.ofRat q); decide
        have h3 : (t * CReal.ofRat ((1 : RatQ) / 6)) * (t * t * CReal.ofRat ((1 : RatQ) / 120)) =
            t * t * t * CReal.ofRat ((1 : RatQ) / 720) := by
          rw [CReal.mul_assoc t, CReal.mul_left_comm (CReal.ofRat ((1 : RatQ) / 6)) (t * t),
              ← CReal.mul_assoc t (t * t), ← CReal.mul_assoc t t t, ← CReal.ofRat_mul]
          apply congrArg (fun q => t * t * t * CReal.ofRat q); decide
        have h23 : t * t * t * CReal.ofRat ((1 : RatQ) / 720) + t * t * t * CReal.ofRat ((1 : RatQ) / 720) =
            t * t * t * CReal.ofRat ((1 : RatQ) / 360) := by
          rw [← CReal.mul_add, ← CReal.ofRat_add]
          apply congrArg (fun q => t * t * t * CReal.ofRat q); decide
        rw [h3, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, ← h2b, ← h23, CReal.neg_add]
        rw [CReal.add_assoc, CReal.add_left_comm (-(t * t * t * CReal.ofRat ((1 : RatQ) / 720)))
              (t * t * CReal.ofRat ((1 : RatQ) / 120)), ← CReal.add_assoc]
      have hb2 : b * b = t * t * t * t * CReal.ofRat ((1 : RatQ) / 14400) := by
        dsimp only [b]
        rw [CReal.mul_assoc (t * t), CReal.mul_left_comm (CReal.ofRat ((1 : RatQ) / 120)) (t * t),
            ← CReal.mul_assoc (t * t) (t * t), ← CReal.mul_assoc (t * t) t t, ← CReal.ofRat_mul]
        apply congrArg (fun q => t * t * t * t * CReal.ofRat q); decide
      have hrem : (t * t * t * CReal.ofRat ((1 : RatQ) / 14400)) * (CReal.ofRat 40 - t) =
          t * t * t * CReal.ofRat ((1 : RatQ) / 360) - t * t * t * t * CReal.ofRat ((1 : RatQ) / 14400) := by
        rw [CReal.mul_sub]
        congr 1
        · rw [CReal.mul_assoc, ← CReal.ofRat_mul]
          apply congrArg (fun q => t * t * t * CReal.ofRat q); decide
        · rw [CReal.mul_assoc (t * t * t), CReal.mul_comm (CReal.ofRat ((1 : RatQ) / 14400)) t,
              ← CReal.mul_assoc (t * t * t)]
      have h245 : t * t * CReal.ofRat ((1 : RatQ) / 36) + t * t * CReal.ofRat ((1 : RatQ) / 60) =
          t * t * CReal.ofRat ((2 : RatQ) / 45) := by
        rw [← CReal.mul_add, ← CReal.ofRat_add]
        apply congrArg (fun q => t * t * CReal.ofRat q); decide
      have hsq_exp : (a + b) * (a + b) = a * a + (a * b + b * a) + b * b := by
        rw [CReal.add_mul, CReal.mul_add, CReal.mul_add, ← CReal.add_assoc, CReal.add_assoc (a * a)]
      rw [hsq_exp, ha2, hab2, hb2, hrem]
      let X := 1 - t * CReal.ofRat ((1 : RatQ) / 3)
      let P1 := t * t * CReal.ofRat ((1 : RatQ) / 36)
      let P2 := t * t * CReal.ofRat ((1 : RatQ) / 60)
      let Q3 := t * t * t * CReal.ofRat ((1 : RatQ) / 360)
      let Q4 := t * t * t * t * CReal.ofRat ((1 : RatQ) / 14400)
      change (X + P1 + (P2 - Q3) + Q4) + (Q3 - Q4) = X + t * t * CReal.ofRat ((2 : RatQ) / 45)
      rw [← h245]
      change (X + P1 + (P2 - Q3) + Q4) + (Q3 - Q4) = X + (P1 + P2)
      simp only [CReal.sub_eq_add_neg]
      rw [CReal.add_assoc (X + P1 + (P2 + -Q3)) Q4 (Q3 + -Q4),
          CReal.add_left_comm Q4 Q3 (-Q4), CReal.add_neg_cancel, CReal.add_zero,
          CReal.add_assoc (X + P1) (P2 + -Q3) Q3,
          CReal.add_assoc P2 (-Q3) Q3, CReal.neg_add_cancel, CReal.add_zero, CReal.add_assoc]
    have hadd := creal_add_le_add (CReal.le_refl ((a + b) * (a + b))) hrem_nn
    rw [CReal.add_zero, hexp] at hadd
    exact hadd

/-- Upgrade 21 (`steklov_defect_ratio_sandwich`):
    Unconditional `CReal` Steklov defect ratio sandwich for EVERY `0 < q <= theta <= pi/2`:
      `1 + t/3  <=  theta^2 / sin^2(theta)  <=  1 + t / (3 - t)`  (`t = theta^2`),
    with ZERO external Taylor hypotheses! -/
theorem creal_steklov_defect_ratio_sandwich {θ : CReal} {q : RatQ} (hq : 0 < q)
    (hlo : CReal.ofRat q ≤ θ) (hhi : θ ≤ piHalf) :
    have hθ0 : 0 ≤ θ := CReal.le_trans (CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt hq)) hlo
    have hq2_pos : 0 < ((1 : RatQ) / 4) * (q * q) :=
      RatQ.mul_pos (by decide) (RatQ.mul_pos hq hq)
    have hsin_sq_ge : CReal.ofRat (((1 : RatQ) / 4) * (q * q)) ≤ sinCReal θ * sinCReal θ := by
      have h85 : θ ≤ CReal.ofRat ((8 : RatQ) / 5) := CReal.le_trans hhi piHalf_le_eight_fifths
      have hhalf := sinCReal_ge_half_on_0_8_5 hθ0 h85
      have hq2 : CReal.ofRat (((1 : RatQ) / 2) * q) ≤ sinCReal θ := by
        have hm := creal_mul_le_mul_of_nonneg_left
          (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 2)) hlo
        rw [← CReal.ofRat_mul] at hm
        exact CReal.le_trans hm hhalf
      have hq2_nn : (0 : CReal) ≤ CReal.ofRat (((1 : RatQ) / 2) * q) :=
        CReal.ofRat_le_ofRat.mpr (RatQ.mul_nonneg (by decide) (RatQ.le_of_lt hq))
      have hsq := creal_mul_le_mul_of_nonneg hq2_nn hq2 hq2_nn hq2
      rw [← CReal.ofRat_mul] at hsq
      have hrat : ((1 : RatQ) / 2 * q) * ((1 : RatQ) / 2 * q) = ((1 : RatQ) / 4) * (q * q) := by
        rw [RatQ.mul_assoc ((1 : RatQ) / 2), ← RatQ.mul_assoc q ((1 : RatQ) / 2),
            RatQ.mul_comm q ((1 : RatQ) / 2), RatQ.mul_assoc ((1 : RatQ) / 2) q q,
            ← RatQ.mul_assoc ((1 : RatQ) / 2) ((1 : RatQ) / 2)]
        have : (1 : RatQ) / 2 * ((1 : RatQ) / 2) = 1 / 4 := by decide
        rw [this]
      rwa [hrat] at hsq
    let t := θ * θ
    let s := sinCReal θ * sinCReal θ
    let ratio := t * crealInvPos s (((1 : RatQ) / 4) * (q * q)) hq2_pos
    let denomInv := crealInvPos (CReal.ofRat 3 - t) ((11 : RatQ) / 25) (by decide)
    1 + t * CReal.ofRat ((1 : RatQ) / 3) ≤ ratio ∧ ratio ≤ 1 + t * denomInv := by
  intro hθ0 hq2_pos hsin_sq_ge t s ratio denomInv
  have h85 : θ ≤ CReal.ofRat ((8 : RatQ) / 5) := CReal.le_trans hhi piHalf_le_eight_fifths
  have ht_nn : (0 : CReal) ≤ t := by
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hθ0 (CReal.le_refl 0) hθ0
    rwa [CReal.zero_mul] at h
  have ht_le : t ≤ CReal.ofRat ((64 : RatQ) / 25) := by
    have h := creal_mul_le_mul_of_nonneg hθ0 h85 hθ0 h85
    rw [← CReal.ofRat_mul] at h
    exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
  have h3t_ge : CReal.ofRat ((11 : RatQ) / 25) ≤ CReal.ofRat 3 - t := by
    have hsub := creal_sub_le_sub (CReal.le_refl (CReal.ofRat 3)) ht_le
    rw [← CReal.ofRat_sub] at hsub
    have h11 : (3 : RatQ) - 64 / 25 = 11 / 25 := by decide
    rwa [h11] at hsub
  have ⟨hs_lo, hs_hi⟩ := sinCReal_sq_taylor_bounds hθ0 hhi
  constructor
  · -- Lower: `1 + t/3 <= t * s^{-1}` iff `s * (1 + t/3) <= t`
    apply creal_le_of_mul_pos_left hq2_pos hsin_sq_ge
    dsimp only [ratio]
    rw [CReal.mul_left_comm s t, mul_crealInvPos hq2_pos hsin_sq_ge, CReal.mul_one]
    have h1t3_nn : (0 : CReal) ≤ 1 + t * CReal.ofRat ((1 : RatQ) / 3) := by
      have h1 : (0 : CReal) ≤ t * CReal.ofRat ((1 : RatQ) / 3) := by
        have h := creal_mul_le_mul_of_nonneg_right
          (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 3)) ht_nn
        rwa [CReal.zero_mul] at h
      have h01 : (0 : CReal) ≤ 1 := CReal.ofRat_le_ofRat.mpr (by decide)
      have h := creal_add_le_add h01 h1
      rwa [CReal.zero_add] at h
    have hstep := creal_mul_le_mul_of_nonneg_right h1t3_nn hs_hi
    refine CReal.le_trans hstep ?_
    rw [CReal.mul_assoc]
    -- Show `(1 - t/3 + (2/45)*t^2) * (1 + t/3) <= 1`
    have hpoly_le : (1 - t * CReal.ofRat ((1 : RatQ) / 3) + t * t * CReal.ofRat ((2 : RatQ) / 45)) *
        (1 + t * CReal.ofRat ((1 : RatQ) / 3)) ≤ 1 := by
      have hgap_nn : (0 : CReal) ≤ t * t * CReal.ofRat ((1 : RatQ) / 135) * (CReal.ofRat 9 - CReal.ofRat 2 * t) := by
        have ht2_nn : (0 : CReal) ≤ t * t := by
          have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) ht_nn (CReal.le_refl 0) ht_nn
          rwa [CReal.zero_mul] at h
        have hf1 : (0 : CReal) ≤ t * t * CReal.ofRat ((1 : RatQ) / 135) := by
          have h := creal_mul_le_mul_of_nonneg_right
            (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 135)) ht2_nn
          rwa [CReal.zero_mul] at h
        have h2t : CReal.ofRat 2 * t ≤ CReal.ofRat 9 := by
          have h := creal_mul_le_mul_of_nonneg_left
            (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 2)) ht_le
          rw [← CReal.ofRat_mul] at h
          exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
        have hf2 : (0 : CReal) ≤ CReal.ofRat 9 - CReal.ofRat 2 * t := creal_sub_nonneg_iff.mpr h2t
        have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hf1 (CReal.le_refl 0) hf2
        rwa [CReal.zero_mul] at h
      have hid : (1 - t * CReal.ofRat ((1 : RatQ) / 3) + t * t * CReal.ofRat ((2 : RatQ) / 45)) *
            (1 + t * CReal.ofRat ((1 : RatQ) / 3)) +
            t * t * CReal.ofRat ((1 : RatQ) / 135) * (CReal.ofRat 9 - CReal.ofRat 2 * t) = 1 := by
        have hdiffsq : (1 - t * CReal.ofRat ((1 : RatQ) / 3)) * (1 + t * CReal.ofRat ((1 : RatQ) / 3)) =
            1 - t * t * CReal.ofRat ((1 : RatQ) / 9) := by
          rw [CReal.sub_mul, CReal.one_mul, CReal.mul_add, CReal.mul_one]
          have hsq : (t * CReal.ofRat ((1 : RatQ) / 3)) * (t * CReal.ofRat ((1 : RatQ) / 3)) =
              t * t * CReal.ofRat ((1 : RatQ) / 9) := by
            rw [CReal.mul_assoc t, CReal.mul_left_comm (CReal.ofRat ((1 : RatQ) / 3)) t,
                ← CReal.mul_assoc t t, ← CReal.ofRat_mul]
            apply congrArg (fun q => t * t * CReal.ofRat q); decide
          rw [hsq, CReal.sub_eq_add_neg, CReal.neg_add, ← CReal.add_assoc, CReal.add_assoc 1,
              CReal.add_neg_cancel, CReal.add_zero, ← CReal.sub_eq_add_neg]
        have hterm2 : (t * t * CReal.ofRat ((2 : RatQ) / 45)) * (1 + t * CReal.ofRat ((1 : RatQ) / 3)) =
            t * t * CReal.ofRat ((2 : RatQ) / 45) + t * t * t * CReal.ofRat ((2 : RatQ) / 135) := by
          rw [CReal.mul_add, CReal.mul_one]
          congr 1
          rw [CReal.mul_assoc (t * t), CReal.mul_left_comm (CReal.ofRat ((2 : RatQ) / 45)) t,
              ← CReal.mul_assoc (t * t) t, ← CReal.ofRat_mul]
          apply congrArg (fun q => t * t * t * CReal.ofRat q); decide
        have hgap : t * t * CReal.ofRat ((1 : RatQ) / 135) * (CReal.ofRat 9 - CReal.ofRat 2 * t) =
            t * t * CReal.ofRat ((9 : RatQ) / 135) - t * t * t * CReal.ofRat ((2 : RatQ) / 135) := by
          rw [CReal.mul_sub]
          congr 1
          · rw [CReal.mul_assoc, ← CReal.ofRat_mul]
            apply congrArg (fun q => t * t * CReal.ofRat q); decide
          · rw [CReal.mul_assoc (t * t), CReal.mul_left_comm (CReal.ofRat ((1 : RatQ) / 135)) (CReal.ofRat 2),
                ← CReal.mul_assoc (CReal.ofRat 2) (CReal.ofRat ((1 : RatQ) / 135)),
                ← CReal.ofRat_mul, CReal.mul_comm (CReal.ofRat ((2 : RatQ) * (1 / 135))) t,
                ← CReal.mul_assoc (t * t) t]
            apply congrArg (fun q => t * t * t * CReal.ofRat q); decide
        have hsum9 : t * t * CReal.ofRat ((2 : RatQ) / 45) + t * t * CReal.ofRat ((9 : RatQ) / 135) =
            t * t * CReal.ofRat ((1 : RatQ) / 9) := by
          rw [← CReal.mul_add, ← CReal.ofRat_add]
          apply congrArg (fun q => t * t * CReal.ofRat q); decide
        rw [CReal.add_mul, hdiffsq, hterm2, hgap]
        let A := t * t * CReal.ofRat ((1 : RatQ) / 9)
        let B := t * t * CReal.ofRat ((2 : RatQ) / 45)
        let C := t * t * CReal.ofRat ((9 : RatQ) / 135)
        let D := t * t * t * CReal.ofRat ((2 : RatQ) / 135)
        change ((1 - A) + (B + D)) + (C - D) = 1
        simp only [CReal.sub_eq_add_neg]
        rw [CReal.add_assoc (1 + -A) (B + D) (C + -D),
            CReal.add_assoc B D (C + -D), CReal.add_left_comm D C (-D),
            CReal.add_neg_cancel, CReal.add_zero]
        have hBC : B + C = A := hsum9
        rw [hBC, CReal.add_assoc 1 (-A) A, CReal.neg_add_cancel, CReal.add_zero]
      have hadd := creal_add_le_add
        (CReal.le_refl ((1 - t * CReal.ofRat ((1 : RatQ) / 3) + t * t * CReal.ofRat ((2 : RatQ) / 45)) *
          (1 + t * CReal.ofRat ((1 : RatQ) / 3)))) hgap_nn
      rw [CReal.add_zero, hid] at hadd
      exact hadd
    have hm := creal_mul_le_mul_of_nonneg_left ht_nn hpoly_le
    rwa [CReal.mul_one] at hm
  · -- Upper: `t * s^{-1} <= 1 + t * (3 - t)^{-1}`
    -- Multiply by `s > 0` and `(3 - t) > 0`: need `t * (3 - t) <= 3 * s`!
    apply creal_le_of_mul_pos_left hq2_pos hsin_sq_ge
    apply creal_le_of_mul_pos_left (by decide : (0 : RatQ) < 11 / 25) h3t_ge
    dsimp only [ratio, denomInv]
    have hL : (CReal.ofRat 3 - t) * (s * (t * crealInvPos s (((1 : RatQ) / 4) * (q * q)) hq2_pos)) =
        t * (CReal.ofRat 3 - t) := by
      rw [CReal.mul_left_comm s t, mul_crealInvPos hq2_pos hsin_sq_ge, CReal.mul_one, CReal.mul_comm]
    have hR : (CReal.ofRat 3 - t) * (s * (1 + t * crealInvPos (CReal.ofRat 3 - t) ((11 : RatQ) / 25) (by decide))) =
        CReal.ofRat 3 * s := by
      rw [CReal.mul_left_comm (CReal.ofRat 3 - t) s, CReal.mul_add, CReal.mul_one,
          CReal.mul_left_comm (CReal.ofRat 3 - t) t,
          mul_crealInvPos (by decide : (0 : RatQ) < 11 / 25) h3t_ge, CReal.mul_one,
          CReal.sub_add_cancel, CReal.mul_comm]
    rw [hL, hR]
    have h3s := creal_mul_le_mul_of_nonneg_left
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 3)) hs_lo
    refine CReal.le_trans ?_ h3s
    have heq : CReal.ofRat 3 * (t * (1 - t * CReal.ofRat ((1 : RatQ) / 3))) = t * (CReal.ofRat 3 - t) := by
      rw [CReal.mul_left_comm (CReal.ofRat 3) t, CReal.mul_sub, CReal.mul_one,
          CReal.mul_left_comm (CReal.ofRat 3) t, ← CReal.ofRat_mul]
      have h1 : (3 : RatQ) * (1 / 3) = 1 := by decide
      rw [h1]; change t * (CReal.ofRat 3 - t * 1) = _; rw [CReal.mul_one]
    rw [heq]; exact CReal.le_refl _

/-- Constructive `CReal` Riesz kernel `2 / (piCReal^2 * d^2)` for any `d >= 1`. -/
def rieszKernelCReal (d : Nat) (hd : 1 ≤ d) : CReal :=
  CReal.ofRat 2 * crealInvPos
    (piCReal * piCReal * CReal.ofRat (RatQ.ofNat (d * d)))
    ((49729 : RatQ) / 5041 * RatQ.ofNat (d * d))
    (RatQ.mul_pos (by decide) (RatQ.ofNat_pos (Nat.mul_pos hd hd)))

/-- Upgrade 22 (`steklov_riesz_archimedes_sandwich`):
    Unconditional `CReal` Archimedes envelope on the true Riesz kernel `2 / (piCReal^2 * d^2)`
    for EVERY `d >= 1` (zero rational `piQ` proxy hypothesis!):
      `49 / (242 * d^2)  <=  2 / (piCReal^2 * d^2)  <=  10082 / (49729 * d^2)`. -/
theorem creal_steklov_riesz_archimedes_sandwich (d : Nat) (hd : 1 ≤ d) :
    CReal.ofRat (49 / RatQ.ofNat (242 * d * d)) ≤ rieszKernelCReal d hd ∧
    rieszKernelCReal d hd ≤ CReal.ofRat (10082 / RatQ.ofNat (49729 * d * d)) := by
  have hpi := archimedes_piCReal_bracket
  have hpi_nn : (0 : CReal) ≤ piCReal :=
    CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 223 / 71)) hpi.1
  have hsq_lo : CReal.ofRat ((49729 : RatQ) / 5041) ≤ piCReal * piCReal := by
    have h := creal_mul_le_mul_of_nonneg (CReal.ofRat_le_ofRat.mpr (by decide)) hpi.1
      (CReal.ofRat_le_ofRat.mpr (by decide)) hpi.1
    rw [← CReal.ofRat_mul] at h
    exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide)) h
  have hsq_hi : piCReal * piCReal ≤ CReal.ofRat ((484 : RatQ) / 49) := by
    have h := creal_mul_le_mul_of_nonneg hpi_nn hpi.2 hpi_nn hpi.2
    rw [← CReal.ofRat_mul] at h
    exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
  have hdd_pos : (0 : RatQ) < RatQ.ofNat (d * d) := RatQ.ofNat_pos (Nat.mul_pos hd hd)
  have hdd_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.ofNat (d * d)) :=
    CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt hdd_pos)
  have hden_lo : CReal.ofRat ((49729 : RatQ) / 5041 * RatQ.ofNat (d * d)) ≤
      piCReal * piCReal * CReal.ofRat (RatQ.ofNat (d * d)) := by
    rw [CReal.ofRat_mul]
    exact creal_mul_le_mul_of_nonneg_right hdd_nn hsq_lo
  have hden_hi : piCReal * piCReal * CReal.ofRat (RatQ.ofNat (d * d)) ≤
      CReal.ofRat ((484 : RatQ) / 49 * RatQ.ofNat (d * d)) := by
    rw [CReal.ofRat_mul]
    exact creal_mul_le_mul_of_nonneg_right hdd_nn hsq_hi
  have hq_pos : 0 < (49729 : RatQ) / 5041 * RatQ.ofNat (d * d) := RatQ.mul_pos (by decide) hdd_pos
  have hden_ne : RatQ.ofNat (d * d) ≠ 0 := RatQ.ne_of_gt hdd_pos
  constructor
  · apply creal_le_of_mul_pos_left hq_pos hden_lo
    unfold rieszKernelCReal
    rw [CReal.mul_left_comm _ (CReal.ofRat 2), mul_crealInvPos hq_pos hden_lo, CReal.mul_one]
    have h49_nn : (0 : RatQ) ≤ 49 / RatQ.ofNat (242 * d * d) :=
      RatQ.le_of_lt (RatQ.div_pos (by decide : (0 : RatQ) < 49)
        (RatQ.ofNat_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 242) hd) hd)))
    have hstep := creal_mul_le_mul_of_nonneg_right (CReal.ofRat_le_ofRat.mpr h49_nn) hden_hi
    refine CReal.le_trans hstep ?_
    rw [← CReal.ofRat_mul]
    apply CReal.ofRat_le_ofRat.mpr
    have h242 : RatQ.ofNat (242 * d * d) = 242 * RatQ.ofNat (d * d) := by
      rw [Nat.mul_assoc, RatQ.ofNat_mul]; rfl
    rw [h242]
    have h2 : ((484 : RatQ) / 49 * RatQ.ofNat (d * d)) * (49 / (242 * RatQ.ofNat (d * d))) = 2 := by
      rw [← RatQ.mul_div_assoc, RatQ.mul_assoc ((484 : RatQ) / 49),
          RatQ.mul_comm (RatQ.ofNat (d * d)) 49, ← RatQ.mul_assoc ((484 : RatQ) / 49) 49]
      have h484 : ((484 : RatQ) / 49) * 49 = 484 := by decide
      rw [h484]
      apply ratQ_div_eq_of_eq_mul (RatQ.mul_ne_zero (by decide) hden_ne)
      rw [← RatQ.mul_assoc]
      have : (2 : RatQ) * 242 = 484 := by decide
      rw [this]
    rw [h2]; exact RatQ.le_refl 2
  · apply creal_le_of_mul_pos_left hq_pos hden_lo
    unfold rieszKernelCReal
    rw [CReal.mul_left_comm _ (CReal.ofRat 2), mul_crealInvPos hq_pos hden_lo, CReal.mul_one]
    have h10082_nn : (0 : RatQ) ≤ 10082 / RatQ.ofNat (49729 * d * d) :=
      RatQ.le_of_lt (RatQ.div_pos (by decide : (0 : RatQ) < 10082)
        (RatQ.ofNat_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 49729) hd) hd)))
    have hstep := creal_mul_le_mul_of_nonneg_right (CReal.ofRat_le_ofRat.mpr h10082_nn) hden_lo
    refine CReal.le_trans ?_ hstep
    rw [← CReal.ofRat_mul]
    apply CReal.ofRat_le_ofRat.mpr
    have h49729 : RatQ.ofNat (49729 * d * d) = 49729 * RatQ.ofNat (d * d) := by
      rw [Nat.mul_assoc, RatQ.ofNat_mul]; rfl
    rw [h49729]
    have h2 : ((49729 : RatQ) / 5041 * RatQ.ofNat (d * d)) * (10082 / (49729 * RatQ.ofNat (d * d))) = 2 := by
      rw [← RatQ.mul_div_assoc, RatQ.mul_assoc ((49729 : RatQ) / 5041),
          RatQ.mul_comm (RatQ.ofNat (d * d)) 10082, ← RatQ.mul_assoc ((49729 : RatQ) / 5041) 10082]
      have h10082 : ((49729 : RatQ) / 5041) * 10082 = 99458 := by decide
      rw [h10082]
      apply ratQ_div_eq_of_eq_mul (RatQ.mul_ne_zero (by decide) hden_ne)
      rw [← RatQ.mul_assoc]
      have : (2 : RatQ) * 49729 = 99458 := by decide
      rw [this]
    rw [h2]; exact RatQ.le_refl 2

/-- Upgrade 23 (`piSqOver8_eq_archimedes`):
    Unconditional `CReal` Archimedes bracket on true `piCReal^2 / 8`:
      `49729 / 40328  <=  piCReal^2 / 8  <=  121 / 98`! -/
theorem creal_piSqOver8_archimedes_bracket :
    CReal.ofRat ((49729 : RatQ) / 40328) ≤ piCReal * piCReal * CReal.ofRat ((1 : RatQ) / 8) ∧
    piCReal * piCReal * CReal.ofRat ((1 : RatQ) / 8) ≤ CReal.ofRat ((121 : RatQ) / 98) := by
  have hpi := archimedes_piCReal_bracket
  have hpi_nn : (0 : CReal) ≤ piCReal :=
    CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 223 / 71)) hpi.1
  constructor
  · have hsq := creal_mul_le_mul_of_nonneg (CReal.ofRat_le_ofRat.mpr (by decide)) hpi.1
      (CReal.ofRat_le_ofRat.mpr (by decide)) hpi.1
    have h8 := creal_mul_le_mul_of_nonneg_right
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 8)) hsq
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul] at h8
    exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide)) h8
  · have hsq := creal_mul_le_mul_of_nonneg hpi_nn hpi.2 hpi_nn hpi.2
    have h8 := creal_mul_le_mul_of_nonneg_right
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 8)) hsq
    rw [← CReal.ofRat_mul, ← CReal.ofRat_mul] at h8
    exact CReal.le_trans h8 (CReal.ofRat_le_ofRat.mpr (by decide))

/-- Upgrade 24 (`euler_odd_basel_archimedes_sandwich_all_K`):
    Unconditional `CReal` Euler odd-Basel Archimedes sandwich for ALL `K >= 1`,
    directly tied to true `piCReal^2 / 8`! -/
theorem creal_euler_odd_basel_archimedes_sandwich_all_K (K : Nat) (hK : 1 ≤ K) :
    CReal.lt (CReal.ofRat ((49729 : RatQ) / 40328) * (1 - CReal.ofRat (1 / RatQ.ofNat (2 * K))))
             (oddBaselPartialCReal K) ∧
    CReal.lt (oddBaselPartialCReal K) (CReal.ofRat ((121 : RatQ) / 98)) ∧
    CReal.ofRat ((49729 : RatQ) / 40328) ≤ piCReal * piCReal * CReal.ofRat ((1 : RatQ) / 8) ∧
    piCReal * piCReal * CReal.ofRat ((1 : RatQ) / 8) ≤ CReal.ofRat ((121 : RatQ) / 98) := by
  have hsrc := euler_odd_basel_archimedes_sandwich_all_K K hK
  have hlo := qRatToCReal_lt_of_qlt hsrc.1
  have hhi := qRatToCReal_lt_of_qlt hsrc.2
  rw [qRatToCReal_mul, qRatToCReal_sub, qRatToCReal_oddBaselPartial] at hlo
  rw [qRatToCReal_oddBaselPartial] at hhi
  have hpiLo : qRatToCReal piSqOver8Lo = CReal.ofRat ((49729 : RatQ) / 40328) := by
    unfold qRatToCReal piSqOver8Lo; exact congrArg CReal.ofRat (by decide)
  have hpiHi : qRatToCReal piSqOver8Hi = CReal.ofRat ((121 : RatQ) / 98) := by
    unfold qRatToCReal piSqOver8Hi; exact congrArg CReal.ofRat (by decide)
  have h1 : qRatToCReal (qofInt 1) = 1 := by
    unfold qRatToCReal qofInt; exact congrArg CReal.ofRat (by decide)
  have h2K : qRatToCReal ⟨1, 2 * K, by omega⟩ = CReal.ofRat (1 / RatQ.ofNat (2 * K)) := rfl
  rw [hpiLo, h1, h2K] at hlo
  rw [hpiHi] at hhi
  exact ⟨hlo, hhi, creal_piSqOver8_archimedes_bracket.1, creal_piSqOver8_archimedes_bracket.2⟩

/-- Upgrade 25 (`euler_odd_basel_archimedes_asymptotic_bracket`):
    Unconditional `CReal` asymptotic Archimedes capture for ALL `K >= 450`,
    directly tied to true `piCReal^2 / 8`! -/
theorem creal_euler_odd_basel_archimedes_asymptotic_bracket (K : Nat) (hK : 450 ≤ K) :
    CReal.lt (CReal.ofRat ((49729 : RatQ) / 40328)) (oddBaselPartialCReal K) ∧
    CReal.lt (oddBaselPartialCReal K) (CReal.ofRat ((121 : RatQ) / 98)) ∧
    CReal.ofRat ((49729 : RatQ) / 40328) ≤ piCReal * piCReal * CReal.ofRat ((1 : RatQ) / 8) ∧
    piCReal * piCReal * CReal.ofRat ((1 : RatQ) / 8) ≤ CReal.ofRat ((121 : RatQ) / 98) := by
  have hsrc := euler_odd_basel_archimedes_asymptotic_bracket K hK
  have hlo := qRatToCReal_lt_of_qlt hsrc.1
  have hhi := qRatToCReal_lt_of_qlt hsrc.2
  rw [qRatToCReal_oddBaselPartial] at hlo hhi
  have hpiLo : qRatToCReal piSqOver8Lo = CReal.ofRat ((49729 : RatQ) / 40328) := by
    unfold qRatToCReal piSqOver8Lo; exact congrArg CReal.ofRat (by decide)
  have hpiHi : qRatToCReal piSqOver8Hi = CReal.ofRat ((121 : RatQ) / 98) := by
    unfold qRatToCReal piSqOver8Hi; exact congrArg CReal.ofRat (by decide)
  rw [hpiLo] at hlo; rw [hpiHi] at hhi
  exact ⟨hlo, hhi, creal_piSqOver8_archimedes_bracket.1, creal_piSqOver8_archimedes_bracket.2⟩

private theorem creal_lt_add_lt {a b c d : CReal} (h1 : CReal.lt a b) (h2 : CReal.lt c d) :
    CReal.lt (a + c) (b + d) := by
  obtain ⟨e1, he1, hle1⟩ := h1
  obtain ⟨e2, he2, hle2⟩ := h2
  have he12 : 0 < e1 + e2 := by
    have h := RatQ.add_le_add_left (RatQ.le_of_lt he2) e1
    rw [RatQ.add_zero] at h
    exact RatQ.lt_of_lt_of_le he1 h
  refine ⟨e1 + e2, he12, ?_⟩
  have hsum := creal_add_le_add hle1 hle2
  rw [CReal.ofRat_add]
  have hL : (a + c) + (CReal.ofRat e1 + CReal.ofRat e2) = (a + CReal.ofRat e1) + (c + CReal.ofRat e2) := by
    rw [CReal.add_assoc, CReal.add_left_comm c (CReal.ofRat e1), ← CReal.add_assoc]
  rwa [hL]

private theorem crealSum_lt_of_pointwise (K : Nat) (hK : 1 ≤ K) (f g : Nat → CReal)
    (h : ∀ j : Nat, j < K → CReal.lt (f j) (g j)) :
    CReal.lt (crealSum K f) (crealSum K g) := by
  induction K with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hK)
  | succ k ih =>
    cases k with
    | zero =>
      simp only [crealSum, CReal.zero_add]
      exact h 0 (by omega)
    | succ m =>
      simp only [crealSum]
      exact creal_lt_add_lt (ih (by omega) (fun j hj => h j (by omega))) (h (m + 1) (by omega))

private theorem crealSum_add_const_one (K : Nat) (f : Nat → CReal) :
    crealSum K (fun j => f j + 1) = crealSum K f + CReal.ofRat (RatQ.ofNat K) := by
  induction K with
  | zero =>
    change 0 = 0 + CReal.ofRat (RatQ.ofNat 0)
    rw [CReal.zero_add]; rfl
  | succ k ih =>
    change crealSum k (fun j => f j + 1) + (f k + 1) =
      (crealSum k f + f k) + CReal.ofRat (RatQ.ofNat (k + 1))
    rw [ih, RatQ.ofNat_add k 1, CReal.ofRat_add]
    change (crealSum k f + CReal.ofRat (RatQ.ofNat k)) + (f k + 1) =
      (crealSum k f + f k) + (CReal.ofRat (RatQ.ofNat k) + 1)
    rw [CReal.add_assoc, CReal.add_left_comm (CReal.ofRat (RatQ.ofNat k)) (f k), ← CReal.add_assoc]

private theorem crealSum_congr (K : Nat) (f g : Nat → CReal) (h : ∀ j, j < K → f j = g j) :
    crealSum K f = crealSum K g := by
  induction K with
  | zero => rfl
  | succ k ih =>
    change crealSum k f + f k = crealSum k g + g k
    rw [ih (fun j hj => h j (by omega)), h k (by omega)]

/-- Upgrade 26 (`euler_odd_basel_sandwich_from_sum_rule`):
    Constructive `CReal` finite-sum Cauchy-Basel order lemma on real functions
    `cotSq, cscSq, invThetaSq : Nat -> CReal`! -/
theorem creal_euler_odd_basel_sandwich_from_sum_rule (K : Nat) (hK : 1 ≤ K)
    (cotSq cscSq invThetaSq : Nat → CReal)
    (hpyth : ∀ j : Nat, j < K → cscSq j = cotSq j + 1)
    (hlo : ∀ j : Nat, j < K → CReal.lt (cotSq j) (invThetaSq j))
    (hhi : ∀ j : Nat, j < K → CReal.lt (invThetaSq j) (cscSq j))
    (hsum : crealSum K cscSq = CReal.ofRat (RatQ.ofNat (2 * K * K))) :
    CReal.lt (CReal.ofRat (RatQ.ofInt (2 * (K : Int) * (K : Int) - (K : Int)))) (crealSum K invThetaSq) ∧
    CReal.lt (crealSum K invThetaSq) (CReal.ofRat (RatQ.ofNat (2 * K * K))) := by
  have hlt_lo := crealSum_lt_of_pointwise K hK cotSq invThetaSq hlo
  have hlt_hi := crealSum_lt_of_pointwise K hK invThetaSq cscSq hhi
  have hsum_cot : crealSum K cotSq = CReal.ofRat (RatQ.ofInt (2 * (K : Int) * (K : Int) - (K : Int))) := by
    have h1 : crealSum K cscSq = crealSum K cotSq + CReal.ofRat (RatQ.ofNat K) := by
      rw [crealSum_congr K cscSq (fun j => cotSq j + 1) hpyth, crealSum_add_const_one]
    rw [hsum] at h1
    have h2 := congrArg (fun t => t - CReal.ofRat (RatQ.ofNat K)) h1.symm
    rw [CReal.add_sub_cancel, ← CReal.ofRat_sub] at h2
    rw [h2]
    apply congrArg CReal.ofRat
    rw [RatQ.ofNat_eq_ofInt, RatQ.ofNat_eq_ofInt, ← RatQ.ofInt_sub]
    apply congrArg RatQ.ofInt
    simp only [Int.natCast_mul]; rfl
  rw [hsum_cot] at hlt_lo
  rw [hsum] at hlt_hi
  exact ⟨hlt_lo, hlt_hi⟩

/-- Upgrade 27 (`euler_odd_basel_order_lemma_n4_instance`):
    Unconditional `CReal` `N = 4` (`K = 1`) instantiation of the Cauchy-Basel order lemma
    directly on TRUE `piCReal` (zero `piQ` proxy hypothesis!), linking `oddCouplingCReal 2 _ 0 = 2`,
    `cot^2(pi/4) = 1`, and `(4 / piCReal)^2`:
      `1 < (4 / piCReal)^2 < 2`! -/
theorem creal_euler_odd_basel_order_lemma_n4_instance :
    let invTheta0 := CReal.ofRat 16 * crealInvPos (piCReal * piCReal) ((49729 : RatQ) / 5041) (by decide)
    CReal.lt 1 (crealSum 1 (fun _ => invTheta0)) ∧
    CReal.lt (crealSum 1 (fun _ => invTheta0)) 2 ∧
    oddCouplingCReal 2 (by omega) 0 = 2 := by
  intro invTheta0
  have hpi := archimedes_piCReal_bracket
  have hpi_nn : (0 : CReal) ≤ piCReal :=
    CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 223 / 71)) hpi.1
  have hsq_lo : CReal.ofRat ((49729 : RatQ) / 5041) ≤ piCReal * piCReal := by
    have h := creal_mul_le_mul_of_nonneg (CReal.ofRat_le_ofRat.mpr (by decide)) hpi.1
      (CReal.ofRat_le_ofRat.mpr (by decide)) hpi.1
    rw [← CReal.ofRat_mul] at h
    exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide)) h
  have hsq_hi : piCReal * piCReal ≤ CReal.ofRat ((484 : RatQ) / 49) := by
    have h := creal_mul_le_mul_of_nonneg hpi_nn hpi.2 hpi_nn hpi.2
    rw [← CReal.ofRat_mul] at h
    exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
  have hlo1 : CReal.lt 1 invTheta0 := by
    refine ⟨(1 : RatQ) / 2, by decide, ?_⟩
    apply creal_le_of_mul_pos_left (by decide : (0 : RatQ) < 49729 / 5041) hsq_lo
    dsimp only [invTheta0]
    rw [CReal.mul_left_comm _ (CReal.ofRat 16),
        mul_crealInvPos (by decide : (0 : RatQ) < 49729 / 5041) hsq_lo, CReal.mul_one]
    have h32 : (1 : CReal) + CReal.ofRat ((1 : RatQ) / 2) = CReal.ofRat ((3 : RatQ) / 2) := by
      change CReal.ofRat 1 + CReal.ofRat ((1 : RatQ) / 2) = _
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rw [h32]
    have hm := creal_mul_le_mul_of_nonneg_right
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 3 / 2)) hsq_hi
    rw [← CReal.ofRat_mul] at hm
    exact CReal.le_trans hm (CReal.ofRat_le_ofRat.mpr (by decide))
  have hhi2 : CReal.lt invTheta0 2 := by
    refine ⟨(1 : RatQ) / 4, by decide, ?_⟩
    apply creal_le_of_mul_pos_left (by decide : (0 : RatQ) < 49729 / 5041) hsq_lo
    dsimp only [invTheta0]
    rw [CReal.mul_add, CReal.mul_left_comm _ (CReal.ofRat 16),
        mul_crealInvPos (by decide : (0 : RatQ) < 49729 / 5041) hsq_lo, CReal.mul_one]
    -- Show `16 + pi^2 * (1/4) <= pi^2 * 2`, i.e., `16 <= pi^2 * (7/4)` (since `49729/5041 * 7/4 = 348103/20164 > 17 > 16`!)
    have hstep : CReal.ofRat 16 ≤ piCReal * piCReal * CReal.ofRat ((7 : RatQ) / 4) := by
      have hm := creal_mul_le_mul_of_nonneg_right
        (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 7 / 4)) hsq_lo
      rw [← CReal.ofRat_mul] at hm
      exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide)) hm
    have hadd := creal_add_le_add hstep (CReal.le_refl (piCReal * piCReal * CReal.ofRat ((1 : RatQ) / 4)))
    rw [← CReal.mul_add, ← CReal.ofRat_add] at hadd
    have h2 : (7 : RatQ) / 4 + 1 / 4 = 2 := by decide
    rwa [h2] at hadd
  have hsand := creal_euler_odd_basel_sandwich_from_sum_rule 1 (by omega)
    (fun _ => 1) (fun j => oddCouplingCReal 2 (by omega) j) (fun _ => invTheta0)
    (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; rw [creal_ring_n4_exact.1.1]
      change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide))
    (fun _ _ => hlo1)
    (fun j hj => by
      have hj0 : j = 0 := by omega
      subst hj0; rw [creal_ring_n4_exact.1.1]; exact hhi2)
    (by
      change crealSum 1 (fun j => oddCouplingCReal 2 (by omega) j) = CReal.ofRat (RatQ.ofNat 2)
      simp only [crealSum, CReal.zero_add, creal_ring_n4_exact.1.1]; rfl)
  exact ⟨hsand.1, hsand.2, creal_ring_n4_exact.1.1⟩

/-- Upgrade 28 (`nonvacuity_steklov_envelope`):
    Constructive `CReal` non-vacuity witness tying true `archimedes_piCReal_bracket`,
    `creal_steklov_riesz_archimedes_sandwich` at `d = 1`, `creal_piSqOver8_archimedes_bracket`,
    and `creal_euler_odd_basel_archimedes_sandwich_all_K` at `K = 4`! -/
theorem creal_nonvacuity_steklov_envelope :
    CReal.ofRat ((223 : RatQ) / 71) ≤ piCReal ∧
    piCReal ≤ CReal.ofRat ((22 : RatQ) / 7) ∧
    CReal.ofRat ((49 : RatQ) / 242) ≤ rieszKernelCReal 1 (by omega) ∧
    rieszKernelCReal 1 (by omega) ≤ CReal.ofRat ((10082 : RatQ) / 49729) ∧
    CReal.lt (CReal.ofRat ((49729 : RatQ) / 40328) * (1 - CReal.ofRat ((1 : RatQ) / 8))) (oddBaselPartialCReal 4) ∧
    CReal.lt (oddBaselPartialCReal 4) (CReal.ofRat ((121 : RatQ) / 98)) := by
  have hr1 := creal_steklov_riesz_archimedes_sandwich 1 (by omega)
  have hb4 := creal_euler_odd_basel_archimedes_sandwich_all_K 4 (by omega)
  refine ⟨archimedes_piCReal_bracket.1, archimedes_piCReal_bracket.2, ?_, ?_, ?_, hb4.2.1⟩
  · have h : (49 : RatQ) / RatQ.ofNat (242 * 1 * 1) = (49 : RatQ) / 242 := by decide
    rw [← h]; exact hr1.1
  · have h : (10082 : RatQ) / RatQ.ofNat (49729 * 1 * 1) = (10082 : RatQ) / 49729 := by decide
    rw [← h]; exact hr1.2
  · have h : (1 : RatQ) / RatQ.ofNat (2 * 4) = (1 : RatQ) / 8 := by decide
    rw [← h]; exact hb4.1

end SchurLatticeUpgrade.Schur
