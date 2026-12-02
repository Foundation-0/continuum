/-
SPDX-License-Identifier: MIT
SchurLatticeUpgrade/LatticeUpgrade.lean

Unconditional Pure-Init Constructive `CReal` Upgrade of `LatticeIsotropy`:
  1. Constructive injective & order-preserving ring embeddings of `LatticeIsotropy.ZPhi` and
     `LatticeIsotropy.ZPhiSqrt2` into `TrigCReal.CReal` via `embedZPhi` / `embedZPhiSqrt2`,
     bridging cleared polynomial evaluators (`evalClearedZPhi`, `evalClearedS2`, `chebC`)
     directly to `TrigCReal.isRealPiRational_implies_evalClearedPolyRing_zero`.
  2. Exact constructive `CReal` angles `alphaNnV120 = pi/5`, `thetaPackV120 = pi/10`,
     `thetaCovV120 = arccos(phi^2 / (2*sqrt(2)))`, `thetaPackV600 = arccos(sqrt(3)*phi / (2*sqrt(2)))`,
     and `thetaCovV720 = arccos(sqrt(v720CosSqNum / 604))`, with exact `V120`/`V600` complementarity
     `thetaCovV120 + thetaPackV600 = pi / 6` via `cosCReal_inj_on_0_pi`.
  3. Complete 1-to-1 unconditional `CReal` upgrade of all 16 pi-defect, geometry, and chamber
     covering theorems across `ChebyshevObstruction`, `V120Geometry`, and `V720Covering`
     (zero Niven-bridge caveats, zero unverified transcendental gaps).

Axioms used: `[propext, Quot.sound]` only (zero `Classical.choice`, zero `sorryAx`, zero Mathlib).
-/

import TrigCReal
import LatticeIsotropy
import SchurLatticeUpgrade.CRealComplexCore

namespace SchurLatticeUpgrade.Lattice

open TrigCReal
open LatticeIsotropy
open SchurLatticeUpgrade.Core

/-! ### Part 1: Constructive Injective & Order-Preserving `ZPhi` / `ZPhiSqrt2` Embeddings -/

/-- Exact embedding of `LatticeIsotropy.ZPhi` into `CReal` via `TrigCReal.embedZPhi`. -/
def embedLatticeZPhi (x : ZPhi) : CReal :=
  embedZPhi (x.a, x.b)

/-- Exact embedding of `LatticeIsotropy.ZPhiSqrt2` into `CReal` via `TrigCReal.embedZPhiSqrt2`. -/
def embedLatticeS2 (x : ZPhiSqrt2) : CReal :=
  embedZPhiSqrt2 ((x.u.a, x.u.b), (x.v.a, x.v.b))

theorem embedLatticeZPhi_ofInt (m : Int) :
    embedLatticeZPhi (ZPhi.ofInt m) = CReal.ofRat (RatQ.ofInt m) :=
  embedZPhi_ofInt m

theorem embedLatticeZPhi_zero : embedLatticeZPhi 0 = 0 := embedZPhi_ofInt 0

theorem embedLatticeZPhi_one : embedLatticeZPhi 1 = 1 := embedZPhi_ofInt 1

theorem embedLatticeZPhi_phi : embedLatticeZPhi ZPhi.phi = phiCReal := by
  unfold embedLatticeZPhi embedZPhi ZPhi.phi
  change (0 : CReal) + 1 * phiCReal = phiCReal
  rw [CReal.one_mul, CReal.zero_add]

theorem embedLatticeZPhi_add (x y : ZPhi) :
    embedLatticeZPhi (x + y) = embedLatticeZPhi x + embedLatticeZPhi y :=
  embedZPhi_add (x.a, x.b) (y.a, y.b)

theorem embedLatticeZPhi_neg (x : ZPhi) :
    embedLatticeZPhi (-x) = -(embedLatticeZPhi x) :=
  embedZPhi_neg (x.a, x.b)

theorem embedLatticeZPhi_sub (x y : ZPhi) :
    embedLatticeZPhi (x - y) = embedLatticeZPhi x - embedLatticeZPhi y :=
  embedZPhi_sub (x.a, x.b) (y.a, y.b)

theorem embedLatticeZPhi_mul (x y : ZPhi) :
    embedLatticeZPhi (x * y) = embedLatticeZPhi x * embedLatticeZPhi y :=
  embedZPhi_mul (x.a, x.b) (y.a, y.b)

theorem embedLatticeZPhi_injective {x y : ZPhi} (h : embedLatticeZPhi x = embedLatticeZPhi y) : x = y := by
  have hp := embedZPhi_injective h
  cases x; cases y
  injection hp with ha hb
  subst ha; subst hb; rfl

theorem embedLatticeZPhi_phiSq : embedLatticeZPhi ZPhi.phiSq = phiCReal * phiCReal := by
  have h : ZPhi.phiSq = ZPhi.phi * ZPhi.phi := by decide
  rw [h, embedLatticeZPhi_mul, embedLatticeZPhi_phi]

theorem embedLatticeZPhi_phiInv : embedLatticeZPhi ZPhi.phiInv = phiCReal - 1 := by
  have h : ZPhi.phiInv = ZPhi.phi - 1 := by decide
  rw [h, embedLatticeZPhi_sub, embedLatticeZPhi_phi, embedLatticeZPhi_one]

theorem embedLatticeZPhi_phiInvSq : embedLatticeZPhi ZPhi.phiInvSq = CReal.ofRat 2 - phiCReal := by
  have h : ZPhi.phiInvSq = ZPhi.ofInt 2 - ZPhi.phi := by decide
  rw [h, embedLatticeZPhi_sub, embedLatticeZPhi_ofInt, embedLatticeZPhi_phi]; rfl

private theorem ratQ_ofInt_le_ofInt_lattice {a b : Int} (h : a ≤ b) : RatQ.ofInt a ≤ RatQ.ofInt b := by
  change a * (1 : Nat) ≤ b * (1 : Nat); omega

theorem embedLatticeZPhi_nonneg {x : ZPhi} (hx : ZPhi.nonneg x) : (0 : CReal) ≤ embedLatticeZPhi x := by
  apply creal_nonneg_of_mul_nonneg_cancel_left (c := (2 : RatQ)) (by decide)
  have h2 : CReal.ofRat 2 * embedLatticeZPhi x =
      CReal.ofRat (RatQ.ofInt x.X) + CReal.ofRat (RatQ.ofInt x.Y) * sqrt5CReal := by
    change 2 * embedZPhi (x.a, x.b) = _
    rw [two_mul_embedZPhi (x.a, x.b)]
    rfl
  rw [h2]
  rcases hx with ⟨hX, hY⟩ | ⟨hX, hY, hsq⟩ | ⟨hX, hY, hsq⟩
  · have hx0 : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt x.X) :=
      CReal.ofRat_le_ofRat.mpr (ratQ_ofInt_le_ofInt_lattice hX)
    have hy0 : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt x.Y) * sqrt5CReal := by
      have h := creal_mul_le_mul_of_nonneg_right sqrt5CReal_nonneg
        (CReal.ofRat_le_ofRat.mpr (ratQ_ofInt_le_ofInt_lattice hY))
      change (0 : CReal) * sqrt5CReal ≤ _ at h
      rwa [CReal.zero_mul] at h
    have hsum := creal_add_le_add hx0 hy0
    rwa [CReal.zero_add] at hsum
  · have hA_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt (-x.Y)) * sqrt5CReal := by
      have h := creal_mul_le_mul_of_nonneg_right sqrt5CReal_nonneg
        (CReal.ofRat_le_ofRat.mpr (ratQ_ofInt_le_ofInt_lattice (by omega : 0 ≤ -x.Y)))
      change (0 : CReal) * sqrt5CReal ≤ _ at h
      rwa [CReal.zero_mul] at h
    have hB_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt x.X) :=
      CReal.ofRat_le_ofRat.mpr (ratQ_ofInt_le_ofInt_lattice hX)
    have hAsq : (CReal.ofRat (RatQ.ofInt (-x.Y)) * sqrt5CReal) *
        (CReal.ofRat (RatQ.ofInt (-x.Y)) * sqrt5CReal) =
        CReal.ofRat (RatQ.ofInt (5 * (x.Y * x.Y))) := by
      rw [CReal.mul_assoc, CReal.mul_left_comm sqrt5CReal (CReal.ofRat (RatQ.ofInt (-x.Y))),
          ← CReal.mul_assoc (CReal.ofRat (RatQ.ofInt (-x.Y))), sqrt5CReal_sq,
          ← CReal.ofRat_mul, CReal.mul_comm _ (5 : CReal)]
      change CReal.ofRat 5 * CReal.ofRat _ = _
      rw [← CReal.ofRat_mul, ← RatQ.ofInt_mul]
      have h5 : (5 : RatQ) = RatQ.ofInt 5 := by decide
      rw [h5, ← RatQ.ofInt_mul]
      apply congrArg (fun z => CReal.ofRat (RatQ.ofInt z))
      rw [Int.neg_mul_neg]
    have hBsq : CReal.ofRat (RatQ.ofInt x.X) * CReal.ofRat (RatQ.ofInt x.X) =
        CReal.ofRat (RatQ.ofInt (x.X * x.X)) := by
      rw [← CReal.ofRat_mul, ← RatQ.ofInt_mul]
    have hle := creal_le_of_sq_le_of_nonneg hA_nn hB_nn
      (by rw [hAsq, hBsq]; exact CReal.ofRat_le_ofRat.mpr (ratQ_ofInt_le_ofInt_lattice hsq))
    have hneg : CReal.ofRat (RatQ.ofInt (-x.Y)) * sqrt5CReal = -(CReal.ofRat (RatQ.ofInt x.Y) * sqrt5CReal) := by
      rw [RatQ.ofInt_neg, CReal.ofRat_neg, CReal.neg_mul]
    rw [hneg] at hle
    have hadd := creal_add_le_add hle (CReal.le_refl (CReal.ofRat (RatQ.ofInt x.Y) * sqrt5CReal))
    rwa [CReal.neg_add_cancel] at hadd
  · have hA_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt (-x.X)) :=
      CReal.ofRat_le_ofRat.mpr (ratQ_ofInt_le_ofInt_lattice (by omega : 0 ≤ -x.X))
    have hB_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.ofInt x.Y) * sqrt5CReal := by
      have h := creal_mul_le_mul_of_nonneg_right sqrt5CReal_nonneg
        (CReal.ofRat_le_ofRat.mpr (ratQ_ofInt_le_ofInt_lattice hY))
      change (0 : CReal) * sqrt5CReal ≤ _ at h
      rwa [CReal.zero_mul] at h
    have hAsq : CReal.ofRat (RatQ.ofInt (-x.X)) * CReal.ofRat (RatQ.ofInt (-x.X)) =
        CReal.ofRat (RatQ.ofInt (x.X * x.X)) := by
      rw [← CReal.ofRat_mul, ← RatQ.ofInt_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have hBsq : (CReal.ofRat (RatQ.ofInt x.Y) * sqrt5CReal) *
        (CReal.ofRat (RatQ.ofInt x.Y) * sqrt5CReal) =
        CReal.ofRat (RatQ.ofInt (5 * (x.Y * x.Y))) := by
      rw [CReal.mul_assoc, CReal.mul_left_comm sqrt5CReal (CReal.ofRat (RatQ.ofInt x.Y)),
          ← CReal.mul_assoc (CReal.ofRat (RatQ.ofInt x.Y)), sqrt5CReal_sq,
          ← CReal.ofRat_mul, CReal.mul_comm _ (5 : CReal)]
      change CReal.ofRat 5 * CReal.ofRat _ = _
      rw [← CReal.ofRat_mul, ← RatQ.ofInt_mul]
      have h5 : (5 : RatQ) = RatQ.ofInt 5 := by decide
      rw [h5, ← RatQ.ofInt_mul]
    have hle := creal_le_of_sq_le_of_nonneg hA_nn hB_nn
      (by rw [hAsq, hBsq]; exact CReal.ofRat_le_ofRat.mpr (ratQ_ofInt_le_ofInt_lattice hsq))
    rw [RatQ.ofInt_neg, CReal.ofRat_neg] at hle
    have hadd := creal_add_le_add (CReal.le_refl (CReal.ofRat (RatQ.ofInt x.X))) hle
    rwa [CReal.add_neg_cancel] at hadd

theorem embedLatticeZPhi_le {x y : ZPhi} (h : ZPhi.le x y) :
    embedLatticeZPhi x ≤ embedLatticeZPhi y := by
  have hnn := embedLatticeZPhi_nonneg h
  rw [embedLatticeZPhi_sub] at hnn
  exact creal_sub_nonneg_iff.mp hnn

theorem embedLatticeS2_ofInt (m : Int) :
    embedLatticeS2 (ZPhiSqrt2.ofInt m) = CReal.ofRat (RatQ.ofInt m) :=
  embedZPhiSqrt2_ofInt m

theorem embedLatticeS2_zero : embedLatticeS2 0 = 0 := embedZPhiSqrt2_ofInt 0

theorem embedLatticeS2_one : embedLatticeS2 1 = 1 := embedZPhiSqrt2_ofInt 1

theorem embedLatticeS2_add (x y : ZPhiSqrt2) :
    embedLatticeS2 (x + y) = embedLatticeS2 x + embedLatticeS2 y :=
  embedZPhiSqrt2_add ((x.u.a, x.u.b), (x.v.a, x.v.b)) ((y.u.a, y.u.b), (y.v.a, y.v.b))

theorem embedLatticeS2_neg (x : ZPhiSqrt2) :
    embedLatticeS2 (-x) = -(embedLatticeS2 x) :=
  embedZPhiSqrt2_neg ((x.u.a, x.u.b), (x.v.a, x.v.b))

theorem embedLatticeS2_sub (x y : ZPhiSqrt2) :
    embedLatticeS2 (x - y) = embedLatticeS2 x - embedLatticeS2 y :=
  embedZPhiSqrt2_sub ((x.u.a, x.u.b), (x.v.a, x.v.b)) ((y.u.a, y.u.b), (y.v.a, y.v.b))

theorem embedLatticeS2_mul (x y : ZPhiSqrt2) :
    embedLatticeS2 (x * y) = embedLatticeS2 x * embedLatticeS2 y :=
  embedZPhiSqrt2_mul ((x.u.a, x.u.b), (x.v.a, x.v.b)) ((y.u.a, y.u.b), (y.v.a, y.v.b))

theorem embedLatticeS2_injective {x y : ZPhiSqrt2} (h : embedLatticeS2 x = embedLatticeS2 y) : x = y := by
  have hp := embedZPhiSqrt2_injective h
  cases x with | mk xu xv =>
  cases y with | mk yu yv =>
  cases xu; cases xv; cases yu; cases yv
  injection hp with hu hv
  injection hu with hua hub
  injection hv with hva hvb
  subst hua; subst hub; subst hva; subst hvb; rfl

theorem embedLatticeS2_nonneg {x : ZPhiSqrt2} (hx : ZPhiSqrt2.nonneg x) : (0 : CReal) ≤ embedLatticeS2 x := by
  change (0 : CReal) ≤ embedLatticeZPhi x.u + embedLatticeZPhi x.v * sqrt2CReal
  rcases hx with ⟨hu, hv⟩ | ⟨hu, hv, hsq⟩ | ⟨hu, hv, hsq⟩
  · have hu0 := embedLatticeZPhi_nonneg hu
    have hv0 : (0 : CReal) ≤ embedLatticeZPhi x.v * sqrt2CReal := by
      have h := creal_mul_le_mul_of_nonneg_right sqrt2CReal_nonneg (embedLatticeZPhi_nonneg hv)
      rwa [CReal.zero_mul] at h
    have hsum := creal_add_le_add hu0 hv0
    rwa [CReal.zero_add] at hsum
  · have hvn : ZPhi.nonneg (-x.v) := by
      have h := hv.1
      have hzs : (0 : ZPhi) - x.v = -x.v := by cases x.v; apply ZPhi.ext <;> simp <;> omega
      rwa [hzs] at h
    have hA_nn : (0 : CReal) ≤ embedLatticeZPhi (-x.v) * sqrt2CReal := by
      have h := creal_mul_le_mul_of_nonneg_right sqrt2CReal_nonneg (embedLatticeZPhi_nonneg hvn)
      rwa [CReal.zero_mul] at h
    have hB_nn : (0 : CReal) ≤ embedLatticeZPhi x.u := embedLatticeZPhi_nonneg hu
    have hAsq : (embedLatticeZPhi (-x.v) * sqrt2CReal) * (embedLatticeZPhi (-x.v) * sqrt2CReal) =
        embedLatticeZPhi (ZPhi.ofInt 2 * (x.v * x.v)) := by
      rw [embedLatticeZPhi_neg, CReal.neg_mul, CReal.neg_mul, CReal.mul_neg, CReal.neg_neg,
          CReal.mul_assoc, CReal.mul_left_comm sqrt2CReal (embedLatticeZPhi x.v),
          ← CReal.mul_assoc (embedLatticeZPhi x.v), sqrt2CReal_sq, CReal.mul_comm _ (2 : CReal),
          embedLatticeZPhi_mul, embedLatticeZPhi_ofInt, embedLatticeZPhi_mul]; rfl
    have hBsq : embedLatticeZPhi x.u * embedLatticeZPhi x.u = embedLatticeZPhi (x.u * x.u) :=
      (embedLatticeZPhi_mul x.u x.u).symm
    have hle := creal_le_of_sq_le_of_nonneg hA_nn hB_nn (by rw [hAsq, hBsq]; exact embedLatticeZPhi_le hsq)
    rw [embedLatticeZPhi_neg, CReal.neg_mul] at hle
    have hadd := creal_add_le_add hle (CReal.le_refl (embedLatticeZPhi x.v * sqrt2CReal))
    rwa [CReal.neg_add_cancel] at hadd
  · have hun : ZPhi.nonneg (-x.u) := by
      have h := hu.1
      have hzs : (0 : ZPhi) - x.u = -x.u := by cases x.u; apply ZPhi.ext <;> simp <;> omega
      rwa [hzs] at h
    have hA_nn : (0 : CReal) ≤ embedLatticeZPhi (-x.u) := embedLatticeZPhi_nonneg hun
    have hB_nn : (0 : CReal) ≤ embedLatticeZPhi x.v * sqrt2CReal := by
      have h := creal_mul_le_mul_of_nonneg_right sqrt2CReal_nonneg (embedLatticeZPhi_nonneg hv)
      rwa [CReal.zero_mul] at h
    have hAsq : embedLatticeZPhi (-x.u) * embedLatticeZPhi (-x.u) = embedLatticeZPhi (x.u * x.u) := by
      rw [embedLatticeZPhi_neg, CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, embedLatticeZPhi_mul]
    have hBsq : (embedLatticeZPhi x.v * sqrt2CReal) * (embedLatticeZPhi x.v * sqrt2CReal) =
        embedLatticeZPhi (ZPhi.ofInt 2 * (x.v * x.v)) := by
      rw [CReal.mul_assoc, CReal.mul_left_comm sqrt2CReal (embedLatticeZPhi x.v),
          ← CReal.mul_assoc (embedLatticeZPhi x.v), sqrt2CReal_sq, CReal.mul_comm _ (2 : CReal),
          embedLatticeZPhi_mul, embedLatticeZPhi_ofInt, embedLatticeZPhi_mul]; rfl
    have hle := creal_le_of_sq_le_of_nonneg hA_nn hB_nn (by rw [hAsq, hBsq]; exact embedLatticeZPhi_le hsq)
    rw [embedLatticeZPhi_neg] at hle
    have hadd := creal_add_le_add (CReal.le_refl (embedLatticeZPhi x.u)) hle
    rwa [CReal.add_neg_cancel] at hadd

theorem embedLatticeS2_le {x y : ZPhiSqrt2} (h : ZPhiSqrt2.le x y) :
    embedLatticeS2 x ≤ embedLatticeS2 y := by
  have hnn := embedLatticeS2_nonneg h
  rw [embedLatticeS2_sub] at hnn
  exact creal_sub_nonneg_iff.mp hnn

/-- `TrigCReal.RingEmbed` instance for `LatticeIsotropy.ZPhi`. -/
def latticeZPhiRingEmbed : RingEmbed ZPhi where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  ofInt := ZPhi.ofInt
  toCReal := embedLatticeZPhi
  map_zero := embedLatticeZPhi_zero
  map_one := embedLatticeZPhi_one
  map_add := embedLatticeZPhi_add
  map_sub := embedLatticeZPhi_sub
  map_mul := embedLatticeZPhi_mul
  map_ofInt := embedLatticeZPhi_ofInt
  injective := embedLatticeZPhi_injective

/-- `TrigCReal.RingEmbed` instance for `LatticeIsotropy.ZPhiSqrt2`. -/
def latticeS2RingEmbed : RingEmbed ZPhiSqrt2 where
  zero := 0
  one := 1
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  ofInt := ZPhiSqrt2.ofInt
  toCReal := embedLatticeS2
  map_zero := embedLatticeS2_zero
  map_one := embedLatticeS2_one
  map_add := embedLatticeS2_add
  map_sub := embedLatticeS2_sub
  map_mul := embedLatticeS2_mul
  map_ofInt := embedLatticeS2_ofInt
  injective := embedLatticeS2_injective

/-! ### Part 2: Exact Polynomial Bridge (`chebC` = `chebPolyC`, `evalClearedZPhi`/`S2` = `evalClearedPolyRing`) -/

theorem polySub_eq_polySubC (P Q : List Int) : polySub P Q = polySubC P Q := by
  induction P generalizing Q with
  | nil =>
    induction Q with
    | nil => rfl
    | cons b bs ihq => simp only [polySub, polySubC, ihq]
  | cons a as ih =>
    cases Q with
    | nil => rfl
    | cons b bs => simp only [polySub, polySubC, ih]

theorem chebC_eq_chebPolyC (n : Nat) : chebC n = chebPolyC n := by
  refine Nat.strongRecOn n ?_
  intro k ih
  match k with
  | 0 => rfl
  | 1 => rfl
  | m + 2 =>
    simp only [chebC, chebPolyC, polyShift]
    rw [ih (m + 1) (by omega), ih m (by omega), polySub_eq_polySubC]

private theorem intPow_eq_pow (d : Int) (n : Nat) : intPow d n = d ^ n := by
  induction n with
  | zero => rw [intPow, Int.pow_zero]
  | succ k ih => rw [intPow, Int.pow_succ, ih, Int.mul_comm]

private theorem zphiPow_eq_powRing (x : ZPhi) (n : Nat) : zphiPow x n = powRing latticeZPhiRingEmbed x n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change x * zphiPow x k = powRing latticeZPhiRingEmbed x k * x
    rw [ih, ZPhi.mul_comm]

private theorem s2Pow_eq_powRing (x : ZPhiSqrt2) (n : Nat) : s2Pow x n = powRing latticeS2RingEmbed x n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change x * s2Pow x k = powRing latticeS2RingEmbed x k * x
    rw [ih, ZPhiSqrt2.mul_comm]

theorem evalClearedZPhi_eq_evalClearedPolyRing (P : List Int) (num : ZPhi) (den : Int) :
    evalClearedZPhi P num den = evalClearedPolyRing latticeZPhiRingEmbed P num den := by
  suffices ∀ (L : List Int) (k : Nat),
      evalClearedZPhiAux L k num den = evalClearedPolyRingAux latticeZPhiRingEmbed L k num den from this P 0
  intro L
  induction L with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro k
    change ZPhi.ofInt (c * intPow den cs.length) * zphiPow num k + evalClearedZPhiAux cs (k + 1) num den =
      ZPhi.ofInt (c * den ^ cs.length) * powRing latticeZPhiRingEmbed num k +
        evalClearedPolyRingAux latticeZPhiRingEmbed cs (k + 1) num den
    rw [intPow_eq_pow, zphiPow_eq_powRing, ih (k + 1)]

theorem evalClearedS2_eq_evalClearedPolyRing (P : List Int) (num : ZPhiSqrt2) (den : Int) :
    evalClearedS2 P num den = evalClearedPolyRing latticeS2RingEmbed P num den := by
  suffices ∀ (L : List Int) (k : Nat),
      evalClearedS2Aux L k num den = evalClearedPolyRingAux latticeS2RingEmbed L k num den from this P 0
  intro L
  induction L with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro k
    change ZPhiSqrt2.ofInt (c * intPow den cs.length) * s2Pow num k + evalClearedS2Aux cs (k + 1) num den =
      ZPhiSqrt2.ofInt (c * den ^ cs.length) * powRing latticeS2RingEmbed num k +
        evalClearedPolyRingAux latticeS2RingEmbed cs (k + 1) num den
    rw [intPow_eq_pow, s2Pow_eq_powRing, ih (k + 1)]

/-! ### Part 3: Constructive Quadratic Pseudo-Division & Arbitrary-Angle Quadratic `pi`-Defect -/

/-- Exact constructive quadratic pseudo-division by `[c0, c1, c2]` (`c2 != 0`):
    returns `(k, Q, r0, r1)` such that `c2^k * P = [c0, c1, c2] * Q + [r0, r1]` in `Z[t]`. -/
private def quadPseudoDiv (c0 c1 c2 : Int) : List Int → Nat × List Int × Int × Int
  | [] => (0, [], 0, 0)
  | [a] => (0, [], a, 0)
  | [a, b] => (0, [], a, b)
  | a :: rest =>
    let (k, Q, u, v) := quadPseudoDiv c0 c1 c2 rest
    (k + 1, v :: polyScale c2 Q, c2 ^ (k + 1) * a - c0 * v, c2 * u - c1 * v)

private theorem evalPolyCReal_polyAdd (A B : List Int) (t : CReal) :
    evalPolyCReal (polyAdd A B) t = evalPolyCReal A t + evalPolyCReal B t := by
  induction A generalizing B with
  | nil =>
    simp only [polyAdd, evalPolyCReal, CReal.zero_add]
  | cons a as ih =>
    cases B with
    | nil => simp only [polyAdd, evalPolyCReal, CReal.add_zero]
    | cons b bs =>
      simp only [polyAdd, evalPolyCReal, ih bs, RatQ.ofInt_add, CReal.ofRat_add, CReal.mul_add]
      rw [CReal.add_assoc, CReal.add_left_comm (CReal.ofRat (RatQ.ofInt b)) (t * evalPolyCReal as t),
          ← CReal.add_assoc]

private theorem evalPolyCReal_polyScale (m : Int) (P : List Int) (t : CReal) :
    evalPolyCReal (polyScale m P) t = CReal.ofRat (RatQ.ofInt m) * evalPolyCReal P t := by
  induction P with
  | nil => simp only [polyScale, List.map_nil, evalPolyCReal, CReal.mul_zero]
  | cons a as ih =>
    change CReal.ofRat (RatQ.ofInt (m * a)) + t * evalPolyCReal (polyScale m as) t =
      CReal.ofRat (RatQ.ofInt m) * (CReal.ofRat (RatQ.ofInt a) + t * evalPolyCReal as t)
    rw [ih, RatQ.ofInt_mul, CReal.ofRat_mul, CReal.mul_add, CReal.mul_left_comm t (CReal.ofRat (RatQ.ofInt m))]

private theorem quadPseudoDiv_spec (c0 c1 c2 : Int) (P : List Int) :
    let res := quadPseudoDiv c0 c1 c2 P
    let k := res.1
    let Q := res.2.1
    let r0 := res.2.2.1
    let r1 := res.2.2.2
    (∀ i : Nat, polyCoeff (polyScale (c2 ^ k) P) i =
      polyCoeff (polyAdd (polyMul [c0, c1, c2] Q) [r0, r1]) i) ∧
    (evalPolyCReal (polyScale (c2 ^ k) P) =
      fun t => evalPolyCReal [c0, c1, c2] t * evalPolyCReal Q t +
        (CReal.ofRat (RatQ.ofInt r0) + t * CReal.ofRat (RatQ.ofInt r1))) := by
  induction P with
  | nil =>
    refine ⟨fun i => ?_, funext fun t => ?_⟩
    · simp only [quadPseudoDiv, polyScale, List.map_nil, polyMul, polyAdd, polyShift]
      cases i with
      | zero => simp [polyCoeff]
      | succ j => cases j with
        | zero => simp [polyCoeff]
        | succ k => cases k <;> simp [polyCoeff]
    · simp only [quadPseudoDiv, polyScale, List.map_nil, evalPolyCReal, CReal.mul_zero, CReal.add_zero]
      change (0 : CReal) = (0 : CReal) + ((0 : CReal) + t * (0 : CReal))
      rw [CReal.mul_zero, CReal.add_zero, CReal.add_zero]
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨fun i => ?_, funext fun t => ?_⟩
      · simp only [quadPseudoDiv, Int.pow_zero, polyScale, List.map_cons, List.map_nil, Int.one_mul,
                   polyMul, polyAdd, polyShift]
        cases i with
        | zero => simp [polyCoeff]
        | succ j => cases j with
          | zero => simp [polyCoeff]
          | succ k => cases k <;> simp [polyCoeff]
      · simp only [quadPseudoDiv, Int.pow_zero, polyScale, List.map_cons, List.map_nil, Int.one_mul,
                   evalPolyCReal, CReal.mul_zero, CReal.add_zero, CReal.zero_add]
        have h0 : CReal.ofRat (RatQ.ofInt 0) = 0 := rfl
        rw [h0, CReal.mul_zero, CReal.add_zero]
    | cons b rest' =>
      cases rest' with
      | nil =>
        refine ⟨fun i => ?_, funext fun t => ?_⟩
        · simp only [quadPseudoDiv, Int.pow_zero, polyScale, List.map_cons, List.map_nil, Int.one_mul,
                     polyMul, polyAdd, polyShift]
          cases i with
          | zero => simp [polyCoeff]
          | succ j => cases j with
            | zero => simp [polyCoeff]
            | succ k => cases k <;> simp [polyCoeff]
        · simp only [quadPseudoDiv, Int.pow_zero, polyScale, List.map_cons, List.map_nil, Int.one_mul,
                     evalPolyCReal, CReal.mul_zero, CReal.add_zero, CReal.zero_add]
      | cons d rest'' =>
        obtain ⟨ih_c, ih_e⟩ := ih
        let res := quadPseudoDiv c0 c1 c2 (b :: d :: rest'')
        let k := res.1
        let Q := res.2.1
        let u := res.2.2.1
        let v := res.2.2.2
        have hih_c : ∀ i : Nat, polyCoeff (polyScale (c2 ^ k) (b :: d :: rest'')) i =
            polyCoeff (polyAdd (polyMul [c0, c1, c2] Q) [u, v]) i := ih_c
        have hih_e : evalPolyCReal (polyScale (c2 ^ k) (b :: d :: rest'')) =
            fun t => evalPolyCReal [c0, c1, c2] t * evalPolyCReal Q t +
              (CReal.ofRat (RatQ.ofInt u) + t * CReal.ofRat (RatQ.ofInt v)) := ih_e
        have hzero : ∀ n : Nat, polyCoeff [0] n = 0 := fun n => by cases n <;> rfl
        have hstep_c : ∀ i : Nat,
            polyCoeff (polyScale (c2 ^ (k + 1)) (a :: b :: d :: rest'')) i =
            polyCoeff (polyAdd (polyMul [c0, c1, c2] (v :: polyScale c2 Q))
              [c2 ^ (k + 1) * a - c0 * v, c2 * u - c1 * v]) i := by
          intro i
          have hmul_c : ∀ (Q' : List Int) (m : Nat),
              polyCoeff (polyMul [c0, c1, c2] Q') m =
                c0 * polyCoeff Q' m +
                (if m = 0 then 0 else c1 * polyCoeff Q' (m - 1)) +
                (if m < 2 then 0 else c2 * polyCoeff Q' (m - 2)) := by
            intro Q' m
            cases m with
            | zero =>
              simp only [polyMul, polyShift, polyCoeff_polyAdd, polyCoeff_polyScale, polyCoeff, ↓reduceIte]
              omega
            | succ m1 =>
              cases m1 with
              | zero =>
                have hne : ¬ ((0 : Nat) + 1 = 0) := by omega
                have hlt : (0 : Nat) + 1 < 2 := by omega
                simp only [polyMul, polyShift, polyCoeff_polyAdd, polyCoeff_polyScale, polyCoeff,
                           hne, hlt, ↓reduceIte, Nat.add_sub_cancel]
                omega
              | succ m2 =>
                have hlt : ¬ (m2 + 2 < 2) := by omega
                have hne : ¬ (m2 + 2 = 0) := by omega
                have hs1 : m2 + 2 - 1 = m2 + 1 := by omega
                have hs2 : m2 + 2 - 2 = m2 := by omega
                simp only [polyMul, polyShift, polyCoeff_polyAdd, polyCoeff_polyScale, polyCoeff, hzero,
                           hlt, hne, ↓reduceIte, hs1, hs2]
                omega
          rw [polyCoeff_polyScale, polyCoeff_polyAdd, hmul_c]
          cases i with
          | zero =>
            simp only [polyCoeff, ↓reduceIte, Int.add_zero]
            omega
          | succ i1 =>
            have hih_i1 := hih_c i1
            rw [polyCoeff_polyScale, polyCoeff_polyAdd, hmul_c] at hih_i1
            cases i1 with
            | zero =>
              simp only [polyCoeff, ↓reduceIte, Int.add_zero, Nat.sub_self, Nat.reduceLT,
                         polyCoeff_polyScale] at hih_i1 ⊢
              rw [Int.pow_succ, Int.mul_comm (c2 ^ k) c2, Int.mul_assoc, hih_i1, Int.mul_add]
              have hc : c2 * (c0 * polyCoeff Q 0) = c0 * (c2 * polyCoeff Q 0) := by ac_rfl
              rw [hc]; omega
            | succ i2 =>
              have hlt : ¬ (i2 + 2 < 2) := by omega
              have hne : ¬ (i2 + 2 = 0) := by omega
              have hs1 : i2 + 2 - 1 = i2 + 1 := by omega
              have hs2 : i2 + 2 - 2 = i2 := by omega
              simp only [polyCoeff, hlt, hne, ↓reduceIte, hs1, hs2]
              have hsc : ∀ j, polyCoeff (polyScale c2 Q) j = c2 * polyCoeff Q j := fun j => polyCoeff_polyScale c2 Q j
              rw [hsc (i2 + 1)]
              cases i2 with
              | zero =>
                have hne0 : ¬ ((0 : Nat) + 1 = 0) := by omega
                have hlt0 : (0 : Nat) + 1 < 2 := by omega
                simp only [polyCoeff, hne0, hlt0, ↓reduceIte, Nat.sub_self, Int.add_zero] at hih_i1 ⊢
                rw [Int.pow_succ, Int.mul_comm (c2 ^ k) c2, Int.mul_assoc, hih_i1, Int.mul_add, Int.mul_add]
                have e1 : c2 * (c0 * polyCoeff Q 1) = c0 * (c2 * polyCoeff Q 1) := by ac_rfl
                have e2 : c2 * (c1 * polyCoeff Q 0) = c1 * (c2 * polyCoeff Q 0) := by ac_rfl
                rw [hsc 0, e1, e2]
              | succ i3 =>
                have hlt2 : ¬ (i3 + 2 < 2) := by omega
                have hne2 : ¬ (i3 + 2 = 0) := by omega
                have hsub1 : i3 + 2 - 1 = i3 + 1 := by omega
                have hsub2 : i3 + 2 - 2 = i3 := by omega
                simp only [polyCoeff, hlt2, hne2, ↓reduceIte, hsub1, hsub2, Int.add_zero] at hih_i1 ⊢
                rw [Int.pow_succ, Int.mul_comm (c2 ^ k) c2, Int.mul_assoc, hih_i1, Int.mul_add, Int.mul_add,
                    hsc (i3 + 1), hsc i3]
                have e1 : c2 * (c0 * polyCoeff Q (i3 + 2)) = c0 * (c2 * polyCoeff Q (i3 + 2)) := by ac_rfl
                have e2 : c2 * (c1 * polyCoeff Q (i3 + 1)) = c1 * (c2 * polyCoeff Q (i3 + 1)) := by ac_rfl
                rw [e1, e2]
        refine ⟨hstep_c, funext fun t => ?_⟩
        have hih_t := congrFun hih_e t
        change evalPolyCReal (polyScale (c2 ^ (k + 1)) (a :: b :: d :: rest'')) t =
          evalPolyCReal [c0, c1, c2] t * evalPolyCReal (v :: polyScale c2 Q) t +
            (CReal.ofRat (RatQ.ofInt (c2 ^ (k + 1) * a - c0 * v)) + t * CReal.ofRat (RatQ.ofInt (c2 * u - c1 * v)))
        rw [evalPolyCReal_polyScale, evalPolyCReal, CReal.mul_add]
        have hpow : CReal.ofRat (RatQ.ofInt (c2 ^ (k + 1))) =
            CReal.ofRat (RatQ.ofInt c2) * CReal.ofRat (RatQ.ofInt (c2 ^ k)) := by
          rw [Int.pow_succ, Int.mul_comm, RatQ.ofInt_mul, CReal.ofRat_mul]
        have h2 : CReal.ofRat (RatQ.ofInt (c2 ^ (k + 1))) * (t * evalPolyCReal (b :: d :: rest'') t) =
            CReal.ofRat (RatQ.ofInt c2) * (t * evalPolyCReal (polyScale (c2 ^ k) (b :: d :: rest'')) t) := by
          rw [hpow, evalPolyCReal_polyScale, CReal.mul_assoc (CReal.ofRat (RatQ.ofInt c2)),
              CReal.mul_left_comm (CReal.ofRat (RatQ.ofInt (c2 ^ k))) t]
        rw [h2, hih_t]
        let C0 := CReal.ofRat (RatQ.ofInt c0)
        let C1 := CReal.ofRat (RatQ.ofInt c1)
        let C2 := CReal.ofRat (RatQ.ofInt c2)
        let A := CReal.ofRat (RatQ.ofInt (c2 ^ (k + 1))) * CReal.ofRat (RatQ.ofInt a)
        let U := CReal.ofRat (RatQ.ofInt u)
        let V := CReal.ofRat (RatQ.ofInt v)
        let Qt := evalPolyCReal Q t
        let F := evalPolyCReal [c0, c1, c2] t
        have hrhs_q : evalPolyCReal (v :: polyScale c2 Q) t = V + t * (C2 * Qt) := by
          rw [evalPolyCReal, evalPolyCReal_polyScale]
        have hrem0 : CReal.ofRat (RatQ.ofInt (c2 ^ (k + 1) * a - c0 * v)) = A - C0 * V := by
          rw [RatQ.ofInt_sub, RatQ.ofInt_mul, RatQ.ofInt_mul, CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_mul]
        have hrem1 : t * CReal.ofRat (RatQ.ofInt (c2 * u - c1 * v)) = t * (C2 * U) - t * (C1 * V) := by
          rw [RatQ.ofInt_sub, RatQ.ofInt_mul, RatQ.ofInt_mul, CReal.ofRat_sub, CReal.ofRat_mul, CReal.ofRat_mul,
              CReal.mul_sub]
        rw [hrhs_q, hrem0, hrem1, CReal.mul_add F, CReal.mul_add t, CReal.mul_add t,
            CReal.mul_add C2, CReal.mul_add C2]
        change A + (C2 * (t * (F * Qt)) + (C2 * (t * U) + C2 * (t * (t * V)))) =
          (F * V + F * (t * (C2 * Qt))) + ((A - C0 * V) + (t * (C2 * U) - t * (C1 * V)))
        have hQterm : C2 * (t * (F * Qt)) = F * (t * (C2 * Qt)) := by
          rw [CReal.mul_left_comm C2 t, CReal.mul_left_comm C2 F, CReal.mul_left_comm t F]
        have hUterm : C2 * (t * U) = t * (C2 * U) := CReal.mul_left_comm C2 t U
        have hFV : F * V = C0 * V + (t * (C1 * V) + C2 * (t * (t * V))) := by
          have hFdef : F = C0 + t * (C1 + t * C2) := by
            dsimp only [F, C0, C1, C2]
            simp only [evalPolyCReal, CReal.mul_zero, CReal.add_zero]
          rw [hFdef, CReal.add_mul, CReal.mul_assoc t, CReal.add_mul, CReal.mul_assoc t,
              CReal.mul_add t, CReal.mul_left_comm t C2 V, CReal.mul_left_comm t C2 (t * V)]
        rw [hQterm, hUterm, hFV]
        let X1 := F * (t * (C2 * Qt))
        let X2 := t * (C2 * U)
        let X3 := C2 * (t * (t * V))
        let Y0 := C0 * V
        let Y1 := t * (C1 * V)
        change A + (X1 + (X2 + X3)) = ((Y0 + (Y1 + X3)) + X1) + ((A - Y0) + (X2 - Y1))
        simp only [CReal.sub_eq_add_neg]
        -- Cancel `Y0 + -Y0` and `Y1 + -Y1`:
        have hcancel : ∀ a x1 x2 x3 y0 y1 : CReal,
            a + (x1 + (x2 + x3)) = ((y0 + (y1 + x3)) + x1) + ((a + -y0) + (x2 + -y1)) := by
          intro a x1 x2 x3 y0 y1
          have h1 : (y0 + (y1 + x3)) + x1 = (y0 + y1) + (x1 + x3) := by
            rw [← CReal.add_assoc y0 y1 x3, CReal.add_assoc (y0 + y1) x3 x1, CReal.add_comm x3 x1]
          have h2 : (a + -y0) + (x2 + -y1) = (a + x2) + (-y0 + -y1) := by
            rw [CReal.add_assoc a (-y0), CReal.add_left_comm (-y0) x2 (-y1), ← CReal.add_assoc a x2]
          calc a + (x1 + (x2 + x3))
              = a + (x2 + (x1 + x3)) := by rw [CReal.add_left_comm x1 x2 x3]
            _ = (a + x2) + (x1 + x3) := (CReal.add_assoc a x2 (x1 + x3)).symm
            _ = 0 + ((a + x2) + (x1 + x3)) := (CReal.zero_add _).symm
            _ = ((y0 + y1) + (-y0 + -y1)) + ((a + x2) + (x1 + x3)) := by
                  rw [← CReal.neg_add y0 y1, CReal.add_neg_cancel]
            _ = (y0 + y1) + ((-y0 + -y1) + ((a + x2) + (x1 + x3))) := CReal.add_assoc _ _ _
            _ = (y0 + y1) + ((x1 + x3) + ((a + x2) + (-y0 + -y1))) := by
                  rw [CReal.add_comm (-y0 + -y1) ((a + x2) + (x1 + x3)),
                      CReal.add_assoc (a + x2) (x1 + x3),
                      CReal.add_left_comm (a + x2) (x1 + x3)]
            _ = ((y0 + y1) + (x1 + x3)) + ((a + x2) + (-y0 + -y1)) := (CReal.add_assoc _ _ _).symm
            _ = ((y0 + (y1 + x3)) + x1) + ((a + -y0) + (x2 + -y1)) := by rw [← h1, ← h2]
        exact hcancel A X1 X2 X3 Y0 Y1

/-- Universal constructive theorem: if `4*t^2 + b*t - 11 = 0` (`b in {2, -2}`) at `t = 2*cosCReal θ`,
    then `¬ IsRealPiRational θ`! Directly reuses `LatticeIsotropy`'s Gauss-Lemma non-integrality theorems. -/
private theorem quad_4_pm2_neg11_irrational_over_pi (b : Int) (hb : b = 2 ∨ b = -2)
    (hnonint : ∀ (P : List Int) (d : Nat), IsMonic P d → ∀ (m : Nat), 0 < m → ∀ Q : List Int,
      polyScale (m : Int) P ≠ polyMul [-11, b, 4] Q)
    (θ : CReal)
    (hroot : CReal.ofRat 4 * (2 * cosCReal θ) * (2 * cosCReal θ) +
             CReal.ofRat (RatQ.ofInt b) * (2 * cosCReal θ) - CReal.ofRat 11 = 0) :
    ¬ IsRealPiRational θ := by
  intro hpi
  obtain ⟨d, hd, hcheb⟩ := isRealPiRational_implies_cheb2_eq_two hpi
  let y := 2 * cosCReal θ
  let P := polySub (chebC d) [2]
  have hPmonic : IsMonic P d := chebC_sub_const_monic d hd 2
  have hPeval : evalPolyCReal P y = 0 := by
    dsimp only [P]
    rw [chebC_eq_chebPolyC, polySub_eq_polySubC, evalPolyCReal_polySubC, evalPolyCReal_chebPolyC, hcheb]
    have h2 : evalPolyCReal [2] y = 2 := by simp only [evalPolyCReal, CReal.mul_zero, CReal.add_zero]; rfl
    rw [h2, CReal.sub_self]
  have hQeval : evalPolyCReal [-11, b, 4] y = 0 := by
    simp only [evalPolyCReal, CReal.mul_zero, CReal.add_zero, CReal.mul_add]
    have h4 : CReal.ofRat (RatQ.ofInt 4) = CReal.ofRat 4 := congrArg CReal.ofRat (by decide)
    have h11 : CReal.ofRat (RatQ.ofInt (-11)) = -(CReal.ofRat 11) := by
      rw [← CReal.ofRat_neg]; exact congrArg CReal.ofRat (by decide)
    rw [h4, h11]
    have hre : -(CReal.ofRat 11) + (y * CReal.ofRat (RatQ.ofInt b) + y * (y * CReal.ofRat 4)) =
        CReal.ofRat 4 * y * y + CReal.ofRat (RatQ.ofInt b) * y - CReal.ofRat 11 := by
      rw [CReal.mul_comm y (CReal.ofRat (RatQ.ofInt b)),
          CReal.mul_comm y (CReal.ofRat 4), ← CReal.mul_assoc y (CReal.ofRat 4) y,
          CReal.mul_comm y (CReal.ofRat 4),
          CReal.add_comm (CReal.ofRat (RatQ.ofInt b) * y),
          CReal.add_comm (-(CReal.ofRat 11)), ← CReal.sub_eq_add_neg]
    rw [hre]; exact hroot
  let res := quadPseudoDiv (-11) b 4 P
  let k := res.1
  let Q := res.2.1
  let r0 := res.2.2.1
  let r1 := res.2.2.2
  have ⟨hspec_c, hspec_e⟩ := quadPseudoDiv_spec (-11) b 4 P
  have hev := congrFun hspec_e y
  rw [evalPolyCReal_polyScale, hPeval, CReal.mul_zero, hQeval, CReal.zero_mul, CReal.zero_add] at hev
  -- `0 = r0 + y * r1`, so `r1 * y = -r0`
  by_cases hr1 : r1 = 0
  · have hr0 : r0 = 0 := by
      have hr1z : CReal.ofRat (RatQ.ofInt r1) = 0 := by rw [hr1]; rfl
      rw [hr1z, CReal.mul_zero, CReal.add_zero] at hev
      exact RatQ.ofInt_inj (CReal.ofRat_injective hev.symm)
    -- Show `polyScale (4^k) P = polyMul [-11, b, 4] Q` contradicts `hnonint`!
    -- Trim trailing zeros from `Q` so exact list equality holds!
    have hcoeff : ∀ i : Nat, polyCoeff (polyScale (4 ^ k) P) i = polyCoeff (polyMul [-11, b, 4] Q) i := by
      intro i
      have hi := hspec_c i
      rw [polyCoeff_polyAdd] at hi
      have hrem0 : polyCoeff [r0, r1] i = 0 := by
        rw [hr0, hr1]
        cases i with
        | zero => rfl
        | succ j => cases j <;> rfl
      rw [hrem0, Int.add_zero] at hi
      exact hi
    -- Note `polyMul [-11, b, 4] Q` has degree `d` (leading coeff `4^k ≠ 0`), so strip trailing zeros from `Q`
    -- to obtain `Q'` of length `d - 1` (since `d >= 1` and `polyCoeff (polyScale (4^k) P) d = 4^k != 0`, in fact `d >= 2`)!
    have h4k_pos : 0 < 4 ^ k := Nat.pow_pos (by decide)
    have h4k_int : ((4 ^ k : Nat) : Int) = (4 : Int) ^ k := by
      induction k with
      | zero => rfl
      | succ m ih => rw [Nat.pow_succ, Int.natCast_mul, ih, Int.pow_succ]; rfl
    have hdeg_le : ∀ j, d < j → polyCoeff (polyMul [-11, b, 4] Q) j = 0 := by
      intro j hj
      rw [← hcoeff j, polyCoeff_polyScale, polyCoeff_out_of_bounds (by have := hPmonic.1; omega), Int.mul_zero]
    have hQ_trim : ∃ Q' : List Int, Q'.length + 2 = d + 1 ∧ 1 ≤ Q'.length ∧
        ∀ i : Nat, polyCoeff (polyMul [-11, b, 4] Q') i = polyCoeff (polyMul [-11, b, 4] Q) i := by
      -- Prove every coefficient of `Q` at index `j >= d - 1` is 0 by descending induction!
      have hQ_zero_above : ∀ m : Nat, ∀ j : Nat, d ≤ j + 1 → Q.length ≤ j + m → polyCoeff Q j = 0 := by
        intro m
        induction m with
        | zero => intro j _ hj; exact polyCoeff_out_of_bounds (by omega)
        | succ m' ih =>
          intro j hj hlen
          have htop : polyCoeff (polyMul [-11, b, 4] Q) (j + 2) = 0 := hdeg_le (j + 2) (by omega)
          have hmul_c : polyCoeff (polyMul [-11, b, 4] Q) (j + 2) =
              (-11) * polyCoeff Q (j + 2) + b * polyCoeff Q (j + 1) + 4 * polyCoeff Q j := by
            have hzero : ∀ n : Nat, polyCoeff [0] n = 0 := fun n => by cases n <;> rfl
            simp only [polyMul, polyShift, polyCoeff_polyAdd, polyCoeff_polyScale, polyCoeff, hzero]
            omega
          rw [hmul_c, ih (j + 2) (by omega) (by omega), ih (j + 1) (by omega) (by omega)] at htop
          omega
      have hd2 : 2 ≤ d := by
        by_cases hd1 : d = 1
        · have htop : polyCoeff (polyScale (4 ^ k) P) 1 = 4 ^ k := by
            rw [polyCoeff_polyScale, ← hd1, hPmonic.2, Int.mul_one]
          rw [hcoeff 1] at htop
          have hmul1 : polyCoeff (polyMul [-11, b, 4] Q) 1 = (-11) * polyCoeff Q 1 + b * polyCoeff Q 0 := by
            simp only [polyMul, polyCoeff_polyAdd, polyCoeff_polyScale, polyShift, polyCoeff, Int.add_zero]
          have hq0 : polyCoeff Q 0 = 0 := hQ_zero_above Q.length 0 (by omega) (by omega)
          have hq1 : polyCoeff Q 1 = 0 := hQ_zero_above Q.length 1 (by omega) (by omega)
          rw [hmul1, hq0, hq1] at htop
          have h4k_ne : (4 : Int) ^ k ≠ 0 := by rw [← h4k_int]; omega
          exact False.elim (h4k_ne (by omega))
        · omega
      let Q' := List.ofFn (fun i : Fin (d - 1) => polyCoeff Q i.1)
      have hQ'_len : Q'.length = d - 1 := List.length_ofFn
      have hQ'_coeff : ∀ j : Nat, polyCoeff Q' j = polyCoeff Q j := by
        have haux : ∀ (n : Nat) (f : Fin n → Int) (j : Nat),
            polyCoeff (List.ofFn f) j = if h : j < n then f ⟨j, h⟩ else 0 := by
          intro n
          induction n with
          | zero => intro f j; cases j <;> rfl
          | succ n' ihn =>
            intro f j
            rw [List.ofFn_succ]
            cases j with
            | zero => rfl
            | succ j' =>
              simp only [polyCoeff, ihn]
              by_cases hlt : j' < n'
              · have hlt2 : j' + 1 < n' + 1 := by omega
                simp only [hlt, hlt2, ↓reduceDIte]; rfl
              · have hlt2 : ¬ (j' + 1 < n' + 1) := by omega
                simp only [hlt, hlt2, ↓reduceDIte]
        intro j
        dsimp only [Q']
        rw [haux]
        by_cases hj : j < d - 1
        · simp only [hj, ↓reduceDIte]
        · simp only [hj, ↓reduceDIte]
          exact (hQ_zero_above Q.length j (by omega) (by omega)).symm
      refine ⟨Q', by omega, by omega, fun i => ?_⟩
      cases i with
      | zero => simp only [polyMul, polyCoeff_polyAdd, polyCoeff_polyScale, polyShift, polyCoeff, hQ'_coeff]
      | succ i1 =>
        cases i1 with
        | zero => simp only [polyMul, polyCoeff_polyAdd, polyCoeff_polyScale, polyShift, polyCoeff, hQ'_coeff]
        | succ i2 => simp only [polyMul, polyCoeff_polyAdd, polyCoeff_polyScale, polyShift, polyCoeff, hQ'_coeff]
    obtain ⟨Q', hQ'len, hQ'pos, hQ'c⟩ := hQ_trim
    have hmul_len : (polyMul [-11, b, 4] Q').length = d + 1 := by
      have hlen_add : ∀ A B : List Int, (polyAdd A B).length = max A.length B.length := by
        intro A; induction A with
        | nil => intro B; change B.length = max 0 B.length; omega
        | cons x xs ihA => intro B; cases B with
          | nil => change (x :: xs).length = max (x :: xs).length 0; omega
          | cons y ys =>
            change ((x + y) :: polyAdd xs ys).length = max (x :: xs).length (y :: ys).length
            simp only [List.length_cons, ihA ys]; omega
      have hlen_scale : ∀ (m : Int) (A : List Int), (polyScale m A).length = A.length :=
        fun _ _ => List.length_map _
      simp only [polyMul, polyShift, hlen_add, hlen_scale, List.length_cons, List.length_nil]
      omega
    have hlist_eq : polyScale ((4 ^ k : Nat) : Int) P = polyMul [-11, b, 4] Q' := by
      have hext : ∀ A B : List Int, A.length = B.length → (∀ i, polyCoeff A i = polyCoeff B i) → A = B := by
        intro A; induction A with
        | nil =>
          intro B hlen _
          cases B with
          | nil => rfl
          | cons _ _ => exact False.elim (Nat.noConfusion hlen)
        | cons x xs ihA =>
          intro B hlen hc
          cases B with
          | nil => exact False.elim (Nat.noConfusion hlen)
          | cons y ys =>
            have hxy : x = y := hc 0
            have htl : xs = ys := ihA ys (Nat.succ.inj hlen) (fun i => hc (i + 1))
            rw [hxy, htl]
      apply hext
      · simp only [polyScale, List.length_map, hPmonic.1, hmul_len]
      · intro i; rw [h4k_int, hcoeff i, hQ'c i]
    exact hnonint P d hPmonic (4 ^ k) h4k_pos Q' hlist_eq
  · -- `r1 ≠ 0`: `y = -r0 / r1` gives `(4*r0 ∓ r1)^2 = 5 * (3*r1)^2`, contradicting `notSquareInt_five`!
    have hry : CReal.ofRat (RatQ.ofInt r1) * y = CReal.ofRat (RatQ.ofInt (-r0)) := by
      have h1 := congrArg (fun t => t - CReal.ofRat (RatQ.ofInt r0)) hev.symm
      rw [CReal.zero_sub, CReal.add_comm (CReal.ofRat (RatQ.ofInt r0)), CReal.add_sub_cancel,
          CReal.mul_comm y] at h1
      rwa [RatQ.ofInt_neg, CReal.ofRat_neg]
    have hmul := congrArg (fun t => CReal.ofRat (RatQ.ofInt r1) * CReal.ofRat (RatQ.ofInt r1) * t) hroot
    rw [CReal.mul_zero, CReal.mul_sub, CReal.mul_add] at hmul
    have ht1 : CReal.ofRat (RatQ.ofInt r1) * CReal.ofRat (RatQ.ofInt r1) * (CReal.ofRat 4 * y * y) =
        CReal.ofRat (RatQ.ofInt (4 * r0 * r0)) := by
      have hre : CReal.ofRat (RatQ.ofInt r1) * CReal.ofRat (RatQ.ofInt r1) * (CReal.ofRat 4 * y * y) =
          CReal.ofRat 4 * ((CReal.ofRat (RatQ.ofInt r1) * y) * (CReal.ofRat (RatQ.ofInt r1) * y)) := by
        let R := CReal.ofRat (RatQ.ofInt r1)
        let F := CReal.ofRat 4
        change R * R * (F * y * y) = F * ((R * y) * (R * y))
        calc R * R * (F * y * y)
            = F * (R * R * (y * y)) := by
                rw [CReal.mul_assoc F y y, CReal.mul_left_comm (R * R) F (y * y)]
          _ = F * ((R * y) * (R * y)) := by
                apply congrArg (F * ·)
                rw [CReal.mul_assoc R R (y * y), CReal.mul_left_comm R y y, ← CReal.mul_assoc R y]
      rw [hre, hry, ← CReal.ofRat_mul, ← CReal.ofRat_mul, ← RatQ.ofInt_mul]
      have h4 : (4 : RatQ) = RatQ.ofInt 4 := by decide
      rw [h4, ← RatQ.ofInt_mul]
      apply congrArg (fun z => CReal.ofRat (RatQ.ofInt z))
      rw [Int.neg_mul_neg, Int.mul_assoc]
    have ht2 : CReal.ofRat (RatQ.ofInt r1) * CReal.ofRat (RatQ.ofInt r1) * (CReal.ofRat (RatQ.ofInt b) * y) =
        CReal.ofRat (RatQ.ofInt (-(b * r0 * r1))) := by
      have hre : CReal.ofRat (RatQ.ofInt r1) * CReal.ofRat (RatQ.ofInt r1) * (CReal.ofRat (RatQ.ofInt b) * y) =
          CReal.ofRat (RatQ.ofInt b) * (CReal.ofRat (RatQ.ofInt r1) * (CReal.ofRat (RatQ.ofInt r1) * y)) := by
        let R := CReal.ofRat (RatQ.ofInt r1)
        let B := CReal.ofRat (RatQ.ofInt b)
        change R * R * (B * y) = B * (R * (R * y))
        rw [CReal.mul_left_comm (R * R) B y, CReal.mul_assoc R R y]
      rw [hre, hry, ← CReal.ofRat_mul, ← CReal.ofRat_mul, ← RatQ.ofInt_mul, ← RatQ.ofInt_mul]
      apply congrArg (fun z => CReal.ofRat (RatQ.ofInt z))
      rw [Int.mul_neg, Int.mul_neg, Int.mul_comm r1 r0, Int.mul_assoc]
    have ht3 : CReal.ofRat (RatQ.ofInt r1) * CReal.ofRat (RatQ.ofInt r1) * CReal.ofRat 11 =
        CReal.ofRat (RatQ.ofInt (11 * r1 * r1)) := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← RatQ.ofInt_mul]
      have h11 : (11 : RatQ) = RatQ.ofInt 11 := by decide
      rw [h11, ← RatQ.ofInt_mul]
      apply congrArg (fun z => CReal.ofRat (RatQ.ofInt z))
      rw [Int.mul_comm (r1 * r1) 11, Int.mul_assoc]
    rw [ht1, ht2, ht3, ← CReal.ofRat_add, ← CReal.ofRat_sub, ← RatQ.ofInt_add, ← RatQ.ofInt_sub] at hmul
    have hint : 4 * r0 * r0 + -(b * r0 * r1) - 11 * r1 * r1 = 0 :=
      RatQ.ofInt_inj (CReal.ofRat_injective hmul)
    rcases hb with rfl | rfl
    · have hsq5 : (4 * r0 - r1) * (4 * r0 - r1) = 5 * ((3 * r1) * (3 * r1)) := by
        have e1 : (4 * r0 - r1) * (4 * r0 - r1) = 16 * (r0 * r0) - 8 * (r0 * r1) + r1 * r1 := by
          simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg]
          have a1 : 4 * r0 * (4 * r0) = 16 * (r0 * r0) := by
            have : (4 : Int) * 4 = 16 := rfl
            calc 4 * r0 * (4 * r0) = (4 * 4) * (r0 * r0) := by ac_rfl
              _ = 16 * (r0 * r0) := by rw [this]
          have a2 : 4 * r0 * r1 = 4 * (r0 * r1) := Int.mul_assoc 4 r0 r1
          have a3 : r1 * (4 * r0) = 4 * (r0 * r1) := by ac_rfl
          omega
        have e2 : 5 * ((3 * r1) * (3 * r1)) = 45 * (r1 * r1) := by
          have : (5 : Int) * (3 * 3) = 45 := rfl
          calc 5 * ((3 * r1) * (3 * r1)) = (5 * (3 * 3)) * (r1 * r1) := by ac_rfl
            _ = 45 * (r1 * r1) := by rw [this]
        have h4 : 4 * r0 * r0 = 4 * (r0 * r0) := Int.mul_assoc 4 r0 r0
        have h2 : 2 * r0 * r1 = 2 * (r0 * r1) := Int.mul_assoc 2 r0 r1
        have h11 : 11 * r1 * r1 = 11 * (r1 * r1) := Int.mul_assoc 11 r1 r1
        rw [e1, e2]; omega
      exact notSquareInt_five (4 * r0 - r1) (3 * r1) (by omega) hsq5
    · have hsq5 : (4 * r0 + r1) * (4 * r0 + r1) = 5 * ((3 * r1) * (3 * r1)) := by
        have e1 : (4 * r0 + r1) * (4 * r0 + r1) = 16 * (r0 * r0) + 8 * (r0 * r1) + r1 * r1 := by
          simp only [Int.add_mul, Int.mul_add]
          have a1 : 4 * r0 * (4 * r0) = 16 * (r0 * r0) := by
            have : (4 : Int) * 4 = 16 := rfl
            calc 4 * r0 * (4 * r0) = (4 * 4) * (r0 * r0) := by ac_rfl
              _ = 16 * (r0 * r0) := by rw [this]
          have a2 : 4 * r0 * r1 = 4 * (r0 * r1) := Int.mul_assoc 4 r0 r1
          have a3 : r1 * (4 * r0) = 4 * (r0 * r1) := by ac_rfl
          omega
        have e2 : 5 * ((3 * r1) * (3 * r1)) = 45 * (r1 * r1) := by
          have : (5 : Int) * (3 * 3) = 45 := rfl
          calc 5 * ((3 * r1) * (3 * r1)) = (5 * (3 * 3)) * (r1 * r1) := by ac_rfl
            _ = 45 * (r1 * r1) := by rw [this]
        have h4 : 4 * r0 * r0 = 4 * (r0 * r0) := Int.mul_assoc 4 r0 r0
        have h2 : (-2) * r0 * r1 = -(2 * (r0 * r1)) := by
          rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc]
        have h11 : 11 * r1 * r1 = 11 * (r1 * r1) := Int.mul_assoc 11 r1 r1
        rw [e1, e2]; omega
      exact notSquareInt_five (4 * r0 + r1) (3 * r1) (by omega) hsq5

/-! ### Part 4: Exact Constructive `CReal` Angles for `V120`, `V600`, and `V720` -/

/-- Exact `V120` nearest-neighbor separation angle `alpha_nn = pi / 5` on `CReal`. -/
def alphaNnV120 : CReal := piDiv 5

/-- Exact `V120` packing half-angle `theta_pack(V120) = pi / 10` on `CReal`. -/
def thetaPackV120 : CReal := piDiv 10

/-- Exact `V120` covering radius `theta_cov(V120) = arccos(phi^2 / (2*sqrt(2)))` on `CReal`. -/
def thetaCovV120 : CReal :=
  arccosCReal (phiCReal * phiCReal * CReal.ofRat ((1 : RatQ) / 4) * sqrt2CReal)

/-- Exact `V600` packing half-angle `theta_pack(V600) = arccos(sqrt(3)*phi / (2*sqrt(2)))` on `CReal`. -/
def thetaPackV600 : CReal :=
  arccosCReal (sqrt3CReal * phiCReal * CReal.ofRat ((1 : RatQ) / 4) * sqrt2CReal)

/-- Exact `V720 = V120 U V600` global covering radius `theta_cov(V720) = arccos(sqrt(v720CosSqNum / 604))`. -/
def thetaCovV720 : CReal :=
  arccosCReal (sqrtOfCReal (embedLatticeS2 v720CosSqNum * CReal.ofRat ((1 : RatQ) / 604)))

private theorem phiCReal_le_five_thirds : phiCReal ≤ CReal.ofRat ((5 : RatQ) / 3) := by
  have h5 : sqrt5CReal ≤ CReal.ofRat ((7 : RatQ) / 3) := by
    apply creal_le_of_sq_le_of_nonneg sqrt5CReal_nonneg (CReal.ofRat_le_ofRat.mpr (by decide))
    rw [sqrt5CReal_sq, ← CReal.ofRat_mul]
    exact CReal.ofRat_le_ofRat.mpr (by decide)
  unfold phiCReal
  have h1 := creal_add_le_add (CReal.le_refl (1 : CReal)) h5
  have h2 := creal_mul_le_mul_of_nonneg_left
    (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 2)) h1
  change CReal.ofRat ((1 : RatQ) / 2) * (1 + sqrt5CReal) ≤
    CReal.ofRat ((1 : RatQ) / 2) * (CReal.ofRat 1 + CReal.ofRat ((7 : RatQ) / 3)) at h2
  rw [← CReal.ofRat_add, ← CReal.ofRat_mul] at h2
  exact CReal.le_trans h2 (CReal.ofRat_le_ofRat.mpr (by decide))

private theorem phiCReal_pow4_eq : phiCReal * phiCReal * (phiCReal * phiCReal) = 2 + 3 * phiCReal := by
  rw [phiCReal_sq, CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.one_mul, CReal.mul_one,
      phiCReal_sq]
  have h3 : (3 : CReal) * phiCReal = phiCReal + phiCReal + phiCReal := by
    have : CReal.ofRat 3 = (1 : CReal) + 1 + 1 := by
      change CReal.ofRat 3 = CReal.ofRat 1 + CReal.ofRat 1 + CReal.ofRat 1
      rw [← CReal.ofRat_add, ← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    change CReal.ofRat 3 * phiCReal = _
    rw [this, CReal.add_mul, CReal.add_mul, CReal.one_mul]
  have h2 : (2 : CReal) = 1 + 1 := by
    change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
    rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
  rw [h3, h2, CReal.one_mul]
  have hre : ∀ p o : CReal, (p + o + p) + (p + o) = (o + o) + (p + p + p) := by
    intro p o
    calc (p + o + p) + (p + o)
        = (p + o) + (p + (p + o)) := CReal.add_assoc (p + o) p (p + o)
      _ = p + (o + (p + (p + o))) := CReal.add_assoc p o _
      _ = p + (p + (o + (p + o))) := by rw [CReal.add_left_comm o p]
      _ = p + (p + (p + (o + o))) := by rw [CReal.add_left_comm o p o]
      _ = (p + p) + (p + (o + o)) := by rw [← CReal.add_assoc p p]
      _ = (p + p + p) + (o + o) := by rw [← CReal.add_assoc (p + p) p]
      _ = (o + o) + (p + p + p) := CReal.add_comm _ (o + o)
  exact hre phiCReal 1

theorem thetaCovV120_props :
    (0 : CReal) ≤ thetaCovV120 ∧ thetaCovV120 ≤ piHalf ∧
    cosCReal thetaCovV120 = phiCReal * phiCReal * CReal.ofRat ((1 : RatQ) / 4) * sqrt2CReal ∧
    cosCReal thetaCovV120 * cosCReal thetaCovV120 = (2 + 3 * phiCReal) * CReal.ofRat ((1 : RatQ) / 8) ∧
    sinCReal thetaCovV120 = sqrt3CReal * (phiCReal - 1) * CReal.ofRat ((1 : RatQ) / 4) * sqrt2CReal ∧
    CReal.ofRat 2 * (2 * cosCReal (thetaCovV120 + thetaCovV120)) = embedLatticeZPhi v120CovDoubleNum := by
  let x := phiCReal * phiCReal * CReal.ofRat ((1 : RatQ) / 4) * sqrt2CReal
  have hx0 : (0 : CReal) ≤ x := by
    have hp2 : (0 : CReal) ≤ phiCReal * phiCReal := by
      have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) phiCReal_nonneg (CReal.le_refl 0) phiCReal_nonneg
      rwa [CReal.zero_mul] at h
    have h1 : (0 : CReal) ≤ phiCReal * phiCReal * CReal.ofRat ((1 : RatQ) / 4) := by
      have h := creal_mul_le_mul_of_nonneg_right (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 4)) hp2
      rwa [CReal.zero_mul] at h
    have h := creal_mul_le_mul_of_nonneg_right sqrt2CReal_nonneg h1
    rwa [CReal.zero_mul] at h
  have hxsq : x * x = (2 + 3 * phiCReal) * CReal.ofRat ((1 : RatQ) / 8) := by
    dsimp only [x]
    let p2 := phiCReal * phiCReal
    let q4 := CReal.ofRat ((1 : RatQ) / 4)
    have hre : (p2 * q4 * sqrt2CReal) * (p2 * q4 * sqrt2CReal) =
        (p2 * p2) * ((q4 * q4) * (sqrt2CReal * sqrt2CReal)) := by
      rw [CReal.mul_assoc (p2 * q4), CReal.mul_left_comm sqrt2CReal (p2 * q4) sqrt2CReal,
          ← CReal.mul_assoc (p2 * q4) (p2 * q4), CReal.mul_assoc p2 q4 (p2 * q4),
          CReal.mul_left_comm q4 p2 q4, ← CReal.mul_assoc p2 p2, CReal.mul_assoc (p2 * p2)]
    rw [hre, sqrt2CReal_sq]
    dsimp only [p2, q4]
    rw [phiCReal_pow4_eq, ← CReal.ofRat_mul]
    change (2 + 3 * phiCReal) * (CReal.ofRat ((1 : RatQ) / 4 * (1 / 4)) * CReal.ofRat 2) = _
    rw [← CReal.ofRat_mul]
    apply congrArg (fun r => (2 + 3 * phiCReal) * CReal.ofRat r); decide
  have hx1 : x ≤ 1 := by
    apply creal_le_of_sq_le_of_nonneg hx0 (CReal.ofRat_le_ofRat.mpr (by decide))
    rw [hxsq]
    change (2 + 3 * phiCReal) * CReal.ofRat ((1 : RatQ) / 8) ≤ (1 : CReal) * 1
    rw [CReal.one_mul]
    have h3p : 3 * phiCReal ≤ CReal.ofRat 6 := by
      have h := creal_mul_le_mul_of_nonneg_left (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 3)) phiCReal_le_two
      change 3 * phiCReal ≤ CReal.ofRat 3 * CReal.ofRat 2 at h
      rw [← CReal.ofRat_mul] at h
      exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
    have h23 : 2 + 3 * phiCReal ≤ CReal.ofRat 8 := by
      have h := creal_add_le_add (CReal.le_refl (2 : CReal)) h3p
      change 2 + 3 * phiCReal ≤ CReal.ofRat 2 + CReal.ofRat 6 at h
      rw [← CReal.ofRat_add] at h
      exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
    have hm := creal_mul_le_mul_of_nonneg_right (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 8)) h23
    rw [← CReal.ofRat_mul] at hm
    exact CReal.le_trans hm (CReal.ofRat_le_ofRat.mpr (by decide))
  have hxlo : CReal.ofRat (-1) ≤ x :=
    CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide : (-1 : RatQ) ≤ 0)) hx0
  have hcos : cosCReal thetaCovV120 = x := cosCReal_arccosCReal hxlo hx1
  have h0 : (0 : CReal) ≤ thetaCovV120 := arccosCReal_nonneg x
  have hpi : thetaCovV120 ≤ piCReal := arccosCReal_le_pi hxlo hx1
  have hpiHalf : thetaCovV120 ≤ piHalf := by
    apply le_of_cosCReal_ge_on_0_pi h0 hpi piHalf_nonneg (by unfold piCReal; have h := creal_add_le_add (CReal.le_refl piHalf) piHalf_nonneg; rwa [CReal.add_zero] at h)
    rw [cosCReal_piHalf, hcos]; exact hx0
  have hsin : sinCReal thetaCovV120 = sqrt3CReal * (phiCReal - 1) * CReal.ofRat ((1 : RatQ) / 4) * sqrt2CReal := by
    have hsin_nn : (0 : CReal) ≤ sinCReal thetaCovV120 := by
      have h85 : thetaCovV120 ≤ CReal.ofRat ((8 : RatQ) / 5) := CReal.le_trans hpiHalf piHalf_le_eight_fifths
      have h1 := sinCReal_ge_half_on_0_8_5 h0 h85
      have h2 := creal_mul_le_mul_of_nonneg_left (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 2)) h0
      rw [CReal.mul_zero] at h2
      exact CReal.le_trans h2 h1
    have hrhs_nn : (0 : CReal) ≤ sqrt3CReal * (phiCReal - 1) * CReal.ofRat ((1 : RatQ) / 4) * sqrt2CReal := by
      have hp1 : (0 : CReal) ≤ phiCReal - 1 := creal_sub_nonneg_iff.mpr phiCReal_ge_one
      have h1 : (0 : CReal) ≤ sqrt3CReal * (phiCReal - 1) := by
        have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) sqrt3CReal_nonneg (CReal.le_refl 0) hp1
        rwa [CReal.zero_mul] at h
      have h2 : (0 : CReal) ≤ sqrt3CReal * (phiCReal - 1) * CReal.ofRat ((1 : RatQ) / 4) := by
        have h := creal_mul_le_mul_of_nonneg_right (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 4)) h1
        rwa [CReal.zero_mul] at h
      have h := creal_mul_le_mul_of_nonneg_right sqrt2CReal_nonneg h2
      rwa [CReal.zero_mul] at h
    apply creal_eq_of_sq_eq_of_nonneg hsin_nn hrhs_nn
    have hpyth := cosCReal_sq_add_sinCReal_sq thetaCovV120
    have hss : sinCReal thetaCovV120 * sinCReal thetaCovV120 = 1 - cosCReal thetaCovV120 * cosCReal thetaCovV120 := by
      have h := congrArg (fun t => t - cosCReal thetaCovV120 * cosCReal thetaCovV120) hpyth
      rwa [CReal.add_comm, CReal.add_sub_cancel] at h
    rw [hss, hcos, hxsq]
    let p1 := phiCReal - 1
    let q4 := CReal.ofRat ((1 : RatQ) / 4)
    have hre : (sqrt3CReal * p1 * q4 * sqrt2CReal) * (sqrt3CReal * p1 * q4 * sqrt2CReal) =
        ((sqrt3CReal * sqrt3CReal) * (p1 * p1)) * ((q4 * q4) * (sqrt2CReal * sqrt2CReal)) := by
      rw [CReal.mul_assoc (sqrt3CReal * p1 * q4), CReal.mul_left_comm sqrt2CReal (sqrt3CReal * p1 * q4) sqrt2CReal,
          ← CReal.mul_assoc (sqrt3CReal * p1 * q4), CReal.mul_assoc (sqrt3CReal * p1) q4 (sqrt3CReal * p1 * q4),
          CReal.mul_left_comm q4 (sqrt3CReal * p1) q4, ← CReal.mul_assoc (sqrt3CReal * p1),
          CReal.mul_assoc ((sqrt3CReal * p1) * (sqrt3CReal * p1)),
          CReal.mul_assoc sqrt3CReal p1 (sqrt3CReal * p1), CReal.mul_left_comm p1 sqrt3CReal p1,
          ← CReal.mul_assoc sqrt3CReal sqrt3CReal]
    rw [hre, sqrt3CReal_sq, sqrt2CReal_sq]
    have hp1sq : p1 * p1 = 2 - phiCReal := by
      dsimp only [p1]
      rw [CReal.sub_mul, CReal.mul_sub, CReal.mul_sub, CReal.one_mul, CReal.mul_one, phiCReal_sq]
      simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
      have h2 : (2 : CReal) = 1 + 1 := by
        change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
        rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
      rw [h2, CReal.one_mul, CReal.add_assoc phiCReal 1 (-phiCReal), CReal.add_comm 1 (-phiCReal),
          ← CReal.add_assoc phiCReal (-phiCReal), CReal.add_neg_cancel, CReal.zero_add,
          ← CReal.add_assoc 1 (-phiCReal) 1, CReal.add_comm (1 + -phiCReal) 1,
          ← CReal.add_assoc 1 1 (-phiCReal)]
    rw [hp1sq]
    have hq8 : q4 * q4 * 2 = CReal.ofRat ((1 : RatQ) / 8) := by
      dsimp only [q4]
      change CReal.ofRat ((1 : RatQ) / 4) * CReal.ofRat ((1 : RatQ) / 4) * CReal.ofRat 2 = _
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rw [hq8]
    have h18 : (1 : CReal) = CReal.ofRat 8 * CReal.ofRat ((1 : RatQ) / 8) := by
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rw [h18, ← CReal.sub_mul]
    apply congrArg (· * CReal.ofRat ((1 : RatQ) / 8))
    rw [CReal.mul_sub, CReal.sub_eq_add_neg, CReal.neg_add]
    have h6 : (3 : CReal) * 2 = CReal.ofRat 6 := by
      change CReal.ofRat 3 * CReal.ofRat 2 = CReal.ofRat 6
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    have h82 : CReal.ofRat 8 + -(2 : CReal) = CReal.ofRat 6 := by
      change CReal.ofRat 8 + -(CReal.ofRat 2) = CReal.ofRat 6
      rw [← CReal.ofRat_neg, ← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rw [h6, ← CReal.add_assoc, h82, ← CReal.sub_eq_add_neg]
  have hdbl : CReal.ofRat 2 * (2 * cosCReal (thetaCovV120 + thetaCovV120)) = embedLatticeZPhi v120CovDoubleNum := by
    rw [cosCReal_double, CReal.mul_sub, CReal.mul_one, CReal.mul_sub]
    have h4 : (2 : CReal) * (2 * cosCReal thetaCovV120 * cosCReal thetaCovV120) =
        CReal.ofRat 4 * (cosCReal thetaCovV120 * cosCReal thetaCovV120) := by
      rw [CReal.mul_assoc 2 (cosCReal thetaCovV120), ← CReal.mul_assoc 2 2]
      have : (2 : CReal) * 2 = CReal.ofRat 4 := by
        change CReal.ofRat 2 * CReal.ofRat 2 = CReal.ofRat 4
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      rw [this]
    rw [h4, hcos, hxsq, ← CReal.mul_assoc (CReal.ofRat 2) (CReal.ofRat 4),
        CReal.mul_comm (CReal.ofRat 2 * CReal.ofRat 4), CReal.mul_assoc (2 + 3 * phiCReal)]
    have h1 : CReal.ofRat ((1 : RatQ) / 8) * (CReal.ofRat 2 * CReal.ofRat 4) = 1 := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    have h22 : CReal.ofRat 2 * (2 : CReal) = CReal.ofRat 4 := by
      change CReal.ofRat 2 * CReal.ofRat 2 = CReal.ofRat 4
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rw [h1, CReal.mul_one, h22]
    unfold embedLatticeZPhi embedZPhi v120CovDoubleNum
    change (2 + 3 * phiCReal) - CReal.ofRat 4 = CReal.ofRat (RatQ.ofInt (-2)) + CReal.ofRat (RatQ.ofInt 3) * phiCReal
    rw [CReal.sub_eq_add_neg, CReal.add_comm (2 : CReal) (3 * phiCReal), CReal.add_assoc,
        CReal.add_comm (3 * phiCReal)]
    have hm2 : (2 : CReal) + -(CReal.ofRat 4) = CReal.ofRat (RatQ.ofInt (-2)) := by
      change CReal.ofRat 2 + -(CReal.ofRat 4) = CReal.ofRat (RatQ.ofInt (-2))
      rw [← CReal.ofRat_neg, ← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rw [hm2]; rfl
  exact ⟨h0, hpiHalf, hcos, by rw [hcos, hxsq], hsin, hdbl⟩

theorem thetaPackV600_props :
    (0 : CReal) ≤ thetaPackV600 ∧ thetaPackV600 ≤ piHalf ∧
    cosCReal thetaPackV600 = sqrt3CReal * phiCReal * CReal.ofRat ((1 : RatQ) / 4) * sqrt2CReal ∧
    cosCReal thetaPackV600 * cosCReal thetaPackV600 = (3 + 3 * phiCReal) * CReal.ofRat ((1 : RatQ) / 8) ∧
    sinCReal thetaPackV600 = (2 - phiCReal) * CReal.ofRat ((1 : RatQ) / 4) * sqrt2CReal ∧
    CReal.ofRat 2 * (2 * cosCReal (thetaPackV600 + thetaPackV600)) = embedLatticeZPhi v600PackDoubleNum := by
  let x := sqrt3CReal * phiCReal * CReal.ofRat ((1 : RatQ) / 4) * sqrt2CReal
  have hx0 : (0 : CReal) ≤ x := by
    have hsp : (0 : CReal) ≤ sqrt3CReal * phiCReal := by
      have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) sqrt3CReal_nonneg (CReal.le_refl 0) phiCReal_nonneg
      rwa [CReal.zero_mul] at h
    have h1 : (0 : CReal) ≤ sqrt3CReal * phiCReal * CReal.ofRat ((1 : RatQ) / 4) := by
      have h := creal_mul_le_mul_of_nonneg_right (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 4)) hsp
      rwa [CReal.zero_mul] at h
    have h := creal_mul_le_mul_of_nonneg_right sqrt2CReal_nonneg h1
    rwa [CReal.zero_mul] at h
  have hxsq : x * x = (3 + 3 * phiCReal) * CReal.ofRat ((1 : RatQ) / 8) := by
    dsimp only [x]
    let q4 := CReal.ofRat ((1 : RatQ) / 4)
    have hre : (sqrt3CReal * phiCReal * q4 * sqrt2CReal) * (sqrt3CReal * phiCReal * q4 * sqrt2CReal) =
        ((sqrt3CReal * sqrt3CReal) * (phiCReal * phiCReal)) * ((q4 * q4) * (sqrt2CReal * sqrt2CReal)) := by
      rw [CReal.mul_assoc (sqrt3CReal * phiCReal * q4),
          CReal.mul_left_comm sqrt2CReal (sqrt3CReal * phiCReal * q4) sqrt2CReal,
          ← CReal.mul_assoc (sqrt3CReal * phiCReal * q4),
          CReal.mul_assoc (sqrt3CReal * phiCReal) q4 (sqrt3CReal * phiCReal * q4),
          CReal.mul_left_comm q4 (sqrt3CReal * phiCReal) q4,
          ← CReal.mul_assoc (sqrt3CReal * phiCReal),
          CReal.mul_assoc ((sqrt3CReal * phiCReal) * (sqrt3CReal * phiCReal)),
          CReal.mul_assoc sqrt3CReal phiCReal (sqrt3CReal * phiCReal),
          CReal.mul_left_comm phiCReal sqrt3CReal phiCReal,
          ← CReal.mul_assoc sqrt3CReal sqrt3CReal]
    rw [hre, sqrt3CReal_sq, phiCReal_sq, sqrt2CReal_sq, CReal.mul_add, CReal.mul_one, CReal.add_comm (3 * phiCReal) 3]
    have hq8 : q4 * q4 * 2 = CReal.ofRat ((1 : RatQ) / 8) := by
      dsimp only [q4]
      change CReal.ofRat ((1 : RatQ) / 4) * CReal.ofRat ((1 : RatQ) / 4) * CReal.ofRat 2 = _
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rw [hq8]
  have hx1 : x ≤ 1 := by
    apply creal_le_of_sq_le_of_nonneg hx0 (CReal.ofRat_le_ofRat.mpr (by decide))
    rw [hxsq]
    change (3 + 3 * phiCReal) * CReal.ofRat ((1 : RatQ) / 8) ≤ (1 : CReal) * 1
    rw [CReal.one_mul]
    have h3p : 3 * phiCReal ≤ CReal.ofRat 5 := by
      have h := creal_mul_le_mul_of_nonneg_left (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 3)) phiCReal_le_five_thirds
      change 3 * phiCReal ≤ CReal.ofRat 3 * CReal.ofRat ((5 : RatQ) / 3) at h
      rw [← CReal.ofRat_mul] at h
      exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
    have h33 : 3 + 3 * phiCReal ≤ CReal.ofRat 8 := by
      have h := creal_add_le_add (CReal.le_refl (3 : CReal)) h3p
      change 3 + 3 * phiCReal ≤ CReal.ofRat 3 + CReal.ofRat 5 at h
      rw [← CReal.ofRat_add] at h
      exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))
    have hm := creal_mul_le_mul_of_nonneg_right (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 8)) h33
    rw [← CReal.ofRat_mul] at hm
    exact CReal.le_trans hm (CReal.ofRat_le_ofRat.mpr (by decide))
  have hxlo : CReal.ofRat (-1) ≤ x :=
    CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide : (-1 : RatQ) ≤ 0)) hx0
  have hcos : cosCReal thetaPackV600 = x := cosCReal_arccosCReal hxlo hx1
  have h0 : (0 : CReal) ≤ thetaPackV600 := arccosCReal_nonneg x
  have hpi : thetaPackV600 ≤ piCReal := arccosCReal_le_pi hxlo hx1
  have hpiHalf : thetaPackV600 ≤ piHalf := by
    apply le_of_cosCReal_ge_on_0_pi h0 hpi piHalf_nonneg (by unfold piCReal; have h := creal_add_le_add (CReal.le_refl piHalf) piHalf_nonneg; rwa [CReal.add_zero] at h)
    rw [cosCReal_piHalf, hcos]; exact hx0
  have hsin : sinCReal thetaPackV600 = (2 - phiCReal) * CReal.ofRat ((1 : RatQ) / 4) * sqrt2CReal := by
    have hsin_nn : (0 : CReal) ≤ sinCReal thetaPackV600 := by
      have h85 : thetaPackV600 ≤ CReal.ofRat ((8 : RatQ) / 5) := CReal.le_trans hpiHalf piHalf_le_eight_fifths
      have h1 := sinCReal_ge_half_on_0_8_5 h0 h85
      have h2 := creal_mul_le_mul_of_nonneg_left (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 2)) h0
      rw [CReal.mul_zero] at h2
      exact CReal.le_trans h2 h1
    have hrhs_nn : (0 : CReal) ≤ (2 - phiCReal) * CReal.ofRat ((1 : RatQ) / 4) * sqrt2CReal := by
      have h2p : (0 : CReal) ≤ 2 - phiCReal := creal_sub_nonneg_iff.mpr phiCReal_le_two
      have h1 : (0 : CReal) ≤ (2 - phiCReal) * CReal.ofRat ((1 : RatQ) / 4) := by
        have h := creal_mul_le_mul_of_nonneg_right (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 4)) h2p
        rwa [CReal.zero_mul] at h
      have h := creal_mul_le_mul_of_nonneg_right sqrt2CReal_nonneg h1
      rwa [CReal.zero_mul] at h
    apply creal_eq_of_sq_eq_of_nonneg hsin_nn hrhs_nn
    have hpyth := cosCReal_sq_add_sinCReal_sq thetaPackV600
    have hss : sinCReal thetaPackV600 * sinCReal thetaPackV600 = 1 - cosCReal thetaPackV600 * cosCReal thetaPackV600 := by
      have h := congrArg (fun t => t - cosCReal thetaPackV600 * cosCReal thetaPackV600) hpyth
      rwa [CReal.add_comm, CReal.add_sub_cancel] at h
    rw [hss, hcos, hxsq]
    let d := 2 - phiCReal
    let q4 := CReal.ofRat ((1 : RatQ) / 4)
    have hre : (d * q4 * sqrt2CReal) * (d * q4 * sqrt2CReal) =
        (d * d) * ((q4 * q4) * (sqrt2CReal * sqrt2CReal)) := by
      rw [CReal.mul_assoc (d * q4), CReal.mul_left_comm sqrt2CReal (d * q4) sqrt2CReal,
          ← CReal.mul_assoc (d * q4), CReal.mul_assoc d q4 (d * q4),
          CReal.mul_left_comm q4 d q4, ← CReal.mul_assoc d d, CReal.mul_assoc (d * d)]
    rw [hre, sqrt2CReal_sq]
    have hq8 : q4 * q4 * 2 = CReal.ofRat ((1 : RatQ) / 8) := by
      dsimp only [q4]
      change CReal.ofRat ((1 : RatQ) / 4) * CReal.ofRat ((1 : RatQ) / 4) * CReal.ofRat 2 = _
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rw [hq8]
    have h18 : (1 : CReal) = CReal.ofRat 8 * CReal.ofRat ((1 : RatQ) / 8) := by
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rw [h18, ← CReal.sub_mul]
    apply congrArg (· * CReal.ofRat ((1 : RatQ) / 8))
    -- `8 - (3 + 3*phi) = 5 - 3*phi = (2 - phi)^2`!
    dsimp only [d]
    rw [CReal.sub_mul, CReal.mul_sub, CReal.mul_sub, phiCReal_sq]
    have h22 : (2 : CReal) * 2 = CReal.ofRat 4 := by
      change CReal.ofRat 2 * CReal.ofRat 2 = CReal.ofRat 4
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    have h83 : CReal.ofRat 8 - 3 = CReal.ofRat 5 := by
      change CReal.ofRat 8 - CReal.ofRat 3 = CReal.ofRat 5
      rw [← CReal.ofRat_sub]; exact congrArg CReal.ofRat (by decide)
    have h41 : CReal.ofRat 4 + 1 = CReal.ofRat 5 := by
      change CReal.ofRat 4 + CReal.ofRat 1 = CReal.ofRat 5
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    have h2p : phiCReal * 2 = 2 * phiCReal := CReal.mul_comm phiCReal 2
    have h3p : -(2 * phiCReal) + -(2 * phiCReal) + phiCReal = -(3 * phiCReal) := by
      have h4p : (2 : CReal) * phiCReal + 2 * phiCReal = CReal.ofRat 4 * phiCReal := by
        rw [← CReal.add_mul]; change (CReal.ofRat 2 + CReal.ofRat 2) * phiCReal = _
        rw [← CReal.ofRat_add]; apply congrArg (fun r => CReal.ofRat r * phiCReal); decide
      rw [← CReal.neg_add, h4p]
      have hcomb : -(CReal.ofRat 4 * phiCReal) + CReal.ofRat 1 * phiCReal = -(3 * phiCReal) := by
        rw [← CReal.neg_mul, ← CReal.add_mul, ← CReal.ofRat_neg, ← CReal.ofRat_add]
        have : -(4 : RatQ) + 1 = -(3 : RatQ) := by decide
        rw [this, CReal.ofRat_neg, CReal.neg_mul]
        exact congrArg (fun r => -(CReal.ofRat r * phiCReal)) rfl
      have h1p : CReal.ofRat 1 * phiCReal = phiCReal := CReal.one_mul phiCReal
      rw [h1p] at hcomb
      exact hcomb
    rw [h22, h2p]
    simp only [CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
    rw [← CReal.add_assoc (CReal.ofRat 8), ← CReal.sub_eq_add_neg (CReal.ofRat 8) 3, h83]
    -- RHS: `((4 + -(2*phi)) + (-(2*phi) + (phi + 1)))`
    rw [CReal.add_assoc (CReal.ofRat 4) (-(2 * phiCReal)),
        ← CReal.add_assoc (-(2 * phiCReal)) (-(2 * phiCReal)),
        ← CReal.add_assoc (-(2 * phiCReal) + -(2 * phiCReal)) phiCReal 1,
        h3p, CReal.add_comm (-(3 * phiCReal)) 1, ← CReal.add_assoc (CReal.ofRat 4) 1, h41]
  have hdbl : CReal.ofRat 2 * (2 * cosCReal (thetaPackV600 + thetaPackV600)) = embedLatticeZPhi v600PackDoubleNum := by
    rw [cosCReal_double, CReal.mul_sub, CReal.mul_one, CReal.mul_sub]
    have h4 : (2 : CReal) * (2 * cosCReal thetaPackV600 * cosCReal thetaPackV600) =
        CReal.ofRat 4 * (cosCReal thetaPackV600 * cosCReal thetaPackV600) := by
      rw [CReal.mul_assoc 2 (cosCReal thetaPackV600), ← CReal.mul_assoc 2 2]
      have : (2 : CReal) * 2 = CReal.ofRat 4 := by
        change CReal.ofRat 2 * CReal.ofRat 2 = CReal.ofRat 4
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      rw [this]
    rw [h4, hcos, hxsq, ← CReal.mul_assoc (CReal.ofRat 2) (CReal.ofRat 4),
        CReal.mul_comm (CReal.ofRat 2 * CReal.ofRat 4), CReal.mul_assoc (3 + 3 * phiCReal)]
    have h1 : CReal.ofRat ((1 : RatQ) / 8) * (CReal.ofRat 2 * CReal.ofRat 4) = 1 := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    have h22 : CReal.ofRat 2 * (2 : CReal) = CReal.ofRat 4 := by
      change CReal.ofRat 2 * CReal.ofRat 2 = CReal.ofRat 4
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rw [h1, CReal.mul_one, h22]
    unfold embedLatticeZPhi embedZPhi v600PackDoubleNum
    change (3 + 3 * phiCReal) - CReal.ofRat 4 = CReal.ofRat (RatQ.ofInt (-1)) + CReal.ofRat (RatQ.ofInt 3) * phiCReal
    rw [CReal.sub_eq_add_neg, CReal.add_comm (3 : CReal) (3 * phiCReal), CReal.add_assoc,
        CReal.add_comm (3 * phiCReal)]
    have hm1 : (3 : CReal) + -(CReal.ofRat 4) = CReal.ofRat (RatQ.ofInt (-1)) := by
      change CReal.ofRat 3 + -(CReal.ofRat 4) = CReal.ofRat (RatQ.ofInt (-1))
      rw [← CReal.ofRat_neg, ← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rw [hm1]; rfl
  exact ⟨h0, hpiHalf, hcos, by rw [hcos, hxsq], hsin, hdbl⟩

theorem thetaCovV720_props :
    (0 : CReal) ≤ thetaCovV720 ∧ thetaCovV720 ≤ piHalf ∧
    cosCReal thetaCovV720 * cosCReal thetaCovV720 = embedLatticeS2 v720CosSqNum * CReal.ofRat ((1 : RatQ) / 604) ∧
    CReal.ofRat 151 * (2 * cosCReal (thetaCovV720 + thetaCovV720)) = embedLatticeS2 v720CovDoubleNum := by
  let r := embedLatticeS2 v720CosSqNum * CReal.ofRat ((1 : RatQ) / 604)
  have hr0 : (0 : CReal) ≤ r := by
    have hv0 : (0 : CReal) ≤ embedLatticeS2 v720CosSqNum := embedLatticeS2_nonneg (by decide)
    have h := creal_mul_le_mul_of_nonneg_right (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 604)) hv0
    rwa [CReal.zero_mul] at h
  have hr1 : r ≤ 1 := by
    have hv604 : embedLatticeS2 v720CosSqNum ≤ CReal.ofRat 604 := by
      have hle := embedLatticeS2_le (by decide : ZPhiSqrt2.le v720CosSqNum (ZPhiSqrt2.ofInt 604))
      rwa [embedLatticeS2_ofInt] at hle
    have hm := creal_mul_le_mul_of_nonneg_right (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 604)) hv604
    rw [← CReal.ofRat_mul] at hm
    exact CReal.le_trans hm (CReal.ofRat_le_ofRat.mpr (by decide))
  have hs0 : (0 : CReal) ≤ sqrtOfCReal r := sqrtOfCReal_nonneg r
  have hs1 : sqrtOfCReal r ≤ 1 := by
    rw [← sqrtOfCReal_one]; exact sqrtOfCReal_mono hr0 hr1
  have hslo : CReal.ofRat (-1) ≤ sqrtOfCReal r :=
    CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide : (-1 : RatQ) ≤ 0)) hs0
  have hcos : cosCReal thetaCovV720 = sqrtOfCReal r := cosCReal_arccosCReal hslo hs1
  have h0 : (0 : CReal) ≤ thetaCovV720 := arccosCReal_nonneg _
  have hpi : thetaCovV720 ≤ piCReal := arccosCReal_le_pi hslo hs1
  have hpiHalf : thetaCovV720 ≤ piHalf := by
    apply le_of_cosCReal_ge_on_0_pi h0 hpi piHalf_nonneg (by unfold piCReal; have h := creal_add_le_add (CReal.le_refl piHalf) piHalf_nonneg; rwa [CReal.add_zero] at h)
    rw [cosCReal_piHalf, hcos]; exact hs0
  have hcsq : cosCReal thetaCovV720 * cosCReal thetaCovV720 = r := by
    rw [hcos]; exact sqrtOfCReal_sq hr0
  have hdbl : CReal.ofRat 151 * (2 * cosCReal (thetaCovV720 + thetaCovV720)) = embedLatticeS2 v720CovDoubleNum := by
    rw [cosCReal_double, CReal.mul_sub, CReal.mul_one, CReal.mul_sub]
    have h4 : (2 : CReal) * (2 * cosCReal thetaCovV720 * cosCReal thetaCovV720) =
        CReal.ofRat 4 * (cosCReal thetaCovV720 * cosCReal thetaCovV720) := by
      rw [CReal.mul_assoc 2 (cosCReal thetaCovV720), ← CReal.mul_assoc 2 2]
      have : (2 : CReal) * 2 = CReal.ofRat 4 := by
        change CReal.ofRat 2 * CReal.ofRat 2 = CReal.ofRat 4
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      rw [this]
    rw [h4, hcsq]
    dsimp only [r]
    rw [← CReal.mul_assoc (CReal.ofRat 151) (CReal.ofRat 4),
        CReal.mul_comm (CReal.ofRat 151 * CReal.ofRat 4), CReal.mul_assoc (embedLatticeS2 v720CosSqNum)]
    have h1 : CReal.ofRat ((1 : RatQ) / 604) * (CReal.ofRat 151 * CReal.ofRat 4) = 1 := by
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    have h302 : CReal.ofRat 151 * (2 : CReal) = embedLatticeS2 (ZPhiSqrt2.ofInt 302) := by
      rw [embedLatticeS2_ofInt]
      change CReal.ofRat 151 * CReal.ofRat 2 = CReal.ofRat (RatQ.ofInt 302)
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rw [h1, CReal.mul_one, h302, ← embedLatticeS2_sub, v720_cosSq_to_double_angle_exact]
  exact ⟨h0, hpiHalf, hcsq, hdbl⟩

/-! ### Part 5: Complete 1-to-1 Unconditional `CReal` Upgrade of `LatticeIsotropy.ChebyshevObstruction` (8 Theorems) -/

/-- Upgrade 1 (`v120_quad_4_2_neg11_non_integral`):
    For ANY `theta : CReal` whose `y = 2*cos(theta)` satisfies `4*y^2 + 2*y - 11 = 0`,
    `theta` is unconditionally irrational over `pi` (`¬ IsRealPiRational theta`)! -/
theorem creal_v120_quad_4_2_neg11_irrational_over_pi (θ : CReal)
    (hroot : CReal.ofRat 4 * (2 * cosCReal θ) * (2 * cosCReal θ) +
             CReal.ofRat 2 * (2 * cosCReal θ) - CReal.ofRat 11 = 0) :
    ¬ IsRealPiRational θ :=
  quad_4_pm2_neg11_irrational_over_pi 2 (Or.inl rfl) v120_quad_4_2_neg11_non_integral θ hroot

/-- Upgrade 2 (`v600_quad_4_neg2_neg11_non_integral`):
    For ANY `theta : CReal` whose `y = 2*cos(theta)` satisfies `4*y^2 - 2*y - 11 = 0`,
    `theta` is unconditionally irrational over `pi` (`¬ IsRealPiRational theta`)! -/
theorem creal_v600_quad_4_neg2_neg11_irrational_over_pi (θ : CReal)
    (hroot : CReal.ofRat 4 * (2 * cosCReal θ) * (2 * cosCReal θ) -
             CReal.ofRat 2 * (2 * cosCReal θ) - CReal.ofRat 11 = 0) :
    ¬ IsRealPiRational θ := by
  apply quad_4_pm2_neg11_irrational_over_pi (-2) (Or.inr rfl) v600_quad_4_neg2_neg11_non_integral θ
  have hm2 : CReal.ofRat (RatQ.ofInt (-2)) = -(CReal.ofRat 2) := by
    rw [← CReal.ofRat_neg]; exact congrArg CReal.ofRat (by decide)
  rw [hm2, CReal.neg_mul, ← CReal.sub_eq_add_neg]
  exact hroot

/-- Upgrade 3 (`zphi_half_non_even_no_monic_root`):
    For ANY non-even `num : ZPhi` and ANY `theta : CReal` with `2 * (2 * cosCReal theta) = embedLatticeZPhi num`,
    `theta` is unconditionally irrational over `pi` (`¬ IsRealPiRational theta`)! -/
theorem creal_zphi_half_non_even_irrational_over_pi (num : ZPhi) (hne : ¬ zphiEven num) (θ : CReal)
    (hcos : CReal.ofRat 2 * (2 * cosCReal θ) = embedLatticeZPhi num) :
    ¬ IsRealPiRational θ := by
  intro hpi
  obtain ⟨d, hd, hzero⟩ := isRealPiRational_implies_evalClearedPolyRing_zero latticeZPhiRingEmbed
    (den := 2) (by exact hcos) hpi
  rw [← chebC_eq_chebPolyC, ← polySub_eq_polySubC, ← evalClearedZPhi_eq_evalClearedPolyRing] at hzero
  exact zphi_half_non_even_no_monic_root num hne (polySub (chebC d) [2]) d (chebC_sub_const_monic d hd 2) hzero

/-- Upgrade 4 (`v120_covering_chebyshev_obstruction`):
    Unconditional `CReal` irrationality over `pi` of `thetaCovV120` (and of any `theta` with
    `2 * (2 * cosCReal (theta + theta)) = embedLatticeZPhi v120CovDoubleNum`)! -/
theorem creal_v120_covering_irrational_over_pi :
    ¬ IsRealPiRational thetaCovV120 ∧
    (∀ θ : CReal, CReal.ofRat 2 * (2 * cosCReal (θ + θ)) = embedLatticeZPhi v120CovDoubleNum →
      ¬ IsRealPiRational θ) := by
  have hall : ∀ θ : CReal, CReal.ofRat 2 * (2 * cosCReal (θ + θ)) = embedLatticeZPhi v120CovDoubleNum →
      ¬ IsRealPiRational θ := by
    intro θ hcos hpi
    have h2pi : IsRealPiRational (θ + θ) := isRealPiRational_add hpi hpi
    exact creal_zphi_half_non_even_irrational_over_pi v120CovDoubleNum
      (fun h => by have := h.2; simp [v120CovDoubleNum] at this) (θ + θ) hcos h2pi
  exact ⟨hall thetaCovV120 thetaCovV120_props.2.2.2.2.2, hall⟩

/-- Upgrade 5 (`v600_packing_chebyshev_obstruction`):
    Unconditional `CReal` irrationality over `pi` of `thetaPackV600` (and of any `theta` with
    `2 * (2 * cosCReal (theta + theta)) = embedLatticeZPhi v600PackDoubleNum`)! -/
theorem creal_v600_packing_irrational_over_pi :
    ¬ IsRealPiRational thetaPackV600 ∧
    (∀ θ : CReal, CReal.ofRat 2 * (2 * cosCReal (θ + θ)) = embedLatticeZPhi v600PackDoubleNum →
      ¬ IsRealPiRational θ) := by
  have hall : ∀ θ : CReal, CReal.ofRat 2 * (2 * cosCReal (θ + θ)) = embedLatticeZPhi v600PackDoubleNum →
      ¬ IsRealPiRational θ := by
    intro θ hcos hpi
    have h2pi : IsRealPiRational (θ + θ) := isRealPiRational_add hpi hpi
    exact creal_zphi_half_non_even_irrational_over_pi v600PackDoubleNum
      (fun h => by have := h.1; simp [v600PackDoubleNum] at this) (θ + θ) hcos h2pi
  exact ⟨hall thetaPackV600 thetaPackV600_props.2.2.2.2.2, hall⟩

/-- Upgrade 6 (`v720_covering_no_monic_root`):
    For ANY `theta : CReal` with `151 * (2 * cosCReal theta) = embedLatticeS2 v720CovDoubleNum`,
    `theta` is unconditionally irrational over `pi` (`¬ IsRealPiRational theta`)! -/
theorem creal_v720_covering_no_monic_root_irrational (θ : CReal)
    (hcos : CReal.ofRat 151 * (2 * cosCReal θ) = embedLatticeS2 v720CovDoubleNum) :
    ¬ IsRealPiRational θ := by
  intro hpi
  obtain ⟨d, hd, hzero⟩ := isRealPiRational_implies_evalClearedPolyRing_zero latticeS2RingEmbed
    (den := 151) (by exact hcos) hpi
  rw [← chebC_eq_chebPolyC, ← polySub_eq_polySubC, ← evalClearedS2_eq_evalClearedPolyRing] at hzero
  exact v720_covering_no_monic_root (polySub (chebC d) [2]) d (chebC_sub_const_monic d hd 2) hzero

/-- Upgrade 7 (`v720_covering_chebyshev_obstruction`):
    Unconditional `CReal` irrationality over `pi` of `thetaCovV720`! -/
theorem creal_v720_covering_irrational_over_pi :
    ¬ IsRealPiRational thetaCovV720 ∧
    (∀ θ : CReal, CReal.ofRat 151 * (2 * cosCReal (θ + θ)) = embedLatticeS2 v720CovDoubleNum →
      ¬ IsRealPiRational θ) := by
  have hall : ∀ θ : CReal, CReal.ofRat 151 * (2 * cosCReal (θ + θ)) = embedLatticeS2 v720CovDoubleNum →
      ¬ IsRealPiRational θ := by
    intro θ hcos hpi
    exact creal_v720_covering_no_monic_root_irrational (θ + θ) hcos (isRealPiRational_add hpi hpi)
  exact ⟨hall thetaCovV720 thetaCovV720_props.2.2.2, hall⟩

/-- Helper: map `evalClearedPolyRingAux` into `CReal` via `E.toCReal`. -/
private theorem map_evalClearedPolyRingAux_local {R : Type} (E : RingEmbed R) :
    ∀ (P : List Int) (k : Nat) (num : R) (den : Int) (t : CReal),
      CReal.ofRat (RatQ.ofInt den) * t = E.toCReal num →
      E.toCReal (evalClearedPolyRingAux E P k num den) =
        creal_pow (E.toCReal num) k *
        (creal_pow (CReal.ofRat (RatQ.ofInt den)) (P.length - 1) * evalPolyCReal P t)
  | [], _, _, _, _, _ => by
      simp only [evalClearedPolyRingAux, E.map_zero, evalPolyCReal, CReal.mul_zero]
  | c :: cs, k, num, den, t, hqt => by
      simp only [evalClearedPolyRingAux, E.map_add, E.map_mul, E.map_ofInt, map_powRing,
                 map_evalClearedPolyRingAux_local E cs (k + 1) num den t hqt, evalPolyCReal]
      cases cs with
      | nil =>
        simp only [List.length_cons, List.length_nil, Nat.sub_self, Int.pow_zero, Int.mul_one,
                   evalPolyCReal, creal_pow_zero, CReal.mul_zero, CReal.add_zero, CReal.one_mul]
        exact CReal.mul_comm _ _
      | cons c' cs' =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        have hd_pow : CReal.ofRat (RatQ.ofInt (c * den ^ (cs'.length + 1))) =
            CReal.ofRat (RatQ.ofInt c) * creal_pow (CReal.ofRat (RatQ.ofInt den)) (cs'.length + 1) := by
          rw [RatQ.ofInt_mul, RatQ.ofInt_pow, CReal.ofRat_mul, creal_ofRat_pow]
        rw [hd_pow, CReal.mul_add, CReal.mul_add]
        have h1 : CReal.ofRat (RatQ.ofInt c) * creal_pow (CReal.ofRat (RatQ.ofInt den)) (cs'.length + 1) *
            creal_pow (E.toCReal num) k =
            creal_pow (E.toCReal num) k *
            (creal_pow (CReal.ofRat (RatQ.ofInt den)) (cs'.length + 1) * CReal.ofRat (RatQ.ofInt c)) := by
          rw [CReal.mul_comm _ (creal_pow (E.toCReal num) k),
              CReal.mul_comm (CReal.ofRat (RatQ.ofInt c))]
        have h2 : creal_pow (E.toCReal num) (k + 1) *
            (creal_pow (CReal.ofRat (RatQ.ofInt den)) cs'.length * evalPolyCReal (c' :: cs') t) =
            creal_pow (E.toCReal num) k *
            (creal_pow (CReal.ofRat (RatQ.ofInt den)) (cs'.length + 1) * (t * evalPolyCReal (c' :: cs') t)) := by
          have hpow_step : creal_pow (E.toCReal num) (k + 1) =
              creal_pow (E.toCReal num) k * (CReal.ofRat (RatQ.ofInt den) * t) := by
            rw [creal_pow_succ (E.toCReal num) k, ← hqt]
          rw [hpow_step, creal_pow_succ (CReal.ofRat (RatQ.ofInt den)) cs'.length]
          let nk := creal_pow (E.toCReal num) k
          let dl := creal_pow (CReal.ofRat (RatQ.ofInt den)) cs'.length
          let dC := CReal.ofRat (RatQ.ofInt den)
          let ev := evalPolyCReal (c' :: cs') t
          change nk * (dC * t) * (dl * ev) = nk * (dl * dC * (t * ev))
          calc nk * (dC * t) * (dl * ev)
              = nk * ((dC * t) * (dl * ev)) := CReal.mul_assoc _ _ _
            _ = nk * (dC * (t * (dl * ev))) := by rw [CReal.mul_assoc dC t]
            _ = nk * (dC * (dl * (t * ev))) := by rw [CReal.mul_left_comm t dl ev]
            _ = nk * ((dC * dl) * (t * ev)) := by rw [← CReal.mul_assoc dC dl]
            _ = nk * ((dl * dC) * (t * ev)) := by rw [CReal.mul_comm dC dl]
        rw [h1, h2]

/-- Helper: lift `evalClearedPolyRing E P num den = E.zero` (with `den > 0`) to `evalPolyCReal P t = 0`. -/
private theorem evalPolyCReal_zero_of_evalClearedPolyRing_zero {R : Type} (E : RingEmbed R)
    (P : List Int) (num : R) (den : Int) (hden : 0 < den) (t : CReal)
    (hqt : CReal.ofRat (RatQ.ofInt den) * t = E.toCReal num)
    (hclr : evalClearedPolyRing E P num den = E.zero) :
    evalPolyCReal P t = 0 := by
  cases P with
  | nil => rfl
  | cons c cs =>
    have hmap := congrArg E.toCReal hclr
    unfold evalClearedPolyRing at hmap
    rw [map_evalClearedPolyRingAux_local E (c :: cs) 0 num den t hqt, E.map_zero, creal_pow_zero, CReal.one_mul] at hmap
    have hpow_pos : (0 : RatQ) < (RatQ.ofInt den) ^ cs.length := by
      have hdp : (0 : RatQ) < RatQ.ofInt den := by
        change (0 : Int) * (1 : Nat) < den * (1 : Nat); omega
      induction cs.length with
      | zero => exact (by decide : (0 : RatQ) < 1)
      | succ n ih => rw [RatQ.pow_succ]; exact RatQ.mul_pos ih hdp
    rw [← creal_ofRat_pow] at hmap
    exact creal_pos_mul_eq_zero hpow_pos (CReal.le_refl _) hmap

/-- Upgrade 8 (`v720_cov_double_annihilating_quartic`):
    Annihilating primitive quartic `151*y^4 + 582*y^3 + 89*y^2 - 1822*y - 1759 = 0`
    evaluated directly at `y = 2 * cosCReal (thetaCovV720 + thetaCovV720)` on `CReal`. -/
theorem creal_v720_cov_double_annihilating_quartic :
    evalPolyCReal [-1759, -1822, 89, 582, 151] (2 * cosCReal (thetaCovV720 + thetaCovV720)) = 0 := by
  apply evalPolyCReal_zero_of_evalClearedPolyRing_zero latticeS2RingEmbed
    [-1759, -1822, 89, 582, 151] v720CovDoubleNum 151 (by decide) _ thetaCovV720_props.2.2.2
  rw [← evalClearedS2_eq_evalClearedPolyRing]
  exact v720_cov_double_annihilating_quartic

/-! ### Part 6: Complete 1-to-1 Unconditional `CReal` Upgrade of `LatticeIsotropy.V120Geometry` (5 Theorems) -/

/-- Upgrade 9 (`v120_packing_chebyshev_exact`):
    Unconditional `CReal` rational packing angle theorem for `V120` (`H_4`):
      `thetaPackV120 = pi/10`, `alphaNnV120 = 2*thetaPackV120 = pi/5`,
      `IsRealPiRational thetaPackV120`, `2*cos(pi/5) = phi`, `4*cos^2(pi/10) = 2 + phi`,
      `C_5(2*cos(pi/5)) = -2`, `C_10(2*cos(pi/5)) = 2`! -/
theorem creal_v120_packing_exact :
    thetaPackV120 + thetaPackV120 = alphaNnV120 ∧
    IsRealPiRational thetaPackV120 ∧
    IsRealPiRational alphaNnV120 ∧
    2 * cosCReal alphaNnV120 = phiCReal ∧
    4 * cosCReal thetaPackV120 * cosCReal thetaPackV120 = 2 + phiCReal ∧
    cheb2 5 (2 * cosCReal alphaNnV120) = CReal.ofRat (-2) ∧
    cheb2 10 (2 * cosCReal alphaNnV120) = 2 := by
  have hdbl : thetaPackV120 + thetaPackV120 = alphaNnV120 := piDiv_double_add (k := 5) (by decide)
  have hcos5 : 2 * cosCReal alphaNnV120 = phiCReal := two_mul_cosCReal_piDiv_five
  have hcos10 : 4 * cosCReal thetaPackV120 * cosCReal thetaPackV120 = 2 + phiCReal :=
    four_cos_sq_piDiv_ten
  have hcheb5 : cheb2 5 (2 * cosCReal alphaNnV120) = CReal.ofRat (-2) := by
    rw [← two_mul_cosCReal_nat_mul alphaNnV120 5]
    have h5a : CReal.ofRat (RatQ.ofNat 5) * alphaNnV120 = piCReal := nat_mul_piDiv (k := 5) (by decide)
    rw [h5a, cosCReal_pi]
    change CReal.ofRat 2 * CReal.ofRat (-1) = CReal.ofRat (-2)
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  have hcheb10 : cheb2 10 (2 * cosCReal alphaNnV120) = 2 := by
    rw [← two_mul_cosCReal_nat_mul alphaNnV120 10]
    have h10a : CReal.ofRat (RatQ.ofNat 10) * alphaNnV120 = piCReal + piCReal := by
      have h10 : RatQ.ofNat 10 = 2 * RatQ.ofNat 5 := by decide
      dsimp only [alphaNnV120]
      rw [h10, CReal.ofRat_mul, CReal.mul_assoc, nat_mul_piDiv (k := 5) (by decide)]
      have h2 : CReal.ofRat 2 = (1 : CReal) + 1 := by
        change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
        rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
      rw [h2, CReal.add_mul, CReal.one_mul]
    rw [h10a, cosCReal_two_pi, CReal.mul_one]
  exact ⟨hdbl, piDiv_isRealPiRational (by decide), piDiv_isRealPiRational (by decide),
         hcos5, hcos10, hcheb5, hcheb10⟩

/-- Upgrade 10 (`v120_tetrahedron_covering_cosSq_exact`):
    Unconditional `CReal` regular-tetrahedron circumcenter covering identity on `V120`:
      `cos^2(thetaCovV120) = (2 + 3*phi)/8 = <tetSum, tetV1>^2 / (||tetSum||^2 * ||tetV1||^2)`! -/
theorem creal_v120_tetrahedron_covering_cosSq_exact :
    cosCReal thetaCovV120 * cosCReal thetaCovV120 = (2 + 3 * phiCReal) * CReal.ofRat ((1 : RatQ) / 8) ∧
    cosCReal thetaCovV120 * cosCReal thetaCovV120 *
      (embedLatticeZPhi (Vec4ZPhi.normSq tetSum) * embedLatticeZPhi (Vec4ZPhi.normSq tetV1)) =
      embedLatticeZPhi (Vec4ZPhi.dot tetSum tetV1) * embedLatticeZPhi (Vec4ZPhi.dot tetSum tetV1) := by
  refine ⟨thetaCovV120_props.2.2.2.1, ?_⟩
  have hsrc := congrArg embedLatticeZPhi v120_tetrahedron_covering_cosSq_exact.2.2.2.2.2
  simp only [embedLatticeZPhi_mul, embedLatticeZPhi_add, embedLatticeZPhi_ofInt, embedLatticeZPhi_phi] at hsrc
  have h8eq : CReal.ofRat (RatQ.ofInt 8) * CReal.ofRat ((1 : RatQ) / 8) = 1 := by
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  rw [thetaCovV120_props.2.2.2.1]
  have h23 : (2 : CReal) + 3 * phiCReal = CReal.ofRat (RatQ.ofInt 2) + CReal.ofRat (RatQ.ofInt 3) * phiCReal := rfl
  rw [h23]
  calc (CReal.ofRat (RatQ.ofInt 2) + CReal.ofRat (RatQ.ofInt 3) * phiCReal) * CReal.ofRat ((1 : RatQ) / 8) *
        (embedLatticeZPhi (Vec4ZPhi.normSq tetSum) * embedLatticeZPhi (Vec4ZPhi.normSq tetV1))
      = CReal.ofRat ((1 : RatQ) / 8) *
        ((CReal.ofRat (RatQ.ofInt 2) + CReal.ofRat (RatQ.ofInt 3) * phiCReal) *
          (embedLatticeZPhi (Vec4ZPhi.normSq tetSum) * embedLatticeZPhi (Vec4ZPhi.normSq tetV1))) := by
          rw [CReal.mul_comm _ (CReal.ofRat ((1 : RatQ) / 8)), CReal.mul_assoc]
    _ = CReal.ofRat ((1 : RatQ) / 8) *
        (CReal.ofRat (RatQ.ofInt 8) *
          (embedLatticeZPhi (Vec4ZPhi.dot tetSum tetV1) * embedLatticeZPhi (Vec4ZPhi.dot tetSum tetV1))) := by
          rw [← hsrc]
    _ = (CReal.ofRat (RatQ.ofInt 8) * CReal.ofRat ((1 : RatQ) / 8)) *
        (embedLatticeZPhi (Vec4ZPhi.dot tetSum tetV1) * embedLatticeZPhi (Vec4ZPhi.dot tetSum tetV1)) := by
          rw [← CReal.mul_assoc, CReal.mul_comm (CReal.ofRat ((1 : RatQ) / 8))]
    _ = embedLatticeZPhi (Vec4ZPhi.dot tetSum tetV1) * embedLatticeZPhi (Vec4ZPhi.dot tetSum tetV1) := by
          rw [h8eq, CReal.one_mul]

/-- Upgrade 11 (`v120_covering_gap_and_annihilating_quad_exact`):
    Strict `CReal` separation `thetaPackV120 < thetaCovV120` (via `cos^2(thetaCov) < cos^2(thetaPack)`),
    double-angle identity, and exact `CReal` annihilating quadratic `4*y^2 + 2*y - 11 = 0`. -/
theorem creal_v120_covering_gap_and_annihilating_quad_exact :
    CReal.lt (cosCReal thetaCovV120 * cosCReal thetaCovV120)
             (cosCReal thetaPackV120 * cosCReal thetaPackV120) ∧
    thetaPackV120 ≤ thetaCovV120 ∧ thetaPackV120 ≠ thetaCovV120 ∧
    CReal.ofRat 2 * (2 * cosCReal (thetaCovV120 + thetaCovV120)) = embedLatticeZPhi v120CovDoubleNum ∧
    CReal.ofRat 4 * (2 * cosCReal (thetaCovV120 + thetaCovV120)) * (2 * cosCReal (thetaCovV120 + thetaCovV120)) +
      CReal.ofRat 2 * (2 * cosCReal (thetaCovV120 + thetaCovV120)) - CReal.ofRat 11 = 0 := by
  have hcos_pack_sq : cosCReal thetaPackV120 * cosCReal thetaPackV120 = (2 + phiCReal) * CReal.ofRat ((1 : RatQ) / 4) := by
    have h4 := creal_v120_packing_exact.2.2.2.2.1
    have hm := congrArg (fun t => t * CReal.ofRat ((1 : RatQ) / 4)) h4
    rw [CReal.mul_assoc 4 (cosCReal thetaPackV120), CReal.mul_comm (4 : CReal),
        CReal.mul_assoc _ (4 : CReal)] at hm
    have h1 : (4 : CReal) * CReal.ofRat ((1 : RatQ) / 4) = 1 := by
      change CReal.ofRat 4 * CReal.ofRat ((1 : RatQ) / 4) = 1
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rwa [h1, CReal.mul_one] at hm
  -- `cos^2(thetaPack) - cos^2(thetaCov) = (2 - phi)/8 >= (2 - 5/3)/8 = 1/24 > 0`!
  have hgap : CReal.lt (cosCReal thetaCovV120 * cosCReal thetaCovV120)
                       (cosCReal thetaPackV120 * cosCReal thetaPackV120) := by
    rw [thetaCovV120_props.2.2.2.1, hcos_pack_sq]
    refine ⟨(1 : RatQ) / 24, by decide, ?_⟩
    have h1 : (2 + 3 * phiCReal) * CReal.ofRat ((1 : RatQ) / 8) + CReal.ofRat ((1 : RatQ) / 24) =
        (2 + 3 * phiCReal + CReal.ofRat ((1 : RatQ) / 3)) * CReal.ofRat ((1 : RatQ) / 8) := by
      have h24 : CReal.ofRat ((1 : RatQ) / 24) = CReal.ofRat ((1 : RatQ) / 3) * CReal.ofRat ((1 : RatQ) / 8) := by
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      rw [h24, ← CReal.add_mul]
    have h2 : (2 + phiCReal) * CReal.ofRat ((1 : RatQ) / 4) = (4 + 2 * phiCReal) * CReal.ofRat ((1 : RatQ) / 8) := by
      have h28 : CReal.ofRat ((1 : RatQ) / 4) = CReal.ofRat 2 * CReal.ofRat ((1 : RatQ) / 8) := by
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      rw [h28, ← CReal.mul_assoc]
      apply congrArg (· * CReal.ofRat ((1 : RatQ) / 8))
      rw [CReal.add_mul]
      have h22 : (2 : CReal) * CReal.ofRat 2 = 4 := by
        change CReal.ofRat 2 * CReal.ofRat 2 = CReal.ofRat 4
        rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      rw [h22, CReal.mul_comm phiCReal (CReal.ofRat 2)]; rfl
    rw [h1, h2]
    apply creal_mul_le_mul_of_nonneg_right (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 8))
    -- Need `2 + 3*phi + 1/3 <= 4 + 2*phi`, i.e., `phi <= 5/3`!
    have hstep := creal_add_le_add (CReal.le_refl (CReal.ofRat ((7 : RatQ) / 3) + 2 * phiCReal)) phiCReal_le_five_thirds
    have hL : (CReal.ofRat ((7 : RatQ) / 3) + 2 * phiCReal) + phiCReal =
        2 + 3 * phiCReal + CReal.ofRat ((1 : RatQ) / 3) := by
      have h3p : 2 * phiCReal + phiCReal = 3 * phiCReal := by
        have hcomb : CReal.ofRat 2 * phiCReal + CReal.ofRat 1 * phiCReal = CReal.ofRat 3 * phiCReal := by
          rw [← CReal.add_mul, ← CReal.ofRat_add]
          apply congrArg (fun r => CReal.ofRat r * phiCReal); decide
        have h1p : CReal.ofRat 1 * phiCReal = phiCReal := CReal.one_mul phiCReal
        rw [h1p] at hcomb
        exact hcomb
      have h73 : CReal.ofRat ((7 : RatQ) / 3) = 2 + CReal.ofRat ((1 : RatQ) / 3) := by
        change _ = CReal.ofRat 2 + CReal.ofRat ((1 : RatQ) / 3)
        rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
      rw [CReal.add_assoc, h3p, h73, CReal.add_assoc 2, CReal.add_comm (CReal.ofRat ((1 : RatQ) / 3)),
          ← CReal.add_assoc 2]
    have hR : (CReal.ofRat ((7 : RatQ) / 3) + 2 * phiCReal) + CReal.ofRat ((5 : RatQ) / 3) =
        4 + 2 * phiCReal := by
      rw [CReal.add_assoc, CReal.add_comm (2 * phiCReal), ← CReal.add_assoc, ← CReal.ofRat_add]
      have : (7 : RatQ) / 3 + 5 / 3 = 4 := by decide
      rw [this]; rfl
    rwa [hL, hR] at hstep
  have hcos_le : cosCReal thetaCovV120 ≤ cosCReal thetaPackV120 := by
    have hc1_nn : (0 : CReal) ≤ cosCReal thetaCovV120 :=
      cosCReal_nonneg_on_0_piHalf thetaCovV120_props.1 thetaCovV120_props.2.1
    have hc2_nn : (0 : CReal) ≤ cosCReal thetaPackV120 := cosCReal_piDiv_nonneg (k := 10) (by decide)
    obtain ⟨e, he, hle⟩ := hgap
    have hsq_le : cosCReal thetaCovV120 * cosCReal thetaCovV120 ≤
        cosCReal thetaPackV120 * cosCReal thetaPackV120 := by
      have hadd := creal_add_le_add (CReal.le_refl (cosCReal thetaCovV120 * cosCReal thetaCovV120))
        (CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt he))
      have h0 : CReal.ofRat 0 = (0 : CReal) := rfl
      rw [h0, CReal.add_zero] at hadd
      exact CReal.le_trans hadd hle
    exact creal_le_of_sq_le_of_nonneg hc1_nn hc2_nn hsq_le
  have hpack_le_cov : thetaPackV120 ≤ thetaCovV120 := by
    apply le_of_cosCReal_ge_on_0_pi (piDiv_nonneg (k := 10) (by decide)) (piDiv_le_pi (k := 10) (by decide))
      thetaCovV120_props.1 (CReal.le_trans thetaCovV120_props.2.1 (by unfold piCReal; have h := creal_add_le_add (CReal.le_refl piHalf) piHalf_nonneg; rwa [CReal.add_zero] at h))
    exact hcos_le
  have hpack_ne_cov : thetaPackV120 ≠ thetaCovV120 := by
    intro heq
    rw [heq] at hgap
    exact creal_ne_of_lt hgap rfl
  have hmin : CReal.ofRat 4 * (2 * cosCReal (thetaCovV120 + thetaCovV120)) * (2 * cosCReal (thetaCovV120 + thetaCovV120)) +
      CReal.ofRat 2 * (2 * cosCReal (thetaCovV120 + thetaCovV120)) - CReal.ofRat 11 = 0 := by
    have hpoly : evalPolyCReal [-11, 2, 4] (2 * cosCReal (thetaCovV120 + thetaCovV120)) = 0 := by
      apply evalPolyCReal_zero_of_evalClearedPolyRing_zero latticeZPhiRingEmbed
        [-11, 2, 4] v120CovDoubleNum 2 (by decide) _ thetaCovV120_props.2.2.2.2.2
      rw [← evalClearedZPhi_eq_evalClearedPolyRing]
      exact v120_covering_gap_and_annihilating_quad_exact.2.2
    let y := 2 * cosCReal (thetaCovV120 + thetaCovV120)
    simp only [evalPolyCReal, CReal.mul_zero, CReal.add_zero, CReal.mul_add] at hpoly
    have h4 : CReal.ofRat (RatQ.ofInt 4) = CReal.ofRat 4 := congrArg CReal.ofRat (by decide)
    have h2 : CReal.ofRat (RatQ.ofInt 2) = CReal.ofRat 2 := congrArg CReal.ofRat (by decide)
    have h11 : CReal.ofRat (RatQ.ofInt (-11)) = -(CReal.ofRat 11) := by
      rw [← CReal.ofRat_neg]; exact congrArg CReal.ofRat (by decide)
    rw [h4, h2, h11] at hpoly
    have hre : -(CReal.ofRat 11) + (y * CReal.ofRat 2 + y * (y * CReal.ofRat 4)) =
        CReal.ofRat 4 * y * y + CReal.ofRat 2 * y - CReal.ofRat 11 := by
      rw [CReal.mul_comm y (CReal.ofRat 2), CReal.mul_comm y (CReal.ofRat 4),
          ← CReal.mul_assoc y (CReal.ofRat 4) y, CReal.mul_comm y (CReal.ofRat 4),
          CReal.add_comm (CReal.ofRat 2 * y), CReal.add_comm (-(CReal.ofRat 11)), ← CReal.sub_eq_add_neg]
    rwa [hre] at hpoly
  exact ⟨hgap, hpack_le_cov, hpack_ne_cov, thetaCovV120_props.2.2.2.2.2, hmin⟩

/-- Upgrade 12 (`v120_v600_algebraic_complementarity_identities`):
    EXACT constructive `CReal` complementarity between `V120` covering and `V600` packing:
      `thetaCovV120 + thetaPackV600 = pi / 6`,
    plus exact `V600` double-angle annihilating quadratic `4*t^2 - 2*t - 11 = 0`. -/
theorem creal_v120_v600_complementary_pi_over_6_duality :
    thetaCovV120 + thetaPackV600 = piDiv 6 ∧
    cosCReal thetaCovV120 = phiCReal * phiCReal * CReal.ofRat ((1 : RatQ) / 4) * sqrt2CReal ∧
    cosCReal thetaPackV600 = sqrt3CReal * phiCReal * CReal.ofRat ((1 : RatQ) / 4) * sqrt2CReal ∧
    CReal.ofRat 4 * (2 * cosCReal (thetaPackV600 + thetaPackV600)) * (2 * cosCReal (thetaPackV600 + thetaPackV600)) -
      CReal.ofRat 2 * (2 * cosCReal (thetaPackV600 + thetaPackV600)) - CReal.ofRat 11 = 0 := by
  have hsum_eq : thetaCovV120 + thetaPackV600 = piDiv 6 := by
    have h0 : (0 : CReal) ≤ thetaCovV120 + thetaPackV600 := by
      have h := creal_add_le_add thetaCovV120_props.1 thetaPackV600_props.1
      rwa [CReal.zero_add] at h
    have hpi : thetaCovV120 + thetaPackV600 ≤ piCReal :=
      creal_add_le_add thetaCovV120_props.2.1 thetaPackV600_props.2.1
    apply cosCReal_inj_on_0_pi h0 hpi (piDiv_nonneg (k := 6) (by decide)) (piDiv_le_pi (k := 6) (by decide))
    rw [cosCReal_add, cosCReal_piDiv_six,
        thetaCovV120_props.2.2.1, thetaCovV120_props.2.2.2.2.1,
        thetaPackV600_props.2.2.1, thetaPackV600_props.2.2.2.2.1]
    -- Both terms factor out `sqrt3CReal * (1/8)`, leaving `phi^3 - (phi - 1)*(2 - phi) = 4`!
    let q4 := CReal.ofRat ((1 : RatQ) / 4)
    have hq8 : q4 * q4 * 2 = CReal.ofRat ((1 : RatQ) / 8) := by
      dsimp only [q4]
      change CReal.ofRat ((1 : RatQ) / 4) * CReal.ofRat ((1 : RatQ) / 4) * CReal.ofRat 2 = _
      rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    have ht1 : (phiCReal * phiCReal * q4 * sqrt2CReal) * (sqrt3CReal * phiCReal * q4 * sqrt2CReal) =
        sqrt3CReal * (phiCReal * phiCReal * phiCReal) * CReal.ofRat ((1 : RatQ) / 8) := by
      have hre : (phiCReal * phiCReal * q4 * sqrt2CReal) * (sqrt3CReal * phiCReal * q4 * sqrt2CReal) =
          (sqrt3CReal * (phiCReal * phiCReal * phiCReal)) * ((q4 * q4) * (sqrt2CReal * sqrt2CReal)) := by
        let A := phiCReal * phiCReal
        let B := sqrt3CReal * phiCReal
        change (A * q4 * sqrt2CReal) * (B * q4 * sqrt2CReal) = (sqrt3CReal * (A * phiCReal)) * (q4 * q4 * (sqrt2CReal * sqrt2CReal))
        rw [CReal.mul_assoc (A * q4), CReal.mul_left_comm sqrt2CReal (B * q4) sqrt2CReal,
            ← CReal.mul_assoc (A * q4) (B * q4), CReal.mul_assoc A q4 (B * q4),
            CReal.mul_left_comm q4 B q4, ← CReal.mul_assoc A B, CReal.mul_assoc (A * B)]
        congr 1
        dsimp only [B]
        rw [CReal.mul_left_comm A sqrt3CReal phiCReal]
      rw [hre, sqrt2CReal_sq, hq8]
    have ht2 : (sqrt3CReal * (phiCReal - 1) * q4 * sqrt2CReal) * ((2 - phiCReal) * q4 * sqrt2CReal) =
        sqrt3CReal * ((phiCReal - 1) * (2 - phiCReal)) * CReal.ofRat ((1 : RatQ) / 8) := by
      have hre : (sqrt3CReal * (phiCReal - 1) * q4 * sqrt2CReal) * ((2 - phiCReal) * q4 * sqrt2CReal) =
          (sqrt3CReal * ((phiCReal - 1) * (2 - phiCReal))) * ((q4 * q4) * (sqrt2CReal * sqrt2CReal)) := by
        let A := sqrt3CReal * (phiCReal - 1)
        let B := 2 - phiCReal
        change (A * q4 * sqrt2CReal) * (B * q4 * sqrt2CReal) = (sqrt3CReal * ((phiCReal - 1) * B)) * (q4 * q4 * (sqrt2CReal * sqrt2CReal))
        rw [CReal.mul_assoc (A * q4), CReal.mul_left_comm sqrt2CReal (B * q4) sqrt2CReal,
            ← CReal.mul_assoc (A * q4) (B * q4), CReal.mul_assoc A q4 (B * q4),
            CReal.mul_left_comm q4 B q4, ← CReal.mul_assoc A B, CReal.mul_assoc (A * B)]
        congr 1
        dsimp only [A]
        rw [CReal.mul_assoc]
      rw [hre, sqrt2CReal_sq, hq8]
    have hdiff4 : phiCReal * phiCReal * phiCReal - (phiCReal - 1) * (2 - phiCReal) = CReal.ofRat 4 := by
      have hsrc := congrArg embedLatticeZPhi v120_v600_algebraic_complementarity_identities.2.2.2.1
      rw [embedLatticeZPhi_sub, embedLatticeZPhi_mul, embedLatticeZPhi_mul, embedLatticeZPhi_phiSq,
          embedLatticeZPhi_phi, embedLatticeZPhi_phiInv, embedLatticeZPhi_phiInvSq, embedLatticeZPhi_ofInt] at hsrc
      exact hsrc
    rw [ht1, ht2, ← CReal.sub_mul, ← CReal.mul_sub, hdiff4, CReal.mul_assoc, ← CReal.ofRat_mul,
        CReal.mul_comm sqrt3CReal]
    apply congrArg (fun r => CReal.ofRat r * sqrt3CReal); decide
  have hmin600 : CReal.ofRat 4 * (2 * cosCReal (thetaPackV600 + thetaPackV600)) * (2 * cosCReal (thetaPackV600 + thetaPackV600)) -
      CReal.ofRat 2 * (2 * cosCReal (thetaPackV600 + thetaPackV600)) - CReal.ofRat 11 = 0 := by
    have hpoly : evalPolyCReal [-11, -2, 4] (2 * cosCReal (thetaPackV600 + thetaPackV600)) = 0 := by
      apply evalPolyCReal_zero_of_evalClearedPolyRing_zero latticeZPhiRingEmbed
        [-11, -2, 4] v600PackDoubleNum 2 (by decide) _ thetaPackV600_props.2.2.2.2.2
      rw [← evalClearedZPhi_eq_evalClearedPolyRing]
      exact v120_v600_algebraic_complementarity_identities.2.2.2.2
    let y := 2 * cosCReal (thetaPackV600 + thetaPackV600)
    simp only [evalPolyCReal, CReal.mul_zero, CReal.add_zero, CReal.mul_add] at hpoly
    have h4 : CReal.ofRat (RatQ.ofInt 4) = CReal.ofRat 4 := congrArg CReal.ofRat (by decide)
    have hm2 : CReal.ofRat (RatQ.ofInt (-2)) = -(CReal.ofRat 2) := by
      rw [← CReal.ofRat_neg]; exact congrArg CReal.ofRat (by decide)
    have h11 : CReal.ofRat (RatQ.ofInt (-11)) = -(CReal.ofRat 11) := by
      rw [← CReal.ofRat_neg]; exact congrArg CReal.ofRat (by decide)
    rw [h4, hm2, h11] at hpoly
    have hre : -(CReal.ofRat 11) + (y * -(CReal.ofRat 2) + y * (y * CReal.ofRat 4)) =
        CReal.ofRat 4 * y * y - CReal.ofRat 2 * y - CReal.ofRat 11 := by
      rw [CReal.mul_neg, CReal.mul_comm y (CReal.ofRat 2), CReal.mul_comm y (CReal.ofRat 4),
          ← CReal.mul_assoc y (CReal.ofRat 4) y, CReal.mul_comm y (CReal.ofRat 4),
          CReal.add_comm (-(CReal.ofRat 2 * y)), ← CReal.sub_eq_add_neg,
          CReal.add_comm (-(CReal.ofRat 11)), ← CReal.sub_eq_add_neg]
    rwa [hre] at hpoly
  exact ⟨hsum_eq, thetaCovV120_props.2.2.1, thetaPackV600_props.2.2.1, hmin600⟩

/-- Upgrade 13 (`v120_packing_vs_covering_chebyshev_obstruction`):
    **PART A FLAGSHIP `CReal` THEOREM:**
    Unconditional separation of `V120` rational packing (`thetaPackV120 = pi/10`, `IsRealPiRational`)
    vs irrational covering (`¬ IsRealPiRational thetaCovV120`), exact `V600` packing irrationality,
    exact `thetaCovV120 + thetaPackV600 = pi/6` complementarity, and strict covering gap! -/
theorem creal_v120_rational_packing_vs_irrational_covering_pi_defect :
    IsRealPiRational thetaPackV120 ∧
    2 * cosCReal alphaNnV120 = phiCReal ∧
    ¬ IsRealPiRational thetaCovV120 ∧
    ¬ IsRealPiRational thetaPackV600 ∧
    thetaCovV120 + thetaPackV600 = piDiv 6 ∧
    CReal.lt (cosCReal thetaCovV120 * cosCReal thetaCovV120)
             (cosCReal thetaPackV120 * cosCReal thetaPackV120) :=
  ⟨creal_v120_packing_exact.2.1,
   creal_v120_packing_exact.2.2.2.1,
   creal_v120_covering_irrational_over_pi.1,
   creal_v600_packing_irrational_over_pi.1,
   creal_v120_v600_complementary_pi_over_6_duality.1,
   creal_v120_covering_gap_and_annihilating_quad_exact.1⟩

/-! ### Part 7: Complete 1-to-1 Unconditional `CReal` Upgrade of `LatticeIsotropy.V720Covering` (3 Theorems) -/

/-- Upgrade 14 (`v720_cosSq_to_double_angle_exact`):
    Unconditional `CReal` double-angle identity for `thetaCovV720`:
      `cos^2(thetaCovV720) = embedLatticeS2 v720CosSqNum / 604` and
      `151 * (2 * cos(2 * thetaCovV720)) = embedLatticeS2 v720CovDoubleNum`! -/
theorem creal_v720_cosSq_to_double_angle_exact :
    cosCReal thetaCovV720 * cosCReal thetaCovV720 =
      embedLatticeS2 v720CosSqNum * CReal.ofRat ((1 : RatQ) / 604) ∧
    CReal.ofRat 151 * (2 * cosCReal (thetaCovV720 + thetaCovV720)) =
      embedLatticeS2 v720CovDoubleNum :=
  ⟨thetaCovV720_props.2.2.1, thetaCovV720_props.2.2.2⟩

/-- Upgrade 15 (`v720_chamber_cone_covering_bound`):
    **PART C CHAMBER CONE COVERING BOUND ON `CReal`:**
    For EVERY point `x = conePoint a0 a1 a2 a3` in the closed fundamental `H_4` orthoscheme `Delta`
    (`a_i >= 0` in `Z[phi, sqrt(2)]`), EITHER `ray0 ∈ v120S2` OR `ray3 ∈ v600S2` satisfies
    `0 <= <x, ray_k>` AND
      `cos^2(thetaCovV720) * (||x||^2 * 16)  <=  <x, ray_k>^2` on `CReal`! -/
theorem creal_v720_chamber_cone_covering_bound_exact (a0 a1 a2 a3 : ZPhiSqrt2)
    (h0 : ZPhiSqrt2.nonneg a0) (h1 : ZPhiSqrt2.nonneg a1)
    (h2 : ZPhiSqrt2.nonneg a2) (h3 : ZPhiSqrt2.nonneg a3) :
    let x := conePoint a0 a1 a2 a3
    ((0 : CReal) ≤ embedLatticeS2 (Vec4S2.dot x ray0) ∧
     cosCReal thetaCovV720 * cosCReal thetaCovV720 * (embedLatticeS2 (Vec4S2.normSq x) * CReal.ofRat 16) ≤
       embedLatticeS2 (Vec4S2.dot x ray0) * embedLatticeS2 (Vec4S2.dot x ray0)) ∨
    ((0 : CReal) ≤ embedLatticeS2 (Vec4S2.dot x ray3) ∧
     cosCReal thetaCovV720 * cosCReal thetaCovV720 * (embedLatticeS2 (Vec4S2.normSq x) * CReal.ofRat 16) ≤
       embedLatticeS2 (Vec4S2.dot x ray3) * embedLatticeS2 (Vec4S2.dot x ray3)) := by
  intro x
  have hlift : ∀ u : Vec4S2,
      ZPhiSqrt2.le (ZPhiSqrt2.ofInt 4 * v720CosSqNum * Vec4S2.normSq x)
                   (ZPhiSqrt2.ofInt 151 * (Vec4S2.dot x u * Vec4S2.dot x u)) →
      cosCReal thetaCovV720 * cosCReal thetaCovV720 * (embedLatticeS2 (Vec4S2.normSq x) * CReal.ofRat 16) ≤
        embedLatticeS2 (Vec4S2.dot x u) * embedLatticeS2 (Vec4S2.dot x u) := by
    intro u hle
    have hcr := embedLatticeS2_le hle
    simp only [embedLatticeS2_mul, embedLatticeS2_ofInt] at hcr
    have hm := creal_mul_le_mul_of_nonneg_left
      (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 1 / 151)) hcr
    have hR : CReal.ofRat ((1 : RatQ) / 151) *
        (CReal.ofRat (RatQ.ofInt 151) * (embedLatticeS2 (Vec4S2.dot x u) * embedLatticeS2 (Vec4S2.dot x u))) =
        embedLatticeS2 (Vec4S2.dot x u) * embedLatticeS2 (Vec4S2.dot x u) := by
      rw [← CReal.mul_assoc, ← CReal.ofRat_mul]
      have h1 : ((1 : RatQ) / 151) * RatQ.ofInt 151 = 1 := by decide
      rw [h1]; exact CReal.one_mul _
    have hL : CReal.ofRat ((1 : RatQ) / 151) *
        (CReal.ofRat (RatQ.ofInt 4) * embedLatticeS2 v720CosSqNum * embedLatticeS2 (Vec4S2.normSq x)) =
        cosCReal thetaCovV720 * cosCReal thetaCovV720 * (embedLatticeS2 (Vec4S2.normSq x) * CReal.ofRat 16) := by
      rw [thetaCovV720_props.2.2.1]
      have hq : CReal.ofRat ((1 : RatQ) / 151) * CReal.ofRat (RatQ.ofInt 4) =
          CReal.ofRat ((1 : RatQ) / 604) * CReal.ofRat 16 := by
        rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      rw [← CReal.mul_assoc (CReal.ofRat ((1 : RatQ) / 151)),
          ← CReal.mul_assoc (CReal.ofRat ((1 : RatQ) / 151)), hq]
      let V := embedLatticeS2 v720CosSqNum
      let N := embedLatticeS2 (Vec4S2.normSq x)
      let Q6 := CReal.ofRat ((1 : RatQ) / 604)
      let S16 := CReal.ofRat 16
      change Q6 * S16 * V * N = V * Q6 * (N * S16)
      rw [CReal.mul_assoc (Q6 * S16) V N, CReal.mul_assoc Q6 S16 (V * N),
          CReal.mul_left_comm S16 V N, CReal.mul_comm S16 N,
          CReal.mul_left_comm Q6 V (N * S16), ← CReal.mul_assoc V Q6 (N * S16),
          CReal.mul_assoc V Q6 (N * S16)]
    rwa [hL, hR] at hm
  rcases v720_chamber_cone_covering_bound a0 a1 a2 a3 h0 h1 h2 h3 with ⟨hdot0, hR0⟩ | ⟨hdot3, hR3⟩
  · exact Or.inl ⟨embedLatticeS2_nonneg hdot0, hlift ray0 hR0⟩
  · exact Or.inr ⟨embedLatticeS2_nonneg hdot3, hlift ray3 hR3⟩

/-- Upgrade 16 (`partC_v720_chamber_tight_and_chebyshev_obstruction`):
    **PART C FLAGSHIP `CReal` THEOREM:**
    Exact chamber tightness at `bisW1` on `CReal`, annihilating primitive quartic at
    `2*cos(2*thetaCovV720)`, AND unconditional `¬ IsRealPiRational thetaCovV720`! -/
theorem creal_partC_v720_chamber_tight_and_pi_defect :
    embedLatticeS2 (Vec4S2.dot bisW1 ray0) = embedLatticeS2 (Vec4S2.dot bisW1 ray3) ∧
    cosCReal thetaCovV720 * cosCReal thetaCovV720 * (embedLatticeS2 (Vec4S2.normSq bisW1) * CReal.ofRat 16) =
      embedLatticeS2 (Vec4S2.dot bisW1 ray0) * embedLatticeS2 (Vec4S2.dot bisW1 ray0) ∧
    evalPolyCReal [-1759, -1822, 89, 582, 151] (2 * cosCReal (thetaCovV720 + thetaCovV720)) = 0 ∧
    ¬ IsRealPiRational thetaCovV720 := by
  have hbis := congrArg embedLatticeS2 partC_v720_chamber_tight_and_chebyshev_obstruction.1.2.1
  have htight : cosCReal thetaCovV720 * cosCReal thetaCovV720 *
      (embedLatticeS2 (Vec4S2.normSq bisW1) * CReal.ofRat 16) =
      embedLatticeS2 (Vec4S2.dot bisW1 ray0) * embedLatticeS2 (Vec4S2.dot bisW1 ray0) := by
    have hcert := congrArg embedLatticeS2 partC_v720_chamber_tight_and_chebyshev_obstruction.1.2.2.1
    unfold certForm at hcert
    rw [embedLatticeS2_sub, embedLatticeS2_mul, embedLatticeS2_mul, embedLatticeS2_mul, embedLatticeS2_mul,
        embedLatticeS2_ofInt, embedLatticeS2_ofInt, embedLatticeS2_zero] at hcert
    have heq := congrArg (fun t => t + CReal.ofRat (RatQ.ofInt 4) * embedLatticeS2 v720CosSqNum *
      embedLatticeS2 (Vec4S2.dot bisW1 bisW1)) hcert
    rw [CReal.sub_add_cancel, CReal.zero_add] at heq
    have hm := congrArg (fun t => CReal.ofRat ((1 : RatQ) / 151) * t) heq.symm
    have hR : CReal.ofRat ((1 : RatQ) / 151) *
        (CReal.ofRat (RatQ.ofInt 151) * (embedLatticeS2 (Vec4S2.dot bisW1 ray0) * embedLatticeS2 (Vec4S2.dot bisW1 ray0))) =
        embedLatticeS2 (Vec4S2.dot bisW1 ray0) * embedLatticeS2 (Vec4S2.dot bisW1 ray0) := by
      rw [← CReal.mul_assoc, ← CReal.ofRat_mul]
      have h1 : ((1 : RatQ) / 151) * RatQ.ofInt 151 = 1 := by decide
      rw [h1]; exact CReal.one_mul _
    have hL : CReal.ofRat ((1 : RatQ) / 151) *
        (CReal.ofRat (RatQ.ofInt 4) * embedLatticeS2 v720CosSqNum * embedLatticeS2 (Vec4S2.dot bisW1 bisW1)) =
        cosCReal thetaCovV720 * cosCReal thetaCovV720 * (embedLatticeS2 (Vec4S2.normSq bisW1) * CReal.ofRat 16) := by
      rw [thetaCovV720_props.2.2.1]
      have hq : CReal.ofRat ((1 : RatQ) / 151) * CReal.ofRat (RatQ.ofInt 4) =
          CReal.ofRat ((1 : RatQ) / 604) * CReal.ofRat 16 := by
        rw [← CReal.ofRat_mul, ← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
      rw [← CReal.mul_assoc (CReal.ofRat ((1 : RatQ) / 151)),
          ← CReal.mul_assoc (CReal.ofRat ((1 : RatQ) / 151)), hq]
      let V := embedLatticeS2 v720CosSqNum
      let N := embedLatticeS2 (Vec4S2.dot bisW1 bisW1)
      let Q6 := CReal.ofRat ((1 : RatQ) / 604)
      let S16 := CReal.ofRat 16
      change Q6 * S16 * V * N = V * Q6 * (N * S16)
      rw [CReal.mul_assoc (Q6 * S16) V N, CReal.mul_assoc Q6 S16 (V * N),
          CReal.mul_left_comm S16 V N, CReal.mul_comm S16 N,
          CReal.mul_left_comm Q6 V (N * S16), ← CReal.mul_assoc V Q6 (N * S16),
          CReal.mul_assoc V Q6 (N * S16)]
    rwa [hL, hR] at hm
  exact ⟨hbis, htight, creal_v720_cov_double_annihilating_quartic, creal_v720_covering_irrational_over_pi.1⟩

end SchurLatticeUpgrade.Lattice
