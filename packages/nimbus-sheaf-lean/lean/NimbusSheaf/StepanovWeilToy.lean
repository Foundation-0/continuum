/-
SPDX-License-Identifier: Apache-2.0
NimbusSheaf/StepanovWeilToy.lean

Clean-room Pure-Init Lean 4.36.0 finite-dimensional rational algebraic model of
Weil-type quadratic self-pairings, 2x2 Hodge-index / Cauchy-Schwarz determinant
equivalence, Kronecker power-tower positivity and gap amplification, and indefinite
signature (1, n) / (2, n) minor obstructions.

STRICT SCOPE DISCLOSURE:
This module formalizes finite-dimensional rational quadratic forms, Gram determinants,
Kronecker tensor powers, and finite-signature obstructions over `RatQ`. It makes ZERO
claim regarding the analytic Riemann Hypothesis, infinite-dimensional adelic automorphic
forms, or convergence of infinite period determinants.

Zero Mathlib, zero Float, zero Classical.choice, zero sorryAx, zero native_decide.
-/

import NimbusSheaf.RatQ

namespace NimbusSheaf

-- ============================================================================
-- 1. Finite Weil-Type Bilinear / Quadratic Self-Pairing Forms
-- ============================================================================

def bilinForm {n : Nat} (G : Mat n n) (u v : Vec n) : RatQ :=
  vecDot n u (matVecMul G v)

def quadForm {n : Nat} (G : Mat n n) (v : Vec n) : RatQ :=
  bilinForm G v v

def IsSymmMat {n : Nat} (G : Mat n n) : Prop :=
  matTranspose G = G

def IsPSDMat {n : Nat} (G : Mat n n) : Prop :=
  ∀ v : Vec n, (0 : RatQ) ≤ quadForm G v

def indicatorVec {n : Nat} (S : Fin n → Bool) : Vec n :=
  fun i => if S i then 1 else 0

def twoVecCombo {n : Nat} (u v : Vec n) (c : RatQ) : Vec n :=
  vecAdd u (vecScale c v)

def det2 (a b d : RatQ) : RatQ :=
  a * d - b * b

def gramDet2 {n : Nat} (G : Mat n n) (u v : Vec n) : RatQ :=
  det2 (bilinForm G u u) (bilinForm G u v) (bilinForm G v v)

def det3 (A : Mat 3 3) : RatQ :=
  let a00 := A ⟨0, by omega⟩ ⟨0, by omega⟩
  let a01 := A ⟨0, by omega⟩ ⟨1, by omega⟩
  let a02 := A ⟨0, by omega⟩ ⟨2, by omega⟩
  let a10 := A ⟨1, by omega⟩ ⟨0, by omega⟩
  let a11 := A ⟨1, by omega⟩ ⟨1, by omega⟩
  let a12 := A ⟨1, by omega⟩ ⟨2, by omega⟩
  let a20 := A ⟨2, by omega⟩ ⟨0, by omega⟩
  let a21 := A ⟨2, by omega⟩ ⟨1, by omega⟩
  let a22 := A ⟨2, by omega⟩ ⟨2, by omega⟩
  a00 * (a11 * a22 - a12 * a21)
  - a01 * (a10 * a22 - a12 * a20)
  + a02 * (a10 * a21 - a11 * a20)

theorem bilinForm_symm {n : Nat} (G : Mat n n) (hG : IsSymmMat G) (u v : Vec n) :
    bilinForm G u v = bilinForm G v u := by
  unfold bilinForm
  rw [vecDot_comm, vecDot_matVecMul_left, hG]

theorem quadForm_twoVecCombo {n : Nat} (G : Mat n n) (hG : IsSymmMat G)
    (u v : Vec n) (c : RatQ) :
    quadForm G (twoVecCombo u v c)
      = quadForm G u + (2 : RatQ) * bilinForm G u v * c + quadForm G v * (c * c) := by
  unfold quadForm bilinForm twoVecCombo
  rw [matVecMul_add, matVecMul_scale,
      vecDot_add_left, vecDot_add_right, vecDot_add_right,
      vecDot_scale_left, vecDot_scale_left, vecDot_scale_right, vecDot_scale_right]
  have hsym : vecDot n v (matVecMul G u) = vecDot n u (matVecMul G v) :=
    bilinForm_symm G hG v u
  rw [hsym]
  have h2 : (2 : RatQ) = (1 : RatQ) + (1 : RatQ) := by decide
  rw [h2, RatQ.right_distrib (1 : RatQ) (1 : RatQ), RatQ.one_mul, RatQ.right_distrib]
  have hmid : c * vecDot n u (matVecMul G v) = vecDot n u (matVecMul G v) * c :=
    RatQ.mul_comm _ _
  have hlast : c * (c * vecDot n v (matVecMul G v)) = vecDot n v (matVecMul G v) * (c * c) := by
    rw [← RatQ.mul_assoc, RatQ.mul_comm]
  rw [hmid, hlast, RatQ.add_assoc, ← RatQ.add_assoc (vecDot n u (matVecMul G v) * c),
      ← RatQ.add_assoc (vecDot n u (matVecMul G u))]

-- ============================================================================
-- 2. Exact 2x2 Hodge-Index / Cauchy-Schwarz Determinant Equivalence
-- ============================================================================

/-- Exact algebraic equivalence for rational quadratics:
`a + 2 b c + d c^2 >= 0` for ALL `c : RatQ` if and only if
`a >= 0`, `d >= 0`, and `det2 a b d = a d - b^2 >= 0`. -/
theorem quadPoly_nonneg_iff_det2_nonneg (a b d : RatQ) :
    (∀ c : RatQ, (0 : RatQ) ≤ a + (2 : RatQ) * b * c + d * (c * c))
    ↔ ((0 : RatQ) ≤ a ∧ (0 : RatQ) ≤ d ∧ (0 : RatQ) ≤ det2 a b d) := by
  constructor
  · intro hall
    have ha : (0 : RatQ) ≤ a := by
      have h0 := hall 0
      rw [RatQ.mul_zero, RatQ.mul_zero, RatQ.mul_zero, RatQ.add_zero, RatQ.add_zero] at h0
      exact h0
    have hd : (0 : RatQ) ≤ d := by
      apply RatQ.le_of_not_lt
      intro hd_neg
      have hnd_pos : (0 : RatQ) < -d := RatQ.neg_pos_of_neg hd_neg
      have hnd_ne : -d ≠ 0 := RatQ.ne_of_gt hnd_pos
      let M : RatQ := RatQ.abs a + (2 : RatQ) * RatQ.abs b
      have hM_nn : (0 : RatQ) ≤ M :=
        RatQ.add_nonneg (RatQ.abs_nonneg a)
          (RatQ.mul_nonneg (by decide : (0 : RatQ) ≤ 2) (RatQ.abs_nonneg b))
      let c : RatQ := (M + 1) / (-d) + 1
      have hfrac_pos : (0 : RatQ) < (M + 1) / (-d) :=
        RatQ.div_pos (RatQ.add_pos_of_nonneg_of_pos hM_nn RatQ.zero_lt_one) hnd_pos
      have hc_gt1 : (1 : RatQ) < c := by
        have h := RatQ.add_lt_add_right hfrac_pos 1
        rw [RatQ.zero_add] at h
        exact h
      have hc_ge1 : (1 : RatQ) ≤ c := RatQ.le_of_lt hc_gt1
      have hc_pos : (0 : RatQ) < c := RatQ.lt_trans RatQ.zero_lt_one hc_gt1
      have hnd_c : (-d) * c = M + 1 + (-d) := by
        calc (-d) * c = (-d) * ((M + 1) / (-d)) + (-d) * 1 := RatQ.left_distrib _ _ _
          _ = ((M + 1) / (-d)) * (-d) + (-d) := by rw [RatQ.mul_comm (-d), RatQ.mul_one]
          _ = M + 1 + (-d) := by rw [RatQ.div_mul_cancel _ hnd_ne]
      have hnd_c_gt : M < (-d) * c := by
        rw [hnd_c]
        have h1d : (0 : RatQ) < (1 : RatQ) + (-d) :=
          RatQ.add_pos_of_pos_of_nonneg RatQ.zero_lt_one (RatQ.le_of_lt hnd_pos)
        have h := RatQ.add_lt_add_left h1d M
        rw [RatQ.add_zero, ← RatQ.add_assoc] at h
        exact h
      have hnd_c2_gt : M * c < (-d) * (c * c) := by
        have hm := RatQ.mul_lt_mul_of_pos_right hnd_c_gt hc_pos
        rw [RatQ.mul_assoc] at hm
        exact hm
      have hlin_le : a + (2 : RatQ) * b * c ≤ M * c := by
        have ha_le : a ≤ RatQ.abs a * c :=
          RatQ.le_trans (RatQ.le_abs_self a) (by
            have h1 := RatQ.mul_le_mul_of_nonneg_left hc_ge1 (RatQ.abs_nonneg a)
            rw [RatQ.mul_one] at h1
            exact h1)
        have hb_le : (2 : RatQ) * b * c ≤ (2 : RatQ) * RatQ.abs b * c := by
          have h2c_nn : (0 : RatQ) ≤ (2 : RatQ) * c :=
            RatQ.mul_nonneg (by decide : (0 : RatQ) ≤ 2) (RatQ.le_of_lt hc_pos)
          have h1 := RatQ.mul_le_mul_of_nonneg_left (RatQ.le_abs_self b) (by decide : (0 : RatQ) ≤ 2)
          exact RatQ.mul_le_mul_of_nonneg_right h1 (RatQ.le_of_lt hc_pos)
        have hsum := RatQ.add_le_add ha_le hb_le
        rw [← RatQ.right_distrib (RatQ.abs a) ((2 : RatQ) * RatQ.abs b) c] at hsum
        exact hsum
      have hlt : a + (2 : RatQ) * b * c < (-d) * (c * c) :=
        RatQ.lt_of_le_of_lt hlin_le hnd_c2_gt
      have hneg_val : a + (2 : RatQ) * b * c + d * (c * c) < 0 := by
        have h := RatQ.add_lt_add_right hlt (d * (c * c))
        rw [RatQ.neg_mul, RatQ.neg_add_cancel] at h
        exact h
      exact RatQ.not_lt_of_le (hall c) hneg_val
    have hdet : (0 : RatQ) ≤ det2 a b d := by
      unfold det2
      by_cases hd0 : d = 0
      · rw [hd0, RatQ.mul_zero, RatQ.zero_sub]
        by_cases hb0 : b = 0
        · rw [hb0, RatQ.zero_mul, RatQ.neg_zero]; exact RatQ.le_refl 0
        · exfalso
          have h2b_ne : (2 : RatQ) * b ≠ 0 := RatQ.mul_ne_zero (by decide) hb0
          let c : RatQ := (-(a + 1)) / ((2 : RatQ) * b)
          have hc := hall c
          rw [hd0, RatQ.zero_mul, RatQ.add_zero] at hc
          have h2bc : (2 : RatQ) * b * c = -(a + 1) := by
            rw [RatQ.mul_comm ((2 : RatQ) * b) c, RatQ.div_mul_cancel _ h2b_ne]
          rw [h2bc, RatQ.neg_add, ← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add] at hc
          have hneg1 : (-1 : RatQ) < 0 := by decide
          exact RatQ.not_lt_of_le hc hneg1
      · have hd_pos : (0 : RatQ) < d := (RatQ.lt_iff_le_and_ne 0 d).mpr ⟨hd, fun h => hd0 h.symm⟩
        let c : RatQ := (-b) / d
        have hc := hall c
        have hmul := RatQ.mul_le_mul_of_nonneg_right hc (RatQ.le_of_lt hd_pos)
        rw [RatQ.zero_mul] at hmul
        have hcd : c * d = -b := RatQ.div_mul_cancel (-b) hd0
        have heval : (a + (2 : RatQ) * b * c + d * (c * c)) * d = a * d - b * b := by
          rw [RatQ.right_distrib, RatQ.right_distrib]
          have t2 : (2 : RatQ) * b * c * d = -((2 : RatQ) * (b * b)) := by
            rw [RatQ.mul_assoc ((2 : RatQ) * b) c d, hcd, RatQ.mul_neg, RatQ.mul_assoc]
          have t3 : d * (c * c) * d = b * b := by
            calc d * (c * c) * d
                = (c * d) * (c * d) := by
                    rw [RatQ.mul_comm d (c * c), RatQ.mul_assoc (c * c) d d,
                        RatQ.mul_assoc c c (d * d), RatQ.mul_left_comm c d d,
                        ← RatQ.mul_assoc c d (c * d)]
              _ = (-b) * (-b) := by rw [hcd]
              _ = b * b := RatQ.neg_mul_neg b b
          rw [t2, t3]
          have h2b : (2 : RatQ) * (b * b) = b * b + b * b := by
            have h2 : (2 : RatQ) = (1 : RatQ) + (1 : RatQ) := by decide
            rw [h2, RatQ.right_distrib, RatQ.one_mul]
          rw [h2b, RatQ.neg_add, RatQ.add_assoc (a * d), RatQ.add_assoc (-(b * b)),
              RatQ.neg_add_cancel, RatQ.add_zero, RatQ.sub_eq_add_neg]
        rw [heval] at hmul
        exact hmul
    exact ⟨ha, hd, hdet⟩
  · rintro ⟨ha, hd, hdet⟩ c
    unfold det2 at hdet
    by_cases hd0 : d = 0
    · rw [hd0, RatQ.mul_zero, RatQ.zero_sub] at hdet
      have hb2_le : b * b ≤ 0 := by
        have h := RatQ.neg_le_neg hdet
        rw [RatQ.neg_neg, RatQ.neg_zero] at h
        exact h
      have hb2_eq : b * b = 0 := RatQ.le_antisymm hb2_le (RatQ.sq_nonneg b)
      have hb0 : b = 0 := (RatQ.sq_eq_zero_iff b).mp hb2_eq
      rw [hd0, hb0, RatQ.mul_zero, RatQ.zero_mul, RatQ.zero_mul, RatQ.add_zero, RatQ.add_zero]
      exact ha
    · have hd_pos : (0 : RatQ) < d := (RatQ.lt_iff_le_and_ne 0 d).mpr ⟨hd, fun h => hd0 h.symm⟩
      apply RatQ.le_of_mul_pos_right hd_pos
      rw [RatQ.zero_mul]
      have hsq : (a + (2 : RatQ) * b * c + d * (c * c)) * d
          = (d * c + b) * (d * c + b) + (a * d - b * b) := by
        rw [RatQ.right_distrib, RatQ.right_distrib]
        rw [RatQ.right_distrib (d * c) b (d * c + b),
            RatQ.left_distrib (d * c) (d * c) b,
            RatQ.left_distrib b (d * c) b]
        have h2 : (2 : RatQ) * b * c * d = d * c * b + b * (d * c) := by
          have h21 : (2 : RatQ) = (1 : RatQ) + (1 : RatQ) := by decide
          have hc1 : b * c * d = d * c * b := by
            calc b * c * d = b * (c * d) := RatQ.mul_assoc _ _ _
              _ = b * (d * c) := by rw [RatQ.mul_comm c d]
              _ = d * c * b := RatQ.mul_comm _ _
          have hc2 : b * c * d = b * (d * c) := by
            rw [RatQ.mul_assoc, RatQ.mul_comm c d]
          rw [RatQ.mul_assoc (2 : RatQ) b c, RatQ.mul_assoc (2 : RatQ) (b * c) d,
              h21, RatQ.right_distrib, RatQ.one_mul]
          exact (congrArg (fun x => x + b * c * d) hc1).trans (congrArg (fun y => d * c * b + y) hc2)
        have hdc2 : d * (c * c) * d = d * c * (d * c) := by
          calc d * (c * c) * d
              = d * (c * (c * d)) := by rw [RatQ.mul_assoc d (c * c) d, RatQ.mul_assoc c c d]
            _ = d * (c * (d * c)) := by rw [RatQ.mul_comm c d]
            _ = d * c * (d * c) := (RatQ.mul_assoc d c (d * c)).symm
        rw [h2, hdc2, RatQ.sub_eq_add_neg]
        -- Group b*b + -(b*b) = 0 cleanly
        generalize a * d = x0
        generalize d * c * b = x1
        generalize b * (d * c) = x2
        generalize d * c * (d * c) = x3
        generalize b * b = x4
        calc (x0 + (x1 + x2)) + x3
            = (x3 + (x1 + x2)) + x0 := by
                rw [RatQ.add_comm x0 (x1 + x2), RatQ.add_assoc (x1 + x2) x0 x3,
                    RatQ.add_comm x0 x3, ← RatQ.add_assoc (x1 + x2) x3 x0,
                    RatQ.add_comm (x1 + x2) x3]
          _ = ((x3 + x1) + x2) + x0 := by rw [RatQ.add_assoc x3 x1 x2]
          _ = (((x3 + x1) + x2) + x0) + (x4 + (-x4)) := by
                rw [RatQ.add_neg_cancel, RatQ.add_zero]
          _ = (((x3 + x1) + x2) + x4) + (x0 + (-x4)) := by
                rw [RatQ.add_assoc ((x3 + x1) + x2) x0 (x4 + (-x4)),
                    RatQ.add_left_comm x0 x4 (-x4),
                    ← RatQ.add_assoc ((x3 + x1) + x2) x4 (x0 + (-x4))]
          _ = ((x3 + x1) + (x2 + x4)) + (x0 + (-x4)) := by
                rw [RatQ.add_assoc (x3 + x1) x2 x4]
      rw [hsq]
      exact RatQ.add_nonneg (RatQ.sq_nonneg (d * c + b)) hdet

/-- Exact 2x2 Hodge-Index / Cauchy-Schwarz Determinant Equivalence for Weil-type
self-pairings `W(1_A + c * 1_B) = <1_A + c * 1_B, G (1_A + c * 1_B)>` on any finite
rational inner-product space with symmetric operator `G`. -/
theorem weil_self_pairing_nonneg_iff_det2 {n : Nat} (G : Mat n n) (hG : IsSymmMat G)
    (u v : Vec n) :
    (∀ c : RatQ, (0 : RatQ) ≤ quadForm G (twoVecCombo u v c))
    ↔ ((0 : RatQ) ≤ quadForm G u ∧ (0 : RatQ) ≤ quadForm G v ∧ (0 : RatQ) ≤ gramDet2 G u v) := by
  have hrew : (∀ c : RatQ, (0 : RatQ) ≤ quadForm G (twoVecCombo u v c))
      ↔ (∀ c : RatQ, (0 : RatQ) ≤ quadForm G u + (2 : RatQ) * bilinForm G u v * c + quadForm G v * (c * c)) := by
    constructor
    · intro h c; rw [← quadForm_twoVecCombo G hG u v c]; exact h c
    · intro h c; rw [quadForm_twoVecCombo G hG u v c]; exact h c
  rw [hrew]
  exact quadPoly_nonneg_iff_det2_nonneg (quadForm G u) (bilinForm G u v) (quadForm G v)

theorem psd_implies_gramDet2_nonneg {n : Nat} (G : Mat n n) (hG : IsSymmMat G)
    (hPSD : IsPSDMat G) (u v : Vec n) :
    (0 : RatQ) ≤ gramDet2 G u v :=
  ((weil_self_pairing_nonneg_iff_det2 G hG u v).mp (fun c => hPSD (twoVecCombo u v c))).2.2

/-- Explicit negative-self-pairing constructor: whenever `d = W(v) > 0` and
`gramDet2 G u v < 0`, the explicit rational weight `c* = -b / d` produces a strictly
negative self-pairing `W(u + c* v) = gramDet2 G u v / d < 0`. -/
theorem det2_neg_explicit_violator {n : Nat} (G : Mat n n) (hG : IsSymmMat G)
    (u v : Vec n) (hd : (0 : RatQ) < quadForm G v) (hneg : gramDet2 G u v < 0) :
    let cStar : RatQ := -(bilinForm G u v) / quadForm G v
    quadForm G (twoVecCombo u v cStar) = gramDet2 G u v / quadForm G v
    ∧ quadForm G (twoVecCombo u v cStar) < 0 := by
  intro cStar
  have hd_ne : quadForm G v ≠ 0 := RatQ.ne_of_gt hd
  have heq : quadForm G (twoVecCombo u v cStar) = gramDet2 G u v / quadForm G v := by
    rw [quadForm_twoVecCombo G hG u v cStar]
    have hcd : cStar * bilinForm G v v = -(bilinForm G u v) :=
      RatQ.div_mul_cancel (-(bilinForm G u v)) hd_ne
    have hmul : (quadForm G u + (2 : RatQ) * bilinForm G u v * cStar + quadForm G v * (cStar * cStar))
        * quadForm G v = gramDet2 G u v := by
      unfold gramDet2 det2 quadForm
      rw [RatQ.right_distrib, RatQ.right_distrib]
      have t2 : (2 : RatQ) * bilinForm G u v * cStar * bilinForm G v v
          = -((2 : RatQ) * (bilinForm G u v * bilinForm G u v)) := by
        rw [RatQ.mul_assoc ((2 : RatQ) * bilinForm G u v) cStar (bilinForm G v v),
            hcd, RatQ.mul_neg, RatQ.mul_assoc]
      have t3 : bilinForm G v v * (cStar * cStar) * bilinForm G v v
          = bilinForm G u v * bilinForm G u v := by
        calc bilinForm G v v * (cStar * cStar) * bilinForm G v v
            = (cStar * bilinForm G v v) * (cStar * bilinForm G v v) := by
                rw [RatQ.mul_comm (bilinForm G v v) (cStar * cStar),
                    RatQ.mul_assoc (cStar * cStar), RatQ.mul_assoc cStar cStar,
                    RatQ.mul_left_comm cStar (bilinForm G v v),
                    ← RatQ.mul_assoc cStar (bilinForm G v v)]
          _ = (-(bilinForm G u v)) * (-(bilinForm G u v)) := by rw [hcd]
          _ = bilinForm G u v * bilinForm G u v := RatQ.neg_mul_neg _ _
      rw [t2, t3]
      have h2b : (2 : RatQ) * (bilinForm G u v * bilinForm G u v)
          = bilinForm G u v * bilinForm G u v + bilinForm G u v * bilinForm G u v := by
        have h2 : (2 : RatQ) = (1 : RatQ) + (1 : RatQ) := by decide
        rw [h2, RatQ.right_distrib, RatQ.one_mul]
      rw [h2b, RatQ.neg_add, RatQ.add_assoc (bilinForm G u u * bilinForm G v v),
          RatQ.add_assoc (-(bilinForm G u v * bilinForm G u v)),
          RatQ.neg_add_cancel, RatQ.add_zero, RatQ.sub_eq_add_neg]
    calc quadForm G u + (2 : RatQ) * bilinForm G u v * cStar + quadForm G v * (cStar * cStar)
        = ((quadForm G u + (2 : RatQ) * bilinForm G u v * cStar + quadForm G v * (cStar * cStar))
            * quadForm G v) / quadForm G v := (RatQ.mul_div_cancel _ hd_ne).symm
      _ = gramDet2 G u v / quadForm G v := by rw [hmul]
  refine ⟨heq, ?_⟩
  rw [heq]
  apply RatQ.lt_of_mul_pos_right hd
  rw [RatQ.zero_mul, RatQ.div_mul_cancel _ hd_ne]
  exact hneg

-- ============================================================================
-- 3. Kronecker / Tensor-Power Amplification & Power-Tower Lemmas
-- ============================================================================

def matKronPow {n : Nat} (G : Mat n n) : (k : Nat) → Mat (n ^ k) (n ^ k)
  | 0 => matId 1
  | k + 1 => matKron (matKronPow G k) G

def vecKronPow {n : Nat} (v : Vec n) : (k : Nat) → Vec (n ^ k)
  | 0 => fun _ => 1
  | k + 1 => vecKron (vecKronPow v k) v

theorem bilinForm_matKron_vecKron {m n : Nat} (A : Mat m m) (B : Mat n n)
    (u1 v1 : Vec m) (u2 v2 : Vec n) :
    bilinForm (matKron A B) (vecKron u1 u2) (vecKron v1 v2)
      = bilinForm A u1 v1 * bilinForm B u2 v2 := by
  unfold bilinForm
  rw [matKron_vecKron, vecDot_vecKron]

theorem quadForm_matKron_vecKron {m n : Nat} (A : Mat m m) (B : Mat n n)
    (u : Vec m) (v : Vec n) :
    quadForm (matKron A B) (vecKron u v) = quadForm A u * quadForm B v :=
  bilinForm_matKron_vecKron A B u u v v

theorem matKron_symm {m n : Nat} (A : Mat m m) (B : Mat n n)
    (hA : IsSymmMat A) (hB : IsSymmMat B) : IsSymmMat (matKron A B) := by
  unfold IsSymmMat at hA hB ⊢
  rw [matKron_transpose, hA, hB]

theorem matKronPow_symm {n : Nat} (G : Mat n n) (hG : IsSymmMat G) (k : Nat) :
    IsSymmMat (matKronPow G k) := by
  induction k with
  | zero =>
      funext i j
      rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
      change iv < 1 at hiv
      change jv < 1 at hjv
      match iv, jv with
      | 0, 0 => rfl
      | _ + 1, _ => omega
      | _, _ + 1 => omega
  | succ m ih =>
      exact matKron_symm (matKronPow G m) G ih hG

/-- Exact Gram factorization under Kronecker product:
`(B1^T B1) (x) (B2^T B2) = (B1 (x) B2)^T (B1 (x) B2)`. -/
theorem matKron_gram_factor {m1 n1 m2 n2 : Nat} (B1 : Mat m1 n1) (B2 : Mat m2 n2) :
    matKron (matMul (matTranspose B1) B1) (matMul (matTranspose B2) B2)
      = matMul (matTranspose (matKron B1 B2)) (matKron B1 B2) := by
  rw [matKron_transpose, matKron_mul]

/-- Kronecker product preserves full PSD on ALL vectors (including entangled vectors)
for Gram-factored operators `G1 = B1^T B1`, `G2 = B2^T B2`. -/
theorem matKron_gram_psd {m1 n1 m2 n2 : Nat} (B1 : Mat m1 n1) (B2 : Mat m2 n2) :
    IsPSDMat (matKron (matMul (matTranspose B1) B1) (matMul (matTranspose B2) B2)) := by
  intro v
  rw [matKron_gram_factor]
  unfold quadForm bilinForm
  rw [matMul_vecMul, ← vecDot_matVecMul_left]
  exact vecNormSq_nonneg (m1 * m2) (matVecMul (matKron B1 B2) v)

/-- Kronecker power `G^{(x) k}` of ANY Gram-factored PSD operator `G = B^T B` is PSD
on all vectors in `Q^{n^k}` for EVERY amplification depth `k : Nat`. -/
theorem matKronPow_gram_psd {m n : Nat} (B : Mat m n) (k : Nat) :
    IsPSDMat (matKronPow (matMul (matTranspose B) B) k) := by
  -- Prove by induction that matKronPow (B^T B) k = (B_k)^T B_k for an explicit B_k
  have hex : ∀ p : Nat, ∃ (r : Nat) (Bk : Mat r (n ^ p)),
      matKronPow (matMul (matTranspose B) B) p = matMul (matTranspose Bk) Bk := by
    intro p
    induction p with
    | zero =>
        refine ⟨1, matId 1, ?_⟩
        funext i j
        rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
        change iv < 1 at hiv
        change jv < 1 at hjv
        match iv, jv with
        | 0, 0 =>
            have h00 : (matId 1) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
                = matMul (matTranspose (matId 1)) (matId 1) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ := by decide
            exact h00
        | _ + 1, _ => omega
        | _, _ + 1 => omega
    | succ q ih =>
        rcases ih with ⟨r, Bq, hBq⟩
        refine ⟨r * m, matKron Bq B, ?_⟩
        change matKron (matKronPow (matMul (matTranspose B) B) q) (matMul (matTranspose B) B)
            = matMul (matTranspose (matKron Bq B)) (matKron Bq B)
        rw [hBq, matKron_gram_factor]
  rcases hex k with ⟨r, Bk, hBk⟩
  intro v
  rw [hBk]
  unfold quadForm bilinForm
  rw [matMul_vecMul, ← vecDot_matVecMul_left]
  exact vecNormSq_nonneg r (matVecMul Bk v)

theorem bilinForm_matKronPow_vecKronPow {n : Nat} (G : Mat n n) (u v : Vec n) (k : Nat) :
    bilinForm (matKronPow G k) (vecKronPow u k) (vecKronPow v k) = (bilinForm G u v) ^ k := by
  induction k with
  | zero =>
      rw [RatQ.pow_zero]
      change vecDot 1 (fun _ => (1 : RatQ)) (matVecMul (matId 1) (fun _ => (1 : RatQ))) = 1
      decide
  | succ m ih =>
      change bilinForm (n := n ^ m * n) (matKron (matKronPow G m) G)
        (vecKron (vecKronPow u m) u) (vecKron (vecKronPow v m) v) = bilinForm G u v ^ (m + 1)
      rw [bilinForm_matKron_vecKron, ih, RatQ.pow_succ]

theorem quadForm_matKronPow_vecKronPow {n : Nat} (G : Mat n n) (v : Vec n) (k : Nat) :
    quadForm (matKronPow G k) (vecKronPow v k) = (quadForm G v) ^ k :=
  bilinForm_matKronPow_vecKronPow G v v k

/-- Exact 2x2 Determinant Power-Tower Identity under Kronecker amplification `G^{(x) k}`:
`det_2(G^{(x) k}; u^{(x) k}, v^{(x) k}) = (a d)^k - (b^2)^k`. -/
theorem gramDet2_matKronPow_exact {n : Nat} (G : Mat n n) (u v : Vec n) (k : Nat) :
    gramDet2 (matKronPow G k) (vecKronPow u k) (vecKronPow v k)
      = (quadForm G u * quadForm G v) ^ k - (bilinForm G u v * bilinForm G u v) ^ k := by
  unfold gramDet2 det2 quadForm
  rw [bilinForm_matKronPow_vecKronPow G u u k,
      bilinForm_matKronPow_vecKronPow G u v k,
      bilinForm_matKronPow_vecKronPow G v v k,
      RatQ.mul_pow, RatQ.mul_pow]

/-- Positivity preservation under arbitrary Kronecker power depth `k`:
if `a >= 0`, `d >= 0`, and `det2 a b d >= 0`, then `gramDet2(G^{(x) k}) >= 0` for all `k`. -/
theorem gramDet2_matKronPow_nonneg {n : Nat} (G : Mat n n) (u v : Vec n)
    (hdet : (0 : RatQ) ≤ gramDet2 G u v) (k : Nat) :
    (0 : RatQ) ≤ gramDet2 (matKronPow G k) (vecKronPow u k) (vecKronPow v k) := by
  rw [gramDet2_matKronPow_exact]
  apply (RatQ.sub_nonneg_iff _ _).mpr
  have hle : bilinForm G u v * bilinForm G u v ≤ quadForm G u * quadForm G v :=
    (RatQ.sub_nonneg_iff _ _).mp hdet
  exact RatQ.pow_le_pow_left (RatQ.sq_nonneg (bilinForm G u v)) hle k

/-- Normalized Cauchy-Schwarz determinant gap monotonicity under Kronecker amplification:
if `0 < a d` and `0 < b^2 < a d`, then `1 - (b^2 / (a d))^k` is STRICTLY increasing in `k`. -/
theorem normalized_det2_gap_strict_increasing {a b d : RatQ}
    (had_pos : (0 : RatQ) < a * d) (hb_pos : (0 : RatQ) < b * b) (hgap : b * b < a * d) (k : Nat) :
    (1 : RatQ) - ((b * b) / (a * d)) ^ k < (1 : RatQ) - ((b * b) / (a * d)) ^ (k + 1) := by
  let r : RatQ := (b * b) / (a * d)
  have hr_pos : (0 : RatQ) < r := RatQ.div_pos hb_pos had_pos
  have hr_lt1 : r < 1 := by
    apply RatQ.lt_of_mul_pos_right had_pos
    rw [RatQ.div_mul_cancel _ (RatQ.ne_of_gt had_pos), RatQ.one_mul]
    exact hgap
  have hpow_lt : r ^ (k + 1) < r ^ k := by
    rw [RatQ.pow_succ]
    have h := RatQ.mul_lt_mul_of_pos_left hr_lt1 (RatQ.pow_pos hr_pos k)
    rw [RatQ.mul_one] at h
    exact h
  have hneg_lt : -(r ^ k) < -(r ^ (k + 1)) := by
    apply (RatQ.sub_pos_iff _ _).mp
    rw [RatQ.sub_eq_add_neg, RatQ.neg_neg, RatQ.add_comm, ← RatQ.sub_eq_add_neg]
    exact (RatQ.sub_pos_iff _ _).mpr hpow_lt
  rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
  exact RatQ.add_lt_add_left hneg_lt 1

/-- Raw determinant non-strict monotonicity when `1 <= a * d` and `b^2 <= a * d`:
for all `k >= 1`, `gramDet2(G^{(x) k}) <= gramDet2(G^{(x) (k+1)})`,
and STRICT inequality whenever `1 < a * d` and `b^2 < a * d`. -/
theorem gramDet2_matKronPow_monotone_and_strict {n : Nat} (G : Mat n n) (u v : Vec n)
    (h1 : (1 : RatQ) < quadForm G u * quadForm G v)
    (hgap : bilinForm G u v * bilinForm G u v < quadForm G u * quadForm G v)
    (k : Nat) (hk : 1 ≤ k) :
    gramDet2 (matKronPow G k) (vecKronPow u k) (vecKronPow v k)
      < gramDet2 (matKronPow G (k + 1)) (vecKronPow u (k + 1)) (vecKronPow v (k + 1)) := by
  rw [gramDet2_matKronPow_exact, gramDet2_matKronPow_exact]
  let p := quadForm G u * quadForm G v
  let q := bilinForm G u v * bilinForm G u v
  change p ^ k - q ^ k < p ^ (k + 1) - q ^ (k + 1)
  have hq_nn : (0 : RatQ) ≤ q := RatQ.sq_nonneg (bilinForm G u v)
  have hdiff : (p ^ (k + 1) - q ^ (k + 1)) - (p ^ k - q ^ k)
      = (p ^ k - q ^ k) * (p - 1) + (q ^ k) * (p - q) := by
    rw [RatQ.pow_succ p k, RatQ.pow_succ q k]
    rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_one, RatQ.mul_one]
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
        RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
        RatQ.neg_add, RatQ.neg_neg, RatQ.neg_add, RatQ.neg_neg]
    generalize p ^ k * p = t1
    generalize q ^ k * p = t3
    generalize q ^ k * q = t5
    generalize p ^ k = t2
    generalize q ^ k = t4
    calc (t1 + -t5) + (-t2 + t4)
        = ((t1 + -t2) + (t4 + -t5)) + (t3 + -t3) := by
            rw [RatQ.add_neg_cancel, RatQ.add_zero]
            rw [RatQ.add_assoc t1 (-t5) (-t2 + t4),
                RatQ.add_left_comm (-t5) (-t2) t4,
                ← RatQ.add_assoc t1 (-t2),
                RatQ.add_comm (-t5) t4]
      _ = ((t1 + -t2) + (-t3 + t4)) + (t3 + -t5) := by
            rw [RatQ.add_assoc (t1 + -t2) (t4 + -t5) (t3 + -t3),
                RatQ.add_assoc (t1 + -t2) (-t3 + t4) (t3 + -t5)]
            congr 1
            calc (t4 + -t5) + (t3 + -t3)
                = (t4 + (t3 + -t3)) + (-t5) := by
                    rw [RatQ.add_right_comm t4 (-t5) (t3 + -t3)]
              _ = ((t4 + -t3) + t3) + (-t5) := by
                    rw [RatQ.add_comm t3 (-t3), RatQ.add_assoc t4 (-t3) t3]
              _ = (-t3 + t4) + (t3 + -t5) := by
                    rw [RatQ.add_comm t4 (-t3), RatQ.add_assoc (-t3 + t4) t3 (-t5)]
  apply (RatQ.sub_pos_iff _ _).mp
  rw [hdiff]
  have hpk_gt_qk : (0 : RatQ) < p ^ k - q ^ k :=
    (RatQ.sub_pos_iff _ _).mpr (RatQ.pow_lt_pow_left hq_nn hgap (by omega))
  have hp1_pos : (0 : RatQ) < p - 1 := (RatQ.sub_pos_iff p 1).mpr h1
  have hpq_nn : (0 : RatQ) ≤ p - q := RatQ.le_of_lt ((RatQ.sub_pos_iff p q).mpr hgap)
  have hqk_nn : (0 : RatQ) ≤ q ^ k := RatQ.pow_nonneg hq_nn k
  exact RatQ.add_pos_of_pos_of_nonneg
    (RatQ.mul_pos hpk_gt_qk hp1_pos)
    (RatQ.mul_nonneg hqk_nn hpq_nn)

/-- Constructive Power-Tower Sign-Flip / Amplification Threshold Lemma:
for ANY positive on-line spectral budget `C > 0`, ANY positive off-line defect amplitude
`eps > 0`, and ANY amplification base `q > 1`, there exists an explicit finite depth `k : Nat`
such that `C - eps * q^k < 0`. -/
theorem power_tower_amplification_threshold {C eps q : RatQ}
    (heps : (0 : RatQ) < eps) (hq : (1 : RatQ) < q) :
    ∃ k : Nat, C - eps * (q ^ k) < 0 := by
  let h : RatQ := q - 1
  have hh_pos : (0 : RatQ) < h := (RatQ.sub_pos_iff q 1).mpr hq
  have hq_eq : q = (1 : RatQ) + h := by
    unfold h
    rw [RatQ.add_comm, RatQ.sub_add_cancel]
  have heh_pos : (0 : RatQ) < eps * h := RatQ.mul_pos heps hh_pos
  rcases RatQ.exists_nat_gt (C / (eps * h)) with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hC_lt : C < RatQ.ofNat k * (eps * h) := by
    have hm := RatQ.mul_lt_mul_of_pos_right hk heh_pos
    rw [RatQ.div_mul_cancel _ (RatQ.ne_of_gt heh_pos)] at hm
    exact hm
  have hbern : (1 : RatQ) + RatQ.ofNat k * h ≤ q ^ k := by
    rw [hq_eq]
    exact RatQ.bernoulli_ineq (RatQ.le_of_lt hh_pos) k
  have hmul_bern : eps + RatQ.ofNat k * (eps * h) ≤ eps * (q ^ k) := by
    have hm := RatQ.mul_le_mul_of_nonneg_left hbern (RatQ.le_of_lt heps)
    rw [RatQ.left_distrib, RatQ.mul_one, ← RatQ.mul_assoc eps (RatQ.ofNat k) h,
        RatQ.mul_comm eps (RatQ.ofNat k), RatQ.mul_assoc (RatQ.ofNat k) eps h] at hm
    exact hm
  have hlt1 : C < eps + RatQ.ofNat k * (eps * h) := by
    have h1 := RatQ.add_lt_add_left hC_lt eps
    have h2 : C < eps + C := by
      have h := RatQ.add_lt_add_right heps C
      rw [RatQ.zero_add] at h
      exact h
    exact RatQ.lt_trans h2 h1
  have hC_lt_rhs : C < eps * (q ^ k) := RatQ.lt_of_lt_of_le hlt1 hmul_bern
  have hneg := RatQ.add_lt_add_right hC_lt_rhs (-(eps * q ^ k))
  rw [RatQ.add_neg_cancel] at hneg
  exact hneg

/-- Converse `eps = 0` boundary lemma (explicitly the zero-defect reduction to `0 ≤ C`):
when the off-line defect vanishes (`eps = 0`), the amplification term `0 * q^k` vanishes
identically, so `0 ≤ C - 0 * q^k` holds for every amplification depth `k : Nat` and any `q : RatQ`.
This serves solely as the exact `eps = 0` boundary contrast to `power_tower_amplification_threshold`
(`eps > 0`, `q > 1`). -/
theorem power_tower_on_line_stable {C q : RatQ} (hC : (0 : RatQ) ≤ C) (k : Nat) :
    (0 : RatQ) ≤ C - (0 : RatQ) * (q ^ k) := by
  rw [RatQ.zero_mul, RatQ.sub_zero]
  exact hC

-- ============================================================================
-- 4. Indefinite Signature (1, n) and (2, n) Obstruction Witnesses
-- ============================================================================

def diagMat {n : Nat} (d : Vec n) : Mat n n :=
  fun i j => if i = j then d i else 0

theorem diagMat_symm {n : Nat} (d : Vec n) : IsSymmMat (diagMat d) := by
  funext i j
  unfold matTranspose diagMat
  by_cases h : j = i
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · rw [ite_eq_right h, ite_eq_right (fun hs => h hs.symm)]

theorem quadForm_diagMat {n : Nat} (d v : Vec n) :
    quadForm (diagMat d) v = finSum n (fun i => d i * (v i * v i)) := by
  unfold quadForm bilinForm vecDot matVecMul diagMat
  apply finSum_congr n
  intro i
  have hrow : finSum n (fun j => (if i = j then d i else 0) * v j) = d i * v i := by
    have hc : finSum n (fun j => (if i = j then d i else 0) * v j)
        = finSum n (fun j => if i = j then d i * v j else 0) := by
      apply finSum_congr n
      intro j
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left hij]
      · rw [ite_eq_right hij, ite_eq_right hij, RatQ.zero_mul]
    rw [hc, finSum_ite_eq' n i (fun j => d i * v j)]
  rw [hrow, RatQ.mul_left_comm (v i) (d i) (v i)]

def lorentzDiag (n : Nat) : Mat (n + 1) (n + 1) :=
  diagMat (fun i => if i.val = 0 then 1 else -1)

def o2nDiag (n : Nat) : Mat (n + 2) (n + 2) :=
  diagMat (fun i => if i.val < 2 then 1 else -1)

/-- General indefinite signature `(1, n)` theorem: for every `n >= 1`, `lorentzDiag n` is
symmetric, passes single-vector positivity on `e_0` (`W(e_0) = 1 > 0`), yet fails PSD
on `e_1` (`W(e_1) = -1 < 0`). -/
theorem lorentz_1_n_indefinite (n : Nat) (hn : 1 ≤ n) :
    IsSymmMat (lorentzDiag n)
    ∧ quadForm (lorentzDiag n) (vecBasis (n + 1) ⟨0, by omega⟩) = 1
    ∧ quadForm (lorentzDiag n) (vecBasis (n + 1) ⟨1, by omega⟩) = -1
    ∧ ¬ IsPSDMat (lorentzDiag n) := by
  have hsymm : IsSymmMat (lorentzDiag n) := diagMat_symm _
  have he0 : quadForm (lorentzDiag n) (vecBasis (n + 1) ⟨0, by omega⟩) = 1 := by
    unfold lorentzDiag
    rw [quadForm_diagMat]
    have hc : finSum (n + 1) (fun i => (if i.val = 0 then (1 : RatQ) else -1)
        * (vecBasis (n + 1) ⟨0, by omega⟩ i * vecBasis (n + 1) ⟨0, by omega⟩ i))
        = finSum (n + 1) (fun i => if i = ⟨0, by omega⟩ then (1 : RatQ) else 0) := by
      apply finSum_congr (n + 1)
      intro i
      unfold vecBasis
      by_cases hi : i = ⟨0, by omega⟩
      · rw [ite_eq_left hi, RatQ.one_mul, RatQ.mul_one]
        have hv : i.val = 0 := congrArg Fin.val hi
        rw [ite_eq_left hv]
      · rw [ite_eq_right hi, RatQ.zero_mul, RatQ.mul_zero]
    rw [hc, finSum_ite_eq (n + 1) ⟨0, by omega⟩ (fun _ => (1 : RatQ))]
  have he1 : quadForm (lorentzDiag n) (vecBasis (n + 1) ⟨1, by omega⟩) = -1 := by
    unfold lorentzDiag
    rw [quadForm_diagMat]
    have hc : finSum (n + 1) (fun i => (if i.val = 0 then (1 : RatQ) else -1)
        * (vecBasis (n + 1) ⟨1, by omega⟩ i * vecBasis (n + 1) ⟨1, by omega⟩ i))
        = finSum (n + 1) (fun i => if i = ⟨1, by omega⟩ then (-1 : RatQ) else 0) := by
      apply finSum_congr (n + 1)
      intro i
      unfold vecBasis
      by_cases hi : i = ⟨1, by omega⟩
      · rw [ite_eq_left hi, ite_eq_left hi, RatQ.one_mul, RatQ.mul_one]
        have hv : i.val ≠ 0 := by
          have h1 : i.val = 1 := congrArg Fin.val hi
          omega
        rw [ite_eq_right hv]
      · rw [ite_eq_right hi, ite_eq_right hi, RatQ.zero_mul, RatQ.mul_zero]
    rw [hc, finSum_ite_eq (n + 1) ⟨1, by omega⟩ (fun _ => (-1 : RatQ))]
  refine ⟨hsymm, he0, he1, ?_⟩
  intro hpsd
  have h1 := hpsd (vecBasis (n + 1) ⟨1, by omega⟩)
  rw [he1] at h1
  have hneg : (-1 : RatQ) < 0 := by decide
  exact RatQ.not_lt_of_le h1 hneg

/-- Signature `(1, 2)` witness where BOTH test vectors `u = (2, 1, 0)` and `v = (2, 0, 1)`
pass naive single-vector positivity (`W(u) = 3 > 0`, `W(v) = 3 > 0`), yet their 2x2
auxiliary Gram determinant `det2(3, 4, 3) = -7 < 0` isolates the exact indefinite sign
obstruction and produces explicit negative combinations `W(u - v) = -2 < 0` and
`W(u - (4/3) v) = -7/3 < 0`. -/
theorem signature_1_2_det2_obstruction_witness :
    let G := lorentzDiag 2
    let u : Vec 3 := fun i => match i.val with | 0 => 2 | 1 => 1 | _ => 0
    let v : Vec 3 := fun i => match i.val with | 0 => 2 | 2 => 1 | _ => 0
    quadForm G u = 3
    ∧ quadForm G v = 3
    ∧ bilinForm G u v = 4
    ∧ gramDet2 G u v = -7
    ∧ gramDet2 G u v < 0
    ∧ quadForm G (twoVecCombo u v (-1)) = -2
    ∧ quadForm G (twoVecCombo u v (RatQ.mkFrac (-4) 3 (by omega))) = RatQ.mkFrac (-7) 3 (by omega)
    ∧ det3 G = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Signature `(2, 2)` (`O(2, n)` finite toy metric `diag(1, 1, -1, -1)`):
1. Naive checks restricted to the 2D positive sector `span{e_0, e_1}` always satisfy
   `W(a e_0 + b e_1) = a^2 + b^2 >= 0` and leading 2x2 minor `+1 > 0`.
2. Coupling to the negative sector via `u = (2, 0, 1, 0)` (`W(u) = 3 > 0`) and
   `v = (2, 1, 0, 2)` (`W(v) = 1 > 0`) STILL passes individual single-vector positivity
   on BOTH vectors, while the 2x2 auxiliary Gram determinant flips to `-13 < 0`
   (yielding `W(u - 4 v) = -13 < 0`) and the leading 3x3 principal minor flips to `-1 < 0`. -/
theorem signature_2_2_o2n_minor_obstruction_witness :
    let G := o2nDiag 2
    let lead3 : Mat 3 3 := fun i j => G ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    let u : Vec 4 := fun i => match i.val with | 0 => 2 | 2 => 1 | _ => 0
    let v : Vec 4 := fun i => match i.val with | 0 => 2 | 1 => 1 | 3 => 2 | _ => 0
    (∀ a b : RatQ,
      quadForm G (vecAdd (vecScale a (vecBasis 4 ⟨0, by omega⟩))
                         (vecScale b (vecBasis 4 ⟨1, by omega⟩))) = a * a + b * b)
    ∧ det2 (G ⟨0, by omega⟩ ⟨0, by omega⟩) (G ⟨0, by omega⟩ ⟨1, by omega⟩) (G ⟨1, by omega⟩ ⟨1, by omega⟩) = 1
    ∧ det3 lead3 = -1
    ∧ quadForm G u = 3
    ∧ quadForm G v = 1
    ∧ bilinForm G u v = 4
    ∧ gramDet2 G u v = -13
    ∧ quadForm G (twoVecCombo u v (-4)) = -13 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro a b
  unfold o2nDiag
  rw [quadForm_diagMat]
  change ((((0 : RatQ) + (1 : RatQ) * ((a * 1 + b * 0) * (a * 1 + b * 0)))
      + (1 : RatQ) * ((a * 0 + b * 1) * (a * 0 + b * 1)))
      + (-1 : RatQ) * ((a * 0 + b * 0) * (a * 0 + b * 0)))
      + (-1 : RatQ) * ((a * 0 + b * 0) * (a * 0 + b * 0)) = a * a + b * b
  rw [RatQ.mul_one, RatQ.mul_one, RatQ.mul_zero, RatQ.mul_zero, RatQ.add_zero, RatQ.zero_add,
      RatQ.one_mul, RatQ.zero_add, RatQ.one_mul, RatQ.add_zero, RatQ.zero_mul, RatQ.mul_zero,
      RatQ.add_zero, RatQ.add_zero]

/-- Concrete PSD Kronecker power-tower witness using integer Gram factor
`B = [[1, 1], [1, -1]]`, `G = B^T B = diag(2, 2)`, `u = (1, 0)`, `v = (1, 1)`:
`a = 2`, `b = 2`, `d = 4`, `det2 = 8 - 4 = 4 > 0`; under `G^{(x) 2}`, `det2 = 64 - 16 = 48 > 4`,
and under `G^{(x) 3}`, `det2 = 512 - 64 = 448 > 48`. -/
theorem kronecker_power_tower_witness_q :
    let B : Mat 2 2 := fun i j => match i.val, j.val with
      | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => -1 | _, _ => 0
    let G := matMul (matTranspose B) B
    let u : Vec 2 := fun i => match i.val with | 0 => 1 | _ => 0
    let v : Vec 2 := fun i => match i.val with | 0 => 1 | _ => 1
    IsPSDMat (matKronPow G 1)
    ∧ IsPSDMat (matKronPow G 2)
    ∧ IsPSDMat (matKronPow G 3)
    ∧ gramDet2 (matKronPow G 1) (vecKronPow u 1) (vecKronPow v 1) = 4
    ∧ gramDet2 (matKronPow G 2) (vecKronPow u 2) (vecKronPow v 2) = 48
    ∧ gramDet2 (matKronPow G 3) (vecKronPow u 3) (vecKronPow v 3) = 448 := by
  intro B G u v
  have ha : quadForm G u = 2 := by decide
  have hb : bilinForm G u v = 2 := by decide
  have hd : quadForm G v = 4 := by decide
  refine ⟨matKronPow_gram_psd B 1, matKronPow_gram_psd B 2, matKronPow_gram_psd B 3, ?_, ?_, ?_⟩
  · rw [gramDet2_matKronPow_exact, ha, hb, hd]; decide
  · rw [gramDet2_matKronPow_exact, ha, hb, hd]; decide
  · rw [gramDet2_matKronPow_exact, ha, hb, hd]; decide

end NimbusSheaf

