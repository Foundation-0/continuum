/-
SPDX-License-Identifier: Apache-2.0
TrigCReal/UniversalArccos.lean

Full-interval constructive strict decrease of `cosCReal` on `[0, piCReal]`,
universal constructive `arccosCReal`, `arccosRat`, `arccosRatClosed`, `arccosSqRat`,
and universal unconditional Niven theorems `cos_rat_irrational_over_pi` and
`cos_sq_rat_irrational_over_pi` on pure-Init `CReal`.

Axioms used: propext and Quot.sound only (zero Classical.choice, zero sorryAx,
zero Lean.ofReduceBool / Lean.ofReduceNat / Lean.trustCompiler, zero Mathlib).
-/

import TrigCReal.SqrtCReal

namespace TrigCReal

/-! ### Part 1: Symmetric Lipschitz bound, `sinQ` lower bound, and quadratic strict decrease on `[0, 2]` -/

theorem cosCReal_lipschitz_symm {x : CReal} {a d : RatQ} (hd : 0 ≤ d)
    (hlo : CReal.ofRat (a - d) ≤ x) (hhi : x ≤ CReal.ofRat (a + d)) :
    cosQ a - cosCReal x ≤ CReal.ofRat (RatQ.ofNat 9 * d) ∧
    cosCReal x - cosQ a ≤ CReal.ofRat (RatQ.ofNat 9 * d) := by
  have h2d_nn : 0 ≤ RatQ.ofNat 2 * d := RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) hd
  have hdiff_x : x - CReal.ofRat (a - d) ≤ CReal.ofRat (RatQ.ofNat 2 * d) := by
    have h1 := creal_sub_le_sub hhi (CReal.le_refl (CReal.ofRat (a - d)))
    rw [← CReal.ofRat_sub] at h1
    have hre : (a + d) - (a - d) = RatQ.ofNat 2 * d := by
      have h2 : RatQ.ofNat 2 = 1 + 1 := by decide
      rw [RatQ.sub_eq_add_neg (a + d), RatQ.sub_eq_add_neg a, RatQ.neg_add, RatQ.neg_neg,
          h2, RatQ.add_mul, RatQ.one_mul]
      calc a + d + (-a + d)
          = a + (d + (-a + d)) := RatQ.add_assoc _ _ _
        _ = a + (-a + (d + d)) := by rw [RatQ.add_left_comm d (-a) d]
        _ = (a + -a) + (d + d) := (RatQ.add_assoc a (-a) (d + d)).symm
        _ = d + d := by rw [RatQ.add_neg_cancel, RatQ.zero_add]
    rwa [hre] at h1
  have hlip1 := cosCReal_lipschitz_le h2d_nn hlo hdiff_x
  rw [cosCReal_ofRat] at hlip1
  have ha_ge : CReal.ofRat (a - d) ≤ CReal.ofRat a := by
    apply CReal.ofRat_le_ofRat.mpr
    have hneg : -d ≤ 0 := by have := RatQ.neg_le_neg hd; rwa [RatQ.neg_zero] at this
    rw [RatQ.sub_eq_add_neg]
    have := RatQ.add_le_add_left hneg a
    rwa [RatQ.add_zero] at this
  have hdiff_a : CReal.ofRat a - CReal.ofRat (a - d) ≤ CReal.ofRat d := by
    rw [← CReal.ofRat_sub]
    have hre : a - (a - d) = d := by
      rw [RatQ.sub_eq_add_neg a, RatQ.sub_eq_add_neg a, RatQ.neg_add, RatQ.neg_neg,
          ← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]
    rw [hre]; exact CReal.le_refl _
  have hlip2 := cosCReal_lipschitz_le hd ha_ge hdiff_a
  rw [cosCReal_ofRat, cosCReal_ofRat] at hlip2
  have h9 : 3 * d + 3 * (RatQ.ofNat 2 * d) = RatQ.ofNat 9 * d := by
    have h6 : (3 : RatQ) * RatQ.ofNat 2 = RatQ.ofNat 6 := by decide
    have h36 : (3 : RatQ) + RatQ.ofNat 6 = RatQ.ofNat 9 := by decide
    rw [← RatQ.mul_assoc, h6, ← RatQ.add_mul, h36]
  constructor
  · have hsum := creal_add_le_add hlip2.2 hlip1.1
    rw [← CReal.ofRat_add, h9] at hsum
    have hid : (cosQ a - cosQ (a - d)) + (cosQ (a - d) - cosCReal x) = cosQ a - cosCReal x := by
      rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
          CReal.add_assoc, ← CReal.add_assoc (-cosQ (a - d)), CReal.neg_add_cancel, CReal.zero_add]
    rwa [hid] at hsum
  · have hsum := creal_add_le_add hlip2.1 hlip1.2
    rw [← CReal.ofRat_add, h9] at hsum
    have hid : (cosQ (a - d) - cosQ a) + (cosCReal x - cosQ (a - d)) = cosCReal x - cosQ a := by
      rw [CReal.add_comm, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
          CReal.add_assoc, ← CReal.add_assoc (-cosQ (a - d)), CReal.neg_add_cancel, CReal.zero_add]
    rwa [hid] at hsum

private theorem sinPartialQ_4_eq' (x : RatQ) : sinPartialQ x 4 = x - x * x * x / 6 := by
  unfold sinPartialQ
  rw [sumN_succ, sumN_succ, sumN_succ, sumN_succ, sumN_zero, RatQ.zero_add]
  unfold sinTermQ trigCoefSin expTerm fact
  change (0 : RatQ) * _ + (1 : RatQ) * (x ^ 1 / 1) + (0 : RatQ) * _ + (-1 : RatQ) * (x ^ 3 / 6) = _
  rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_add, RatQ.add_zero, RatQ.one_mul,
      RatQ.div_one, RatQ.pow_one, RatQ.pow_succ, RatQ.pow_succ, RatQ.pow_one,
      RatQ.neg_mul, RatQ.one_mul, RatQ.sub_eq_add_neg]

theorem sinQ_ge_div_three {x : RatQ} (hx0 : 0 ≤ x) (hx2 : x ≤ 2) :
    CReal.ofRat (x / 3) ≤ sinQ x := by
  have hs := sinQ_ge_partial_four_mul hx0 hx2 1
  rw [sinPartialQ_4_eq'] at hs
  refine CReal.le_trans (CReal.ofRat_le_ofRat.mpr ?_) hs
  have hsq : x * x ≤ 4 := by
    have h4 : (2 : RatQ) * 2 = 4 := by decide
    rw [← h4]
    exact RatQ.mul_le_mul_of_nonneg hx0 hx2 hx0 hx2
  have h6sub : (2 : RatQ) ≤ 6 - x * x := by
    have h64 : (2 : RatQ) = 6 - 4 := by decide
    rw [h64]
    exact RatQ.sub_le_sub (RatQ.le_refl 6) hsq
  have hfac : x - x * x * x / 6 = x * (6 - x * x) / 6 := by
    rw [RatQ.mul_sub x 6 (x * x), ← RatQ.div_sub_div_same,
        RatQ.mul_div_cancel x (by decide : (6 : RatQ) ≠ 0), ← RatQ.mul_assoc]
  rw [hfac, RatQ.le_div_iff (by decide : (0 : RatQ) < 6)]
  have hdiv : x / 3 * 6 = x * 2 := by
    rw [RatQ.div_mul_eq_mul_div, RatQ.mul_div_assoc]
    apply congrArg (fun z => x * z)
    decide
  rw [hdiv]
  exact RatQ.mul_le_mul_of_nonneg_left h6sub hx0

theorem cosQ_sub_cosQ_eq_two_sin_mul_sin (a b : RatQ) :
    cosQ a - cosQ b = 2 * sinQ ((a + b) / 2) * sinQ ((b - a) / 2) := by
  have h2ne : (2 : RatQ) ≠ 0 := by decide
  have hmul2 : ∀ z : RatQ, z + z = z * 2 := by
    intro z
    have h2 : (2 : RatQ) = 1 + 1 := by decide
    rw [h2, RatQ.mul_add, RatQ.mul_one]
  have ha : (a + b) / 2 - (b - a) / 2 = a := by
    rw [RatQ.div_sub_div_same, RatQ.sub_eq_add_neg (a + b), RatQ.sub_eq_add_neg b,
        RatQ.neg_add, RatQ.neg_neg]
    have hnum : a + b + (-b + a) = a + a := by
      calc a + b + (-b + a)
          = a + (b + (-b + a)) := RatQ.add_assoc _ _ _
        _ = a + ((b + -b) + a) := by rw [← RatQ.add_assoc b (-b) a]
        _ = a + (0 + a) := by rw [RatQ.add_neg_cancel]
        _ = a + a := by rw [RatQ.zero_add]
    rw [hnum, hmul2 a, RatQ.mul_div_cancel a h2ne]
  have hb : (a + b) / 2 + (b - a) / 2 = b := by
    rw [RatQ.div_add_div_same, RatQ.sub_eq_add_neg b]
    have hnum : a + b + (b + -a) = b + b := by
      calc a + b + (b + -a)
          = a + (b + (b + -a)) := RatQ.add_assoc _ _ _
        _ = a + (b + (-a + b)) := by rw [RatQ.add_comm b (-a)]
        _ = a + (-a + (b + b)) := by rw [RatQ.add_left_comm b (-a) b]
        _ = (a + -a) + (b + b) := (RatQ.add_assoc a (-a) (b + b)).symm
        _ = 0 + (b + b) := by rw [RatQ.add_neg_cancel]
        _ = b + b := RatQ.zero_add _
    rw [hnum, hmul2 b, RatQ.mul_div_cancel b h2ne]
  let m := (a + b) / 2
  let h := (b - a) / 2
  have h1 : cosQ a = cosQ m * cosQ h + sinQ m * sinQ h := by
    calc cosQ a = cosQ (m - h) := by rw [ha]
      _ = cosQ (m + (-h)) := rfl
      _ = cosQ m * cosQ (-h) - sinQ m * sinQ (-h) := cosQ_add m (-h)
      _ = cosQ m * cosQ h - sinQ m * (-sinQ h) := by rw [cosQ_neg, sinQ_neg]
      _ = cosQ m * cosQ h + sinQ m * sinQ h := by
            rw [CReal.mul_neg, CReal.sub_eq_add_neg, CReal.neg_neg]
  have h2 : cosQ b = cosQ m * cosQ h - sinQ m * sinQ h := by
    calc cosQ b = cosQ (m + h) := by rw [hb]
      _ = cosQ m * cosQ h - sinQ m * sinQ h := cosQ_add m h
  rw [h1, h2]
  have htwo : (2 : CReal) = 1 + 1 := by
    change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
    rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
  calc (cosQ m * cosQ h + sinQ m * sinQ h) - (cosQ m * cosQ h - sinQ m * sinQ h)
      = (cosQ m * cosQ h + sinQ m * sinQ h) + (-(cosQ m * cosQ h) + sinQ m * sinQ h) := by
          rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
    _ = ((cosQ m * cosQ h + -(cosQ m * cosQ h)) + sinQ m * sinQ h) + sinQ m * sinQ h := by
          rw [← CReal.add_assoc, CReal.add_assoc (cosQ m * cosQ h) (sinQ m * sinQ h),
              CReal.add_comm (sinQ m * sinQ h) (-(cosQ m * cosQ h)), ← CReal.add_assoc]
    _ = sinQ m * sinQ h + sinQ m * sinQ h := by
          rw [CReal.add_neg_cancel, CReal.zero_add]
    _ = (1 + 1) * (sinQ m * sinQ h) := by rw [CReal.add_mul, CReal.one_mul]
    _ = 2 * (sinQ m * sinQ h) := by rw [← htwo]
    _ = 2 * sinQ m * sinQ h := (CReal.mul_assoc 2 (sinQ m) (sinQ h)).symm

/-- Full-interval constructive quadratic strict decrease of `cosQ` on `[0, 2]`:
    for ALL `0 ≤ a ≤ b ≤ 2`, `(b - a)^2 / 18 ≤ cosQ a - cosQ b`. -/
theorem cosQ_strict_decrease_full {a b : RatQ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2) :
    CReal.ofRat ((b - a) * (b - a) / 18) ≤ cosQ a - cosQ b := by
  have h2pos : (0 : RatQ) < 2 := by decide
  let m := (a + b) / 2
  let h := (b - a) / 2
  have hm0 : 0 ≤ m := RatQ.div_nonneg (RatQ.add_le_add ha0 (RatQ.le_trans ha0 hab)) h2pos
  have hm2 : m ≤ 2 := by
    dsimp only [m]; rw [RatQ.div_le_iff h2pos]
    have h22 : (2 : RatQ) + 2 = 2 * 2 := by decide
    rw [← h22]; exact RatQ.add_le_add (RatQ.le_trans hab hb2) hb2
  have hh0 : 0 ≤ h := RatQ.div_nonneg (RatQ.sub_nonneg_iff.mpr hab) h2pos
  have hh2 : h ≤ 2 := by
    dsimp only [h]; rw [RatQ.div_le_iff h2pos]
    have hneg : -a ≤ 0 := by
      have := RatQ.neg_le_neg ha0; rwa [RatQ.neg_zero] at this
    have hba : b - a ≤ 2 := by
      rw [RatQ.sub_eq_add_neg]
      have := RatQ.add_le_add hb2 hneg
      rwa [RatQ.add_zero] at this
    exact RatQ.le_trans hba (by decide)
  have hsin_m := sinQ_ge_div_three hm0 hm2
  have hsin_h := sinQ_ge_div_three hh0 hh2
  have hm_ge_h : h ≤ m := by
    dsimp only [m, h]
    apply RatQ.div_le_div_of_nonneg_right _ h2pos
    have hna : -a ≤ a := RatQ.le_trans
      (by have := RatQ.neg_le_neg ha0; rwa [RatQ.neg_zero] at this) ha0
    rw [RatQ.sub_eq_add_neg, RatQ.add_comm b (-a)]
    exact RatQ.add_le_add_right hna b
  have hsin_m' : CReal.ofRat (h / 3) ≤ sinQ m :=
    CReal.le_trans (CReal.ofRat_le_ofRat.mpr
      (RatQ.div_le_div_of_nonneg_right hm_ge_h (by decide : (0 : RatQ) < 3))) hsin_m
  have hprod := creal_mul_le_mul_of_nonneg
    (CReal.ofRat_le_ofRat.mpr (RatQ.div_nonneg hh0 (by decide : (0 : RatQ) < 3))) hsin_m'
    (CReal.ofRat_le_ofRat.mpr (RatQ.div_nonneg hh0 (by decide : (0 : RatQ) < 3))) hsin_h
  have hprod2 := creal_mul_le_mul_of_nonneg
    (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 2)) (CReal.le_refl (CReal.ofRat 2))
    (CReal.ofRat_le_ofRat.mpr (RatQ.mul_nonneg (RatQ.div_nonneg hh0 (by decide : (0 : RatQ) < 3))
      (RatQ.div_nonneg hh0 (by decide : (0 : RatQ) < 3))))
    (by rwa [← CReal.ofRat_mul] at hprod)
  rw [← CReal.ofRat_mul] at hprod2
  have hrhs : CReal.ofRat 2 * (sinQ m * sinQ h) = cosQ a - cosQ b := by
    rw [cosQ_sub_cosQ_eq_two_sin_mul_sin a b]
    exact (CReal.mul_assoc 2 (sinQ m) (sinQ h)).symm
  rw [hrhs] at hprod2
  refine CReal.le_trans (CReal.ofRat_le_ofRat.mpr ?_) hprod2
  dsimp only [h]
  have h6 : (b - a) / 2 / 3 = (b - a) / 6 := by
    have h2ne : (2 : RatQ) ≠ 0 := by decide
    have h3ne : (3 : RatQ) ≠ 0 := by decide
    change ((b - a) * RatQ.inv 2) * RatQ.inv 3 = (b - a) * RatQ.inv 6
    rw [RatQ.mul_assoc, ← RatQ.inv_mul_rev 3 2 h3ne h2ne]
    have : (3 : RatQ) * 2 = 6 := by decide
    rw [this]
  rw [h6, RatQ.div_mul_div _ _ _ _ (by decide) (by decide)]
  have hL : (b - a) * (b - a) / 18 = ((b - a) * (b - a)) * ((1 : RatQ) / 18) := by
    rw [← RatQ.mul_div_assoc, RatQ.mul_one]
  have hR : 2 * ((b - a) * (b - a) / (6 * 6)) = ((b - a) * (b - a)) * ((2 : RatQ) / (6 * 6)) := by
    rw [RatQ.mul_comm 2, RatQ.div_mul_eq_mul_div, RatQ.mul_div_assoc]
  have hrat : (1 : RatQ) / 18 = 2 / (6 * 6) := by decide
  rw [hL, hR, hrat]
  exact RatQ.le_refl _

/-! ### Part 2: Full-interval `cosCReal` monotonicity, reflection, and injectivity on `[0, piCReal]` -/

private theorem clamp_approx_creal_bounds (u : RegReal) {lo hi : RatQ} (hlohi : lo ≤ hi)
    (hlo : CReal.ofRat lo ≤ CReal.mk u) (hhi : CReal.mk u ≤ CReal.ofRat hi) (k : Nat) :
    let a := ratClamp lo hi (u.approx k)
    CReal.ofRat (a - RatQ.ofNat 2 * RatQ.invNat (k + 1)) ≤ CReal.mk u ∧
    CReal.mk u ≤ CReal.ofRat (a + RatQ.ofNat 2 * RatQ.invNat (k + 1)) := by
  dsimp only
  let a := ratClamp lo hi (u.approx k)
  have hua : RatQ.abs (u.approx k - a) ≤ RatQ.invNat (k + 1) :=
    creal_clamp_approx_bounds u hlohi hlo hhi k
  have h2inv : RatQ.invNat (k + 1) + RatQ.invNat (k + 1) = RatQ.ofNat 2 * RatQ.invNat (k + 1) := by
    have h2 : RatQ.ofNat 2 = 1 + 1 := by decide
    rw [h2, RatQ.add_mul, RatQ.one_mul]
  constructor
  · have h1 := (regReal_approx_bounds u k).1
    have ha_le : a - u.approx k ≤ RatQ.invNat (k + 1) := by
      rw [RatQ.abs_sub_comm] at hua; exact (RatQ.abs_le_iff.mp hua).2
    have h3 := RatQ.add_le_add_right ha_le (u.approx k)
    rw [RatQ.sub_add_cancel] at h3
    have h4 := RatQ.sub_le_sub h3 (RatQ.le_refl (RatQ.ofNat 2 * RatQ.invNat (k + 1)))
    have h5 : RatQ.invNat (k + 1) + u.approx k - RatQ.ofNat 2 * RatQ.invNat (k + 1) =
        u.approx k - RatQ.invNat (k + 1) := by
      rw [← h2inv, RatQ.sub_eq_add_neg (RatQ.invNat (k + 1) + u.approx k), RatQ.neg_add]
      calc RatQ.invNat (k + 1) + u.approx k + (-RatQ.invNat (k + 1) + -RatQ.invNat (k + 1))
          = (RatQ.invNat (k + 1) + -RatQ.invNat (k + 1)) + (u.approx k + -RatQ.invNat (k + 1)) := by
              rw [RatQ.add_assoc (RatQ.invNat (k + 1)) (u.approx k),
                  RatQ.add_left_comm (u.approx k) (-RatQ.invNat (k + 1)),
                  ← RatQ.add_assoc (RatQ.invNat (k + 1)) (-RatQ.invNat (k + 1))]
        _ = u.approx k - RatQ.invNat (k + 1) := by
              rw [RatQ.add_neg_cancel, RatQ.zero_add, ← RatQ.sub_eq_add_neg]
    rw [h5] at h4
    exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr h4) h1
  · have h1 := (regReal_approx_bounds u k).2
    have hu_le : u.approx k ≤ a + RatQ.invNat (k + 1) := by
      have := RatQ.add_le_add_right (RatQ.abs_le_iff.mp hua).2 a
      rwa [RatQ.sub_add_cancel, RatQ.add_comm] at this
    have h2 := RatQ.add_le_add_right hu_le (RatQ.invNat (k + 1))
    rw [RatQ.add_assoc, h2inv] at h2
    exact CReal.le_trans h1 (CReal.ofRat_le_ofRat.mpr h2)

theorem cosCReal_antitone_on_0_2 {x y : CReal} (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hy2 : y ≤ CReal.ofRat 2) : cosCReal y ≤ cosCReal x := by
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      have hx2 : CReal.mk u ≤ CReal.ofRat 2 := CReal.le_trans hxy hy2
      have hy0 : 0 ≤ CReal.mk v := CReal.le_trans hx0 hxy
      apply creal_le_of_forall_add_invNat (c := RatQ.ofNat 48) (RatQ.ofNat_nonneg 48)
      intro k
      let a := ratClamp 0 2 (u.approx k)
      let b := ratClamp 0 2 (v.approx k)
      have ha_bd := ratClamp_bounds (by decide : (0 : RatQ) ≤ 2) (u.approx k)
      have hb_bd := ratClamp_bounds (by decide : (0 : RatQ) ≤ 2) (v.approx k)
      have hinv_nn : 0 ≤ RatQ.invNat (k + 1) := RatQ.invNat_nonneg (Nat.succ_pos k)
      have h2inv_nn : 0 ≤ RatQ.ofNat 2 * RatQ.invNat (k + 1) :=
        RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) hinv_nn
      have hxa := clamp_approx_creal_bounds u (lo := 0) (hi := 2) (by decide) hx0 hx2 k
      have hyb := clamp_approx_creal_bounds v (lo := 0) (hi := 2) (by decide) hy0 hy2 k
      have hlip_x := cosCReal_lipschitz_symm h2inv_nn hxa.1 hxa.2
      have hlip_y := cosCReal_lipschitz_symm h2inv_nn hyb.1 hyb.2
      have h92 : RatQ.ofNat 9 * (RatQ.ofNat 2 * RatQ.invNat (k + 1)) =
          RatQ.ofNat 18 * RatQ.invNat (k + 1) := by
        rw [← RatQ.mul_assoc]; apply congrArg (fun z => z * RatQ.invNat (k + 1)); decide
      rw [h92] at hlip_x hlip_y
      have hcos_ba : cosQ b - cosQ a ≤ CReal.ofRat (RatQ.ofNat 12 * RatQ.invNat (k + 1)) := by
        rcases RatQ.le_total a b with hab | hba
        · have hdec := cosQ_strict_decrease_full ha_bd.1 hab hb_bd.2
          have hsq_nn : (0 : RatQ) ≤ (b - a) * (b - a) / 18 :=
            RatQ.div_nonneg (RatQ.sq_nonneg _) (by decide)
          have hge0 : (0 : CReal) ≤ cosQ a - cosQ b :=
            CReal.le_trans (CReal.ofRat_le_ofRat.mpr hsq_nn) hdec
          have hle0 : cosQ b - cosQ a ≤ 0 := by
            have := creal_neg_le_neg hge0
            rwa [CReal.neg_zero, CReal.neg_sub] at this
          exact CReal.le_trans hle0 (CReal.ofRat_le_ofRat.mpr
            (RatQ.mul_nonneg (RatQ.ofNat_nonneg 12) hinv_nn))
        · have hdiff_le : a - b ≤ RatQ.ofNat 4 * RatQ.invNat (k + 1) := by
            have hle_uv : CReal.ofRat (a - RatQ.ofNat 2 * RatQ.invNat (k + 1)) ≤
                CReal.ofRat (b + RatQ.ofNat 2 * RatQ.invNat (k + 1)) :=
              CReal.le_trans hxa.1 (CReal.le_trans hxy hyb.2)
            have hrat := CReal.ofRat_le_ofRat.mp hle_uv
            have h1 := RatQ.add_le_add_right hrat (RatQ.ofNat 2 * RatQ.invNat (k + 1))
            rw [RatQ.sub_add_cancel, RatQ.add_assoc] at h1
            have h22 : RatQ.ofNat 2 * RatQ.invNat (k + 1) + RatQ.ofNat 2 * RatQ.invNat (k + 1) =
                RatQ.ofNat 4 * RatQ.invNat (k + 1) := by
              rw [← RatQ.add_mul]; apply congrArg (fun z => z * RatQ.invNat (k + 1)); decide
            rw [h22] at h1
            have h2 := RatQ.sub_le_sub h1 (RatQ.le_refl b)
            rwa [RatQ.add_comm b, RatQ.add_sub_cancel] at h2
          have hlip := cosCReal_lipschitz_le (d := RatQ.ofNat 4 * RatQ.invNat (k + 1))
            (RatQ.mul_nonneg (RatQ.ofNat_nonneg 4) hinv_nn)
            (CReal.ofRat_le_ofRat.mpr hba)
            (by rw [← CReal.ofRat_sub]; exact CReal.ofRat_le_ofRat.mpr hdiff_le)
          rw [cosCReal_ofRat, cosCReal_ofRat] at hlip
          have h34 : 3 * (RatQ.ofNat 4 * RatQ.invNat (k + 1)) = RatQ.ofNat 12 * RatQ.invNat (k + 1) := by
            rw [← RatQ.mul_assoc]; apply congrArg (fun z => z * RatQ.invNat (k + 1)); decide
          have hlip1 := hlip.1
          rwa [h34] at hlip1
      have htot := creal_add_le_add (creal_add_le_add hlip_y.2 hcos_ba) hlip_x.1
      rw [← CReal.ofRat_add, ← CReal.ofRat_add] at htot
      have hL : (cosCReal (CReal.mk v) - cosQ b) + (cosQ b - cosQ a) + (cosQ a - cosCReal (CReal.mk u)) =
          cosCReal (CReal.mk v) - cosCReal (CReal.mk u) := by
        have h1 : (cosCReal (CReal.mk v) - cosQ b) + (cosQ b - cosQ a) = cosCReal (CReal.mk v) - cosQ a := by
          rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
              CReal.add_assoc, ← CReal.add_assoc (-cosQ b), CReal.neg_add_cancel, CReal.zero_add]
        rw [h1, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
            CReal.add_assoc, ← CReal.add_assoc (-cosQ a), CReal.neg_add_cancel, CReal.zero_add]
      have hR : RatQ.ofNat 18 * RatQ.invNat (k + 1) + RatQ.ofNat 12 * RatQ.invNat (k + 1) +
          RatQ.ofNat 18 * RatQ.invNat (k + 1) = RatQ.ofNat 48 * RatQ.invNat (k + 1) := by
        rw [← RatQ.add_mul, ← RatQ.add_mul]
        apply congrArg (fun z => z * RatQ.invNat (k + 1)); decide
      rw [hL, hR] at htot
      have hfin := creal_add_le_add htot (CReal.le_refl (cosCReal (CReal.mk u)))
      rwa [CReal.sub_add_cancel, CReal.add_comm] at hfin

/-- Constructive order-reversal of `cosCReal` on `[0, 2]` (zero `Classical.choice`). -/
theorem le_of_cosCReal_ge_on_0_2 {x y : CReal} (hx0 : 0 ≤ x) (hx2 : x ≤ CReal.ofRat 2)
    (hy0 : 0 ≤ y) (hy2 : y ≤ CReal.ofRat 2) (hcos : cosCReal y ≤ cosCReal x) : x ≤ y := by
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      refine ⟨?_⟩
      change RegReal.le u v
      apply RegReal.le_of_forall_eps
      intro eps heps
      let heps2 : RatQ := eps / 2
      have h2pos : (0 : RatQ) < 2 := by decide
      have heps2_pos : 0 < heps2 := RatQ.div_pos heps h2pos
      have heps2_sq_pos : 0 < heps2 * heps2 := RatQ.mul_pos heps2_pos heps2_pos
      let M1 := RatQ.ceilNat (RatQ.ofNat 2 / heps2)
      let M2 := RatQ.ceilNat (RatQ.ofNat 648 / (heps2 * heps2))
      refine ⟨M1 + M2, ?_⟩
      intro m hm
      let a := ratClamp 0 2 (u.approx m)
      let b := ratClamp 0 2 (v.approx m)
      have ha_bd := ratClamp_bounds (by decide : (0 : RatQ) ≤ 2) (u.approx m)
      have hb_bd := ratClamp_bounds (by decide : (0 : RatQ) ≤ 2) (v.approx m)
      have hinv_nn : 0 ≤ RatQ.invNat (m + 1) := RatQ.invNat_nonneg (Nat.succ_pos m)
      have h2inv_nn : 0 ≤ RatQ.ofNat 2 * RatQ.invNat (m + 1) :=
        RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) hinv_nn
      have hxa := clamp_approx_creal_bounds u (lo := 0) (hi := 2) (by decide) hx0 hx2 m
      have hyb := clamp_approx_creal_bounds v (lo := 0) (hi := 2) (by decide) hy0 hy2 m
      have hua : RatQ.abs (u.approx m - a) ≤ RatQ.invNat (m + 1) :=
        creal_clamp_approx_bounds u (lo := 0) (hi := 2) (by decide) hx0 hx2 m
      have hvb : RatQ.abs (v.approx m - b) ≤ RatQ.invNat (m + 1) :=
        creal_clamp_approx_bounds v (lo := 0) (hi := 2) (by decide) hy0 hy2 m
      have hlip_x := cosCReal_lipschitz_symm h2inv_nn hxa.1 hxa.2
      have hlip_y := cosCReal_lipschitz_symm h2inv_nn hyb.1 hyb.2
      have h92 : RatQ.ofNat 9 * (RatQ.ofNat 2 * RatQ.invNat (m + 1)) =
          RatQ.ofNat 18 * RatQ.invNat (m + 1) := by
        rw [← RatQ.mul_assoc]; apply congrArg (fun z => z * RatQ.invNat (m + 1)); decide
      rw [h92] at hlip_x hlip_y
      have hcos_ba : cosQ b - cosQ a ≤ CReal.ofRat (RatQ.ofNat 36 * RatQ.invNat (m + 1)) := by
        have h1 : cosQ b - cosCReal (CReal.mk v) + (cosCReal (CReal.mk v) - cosCReal (CReal.mk u)) +
            (cosCReal (CReal.mk u) - cosQ a) ≤
            CReal.ofRat (RatQ.ofNat 18 * RatQ.invNat (m + 1)) + 0 +
            CReal.ofRat (RatQ.ofNat 18 * RatQ.invNat (m + 1)) := by
          have hvu : cosCReal (CReal.mk v) - cosCReal (CReal.mk u) ≤ 0 := by
            have hcos' : cosCReal (CReal.mk v) ≤ cosCReal (CReal.mk u) := hcos
            have := creal_sub_le_sub hcos' (CReal.le_refl (cosCReal (CReal.mk u)))
            rwa [CReal.sub_self] at this
          exact creal_add_le_add (creal_add_le_add hlip_y.1 hvu) hlip_x.2
        have hL : (cosQ b - cosCReal (CReal.mk v)) + (cosCReal (CReal.mk v) - cosCReal (CReal.mk u)) +
            (cosCReal (CReal.mk u) - cosQ a) = cosQ b - cosQ a := by
          have hstep : (cosQ b - cosCReal (CReal.mk v)) + (cosCReal (CReal.mk v) - cosCReal (CReal.mk u)) =
              cosQ b - cosCReal (CReal.mk u) := by
            rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
                CReal.add_assoc, ← CReal.add_assoc (-cosCReal (CReal.mk v)), CReal.neg_add_cancel, CReal.zero_add]
          rw [hstep, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
              CReal.add_assoc, ← CReal.add_assoc (-cosCReal (CReal.mk u)), CReal.neg_add_cancel, CReal.zero_add]
        rw [hL, CReal.add_zero, ← CReal.ofRat_add] at h1
        have h36 : RatQ.ofNat 18 * RatQ.invNat (m + 1) + RatQ.ofNat 18 * RatQ.invNat (m + 1) =
            RatQ.ofNat 36 * RatQ.invNat (m + 1) := by
          rw [← RatQ.add_mul]; apply congrArg (fun z => z * RatQ.invNat (m + 1)); decide
        rwa [h36] at h1
      have hdiff_le : a - b ≤ heps2 := by
        rcases RatQ.le_total a b with hab | hba
        · have h0 : a - b ≤ 0 := by
            have := RatQ.sub_le_sub hab (RatQ.le_refl b); rwa [RatQ.sub_self] at this
          exact RatQ.le_trans h0 (RatQ.le_of_lt heps2_pos)
        · have hdec := cosQ_strict_decrease_full hb_bd.1 hba ha_bd.2
          have hsqC := CReal.le_trans hdec hcos_ba
          have hsq : (a - b) * (a - b) / 18 ≤ RatQ.ofNat 36 * RatQ.invNat (m + 1) :=
            CReal.ofRat_le_ofRat.mp hsqC
          rw [RatQ.div_le_iff (by decide : (0 : RatQ) < 18)] at hsq
          have h648 : RatQ.ofNat 36 * RatQ.invNat (m + 1) * 18 =
              RatQ.ofNat 648 * RatQ.invNat (m + 1) := by
            rw [RatQ.mul_comm (RatQ.ofNat 36 * RatQ.invNat (m + 1)) 18, ← RatQ.mul_assoc]
            apply congrArg (fun z => z * RatQ.invNat (m + 1)); decide
          rw [h648] at hsq
          have hbd : RatQ.ofNat 648 * RatQ.invNat (m + 1) ≤ heps2 * heps2 := by
            rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
                RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
            have hM : RatQ.ofNat 648 / (heps2 * heps2) ≤ RatQ.ofNat (m + 1) :=
              RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
            have hM' := (RatQ.div_le_iff heps2_sq_pos).mp hM
            rwa [RatQ.mul_comm (RatQ.ofNat (m + 1))] at hM'
          exact ratQ_le_of_sq_le (RatQ.sub_nonneg_iff.mpr hba) (RatQ.le_of_lt heps2_pos)
            (RatQ.le_trans hsq hbd)
      have h2inv_le : RatQ.ofNat 2 * RatQ.invNat (m + 1) ≤ heps2 := by
        rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
            RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
        have hM : RatQ.ofNat 2 / heps2 ≤ RatQ.ofNat (m + 1) :=
          RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
        have hM' := (RatQ.div_le_iff heps2_pos).mp hM
        rwa [RatQ.mul_comm (RatQ.ofNat (m + 1))] at hM'
      have hu_le : u.approx m ≤ a + RatQ.invNat (m + 1) := by
        have := RatQ.add_le_add_right (RatQ.abs_le_iff.mp hua).2 a
        rwa [RatQ.sub_add_cancel, RatQ.add_comm] at this
      have hb_le : b ≤ v.approx m + RatQ.invNat (m + 1) := by
        rw [RatQ.abs_sub_comm] at hvb
        have := RatQ.add_le_add_right (RatQ.abs_le_iff.mp hvb).2 (v.approx m)
        rwa [RatQ.sub_add_cancel, RatQ.add_comm] at this
      have hab_le : a ≤ b + heps2 := by
        have := RatQ.add_le_add_right hdiff_le b
        rwa [RatQ.sub_add_cancel, RatQ.add_comm] at this
      have hsum_eps : RatQ.ofNat 2 * RatQ.invNat (m + 1) + heps2 ≤ eps := by
        have hsum : heps2 + heps2 = eps := by
          dsimp only [heps2]
          rw [RatQ.div_add_div_same]
          have h2 : eps + eps = eps * 2 := by
            have h11 : (2 : RatQ) = 1 + 1 := by decide
            rw [h11, RatQ.mul_add, RatQ.mul_one]
          rw [h2, RatQ.mul_div_cancel _ (by decide : (2 : RatQ) ≠ 0)]
        rw [← hsum]
        exact RatQ.add_le_add_right h2inv_le heps2
      have h1 : u.approx m ≤ v.approx m + (RatQ.ofNat 2 * RatQ.invNat (m + 1) + heps2) := by
        have ht1 := RatQ.le_trans hu_le (RatQ.add_le_add_right hab_le (RatQ.invNat (m + 1)))
        have ht2 := RatQ.le_trans ht1 (RatQ.add_le_add_right
          (RatQ.add_le_add_right hb_le heps2) (RatQ.invNat (m + 1)))
        have hre : v.approx m + RatQ.invNat (m + 1) + heps2 + RatQ.invNat (m + 1) =
            v.approx m + (RatQ.ofNat 2 * RatQ.invNat (m + 1) + heps2) := by
          have h2 : RatQ.ofNat 2 * RatQ.invNat (m + 1) =
              RatQ.invNat (m + 1) + RatQ.invNat (m + 1) := by
            have h11 : RatQ.ofNat 2 = 1 + 1 := by decide
            rw [h11, RatQ.add_mul, RatQ.one_mul]
          rw [h2]
          calc v.approx m + RatQ.invNat (m + 1) + heps2 + RatQ.invNat (m + 1)
              = v.approx m + (RatQ.invNat (m + 1) + (heps2 + RatQ.invNat (m + 1))) := by
                  simp only [RatQ.add_assoc]
            _ = v.approx m + (RatQ.invNat (m + 1) + (RatQ.invNat (m + 1) + heps2)) := by
                  rw [RatQ.add_comm heps2 (RatQ.invNat (m + 1))]
            _ = v.approx m + (RatQ.invNat (m + 1) + RatQ.invNat (m + 1) + heps2) := by
                  rw [← RatQ.add_assoc (RatQ.invNat (m + 1))]
        rwa [hre] at ht2
      exact RatQ.le_trans h1 (RatQ.add_le_add_left hsum_eps _)

theorem cosCReal_pi_sub (x : CReal) : cosCReal (piCReal - x) = -cosCReal x := by
  rw [cosCReal_sub, cosCReal_pi, sinCReal_pi, CReal.zero_mul, CReal.add_zero]
  change CReal.ofRat (-1) * cosCReal x = -cosCReal x
  rw [CReal.ofRat_neg, CReal.neg_mul]
  change -(1 * cosCReal x) = -cosCReal x
  rw [CReal.one_mul]

theorem sinCReal_pi_sub (x : CReal) : sinCReal (piCReal - x) = sinCReal x := by
  rw [CReal.sub_eq_add_neg, sinCReal_add, sinCReal_pi, cosCReal_pi,
      CReal.zero_mul, CReal.zero_add, sinCReal_neg]
  change CReal.ofRat (-1) * (-sinCReal x) = sinCReal x
  rw [CReal.ofRat_neg, CReal.neg_mul, CReal.mul_neg, CReal.neg_neg]
  change 1 * sinCReal x = sinCReal x
  rw [CReal.one_mul]

theorem piHalf_ge_three_halves : CReal.ofRat ((3 : RatQ) / 2) ≤ piHalf :=
  (trisectTower piHalfBox).lo_le_toCReal 0

theorem piHalf_le_eight_fifths : piHalf ≤ CReal.ofRat ((8 : RatQ) / 5) :=
  (trisectTower piHalfBox).toCReal_le_hi 0

theorem piHalf_nonneg : (0 : CReal) ≤ piHalf :=
  CReal.le_trans (by change CReal.ofRat 0 ≤ CReal.ofRat ((3 : RatQ) / 2); exact CReal.ofRat_le_ofRat.mpr (by decide))
    piHalf_ge_three_halves

theorem piHalf_le_two : piHalf ≤ CReal.ofRat 2 :=
  CReal.le_trans piHalf_le_eight_fifths (CReal.ofRat_le_ofRat.mpr (by decide))

theorem piCReal_ge_three : (3 : CReal) ≤ piCReal := by
  unfold piCReal
  have h := creal_add_le_add piHalf_ge_three_halves piHalf_ge_three_halves
  rw [← CReal.ofRat_add] at h
  have h3 : (3 : RatQ) / 2 + (3 : RatQ) / 2 = 3 := by decide
  rwa [h3] at h

theorem piCReal_nonneg : (0 : CReal) ≤ piCReal :=
  CReal.le_trans (by change CReal.ofRat 0 ≤ CReal.ofRat 3; exact CReal.ofRat_le_ofRat.mpr (by decide))
    piCReal_ge_three

theorem piCReal_le_sixteen_fifths : piCReal ≤ CReal.ofRat ((16 : RatQ) / 5) := by
  unfold piCReal
  have h := creal_add_le_add piHalf_le_eight_fifths piHalf_le_eight_fifths
  rw [← CReal.ofRat_add] at h
  have h16 : (8 : RatQ) / 5 + (8 : RatQ) / 5 = 16 / 5 := by decide
  rwa [h16] at h

theorem cosCReal_nonneg_on_0_piHalf {x : CReal} (hx0 : 0 ≤ x) (hx : x ≤ piHalf) :
    (0 : CReal) ≤ cosCReal x := by
  rw [← cosCReal_piHalf]
  exact cosCReal_antitone_on_0_2 hx0 hx piHalf_le_two

private theorem half_add_half_eq (x : CReal) :
    CReal.ofRat ((1 : RatQ) / 2) * x + CReal.ofRat ((1 : RatQ) / 2) * x = x := by
  rw [← CReal.add_mul, ← CReal.ofRat_add]
  have h1 : (1 : RatQ) / 2 + (1 : RatQ) / 2 = 1 := by decide
  rw [h1]
  exact CReal.one_mul x

private theorem half_piCReal_eq_piHalf :
    CReal.ofRat ((1 : RatQ) / 2) * piCReal = piHalf := by
  unfold piCReal
  rw [CReal.mul_add, half_add_half_eq piHalf]

theorem cosCReal_antitone_on_0_pi {x y : CReal} (hx0 : 0 ≤ x) (hxy : x ≤ y)
    (hypi : y ≤ piCReal) : cosCReal y ≤ cosCReal x := by
  have hhalf_nn : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 2) := by
    change CReal.ofRat 0 ≤ CReal.ofRat ((1 : RatQ) / 2); exact CReal.ofRat_le_ofRat.mpr (by decide)
  let u := CReal.ofRat ((1 : RatQ) / 2) * x
  let v := CReal.ofRat ((1 : RatQ) / 2) * y
  have hu0 : 0 ≤ u := by
    have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hhalf_nn (CReal.le_refl 0) hx0
    rwa [CReal.zero_mul] at this
  have huv : u ≤ v := creal_mul_le_mul_of_nonneg hhalf_nn (CReal.le_refl _) hx0 hxy
  have hvpi : v ≤ piHalf := by
    rw [← half_piCReal_eq_piHalf]
    exact creal_mul_le_mul_of_nonneg hhalf_nn (CReal.le_refl _) (CReal.le_trans hx0 hxy) hypi
  have hv2 : v ≤ CReal.ofRat 2 := CReal.le_trans hvpi piHalf_le_two
  have hcu : 0 ≤ cosCReal u := cosCReal_nonneg_on_0_piHalf hu0 (CReal.le_trans huv hvpi)
  have hcv : 0 ≤ cosCReal v := cosCReal_nonneg_on_0_piHalf (CReal.le_trans hu0 huv) hvpi
  have hcos_uv : cosCReal v ≤ cosCReal u := cosCReal_antitone_on_0_2 hu0 huv hv2
  have hsq : cosCReal v * cosCReal v ≤ cosCReal u * cosCReal u :=
    creal_mul_le_mul_of_nonneg hcv hcos_uv hcv hcos_uv
  have h2sq : 2 * (cosCReal v * cosCReal v) ≤ 2 * (cosCReal u * cosCReal u) := by
    have h02 : (0 : CReal) ≤ 2 := by
      change CReal.ofRat 0 ≤ CReal.ofRat 2; exact CReal.ofRat_le_ofRat.mpr (by decide)
    have hcv2 : 0 ≤ cosCReal v * cosCReal v := by
      have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hcv (CReal.le_refl 0) hcv
      rwa [CReal.zero_mul] at this
    exact creal_mul_le_mul_of_nonneg h02 (CReal.le_refl 2) hcv2 hsq
  have hsub := creal_sub_le_sub h2sq (CReal.le_refl 1)
  have hx_eq : u + u = x := half_add_half_eq x
  have hy_eq : v + v = y := half_add_half_eq y
  rw [← CReal.mul_assoc, ← cosCReal_double v, ← CReal.mul_assoc, ← cosCReal_double u, hx_eq, hy_eq] at hsub
  exact hsub

theorem le_of_cosCReal_ge_on_0_pi {x y : CReal} (hx0 : 0 ≤ x) (hxpi : x ≤ piCReal)
    (hy0 : 0 ≤ y) (hypi : y ≤ piCReal) (hcos : cosCReal y ≤ cosCReal x) : x ≤ y := by
  have hhalf_nn : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 2) := by
    change CReal.ofRat 0 ≤ CReal.ofRat ((1 : RatQ) / 2); exact CReal.ofRat_le_ofRat.mpr (by decide)
  let u := CReal.ofRat ((1 : RatQ) / 2) * x
  let v := CReal.ofRat ((1 : RatQ) / 2) * y
  have hu0 : 0 ≤ u := by
    have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hhalf_nn (CReal.le_refl 0) hx0
    rwa [CReal.zero_mul] at this
  have hv0 : 0 ≤ v := by
    have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hhalf_nn (CReal.le_refl 0) hy0
    rwa [CReal.zero_mul] at this
  have hupi : u ≤ piHalf := by
    rw [← half_piCReal_eq_piHalf]
    exact creal_mul_le_mul_of_nonneg hhalf_nn (CReal.le_refl _) hx0 hxpi
  have hvpi : v ≤ piHalf := by
    rw [← half_piCReal_eq_piHalf]
    exact creal_mul_le_mul_of_nonneg hhalf_nn (CReal.le_refl _) hy0 hypi
  have hcu : 0 ≤ cosCReal u := cosCReal_nonneg_on_0_piHalf hu0 hupi
  have hcv : 0 ≤ cosCReal v := cosCReal_nonneg_on_0_piHalf hv0 hvpi
  have hx_eq : u + u = x := half_add_half_eq x
  have hy_eq : v + v = y := half_add_half_eq y
  have hsq2 : CReal.ofRat 2 * (cosCReal v * cosCReal v) ≤ CReal.ofRat 2 * (cosCReal u * cosCReal u) := by
    have h1 := creal_add_le_add hcos (CReal.le_refl 1)
    rw [← hx_eq, ← hy_eq, cosCReal_double u, cosCReal_double v,
        CReal.sub_add_cancel, CReal.sub_add_cancel, CReal.mul_assoc, CReal.mul_assoc] at h1
    exact h1
  have hsq : cosCReal v * cosCReal v ≤ cosCReal u * cosCReal u :=
    creal_le_of_mul_le_mul_left (c := 2) (by decide) hsq2
  have hcos_uv : cosCReal v ≤ cosCReal u := creal_le_of_sq_le_of_nonneg hcv hcu hsq
  have huv : u ≤ v :=
    le_of_cosCReal_ge_on_0_2 hu0 (CReal.le_trans hupi piHalf_le_two)
      hv0 (CReal.le_trans hvpi piHalf_le_two) hcos_uv
  rw [← hx_eq, ← hy_eq]
  exact creal_add_le_add huv huv

theorem cosCReal_inj_on_0_pi {x y : CReal} (hx0 : 0 ≤ x) (hxpi : x ≤ piCReal)
    (hy0 : 0 ≤ y) (hypi : y ≤ piCReal) (hcos : cosCReal x = cosCReal y) : x = y :=
  CReal.le_antisymm
    (le_of_cosCReal_ge_on_0_pi hx0 hxpi hy0 hypi (by rw [hcos]; exact CReal.le_refl _))
    (le_of_cosCReal_ge_on_0_pi hy0 hypi hx0 hxpi (by rw [hcos]; exact CReal.le_refl _))

theorem cosCReal_sub_ge_sq_on_0_2 {x y : CReal} {d : RatQ} (hd : 0 ≤ d)
    (hx0 : 0 ≤ x) (hxy : x + CReal.ofRat d ≤ y) (hy2 : y ≤ CReal.ofRat 2) :
    CReal.ofRat (d * d / 18) ≤ cosCReal x - cosCReal y := by
  induction x using Quot.ind with
  | _ u =>
    induction y using Quot.ind with
    | _ v =>
      have hx_le_y : CReal.mk u ≤ CReal.mk v := by
        have h0 : CReal.mk u ≤ CReal.mk u + CReal.ofRat d := by
          have hdC : (0 : CReal) ≤ CReal.ofRat d := by
            change CReal.ofRat 0 ≤ CReal.ofRat d; exact CReal.ofRat_le_ofRat.mpr hd
          have := creal_add_le_add (CReal.le_refl (CReal.mk u)) hdC
          rwa [CReal.add_zero] at this
        exact CReal.le_trans h0 hxy
      have hx2 : CReal.mk u ≤ CReal.ofRat 2 := CReal.le_trans hx_le_y hy2
      have hy0 : 0 ≤ CReal.mk v := CReal.le_trans hx0 hx_le_y
      apply creal_le_of_forall_add_invNat (c := RatQ.ofNat 40) (RatQ.ofNat_nonneg 40)
      intro k
      let a := ratClamp 0 2 (u.approx k)
      let b := ratClamp 0 2 (v.approx k)
      have ha_bd := ratClamp_bounds (by decide : (0 : RatQ) ≤ 2) (u.approx k)
      have hb_bd := ratClamp_bounds (by decide : (0 : RatQ) ≤ 2) (v.approx k)
      have hinv_nn : 0 ≤ RatQ.invNat (k + 1) := RatQ.invNat_nonneg (Nat.succ_pos k)
      have h2inv_nn : 0 ≤ RatQ.ofNat 2 * RatQ.invNat (k + 1) :=
        RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) hinv_nn
      have hxa := clamp_approx_creal_bounds u (lo := 0) (hi := 2) (by decide) hx0 hx2 k
      have hyb := clamp_approx_creal_bounds v (lo := 0) (hi := 2) (by decide) hy0 hy2 k
      have hlip_x := cosCReal_lipschitz_symm h2inv_nn hxa.1 hxa.2
      have hlip_y := cosCReal_lipschitz_symm h2inv_nn hyb.1 hyb.2
      have h92 : RatQ.ofNat 9 * (RatQ.ofNat 2 * RatQ.invNat (k + 1)) =
          RatQ.ofNat 18 * RatQ.invNat (k + 1) := by
        rw [← RatQ.mul_assoc]; apply congrArg (fun z => z * RatQ.invNat (k + 1)); decide
      rw [h92] at hlip_x hlip_y
      have hab_gap : d - RatQ.ofNat 4 * RatQ.invNat (k + 1) ≤ b - a := by
        have h1 := CReal.le_trans (creal_add_le_add hxa.1 (CReal.le_refl (CReal.ofRat d)))
          (CReal.le_trans hxy hyb.2)
        rw [← CReal.ofRat_add] at h1
        have hr := CReal.ofRat_le_ofRat.mp h1
        have h2 := RatQ.sub_le_sub hr (RatQ.le_refl (a + RatQ.ofNat 2 * RatQ.invNat (k + 1)))
        have hL : a - RatQ.ofNat 2 * RatQ.invNat (k + 1) + d - (a + RatQ.ofNat 2 * RatQ.invNat (k + 1)) =
            d - RatQ.ofNat 4 * RatQ.invNat (k + 1) := by
          let t := RatQ.ofNat 2 * RatQ.invNat (k + 1)
          have h4 : t + t = RatQ.ofNat 4 * RatQ.invNat (k + 1) := by
            dsimp only [t]; rw [← RatQ.add_mul]; apply congrArg (fun z => z * RatQ.invNat (k + 1)); decide
          change (a - t) + d - (a + t) = d - RatQ.ofNat 4 * RatQ.invNat (k + 1)
          rw [← h4, RatQ.sub_eq_add_neg (a - t + d), RatQ.sub_eq_add_neg a, RatQ.neg_add,
              RatQ.sub_eq_add_neg d, RatQ.neg_add]
          calc (a + -t) + d + (-a + -t)
              = a + (-t + (d + (-a + -t))) := by
                  rw [RatQ.add_assoc a, RatQ.add_assoc a, RatQ.add_assoc (-t) d]
            _ = a + (-a + (-t + (d + -t))) := by
                  rw [RatQ.add_left_comm d (-a) (-t), RatQ.add_left_comm (-t) (-a)]
            _ = (a + -a) + (-t + (d + -t)) := (RatQ.add_assoc a (-a) _).symm
            _ = d + (-t + -t) := by
                  rw [RatQ.add_neg_cancel, RatQ.zero_add, RatQ.add_left_comm (-t) d (-t)]
        have hR : b + RatQ.ofNat 2 * RatQ.invNat (k + 1) - (a + RatQ.ofNat 2 * RatQ.invNat (k + 1)) = b - a := by
          let t := RatQ.ofNat 2 * RatQ.invNat (k + 1)
          change (b + t) - (a + t) = b - a
          rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.sub_eq_add_neg b]
          calc b + t + (-a + -t)
              = b + (t + (-a + -t)) := RatQ.add_assoc b t _
            _ = b + (-a + (t + -t)) := by rw [RatQ.add_left_comm t (-a) (-t)]
            _ = b + -a := by rw [RatQ.add_neg_cancel, RatQ.add_zero]
        rwa [hL, hR] at h2
      have hd_le2 : d ≤ 2 := by
        have h1 : CReal.ofRat d ≤ CReal.ofRat 2 := by
          have := creal_add_le_add hx0 (CReal.le_refl (CReal.ofRat d))
          rw [CReal.zero_add] at this
          exact CReal.le_trans this (CReal.le_trans hxy hy2)
        exact CReal.ofRat_le_ofRat.mp h1
      rcases RatQ.le_total (RatQ.ofNat 4 * RatQ.invNat (k + 1)) d with hge | hlt
      · have hd'_nn : 0 ≤ d - RatQ.ofNat 4 * RatQ.invNat (k + 1) := RatQ.sub_nonneg_iff.mpr hge
        have hab : a ≤ b := RatQ.sub_nonneg_iff.mp (RatQ.le_trans hd'_nn hab_gap)
        have hdec := cosQ_strict_decrease_full ha_bd.1 hab hb_bd.2
        have hsq_le : (d - RatQ.ofNat 4 * RatQ.invNat (k + 1)) * (d - RatQ.ofNat 4 * RatQ.invNat (k + 1)) ≤
            (b - a) * (b - a) :=
          RatQ.mul_le_mul_of_nonneg hd'_nn hab_gap hd'_nn hab_gap
        have hdiff_d : d * d / 18 ≤
            (d - RatQ.ofNat 4 * RatQ.invNat (k + 1)) * (d - RatQ.ofNat 4 * RatQ.invNat (k + 1)) / 18 +
            RatQ.ofNat 4 * RatQ.invNat (k + 1) := by
          let t := RatQ.ofNat 4 * RatQ.invNat (k + 1)
          have ht_nn : 0 ≤ t := RatQ.mul_nonneg (RatQ.ofNat_nonneg 4) hinv_nn
          have hid : (d - t) * (d - t) + RatQ.ofNat 2 * d * t = d * d + t * t := by
            have h2 : RatQ.ofNat 2 = 1 + 1 := by decide
            rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_comm t d,
                h2, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul,
                RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
                RatQ.neg_add, RatQ.neg_neg]
            calc (d * d + -(d * t)) + (-(d * t) + t * t) + (d * t + d * t)
                = d * d + (-(d * t) + ((-(d * t) + t * t) + (d * t + d * t))) := by
                    rw [RatQ.add_assoc (d * d), RatQ.add_assoc (d * d), RatQ.add_assoc (-(d * t))]
              _ = d * d + (-(d * t) + ((-(d * t) + d * t) + (t * t + d * t))) := by
                    rw [RatQ.add_assoc (-(d * t)) (t * t), RatQ.add_left_comm (t * t) (d * t) (d * t),
                        ← RatQ.add_assoc (-(d * t)) (d * t)]
              _ = d * d + (-(d * t) + (d * t + t * t)) := by
                    rw [RatQ.neg_add_cancel, RatQ.zero_add, RatQ.add_comm (t * t) (d * t)]
              _ = d * d + t * t := by
                    rw [← RatQ.add_assoc (-(d * t)) (d * t), RatQ.neg_add_cancel, RatQ.zero_add]
          have hstep1 : d * d ≤ (d - t) * (d - t) + RatQ.ofNat 2 * d * t := by
            rw [hid]
            have := RatQ.add_le_add_left (RatQ.sq_nonneg t) (d * d)
            rwa [RatQ.add_zero] at this
          have hstep2 : RatQ.ofNat 2 * d * t ≤ RatQ.ofNat 18 * t := by
            apply RatQ.mul_le_mul_of_nonneg_right _ ht_nn
            have h1 := RatQ.mul_le_mul_of_nonneg_left hd_le2 (RatQ.ofNat_nonneg 2)
            exact RatQ.le_trans h1 (by decide)
          have hstep3 := RatQ.le_trans hstep1 (RatQ.add_le_add_left hstep2 _)
          have hdiv := RatQ.div_le_div_of_nonneg_right hstep3 (by decide : (0 : RatQ) < 18)
          rw [← RatQ.div_add_div_same, RatQ.mul_comm (RatQ.ofNat 18) t] at hdiv
          change d * d / 18 ≤ (d - t) * (d - t) / 18 + t * 18 / 18 at hdiv
          rw [RatQ.mul_div_cancel t (by decide : (18 : RatQ) ≠ 0)] at hdiv
          exact hdiv
        have h1 := RatQ.le_trans hdiff_d (RatQ.add_le_add_right
          (RatQ.div_le_div_of_nonneg_right hsq_le (by decide : (0 : RatQ) < 18)) _)
        have h1C := CReal.ofRat_le_ofRat.mpr h1
        rw [CReal.ofRat_add] at h1C
        have hba_bound : CReal.ofRat (d * d / 18) ≤
            (cosQ a - cosQ b) + CReal.ofRat (RatQ.ofNat 4 * RatQ.invNat (k + 1)) :=
          CReal.le_trans h1C (creal_add_le_add hdec (CReal.le_refl _))
        have hdiff_cos : cosQ a - cosQ b ≤
            (cosCReal (CReal.mk u) - cosCReal (CReal.mk v)) +
            CReal.ofRat (RatQ.ofNat 36 * RatQ.invNat (k + 1)) := by
          have hsum := creal_add_le_add hlip_x.1 hlip_y.2
          rw [← CReal.ofRat_add] at hsum
          have h36 : RatQ.ofNat 18 * RatQ.invNat (k + 1) + RatQ.ofNat 18 * RatQ.invNat (k + 1) =
              RatQ.ofNat 36 * RatQ.invNat (k + 1) := by
            rw [← RatQ.add_mul]; apply congrArg (fun z => z * RatQ.invNat (k + 1)); decide
          rw [h36] at hsum
          have hadd := creal_add_le_add hsum (CReal.le_refl (cosCReal (CReal.mk u) - cosCReal (CReal.mk v)))
          have hL : (cosQ a - cosCReal (CReal.mk u)) + (cosCReal (CReal.mk v) - cosQ b) +
              (cosCReal (CReal.mk u) - cosCReal (CReal.mk v)) = cosQ a - cosQ b := by
            rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg]
            let ca := cosQ a
            let cb := cosQ b
            let cu := cosCReal (CReal.mk u)
            let cv := cosCReal (CReal.mk v)
            change ca + -cu + (cv + -cb) + (cu + -cv) = ca + -cb
            calc ca + -cu + (cv + -cb) + (cu + -cv)
                = ca + (-cu + ((cv + -cb) + (cu + -cv))) := by
                    rw [CReal.add_assoc ca, CReal.add_assoc ca, CReal.add_assoc (-cu)]
              _ = ca + (-cu + (cu + ((cv + -cb) + -cv))) := by
                    rw [CReal.add_left_comm (cv + -cb) cu (-cv)]
              _ = ca + ((-cu + cu) + (cv + -cv + -cb)) := by
                    rw [← CReal.add_assoc (-cu) cu, CReal.add_assoc cv (-cb) (-cv),
                        CReal.add_comm (-cb) (-cv), ← CReal.add_assoc cv (-cv) (-cb)]
              _ = ca + -cb := by
                    rw [CReal.neg_add_cancel, CReal.zero_add, CReal.add_neg_cancel, CReal.zero_add]
          rwa [hL, CReal.add_comm (CReal.ofRat (RatQ.ofNat 36 * RatQ.invNat (k + 1)))] at hadd
        have hfin := CReal.le_trans hba_bound (creal_add_le_add hdiff_cos (CReal.le_refl _))
        rw [CReal.add_assoc, ← CReal.ofRat_add] at hfin
        have h40 : RatQ.ofNat 36 * RatQ.invNat (k + 1) + RatQ.ofNat 4 * RatQ.invNat (k + 1) =
            RatQ.ofNat 40 * RatQ.invNat (k + 1) := by
          rw [← RatQ.add_mul]; apply congrArg (fun z => z * RatQ.invNat (k + 1)); decide
        rwa [h40] at hfin
      · have hdd : d * d / 18 ≤ RatQ.ofNat 40 * RatQ.invNat (k + 1) := by
          have h1 : d * d ≤ 2 * (RatQ.ofNat 4 * RatQ.invNat (k + 1)) :=
            RatQ.mul_le_mul_of_nonneg hd hd_le2 hd hlt
          have h2 := RatQ.div_le_div_of_nonneg_right h1 (by decide : (0 : RatQ) < 18)
          have h3 : 2 * (RatQ.ofNat 4 * RatQ.invNat (k + 1)) / 18 ≤ RatQ.ofNat 40 * RatQ.invNat (k + 1) := by
            rw [RatQ.div_le_iff (by decide : (0 : RatQ) < 18), ← RatQ.mul_assoc,
                RatQ.mul_comm (RatQ.ofNat 40 * RatQ.invNat (k + 1)) 18, ← RatQ.mul_assoc]
            exact RatQ.mul_le_mul_of_nonneg_right (by decide : (2 : RatQ) * RatQ.ofNat 4 ≤ 18 * RatQ.ofNat 40) hinv_nn
          exact RatQ.le_trans h2 h3
        have hanti : (0 : CReal) ≤ cosCReal (CReal.mk u) - cosCReal (CReal.mk v) :=
          creal_sub_nonneg_iff.mpr (cosCReal_antitone_on_0_2 hx0 hx_le_y hy2)
        have h0 := creal_add_le_add hanti (CReal.ofRat_le_ofRat.mpr hdd)
        rwa [CReal.zero_add] at h0

theorem cosCReal_strict_decrease_on_0_pi {x y : CReal} (hx0 : 0 ≤ x)
    (hxy : CReal.lt x y) (hypi : y ≤ piCReal) : CReal.lt (cosCReal y) (cosCReal x) := by
  rcases hxy with ⟨eps, heps, hle⟩
  have hhalf_nn : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 2) := by
    change CReal.ofRat 0 ≤ CReal.ofRat ((1 : RatQ) / 2); exact CReal.ofRat_le_ofRat.mpr (by decide)
  let d := eps / 2
  have hd_pos : 0 < d := RatQ.div_pos heps (by decide : (0 : RatQ) < 2)
  have hd_nn : 0 ≤ d := RatQ.le_of_lt hd_pos
  let u := CReal.ofRat ((1 : RatQ) / 2) * x
  let v := CReal.ofRat ((1 : RatQ) / 2) * y
  have hu0 : 0 ≤ u := by
    have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hhalf_nn (CReal.le_refl 0) hx0
    rwa [CReal.zero_mul] at this
  have hepsC : (0 : CReal) ≤ CReal.ofRat eps := by
    change CReal.ofRat 0 ≤ CReal.ofRat eps; exact CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt heps)
  have hdC : (0 : CReal) ≤ CReal.ofRat d := by
    change CReal.ofRat 0 ≤ CReal.ofRat d; exact CReal.ofRat_le_ofRat.mpr hd_nn
  have hxeps_nn : (0 : CReal) ≤ x + CReal.ofRat eps := by
    have := creal_add_le_add hx0 hepsC; rwa [CReal.add_zero] at this
  have huv_gap : u + CReal.ofRat d ≤ v := by
    have hmul := creal_mul_le_mul_of_nonneg hhalf_nn (CReal.le_refl _) hxeps_nn hle
    rw [CReal.mul_add, ← CReal.ofRat_mul] at hmul
    have hd_eq : (1 : RatQ) / 2 * eps = d := by
      dsimp only [d]; rw [RatQ.div_mul_eq_mul_div, RatQ.one_mul]
    rwa [hd_eq] at hmul
  have huv : u ≤ v := by
    have := creal_add_le_add (CReal.le_refl u) hdC
    rw [CReal.add_zero] at this
    exact CReal.le_trans this huv_gap
  have hvpi : v ≤ piHalf := by
    rw [← half_piCReal_eq_piHalf]
    have hy0 : 0 ≤ y := CReal.le_trans hxeps_nn hle
    exact creal_mul_le_mul_of_nonneg hhalf_nn (CReal.le_refl _) hy0 hypi
  have hv2 : v ≤ CReal.ofRat 2 := CReal.le_trans hvpi piHalf_le_two
  have hcv : 0 ≤ cosCReal v := cosCReal_nonneg_on_0_piHalf (CReal.le_trans hu0 huv) hvpi
  have hsub := cosCReal_sub_ge_sq_on_0_2 hd_nn hu0 huv_gap hv2
  let δ := d * d / 18
  have hδ_pos : 0 < δ := RatQ.div_pos (RatQ.mul_pos hd_pos hd_pos) (by decide)
  have hδ_nn : 0 ≤ δ := RatQ.le_of_lt hδ_pos
  have hsum_ge : CReal.ofRat δ ≤ cosCReal u + cosCReal v := by
    have hneg_v : -cosCReal v ≤ cosCReal v := by
      have := creal_neg_le_neg hcv; rw [CReal.neg_zero] at this
      exact CReal.le_trans this hcv
    have h1 := creal_add_le_add (CReal.le_refl (cosCReal u)) hneg_v
    rw [← CReal.sub_eq_add_neg] at h1
    exact CReal.le_trans hsub h1
  have hprod := creal_mul_le_mul_of_nonneg (CReal.ofRat_le_ofRat.mpr hδ_nn) hsum_ge
    (CReal.ofRat_le_ofRat.mpr hδ_nn) hsub
  rw [← CReal.ofRat_mul] at hprod
  have hprod2 := creal_mul_le_mul_of_nonneg
    (CReal.ofRat_le_ofRat.mpr (by decide : (0 : RatQ) ≤ 2)) (CReal.le_refl (CReal.ofRat 2))
    (CReal.ofRat_le_ofRat.mpr (RatQ.mul_nonneg hδ_nn hδ_nn)) hprod
  rw [← CReal.ofRat_mul] at hprod2
  have hident : CReal.ofRat 2 * ((cosCReal u + cosCReal v) * (cosCReal u - cosCReal v)) =
      cosCReal x - cosCReal y := by
    have hsq : (cosCReal u + cosCReal v) * (cosCReal u - cosCReal v) =
        cosCReal u * cosCReal u - cosCReal v * cosCReal v := by
      rw [CReal.add_mul, CReal.mul_sub, CReal.mul_sub, CReal.mul_comm (cosCReal v) (cosCReal u),
          CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
          CReal.add_assoc, ← CReal.add_assoc (-(cosCReal u * cosCReal v)),
          CReal.neg_add_cancel, CReal.zero_add]
    rw [hsq, CReal.mul_sub]
    have hx_eq : u + u = x := half_add_half_eq x
    have hy_eq : v + v = y := half_add_half_eq y
    calc CReal.ofRat 2 * (cosCReal u * cosCReal u) - CReal.ofRat 2 * (cosCReal v * cosCReal v)
        = (2 * cosCReal u * cosCReal u - 1) - (2 * cosCReal v * cosCReal v - 1) := by
            let A := 2 * (cosCReal u * cosCReal u)
            let B := 2 * (cosCReal v * cosCReal v)
            change A - B = (2 * cosCReal u * cosCReal u - 1) - (2 * cosCReal v * cosCReal v - 1)
            rw [CReal.mul_assoc 2 (cosCReal u) (cosCReal u), CReal.mul_assoc 2 (cosCReal v) (cosCReal v)]
            change A - B = (A - 1) - (B - 1)
            rw [CReal.sub_eq_add_neg A B, CReal.sub_eq_add_neg A 1, CReal.sub_eq_add_neg B 1,
                CReal.sub_eq_add_neg (A + -1), CReal.neg_add, CReal.neg_neg]
            calc A + -B
                = A + (-B + (-1 + 1)) := by rw [CReal.neg_add_cancel, CReal.add_zero]
              _ = A + (-1 + (-B + 1)) := by rw [CReal.add_left_comm (-B) (-1) 1]
              _ = (A + -1) + (-B + 1) := (CReal.add_assoc _ _ _).symm
      _ = cosCReal (u + u) - cosCReal (v + v) := by rw [cosCReal_double u, cosCReal_double v]
      _ = cosCReal x - cosCReal y := by rw [hx_eq, hy_eq]
  rw [hident] at hprod2
  refine ⟨2 * (δ * δ), RatQ.mul_pos (by decide) (RatQ.mul_pos hδ_pos hδ_pos), ?_⟩
  have hadd := creal_add_le_add (CReal.le_refl (cosCReal y)) hprod2
  rwa [CReal.add_comm (cosCReal y) (cosCReal x - cosCReal y), CReal.sub_add_cancel] at hadd

/-! ### Part 3: Triadic integer trisection on `[0, 8/5]` and universal `arccosHalfCReal` / `arccosCReal` -/

private theorem cosQ_eight_fifths_nonpos : cosQ ((8 : RatQ) / 5) ≤ 0 := piHalfBox.cos_hi

private theorem nine_pow_eq (n : Nat) : 3 ^ n * 3 ^ n = 9 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    calc (3 ^ k * 3) * (3 ^ k * 3)
        = (3 ^ k * 3 ^ k) * (3 * 3) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm 3 (3 ^ k) 3, ← Nat.mul_assoc]
      _ = 9 ^ k * 9 := by rw [ih]

private theorem four_pow_eq (n : Nat) : 2 ^ n * 2 ^ n = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    calc (2 ^ k * 2) * (2 ^ k * 2)
        = (2 ^ k * 2 ^ k) * (2 * 2) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm 2 (2 ^ k) 2, ← Nat.mul_assoc]
      _ = 4 ^ k * 4 := by rw [ih]

private def triadicPt (n p : Nat) : RatQ :=
  RatQ.ofNat (8 * p) / RatQ.ofNat (5 * 3 ^ n)

def arccosTriadicStep (target : RatQ) (n : Nat) (pq : Nat × Nat) : Nat × Nat :=
  let p := pq.1
  let q := pq.2
  let m1 := triadicPt (n + 1) (2 * p + q)
  let m2 := triadicPt (n + 1) (p + 2 * q)
  let K := 256 * 9 ^ n
  let c1 := (cosRegQ m1).approx K
  let c2 := (cosRegQ m2).approx K
  if 2 * target ≤ c1 + c2 then (2 * p + q, 3 * q) else (3 * p, p + 2 * q)

def arccosTriadicIter (target : RatQ) : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 => arccosTriadicStep target n (arccosTriadicIter target n)

private theorem arccosTriadic_inv (target : RatQ) (ht0 : 0 ≤ target) (ht1 : target ≤ 1) :
    ∀ n : Nat,
      let pq := arccosTriadicIter target n
      pq.1 ≤ pq.2 ∧ pq.2 ≤ 3 ^ n ∧ pq.2 - pq.1 = 2 ^ n ∧
      CReal.ofRat target ≤ cosQ (triadicPt n pq.1) ∧
      cosQ (triadicPt n pq.2) ≤ CReal.ofRat target
  | 0 => by
    simp only [arccosTriadicIter, Nat.pow_zero]
    refine ⟨Nat.zero_le 1, Nat.le_refl 1, trivial, ?_, ?_⟩
    · have h0 : triadicPt 0 0 = 0 := by unfold triadicPt; decide
      rw [h0, cosQ_zero]
      change CReal.ofRat target ≤ CReal.ofRat 1
      exact CReal.ofRat_le_ofRat.mpr ht1
    · have h85 : triadicPt 0 1 = (8 : RatQ) / 5 := by unfold triadicPt; decide
      rw [h85]
      exact CReal.le_trans cosQ_eight_fifths_nonpos
        (by change CReal.ofRat 0 ≤ CReal.ofRat target; exact CReal.ofRat_le_ofRat.mpr ht0)
  | n + 1 => by
    have ih := arccosTriadic_inv target ht0 ht1 n
    dsimp only at ih
    rcases ih with ⟨hpq, hq3, hdiff, hlo, hhi⟩
    unfold arccosTriadicIter arccosTriadicStep
    dsimp only
    let p := (arccosTriadicIter target n).1
    let q := (arccosTriadicIter target n).2
    let m1 := triadicPt (n + 1) (2 * p + q)
    let m2 := triadicPt (n + 1) (p + 2 * q)
    let K := 256 * 9 ^ n
    let c1 := (cosRegQ m1).approx K
    let c2 := (cosRegQ m2).approx K
    have htri_scale : ∀ r : Nat, triadicPt (n + 1) (3 * r) = triadicPt n r := by
      intro r
      unfold triadicPt
      have h3ne : RatQ.ofNat 3 ≠ 0 := by decide
      have h5ne : RatQ.ofNat (5 * 3 ^ n) ≠ 0 :=
        RatQ.ofNat_ne_zero (Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))
      have hnum : 8 * (3 * r) = (8 * r) * 3 := by
        rw [Nat.mul_left_comm 8 3 r, Nat.mul_comm 3 (8 * r)]
      have hden : 5 * 3 ^ (n + 1) = (5 * 3 ^ n) * 3 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      rw [hnum, hden, RatQ.ofNat_mul (8 * r) 3, RatQ.ofNat_mul (5 * 3 ^ n) 3,
          ← RatQ.div_mul_div _ _ _ _ h5ne h3ne, RatQ.div_self h3ne, RatQ.mul_one]
    have hm1_nn : 0 ≤ m1 :=
      RatQ.div_nonneg (RatQ.ofNat_nonneg _)
        (RatQ.ofNat_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))
    have hm1_le_m2 : m1 ≤ m2 := by
      apply RatQ.div_le_div_of_nonneg_right
      · exact RatQ.ofNat_le_ofNat (by omega)
      · exact RatQ.ofNat_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    have hm2_le2 : m2 ≤ 2 := by
      unfold m2 triadicPt
      have hden_pos : (0 : RatQ) < RatQ.ofNat (5 * 3 ^ (n + 1)) :=
        RatQ.ofNat_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      rw [RatQ.div_le_iff hden_pos]
      change RatQ.ofNat (8 * (p + 2 * q)) ≤ RatQ.ofNat 2 * RatQ.ofNat (5 * 3 ^ (n + 1))
      rw [← RatQ.ofNat_mul]
      apply RatQ.ofNat_le_ofNat
      rw [Nat.pow_succ]; omega
    have hdrop := cosQ_strict_decrease_full hm1_nn hm1_le_m2 hm2_le2
    have hm2_sub_m1 : m2 - m1 = RatQ.ofNat (8 * 2 ^ n) / RatQ.ofNat (5 * 3 ^ (n + 1)) := by
      unfold m1 m2 triadicPt
      rw [RatQ.div_sub_div_same]
      apply congrArg (fun z => z / RatQ.ofNat (5 * 3 ^ (n + 1)))
      have hsub : 8 * (p + 2 * q) = 8 * (2 * p + q) + 8 * 2 ^ n := by omega
      rw [hsub, RatQ.ofNat_add, RatQ.add_comm (RatQ.ofNat (8 * (2 * p + q))), RatQ.add_sub_cancel]
    have hgap_inv : RatQ.ofNat 2 * RatQ.invNat (K + 1) ≤ (m2 - m1) * (m2 - m1) / 18 := by
      rw [hm2_sub_m1]
      have hden_pos : (0 : RatQ) < RatQ.ofNat (5 * 3 ^ (n + 1)) :=
        RatQ.ofNat_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      have hden_ne : RatQ.ofNat (5 * 3 ^ (n + 1)) ≠ 0 := RatQ.ne_of_gt hden_pos
      rw [RatQ.div_mul_div _ _ _ _ hden_ne hden_ne, ← RatQ.ofNat_mul, ← RatQ.ofNat_mul]
      have hK_pos : 0 < K + 1 := Nat.succ_pos K
      rw [RatQ.invNat_eq_one_div (K + 1) hK_pos, ← RatQ.mul_div_assoc, RatQ.mul_one]
      rw [RatQ.le_div_iff (by decide : (0 : RatQ) < 18), RatQ.div_mul_eq_mul_div]
      rw [RatQ.div_le_iff (RatQ.ofNat_pos hK_pos), RatQ.div_mul_eq_mul_div,
          RatQ.le_div_iff (RatQ.ofNat_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
            (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))))]
      change RatQ.ofNat 2 * RatQ.ofNat 18 * RatQ.ofNat ((5 * 3 ^ (n + 1)) * (5 * 3 ^ (n + 1))) ≤
        RatQ.ofNat ((8 * 2 ^ n) * (8 * 2 ^ n)) * RatQ.ofNat (K + 1)
      rw [← RatQ.ofNat_mul, ← RatQ.ofNat_mul, ← RatQ.ofNat_mul]
      apply RatQ.ofNat_le_ofNat
      have hnum : (8 * 2 ^ n) * (8 * 2 ^ n) = 64 * 4 ^ n := by
        rw [← four_pow_eq n]
        calc (8 * 2 ^ n) * (8 * 2 ^ n)
            = (8 * 8) * (2 ^ n * 2 ^ n) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ n) 8 (2 ^ n), ← Nat.mul_assoc]
          _ = 64 * (2 ^ n * 2 ^ n) := rfl
      have hden : (5 * 3 ^ (n + 1)) * (5 * 3 ^ (n + 1)) = 225 * 9 ^ n := by
        rw [Nat.pow_succ, ← nine_pow_eq n]
        have h15 : 5 * (3 ^ n * 3) = 15 * 3 ^ n := by
          rw [Nat.mul_comm (3 ^ n) 3, ← Nat.mul_assoc]
        rw [h15]
        calc (15 * 3 ^ n) * (15 * 3 ^ n)
            = (15 * 15) * (3 ^ n * 3 ^ n) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm (3 ^ n) 15 (3 ^ n), ← Nat.mul_assoc]
          _ = 225 * (3 ^ n * 3 ^ n) := rfl
      rw [hnum, hden]
      have h4_ge1 : 1 ≤ 4 ^ n := Nat.pow_pos (by decide)
      have hK_ge : 256 * 9 ^ n ≤ K + 1 := Nat.le_succ _
      have hstep1 : 2 * 18 * (225 * 9 ^ n) = 8100 * 9 ^ n := by
        calc 2 * 18 * (225 * 9 ^ n) = (2 * 18 * 225) * 9 ^ n := (Nat.mul_assoc _ _ _).symm
          _ = 8100 * 9 ^ n := rfl
      have hstep2 : 64 * 1 * (256 * 9 ^ n) ≤ 64 * 4 ^ n * (K + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 64 h4_ge1) hK_ge
      have hstep3 : 64 * 1 * (256 * 9 ^ n) = 16384 * 9 ^ n := by
        calc 64 * 1 * (256 * 9 ^ n) = (64 * 1 * 256) * 9 ^ n := (Nat.mul_assoc _ _ _).symm
          _ = 16384 * 9 ^ n := rfl
      rw [hstep1]
      rw [hstep3] at hstep2
      exact Nat.le_trans (Nat.mul_le_mul_right (9 ^ n) (by decide : 8100 ≤ 16384)) hstep2
    have hdrop2 : CReal.ofRat (RatQ.ofNat 2 * RatQ.invNat (K + 1)) ≤ cosQ m1 - cosQ m2 :=
      CReal.le_trans (CReal.ofRat_le_ofRat.mpr hgap_inv) hdrop
    have hb1 := regReal_approx_bounds (cosRegQ m1) K
    have hb2 := regReal_approx_bounds (cosRegQ m2) K
    have h2inv : RatQ.invNat (K + 1) + RatQ.invNat (K + 1) = RatQ.ofNat 2 * RatQ.invNat (K + 1) := by
      have h2 : RatQ.ofNat 2 = 1 + 1 := by decide
      rw [h2, RatQ.add_mul, RatQ.one_mul]
    split
    · rename_i hdec
      dsimp only
      refine ⟨by omega, by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega, ?_, ?_⟩
      · have hsum_c : CReal.ofRat (2 * target) ≤ CReal.ofRat (c1 + c2) :=
          CReal.ofRat_le_ofRat.mpr hdec
        have hc1_le : CReal.ofRat c1 ≤ cosQ m1 + CReal.ofRat (RatQ.invNat (K + 1)) := by
          have := creal_add_le_add hb1.1 (CReal.le_refl (CReal.ofRat (RatQ.invNat (K + 1))))
          rwa [← CReal.ofRat_add, RatQ.sub_add_cancel] at this
        have hc2_le : CReal.ofRat c2 ≤ cosQ m2 + CReal.ofRat (RatQ.invNat (K + 1)) := by
          have := creal_add_le_add hb2.1 (CReal.le_refl (CReal.ofRat (RatQ.invNat (K + 1))))
          rwa [← CReal.ofRat_add, RatQ.sub_add_cancel] at this
        have h1 : CReal.ofRat (c1 + c2) ≤
            (cosQ m1 + cosQ m2) + CReal.ofRat (RatQ.ofNat 2 * RatQ.invNat (K + 1)) := by
          rw [CReal.ofRat_add]
          have h := creal_add_le_add hc1_le hc2_le
          have hre : (cosQ m1 + CReal.ofRat (RatQ.invNat (K + 1))) +
              (cosQ m2 + CReal.ofRat (RatQ.invNat (K + 1))) =
              (cosQ m1 + cosQ m2) + CReal.ofRat (RatQ.ofNat 2 * RatQ.invNat (K + 1)) := by
            rw [← h2inv, CReal.ofRat_add]
            calc cosQ m1 + CReal.ofRat (RatQ.invNat (K + 1)) +
                  (cosQ m2 + CReal.ofRat (RatQ.invNat (K + 1)))
                = cosQ m1 + (CReal.ofRat (RatQ.invNat (K + 1)) +
                  (cosQ m2 + CReal.ofRat (RatQ.invNat (K + 1)))) := CReal.add_assoc _ _ _
              _ = cosQ m1 + (cosQ m2 + (CReal.ofRat (RatQ.invNat (K + 1)) +
                  CReal.ofRat (RatQ.invNat (K + 1)))) := by
                    rw [CReal.add_left_comm (CReal.ofRat (RatQ.invNat (K + 1))) (cosQ m2)]
              _ = (cosQ m1 + cosQ m2) + (CReal.ofRat (RatQ.invNat (K + 1)) +
                  CReal.ofRat (RatQ.invNat (K + 1))) := (CReal.add_assoc _ _ _).symm
          rwa [hre] at h
        have h2 : (cosQ m1 + cosQ m2) + CReal.ofRat (RatQ.ofNat 2 * RatQ.invNat (K + 1)) ≤
            cosQ m1 + cosQ m1 := by
          have h := creal_add_le_add (CReal.le_refl (cosQ m1 + cosQ m2)) hdrop2
          have hre : (cosQ m1 + cosQ m2) + (cosQ m1 - cosQ m2) = cosQ m1 + cosQ m1 := by
            rw [CReal.sub_eq_add_neg, CReal.add_assoc,
                CReal.add_left_comm (cosQ m2) (cosQ m1),
                CReal.add_neg_cancel, CReal.add_zero]
          rwa [hre] at h
        have h3 : CReal.ofRat 2 * CReal.ofRat target ≤ CReal.ofRat 2 * cosQ m1 := by
          have h2m : cosQ m1 + cosQ m1 = CReal.ofRat 2 * cosQ m1 := by
            have h2' : CReal.ofRat 2 = (1 : CReal) + 1 := by
              change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
              rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
            rw [h2', CReal.add_mul, CReal.one_mul]
          rw [← CReal.ofRat_mul, ← h2m]
          exact CReal.le_trans hsum_c (CReal.le_trans h1 h2)
        exact creal_le_of_mul_le_mul_left (c := 2) (by decide) h3
      · rw [htri_scale q]; exact hhi
    · rename_i hndec
      dsimp only
      have hge : c1 + c2 ≤ 2 * target := (RatQ.le_total _ _).resolve_left hndec
      refine ⟨by omega, by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega, ?_, ?_⟩
      · rw [htri_scale p]; exact hlo
      · have h1 : cosQ m2 + cosQ m2 ≤
            (cosQ m1 + cosQ m2) - CReal.ofRat (RatQ.ofNat 2 * RatQ.invNat (K + 1)) := by
          have h := creal_sub_le_sub (CReal.le_refl (cosQ m1 + cosQ m2)) hdrop2
          have hre : (cosQ m1 + cosQ m2) - (cosQ m1 - cosQ m2) = cosQ m2 + cosQ m2 := by
            rw [CReal.sub_eq_add_neg, CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg,
                CReal.add_comm (cosQ m1) (cosQ m2), CReal.add_assoc,
                ← CReal.add_assoc (cosQ m1), CReal.add_neg_cancel, CReal.zero_add]
          rwa [hre] at h
        have h2 : cosQ m1 + cosQ m2 ≤
            CReal.ofRat (c1 + c2) + CReal.ofRat (RatQ.ofNat 2 * RatQ.invNat (K + 1)) := by
          have h := creal_add_le_add hb1.2 hb2.2
          rw [← CReal.ofRat_add] at h
          have hre : (c1 + RatQ.invNat (K + 1)) + (c2 + RatQ.invNat (K + 1)) =
              (c1 + c2) + RatQ.ofNat 2 * RatQ.invNat (K + 1) := by
            rw [← h2inv]
            calc c1 + RatQ.invNat (K + 1) + (c2 + RatQ.invNat (K + 1))
                = c1 + (RatQ.invNat (K + 1) + (c2 + RatQ.invNat (K + 1))) := RatQ.add_assoc _ _ _
              _ = c1 + (c2 + (RatQ.invNat (K + 1) + RatQ.invNat (K + 1))) := by
                    rw [RatQ.add_left_comm (RatQ.invNat (K + 1)) c2]
              _ = (c1 + c2) + (RatQ.invNat (K + 1) + RatQ.invNat (K + 1)) := (RatQ.add_assoc _ _ _).symm
          rwa [hre, CReal.ofRat_add] at h
        have h3 : (cosQ m1 + cosQ m2) - CReal.ofRat (RatQ.ofNat 2 * RatQ.invNat (K + 1)) ≤
            CReal.ofRat (c1 + c2) := by
          have := creal_sub_le_sub h2 (CReal.le_refl (CReal.ofRat (RatQ.ofNat 2 * RatQ.invNat (K + 1))))
          rwa [CReal.add_sub_cancel] at this
        have h4 : CReal.ofRat 2 * cosQ m2 ≤ CReal.ofRat 2 * CReal.ofRat target := by
          have h2m : cosQ m2 + cosQ m2 = CReal.ofRat 2 * cosQ m2 := by
            have h2' : CReal.ofRat 2 = (1 : CReal) + 1 := by
              change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
              rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
            rw [h2', CReal.add_mul, CReal.one_mul]
          rw [← h2m, ← CReal.ofRat_mul]
          exact CReal.le_trans h1 (CReal.le_trans h3 (CReal.ofRat_le_ofRat.mpr hge))
        exact creal_le_of_mul_le_mul_left (c := 2) (by decide) h4

structure ArccosBox (target : RatQ) where
  lo     : RatQ
  hi     : RatQ
  lo_nn  : 0 ≤ lo
  valid  : lo ≤ hi
  hi_le  : hi ≤ (8 : RatQ) / 5
  cos_lo : CReal.ofRat target ≤ cosQ lo
  cos_hi : cosQ hi ≤ CReal.ofRat target

private theorem pow_four_le_pow_nine_div_two : ∀ m : Nat, 4 ^ m * 2 ^ m ≤ 9 ^ m
  | 0 => by decide
  | m + 1 => by
    have ih := pow_four_le_pow_nine_div_two m
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    have h1 : 4 ^ m * 4 * (2 ^ m * 2) = (4 ^ m * 2 ^ m) * 8 := by
      rw [Nat.mul_assoc, Nat.mul_left_comm 4 (2 ^ m) 2, ← Nat.mul_assoc]
    rw [h1]
    exact Nat.le_trans (Nat.mul_le_mul_right 8 ih) (Nat.mul_le_mul_left (9 ^ m) (by decide : 8 ≤ 9))

def arccosBoxApprox (target : RatQ) (ht0 : 0 ≤ target) (ht1 : target ≤ 1) (k : Nat) :
    ArccosBox target :=
  let n := 2 * (k + 3)
  let pq := arccosTriadicIter target n
  have hinv := arccosTriadic_inv target ht0 ht1 n
  { lo := triadicPt n pq.1
    hi := triadicPt n pq.2
    lo_nn := RatQ.div_nonneg (RatQ.ofNat_nonneg _)
      (RatQ.ofNat_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))
    valid := RatQ.div_le_div_of_nonneg_right (RatQ.ofNat_le_ofNat (Nat.mul_le_mul_left 8 hinv.1))
      (RatQ.ofNat_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))
    hi_le := by
      unfold triadicPt
      have hden_pos : (0 : RatQ) < RatQ.ofNat (5 * 3 ^ n) :=
        RatQ.ofNat_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
      rw [RatQ.div_le_iff hden_pos, RatQ.div_mul_eq_mul_div,
          RatQ.le_div_iff (by decide : (0 : RatQ) < 5)]
      change RatQ.ofNat (8 * pq.2) * RatQ.ofNat 5 ≤ RatQ.ofNat 8 * RatQ.ofNat (5 * 3 ^ n)
      rw [← RatQ.ofNat_mul, ← RatQ.ofNat_mul]
      apply RatQ.ofNat_le_ofNat
      have hq3 : pq.2 ≤ 3 ^ n := hinv.2.1
      have h1 : 8 * pq.2 * 5 = 40 * pq.2 := by rw [Nat.mul_right_comm]
      have h2 : 8 * (5 * 3 ^ n) = 40 * 3 ^ n := by rw [← Nat.mul_assoc]
      rw [h1, h2]; exact Nat.mul_le_mul_left 40 hq3
    cos_lo := hinv.2.2.2.1
    cos_hi := hinv.2.2.2.2 }

theorem arccosBoxApprox_width (target : RatQ) (ht0 : 0 ≤ target) (ht1 : target ≤ 1) (k : Nat) :
    (arccosBoxApprox target ht0 ht1 k).hi - (arccosBoxApprox target ht0 ht1 k).lo ≤
      RatQ.invNat (2 * (k + 1)) := by
  unfold arccosBoxApprox
  dsimp only
  let n := 2 * (k + 3)
  have hinv := arccosTriadic_inv target ht0 ht1 n
  have hdiff : (arccosTriadicIter target n).2 - (arccosTriadicIter target n).1 = 2 ^ n := hinv.2.2.1
  have hpq : (arccosTriadicIter target n).1 ≤ (arccosTriadicIter target n).2 := hinv.1
  unfold triadicPt
  rw [RatQ.div_sub_div_same]
  have hsub : RatQ.ofNat (8 * (arccosTriadicIter target n).2) -
      RatQ.ofNat (8 * (arccosTriadicIter target n).1) = RatQ.ofNat (8 * 2 ^ n) := by
    have h1 : 8 * (arccosTriadicIter target n).2 =
        8 * (arccosTriadicIter target n).1 + 8 * 2 ^ n := by omega
    rw [h1, RatQ.ofNat_add, RatQ.add_comm (RatQ.ofNat (8 * (arccosTriadicIter target n).1)),
        RatQ.add_sub_cancel]
  rw [hsub, RatQ.invNat_eq_one_div (2 * (k + 1)) (by omega)]
  have hden_pos : (0 : RatQ) < RatQ.ofNat (5 * 3 ^ n) :=
    RatQ.ofNat_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  rw [RatQ.div_le_iff hden_pos, RatQ.div_mul_eq_mul_div, RatQ.one_mul,
      RatQ.le_div_iff (RatQ.ofNat_pos (by omega : 0 < 2 * (k + 1))), ← RatQ.ofNat_mul]
  apply RatQ.ofNat_le_ofNat
  have h2n : 2 ^ n = 4 ^ (k + 3) := by
    dsimp only [n]
    have h1 : 2 * (k + 3) = (k + 3) + (k + 3) := by omega
    rw [h1, Nat.pow_add, four_pow_eq]
  have h3n : 3 ^ n = 9 ^ (k + 3) := by
    dsimp only [n]
    have h1 : 2 * (k + 3) = (k + 3) + (k + 3) := by omega
    rw [h1, Nat.pow_add, nine_pow_eq]
  rw [h2n, h3n]
  have h49 := pow_four_le_pow_nine_div_two (k + 3)
  have hk_le : 2 * (k + 1) ≤ 2 ^ (k + 1) := by
    have := nat_succ_le_pow_two k; rw [Nat.pow_succ]; omega
  have h1 : 8 * 4 ^ (k + 3) * (2 * (k + 1)) ≤ 4 * (4 ^ (k + 3) * 2 ^ (k + 3)) := by
    have h8 : 2 ^ (k + 3) = 2 ^ (k + 1) * 4 := by rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
    have hstep : 8 * 4 ^ (k + 3) * (2 * (k + 1)) ≤ 8 * 4 ^ (k + 3) * 2 ^ (k + 1) :=
      Nat.mul_le_mul_left _ hk_le
    have hstep2 : 8 * 4 ^ (k + 3) * 2 ^ (k + 1) ≤ 4 * (4 ^ (k + 3) * 2 ^ (k + 3)) := by
      rw [h8]
      have hL : 8 * 4 ^ (k + 3) * 2 ^ (k + 1) = 8 * (4 ^ (k + 3) * 2 ^ (k + 1)) := Nat.mul_assoc _ _ _
      have hR : 4 * (4 ^ (k + 3) * (2 ^ (k + 1) * 4)) = 16 * (4 ^ (k + 3) * 2 ^ (k + 1)) := by
        calc 4 * (4 ^ (k + 3) * (2 ^ (k + 1) * 4))
            = 4 * ((4 ^ (k + 3) * 2 ^ (k + 1)) * 4) := by rw [Nat.mul_assoc]
          _ = 4 * (4 * (4 ^ (k + 3) * 2 ^ (k + 1))) := by rw [Nat.mul_comm _ 4]
          _ = 16 * (4 ^ (k + 3) * 2 ^ (k + 1)) := (Nat.mul_assoc 4 4 _).symm
      rw [hL, hR]
      exact Nat.mul_le_mul_right _ (by decide : 8 ≤ 16)
    exact Nat.le_trans hstep hstep2
  exact Nat.le_trans h1 (Nat.le_trans (Nat.mul_le_mul_left 4 h49)
    (Nat.mul_le_mul_right _ (by decide : 4 ≤ 5)))

private theorem arccosBox_midpoint_gap_sq {t1 t2 : RatQ} (B1 : ArccosBox t1) (B2 : ArccosBox t2)
    {d1 d2 a : RatQ} (hd1 : B1.hi - B1.lo ≤ d1) (hd2 : B2.hi - B2.lo ≤ d2)
    (ha : 0 < a) (hgap : a + (d1 + d2) / 2 < (B1.lo + B1.hi) / 2 - (B2.lo + B2.hi) / 2) :
    a * a / 18 < t2 - t1 := by
  have h2pos : (0 : RatQ) < 2 := by decide
  have hm1 : (B1.lo + B1.hi) / 2 - B1.lo = (B1.hi - B1.lo) / 2 := by
    have h2ne : (2 : RatQ) ≠ 0 := by decide
    have hmul : ((B1.lo + B1.hi) / 2 - B1.lo) * 2 = ((B1.hi - B1.lo) / 2) * 2 := by
      rw [RatQ.sub_mul, RatQ.div_mul_cancel _ h2ne, RatQ.div_mul_cancel _ h2ne]
      have h2 : (2 : RatQ) = 1 + 1 := by decide
      rw [h2, RatQ.mul_add, RatQ.mul_one, RatQ.sub_eq_add_neg, RatQ.neg_add,
          ← RatQ.add_assoc, RatQ.add_assoc B1.lo, RatQ.add_comm B1.hi (-B1.lo),
          ← RatQ.add_assoc B1.lo, RatQ.add_neg_cancel, RatQ.zero_add, ← RatQ.sub_eq_add_neg]
    have hdiv := congrArg (fun z => z / 2) hmul
    rwa [RatQ.mul_div_cancel _ h2ne, RatQ.mul_div_cancel _ h2ne] at hdiv
  have hm2 : B2.hi - (B2.lo + B2.hi) / 2 = (B2.hi - B2.lo) / 2 := by
    have h2ne : (2 : RatQ) ≠ 0 := by decide
    have hmul : (B2.hi - (B2.lo + B2.hi) / 2) * 2 = ((B2.hi - B2.lo) / 2) * 2 := by
      rw [RatQ.sub_mul, RatQ.div_mul_cancel _ h2ne, RatQ.div_mul_cancel _ h2ne]
      have h2 : (2 : RatQ) = 1 + 1 := by decide
      rw [h2, RatQ.mul_add, RatQ.mul_one, RatQ.sub_eq_add_neg, RatQ.neg_add,
          RatQ.add_assoc, RatQ.add_left_comm B2.hi (-B2.lo), ← RatQ.add_assoc B2.hi,
          RatQ.add_neg_cancel, RatQ.add_zero, ← RatQ.sub_eq_add_neg]
    have hdiv := congrArg (fun z => z / 2) hmul
    rwa [RatQ.mul_div_cancel _ h2ne, RatQ.mul_div_cancel _ h2ne] at hdiv
  have hdiff_id : B1.lo - B2.hi =
      ((B1.lo + B1.hi) / 2 - (B2.lo + B2.hi) / 2) - ((B1.hi - B1.lo) / 2 + (B2.hi - B2.lo) / 2) := by
    rw [← hm1, ← hm2, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
        RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_add, RatQ.neg_add,
        RatQ.neg_neg, RatQ.neg_neg]
    let m1 := (B1.lo + B1.hi) / 2
    let m2 := (B2.lo + B2.hi) / 2
    change B1.lo + -B2.hi = m1 + -m2 + (-m1 + B1.lo + (-B2.hi + m2))
    calc B1.lo + -B2.hi
        = (m1 + -m1) + ((B1.lo + -B2.hi) + (m2 + -m2)) := by
            rw [RatQ.add_neg_cancel, RatQ.add_neg_cancel, RatQ.zero_add, RatQ.add_zero]
      _ = m1 + (-m1 + ((B1.lo + -B2.hi) + (-m2 + m2))) := by
            rw [RatQ.add_assoc m1 (-m1), RatQ.add_comm m2 (-m2)]
      _ = m1 + (-m1 + (-m2 + ((B1.lo + -B2.hi) + m2))) := by
            rw [RatQ.add_left_comm (B1.lo + -B2.hi) (-m2) m2]
      _ = m1 + (-m2 + (-m1 + ((B1.lo + -B2.hi) + m2))) := by
            rw [RatQ.add_left_comm (-m1) (-m2)]
      _ = (m1 + -m2) + ((-m1 + B1.lo) + (-B2.hi + m2)) := by
            rw [← RatQ.add_assoc m1 (-m2), RatQ.add_assoc B1.lo (-B2.hi) m2,
                ← RatQ.add_assoc (-m1) B1.lo (-B2.hi + m2)]
  have hsum_le : (B1.hi - B1.lo) / 2 + (B2.hi - B2.lo) / 2 ≤ (d1 + d2) / 2 := by
    rw [RatQ.div_add_div_same]
    exact RatQ.div_le_div_of_nonneg_right (RatQ.add_le_add hd1 hd2) h2pos
  have ha_lt_lh : a < B1.lo - B2.hi := by
    rw [hdiff_id]
    have h1 := RatQ.sub_le_sub (RatQ.le_refl ((B1.lo + B1.hi) / 2 - (B2.lo + B2.hi) / 2)) hsum_le
    have h2 : a < ((B1.lo + B1.hi) / 2 - (B2.lo + B2.hi) / 2) - (d1 + d2) / 2 := by
      rw [RatQ.lt_iff_le_not_le] at hgap ⊢
      constructor
      · have := RatQ.sub_le_sub hgap.1 (RatQ.le_refl ((d1 + d2) / 2))
        rwa [RatQ.add_sub_cancel] at this
      · intro hle
        have := RatQ.add_le_add_right hle ((d1 + d2) / 2)
        rw [RatQ.sub_add_cancel] at this
        exact hgap.2 this
    exact RatQ.lt_of_lt_of_le h2 h1
  have hlh_pos : 0 < B1.lo - B2.hi := RatQ.lt_trans ha ha_lt_lh
  have h2_le_1 : B2.hi ≤ B1.lo := RatQ.sub_nonneg_iff.mp (RatQ.le_of_lt hlh_pos)
  have hdec := cosQ_strict_decrease_full (RatQ.le_trans B2.lo_nn B2.valid) h2_le_1
    (RatQ.le_trans (RatQ.le_trans B1.valid B1.hi_le) (by decide))
  have ht_ge : cosQ B2.hi - cosQ B1.lo ≤ CReal.ofRat (t2 - t1) := by
    rw [CReal.ofRat_sub]
    exact creal_sub_le_sub B2.cos_hi B1.cos_lo
  have hle_rat : (B1.lo - B2.hi) * (B1.lo - B2.hi) / 18 ≤ t2 - t1 :=
    CReal.ofRat_le_ofRat.mp (CReal.le_trans hdec ht_ge)
  have hsq_lt : a * a < (B1.lo - B2.hi) * (B1.lo - B2.hi) := by
    have hle1 := RatQ.mul_le_mul_of_nonneg (RatQ.le_of_lt ha) (RatQ.le_of_lt ha_lt_lh)
      (RatQ.le_of_lt ha) (RatQ.le_of_lt ha_lt_lh)
    rw [RatQ.lt_iff_le_not_le]
    refine ⟨hle1, ?_⟩
    intro hge
    have := ratQ_le_of_sq_le (RatQ.le_of_lt hlh_pos) (RatQ.le_of_lt ha) hge
    exact RatQ.not_le_of_lt ha_lt_lh this
  have hdiv_lt : a * a / 18 < (B1.lo - B2.hi) * (B1.lo - B2.hi) / 18 := by
    rw [RatQ.lt_iff_le_not_le]
    refine ⟨RatQ.div_le_div_of_nonneg_right (RatQ.le_of_lt hsq_lt) (by decide), ?_⟩
    intro hge
    have hmul := RatQ.mul_le_mul_of_nonneg_right hge (by decide : (0 : RatQ) ≤ 18)
    rw [RatQ.div_mul_cancel _ (by decide : (18 : RatQ) ≠ 0),
        RatQ.div_mul_cancel _ (by decide : (18 : RatQ) ≠ 0)] at hmul
    exact RatQ.not_le_of_lt hsq_lt hmul
  exact RatQ.lt_of_lt_of_le hdiv_lt hle_rat

private def arccosIdx (k : Nat) : Nat := 72 * (k + 1) * (k + 1) - 1

private theorem arccosIdx_succ (k : Nat) : arccosIdx k + 1 = 72 * (k + 1) * (k + 1) := by
  unfold arccosIdx
  have h1 : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
  have h72 : 72 * (k + 1) * (k + 1) = 72 * ((k + 1) * (k + 1)) := Nat.mul_assoc 72 _ _
  omega

private theorem invNat_half_sq_div18 (k : Nat) :
    RatQ.invNat (2 * (k + 1)) * RatQ.invNat (2 * (k + 1)) / 18 =
      RatQ.invNat (72 * (k + 1) * (k + 1)) := by
  have hpos1 : 0 < 2 * (k + 1) := by omega
  have hpos2 : 0 < 72 * (k + 1) * (k + 1) := by
    have h1 : 0 < (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
    have h72 : 72 * (k + 1) * (k + 1) = 72 * ((k + 1) * (k + 1)) := Nat.mul_assoc 72 _ _
    omega
  rw [RatQ.invNat_eq_one_div _ hpos1, RatQ.invNat_eq_one_div _ hpos2,
      RatQ.div_mul_div _ _ _ _ (RatQ.ofNat_ne_zero (by omega)) (RatQ.ofNat_ne_zero (by omega)),
      RatQ.one_mul, ← RatQ.ofNat_mul]
  have hdiv : ∀ (x : RatQ) (d : Nat), 0 < d → (x / RatQ.ofNat d) / 18 = x / RatQ.ofNat (18 * d) := by
    intro x d hd
    have hdne : RatQ.ofNat d ≠ 0 := RatQ.ofNat_ne_zero (by omega)
    have h18ne : (18 : RatQ) ≠ 0 := by decide
    change (x * RatQ.inv (RatQ.ofNat d)) * RatQ.inv (RatQ.ofNat 18) =
      x * RatQ.inv (RatQ.ofNat (18 * d))
    rw [RatQ.mul_assoc, ← RatQ.inv_mul_rev (RatQ.ofNat 18) (RatQ.ofNat d) h18ne hdne,
        ← RatQ.ofNat_mul]
  rw [hdiv 1 _ (Nat.mul_pos hpos1 hpos1)]
  apply congrArg (fun z => (1 : RatQ) / RatQ.ofNat z)
  calc 18 * (2 * (k + 1) * (2 * (k + 1)))
      = 18 * (4 * ((k + 1) * (k + 1))) := by
          congr 1
          calc 2 * (k + 1) * (2 * (k + 1))
              = 2 * ((k + 1) * (2 * (k + 1))) := Nat.mul_assoc _ _ _
            _ = 2 * (2 * ((k + 1) * (k + 1))) := by rw [Nat.mul_left_comm (k + 1) 2 (k + 1)]
            _ = 4 * ((k + 1) * (k + 1)) := (Nat.mul_assoc 2 2 _).symm
    _ = 72 * (k + 1) * (k + 1) := by rw [← Nat.mul_assoc, Nat.mul_assoc 72]

private theorem invNat_add_half' (k : Nat) :
    RatQ.invNat (2 * (k + 1)) + RatQ.invNat (2 * (k + 1)) = RatQ.invNat (k + 1) := by
  have h2 : (2 : RatQ) = 1 + 1 := by decide
  rw [RatQ.invNat_eq_one_div _ (by omega), RatQ.invNat_eq_one_div _ (Nat.succ_pos k),
      RatQ.div_add_div_same, ← h2, RatQ.ofNat_mul]
  have h21 : (2 : RatQ) = 2 * 1 := (RatQ.mul_one 2).symm
  rw [h21, ← RatQ.div_mul_div 2 (RatQ.ofNat 2) 1 (RatQ.ofNat (k + 1))
        (by decide) (RatQ.ofNat_ne_zero (by omega))]
  change ((2 : RatQ) / 2) * (1 / RatQ.ofNat (k + 1)) = 1 / RatQ.ofNat (k + 1)
  rw [RatQ.div_self (by decide : (2 : RatQ) ≠ 0), RatQ.one_mul]

private def arccosHalfBoxAt (u : RegReal) (k : Nat) :
    ArccosBox (ratClamp 0 1 (u.approx (arccosIdx k))) :=
  have hb := ratClamp_bounds (by decide : (0 : RatQ) ≤ 1) (u.approx (arccosIdx k))
  arccosBoxApprox (ratClamp 0 1 (u.approx (arccosIdx k))) hb.1 hb.2 k

private def arccosHalfApprox (u : RegReal) : Nat → RatQ
  | 0 => (4 : RatQ) / 5
  | k + 1 =>
    let B := arccosHalfBoxAt u (k + 1)
    (B.lo + B.hi) / 2

private theorem arccosHalfApprox_bounds (u : RegReal) (k : Nat) :
    (0 : RatQ) ≤ arccosHalfApprox u k ∧ arccosHalfApprox u k ≤ (8 : RatQ) / 5 := by
  cases k with
  | zero =>
    change (0 : RatQ) ≤ (4 : RatQ) / 5 ∧ (4 : RatQ) / 5 ≤ (8 : RatQ) / 5
    exact ⟨by decide, by decide⟩
  | succ k' =>
    unfold arccosHalfApprox
    dsimp only
    let B := arccosHalfBoxAt u (k' + 1)
    have h2pos : (0 : RatQ) < 2 := by decide
    have h2 : (2 : RatQ) = 1 + 1 := by decide
    constructor
    · exact RatQ.div_nonneg (RatQ.add_le_add B.lo_nn (RatQ.le_trans B.lo_nn B.valid)) h2pos
    · rw [RatQ.div_le_iff h2pos, h2, RatQ.mul_add, RatQ.mul_one]
      exact RatQ.add_le_add (RatQ.le_trans B.valid B.hi_le) B.hi_le

private theorem abs_four_fifths_sub_le_one {x : RatQ} (hx0 : 0 ≤ x) (hx85 : x ≤ (8 : RatQ) / 5) :
    RatQ.abs ((4 : RatQ) / 5 - x) ≤ 1 := by
  rw [RatQ.abs_le_iff]
  constructor
  · have h1 := RatQ.sub_le_sub (RatQ.le_refl ((4 : RatQ) / 5)) hx85
    exact RatQ.le_trans (by decide : (-1 : RatQ) ≤ (4 : RatQ) / 5 - (8 : RatQ) / 5) h1
  · have h1 := RatQ.sub_le_sub (RatQ.le_refl ((4 : RatQ) / 5)) hx0
    rw [RatQ.sub_zero] at h1
    exact RatQ.le_trans h1 (by decide : (4 : RatQ) / 5 ≤ 1)

def arccosHalfReg (u : RegReal) : RegReal where
  approx := arccosHalfApprox u
  regular m n := by
    cases m with
    | zero =>
      have hb := arccosHalfApprox_bounds u n
      have h1 := abs_four_fifths_sub_le_one hb.1 hb.2
      have hinv : RatQ.invNat 1 = 1 := by decide
      change RatQ.abs ((4 : RatQ) / 5 - arccosHalfApprox u n) ≤ RatQ.invNat 1 + RatQ.invNat (n + 1)
      rw [hinv]
      have := RatQ.add_le_add_left (RatQ.invNat_nonneg (Nat.succ_pos n)) (1 : RatQ)
      rw [RatQ.add_zero] at this
      exact RatQ.le_trans h1 this
    | succ m' =>
      cases n with
      | zero =>
        have hb := arccosHalfApprox_bounds u (m' + 1)
        have h1 := abs_four_fifths_sub_le_one hb.1 hb.2
        rw [RatQ.abs_sub_comm] at h1
        have hinv : RatQ.invNat 1 = 1 := by decide
        change RatQ.abs (arccosHalfApprox u (m' + 1) - (4 : RatQ) / 5) ≤
          RatQ.invNat (m' + 2) + RatQ.invNat 1
        rw [hinv]
        have := RatQ.add_le_add_right (RatQ.invNat_nonneg (Nat.succ_pos (m' + 1))) (1 : RatQ)
        rw [RatQ.zero_add] at this
        exact RatQ.le_trans h1 this
      | succ n' =>
        have hside : ∀ a b : Nat,
            let Ba := arccosHalfBoxAt u a
            let Bb := arccosHalfBoxAt u b
            (Ba.lo + Ba.hi) / 2 - (Bb.lo + Bb.hi) / 2 ≤
              RatQ.invNat (a + 1) + RatQ.invNat (b + 1) := by
          intro a b Ba Bb
          rcases ratQ_lt_or_le (RatQ.invNat (a + 1) + RatQ.invNat (b + 1))
              ((Ba.lo + Ba.hi) / 2 - (Bb.lo + Bb.hi) / 2) with hgt | hle
          · exfalso
            have ha_pos : 0 < RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1)) := by
              have h1 := RatQ.invNat_pos (by omega : 0 < 2 * (a + 1))
              have h2 := RatQ.invNat_nonneg (by omega : 0 < 2 * (b + 1))
              have := RatQ.add_le_add_left h2 (RatQ.invNat (2 * (a + 1)))
              rw [RatQ.add_zero] at this
              exact RatQ.lt_of_lt_of_le h1 this
            have hgap : (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1))) +
                (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1))) / 2 <
                (Ba.lo + Ba.hi) / 2 - (Bb.lo + Bb.hi) / 2 := by
              have hle_sum : (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1))) +
                  (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1))) / 2 ≤
                  RatQ.invNat (a + 1) + RatQ.invNat (b + 1) := by
                have hhalf : (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1))) / 2 ≤
                    RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1)) := by
                  rw [RatQ.div_le_iff (by decide : (0 : RatQ) < 2)]
                  have := RatQ.mul_le_mul_of_nonneg_left (by decide : (1 : RatQ) ≤ 2) (RatQ.le_of_lt ha_pos)
                  rwa [RatQ.mul_one] at this
                have h1 := RatQ.add_le_add_left hhalf (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1)))
                have hre : (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1))) +
                    (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1))) =
                    RatQ.invNat (a + 1) + RatQ.invNat (b + 1) := by
                  calc (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1))) +
                        (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1)))
                      = RatQ.invNat (2 * (a + 1)) + (RatQ.invNat (2 * (b + 1)) +
                        (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1)))) := RatQ.add_assoc _ _ _
                    _ = RatQ.invNat (2 * (a + 1)) + (RatQ.invNat (2 * (a + 1)) +
                        (RatQ.invNat (2 * (b + 1)) + RatQ.invNat (2 * (b + 1)))) := by
                          rw [RatQ.add_left_comm (RatQ.invNat (2 * (b + 1))) (RatQ.invNat (2 * (a + 1)))]
                    _ = (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (a + 1))) +
                        (RatQ.invNat (2 * (b + 1)) + RatQ.invNat (2 * (b + 1))) := (RatQ.add_assoc _ _ _).symm
                    _ = RatQ.invNat (a + 1) + RatQ.invNat (b + 1) := by
                          rw [invNat_add_half' a, invNat_add_half' b]
                rwa [hre] at h1
              exact RatQ.lt_of_le_of_lt hle_sum hgt
            have hwa : Ba.hi - Ba.lo ≤ RatQ.invNat (2 * (a + 1)) := by
              unfold Ba arccosHalfBoxAt; exact arccosBoxApprox_width _ _ _ a
            have hwb : Bb.hi - Bb.lo ≤ RatQ.invNat (2 * (b + 1)) := by
              unfold Bb arccosHalfBoxAt; exact arccosBoxApprox_width _ _ _ b
            have hsq := arccosBox_midpoint_gap_sq Ba Bb hwa hwb ha_pos hgap
            have hsq_ge : RatQ.invNat (72 * (a + 1) * (a + 1)) + RatQ.invNat (72 * (b + 1) * (b + 1)) ≤
                (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1))) *
                (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1))) / 18 := by
              rw [← invNat_half_sq_div18 a, ← invNat_half_sq_div18 b, RatQ.div_add_div_same]
              apply RatQ.div_le_div_of_nonneg_right _ (by decide)
              rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add]
              have hcross : 0 ≤ RatQ.invNat (2 * (a + 1)) * RatQ.invNat (2 * (b + 1)) +
                  RatQ.invNat (2 * (b + 1)) * RatQ.invNat (2 * (a + 1)) :=
                RatQ.add_le_add
                  (RatQ.mul_nonneg (RatQ.invNat_nonneg (by omega)) (RatQ.invNat_nonneg (by omega)))
                  (RatQ.mul_nonneg (RatQ.invNat_nonneg (by omega)) (RatQ.invNat_nonneg (by omega)))
              have hadd := RatQ.add_le_add_left hcross
                (RatQ.invNat (2 * (a + 1)) * RatQ.invNat (2 * (a + 1)) +
                 RatQ.invNat (2 * (b + 1)) * RatQ.invNat (2 * (b + 1)))
              rw [RatQ.add_zero] at hadd
              have hre : RatQ.invNat (2 * (a + 1)) * RatQ.invNat (2 * (a + 1)) +
                  RatQ.invNat (2 * (b + 1)) * RatQ.invNat (2 * (b + 1)) +
                  (RatQ.invNat (2 * (a + 1)) * RatQ.invNat (2 * (b + 1)) +
                   RatQ.invNat (2 * (b + 1)) * RatQ.invNat (2 * (a + 1))) =
                  (RatQ.invNat (2 * (a + 1)) * RatQ.invNat (2 * (a + 1)) +
                   RatQ.invNat (2 * (a + 1)) * RatQ.invNat (2 * (b + 1))) +
                  (RatQ.invNat (2 * (b + 1)) * RatQ.invNat (2 * (a + 1)) +
                   RatQ.invNat (2 * (b + 1)) * RatQ.invNat (2 * (b + 1))) := by
                calc _ = RatQ.invNat (2 * (a + 1)) * RatQ.invNat (2 * (a + 1)) +
                      (RatQ.invNat (2 * (b + 1)) * RatQ.invNat (2 * (b + 1)) +
                      (RatQ.invNat (2 * (a + 1)) * RatQ.invNat (2 * (b + 1)) +
                       RatQ.invNat (2 * (b + 1)) * RatQ.invNat (2 * (a + 1)))) := RatQ.add_assoc _ _ _
                  _ = RatQ.invNat (2 * (a + 1)) * RatQ.invNat (2 * (a + 1)) +
                      (RatQ.invNat (2 * (a + 1)) * RatQ.invNat (2 * (b + 1)) +
                      (RatQ.invNat (2 * (b + 1)) * RatQ.invNat (2 * (a + 1)) +
                       RatQ.invNat (2 * (b + 1)) * RatQ.invNat (2 * (b + 1)))) := by
                        rw [RatQ.add_left_comm (RatQ.invNat (2 * (b + 1)) * RatQ.invNat (2 * (b + 1))),
                            RatQ.add_comm (RatQ.invNat (2 * (b + 1)) * RatQ.invNat (2 * (b + 1)))]
                  _ = _ := (RatQ.add_assoc _ _ _).symm
              rwa [hre] at hadd
            have hq_le : ratClamp 0 1 (u.approx (arccosIdx b)) - ratClamp 0 1 (u.approx (arccosIdx a)) ≤
                RatQ.invNat (72 * (a + 1) * (a + 1)) + RatQ.invNat (72 * (b + 1) * (b + 1)) := by
              have h1 := RatQ.le_trans
                (RatQ.le_abs_self (ratClamp 0 1 (u.approx (arccosIdx b)) - ratClamp 0 1 (u.approx (arccosIdx a))))
                (abs_ratClamp_sub_le 0 1 (u.approx (arccosIdx b)) (u.approx (arccosIdx a)))
              have h2 := u.regular (arccosIdx b) (arccosIdx a)
              rw [arccosIdx_succ a, arccosIdx_succ b, RatQ.add_comm] at h2
              exact RatQ.le_trans h1 h2
            exact RatQ.not_le_of_lt (RatQ.lt_of_le_of_lt hsq_ge hsq) hq_le
          · exact hle
        change RatQ.abs (((arccosHalfBoxAt u (m' + 1)).lo + (arccosHalfBoxAt u (m' + 1)).hi) / 2 -
          ((arccosHalfBoxAt u (n' + 1)).lo + (arccosHalfBoxAt u (n' + 1)).hi) / 2) ≤
          RatQ.invNat (m' + 1 + 1) + RatQ.invNat (n' + 1 + 1)
        rw [RatQ.abs_le_iff]
        constructor
        · have h := RatQ.neg_le_neg (hside (n' + 1) (m' + 1))
          rwa [RatQ.neg_sub, RatQ.add_comm (RatQ.invNat (n' + 1 + 1))] at h
        · exact hside (m' + 1) (n' + 1)

theorem arccosHalfReg_resp_equiv {u v : RegReal} (h : RegReal.equiv u v) :
    RegReal.equiv (arccosHalfReg u) (arccosHalfReg v) := by
  intro m
  cases m with
  | zero =>
    change RatQ.abs ((4 : RatQ) / 5 - (4 : RatQ) / 5) ≤ RatQ.ofNat 2 * RatQ.invNat 1
    rw [RatQ.sub_self, RatQ.abs_zero]
    exact RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) (RatQ.invNat_nonneg (by decide))
  | succ m' =>
    let k := m' + 1
    have hside : ∀ (x y : RegReal), RegReal.equiv x y →
        let Bx := arccosHalfBoxAt x k
        let By := arccosHalfBoxAt y k
        (Bx.lo + Bx.hi) / 2 - (By.lo + By.hi) / 2 ≤ RatQ.ofNat 2 * RatQ.invNat (k + 1) := by
      intro x y hxy Bx By
      rcases ratQ_lt_or_le (RatQ.ofNat 2 * RatQ.invNat (k + 1))
          ((Bx.lo + Bx.hi) / 2 - (By.lo + By.hi) / 2) with hgt | hle
      · exfalso
        have ha_pos : 0 < RatQ.invNat (k + 1) := RatQ.invNat_pos (Nat.succ_pos k)
        have hgap : RatQ.invNat (k + 1) +
            (RatQ.invNat (2 * (k + 1)) + RatQ.invNat (2 * (k + 1))) / 2 <
            (Bx.lo + Bx.hi) / 2 - (By.lo + By.hi) / 2 := by
          have hle_sum : RatQ.invNat (k + 1) +
              (RatQ.invNat (2 * (k + 1)) + RatQ.invNat (2 * (k + 1))) / 2 ≤
              RatQ.ofNat 2 * RatQ.invNat (k + 1) := by
            rw [invNat_add_half' k]
            have hhalf : RatQ.invNat (k + 1) / 2 ≤ RatQ.invNat (k + 1) := by
              rw [RatQ.div_le_iff (by decide : (0 : RatQ) < 2)]
              have := RatQ.mul_le_mul_of_nonneg_left (by decide : (1 : RatQ) ≤ 2) (RatQ.le_of_lt ha_pos)
              rwa [RatQ.mul_one] at this
            have h1 := RatQ.add_le_add_left hhalf (RatQ.invNat (k + 1))
            have h2 : RatQ.ofNat 2 = 1 + 1 := by decide
            rwa [← RatQ.one_mul (RatQ.invNat (k + 1)), ← RatQ.add_mul, ← h2, RatQ.one_mul] at h1
          exact RatQ.lt_of_le_of_lt hle_sum hgt
        have hwx : Bx.hi - Bx.lo ≤ RatQ.invNat (2 * (k + 1)) := by
          unfold Bx arccosHalfBoxAt; exact arccosBoxApprox_width _ _ _ k
        have hwy : By.hi - By.lo ≤ RatQ.invNat (2 * (k + 1)) := by
          unfold By arccosHalfBoxAt; exact arccosBoxApprox_width _ _ _ k
        have hsq := arccosBox_midpoint_gap_sq Bx By hwx hwy ha_pos hgap
        have hq_le : ratClamp 0 1 (y.approx (arccosIdx k)) - ratClamp 0 1 (x.approx (arccosIdx k)) ≤
            RatQ.ofNat 2 * RatQ.invNat (72 * (k + 1) * (k + 1)) := by
          have h1 := RatQ.le_trans
            (RatQ.le_abs_self (ratClamp 0 1 (y.approx (arccosIdx k)) - ratClamp 0 1 (x.approx (arccosIdx k))))
            (abs_ratClamp_sub_le 0 1 (y.approx (arccosIdx k)) (x.approx (arccosIdx k)))
          have h2 := (RegReal.equiv_symm hxy) (arccosIdx k)
          rw [arccosIdx_succ k] at h2
          exact RatQ.le_trans h1 h2
        have hcmp : RatQ.ofNat 2 * RatQ.invNat (72 * (k + 1) * (k + 1)) ≤
            RatQ.invNat (k + 1) * RatQ.invNat (k + 1) / 18 := by
          have hpos1 : 0 < k + 1 := Nat.succ_pos k
          have hpos2 : 0 < 72 * (k + 1) * (k + 1) := by
            have h1 : 0 < (k + 1) * (k + 1) := Nat.mul_pos hpos1 hpos1
            have h72 : 72 * (k + 1) * (k + 1) = 72 * ((k + 1) * (k + 1)) := Nat.mul_assoc 72 _ _
            omega
          rw [RatQ.invNat_eq_one_div _ hpos2, RatQ.invNat_eq_one_div _ hpos1,
              RatQ.div_mul_div _ _ _ _ (RatQ.ofNat_ne_zero (by omega)) (RatQ.ofNat_ne_zero (by omega)),
              RatQ.one_mul, ← RatQ.mul_div_assoc, RatQ.mul_one, ← RatQ.ofNat_mul,
              RatQ.le_div_iff (by decide : (0 : RatQ) < 18), RatQ.div_mul_eq_mul_div,
              RatQ.div_le_iff (RatQ.ofNat_pos hpos2), RatQ.div_mul_eq_mul_div, RatQ.one_mul,
              RatQ.le_div_iff (RatQ.ofNat_pos (Nat.mul_pos hpos1 hpos1))]
          change RatQ.ofNat 2 * RatQ.ofNat 18 * RatQ.ofNat ((k + 1) * (k + 1)) ≤
            RatQ.ofNat (72 * (k + 1) * (k + 1))
          rw [← RatQ.ofNat_mul, ← RatQ.ofNat_mul]
          apply RatQ.ofNat_le_ofNat
          have h72 : 72 * (k + 1) * (k + 1) = 72 * ((k + 1) * (k + 1)) := Nat.mul_assoc 72 _ _
          rw [h72]
          exact Nat.mul_le_mul_right _ (by decide : 2 * 18 ≤ 72)
        exact RatQ.not_le_of_lt (RatQ.lt_of_le_of_lt hcmp hsq) hq_le
      · exact hle
    change RatQ.abs (((arccosHalfBoxAt u k).lo + (arccosHalfBoxAt u k).hi) / 2 -
      ((arccosHalfBoxAt v k).lo + (arccosHalfBoxAt v k).hi) / 2) ≤ RatQ.ofNat 2 * RatQ.invNat (k + 1)
    rw [RatQ.abs_le_iff]
    constructor
    · have h1 := RatQ.neg_le_neg (hside v u (RegReal.equiv_symm h))
      rwa [RatQ.neg_sub] at h1
    · exact hside u v h

/-- Total constructive `arccos` on `[0, 1]` (clamping inputs to `[0, 1]`, mapping into `[0, piHalf]`). -/
def arccosHalfCReal : CReal → CReal :=
  Quot.lift (fun u => CReal.mk (arccosHalfReg u))
    (fun _ _ h => CReal.sound (arccosHalfReg_resp_equiv h))

theorem arccosHalfCReal_nonneg (x : CReal) : (0 : CReal) ≤ arccosHalfCReal x := by
  induction x using Quot.ind with
  | _ u =>
    refine ⟨?_⟩
    change RegReal.le (RegReal.ofRat 0) (arccosHalfReg u)
    intro m
    change (0 : RatQ) ≤ arccosHalfApprox u m + RatQ.ofNat 2 * RatQ.invNat (m + 1)
    have h0 := (arccosHalfApprox_bounds u m).1
    have := RatQ.add_le_add h0
      (RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) (RatQ.invNat_nonneg (Nat.succ_pos m)))
    rwa [RatQ.zero_add] at this

theorem arccosHalfCReal_le_eight_fifths (x : CReal) :
    arccosHalfCReal x ≤ CReal.ofRat ((8 : RatQ) / 5) := by
  induction x using Quot.ind with
  | _ u =>
    refine ⟨?_⟩
    change RegReal.le (arccosHalfReg u) (RegReal.ofRat ((8 : RatQ) / 5))
    intro m
    change arccosHalfApprox u m ≤ (8 : RatQ) / 5 + RatQ.ofNat 2 * RatQ.invNat (m + 1)
    have h1 := (arccosHalfApprox_bounds u m).2
    have h2 := RatQ.add_le_add_left
      (RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) (RatQ.invNat_nonneg (Nat.succ_pos m))) ((8 : RatQ) / 5)
    rw [RatQ.add_zero] at h2
    exact RatQ.le_trans h1 h2

theorem cosCReal_arccosHalfCReal {x : CReal} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    cosCReal (arccosHalfCReal x) = x := by
  induction x using Quot.ind with
  | _ u =>
    change cosCReal (CReal.mk (arccosHalfReg u)) = CReal.mk u
    let θ : CReal := CReal.mk (arccosHalfReg u)
    have hboth : ∀ k : Nat,
        cosCReal θ ≤ CReal.mk u + CReal.ofRat (RatQ.ofNat 19 * RatQ.invNat (k + 1)) ∧
        CReal.mk u ≤ cosCReal θ + CReal.ofRat (RatQ.ofNat 19 * RatQ.invNat (k + 1)) := by
      intro k
      let n := k + 1
      let z := ratClamp 0 1 (u.approx (arccosIdx n))
      let B := arccosHalfBoxAt u n
      let a := (B.lo + B.hi) / 2
      have hinv_le : RatQ.invNat (n + 1) ≤ RatQ.invNat (k + 1) :=
        RatQ.invNat_le_invNat (Nat.succ_pos k) (by omega)
      have hinv_nn : 0 ≤ RatQ.invNat (k + 1) := RatQ.invNat_nonneg (Nat.succ_pos k)
      have hθb := regReal_approx_bounds (arccosHalfReg u) n
      have ha_lo : CReal.ofRat (a - RatQ.invNat (k + 1)) ≤ θ := by
        have h1 : a - RatQ.invNat (k + 1) ≤ a - RatQ.invNat (n + 1) :=
          RatQ.sub_le_sub (RatQ.le_refl a) hinv_le
        exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr h1) hθb.1
      have ha_hi : θ ≤ CReal.ofRat (a + RatQ.invNat (k + 1)) := by
        have h1 : a + RatQ.invNat (n + 1) ≤ a + RatQ.invNat (k + 1) :=
          RatQ.add_le_add_left hinv_le a
        exact CReal.le_trans hθb.2 (CReal.ofRat_le_ofRat.mpr h1)
      have hw : B.hi - B.lo ≤ RatQ.invNat (k + 1) := by
        have h1 : B.hi - B.lo ≤ RatQ.invNat (2 * (n + 1)) := by
          unfold B arccosHalfBoxAt; exact arccosBoxApprox_width _ _ _ n
        exact RatQ.le_trans h1 (RatQ.invNat_le_invNat (Nat.succ_pos k) (by omega))
      have h2pos : (0 : RatQ) < 2 := by decide
      have ha_ge_lo : B.lo ≤ a := by
        dsimp only [a]; rw [RatQ.le_div_iff h2pos]
        have h2 : (2 : RatQ) = 1 + 1 := by decide
        rw [h2, RatQ.mul_add, RatQ.mul_one]; exact RatQ.add_le_add_left B.valid B.lo
      have ha_le_hi : a ≤ B.hi := by
        dsimp only [a]; rw [RatQ.div_le_iff h2pos]
        have h2 : (2 : RatQ) = 1 + 1 := by decide
        rw [h2, RatQ.mul_add, RatQ.mul_one]; exact RatQ.add_le_add_right B.valid B.hi
      have h2inv : RatQ.invNat (k + 1) + RatQ.invNat (k + 1) = RatQ.ofNat 2 * RatQ.invNat (k + 1) := by
        have h2 : RatQ.ofNat 2 = 1 + 1 := by decide
        rw [h2, RatQ.add_mul, RatQ.one_mul]
      have hθ_hi_lo : CReal.ofRat (B.hi - RatQ.ofNat 2 * RatQ.invNat (k + 1)) ≤ θ := by
        have h1 : B.hi ≤ a + RatQ.invNat (k + 1) := by
          have hadd := RatQ.add_le_add_right ha_ge_lo (B.hi - B.lo)
          rw [RatQ.add_comm B.lo (B.hi - B.lo), RatQ.sub_add_cancel] at hadd
          exact RatQ.le_trans hadd (RatQ.add_le_add_left hw a)
        have h2 := RatQ.sub_le_sub h1 (RatQ.le_refl (RatQ.ofNat 2 * RatQ.invNat (k + 1)))
        have h5 : a + RatQ.invNat (k + 1) - RatQ.ofNat 2 * RatQ.invNat (k + 1) =
            a - RatQ.invNat (k + 1) := by
          rw [← h2inv, RatQ.sub_eq_add_neg (a + RatQ.invNat (k + 1)), RatQ.neg_add,
              RatQ.add_assoc a, ← RatQ.add_assoc (RatQ.invNat (k + 1)),
              RatQ.add_neg_cancel, RatQ.zero_add, ← RatQ.sub_eq_add_neg]
        rw [h5] at h2
        exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr h2) ha_lo
      have hθ_hi_hi : θ ≤ CReal.ofRat (B.hi + RatQ.ofNat 2 * RatQ.invNat (k + 1)) := by
        have h1 : a + RatQ.invNat (k + 1) ≤ B.hi + RatQ.ofNat 2 * RatQ.invNat (k + 1) := by
          rw [← h2inv]
          have hstep := RatQ.add_le_add_left hinv_nn (RatQ.invNat (k + 1))
          rw [RatQ.add_zero] at hstep
          exact RatQ.add_le_add ha_le_hi hstep
        exact CReal.le_trans ha_hi (CReal.ofRat_le_ofRat.mpr h1)
      have hθ_lo_lo : CReal.ofRat (B.lo - RatQ.ofNat 2 * RatQ.invNat (k + 1)) ≤ θ := by
        have h1 : B.lo - RatQ.ofNat 2 * RatQ.invNat (k + 1) ≤ a - RatQ.invNat (k + 1) := by
          rw [← h2inv]
          have hstep := RatQ.add_le_add_left hinv_nn (RatQ.invNat (k + 1))
          rw [RatQ.add_zero] at hstep
          exact RatQ.sub_le_sub ha_ge_lo hstep
        exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr h1) ha_lo
      have hθ_lo_hi : θ ≤ CReal.ofRat (B.lo + RatQ.ofNat 2 * RatQ.invNat (k + 1)) := by
        have h1 : a ≤ B.lo + RatQ.invNat (k + 1) := by
          have hadd := RatQ.add_le_add_left hw B.lo
          rw [RatQ.add_comm B.lo (B.hi - B.lo), RatQ.sub_add_cancel] at hadd
          exact RatQ.le_trans ha_le_hi hadd
        have h2 := RatQ.add_le_add_right h1 (RatQ.invNat (k + 1))
        rw [RatQ.add_assoc, h2inv] at h2
        exact CReal.le_trans ha_hi (CReal.ofRat_le_ofRat.mpr h2)
      have h2inv_nn : 0 ≤ RatQ.ofNat 2 * RatQ.invNat (k + 1) :=
        RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) hinv_nn
      have h92 : RatQ.ofNat 9 * (RatQ.ofNat 2 * RatQ.invNat (k + 1)) =
          RatQ.ofNat 18 * RatQ.invNat (k + 1) := by
        rw [← RatQ.mul_assoc]; apply congrArg (fun w => w * RatQ.invNat (k + 1)); decide
      have hlip_hi := (cosCReal_lipschitz_symm h2inv_nn hθ_hi_lo hθ_hi_hi).2
      have hlip_lo := (cosCReal_lipschitz_symm h2inv_nn hθ_lo_lo hθ_lo_hi).1
      rw [h92] at hlip_hi hlip_lo
      have huz := clamp_approx_creal_bounds u (by decide : (0 : RatQ) ≤ 1) hx0 hx1 (arccosIdx n)
      have h2invK_le : RatQ.ofNat 2 * RatQ.invNat (arccosIdx n + 1) ≤ RatQ.invNat (k + 1) := by
        rw [arccosIdx_succ n]
        have hpos1 : 0 < k + 1 := Nat.succ_pos k
        have hpos2 : 0 < 72 * (n + 1) * (n + 1) := by
          have h1 : 0 < (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
          have h72 : 72 * (n + 1) * (n + 1) = 72 * ((n + 1) * (n + 1)) := Nat.mul_assoc 72 _ _
          omega
        rw [RatQ.invNat_eq_one_div _ hpos2, RatQ.invNat_eq_one_div _ hpos1,
            ← RatQ.mul_div_assoc, RatQ.mul_one,
            RatQ.div_le_iff (RatQ.ofNat_pos hpos2), RatQ.div_mul_eq_mul_div, RatQ.one_mul,
            RatQ.le_div_iff (RatQ.ofNat_pos hpos1), ← RatQ.ofNat_mul]
        apply RatQ.ofNat_le_ofNat
        have h1 : k + 1 ≤ (n + 1) * (n + 1) := by
          have : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
          omega
        have h72 : 72 * (n + 1) * (n + 1) = 72 * ((n + 1) * (n + 1)) := Nat.mul_assoc 72 _ _
        omega
      have hz_le_u : CReal.ofRat z ≤ CReal.mk u + CReal.ofRat (RatQ.invNat (k + 1)) := by
        have h1 := creal_add_le_add huz.1 (CReal.le_refl (CReal.ofRat (RatQ.ofNat 2 * RatQ.invNat (arccosIdx n + 1))))
        rw [← CReal.ofRat_add, RatQ.sub_add_cancel] at h1
        exact CReal.le_trans h1 (creal_add_le_add (CReal.le_refl _) (CReal.ofRat_le_ofRat.mpr h2invK_le))
      have hu_le_z : CReal.mk u ≤ CReal.ofRat z + CReal.ofRat (RatQ.invNat (k + 1)) := by
        have h1 := CReal.le_trans huz.2 (CReal.ofRat_le_ofRat.mpr (RatQ.add_le_add_left h2invK_le z))
        rwa [CReal.ofRat_add] at h1
      have h19 : RatQ.invNat (k + 1) + RatQ.ofNat 18 * RatQ.invNat (k + 1) =
          RatQ.ofNat 19 * RatQ.invNat (k + 1) := by
        calc RatQ.invNat (k + 1) + RatQ.ofNat 18 * RatQ.invNat (k + 1)
            = 1 * RatQ.invNat (k + 1) + RatQ.ofNat 18 * RatQ.invNat (k + 1) := by rw [RatQ.one_mul]
          _ = (1 + RatQ.ofNat 18) * RatQ.invNat (k + 1) := (RatQ.add_mul _ _ _).symm
          _ = RatQ.ofNat 19 * RatQ.invNat (k + 1) := by
                apply congrArg (fun w => w * RatQ.invNat (k + 1)); decide
      constructor
      · have h1 := creal_add_le_add hlip_hi (CReal.le_refl (cosQ B.hi))
        rw [CReal.sub_add_cancel, CReal.add_comm] at h1
        have h2 : cosCReal θ ≤ CReal.ofRat z + CReal.ofRat (RatQ.ofNat 18 * RatQ.invNat (k + 1)) :=
          CReal.le_trans h1 (creal_add_le_add B.cos_hi (CReal.le_refl _))
        have h3 := CReal.le_trans h2 (creal_add_le_add hz_le_u (CReal.le_refl _))
        rwa [CReal.add_assoc, ← CReal.ofRat_add, h19] at h3
      · have h1 := creal_add_le_add hlip_lo (CReal.le_refl (cosCReal θ))
        rw [CReal.sub_add_cancel, CReal.add_comm] at h1
        have h2 : CReal.ofRat z ≤ cosCReal θ + CReal.ofRat (RatQ.ofNat 18 * RatQ.invNat (k + 1)) :=
          CReal.le_trans B.cos_lo h1
        have h3 := CReal.le_trans hu_le_z (creal_add_le_add h2 (CReal.le_refl _))
        rw [CReal.add_assoc, ← CReal.ofRat_add, RatQ.add_comm (RatQ.ofNat 18 * RatQ.invNat (k + 1)), h19] at h3
        exact h3
    exact CReal.le_antisymm
      (creal_le_of_forall_add_invNat (RatQ.ofNat_nonneg 19) (fun k => (hboth k).1))
      (creal_le_of_forall_add_invNat (RatQ.ofNat_nonneg 19) (fun k => (hboth k).2))

theorem arccosHalfCReal_le_piHalf {x : CReal} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    arccosHalfCReal x ≤ piHalf := by
  apply le_of_cosCReal_ge_on_0_2 (arccosHalfCReal_nonneg x)
    (CReal.le_trans (arccosHalfCReal_le_eight_fifths x) (CReal.ofRat_le_ofRat.mpr (by decide)))
    piHalf_nonneg piHalf_le_two
  rw [cosCReal_piHalf, cosCReal_arccosHalfCReal hx0 hx1]
  exact hx0

/-- Universal constructive `arccos` on all of `[-1, 1]` via half-angle reduction:
    `arccosCReal x = 2 * arccosHalfCReal (√((1 + x) / 2))`. -/
def arccosCReal (x : CReal) : CReal :=
  2 * arccosHalfCReal (sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 2) * (1 + x)))

theorem arccosCReal_nonneg (x : CReal) : (0 : CReal) ≤ arccosCReal x := by
  unfold arccosCReal
  have h02 : (0 : CReal) ≤ 2 := by
    change CReal.ofRat 0 ≤ CReal.ofRat 2; exact CReal.ofRat_le_ofRat.mpr (by decide)
  have hnn := arccosHalfCReal_nonneg (sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 2) * (1 + x)))
  have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h02 (CReal.le_refl 0) hnn
  rwa [CReal.zero_mul] at h

private theorem half_one_add_bounds {x : CReal} (hlo : CReal.ofRat (-1) ≤ x) (hhi : x ≤ 1) :
    (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 2) * (1 + x) ∧
    CReal.ofRat ((1 : RatQ) / 2) * (1 + x) ≤ 1 := by
  have hhalf_nn : (0 : CReal) ≤ CReal.ofRat ((1 : RatQ) / 2) := by
    change CReal.ofRat 0 ≤ CReal.ofRat ((1 : RatQ) / 2); exact CReal.ofRat_le_ofRat.mpr (by decide)
  have h1x_nn : (0 : CReal) ≤ 1 + x := by
    have h := creal_add_le_add (CReal.le_refl (1 : CReal)) hlo
    have hz : (1 : CReal) + CReal.ofRat (-1) = 0 := by
      change CReal.ofRat 1 + CReal.ofRat (-1) = CReal.ofRat 0
      rw [← CReal.ofRat_add, RatQ.add_neg_cancel]
    rwa [hz] at h
  have h1x_le2 : 1 + x ≤ 2 := by
    have h := creal_add_le_add (CReal.le_refl (1 : CReal)) hhi
    have h2 : (1 : CReal) + 1 = 2 := by
      change CReal.ofRat 1 + CReal.ofRat 1 = CReal.ofRat 2
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rwa [h2] at h
  constructor
  · have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hhalf_nn (CReal.le_refl 0) h1x_nn
    rwa [CReal.zero_mul] at this
  · have h := creal_mul_le_mul_of_nonneg hhalf_nn (CReal.le_refl _) h1x_nn h1x_le2
    have h1 : CReal.ofRat ((1 : RatQ) / 2) * 2 = 1 := by
      change CReal.ofRat ((1 : RatQ) / 2) * CReal.ofRat 2 = CReal.ofRat 1
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rwa [h1] at h

theorem arccosCReal_le_pi {x : CReal} (hlo : CReal.ofRat (-1) ≤ x) (hhi : x ≤ 1) :
    arccosCReal x ≤ piCReal := by
  unfold arccosCReal
  have hb := half_one_add_bounds hlo hhi
  have hs_le1 : sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 2) * (1 + x)) ≤ 1 := by
    have hm := sqrtOfCReal_mono hb.1 hb.2
    rwa [sqrtOfCReal_one] at hm
  have hphi := arccosHalfCReal_le_piHalf (sqrtOfCReal_nonneg _) hs_le1
  have h2 : (2 : CReal) * arccosHalfCReal (sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 2) * (1 + x))) =
      arccosHalfCReal (sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 2) * (1 + x))) +
      arccosHalfCReal (sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 2) * (1 + x))) := by
    have h11 : (2 : CReal) = 1 + 1 := by
      change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rw [h11, CReal.add_mul, CReal.one_mul]
  rw [h2]; unfold piCReal
  exact creal_add_le_add hphi hphi

theorem cosCReal_arccosCReal {x : CReal} (hlo : CReal.ofRat (-1) ≤ x) (hhi : x ≤ 1) :
    cosCReal (arccosCReal x) = x := by
  unfold arccosCReal
  have hb := half_one_add_bounds hlo hhi
  let s := sqrtOfCReal (CReal.ofRat ((1 : RatQ) / 2) * (1 + x))
  have hs_le1 : s ≤ 1 := by
    have hm := sqrtOfCReal_mono hb.1 hb.2
    rwa [sqrtOfCReal_one] at hm
  let φ := arccosHalfCReal s
  have h2phi : (2 : CReal) * φ = φ + φ := by
    have h11 : (2 : CReal) = 1 + 1 := by
      change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rw [h11, CReal.add_mul, CReal.one_mul]
  change cosCReal (2 * φ) = x
  rw [h2phi, cosCReal_double φ, cosCReal_arccosHalfCReal (sqrtOfCReal_nonneg _) hs_le1,
      CReal.mul_assoc 2 s s, sqrtOfCReal_sq hb.1, ← CReal.mul_assoc]
  have h2half : (2 : CReal) * CReal.ofRat ((1 : RatQ) / 2) = 1 := by
    change CReal.ofRat 2 * CReal.ofRat ((1 : RatQ) / 2) = CReal.ofRat 1
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  rw [h2half, CReal.one_mul, CReal.add_comm 1 x, CReal.add_sub_cancel]

theorem cosCReal_bounds (θ : CReal) : CReal.ofRat (-1) ≤ cosCReal θ ∧ cosCReal θ ≤ 1 := by
  induction θ using Quot.ind with
  | _ u =>
    have hpyth : RegReal.equiv
        (RegReal.add (RegReal.mul (cosRegC u) (cosRegC u))
                     (RegReal.mul (sinRegC u) (sinRegC u))) (RegReal.ofRat 1) :=
      (CReal.mk_eq_mk_iff _ _).mp (cosCReal_sq_add_sinCReal_sq (CReal.mk u))
    have habs := regReal_abs_le_one_of_sq_add_sq_eq_one hpyth
    have h1le2 : ∀ n : Nat, RatQ.invNat (n + 1) ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1) := by
      intro n
      have := RatQ.mul_le_mul_of_nonneg_right (by decide : (1 : RatQ) ≤ RatQ.ofNat 2)
        (RatQ.invNat_nonneg (Nat.succ_pos n))
      rwa [RatQ.one_mul] at this
    constructor
    · refine ⟨?_⟩
      change RegReal.le (RegReal.ofRat (-1)) (cosRegC u)
      intro n
      have hlo := (RatQ.abs_le_iff.mp (habs n)).1
      rw [RatQ.neg_add] at hlo
      have h1 := RatQ.add_le_add_right hlo (RatQ.invNat (n + 1))
      rw [RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero] at h1
      exact RatQ.le_trans h1 (RatQ.add_le_add_left (h1le2 n) _)
    · refine ⟨?_⟩
      change RegReal.le (cosRegC u) (RegReal.ofRat 1)
      intro n
      have hhi := (RatQ.abs_le_iff.mp (habs n)).2
      exact RatQ.le_trans hhi (RatQ.add_le_add_left (h1le2 n) 1)

theorem arccosCReal_cosCReal {θ : CReal} (h0 : 0 ≤ θ) (hpi : θ ≤ piCReal) :
    arccosCReal (cosCReal θ) = θ := by
  have hb := cosCReal_bounds θ
  apply cosCReal_inj_on_0_pi (arccosCReal_nonneg _) (arccosCReal_le_pi hb.1 hb.2) h0 hpi
  exact cosCReal_arccosCReal hb.1 hb.2

theorem arccosCReal_one : arccosCReal 1 = 0 := by
  have h := arccosCReal_cosCReal (CReal.le_refl 0) piCReal_nonneg
  rwa [cosCReal_zero] at h

theorem arccosCReal_neg_one : arccosCReal (CReal.ofRat (-1)) = piCReal := by
  have h := arccosCReal_cosCReal piCReal_nonneg (CReal.le_refl piCReal)
  rwa [cosCReal_pi] at h

theorem arccosCReal_zero : arccosCReal 0 = piHalf := by
  have hpi_ge : piHalf ≤ piCReal := by
    unfold piCReal
    have := creal_add_le_add (CReal.le_refl piHalf) piHalf_nonneg
    rwa [CReal.add_zero] at this
  have h := arccosCReal_cosCReal piHalf_nonneg hpi_ge
  rwa [cosCReal_piHalf] at h

/-! ### Part 4: Universal Rational `arccosRat`, `arccosRatClosed`, `arccosSqRat`, and Niven Theorems -/

def arccosRat (p : Int) (q : Nat) (_hq : 0 < q) (_hlo : -(q : Int) < p) (_hhi : p < (q : Int)) : CReal :=
  arccosCReal (CReal.ofRat (RatQ.ofInt p / RatQ.ofNat q))

def arccosRatClosed (p : Int) (q : Nat) (_hq : 0 < q) (_hlo : -(q : Int) ≤ p) (_hhi : p ≤ (q : Int)) : CReal :=
  arccosCReal (CReal.ofRat (RatQ.ofInt p / RatQ.ofNat q))

private theorem rat_div_bounds {p : Int} {q : Nat} (hq : 0 < q)
    (hlo : -(q : Int) ≤ p) (hhi : p ≤ (q : Int)) :
    (-1 : RatQ) ≤ RatQ.ofInt p / RatQ.ofNat q ∧ RatQ.ofInt p / RatQ.ofNat q ≤ 1 := by
  have hqpos : (0 : RatQ) < RatQ.ofNat q := RatQ.ofNat_pos hq
  have hqle_ofInt : ∀ a b : Int, a ≤ b → RatQ.ofInt a ≤ RatQ.ofInt b := by
    intro a b hab
    change PreRat.le (PreRat.ofInt a) (PreRat.ofInt b)
    unfold PreRat.le PreRat.ofInt
    dsimp only; omega
  constructor
  · rw [RatQ.le_div_iff hqpos, RatQ.neg_mul, RatQ.one_mul, RatQ.ofNat_eq_ofInt, ← RatQ.ofInt_neg]
    exact hqle_ofInt (-(q : Int)) p hlo
  · rw [RatQ.div_le_iff hqpos, RatQ.one_mul, RatQ.ofNat_eq_ofInt]
    exact hqle_ofInt p (q : Int) hhi

theorem arccosRatClosed_bounds (p : Int) (q : Nat) (hq : 0 < q)
    (hlo : -(q : Int) ≤ p) (hhi : p ≤ (q : Int)) :
    (0 : CReal) ≤ arccosRatClosed p q hq hlo hhi ∧
    arccosRatClosed p q hq hlo hhi ≤ piCReal ∧
    cosCReal (arccosRatClosed p q hq hlo hhi) = CReal.ofRat (RatQ.ofInt p / RatQ.ofNat q) := by
  have hb := rat_div_bounds hq hlo hhi
  unfold arccosRatClosed
  exact ⟨arccosCReal_nonneg _,
    arccosCReal_le_pi (CReal.ofRat_le_ofRat.mpr hb.1) (CReal.ofRat_le_ofRat.mpr hb.2),
    cosCReal_arccosCReal (CReal.ofRat_le_ofRat.mpr hb.1) (CReal.ofRat_le_ofRat.mpr hb.2)⟩

theorem arccosRat_bounds (p : Int) (q : Nat) (hq : 0 < q)
    (hlo : -(q : Int) < p) (hhi : p < (q : Int)) :
    (0 : CReal) ≤ arccosRat p q hq hlo hhi ∧
    arccosRat p q hq hlo hhi ≤ piCReal ∧
    cosCReal (arccosRat p q hq hlo hhi) = CReal.ofRat (RatQ.ofInt p / RatQ.ofNat q) :=
  arccosRatClosed_bounds p q hq (by omega) (by omega)

def arccosSqRat (p : Int) (q : Nat) (_hq : 0 < q) (_hlo : 0 ≤ p) (_hhi : p ≤ 4 * (q : Int)) : CReal :=
  arccosHalfCReal (sqrtOfCReal (CReal.ofRat (RatQ.ofInt p / RatQ.ofNat (4 * q))))

theorem arccosSqRat_bounds (p : Int) (q : Nat) (hq : 0 < q)
    (hlo : 0 ≤ p) (hhi : p ≤ 4 * (q : Int)) :
    (0 : CReal) ≤ arccosSqRat p q hq hlo hhi ∧
    arccosSqRat p q hq hlo hhi ≤ piHalf ∧
    4 * cosCReal (arccosSqRat p q hq hlo hhi) * cosCReal (arccosSqRat p q hq hlo hhi) =
      CReal.ofRat (RatQ.ofInt p / RatQ.ofNat q) := by
  have h4q_pos : 0 < 4 * q := by omega
  have hqle : ∀ a b : Int, a ≤ b → RatQ.ofInt a ≤ RatQ.ofInt b := by
    intro a b hab
    change PreRat.le (PreRat.ofInt a) (PreRat.ofInt b)
    unfold PreRat.le PreRat.ofInt; dsimp only; omega
  have hr0 : (0 : RatQ) ≤ RatQ.ofInt p / RatQ.ofNat (4 * q) :=
    RatQ.div_nonneg (hqle 0 p hlo) (RatQ.ofNat_pos h4q_pos)
  have hr1 : RatQ.ofInt p / RatQ.ofNat (4 * q) ≤ 1 := by
    rw [RatQ.div_le_iff (RatQ.ofNat_pos h4q_pos), RatQ.one_mul, RatQ.ofNat_eq_ofInt]
    have h4 : ((4 * q : Nat) : Int) = 4 * (q : Int) := by omega
    rw [h4]; exact hqle p (4 * (q : Int)) hhi
  have hs0 : (0 : CReal) ≤ sqrtOfCReal (CReal.ofRat (RatQ.ofInt p / RatQ.ofNat (4 * q))) :=
    sqrtOfCReal_nonneg _
  have hs1 : sqrtOfCReal (CReal.ofRat (RatQ.ofInt p / RatQ.ofNat (4 * q))) ≤ 1 := by
    have hm := sqrtOfCReal_mono (CReal.ofRat_le_ofRat.mpr hr0) (CReal.ofRat_le_ofRat.mpr hr1)
    change sqrtOfCReal (CReal.ofRat (RatQ.ofInt p / RatQ.ofNat (4 * q))) ≤ sqrtOfCReal 1 at hm
    rwa [sqrtOfCReal_one] at hm
  unfold arccosSqRat
  refine ⟨arccosHalfCReal_nonneg _, arccosHalfCReal_le_piHalf hs0 hs1, ?_⟩
  rw [cosCReal_arccosHalfCReal hs0 hs1, CReal.mul_assoc 4,
      sqrtOfCReal_sq (CReal.ofRat_le_ofRat.mpr hr0)]
  change CReal.ofRat 4 * CReal.ofRat (RatQ.ofInt p / RatQ.ofNat (4 * q)) =
    CReal.ofRat (RatQ.ofInt p / RatQ.ofNat q)
  rw [← CReal.ofRat_mul]
  apply congrArg CReal.ofRat
  rw [RatQ.ofNat_mul]
  have h4ne : RatQ.ofNat 4 ≠ 0 := by decide
  have hqne : RatQ.ofNat q ≠ 0 := RatQ.ofNat_ne_zero (by omega)
  have hmul : (4 : RatQ) * (RatQ.ofInt p / (RatQ.ofNat 4 * RatQ.ofNat q)) =
      (RatQ.ofNat 4 / RatQ.ofNat 4) * (RatQ.ofInt p / RatQ.ofNat q) := by
    rw [RatQ.div_mul_div _ _ _ _ h4ne hqne]
    change RatQ.ofNat 4 * (RatQ.ofInt p * RatQ.inv (RatQ.ofNat 4 * RatQ.ofNat q)) =
      (RatQ.ofNat 4 * RatQ.ofInt p) * RatQ.inv (RatQ.ofNat 4 * RatQ.ofNat q)
    rw [RatQ.mul_assoc]
  rw [hmul, RatQ.div_self h4ne, RatQ.one_mul]

/-- Constructive predicate: `θ` is a rational multiple of `piCReal`. -/
def IsRealPiRational (θ : CReal) : Prop :=
  ∃ (m : Int) (k : Nat), 0 < k ∧
    CReal.ofRat (RatQ.ofNat k) * θ = CReal.ofRat (RatQ.ofInt m) * piCReal

theorem isRealPiRational_zero : IsRealPiRational 0 :=
  ⟨0, 1, Nat.zero_lt_one, by rw [CReal.mul_zero]; change 0 = 0 * piCReal; rw [CReal.zero_mul]⟩

theorem isRealPiRational_pi : IsRealPiRational piCReal :=
  ⟨1, 1, Nat.zero_lt_one, rfl⟩

theorem isRealPiRational_piHalf : IsRealPiRational piHalf := by
  refine ⟨1, 2, by omega, ?_⟩
  have h2 : CReal.ofRat (RatQ.ofNat 2) = (1 : CReal) + 1 := by
    change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
    rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
  rw [h2, CReal.add_mul, CReal.one_mul]
  change piHalf + piHalf = 1 * piCReal
  rw [CReal.one_mul]; rfl

theorem isRealPiRational_neg {θ : CReal} (h : IsRealPiRational θ) : IsRealPiRational (-θ) := by
  rcases h with ⟨m, k, hk, heq⟩
  refine ⟨-m, k, hk, ?_⟩
  rw [CReal.mul_neg, heq, RatQ.ofInt_neg, CReal.ofRat_neg, CReal.neg_mul]

theorem isRealPiRational_nat_mul (n : Nat) {θ : CReal} (h : IsRealPiRational θ) :
    IsRealPiRational (CReal.ofRat (RatQ.ofNat n) * θ) := by
  rcases h with ⟨m, k, hk, heq⟩
  refine ⟨(n : Int) * m, k, hk, ?_⟩
  rw [CReal.mul_left_comm (CReal.ofRat (RatQ.ofNat k)), heq, ← CReal.mul_assoc,
      ← CReal.ofRat_mul, RatQ.ofNat_eq_ofInt, ← RatQ.ofInt_mul]

theorem isRealPiRational_two_mul_of {θ : CReal} (h : IsRealPiRational θ) :
    IsRealPiRational (2 * θ) :=
  isRealPiRational_nat_mul 2 h

theorem isRealPiRational_add {θ₁ θ₂ : CReal} (h1 : IsRealPiRational θ₁) (h2 : IsRealPiRational θ₂) :
    IsRealPiRational (θ₁ + θ₂) := by
  rcases h1 with ⟨m1, k1, hk1, heq1⟩
  rcases h2 with ⟨m2, k2, hk2, heq2⟩
  refine ⟨(k2 : Int) * m1 + (k1 : Int) * m2, k1 * k2, Nat.mul_pos hk1 hk2, ?_⟩
  rw [CReal.mul_add, RatQ.ofNat_mul, CReal.ofRat_mul]
  have t1 : CReal.ofRat (RatQ.ofNat k1) * CReal.ofRat (RatQ.ofNat k2) * θ₁ =
      CReal.ofRat (RatQ.ofInt ((k2 : Int) * m1)) * piCReal := by
    rw [CReal.mul_comm (CReal.ofRat (RatQ.ofNat k1)), CReal.mul_assoc, heq1, ← CReal.mul_assoc,
        ← CReal.ofRat_mul, RatQ.ofNat_eq_ofInt, ← RatQ.ofInt_mul]
  have t2 : CReal.ofRat (RatQ.ofNat k1) * CReal.ofRat (RatQ.ofNat k2) * θ₂ =
      CReal.ofRat (RatQ.ofInt ((k1 : Int) * m2)) * piCReal := by
    rw [CReal.mul_assoc, heq2, ← CReal.mul_assoc,
        ← CReal.ofRat_mul, RatQ.ofNat_eq_ofInt, ← RatQ.ofInt_mul]
  rw [t1, t2, ← CReal.add_mul, ← CReal.ofRat_add, ← RatQ.ofInt_add]

theorem isRealPiRational_sub {θ₁ θ₂ : CReal} (h1 : IsRealPiRational θ₁) (h2 : IsRealPiRational θ₂) :
    IsRealPiRational (θ₁ - θ₂) :=
  isRealPiRational_add h1 (isRealPiRational_neg h2)

/-- Helper: reduce any rational `num / den` (`den > 0`) with `¬ (den ∣ num)` to lowest terms `a / b`
    with `2 ≤ b` and `gcd |a| b = 1`. -/
private theorem reduce_non_int_rat (num : Int) (den : Nat) (hden : 0 < den)
    (hndvd : ¬ ((den : Int) ∣ num)) :
    ∃ (a : Int) (b : Nat), 2 ≤ b ∧ Nat.gcd a.natAbs b = 1 ∧
      RatQ.ofInt num / RatQ.ofNat den = RatQ.ofInt a / RatQ.ofNat b := by
  let g := Nat.gcd num.natAbs den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right num.natAbs hden
  have hg_dvd_den : g ∣ den := Nat.gcd_dvd_right num.natAbs den
  have hg_dvd_num_nat : g ∣ num.natAbs := Nat.gcd_dvd_left num.natAbs den
  have hg_dvd_num : (g : Int) ∣ num := Int.ofNat_dvd_left.mpr hg_dvd_num_nat
  rcases hg_dvd_num with ⟨a, ha⟩
  rcases hg_dvd_den with ⟨b, hb⟩
  have hb_pos : 0 < b := by
    rcases Nat.eq_zero_or_pos b with rfl | hbp
    · rw [Nat.mul_zero] at hb; omega
    · exact hbp
  have hb_ge2 : 2 ≤ b := by
    rcases Nat.lt_or_ge b 2 with hlt | hge
    · have hb1 : b = 1 := by omega
      rw [hb1, Nat.mul_one] at hb
      rw [← hb] at ha
      exact False.elim (hndvd ⟨a, ha⟩)
    · exact hge
  have hcop : Nat.gcd a.natAbs b = 1 := by
    have ha_nat : num.natAbs = g * a.natAbs := by
      rw [ha, Int.natAbs_mul, Int.natAbs_natCast]
    have hg_eq : g = g * Nat.gcd a.natAbs b := by
      calc g = Nat.gcd num.natAbs den := rfl
        _ = Nat.gcd (g * a.natAbs) (g * b) := by rw [ha_nat, hb]
        _ = g * Nat.gcd a.natAbs b := Nat.gcd_mul_left g a.natAbs b
    have hmul : g * Nat.gcd a.natAbs b = g * 1 := by rw [Nat.mul_one]; exact hg_eq.symm
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  refine ⟨a, b, hb_ge2, hcop, ?_⟩
  rw [ha, hb, RatQ.ofInt_mul, RatQ.ofNat_mul, RatQ.ofNat_eq_ofInt g]
  have hg_ne : RatQ.ofInt (g : Int) ≠ 0 := RatQ.ofInt_ne_zero (by omega)
  have hb_ne : RatQ.ofNat b ≠ 0 := RatQ.ofNat_ne_zero (by omega)
  rw [← RatQ.div_mul_div _ _ _ _ hg_ne hb_ne, RatQ.div_self hg_ne, RatQ.one_mul]

/-- **Universal Rational Niven Theorem**: for ANY `θ : CReal` whose cosine is a rational `p / q`
    with `q > 0`, `-q < p < q`, and `p / q ∉ {0, 1/2, -1/2}`, `θ` is unconditionally
    irrational over `piCReal`. -/
theorem cos_rat_irrational_over_pi (θ : CReal) (p : Int) (q : Nat)
    (hq : 0 < q) (hlo : -(q : Int) < p) (hhi : p < (q : Int))
    (hp0 : p ≠ 0) (hp_half : 2 * p ≠ (q : Int)) (hp_neg_half : 2 * p ≠ -(q : Int))
    (hcos : cosCReal θ = CReal.ofRat (RatQ.ofInt p / RatQ.ofNat q)) :
    ¬ IsRealPiRational θ := by
  have hndvd : ¬ ((q : Int) ∣ (2 * p)) := by
    rintro ⟨k, hk⟩
    have hk_lt : k < 2 := by
      by_cases h : k < 2
      · exact h
      · have h1 : (q : Int) * 2 ≤ (q : Int) * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    have hk_gt : -2 < k := by
      by_cases h : -2 < k
      · exact h
      · have h1 : (q : Int) * k ≤ (q : Int) * (-2) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hp_neg_half (by omega)
    · exact hp0 (by omega)
    · exact hp_half (by omega)
  obtain ⟨a, b, hb, hcop, hred⟩ := reduce_non_int_rat (2 * p) q hq hndvd
  have h2cos : 2 * cosCReal θ = CReal.ofRat (RatQ.ofInt a / RatQ.ofNat b) := by
    rw [hcos]
    change CReal.ofRat (RatQ.ofInt 2) * CReal.ofRat (RatQ.ofInt p / RatQ.ofNat q) = _
    rw [← CReal.ofRat_mul, ← RatQ.mul_div_assoc, ← RatQ.ofInt_mul, hred]
  rintro ⟨m, k, hk, hrat⟩
  exact niven_irrational_over_pi θ a b hb hcop h2cos m k hk hrat

theorem cos_rat_irrational_over_pi_unfolded (θ : CReal) (p : Int) (q : Nat)
    (hq : 0 < q) (hlo : -(q : Int) < p) (hhi : p < (q : Int))
    (hp0 : p ≠ 0) (hp_half : 2 * p ≠ (q : Int)) (hp_neg_half : 2 * p ≠ -(q : Int))
    (hcos : cosCReal θ = CReal.ofRat (RatQ.ofInt p / RatQ.ofNat q)) :
    ∀ (m : Int) (k : Nat), 0 < k →
      CReal.ofRat (RatQ.ofNat k) * θ ≠ CReal.ofRat (RatQ.ofInt m) * piCReal := by
  intro m k hk hrat
  exact cos_rat_irrational_over_pi θ p q hq hlo hhi hp0 hp_half hp_neg_half hcos ⟨m, k, hk, hrat⟩

/-- Instantiation for `arccosRat`: for EVERY rational `p / q ∈ (-1, 1) \ {0, 1/2, -1/2}`,
    `arccosRat p q ...` is unconditionally irrational over `piCReal`. -/
theorem arccosRat_irrational_over_pi (p : Int) (q : Nat)
    (hq : 0 < q) (hlo : -(q : Int) < p) (hhi : p < (q : Int))
    (hp0 : p ≠ 0) (hp_half : 2 * p ≠ (q : Int)) (hp_neg_half : 2 * p ≠ -(q : Int)) :
    ∀ (m : Int) (k : Nat), 0 < k →
      CReal.ofRat (RatQ.ofNat k) * arccosRat p q hq hlo hhi ≠
        CReal.ofRat (RatQ.ofInt m) * piCReal :=
  cos_rat_irrational_over_pi_unfolded (arccosRat p q hq hlo hhi) p q hq hlo hhi
    hp0 hp_half hp_neg_half (arccosRat_bounds p q hq hlo hhi).2.2

/-- **Universal Rational Squared-Cosine Niven Theorem**: for ANY `θ : CReal` with
    `4 * cosCReal θ * cosCReal θ = p / q` (`q > 0`, `p / q ∉ {0, 1, 2, 3, 4}`),
    `θ` is unconditionally irrational over `piCReal`. -/
theorem cos_sq_rat_irrational_over_pi (θ : CReal) (p : Int) (q : Nat)
    (hq : 0 < q) (hp0 : p ≠ 0) (hp1 : p ≠ (q : Int)) (hp2 : p ≠ 2 * (q : Int))
    (hp3 : p ≠ 3 * (q : Int)) (hp4 : p ≠ 4 * (q : Int))
    (hcos : 4 * cosCReal θ * cosCReal θ = CReal.ofRat (RatQ.ofInt p / RatQ.ofNat q)) :
    ¬ IsRealPiRational θ := by
  have hb := cosCReal_bounds (2 * θ)
  have h2cos_2θ : 2 * cosCReal (2 * θ) = CReal.ofRat (RatQ.ofInt (p - 2 * (q : Int)) / RatQ.ofNat q) := by
    have h2t : 2 * θ = θ + θ := by
      have h2 : (2 : CReal) = 1 + 1 := by
        change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
        rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
      rw [h2, CReal.add_mul, CReal.one_mul]
    rw [h2t, cosCReal_double θ, CReal.mul_sub, CReal.mul_one, ← CReal.mul_assoc 2, ← CReal.mul_assoc 2]
    have h4 : (2 : CReal) * 2 = 4 := by
      change CReal.ofRat 2 * CReal.ofRat 2 = CReal.ofRat 4
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rw [h4, hcos]
    change CReal.ofRat (RatQ.ofInt p / RatQ.ofNat q) - CReal.ofRat (RatQ.ofInt 2) = _
    rw [← CReal.ofRat_sub]
    apply congrArg CReal.ofRat
    have hqne : RatQ.ofNat q ≠ 0 := RatQ.ofNat_ne_zero (by omega)
    rw [← RatQ.mul_div_cancel (RatQ.ofInt 2) hqne, RatQ.div_sub_div_same,
        RatQ.ofNat_eq_ofInt, ← RatQ.ofInt_mul, ← RatQ.ofInt_sub]
  -- Bound -2q <= p - 2q <= 2q from -1 <= cosCReal (2*θ) <= 1
  have hqpos : (0 : RatQ) < RatQ.ofNat q := RatQ.ofNat_pos hq
  have h02 : (0 : CReal) ≤ 2 := by
    change CReal.ofRat 0 ≤ CReal.ofRat 2; exact CReal.ofRat_le_ofRat.mpr (by decide)
  have hloC : CReal.ofRat (-2) ≤ CReal.ofRat (RatQ.ofInt (p - 2 * (q : Int)) / RatQ.ofNat q) := by
    rw [← h2cos_2θ]
    have hnn : (0 : CReal) ≤ cosCReal (2 * θ) - CReal.ofRat (-1) := creal_sub_nonneg_iff.mpr hb.1
    have hmul := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h02 (CReal.le_refl 0) hnn
    rw [CReal.zero_mul, CReal.mul_sub] at hmul
    have h2n1 : (2 : CReal) * CReal.ofRat (-1) = CReal.ofRat (-2) := by
      change CReal.ofRat 2 * CReal.ofRat (-1) = CReal.ofRat (-2)
      rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rw [h2n1] at hmul
    exact creal_sub_nonneg_iff.mp hmul
  have hhiC : CReal.ofRat (RatQ.ofInt (p - 2 * (q : Int)) / RatQ.ofNat q) ≤ CReal.ofRat 2 := by
    rw [← h2cos_2θ]
    have hnn : (0 : CReal) ≤ 1 - cosCReal (2 * θ) := creal_sub_nonneg_iff.mpr hb.2
    have hmul := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h02 (CReal.le_refl 0) hnn
    rw [CReal.zero_mul, CReal.mul_sub, CReal.mul_one] at hmul
    exact creal_sub_nonneg_iff.mp hmul
  have hloR : (-2 : RatQ) ≤ RatQ.ofInt (p - 2 * (q : Int)) / RatQ.ofNat q := CReal.ofRat_le_ofRat.mp hloC
  have hhiR : RatQ.ofInt (p - 2 * (q : Int)) / RatQ.ofNat q ≤ 2 := CReal.ofRat_le_ofRat.mp hhiC
  rw [RatQ.le_div_iff hqpos, RatQ.ofNat_eq_ofInt] at hloR
  rw [RatQ.div_le_iff hqpos, RatQ.ofNat_eq_ofInt] at hhiR
  have hloI : -2 * (q : Int) ≤ p - 2 * (q : Int) := by
    have h1 : RatQ.ofInt (-2 * (q : Int)) ≤ RatQ.ofInt (p - 2 * (q : Int)) := by
      rw [RatQ.ofInt_mul]; exact hloR
    change PreRat.le (PreRat.ofInt (-2 * (q : Int))) (PreRat.ofInt (p - 2 * (q : Int))) at h1
    unfold PreRat.le PreRat.ofInt at h1; dsimp only at h1; omega
  have hhiI : p - 2 * (q : Int) ≤ 2 * (q : Int) := by
    have h1 : RatQ.ofInt (p - 2 * (q : Int)) ≤ RatQ.ofInt (2 * (q : Int)) := by
      rw [RatQ.ofInt_mul]; exact hhiR
    change PreRat.le (PreRat.ofInt (p - 2 * (q : Int))) (PreRat.ofInt (2 * (q : Int))) at h1
    unfold PreRat.le PreRat.ofInt at h1; dsimp only at h1; omega
  have hndvd : ¬ ((q : Int) ∣ (p - 2 * (q : Int))) := by
    rintro ⟨k, hk⟩
    have hk_le : k ≤ 2 := by
      by_cases h : k ≤ 2
      · exact h
      · have h1 : (q : Int) * 3 ≤ (q : Int) * k := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    have hk_ge : -2 ≤ k := by
      by_cases h : -2 ≤ k
      · exact h
      · have h1 : (q : Int) * k ≤ (q : Int) * (-3) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
    have hcases : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact hp0 (by omega)
    · exact hp1 (by omega)
    · exact hp2 (by omega)
    · exact hp3 (by omega)
    · exact hp4 (by omega)
  obtain ⟨a, b, hb2, hcop, hred⟩ := reduce_non_int_rat (p - 2 * (q : Int)) q hq hndvd
  rw [hred] at h2cos_2θ
  intro hrat
  rcases isRealPiRational_two_mul_of hrat with ⟨m, k, hk, heq⟩
  exact niven_irrational_over_pi (2 * θ) a b hb2 hcop h2cos_2θ m k hk heq

theorem arccosSqRat_irrational_over_pi (p : Int) (q : Nat) (hq : 0 < q)
    (hlo : 0 < p) (hhi : p < 4 * (q : Int))
    (hp1 : p ≠ (q : Int)) (hp2 : p ≠ 2 * (q : Int)) (hp3 : p ≠ 3 * (q : Int)) :
    ¬ IsRealPiRational (arccosSqRat p q hq (by omega) (by omega)) :=
  cos_sq_rat_irrational_over_pi _ p q hq (by omega) hp1 hp2 hp3 (by omega)
    (arccosSqRat_bounds p q hq (by omega) (by omega)).2.2

end TrigCReal
