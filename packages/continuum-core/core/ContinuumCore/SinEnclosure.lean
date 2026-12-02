/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The ContinuumCore Authors

ContinuumCore/SinEnclosure.lean
Exact constructive sine and a proved Steklov coupling enclosure.

* `altSum`: a generic alternating sum, with a proved bracket and a Cauchy bound for
  nonnegative non-increasing terms.
* `sinTerm` and `sinPartial`: the Maclaurin series of sine, computed exactly in RatQ.
  `sinReg` is sine as a Bishop-regular constructive real (`RegReal`).
* `sinPartial_bracket`: every truncation of order at least 2 lies in
  [x - x^3/6, x - x^3/6 + x^5/120] whenever 0 <= x and x^2 <= 1.
* `steklovCouplingAt_mem`: for every rational pi-candidate p in the certified Machin
  interval at level k, and every truncation order n >= 2, the coupling
  2 / (N^2 * S_n(p*d/N)^2) lies inside `steklovCouplingInterval d N k`.
  This proves the hypotheses of `steklov_defect_ratio_sandwich`; they are no longer
  assumed.

Axioms used: propext and Quot.sound only.
-/

import ContinuumCore.ConstructiveReal

namespace ContinuumCore.ConstructiveReal

open ContinuumCore

/-! ### Small RatQ algebra helpers -/

private theorem sub_sub_sub_cancel_left' (a x y : RatQ) : (a - x) - (a - y) = y - x := by
  rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg,
    RatQ.sub_eq_add_neg, RatQ.add_comm a (-x), RatQ.add_assoc, ← RatQ.add_assoc a (-a),
    RatQ.add_neg_cancel, RatQ.zero_add, RatQ.add_comm]

private theorem sub_sub_eq_add' (a b c : RatQ) : a - (b - c) = (a - b) + c := by
  rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.sub_eq_add_neg,
    RatQ.add_assoc]

private theorem one_sub_mul_self' (a : RatQ) : (1 - a) * (1 - a) = (1 - (a + a)) + a * a := by
  rw [RatQ.sub_mul, RatQ.one_mul, RatQ.mul_sub, RatQ.mul_one, sub_sub_eq_add',
    RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
  simp only [RatQ.add_assoc]

private theorem sq_add_eq' (w e : RatQ) : (w + e) * (w + e) = w * w + e * ((w + w) + e) := by
  rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_add, RatQ.mul_add,
    RatQ.mul_comm w e]
  simp only [RatQ.add_assoc]

private theorem le_self_of_le_one' {s m : RatQ} (hs : 0 ≤ s) (hm : 1 ≤ m) : s / m ≤ s := by
  have hm0 : (0 : RatQ) < m := RatQ.lt_of_lt_of_le (by decide) hm
  rw [RatQ.div_le_iff hm0]
  have := RatQ.mul_le_mul_of_nonneg_left hm hs
  rwa [RatQ.mul_one] at this

/-! ### Generic alternating sums -/

/-- `altSum b k = b 0 - b 1 + b 2 - ...` (k terms). -/
def altSum : (Nat → RatQ) → Nat → RatQ
  | _, 0 => 0
  | b, k + 1 => b 0 - altSum (fun i => b (i + 1)) k

/-- Alternating-series bracket: for nonnegative non-increasing terms,
    every partial sum lies in [0, b 0]. -/
theorem altSum_bracket : ∀ (k : Nat) (b : Nat → RatQ),
    (∀ i, 0 ≤ b i) → (∀ i, b (i + 1) ≤ b i) → 0 ≤ altSum b k ∧ altSum b k ≤ b 0
  | 0, b, h0, _ => ⟨RatQ.le_refl 0, h0 0⟩
  | k + 1, b, h0, hdec => by
    have ih := altSum_bracket k (fun i => b (i + 1)) (fun i => h0 (i + 1)) (fun i => hdec (i + 1))
    show 0 ≤ b 0 - altSum (fun i => b (i + 1)) k ∧ b 0 - altSum (fun i => b (i + 1)) k ≤ b 0
    constructor
    · exact RatQ.sub_nonneg_iff.mpr (RatQ.le_trans ih.2 (hdec 0))
    · have := RatQ.sub_le_sub (RatQ.le_refl (b 0)) ih.1
      rwa [RatQ.sub_zero] at this

/-- Alternating-series Cauchy bound: the partial sums after index n move by at most b n. -/
theorem altSum_cauchy : ∀ (n k : Nat) (b : Nat → RatQ),
    (∀ i, 0 ≤ b i) → (∀ i, b (i + 1) ≤ b i) →
    RatQ.abs (altSum b (n + k) - altSum b n) ≤ b n
  | 0, k, b, h0, hdec => by
    rw [Nat.zero_add]
    have hb := altSum_bracket k b h0 hdec
    show RatQ.abs (altSum b k - 0) ≤ b 0
    rw [RatQ.sub_zero, RatQ.abs_of_nonneg hb.1]
    exact hb.2
  | n + 1, k, b, h0, hdec => by
    have ih := altSum_cauchy n k (fun i => b (i + 1)) (fun i => h0 (i + 1)) (fun i => hdec (i + 1))
    rw [Nat.succ_add]
    show RatQ.abs ((b 0 - altSum (fun i => b (i + 1)) (n + k)) -
        (b 0 - altSum (fun i => b (i + 1)) n)) ≤ b (n + 1)
    rw [sub_sub_sub_cancel_left', RatQ.abs_sub_comm]
    exact ih

/-! ### The Maclaurin series of sine, computed exactly in RatQ -/

/-- Maclaurin term x^(2j+1)/(2j+1)!, defined by the exact term ratio
    x^2 / ((2j+2)(2j+3)). -/
def sinTerm (x : RatQ) : Nat → RatQ
  | 0 => x
  | j + 1 => sinTerm x j * (x * x) / RatQ.ofNat ((2 * j + 2) * (2 * j + 3))

/-- Maclaurin partial sum S_n(x) = sum_{j<n} (-1)^j x^(2j+1)/(2j+1)!. -/
def sinPartial (x : RatQ) (n : Nat) : RatQ := altSum (sinTerm x) n

theorem sinTerm_zero (x : RatQ) : sinTerm x 0 = x := rfl

theorem sinTerm_one (x : RatQ) : sinTerm x 1 = x * (x * x) / RatQ.ofNat 6 := rfl

theorem sinTerm_two (x : RatQ) : sinTerm x 2 = sinTerm x 1 * (x * x) / RatQ.ofNat 20 := rfl

private theorem sinDen_ge_one (j : Nat) : 1 ≤ (2 * j + 2) * (2 * j + 3) :=
  Nat.mul_le_mul (by omega : 1 ≤ 2 * j + 2) (by omega : 1 ≤ 2 * j + 3)

theorem sinTerm_nonneg {x : RatQ} (hx0 : 0 ≤ x) : ∀ j, 0 ≤ sinTerm x j
  | 0 => hx0
  | j + 1 => RatQ.div_nonneg (RatQ.mul_nonneg (sinTerm_nonneg hx0 j) (RatQ.sq_nonneg x))
      (RatQ.ofNat_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (sinDen_ge_one j)))

theorem sinTerm_succ_le {x : RatQ} (hx0 : 0 ≤ x) (hx1 : x * x ≤ 1) (j : Nat) :
    sinTerm x (j + 1) ≤ sinTerm x j := by
  have hs := sinTerm_nonneg hx0 j
  have hM : (1 : RatQ) ≤ RatQ.ofNat ((2 * j + 2) * (2 * j + 3)) :=
    RatQ.ofNat_le_ofNat (sinDen_ge_one j)
  have hM0 : (0 : RatQ) < RatQ.ofNat ((2 * j + 2) * (2 * j + 3)) :=
    RatQ.lt_of_lt_of_le (by decide) hM
  have h1 : sinTerm x j * (x * x) ≤ sinTerm x j := by
    have := RatQ.mul_le_mul_of_nonneg_left hx1 hs
    rwa [RatQ.mul_one] at this
  show sinTerm x j * (x * x) / RatQ.ofNat ((2 * j + 2) * (2 * j + 3)) ≤ sinTerm x j
  exact RatQ.le_trans (RatQ.div_le_div_of_nonneg_right h1 hM0) (le_self_of_le_one' hs hM)

/-- Factorial-type decay of the Maclaurin terms: sinTerm x j <= 1/(j+1) for 0 <= x <= 1. -/
theorem sinTerm_le_invNat {x : RatQ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hxx : x * x ≤ 1) :
    ∀ j, sinTerm x j ≤ RatQ.invNat (j + 1)
  | 0 => by
    have h : RatQ.invNat 1 = 1 := by decide
    rw [h]; exact hx1
  | j + 1 => by
    have ih := sinTerm_le_invNat hx0 hx1 hxx j
    have hs := sinTerm_nonneg hx0 j
    have hMn : 1 ≤ (2 * j + 2) * (2 * j + 3) := sinDen_ge_one j
    have hM0 : (0 : RatQ) < RatQ.ofNat ((2 * j + 2) * (2 * j + 3)) :=
      RatQ.ofNat_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hMn)
    have h1 : sinTerm x j * (x * x) ≤ RatQ.invNat (j + 1) := by
      have := RatQ.mul_le_mul_of_nonneg_left hxx hs
      rw [RatQ.mul_one] at this
      exact RatQ.le_trans this ih
    have h2 := RatQ.div_le_div_of_nonneg_right h1 hM0
    have hprod : RatQ.invNat (j + 1) / RatQ.ofNat ((2 * j + 2) * (2 * j + 3)) =
        RatQ.invNat ((2 * j + 2) * (2 * j + 3) * (j + 1)) := by
      have hne1 : RatQ.ofNat (j + 1) ≠ 0 := RatQ.ne_of_gt (RatQ.ofNat_pos (by omega))
      have hne2 : RatQ.ofNat ((2 * j + 2) * (2 * j + 3)) ≠ 0 := RatQ.ne_of_gt hM0
      change RatQ.inv (RatQ.ofNat (j + 1)) * RatQ.inv (RatQ.ofNat ((2 * j + 2) * (2 * j + 3))) =
        RatQ.inv (RatQ.ofNat ((2 * j + 2) * (2 * j + 3) * (j + 1)))
      rw [RatQ.ofNat_mul ((2 * j + 2) * (2 * j + 3)) (j + 1), RatQ.inv_mul_rev hne2 hne1]
    have hle : j + 1 + 1 ≤ (2 * j + 2) * (2 * j + 3) * (j + 1) := by
      have h6 : 2 ≤ (2 * j + 2) * (2 * j + 3) :=
        Nat.le_trans (by omega : 2 ≤ 2 * j + 2) (Nat.le_mul_of_pos_right _ (by omega))
      have := Nat.mul_le_mul_right (j + 1) h6
      omega
    rw [hprod] at h2
    exact RatQ.le_trans h2 (RatQ.invNat_le_invNat (by omega) hle)

/-- Exact Maclaurin bracket: for 0 <= x with x^2 <= 1, every partial sum of order n + 2
    lies in [x - x^3/6, x - x^3/6 + x^5/120]. -/
theorem sinPartial_bracket {x : RatQ} (hx0 : 0 ≤ x) (hx1 : x * x ≤ 1) (n : Nat) :
    x - sinTerm x 1 ≤ sinPartial x (n + 2) ∧
      sinPartial x (n + 2) ≤ x - sinTerm x 1 + sinTerm x 2 := by
  have hb := altSum_bracket n (fun i => sinTerm x (i + 2))
    (fun i => sinTerm_nonneg hx0 (i + 2)) (fun i => sinTerm_succ_le hx0 hx1 (i + 2))
  have hunf : sinPartial x (n + 2) =
      (x - sinTerm x 1) + altSum (fun i => sinTerm x (i + 2)) n := by
    show sinTerm x 0 - (sinTerm x (0 + 1) - altSum (fun i => sinTerm x (i + 1 + 1)) n) = _
    rw [sub_sub_eq_add']
    rfl
  rw [hunf]
  constructor
  · have := RatQ.add_le_add_left hb.1 (x - sinTerm x 1)
    rwa [RatQ.add_zero] at this
  · exact RatQ.add_le_add_left hb.2 (x - sinTerm x 1)

/-- Sine as a Bishop-regular constructive real on 0 <= x <= 1:
    the k-th approximant is the Maclaurin partial sum S_(k+2)(x). -/
def sinReg (x : RatQ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : RegReal where
  approx k := sinPartial x (k + 2)
  regular := by
    have hxx : x * x ≤ 1 := by
      have := RatQ.mul_le_mul_of_nonneg_left hx1 hx0
      rw [RatQ.mul_one] at this
      exact RatQ.le_trans this hx1
    have key : ∀ m k : Nat,
        RatQ.abs (sinPartial x (m + k + 2) - sinPartial x (m + 2)) ≤ RatQ.invNat (m + 1) := by
      intro m k
      have hc := altSum_cauchy (m + 2) k (sinTerm x) (sinTerm_nonneg hx0)
        (sinTerm_succ_le hx0 hxx)
      have he : m + k + 2 = m + 2 + k := by omega
      unfold sinPartial
      rw [he]
      exact RatQ.le_trans hc (RatQ.le_trans (sinTerm_le_invNat hx0 hx1 hxx (m + 2))
        (RatQ.invNat_le_invNat (by omega) (by omega)))
    intro m n
    change RatQ.abs (sinPartial x (m + 2) - sinPartial x (n + 2)) ≤
      RatQ.invNat (m + 1) + RatQ.invNat (n + 1)
    rcases Nat.le_total m n with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [RatQ.abs_sub_comm]
      have := key m k
      have hn := RatQ.add_le_add_right this (RatQ.invNat (m + k + 1))
      have hz := RatQ.add_le_add_left (RatQ.invNat_nonneg (by omega : 0 < m + k + 1))
        (RatQ.invNat (m + 1))
      rw [RatQ.add_zero] at hz
      exact RatQ.le_trans this hz
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have := key n k
      have hz := RatQ.add_le_add_right (RatQ.invNat_nonneg (by omega : 0 < n + k + 1))
        (RatQ.invNat (n + 1))
      rw [RatQ.zero_add] at hz
      exact RatQ.le_trans this hz

/-- Every approximant of the constructive real `sinReg x` obeys the exact Maclaurin bracket. -/
theorem sinReg_approx_bracket {x : RatQ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : Nat) :
    x - sinTerm x 1 ≤ (sinReg x hx0 hx1).approx k ∧
      (sinReg x hx0 hx1).approx k ≤ x - sinTerm x 1 + sinTerm x 2 := by
  have hxx : x * x ≤ 1 := by
    have := RatQ.mul_le_mul_of_nonneg_left hx1 hx0
    rw [RatQ.mul_one] at this
    exact RatQ.le_trans this hx1
  exact sinPartial_bracket hx0 hxx k

/-! ### Proved Steklov coupling enclosure -/

private theorem mul_mul_mul_comm' (a b c d : RatQ) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [RatQ.mul_assoc, RatQ.mul_left_comm b c d, ← RatQ.mul_assoc]

/-- The hypotheses of `steklov_defect_ratio_sandwich` hold for every Maclaurin truncation
    s = S_(n+2)(theta)^2 with t = theta^2, whenever 0 < theta and theta^2 <= 1. -/
theorem sinPartial_sq_sandwich_hyps {θ : RatQ} (hθ : 0 < θ) (hθ1 : θ * θ ≤ 1) (n : Nat) :
    0 < sinPartial θ (n + 2) * sinPartial θ (n + 2) ∧
    (θ * θ) * (1 - (θ * θ) / RatQ.ofNat 3) ≤ sinPartial θ (n + 2) * sinPartial θ (n + 2) ∧
    sinPartial θ (n + 2) * sinPartial θ (n + 2) ≤
      (θ * θ) * (1 - (θ * θ) / RatQ.ofNat 3 + (RatQ.mk 2 45) * ((θ * θ) * (θ * θ))) := by
  generalize hσ : sinPartial θ (n + 2) = σ
  have hbr := sinPartial_bracket (RatQ.le_of_lt hθ) hθ1 n
  rw [hσ] at hbr
  generalize ht : θ * θ = t at hθ1 hbr ⊢
  have ht0 : 0 ≤ t := by rw [← ht]; exact RatQ.sq_nonneg θ
  let c6 := RatQ.inv (RatQ.ofNat 6)
  let c20 := RatQ.inv (RatQ.ofNat 20)
  let a := t * c6
  let e := (a * t) * c20
  have hs1 : sinTerm θ 1 = θ * a := by
    show θ * (θ * θ) * c6 = θ * (t * c6)
    rw [ht, RatQ.mul_assoc]
  have hs2 : sinTerm θ 2 = θ * e := by
    show sinTerm θ 1 * (θ * θ) * c20 = θ * ((a * t) * c20)
    rw [hs1, ht]
    simp only [RatQ.mul_assoc]
  rw [hs1, hs2] at hbr
  have ha0 : 0 ≤ a := RatQ.mul_nonneg ht0 (by decide)
  have ha1 : a < 1 := by
    have : a ≤ 1 * c6 := RatQ.mul_le_mul_of_nonneg_right hθ1 (by decide)
    exact RatQ.lt_of_le_of_lt this (by decide)
  have he0 : 0 ≤ e := RatQ.mul_nonneg (RatQ.mul_nonneg ha0 ht0) (by decide)
  have hea : e ≤ a + a := by
    have h1 : a * t ≤ a := by
      have := RatQ.mul_le_mul_of_nonneg_left hθ1 ha0
      rwa [RatQ.mul_one] at this
    have h2 : (a * t) * c20 ≤ a * t := by
      have := RatQ.mul_le_mul_of_nonneg_left (by decide : c20 ≤ 1) (RatQ.mul_nonneg ha0 ht0)
      rwa [RatQ.mul_one] at this
    have h3 : a ≤ a + a := by
      have := RatQ.add_le_add_left ha0 a
      rwa [RatQ.add_zero] at this
    exact RatQ.le_trans h2 (RatQ.le_trans h1 h3)
  have ht3 : t / RatQ.ofNat 3 = a + a := by
    show t * RatQ.inv (RatQ.ofNat 3) = t * c6 + t * c6
    rw [← RatQ.mul_add]
    have : c6 + c6 = RatQ.inv (RatQ.ofNat 3) := by decide
    rw [this]
  rw [ht3]
  let w := 1 - a
  have hw0 : 0 < w := RatQ.sub_pos_iff.mpr ha1
  have hu : θ - θ * a = θ * w := by
    show θ - θ * a = θ * (1 - a)
    rw [RatQ.mul_sub, RatQ.mul_one]
  rw [hu, ← RatQ.mul_add θ w e] at hbr
  have hu0 : 0 < θ * w := RatQ.mul_pos hθ hw0
  have hσ0 : 0 < σ := RatQ.lt_of_lt_of_le hu0 hbr.1
  refine ⟨RatQ.mul_pos hσ0 hσ0, ?_, ?_⟩
  · -- lower: t (1 - 2a) <= t w^2 = (theta w)^2 <= sigma^2
    have hsq : (θ * w) * (θ * w) = t * (w * w) := by
      rw [mul_mul_mul_comm', ht]
    have hww : 1 - (a + a) ≤ w * w := by
      show 1 - (a + a) ≤ (1 - a) * (1 - a)
      rw [one_sub_mul_self']
      have := RatQ.add_le_add_left (RatQ.sq_nonneg a) (1 - (a + a))
      rwa [RatQ.add_zero] at this
    have h1 : t * (1 - (a + a)) ≤ (θ * w) * (θ * w) := by
      rw [hsq]; exact RatQ.mul_le_mul_of_nonneg_left hww ht0
    have h2 : (θ * w) * (θ * w) ≤ σ * σ :=
      RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hbr.1 (RatQ.le_of_lt hu0))
        (RatQ.mul_le_mul_of_nonneg_right hbr.1 (RatQ.le_of_lt hσ0))
    exact RatQ.le_trans h1 h2
  · -- upper: sigma^2 <= (theta (w + e))^2 = t (w + e)^2 <= t (1 - 2a + (2/45) t^2)
    have hv0 : 0 ≤ θ * (w + e) := RatQ.le_trans (RatQ.le_of_lt hσ0) hbr.2
    have h1 : σ * σ ≤ (θ * (w + e)) * (θ * (w + e)) :=
      RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hbr.2 (RatQ.le_of_lt hσ0))
        (RatQ.mul_le_mul_of_nonneg_right hbr.2 hv0)
    have hsq : (θ * (w + e)) * (θ * (w + e)) = t * (w * w + e * ((w + w) + e)) := by
      rw [mul_mul_mul_comm', ht, sq_add_eq']
    have hwe : (w + w) + e ≤ RatQ.ofNat 2 := by
      have h := RatQ.add_le_add_left hea (w + w)
      have heq : (w + w) + (a + a) = RatQ.ofNat 2 := by
        rw [RatQ.add_assoc, RatQ.add_left_comm w a a, ← RatQ.add_assoc w a (w + a)]
        show ((1 - a) + a) + ((1 - a) + a) = RatQ.ofNat 2
        rw [RatQ.sub_add_cancel]
        decide
      rwa [heq] at h
    have hcoef : a * a + e * RatQ.ofNat 2 = (RatQ.mk 2 45) * (t * t) := by
      have hc : c6 * c6 + (c6 * c20) * RatQ.ofNat 2 = RatQ.mk 2 45 := by decide
      rw [← hc, RatQ.add_mul]
      show (t * c6) * (t * c6) + ((t * c6 * t) * c20) * RatQ.ofNat 2 =
        (c6 * c6) * (t * t) + ((c6 * c20) * RatQ.ofNat 2) * (t * t)
      simp only [RatQ.mul_assoc, RatQ.mul_comm, RatQ.mul_left_comm]
    have hinner : w * w + e * ((w + w) + e) ≤ 1 - (a + a) + (RatQ.mk 2 45) * (t * t) := by
      have h3 : e * ((w + w) + e) ≤ e * RatQ.ofNat 2 := RatQ.mul_le_mul_of_nonneg_left hwe he0
      have h4 := RatQ.add_le_add_left h3 (w * w)
      have h5 : w * w + e * RatQ.ofNat 2 = 1 - (a + a) + (RatQ.mk 2 45) * (t * t) := by
        show (1 - a) * (1 - a) + e * RatQ.ofNat 2 = _
        rw [one_sub_mul_self', RatQ.add_assoc, hcoef]
      rwa [h5] at h4
    rw [hsq] at h1
    exact RatQ.le_trans h1 (RatQ.mul_le_mul_of_nonneg_left hinner ht0)

/-- Exact rational normalized Steklov coupling at a rational pi-candidate p and Maclaurin
    truncation order n:  2 / (N^2 * S_n(p*d/N)^2). -/
def steklovCouplingAt (d N : Nat) (p : RatQ) (n : Nat) : RatQ :=
  RatQ.ofNat 2 / ((RatQ.ofNat N * RatQ.ofNat N) *
    (sinPartial (p * RatQ.ofNat d / RatQ.ofNat N) n *
      sinPartial (p * RatQ.ofNat d / RatQ.ofNat N) n))

/-- Enclosure theorem: the coupling 2 / (N^2 * S_(n+2)(p*d/N)^2) lies in
    `steklovCouplingInterval d N k` for every rational p in the Machin interval at level k
    and every truncation order n + 2. No hypothesis about sine is assumed. -/
theorem steklovCouplingAt_mem (d N k : Nat) (hd : 1 ≤ d) (hN : 4 * d ≤ N) (p : RatQ)
    (hp : (piMachinTower.iv k).contains p) (n : Nat) :
    (steklovCouplingInterval d N k hd hN).contains (steklovCouplingAt d N p (n + 2)) := by
  let piLo := (piMachinTower.iv k).lo
  let piHi := (piMachinTower.iv k).hi
  let dd := RatQ.ofNat d
  let nn := RatQ.ofNat N
  let thLo := piLo * dd / nn
  let thHi := piHi * dd / nn
  let θ := p * dd / nn
  let t := θ * θ
  let tLo := thLo * thLo
  let tHi := thHi * thHi
  let σ := sinPartial θ (n + 2)
  have hpiLo0 : 0 < piLo := piMachinTower_lo_pos k
  have hp0 : 0 < p := RatQ.lt_of_lt_of_le hpiLo0 hp.1
  have hpiHi0 : 0 < piHi := RatQ.lt_of_lt_of_le hp0 hp.2
  have hd0 : (0 : RatQ) < dd := RatQ.ofNat_pos (by omega)
  have hn0 : (0 : RatQ) < nn := RatQ.ofNat_pos (by omega)
  have hθ0 : 0 < θ := RatQ.div_pos (RatQ.mul_pos hp0 hd0) hn0
  have hthLo0 : 0 ≤ thLo := RatQ.div_nonneg (RatQ.le_of_lt (RatQ.mul_pos hpiLo0 hd0)) hn0
  have hθlo : thLo ≤ θ := RatQ.div_le_div_of_nonneg_right
    (RatQ.mul_le_mul_of_nonneg_right hp.1 (RatQ.le_of_lt hd0)) hn0
  have hθhi : θ ≤ thHi := RatQ.div_le_div_of_nonneg_right
    (RatQ.mul_le_mul_of_nonneg_right hp.2 (RatQ.le_of_lt hd0)) hn0
  have htlo : tLo ≤ t := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hθlo hthLo0)
    (RatQ.mul_le_mul_of_nonneg_right hθlo (RatQ.le_of_lt hθ0))
  have hthi : t ≤ tHi := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hθhi (RatQ.le_of_lt hθ0))
    (RatQ.mul_le_mul_of_nonneg_right hθhi (RatQ.le_trans (RatQ.le_of_lt hθ0) hθhi))
  have htHi1 : tHi < 1 := thetaHi_sq_lt_one d N k hd hN
  have ht0 : 0 < t := RatQ.mul_pos hθ0 hθ0
  have ht1 : t ≤ 1 := RatQ.le_of_lt (RatQ.lt_of_le_of_lt hthi htHi1)
  have ht3 : t < RatQ.ofNat 3 := RatQ.lt_of_le_of_lt ht1 (by decide)
  have hyp := sinPartial_sq_sandwich_hyps hθ0 ht1 n
  have hsw := steklov_defect_ratio_sandwich t (σ * σ) ht0 ht3 hyp.1 hyp.2.1 hyp.2.2
  -- monotone widening of the defect bracket in t
  have hdlo : 1 + tLo / RatQ.ofNat 3 ≤ t / (σ * σ) :=
    RatQ.le_trans (RatQ.add_le_add_left
      (RatQ.div_le_div_of_nonneg_right htlo (by decide : (0 : RatQ) < RatQ.ofNat 3)) 1) hsw.1
  have h3t : 0 < RatQ.ofNat 3 - t := RatQ.sub_pos_iff.mpr ht3
  have h3tHi : 0 < RatQ.ofNat 3 - tHi :=
    RatQ.sub_pos_iff.mpr (RatQ.lt_trans htHi1 (by decide))
  have hdhi : t / (σ * σ) ≤ 1 + tHi / (RatQ.ofNat 3 - tHi) := by
    have h1 : t / (RatQ.ofNat 3 - t) ≤ tHi / (RatQ.ofNat 3 - t) :=
      RatQ.div_le_div_of_nonneg_right hthi h3t
    have h2 : tHi / (RatQ.ofNat 3 - t) ≤ tHi / (RatQ.ofNat 3 - tHi) :=
      RatQ.div_le_div_of_nonneg_left (RatQ.sq_nonneg thHi) h3tHi h3t
        (RatQ.sub_le_sub (RatQ.le_refl _) hthi)
    exact RatQ.le_trans hsw.2 (RatQ.add_le_add_left (RatQ.le_trans h1 h2) 1)
  -- Riesz factor R = 2 / (p^2 d^2) and its bracket
  let R := RatQ.ofNat 2 / ((p * p) * (dd * dd))
  have hD : 0 < dd * dd := RatQ.mul_pos hd0 hd0
  have hP : 0 < p * p := RatQ.mul_pos hp0 hp0
  have hRlo : (rieszLimitInterval d hd k).lo ≤ R := by
    show RatQ.ofNat 2 / ((piHi * piHi) * (dd * dd)) ≤ R
    have hsq : p * p ≤ piHi * piHi := RatQ.le_trans
      (RatQ.mul_le_mul_of_nonneg_left hp.2 (RatQ.le_of_lt hp0))
      (RatQ.mul_le_mul_of_nonneg_right hp.2 (RatQ.le_of_lt hpiHi0))
    exact RatQ.div_le_div_of_nonneg_left (by decide) (RatQ.mul_pos hP hD)
      (RatQ.mul_pos (RatQ.mul_pos hpiHi0 hpiHi0) hD)
      (RatQ.mul_le_mul_of_nonneg_right hsq (RatQ.le_of_lt hD))
  have hRhi : R ≤ (rieszLimitInterval d hd k).hi := by
    show R ≤ RatQ.ofNat 2 / ((piLo * piLo) * (dd * dd))
    have hsq : piLo * piLo ≤ p * p := RatQ.le_trans
      (RatQ.mul_le_mul_of_nonneg_left hp.1 (RatQ.le_of_lt hpiLo0))
      (RatQ.mul_le_mul_of_nonneg_right hp.1 (RatQ.le_of_lt hp0))
    exact RatQ.div_le_div_of_nonneg_left (by decide)
      (RatQ.mul_pos (RatQ.mul_pos hpiLo0 hpiLo0) hD) (RatQ.mul_pos hP hD)
      (RatQ.mul_le_mul_of_nonneg_right hsq (RatQ.le_of_lt hD))
  -- exact factorization g = R * (t / sigma^2)
  have hσσ : 0 < σ * σ := hyp.1
  have hfac : steklovCouplingAt d N p (n + 2) = R * (t / (σ * σ)) := by
    have hpne : p ≠ 0 := RatQ.ne_of_gt hp0
    have hdne : dd ≠ 0 := RatQ.ne_of_gt hd0
    have hnne : nn ≠ 0 := RatQ.ne_of_gt hn0
    have hSne : σ * σ ≠ 0 := RatQ.ne_of_gt hσσ
    calc steklovCouplingAt d N p (n + 2)
        = RatQ.ofNat 2 * (RatQ.inv (σ * σ) * (RatQ.inv nn * RatQ.inv nn)) := by
          change RatQ.ofNat 2 * RatQ.inv ((nn * nn) * (σ * σ)) = _
          rw [RatQ.inv_mul_rev (RatQ.mul_ne_zero hnne hnne) hSne, RatQ.inv_mul_rev hnne hnne]
      _ = (RatQ.ofNat 2 * (RatQ.inv (σ * σ) * (RatQ.inv nn * RatQ.inv nn))) *
            (((p * RatQ.inv p) * (p * RatQ.inv p)) * ((dd * RatQ.inv dd) * (dd * RatQ.inv dd))) := by
          rw [RatQ.mul_inv_cancel hpne, RatQ.mul_inv_cancel hdne]
          simp only [RatQ.mul_one]
      _ = R * (t / (σ * σ)) := by
          change _ = (RatQ.ofNat 2 * RatQ.inv ((p * p) * (dd * dd))) *
            ((((p * dd) * RatQ.inv nn) * ((p * dd) * RatQ.inv nn)) * RatQ.inv (σ * σ))
          rw [RatQ.inv_mul_rev (RatQ.mul_ne_zero hpne hpne) (RatQ.mul_ne_zero hdne hdne),
            RatQ.inv_mul_rev hpne hpne, RatQ.inv_mul_rev hdne hdne]
          simp only [RatQ.mul_assoc, RatQ.mul_comm, RatQ.mul_left_comm]
  have hR0 : 0 ≤ R := RatQ.div_nonneg (by decide) (RatQ.mul_pos hP hD)
  have hrLo0 : 0 ≤ (rieszLimitInterval d hd k).lo :=
    RatQ.div_nonneg (by decide) (RatQ.mul_pos (RatQ.mul_pos hpiHi0 hpiHi0) hD)
  have hQ0 : 0 ≤ t / (σ * σ) := RatQ.div_nonneg (RatQ.le_of_lt ht0) hσσ
  have hdHi0 : 0 ≤ 1 + tHi / (RatQ.ofNat 3 - tHi) := RatQ.le_trans hQ0 hdhi
  rw [hfac]
  constructor
  · show (rieszLimitInterval d hd k).lo * (1 + tLo / RatQ.ofNat 3) ≤ R * (t / (σ * σ))
    exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hdlo hrLo0)
      (RatQ.mul_le_mul_of_nonneg_right hRlo hQ0)
  · show R * (t / (σ * σ)) ≤
      (rieszLimitInterval d hd k).hi * (1 + tHi / (RatQ.ofNat 3 - tHi))
    exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hdhi hR0)
      (RatQ.mul_le_mul_of_nonneg_right hRhi hdHi0)

/-- Headline Theorem 1, stated for the actual coupling: for every eps > 0 there is an
    explicit N0 such that, for all N, k >= N0, every rational pi-candidate p in the Machin
    interval at level k, and every Maclaurin order n + 2, the coupling
    2 / (N^2 * S_(n+2)(p*d/N)^2) is within eps of the Riesz lower endpoint at level k. -/
theorem steklov_coupling_converges_constructive (d : Nat) (hd : 1 ≤ d)
    (eps : RatQ) (heps : RatQ.lt RatQ.zero eps) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → ∀ k : Nat, N0 ≤ k → ∀ p : RatQ,
      (piMachinTower.iv k).contains p → ∀ n : Nat,
        RatQ.abs (steklovCouplingAt d N p (n + 2) - rieszLimitApprox d k) ≤ eps := by
  obtain ⟨N0, hN0⟩ := steklov_continuum_limit_constructive d hd eps heps
  refine ⟨Nat.max N0 (4 * d), ?_⟩
  intro N hN k hk p hp n
  have hN0N : N0 ≤ N := Nat.le_trans (Nat.le_max_left _ _) hN
  have h4d : 4 * d ≤ N := Nat.le_trans (Nat.le_max_right _ _) hN
  have hk0 : N0 ≤ k := Nat.le_trans (Nat.le_max_left _ _) hk
  have hlim := hN0 N hN0N k hk0
  have hA : steklovCouplingApprox d N k = (steklovCouplingInterval d N k hd h4d).hi := by
    unfold steklovCouplingApprox
    split
    · rfl
    · next h => exact absurd ⟨hd, h4d⟩ h
  have hB : rieszLimitApprox d k = (rieszLimitInterval d hd k).lo := by
    unfold rieszLimitApprox
    split
    · rfl
    · next h => exact absurd hd h
  change RatQ.abs (steklovCouplingApprox d N k - rieszLimitApprox d k) ≤ eps at hlim
  rw [hA, hB] at hlim
  rw [hB]
  have hmem := steklovCouplingAt_mem d N k hd h4d p hp n
  have hge : (rieszLimitInterval d hd k).lo ≤ steklovCouplingAt d N p (n + 2) :=
    RatQ.le_trans (steklov_interval_above_rieszLo d N k hd h4d) hmem.1
  have hhi := RatQ.le_trans hge hmem.2
  rw [RatQ.abs_sub_of_le hge]
  rw [RatQ.abs_sub_of_le hhi] at hlim
  exact RatQ.le_trans (RatQ.sub_le_sub hmem.2 (RatQ.le_refl _)) hlim

end ContinuumCore.ConstructiveReal
