/-
SPDX-License-Identifier: Apache-2.0
TrigCReal/ChebyshevNiven.lean

Exact Chebyshev recurrence on constructive reals (`2 * cosCReal (n * θ) = cheb2 n (2 * cosCReal θ)`),
decidable constructive trisection root-finder yielding unconditional `piHalf`, `piCReal`,
`arccosOneThird`, and `arccosThreeFifths`, prime-valuation denominator growth for `cheb2Rat`,
and an end-to-end unconditional proof of Niven's theorem (`θ / π ∉ ℚ` whenever `2 cos θ ∈ ℚ \ ℤ`).

Axioms used: propext and Quot.sound only (zero Classical.choice, zero sorryAx).
-/

import TrigCReal.TrigSeries

namespace TrigCReal

/-! ### Part 1: Exact Chebyshev polynomials and identity on `CReal` -/

def cheb2Rat : Nat → RatQ → RatQ
  | 0, _ => 2
  | 1, u => u
  | n + 2, u => u * cheb2Rat (n + 1) u - cheb2Rat n u

def cheb2 : Nat → CReal → CReal
  | 0, _ => 2
  | 1, u => u
  | n + 2, u => u * cheb2 (n + 1) u - cheb2 n u

theorem cheb2_ofRat (n : Nat) (q : RatQ) :
    cheb2 n (CReal.ofRat q) = CReal.ofRat (cheb2Rat n q) := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 =>
    unfold cheb2 cheb2Rat
    rw [cheb2_ofRat (n + 1) q, cheb2_ofRat n q, ← CReal.ofRat_mul, ← CReal.ofRat_sub]

theorem two_mul_cosCReal_nat_mul (θ : CReal) : ∀ n : Nat,
    2 * cosCReal (CReal.ofRat (RatQ.ofNat n) * θ) = cheb2 n (2 * cosCReal θ)
  | 0 => by
    unfold cheb2
    change 2 * cosCReal (0 * θ) = 2
    rw [CReal.zero_mul, cosCReal_zero, CReal.mul_one]
  | 1 => by
    unfold cheb2
    change 2 * cosCReal (1 * θ) = 2 * cosCReal θ
    rw [CReal.one_mul]
  | n + 2 => by
    unfold cheb2
    have ih1 := two_mul_cosCReal_nat_mul θ (n + 1)
    have ih0 := two_mul_cosCReal_nat_mul θ n
    have hadd_eq : CReal.ofRat (RatQ.ofNat (n + 2)) * θ =
        CReal.ofRat (RatQ.ofNat (n + 1)) * θ + θ := by
      have hnat : RatQ.ofNat (n + 2) = RatQ.ofNat (n + 1) + 1 := RatQ.ofNat_add (n + 1) 1
      rw [hnat, CReal.ofRat_add, CReal.add_mul]
      change CReal.ofRat (RatQ.ofNat (n + 1)) * θ + (1 : CReal) * θ = _
      rw [CReal.one_mul]
    have hsub_eq : CReal.ofRat (RatQ.ofNat (n + 1)) * θ - θ =
        CReal.ofRat (RatQ.ofNat n) * θ := by
      have hnat : RatQ.ofNat (n + 1) = RatQ.ofNat n + 1 := RatQ.ofNat_add n 1
      rw [hnat, CReal.ofRat_add, CReal.add_mul]
      change CReal.ofRat (RatQ.ofNat n) * θ + (1 : CReal) * θ - θ = _
      rw [CReal.one_mul, CReal.add_sub_cancel]
    have htrig := cosCReal_add_add_sub (CReal.ofRat (RatQ.ofNat (n + 1)) * θ) θ
    rw [← hadd_eq, hsub_eq] at htrig
    have hmul2 := congrArg (fun z => (2 : CReal) * z) htrig
    rw [CReal.mul_add] at hmul2
    have hrhs : (2 : CReal) * (2 * cosCReal (CReal.ofRat (RatQ.ofNat (n + 1)) * θ) * cosCReal θ) =
        (2 * cosCReal θ) * (2 * cosCReal (CReal.ofRat (RatQ.ofNat (n + 1)) * θ)) := by
      rw [CReal.mul_comm (2 * cosCReal (CReal.ofRat (RatQ.ofNat (n + 1)) * θ)) (cosCReal θ),
          ← CReal.mul_assoc, CReal.mul_assoc]
    rw [hrhs, ih1, ih0] at hmul2
    calc 2 * cosCReal (CReal.ofRat (RatQ.ofNat (n + 2)) * θ)
        = (2 * cosCReal (CReal.ofRat (RatQ.ofNat (n + 2)) * θ) + cheb2 n (2 * cosCReal θ)) -
          cheb2 n (2 * cosCReal θ) := (CReal.add_sub_cancel _ _).symm
      _ = 2 * cosCReal θ * cheb2 (n + 1) (2 * cosCReal θ) - cheb2 n (2 * cosCReal θ) := by rw [hmul2]

/-! ### Part 2: Order-algebra helpers on `CReal` -/

theorem creal_add_le_add {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  induction a using Quot.ind with
  | _ x1 => induction b using Quot.ind with
    | _ y1 => induction c using Quot.ind with
      | _ x2 => induction d using Quot.ind with
        | _ y2 =>
          have h1 : RegReal.le x1 y1 := h1.raw
          have h2 : RegReal.le x2 y2 := h2.raw
          refine ⟨?_⟩
          change RegReal.le (RegReal.add x1 x2) (RegReal.add y1 y2)
          apply RegReal.le_of_forall_eps
          intro eps heps
          let M := RatQ.ceilNat (RatQ.ofNat 4 / eps)
          refine ⟨M, ?_⟩
          intro m hm
          have ha := h1 (2 * m + 1)
          have hb := h2 (2 * m + 1)
          have hsum := RatQ.add_le_add ha hb
          have hre : (y1.approx (2 * m + 1) + RatQ.ofNat 2 * RatQ.invNat (2 * m + 1 + 1)) +
              (y2.approx (2 * m + 1) + RatQ.ofNat 2 * RatQ.invNat (2 * m + 1 + 1)) =
              (y1.approx (2 * m + 1) + y2.approx (2 * m + 1)) +
              RatQ.ofNat 4 * RatQ.invNat (2 * m + 2) := by
            have h22 : RatQ.ofNat 2 + RatQ.ofNat 2 = RatQ.ofNat 4 := by decide
            have h1 : RatQ.ofNat 2 * RatQ.invNat (2 * m + 2) + RatQ.ofNat 2 * RatQ.invNat (2 * m + 2) =
                RatQ.ofNat 4 * RatQ.invNat (2 * m + 2) := by rw [← RatQ.add_mul, h22]
            have h2 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
            rw [h2, ← h1]
            simp only [RatQ.add_assoc, RatQ.add_left_comm]
          rw [hre] at hsum
          have hinv : RatQ.invNat (2 * m + 2) ≤ RatQ.invNat (m + 1) :=
            RatQ.invNat_le_invNat (Nat.succ_pos m) (by omega)
          have hbound : RatQ.ofNat 4 * RatQ.invNat (2 * m + 2) ≤ eps := by
            have h1 := RatQ.mul_le_mul_of_nonneg_left hinv (RatQ.ofNat_nonneg 4)
            have h2 : RatQ.ofNat 4 * RatQ.invNat (m + 1) ≤ eps := by
              rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
                  RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
              have hM : RatQ.ofNat 4 / eps ≤ RatQ.ofNat (m + 1) :=
                RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
              have := (RatQ.div_le_iff heps).mp hM
              rwa [RatQ.mul_comm] at this
            exact RatQ.le_trans h1 h2
          exact RatQ.le_trans hsum (RatQ.add_le_add_left hbound _)

theorem creal_neg_le_neg {a b : CReal} (h : a ≤ b) : -b ≤ -a := by
  induction a using Quot.ind with
  | _ x => induction b using Quot.ind with
    | _ y =>
      have h : RegReal.le x y := h.raw
      refine ⟨?_⟩
      change RegReal.le (RegReal.neg y) (RegReal.neg x)
      intro n
      have hn := h n
      have h1 := RatQ.neg_le_neg hn
      rw [RatQ.neg_add] at h1
      have h2 := RatQ.add_le_add_right h1 (RatQ.ofNat 2 * RatQ.invNat (n + 1))
      rw [RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero] at h2
      exact h2

theorem creal_sub_le_sub {a b c d : CReal} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c :=
  creal_add_le_add h1 (creal_neg_le_neg h2)

theorem creal_sub_nonneg_iff {a b : CReal} : (0 : CReal) ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := creal_add_le_add h (CReal.le_refl b)
    rwa [CReal.zero_add, CReal.sub_add_cancel] at h1
  · intro h
    have h1 := creal_add_le_add h (CReal.le_refl (-b))
    rwa [CReal.add_neg_cancel] at h1

theorem creal_mul_le_mul_of_nonneg {a b c d : CReal}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) : a * c ≤ b * d := by
  induction a using Quot.ind with
  | _ xa => induction b using Quot.ind with
    | _ xb => induction c using Quot.ind with
      | _ xc => induction d using Quot.ind with
        | _ xd =>
          have ha : RegReal.le (RegReal.ofRat 0) xa := ha.raw
          have hab : RegReal.le xa xb := hab.raw
          have hc : RegReal.le (RegReal.ofRat 0) xc := hc.raw
          have hcd : RegReal.le xc xd := hcd.raw
          refine ⟨?_⟩
          change RegReal.le (RegReal.mul xa xc) (RegReal.mul xb xd)
          apply RegReal.le_of_forall_eps
          intro eps heps
          let K1 := Nat.max (RegReal.boundNat xa) (RegReal.boundNat xc)
          let K2 := Nat.max (RegReal.boundNat xb) (RegReal.boundNat xd)
          let B := Nat.max K1 K2
          let C := 4 * K1 + 4 * K2 + 12 * B + 16
          let M := RatQ.ceilNat (RatQ.ofNat C / eps)
          refine ⟨M, ?_⟩
          intro m hm
          have h1 := RegReal.approx_mul_sub_le xa xc m
          have h2 := RegReal.approx_mul_sub_le xb xd m
          have hL : (RegReal.mul xa xc).approx m ≤ xa.approx m * xc.approx m +
              RatQ.ofNat (4 * K1) * RatQ.invNat (m + 1) := by
            have := (RatQ.abs_le_iff.mp h1).2
            have h := RatQ.add_le_add_right this (xa.approx m * xc.approx m)
            rwa [RatQ.sub_add_cancel, RatQ.add_comm] at h
          have hR : xb.approx m * xd.approx m ≤ (RegReal.mul xb xd).approx m +
              RatQ.ofNat (4 * K2) * RatQ.invNat (m + 1) := by
            have := (RatQ.abs_le_iff.mp (by rwa [RatQ.abs_sub_comm] at h2)).2
            have h := RatQ.add_le_add_right this ((RegReal.mul xb xd).approx m)
            rwa [RatQ.sub_add_cancel, RatQ.add_comm] at h
          let e := RatQ.ofNat 2 * RatQ.invNat (m + 1)
          have he_nn : 0 ≤ e := RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) (RatQ.invNat_nonneg (Nat.succ_pos m))
          have hxa_nn : 0 ≤ xa.approx m + e := ha m
          have hxc_nn : 0 ≤ xc.approx m + e := hc m
          have hxab : xa.approx m + e ≤ xb.approx m + (e + e) := by
            have h := RatQ.add_le_add_right (hab m) e
            simpa only [RatQ.add_assoc] using h
          have hxcd : xc.approx m + e ≤ xd.approx m + (e + e) := by
            have h := RatQ.add_le_add_right (hcd m) e
            simpa only [RatQ.add_assoc] using h
          have hprod := RatQ.mul_le_mul_of_nonneg hxa_nn hxab hxc_nn hxcd
          have hxb_bd : xb.approx m ≤ RatQ.ofNat B :=
            RatQ.le_trans (RatQ.le_abs_self _) (RatQ.le_trans (RegReal.abs_approx_le_boundNat xb m)
              (RatQ.ofNat_le_ofNat (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
          have hxd_bd : xd.approx m ≤ RatQ.ofNat B :=
            RatQ.le_trans (RatQ.le_abs_self _) (RatQ.le_trans (RegReal.abs_approx_le_boundNat xd m)
              (RatQ.ofNat_le_ofNat (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          have hxa_neg : -xa.approx m ≤ RatQ.ofNat B :=
            RatQ.le_trans (RatQ.neg_le_abs_self _) (RatQ.le_trans (RegReal.abs_approx_le_boundNat xa m)
              (RatQ.ofNat_le_ofNat (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))))
          have hxc_neg : -xc.approx m ≤ RatQ.ofNat B :=
            RatQ.le_trans (RatQ.neg_le_abs_self _) (RatQ.le_trans (RegReal.abs_approx_le_boundNat xc m)
              (RatQ.ofNat_le_ofNat (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))))
          have he_le2 : e ≤ RatQ.ofNat 2 := by
            have h1 := RatQ.invNat_le_invNat (m := 1) (n := m + 1) (by omega) (by omega)
            have h1eq : RatQ.invNat 1 = 1 := by
              rw [RatQ.invNat_eq_one_div 1 (by omega)]; exact RatQ.div_one 1
            rw [h1eq] at h1
            have := RatQ.mul_le_mul_of_nonneg_left h1 (RatQ.ofNat_nonneg 2)
            rwa [RatQ.mul_one] at this
          have hmid_ineq : xa.approx m * xc.approx m ≤ xb.approx m * xd.approx m +
              e * (xb.approx m + xb.approx m + xd.approx m + xd.approx m + -xa.approx m + -xc.approx m) +
              (e + e) * (e + e) := by
            have hstep1 : xa.approx m * xc.approx m + e * (xa.approx m + xc.approx m) + e * e =
                (xa.approx m + e) * (xc.approx m + e) := by
              rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_add,
                  RatQ.mul_comm (xa.approx m) e]
              simp only [RatQ.add_assoc, RatQ.add_left_comm]
            have hstep2 : (xb.approx m + (e + e)) * (xd.approx m + (e + e)) =
                xb.approx m * xd.approx m + e * (xb.approx m + xb.approx m + xd.approx m + xd.approx m) +
                (e + e) * (e + e) := by
              rw [RatQ.add_mul, RatQ.mul_add (xb.approx m), RatQ.mul_add (xb.approx m),
                  RatQ.mul_add (e + e), RatQ.add_mul e e (xd.approx m),
                  RatQ.mul_comm (xb.approx m) e,
                  RatQ.mul_add e, RatQ.mul_add e, RatQ.mul_add e]
              simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
            rw [← hstep1, hstep2] at hprod
            have hnn_e2 : 0 ≤ e * e := RatQ.sq_nonneg e
            have hdrop : xa.approx m * xc.approx m + e * (xa.approx m + xc.approx m) ≤
                xb.approx m * xd.approx m + e * (xb.approx m + xb.approx m + xd.approx m + xd.approx m) +
                (e + e) * (e + e) := by
              have h1 := RatQ.add_le_add_left hnn_e2 (xa.approx m * xc.approx m + e * (xa.approx m + xc.approx m))
              rw [RatQ.add_zero] at h1
              exact RatQ.le_trans h1 hprod
            have hsub := RatQ.add_le_add_right hdrop (-(e * (xa.approx m + xc.approx m)))
            rw [RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero] at hsub
            have hre : xb.approx m * xd.approx m + e * (xb.approx m + xb.approx m + xd.approx m + xd.approx m) +
                (e + e) * (e + e) + -(e * (xa.approx m + xc.approx m)) =
                xb.approx m * xd.approx m +
                e * (xb.approx m + xb.approx m + xd.approx m + xd.approx m + -xa.approx m + -xc.approx m) +
                (e + e) * (e + e) := by
              rw [← RatQ.mul_neg, RatQ.neg_add]
              simp only [RatQ.mul_add, RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
            rwa [hre] at hsub
          have hcoef_le : xb.approx m + xb.approx m + xd.approx m + xd.approx m + -xa.approx m + -xc.approx m ≤
              RatQ.ofNat (6 * B) := by
            have h6 : RatQ.ofNat (6 * B) = RatQ.ofNat B + RatQ.ofNat B + RatQ.ofNat B +
                RatQ.ofNat B + RatQ.ofNat B + RatQ.ofNat B := by
              have h6eq : 6 * B = B + B + B + B + B + B := by omega
              rw [h6eq, RatQ.ofNat_add, RatQ.ofNat_add, RatQ.ofNat_add, RatQ.ofNat_add, RatQ.ofNat_add]
            rw [h6]
            exact RatQ.add_le_add (RatQ.add_le_add (RatQ.add_le_add
              (RatQ.add_le_add (RatQ.add_le_add hxb_bd hxb_bd) hxd_bd) hxd_bd) hxa_neg) hxc_neg
          have ht_mid1 : e * (xb.approx m + xb.approx m + xd.approx m + xd.approx m + -xa.approx m + -xc.approx m) ≤
              RatQ.ofNat (12 * B) * RatQ.invNat (m + 1) := by
            have h1 := RatQ.mul_le_mul_of_nonneg_left hcoef_le he_nn
            have h12 : e * RatQ.ofNat (6 * B) = RatQ.ofNat (12 * B) * RatQ.invNat (m + 1) := by
              have he12 : 12 * B = 2 * (6 * B) := by omega
              rw [he12, RatQ.ofNat_mul]
              change (RatQ.ofNat 2 * RatQ.invNat (m + 1)) * RatQ.ofNat (6 * B) =
                (RatQ.ofNat 2 * RatQ.ofNat (6 * B)) * RatQ.invNat (m + 1)
              simp only [RatQ.mul_assoc, RatQ.mul_comm]
            rwa [h12] at h1
          have ht_mid2 : (e + e) * (e + e) ≤ RatQ.ofNat 16 * RatQ.invNat (m + 1) := by
            have hee : e + e ≤ RatQ.ofNat 4 := by
              have h4 : RatQ.ofNat 4 = RatQ.ofNat 2 + RatQ.ofNat 2 := by decide
              rw [h4]; exact RatQ.add_le_add he_le2 he_le2
            have hee_nn : 0 ≤ e + e := by
              have := RatQ.add_le_add he_nn he_nn; rwa [RatQ.add_zero] at this
            have h1 := RatQ.mul_le_mul_of_nonneg hee_nn hee hee_nn (RatQ.le_refl (e + e))
            have h16 : RatQ.ofNat 4 * (e + e) = RatQ.ofNat 16 * RatQ.invNat (m + 1) := by
              change RatQ.ofNat 4 * (RatQ.ofNat 2 * RatQ.invNat (m + 1) + RatQ.ofNat 2 * RatQ.invNat (m + 1)) = _
              rw [← RatQ.add_mul, ← RatQ.mul_assoc]
              have h422 : RatQ.ofNat 4 * (RatQ.ofNat 2 + RatQ.ofNat 2) = RatQ.ofNat 16 := by decide
              rw [h422]
            rwa [h16] at h1
          have hmid_fin : xa.approx m * xc.approx m ≤ xb.approx m * xd.approx m +
              RatQ.ofNat (12 * B + 16) * RatQ.invNat (m + 1) := by
            have h1 := RatQ.le_trans hmid_ineq (RatQ.add_le_add (RatQ.add_le_add_left ht_mid1 _) ht_mid2)
            rw [RatQ.add_assoc, ← RatQ.add_mul, ← RatQ.ofNat_add] at h1
            exact h1
          have hall : (RegReal.mul xa xc).approx m ≤ (RegReal.mul xb xd).approx m +
              RatQ.ofNat C * RatQ.invNat (m + 1) := by
            have h1 := RatQ.le_trans hL (RatQ.add_le_add_right hmid_fin _)
            have h2 := RatQ.le_trans h1 (RatQ.add_le_add_right (RatQ.add_le_add_right hR _) _)
            have hre : ((RegReal.mul xb xd).approx m + RatQ.ofNat (4 * K2) * RatQ.invNat (m + 1)) +
                RatQ.ofNat (12 * B + 16) * RatQ.invNat (m + 1) +
                RatQ.ofNat (4 * K1) * RatQ.invNat (m + 1) =
                (RegReal.mul xb xd).approx m + RatQ.ofNat C * RatQ.invNat (m + 1) := by
              rw [RatQ.add_assoc, RatQ.add_assoc, ← RatQ.add_mul, ← RatQ.add_mul,
                  ← RatQ.ofNat_add, ← RatQ.ofNat_add]
              have hCeq : 4 * K2 + (12 * B + 16 + 4 * K1) = C := by omega
              rw [hCeq]
            rwa [hre] at h2
          have hbound : RatQ.ofNat C * RatQ.invNat (m + 1) ≤ eps := by
            rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
                RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
            have hM : RatQ.ofNat C / eps ≤ RatQ.ofNat (m + 1) :=
              RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
            have := (RatQ.div_le_iff heps).mp hM
            rwa [RatQ.mul_comm] at this
          exact RatQ.le_trans hall (RatQ.add_le_add_left hbound _)

theorem regReal_approx_bounds (u : RegReal) (k : Nat) :
    CReal.ofRat (u.approx k - RatQ.invNat (k + 1)) ≤ CReal.mk u ∧
    CReal.mk u ≤ CReal.ofRat (u.approx k + RatQ.invNat (k + 1)) := by
  constructor
  · refine ⟨?_⟩
    change RegReal.le (RegReal.ofRat (u.approx k - RatQ.invNat (k + 1))) u
    apply RegReal.le_of_forall_eps
    intro eps heps
    let M := RatQ.ceilNat (1 / eps)
    refine ⟨M, ?_⟩
    intro m hm
    have hreg := (RatQ.abs_le_iff.mp (u.regular k m)).2
    have hinv : RatQ.invNat (m + 1) ≤ eps := by
      rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m),
          RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
      have hM : 1 / eps ≤ RatQ.ofNat (m + 1) :=
        RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
      have := (RatQ.div_le_iff heps).mp hM
      rwa [RatQ.mul_comm] at this
    have h1 := RatQ.le_trans hreg (RatQ.add_le_add_left hinv _)
    have h2 := RatQ.add_le_add_right h1 (u.approx m - RatQ.invNat (k + 1))
    have hL : (u.approx k - u.approx m) + (u.approx m - RatQ.invNat (k + 1)) =
        u.approx k - RatQ.invNat (k + 1) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.add_assoc,
          ← RatQ.add_assoc (-u.approx m), RatQ.neg_add_cancel, RatQ.zero_add]
    have hR : (RatQ.invNat (k + 1) + eps) + (u.approx m - RatQ.invNat (k + 1)) = u.approx m + eps := by
      rw [RatQ.sub_eq_add_neg, RatQ.add_comm (RatQ.invNat (k + 1)) eps, RatQ.add_assoc,
          RatQ.add_left_comm (RatQ.invNat (k + 1)), RatQ.add_neg_cancel, RatQ.add_zero, RatQ.add_comm]
    rwa [hL, hR] at h2
  · refine ⟨?_⟩
    change RegReal.le u (RegReal.ofRat (u.approx k + RatQ.invNat (k + 1)))
    apply RegReal.le_of_forall_eps
    intro eps heps
    let M := RatQ.ceilNat (1 / eps)
    refine ⟨M, ?_⟩
    intro m hm
    have hreg := (RatQ.abs_le_iff.mp (u.regular m k)).2
    have hinv : RatQ.invNat (m + 1) ≤ eps := by
      rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m),
          RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
      have hM : 1 / eps ≤ RatQ.ofNat (m + 1) :=
        RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
      have := (RatQ.div_le_iff heps).mp hM
      rwa [RatQ.mul_comm] at this
    have h1 := RatQ.le_trans hreg (RatQ.add_le_add_right hinv _)
    have h2 := RatQ.add_le_add_right h1 (u.approx k)
    rw [RatQ.sub_add_cancel] at h2
    have hR : eps + RatQ.invNat (k + 1) + u.approx k = (u.approx k + RatQ.invNat (k + 1)) + eps := by
      simp only [RatQ.add_assoc, RatQ.add_comm]
    rwa [hR] at h2

theorem neg_one_le_cosQ (x : RatQ) : CReal.ofRat (-1) ≤ cosQ x := by
  refine ⟨?_⟩
  change RegReal.le (RegReal.ofRat (-1)) (cosRegQ x)
  intro n
  have hab := (RatQ.abs_le_iff.mp (abs_cosRegQ_approx_le x n)).1
  rw [RatQ.neg_add] at hab
  have h1 := RatQ.add_le_add_right hab (RatQ.invNat (n + 1))
  rw [RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero] at h1
  have hle : RatQ.invNat (n + 1) ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1) := by
    have h12 : (1 : RatQ) ≤ RatQ.ofNat 2 := by decide
    have := RatQ.mul_le_mul_of_nonneg_right h12 (RatQ.invNat_nonneg (Nat.succ_pos n))
    rwa [RatQ.one_mul] at this
  exact RatQ.le_trans h1 (RatQ.add_le_add_left hle _)

theorem cosCReal_lipschitz_le {a b : CReal} {d : RatQ} (h0 : 0 ≤ d)
    (hab : a ≤ b) (hbd : b - a ≤ CReal.ofRat d) :
    cosCReal a - cosCReal b ≤ CReal.ofRat (3 * d) ∧
    cosCReal b - cosCReal a ≤ CReal.ofRat (3 * d) := by
  induction a using Quot.ind with
  | _ xa => induction b using Quot.ind with
    | _ xb =>
      have hab : RegReal.le xa xb := hab.raw
      have hbd : RegReal.le (RegReal.sub xb xa) (RegReal.ofRat d) := hbd.raw
      have hboth : ∀ (u v : RegReal),
          (∀ eps : RatQ, 0 < eps → ∃ N0 : Nat, ∀ m : Nat, N0 ≤ m → RatQ.abs (u.approx m - v.approx m) ≤ d + eps) →
          RegReal.le (RegReal.sub (cosRegC u) (cosRegC v)) (RegReal.ofRat (3 * d)) := by
        intro u v huv
        apply RegReal.le_of_forall_eps
        intro eps heps
        let eps4 := eps / 4
        have heps4 : 0 < eps4 := RatQ.div_pos heps (RatQ.ofNat_pos (n := 4) (by decide))
        obtain ⟨N0, hN0⟩ := huv eps4 heps4
        let M := Nat.max N0 (RatQ.ceilNat (RatQ.ofNat 20 / eps))
        refine ⟨M, ?_⟩
        intro m hm
        have hmN : N0 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
        have hmM : RatQ.ceilNat (RatQ.ofNat 20 / eps) ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm
        have hsub_app := RegReal.approx_add_sub_le (cosRegC u) (RegReal.neg (cosRegC v)) m
        have hsub_le : (RegReal.sub (cosRegC u) (cosRegC v)).approx m ≤
            ((cosRegC u).approx m - (cosRegC v).approx m) + RatQ.ofNat 3 * RatQ.invNat (m + 1) := by
          have ha := (RatQ.abs_le_iff.mp hsub_app).2
          change (RegReal.sub (cosRegC u) (cosRegC v)).approx m - ((cosRegC u).approx m + -(cosRegC v).approx m) ≤ _ at ha
          rw [← RatQ.sub_eq_add_neg] at ha
          have hb := RatQ.add_le_add_right ha ((cosRegC u).approx m - (cosRegC v).approx m)
          rwa [RatQ.sub_add_cancel, RatQ.add_comm] at hb
        let idx := 6 * m + 5
        have hidx_ge : N0 ≤ idx := by omega
        have huv_idx := hN0 idx hidx_ge
        have hlip := cosRegQ_lipschitz (u.approx idx) (v.approx idx) idx
        have hlip_le : (cosRegC u).approx m - (cosRegC v).approx m ≤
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
        have h34 : 3 * eps4 + eps4 = eps := by
          have h31 : 3 * eps4 + eps4 = 4 * eps4 := by
            have h4 : (4 : RatQ) = 3 + 1 := by decide
            rw [h4, RatQ.add_mul, RatQ.one_mul]
          rw [h31]
          change 4 * (eps / 4) = eps
          rw [RatQ.mul_comm, RatQ.div_mul_cancel _ (by decide : (4 : RatQ) ≠ 0)]
        have hcomb : (RegReal.sub (cosRegC u) (cosRegC v)).approx m ≤
            3 * d + (3 * eps4 + RatQ.ofNat 5 * RatQ.invNat (m + 1)) := by
          have hstep := RatQ.le_trans hsub_le (RatQ.add_le_add_right (RatQ.le_trans hlip_le (RatQ.add_le_add h3uv h2inv)) _)
          have hre : 3 * d + 3 * eps4 + RatQ.ofNat 2 * RatQ.invNat (m + 1) + RatQ.ofNat 3 * RatQ.invNat (m + 1) =
              3 * d + (3 * eps4 + RatQ.ofNat 5 * RatQ.invNat (m + 1)) := by
            have h23 : RatQ.ofNat 2 + RatQ.ofNat 3 = RatQ.ofNat 5 := by decide
            rw [RatQ.add_assoc (3 * d + 3 * eps4), ← RatQ.add_mul, h23, RatQ.add_assoc]
          rwa [hre] at hstep
        exact RatQ.le_trans hcomb (by rw [← h34]; exact RatQ.add_le_add_left (RatQ.add_le_add_left h5inv _) _)
      have hdiff_lim : ∀ eps : RatQ, 0 < eps → ∃ N0 : Nat, ∀ m : Nat, N0 ≤ m →
          RatQ.abs (xa.approx m - xb.approx m) ≤ d + eps := by
        intro eps heps
        let M := RatQ.ceilNat (RatQ.ofNat 5 / eps)
        refine ⟨M, ?_⟩
        intro m hm
        have h5 : RatQ.ofNat 5 * RatQ.invNat (m + 1) ≤ eps := by
          rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
              RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
          have hM : RatQ.ofNat 5 / eps ≤ RatQ.ofNat (m + 1) :=
            RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
          have := (RatQ.div_le_iff heps).mp hM
          rwa [RatQ.mul_comm] at this
        rw [RatQ.abs_le_iff]
        constructor
        · -- -(d + eps) <= xa.approx m - xb.approx m  <=>  xb.approx m - xa.approx m <= d + eps
          have hsub_app := RegReal.approx_add_sub_le xb (RegReal.neg xa) m
          have h1 := (RatQ.abs_le_iff.mp (by rwa [RatQ.abs_sub_comm] at hsub_app)).2
          change (xb.approx m + -xa.approx m) - (RegReal.sub xb xa).approx m ≤ _ at h1
          rw [← RatQ.sub_eq_add_neg] at h1
          have h2 := RatQ.add_le_add_right h1 ((RegReal.sub xb xa).approx m)
          rw [RatQ.sub_add_cancel] at h2
          have h3 := RatQ.le_trans h2 (RatQ.add_le_add_left (hbd m) _)
          change xb.approx m - xa.approx m ≤
            RatQ.ofNat 3 * RatQ.invNat (m + 1) + (d + RatQ.ofNat 2 * RatQ.invNat (m + 1)) at h3
          have hre : RatQ.ofNat 3 * RatQ.invNat (m + 1) + (d + RatQ.ofNat 2 * RatQ.invNat (m + 1)) =
              d + RatQ.ofNat 5 * RatQ.invNat (m + 1) := by
            have h32 : RatQ.ofNat 3 + RatQ.ofNat 2 = RatQ.ofNat 5 := by decide
            rw [RatQ.add_comm d, ← RatQ.add_assoc, ← RatQ.add_mul, h32, RatQ.add_comm]
          rw [hre] at h3
          have h4 := RatQ.le_trans h3 (RatQ.add_le_add_left h5 d)
          have h5' := RatQ.neg_le_neg h4
          rwa [RatQ.neg_sub] at h5'
        · -- xa.approx m - xb.approx m <= 2/(m+1) <= d + eps
          have h1 := RatQ.add_le_add_right (hab m) (-xb.approx m)
          rw [RatQ.add_comm (xb.approx m)] at h1
          change xa.approx m - xb.approx m ≤ (RatQ.ofNat 2 * RatQ.invNat (m + 1) + xb.approx m) - xb.approx m at h1
          rw [RatQ.add_sub_cancel] at h1
          have h2le5 : RatQ.ofNat 2 * RatQ.invNat (m + 1) ≤ eps :=
            RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right (by decide : RatQ.ofNat 2 ≤ RatQ.ofNat 5)
              (RatQ.invNat_nonneg (Nat.succ_pos m))) h5
          have h0d := RatQ.add_le_add h0 h2le5
          rw [RatQ.zero_add] at h0d
          exact RatQ.le_trans h1 h0d
      exact ⟨⟨hboth xa xb hdiff_lim⟩, ⟨hboth xb xa (fun eps heps => by
        obtain ⟨N0, hN0⟩ := hdiff_lim eps heps
        exact ⟨N0, fun m hm => by rw [RatQ.abs_sub_comm]; exact hN0 m hm⟩)⟩⟩

/-! ### Part 3: Strict decrease of `cosQ` on `[3/4, 8/5]` and constructive trisection -/

private theorem sinPartialQ_4_eq (x : RatQ) : sinPartialQ x 4 = x - x * x * x / 6 := by
  unfold sinPartialQ
  rw [sumN_succ, sumN_succ, sumN_succ, sumN_succ, sumN_zero, RatQ.zero_add]
  unfold sinTermQ trigCoefSin expTerm fact
  change (0 : RatQ) * _ + (1 : RatQ) * (x ^ 1 / 1) + (0 : RatQ) * _ + (-1 : RatQ) * (x ^ 3 / 6) = _
  rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.zero_add, RatQ.add_zero, RatQ.one_mul,
      RatQ.div_one, RatQ.pow_one, RatQ.pow_succ, RatQ.pow_succ, RatQ.pow_one,
      RatQ.neg_mul, RatQ.one_mul, RatQ.sub_eq_add_neg]

private theorem cosPartialQ_4_eq (x : RatQ) : cosPartialQ x 4 = 1 - x * x / 2 := by
  unfold cosPartialQ
  rw [sumN_succ, sumN_succ, sumN_succ, sumN_succ, sumN_zero, RatQ.zero_add]
  unfold cosTermQ trigCoefCos expTerm fact
  change (1 : RatQ) * (x ^ 0 / 1) + (0 : RatQ) * _ + (-1 : RatQ) * (x ^ 2 / 2) + (0 : RatQ) * _ = _
  rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.add_zero, RatQ.add_zero, RatQ.one_mul,
      RatQ.pow_zero, RatQ.div_one, RatQ.pow_succ, RatQ.pow_one,
      RatQ.neg_mul, RatQ.one_mul, RatQ.sub_eq_add_neg]

private theorem cosPartialQ_6_eq (x : RatQ) :
    cosPartialQ x 6 = 1 - x * x / 2 + x * x * x * x / 24 := by
  unfold cosPartialQ
  rw [sumN_succ, sumN_succ]
  have h4 := cosPartialQ_4_eq x
  unfold cosPartialQ at h4
  rw [h4]
  unfold cosTermQ trigCoefCos expTerm fact
  change 1 - x * x / 2 + (1 : RatQ) * (x ^ 4 / 24) + (0 : RatQ) * _ = _
  rw [RatQ.zero_mul, RatQ.add_zero, RatQ.one_mul,
      RatQ.pow_succ, RatQ.pow_succ, RatQ.pow_succ, RatQ.pow_one]

theorem cosQ_strict_decrease {a b : RatQ} (ha : (3 : RatQ) / 4 ≤ a) (hab : a ≤ b)
    (hb : b ≤ (8 : RatQ) / 5) (hw : b - a ≤ (1 : RatQ) / 4) :
    CReal.ofRat ((b - a) / 6) ≤ cosQ a - cosQ b := by
  let h := b - a
  have hh0 : 0 ≤ h := RatQ.sub_nonneg_iff.mpr hab
  have hh2 : h ≤ 2 := RatQ.le_trans hw (by decide)
  have ha0 : 0 ≤ a := RatQ.le_trans (by decide : (0 : RatQ) ≤ 3 / 4) ha
  have ha2 : a ≤ 2 := RatQ.le_trans (RatQ.le_trans hab hb) (by decide)
  have hba : b = a + h := by rw [RatQ.add_comm, RatQ.sub_add_cancel]
  -- 1) sinQ a >= 2/5
  have hsin_a : CReal.ofRat ((2 : RatQ) / 5) ≤ sinQ a := by
    have hs := sinQ_ge_partial_four_mul ha0 ha2 1
    rw [sinPartialQ_4_eq] at hs
    refine CReal.le_trans (CReal.ofRat_le_ofRat.mpr ?_) hs
    have ha_le : a ≤ 8 / 5 := RatQ.le_trans hab hb
    have hsq : a * a ≤ 64 / 25 := by
      have h85 : ((8 : RatQ) / 5) * (8 / 5) = 64 / 25 := by decide
      rw [← h85]; exact RatQ.mul_le_mul_of_nonneg ha0 ha_le ha0 ha_le
    have h6sub : (86 : RatQ) / 25 ≤ 6 - a * a := by
      have he : (86 : RatQ) / 25 = 6 - 64 / 25 := by decide
      rw [he]; exact RatQ.sub_le_sub (RatQ.le_refl 6) hsq
    have hfac : a - a * a * a / 6 = a * (6 - a * a) / 6 := by
      rw [RatQ.mul_sub a 6 (a * a), ← RatQ.div_sub_div_same, RatQ.mul_div_cancel a (by decide : (6 : RatQ) ≠ 0),
          ← RatQ.mul_assoc]
    rw [hfac, RatQ.le_div_iff (by decide : (0 : RatQ) < 6)]
    have hprod := RatQ.mul_le_mul_of_nonneg (by decide : (0 : RatQ) ≤ 3 / 4) ha
      (by decide : (0 : RatQ) ≤ 86 / 25) h6sub
    exact RatQ.le_trans (by decide : ((2 : RatQ) / 5) * 6 ≤ (3 / 4) * (86 / 25)) hprod
  -- 2) sinQ h >= (3/4) * h
  have hsin_h : CReal.ofRat ((3 : RatQ) / 4 * h) ≤ sinQ h := by
    have hs := sinQ_ge_partial_four_mul hh0 hh2 1
    rw [sinPartialQ_4_eq] at hs
    refine CReal.le_trans (CReal.ofRat_le_ofRat.mpr ?_) hs
    have hsq : h * h ≤ 1 / 16 := by
      have h14 : ((1 : RatQ) / 4) * (1 / 4) = 1 / 16 := by decide
      rw [← h14]; exact RatQ.mul_le_mul_of_nonneg hh0 hw hh0 hw
    have h6sub : (95 : RatQ) / 16 ≤ 6 - h * h := by
      have he : (95 : RatQ) / 16 = 6 - 1 / 16 := by decide
      rw [he]; exact RatQ.sub_le_sub (RatQ.le_refl 6) hsq
    have hfac : h - h * h * h / 6 = h * (6 - h * h) / 6 := by
      rw [RatQ.mul_sub h 6 (h * h), ← RatQ.div_sub_div_same, RatQ.mul_div_cancel h (by decide : (6 : RatQ) ≠ 0),
          ← RatQ.mul_assoc]
    rw [hfac, RatQ.le_div_iff (by decide : (0 : RatQ) < 6)]
    have h1 : (3 : RatQ) / 4 * h * 6 = h * ((3 : RatQ) / 4 * 6) := by
      simp only [RatQ.mul_assoc, RatQ.mul_comm]
    rw [h1]
    exact RatQ.mul_le_mul_of_nonneg_left (RatQ.le_trans (by decide : (3 : RatQ) / 4 * 6 ≤ 95 / 16) h6sub) hh0
  -- 3) 0 <= 1 - cosQ h <= h*h/2
  have h1sub_nn : (0 : CReal) ≤ 1 - cosQ h := by
    rw [creal_sub_nonneg_iff]
    have hc := cosQ_le_partial_four_mul_add_two hh0 hh2 1 (by omega)
    rw [cosPartialQ_6_eq] at hc
    refine CReal.le_trans hc (CReal.ofRat_le_ofRat.mpr ?_)
    have hsq : h * h ≤ 12 := RatQ.le_trans (RatQ.mul_le_mul_of_nonneg hh0 hh2 hh0 hh2) (by decide)
    have h4le' : h * h * h * h / 24 ≤ h * h / 2 := by
      rw [RatQ.div_le_iff (by decide : (0 : RatQ) < 24), RatQ.div_mul_eq_mul_div,
          RatQ.le_div_iff (by decide : (0 : RatQ) < 2)]
      have hL : h * h * h * h * 2 = (h * h) * (h * h * 2) := by simp only [RatQ.mul_assoc]
      have hR : h * h * 24 = (h * h) * (12 * 2) := by
        have : (24 : RatQ) = 12 * 2 := by decide
        rw [this]
      rw [hL, hR]
      exact RatQ.mul_le_mul_of_nonneg_left
        (RatQ.mul_le_mul_of_nonneg_right hsq (by decide : (0 : RatQ) ≤ 2)) (RatQ.sq_nonneg h)
    have hstep := RatQ.add_le_add_left h4le' (1 - h * h / 2)
    rwa [RatQ.sub_add_cancel] at hstep
  have h1sub_le : 1 - cosQ h ≤ CReal.ofRat (h * h / 2) := by
    have hc := cosQ_ge_partial_four_mul hh0 hh2 1 (by omega)
    rw [cosPartialQ_4_eq] at hc
    have h1 := creal_sub_le_sub (CReal.le_refl (1 : CReal)) hc
    have h2 : (1 : CReal) - CReal.ofRat (1 - h * h / 2) = CReal.ofRat (h * h / 2) := by
      change CReal.ofRat 1 - CReal.ofRat (1 - h * h / 2) = CReal.ofRat (h * h / 2)
      rw [← CReal.ofRat_sub]
      apply congrArg CReal.ofRat
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg,
          ← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]
    rwa [h2] at h1
  -- 4) -(h*h/2) <= cosQ a * (1 - cosQ h)
  have hcos_term : CReal.ofRat (-(h * h / 2)) ≤ cosQ a * (1 - cosQ h) := by
    have h1ca : (0 : CReal) ≤ 1 + cosQ a := by
      have hn := neg_one_le_cosQ a
      have h1 := creal_add_le_add (CReal.le_refl (1 : CReal)) hn
      have hz : (1 : CReal) + CReal.ofRat (-1) = 0 := by
        change CReal.ofRat 1 + CReal.ofRat (-1) = CReal.ofRat 0
        rw [← CReal.ofRat_add, RatQ.add_neg_cancel]
      rwa [hz] at h1
    have hmul0 : (0 : CReal) ≤ (1 + cosQ a) * (1 - cosQ h) := by
      have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h1ca (CReal.le_refl 0) h1sub_nn
      rwa [CReal.zero_mul] at this
    rw [CReal.add_mul, CReal.one_mul] at hmul0
    have hneg1 : -(1 - cosQ h) ≤ cosQ a * (1 - cosQ h) := by
      have hadd := creal_add_le_add hmul0 (CReal.le_refl (-(1 - cosQ h)))
      rw [CReal.zero_add, CReal.add_comm (1 - cosQ h), CReal.add_assoc,
          CReal.add_neg_cancel, CReal.add_zero] at hadd
      exact hadd
    have hneg2 : CReal.ofRat (-(h * h / 2)) ≤ -(1 - cosQ h) := by
      rw [CReal.ofRat_neg]; exact creal_neg_le_neg h1sub_le
    exact CReal.le_trans hneg2 hneg1
  -- 5) Combine via cosQ a - cosQ (a + h) = cosQ a * (1 - cosQ h) + sinQ a * sinQ h
  have hident : cosQ a - cosQ b = cosQ a * (1 - cosQ h) + sinQ a * sinQ h := by
    rw [hba, cosQ_add]
    rw [CReal.mul_sub, CReal.mul_one, CReal.sub_eq_add_neg, CReal.sub_eq_add_neg,
        CReal.sub_eq_add_neg, CReal.neg_add, CReal.neg_neg]
    simp only [CReal.add_assoc]
  have hsin_prod : CReal.ofRat ((2 : RatQ) / 5 * ((3 : RatQ) / 4 * h)) ≤ sinQ a * sinQ h := by
    rw [CReal.ofRat_mul]
    exact creal_mul_le_mul_of_nonneg
      (CReal.ofRat_le_ofRat.mpr (by decide)) hsin_a
      (CReal.ofRat_le_ofRat.mpr (RatQ.mul_nonneg (by decide) hh0)) hsin_h
  have hsum := creal_add_le_add hcos_term hsin_prod
  rw [← hident, ← CReal.ofRat_add] at hsum
  refine CReal.le_trans (CReal.ofRat_le_ofRat.mpr ?_) hsum
  -- Show h / 6 <= -(h*h/2) + (2/5)*(3/4*h) = h * (3/10 - h/2)
  have hrhs_eq : -(h * h / 2) + (2 : RatQ) / 5 * (3 / 4 * h) = h * ((3 : RatQ) / 10 - h / 2) := by
    have h2534 : (2 : RatQ) / 5 * (3 / 4 * h) = h * (3 / 10) := by
      rw [← RatQ.mul_assoc, RatQ.mul_comm _ h]
      apply congrArg (fun z => h * z); decide
    have hneg : -(h * h / 2) = -(h * (h / 2)) := by rw [RatQ.mul_div_assoc]
    rw [h2534, hneg, RatQ.add_comm, ← RatQ.sub_eq_add_neg, ← RatQ.mul_sub]
  rw [hrhs_eq]
  have h16 : h / 6 = h * (1 / 6) := by
    change h * RatQ.inv 6 = h * (1 * RatQ.inv 6); rw [RatQ.one_mul]
  rw [h16]
  have hge : (1 : RatQ) / 6 ≤ 3 / 10 - h / 2 := by
    have hh2_le : h / 2 ≤ 1 / 8 := by
      have hdiv := RatQ.div_le_div_of_nonneg_right hw (by decide : (0 : RatQ) < 2)
      have he : (1 : RatQ) / 4 / 2 = 1 / 8 := by decide
      rwa [he] at hdiv
    have h1 := RatQ.sub_le_sub (RatQ.le_refl ((3 : RatQ) / 10)) hh2_le
    exact RatQ.le_trans (by decide : (1 : RatQ) / 6 ≤ 3 / 10 - 1 / 8) h1
  exact RatQ.mul_le_mul_of_nonneg_left hge hh0

/-! ### Part 4: Decidable Constructive Trisection Root Finder -/

structure TrisectBox (target : RatQ) where
  lo     : RatQ
  hi     : RatQ
  lo_ge  : (3 : RatQ) / 4 ≤ lo
  valid  : lo ≤ hi
  hi_le  : hi ≤ (8 : RatQ) / 5
  w_le   : hi - lo ≤ (1 : RatQ) / 4
  cos_lo : CReal.ofRat target ≤ cosQ lo
  cos_hi : cosQ hi ≤ CReal.ofRat target

def trisectStep {target : RatQ} (B : TrisectBox target) : TrisectBox target :=
  let w := B.hi - B.lo
  let m1 := (2 * B.lo + B.hi) / 3
  let m2 := (B.lo + 2 * B.hi) / 3
  let δ := w / 72
  let k := RatQ.ceilNat (1 / δ)
  let c1 := (cosRegQ m1).approx k
  let c2 := (cosRegQ m2).approx k
  if hdec : 2 * target ≤ c1 + c2 then
    { lo := m1
      hi := B.hi
      lo_ge := by
        have hm1_ge : B.lo ≤ m1 := by
          dsimp only [m1]
          rw [RatQ.le_div_iff (by decide : (0 : RatQ) < 3)]
          have h3 : B.lo * 3 = 2 * B.lo + B.lo := by
            have : (3 : RatQ) = 2 + 1 := by decide
            rw [RatQ.mul_comm, this, RatQ.add_mul, RatQ.one_mul]
          rw [h3]; exact RatQ.add_le_add_left B.valid _
        exact RatQ.le_trans B.lo_ge hm1_ge
      valid := by
        dsimp only [m1]
        rw [RatQ.div_le_iff (by decide : (0 : RatQ) < 3)]
        have h3 : B.hi * 3 = 2 * B.hi + B.hi := by
          have : (3 : RatQ) = 2 + 1 := by decide
          rw [RatQ.mul_comm, this, RatQ.add_mul, RatQ.one_mul]
        rw [h3]
        exact RatQ.add_le_add_right (RatQ.mul_le_mul_of_nonneg_left B.valid (by decide : (0 : RatQ) ≤ 2)) _
      hi_le := B.hi_le
      w_le := by
        have hw : B.hi - m1 = 2 * w / 3 := by
          dsimp only [m1, w]
          have h3 : (3 * B.hi) / 3 = B.hi := by
            rw [RatQ.mul_comm, RatQ.mul_div_cancel _ (by decide : (3 : RatQ) ≠ 0)]
          calc B.hi - (2 * B.lo + B.hi) / 3
              = (3 * B.hi) / 3 - (2 * B.lo + B.hi) / 3 := by rw [h3]
            _ = (3 * B.hi - (2 * B.lo + B.hi)) / 3 := RatQ.div_sub_div_same _ _ _
            _ = 2 * (B.hi - B.lo) / 3 := by
                apply congrArg (fun z => z / 3)
                have h32 : (3 : RatQ) = 2 + 1 := by decide
                rw [h32, RatQ.add_mul, RatQ.one_mul, RatQ.mul_sub, RatQ.sub_eq_add_neg,
                    RatQ.sub_eq_add_neg, RatQ.neg_add]
                calc 2 * B.hi + B.hi + (-(2 * B.lo) + -B.hi)
                    = 2 * B.hi + -(2 * B.lo) + (B.hi + -B.hi) := by
                        simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
                  _ = 2 * B.hi + -(2 * B.lo) := by rw [RatQ.add_neg_cancel, RatQ.add_zero]
        rw [hw]
        have h1 := RatQ.div_le_div_of_nonneg_right
          (RatQ.mul_le_mul_of_nonneg_left B.w_le (by decide : (0 : RatQ) ≤ 2))
          (by decide : (0 : RatQ) < 3)
        exact RatQ.le_trans h1 (by decide)
      cos_lo := by
        by_cases hw0 : w = 0
        · have heq : B.hi = B.lo := by
            calc B.hi = w + B.lo := (RatQ.sub_add_cancel _ _).symm
              _ = 0 + B.lo := by rw [hw0]
              _ = B.lo := RatQ.zero_add _
          have hm1 : m1 = B.lo := by
            change (2 * B.lo + B.hi) / 3 = B.lo
            rw [heq]
            have h3 : 2 * B.lo + B.lo = B.lo * 3 := by
              have : (3 : RatQ) = 2 + 1 := by decide
              rw [RatQ.mul_comm B.lo 3, this, RatQ.add_mul, RatQ.one_mul]
            rw [h3, RatQ.mul_div_cancel _ (by decide : (3 : RatQ) ≠ 0)]
          rw [hm1]; exact B.cos_lo
        · have hw_pos : 0 < w := by
            rw [RatQ.lt_iff_le_not_le]
            exact ⟨RatQ.sub_nonneg_iff.mpr B.valid, fun hle => hw0 (RatQ.le_antisymm hle (RatQ.sub_nonneg_iff.mpr B.valid))⟩
          have hδ_pos : 0 < δ := RatQ.div_pos hw_pos (by decide : (0 : RatQ) < 72)
          have hinv_le : RatQ.invNat (k + 1) ≤ δ := by
            rw [RatQ.invNat_eq_one_div (k + 1) (Nat.succ_pos k),
                RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos k))]
            have hM : 1 / δ ≤ RatQ.ofNat (k + 1) :=
              RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (Nat.le_succ k))
            have := (RatQ.div_le_iff hδ_pos).mp hM
            rwa [RatQ.mul_comm] at this
          have hm1_ge : (3 : RatQ) / 4 ≤ m1 := by
            refine RatQ.le_trans B.lo_ge ?_
            dsimp only [m1]
            rw [RatQ.le_div_iff (by decide : (0 : RatQ) < 3)]
            have h3 : B.lo * 3 = 2 * B.lo + B.lo := by
              have : (3 : RatQ) = 2 + 1 := by decide
              rw [RatQ.mul_comm, this, RatQ.add_mul, RatQ.one_mul]
            rw [h3]; exact RatQ.add_le_add_left B.valid _
          have hm2_le : m2 ≤ (8 : RatQ) / 5 := by
            refine RatQ.le_trans ?_ B.hi_le
            dsimp only [m2]
            rw [RatQ.div_le_iff (by decide : (0 : RatQ) < 3)]
            have h3 : B.hi * 3 = B.hi + 2 * B.hi := by
              have : (3 : RatQ) = 1 + 2 := by decide
              rw [RatQ.mul_comm, this, RatQ.add_mul, RatQ.one_mul]
            rw [h3]; exact RatQ.add_le_add_right B.valid _
          have hm2_sub_m1 : m2 - m1 = w / 3 := by
            change (B.lo + 2 * B.hi) / 3 - (2 * B.lo + B.hi) / 3 = (B.hi - B.lo) / 3
            rw [RatQ.div_sub_div_same]
            apply congrArg (fun z => z / 3)
            have h2 : (2 : RatQ) = 1 + 1 := by decide
            rw [h2, RatQ.add_mul, RatQ.add_mul, RatQ.one_mul, RatQ.one_mul]
            calc (B.lo + (B.hi + B.hi)) - ((B.lo + B.lo) + B.hi)
                = ((B.hi - B.lo) + ((B.lo + B.lo) + B.hi)) - ((B.lo + B.lo) + B.hi) := by
                    apply congrArg (fun z => z - ((B.lo + B.lo) + B.hi))
                    rw [RatQ.sub_eq_add_neg]
                    have hc : B.hi + -B.lo + (B.lo + B.lo + B.hi) =
                        B.hi + (-B.lo + B.lo) + (B.lo + B.hi) := by simp only [RatQ.add_assoc]
                    rw [hc, RatQ.neg_add_cancel, RatQ.add_zero]
                    simp only [RatQ.add_left_comm]
              _ = B.hi - B.lo := RatQ.add_sub_cancel _ _
          have hm1_le_m2 : m1 ≤ m2 := RatQ.sub_nonneg_iff.mp (by
            rw [hm2_sub_m1]; exact RatQ.div_nonneg (RatQ.le_of_lt hw_pos) (by decide : (0 : RatQ) < 3))
          have hmw : m2 - m1 ≤ (1 : RatQ) / 4 := by
            rw [hm2_sub_m1]
            exact RatQ.le_trans (RatQ.div_le_div_of_nonneg_right B.w_le (by decide : (0 : RatQ) < 3))
              (by decide)
          have hdrop := cosQ_strict_decrease hm1_ge hm1_le_m2 hm2_le hmw
          rw [hm2_sub_m1] at hdrop
          have h4δ : w / 3 / 6 = 4 * δ := by
            change w / 3 / 6 = 4 * (w / 72)
            have h18 : (1 : RatQ) / 3 / 6 = 4 / 72 := by decide
            have hL : w / 3 / 6 = w * ((1 : RatQ) / 3 / 6) := by
              change (w * RatQ.inv 3) * RatQ.inv 6 = w * ((1 * RatQ.inv 3) * RatQ.inv 6)
              rw [RatQ.one_mul, RatQ.mul_assoc]
            have hR : 4 * (w / 72) = w * (4 / 72) := by
              rw [← RatQ.mul_div_assoc, RatQ.mul_comm 4 w, RatQ.mul_div_assoc]
            rw [hL, hR, h18]
          rw [h4δ] at hdrop
          have hb1 := (regReal_approx_bounds (cosRegQ m1) k).2
          have hb2 := (regReal_approx_bounds (cosRegQ m2) k).1
          have hc1_up : cosQ m1 ≤ CReal.ofRat (c1 + δ) :=
            CReal.le_trans hb1 (CReal.ofRat_le_ofRat.mpr (RatQ.add_le_add_left hinv_le c1))
          have hc2_lo : CReal.ofRat (c2 - δ) ≤ cosQ m2 :=
            CReal.le_trans (CReal.ofRat_le_ofRat.mpr (RatQ.sub_le_sub (RatQ.le_refl c2) hinv_le)) hb2
          have hdiff_c : 4 * δ ≤ (c1 + δ) - (c2 - δ) := by
            rw [← CReal.ofRat_le_ofRat, CReal.ofRat_sub]
            exact CReal.le_trans hdrop (creal_sub_le_sub hc1_up hc2_lo)
          have hc12 : 2 * δ ≤ c1 - c2 := by
            have hre : (c1 + δ) - (c2 - δ) = (c1 - c2) + 2 * δ := by
              have h2 : (2 : RatQ) = 1 + 1 := by decide
              rw [h2, RatQ.add_mul, RatQ.one_mul, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
                  RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
              simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
            rw [hre] at hdiff_c
            have h42 : 4 * δ = 2 * δ + 2 * δ := by
              have h4 : (4 : RatQ) = 2 + 2 := by decide
              rw [h4, RatQ.add_mul]
            rw [h42] at hdiff_c
            have h := RatQ.add_le_add_right hdiff_c (-(2 * δ))
            rwa [RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero,
                 RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero] at h
          have hc1_ge : target + δ ≤ c1 := by
            have hsum := RatQ.add_le_add hdec hc12
            have h2c1 : (c1 + c2) + (c1 - c2) = 2 * c1 := by
              have h2 : (2 : RatQ) = 1 + 1 := by decide
              rw [h2, RatQ.add_mul, RatQ.one_mul, RatQ.sub_eq_add_neg]
              calc c1 + c2 + (c1 + -c2)
                  = c1 + c1 + (c2 + -c2) := by simp only [RatQ.add_assoc, RatQ.add_left_comm]
                _ = c1 + c1 := by rw [RatQ.add_neg_cancel, RatQ.add_zero]
            have h2td : 2 * target + 2 * δ = 2 * (target + δ) := (RatQ.mul_add 2 target δ).symm
            rw [h2c1, h2td] at hsum
            have hdiv := RatQ.div_le_div_of_nonneg_right hsum (by decide : (0 : RatQ) < 2)
            rw [RatQ.mul_comm 2 (target + δ), RatQ.mul_div_cancel _ (by decide : (2 : RatQ) ≠ 0),
                RatQ.mul_comm 2 c1, RatQ.mul_div_cancel _ (by decide : (2 : RatQ) ≠ 0)] at hdiv
            exact hdiv
          have hlo1 := (regReal_approx_bounds (cosRegQ m1) k).1
          have htarget_le : target ≤ c1 - RatQ.invNat (k + 1) := by
            have h1 := RatQ.sub_le_sub hc1_ge hinv_le
            have h2 : target + δ - δ = target := RatQ.add_sub_cancel target δ
            rwa [h2] at h1
          exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr htarget_le) hlo1
      cos_hi := B.cos_hi }
  else
    { lo := B.lo
      hi := m2
      lo_ge := B.lo_ge
      valid := by
        dsimp only [m2]
        rw [RatQ.le_div_iff (by decide : (0 : RatQ) < 3)]
        have h3 : B.lo * 3 = B.lo + 2 * B.lo := by
          have : (3 : RatQ) = 1 + 2 := by decide
          rw [RatQ.mul_comm, this, RatQ.add_mul, RatQ.one_mul]
        rw [h3]
        exact RatQ.add_le_add_left (RatQ.mul_le_mul_of_nonneg_left B.valid (by decide : (0 : RatQ) ≤ 2)) _
      hi_le := by
        refine RatQ.le_trans ?_ B.hi_le
        dsimp only [m2]
        rw [RatQ.div_le_iff (by decide : (0 : RatQ) < 3)]
        have h3 : B.hi * 3 = B.hi + 2 * B.hi := by
          have : (3 : RatQ) = 1 + 2 := by decide
          rw [RatQ.mul_comm, this, RatQ.add_mul, RatQ.one_mul]
        rw [h3]; exact RatQ.add_le_add_right B.valid _
      w_le := by
        have hw : m2 - B.lo = 2 * w / 3 := by
          dsimp only [m2, w]
          have h3 : (3 * B.lo) / 3 = B.lo := by
            rw [RatQ.mul_comm, RatQ.mul_div_cancel _ (by decide : (3 : RatQ) ≠ 0)]
          calc (B.lo + 2 * B.hi) / 3 - B.lo
              = (B.lo + 2 * B.hi) / 3 - (3 * B.lo) / 3 := by rw [h3]
            _ = (B.lo + 2 * B.hi - 3 * B.lo) / 3 := RatQ.div_sub_div_same _ _ _
            _ = 2 * (B.hi - B.lo) / 3 := by
                apply congrArg (fun z => z / 3)
                have h32 : (3 : RatQ) = 1 + 2 := by decide
                rw [h32, RatQ.add_mul, RatQ.one_mul, RatQ.mul_sub, RatQ.sub_eq_add_neg,
                    RatQ.sub_eq_add_neg, RatQ.neg_add]
                calc B.lo + 2 * B.hi + (-B.lo + -(2 * B.lo))
                    = 2 * B.hi + -(2 * B.lo) + (B.lo + -B.lo) := by
                        simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
                  _ = 2 * B.hi + -(2 * B.lo) := by rw [RatQ.add_neg_cancel, RatQ.add_zero]
        rw [hw]
        have h1 := RatQ.div_le_div_of_nonneg_right
          (RatQ.mul_le_mul_of_nonneg_left B.w_le (by decide : (0 : RatQ) ≤ 2))
          (by decide : (0 : RatQ) < 3)
        exact RatQ.le_trans h1 (by decide)
      cos_lo := B.cos_lo
      cos_hi := by
        have hlt_c : c1 + c2 ≤ 2 * target := by
          rcases RatQ.le_total (2 * target) (c1 + c2) with h | h
          · exact absurd h hdec
          · exact h
        by_cases hw0 : w = 0
        · have heq : B.hi = B.lo := by
            calc B.hi = w + B.lo := (RatQ.sub_add_cancel _ _).symm
              _ = 0 + B.lo := by rw [hw0]
              _ = B.lo := RatQ.zero_add _
          have hm2 : m2 = B.hi := by
            change (B.lo + 2 * B.hi) / 3 = B.hi
            rw [← heq]
            have h3 : B.hi + 2 * B.hi = B.hi * 3 := by
              have : (3 : RatQ) = 1 + 2 := by decide
              rw [RatQ.mul_comm B.hi 3, this, RatQ.add_mul, RatQ.one_mul]
            rw [h3, RatQ.mul_div_cancel _ (by decide : (3 : RatQ) ≠ 0)]
          rw [hm2]; exact B.cos_hi
        · have hw_pos : 0 < w := by
            rw [RatQ.lt_iff_le_not_le]
            exact ⟨RatQ.sub_nonneg_iff.mpr B.valid, fun hle => hw0 (RatQ.le_antisymm hle (RatQ.sub_nonneg_iff.mpr B.valid))⟩
          have hδ_pos : 0 < δ := RatQ.div_pos hw_pos (by decide : (0 : RatQ) < 72)
          have hinv_le : RatQ.invNat (k + 1) ≤ δ := by
            rw [RatQ.invNat_eq_one_div (k + 1) (Nat.succ_pos k),
                RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos k))]
            have hM : 1 / δ ≤ RatQ.ofNat (k + 1) :=
              RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (Nat.le_succ k))
            have := (RatQ.div_le_iff hδ_pos).mp hM
            rwa [RatQ.mul_comm] at this
          have hm1_ge : (3 : RatQ) / 4 ≤ m1 := by
            refine RatQ.le_trans B.lo_ge ?_
            dsimp only [m1]
            rw [RatQ.le_div_iff (by decide : (0 : RatQ) < 3)]
            have h3 : B.lo * 3 = 2 * B.lo + B.lo := by
              have : (3 : RatQ) = 2 + 1 := by decide
              rw [RatQ.mul_comm, this, RatQ.add_mul, RatQ.one_mul]
            rw [h3]; exact RatQ.add_le_add_left B.valid _
          have hm2_le : m2 ≤ (8 : RatQ) / 5 := by
            refine RatQ.le_trans ?_ B.hi_le
            dsimp only [m2]
            rw [RatQ.div_le_iff (by decide : (0 : RatQ) < 3)]
            have h3 : B.hi * 3 = B.hi + 2 * B.hi := by
              have : (3 : RatQ) = 1 + 2 := by decide
              rw [RatQ.mul_comm, this, RatQ.add_mul, RatQ.one_mul]
            rw [h3]; exact RatQ.add_le_add_right B.valid _
          have hm2_sub_m1 : m2 - m1 = w / 3 := by
            change (B.lo + 2 * B.hi) / 3 - (2 * B.lo + B.hi) / 3 = (B.hi - B.lo) / 3
            rw [RatQ.div_sub_div_same]
            apply congrArg (fun z => z / 3)
            have h2 : (2 : RatQ) = 1 + 1 := by decide
            rw [h2, RatQ.add_mul, RatQ.add_mul, RatQ.one_mul, RatQ.one_mul]
            calc (B.lo + (B.hi + B.hi)) - ((B.lo + B.lo) + B.hi)
                = ((B.hi - B.lo) + ((B.lo + B.lo) + B.hi)) - ((B.lo + B.lo) + B.hi) := by
                    apply congrArg (fun z => z - ((B.lo + B.lo) + B.hi))
                    rw [RatQ.sub_eq_add_neg]
                    have hc : B.hi + -B.lo + (B.lo + B.lo + B.hi) =
                        B.hi + (-B.lo + B.lo) + (B.lo + B.hi) := by simp only [RatQ.add_assoc]
                    rw [hc, RatQ.neg_add_cancel, RatQ.add_zero]
                    simp only [RatQ.add_left_comm]
              _ = B.hi - B.lo := RatQ.add_sub_cancel _ _
          have hm1_le_m2 : m1 ≤ m2 := RatQ.sub_nonneg_iff.mp (by
            rw [hm2_sub_m1]; exact RatQ.div_nonneg (RatQ.le_of_lt hw_pos) (by decide : (0 : RatQ) < 3))
          have hmw : m2 - m1 ≤ (1 : RatQ) / 4 := by
            rw [hm2_sub_m1]
            exact RatQ.le_trans (RatQ.div_le_div_of_nonneg_right B.w_le (by decide : (0 : RatQ) < 3))
              (by decide)
          have hdrop := cosQ_strict_decrease hm1_ge hm1_le_m2 hm2_le hmw
          rw [hm2_sub_m1] at hdrop
          have h4δ : w / 3 / 6 = 4 * δ := by
            change w / 3 / 6 = 4 * (w / 72)
            have h18 : (1 : RatQ) / 3 / 6 = 4 / 72 := by decide
            have hL : w / 3 / 6 = w * ((1 : RatQ) / 3 / 6) := by
              change (w * RatQ.inv 3) * RatQ.inv 6 = w * ((1 * RatQ.inv 3) * RatQ.inv 6)
              rw [RatQ.one_mul, RatQ.mul_assoc]
            have hR : 4 * (w / 72) = w * (4 / 72) := by
              rw [← RatQ.mul_div_assoc, RatQ.mul_comm 4 w, RatQ.mul_div_assoc]
            rw [hL, hR, h18]
          rw [h4δ] at hdrop
          have hb1 := (regReal_approx_bounds (cosRegQ m1) k).2
          have hb2 := (regReal_approx_bounds (cosRegQ m2) k).1
          have hc1_up : cosQ m1 ≤ CReal.ofRat (c1 + δ) :=
            CReal.le_trans hb1 (CReal.ofRat_le_ofRat.mpr (RatQ.add_le_add_left hinv_le c1))
          have hc2_lo : CReal.ofRat (c2 - δ) ≤ cosQ m2 :=
            CReal.le_trans (CReal.ofRat_le_ofRat.mpr (RatQ.sub_le_sub (RatQ.le_refl c2) hinv_le)) hb2
          have hdiff_c : 4 * δ ≤ (c1 + δ) - (c2 - δ) := by
            rw [← CReal.ofRat_le_ofRat, CReal.ofRat_sub]
            exact CReal.le_trans hdrop (creal_sub_le_sub hc1_up hc2_lo)
          have hc12 : 2 * δ ≤ c1 - c2 := by
            have hre : (c1 + δ) - (c2 - δ) = (c1 - c2) + 2 * δ := by
              have h2 : (2 : RatQ) = 1 + 1 := by decide
              rw [h2, RatQ.add_mul, RatQ.one_mul, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
                  RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
              simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
            rw [hre] at hdiff_c
            have h42 : 4 * δ = 2 * δ + 2 * δ := by
              have h4 : (4 : RatQ) = 2 + 2 := by decide
              rw [h4, RatQ.add_mul]
            rw [h42] at hdiff_c
            have h := RatQ.add_le_add_right hdiff_c (-(2 * δ))
            rwa [RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero,
                 RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero] at h
          have hc2_le : c2 + δ ≤ target := by
            have hsub := RatQ.sub_le_sub hlt_c hc12
            have h2c2 : (c1 + c2) - (c1 - c2) = 2 * c2 := by
              have h2 : (2 : RatQ) = 1 + 1 := by decide
              calc (c1 + c2) - (c1 - c2)
                  = (c1 + c2) + (-c1 + c2) := by
                      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
                _ = (c1 + -c1) + (c2 + c2) := by
                      simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
                _ = 2 * c2 := by rw [RatQ.add_neg_cancel, RatQ.zero_add, h2, RatQ.add_mul, RatQ.one_mul]
            have h2td : 2 * target - 2 * δ = 2 * (target - δ) := (RatQ.mul_sub 2 target δ).symm
            rw [h2c2, h2td] at hsub
            have hdiv := RatQ.div_le_div_of_nonneg_right hsub (by decide : (0 : RatQ) < 2)
            rw [RatQ.mul_comm 2 c2, RatQ.mul_div_cancel _ (by decide : (2 : RatQ) ≠ 0),
                RatQ.mul_comm 2 (target - δ), RatQ.mul_div_cancel _ (by decide : (2 : RatQ) ≠ 0)] at hdiv
            have := RatQ.add_le_add_right hdiv δ
            rwa [RatQ.sub_add_cancel] at this
          have hhi2 := (regReal_approx_bounds (cosRegQ m2) k).2
          have hle_t : c2 + RatQ.invNat (k + 1) ≤ target :=
            RatQ.le_trans (RatQ.add_le_add_left hinv_le c2) hc2_le
          exact CReal.le_trans hhi2 (CReal.ofRat_le_ofRat.mpr hle_t) }

def trisectIter {target : RatQ} (B0 : TrisectBox target) : Nat → TrisectBox target
  | 0 => B0
  | n + 1 => trisectStep (trisectIter B0 n)

theorem trisectStep_nested {target : RatQ} (B : TrisectBox target) :
    B.lo ≤ (trisectStep B).lo ∧ (trisectStep B).hi ≤ B.hi := by
  unfold trisectStep
  dsimp only
  split
  · refine ⟨?_, RatQ.le_refl B.hi⟩
    rw [RatQ.le_div_iff (by decide : (0 : RatQ) < 3)]
    have h3 : B.lo * 3 = 2 * B.lo + B.lo := by
      have : (3 : RatQ) = 2 + 1 := by decide
      rw [RatQ.mul_comm, this, RatQ.add_mul, RatQ.one_mul]
    rw [h3]; exact RatQ.add_le_add_left B.valid _
  · refine ⟨RatQ.le_refl B.lo, ?_⟩
    rw [RatQ.div_le_iff (by decide : (0 : RatQ) < 3)]
    have h3 : B.hi * 3 = B.hi + 2 * B.hi := by
      have : (3 : RatQ) = 1 + 2 := by decide
      rw [RatQ.mul_comm, this, RatQ.add_mul, RatQ.one_mul]
    rw [h3]; exact RatQ.add_le_add_right B.valid _

theorem trisectStep_width {target : RatQ} (B : TrisectBox target) :
    (trisectStep B).hi - (trisectStep B).lo = (2 : RatQ) / 3 * (B.hi - B.lo) := by
  unfold trisectStep
  dsimp only
  split
  · have h3 : (3 * B.hi) / 3 = B.hi := by
      rw [RatQ.mul_comm, RatQ.mul_div_cancel _ (by decide : (3 : RatQ) ≠ 0)]
    rw [RatQ.div_mul_eq_mul_div]
    calc B.hi - (2 * B.lo + B.hi) / 3
        = (3 * B.hi) / 3 - (2 * B.lo + B.hi) / 3 := by rw [h3]
      _ = (3 * B.hi - (2 * B.lo + B.hi)) / 3 := RatQ.div_sub_div_same _ _ _
      _ = 2 * (B.hi - B.lo) / 3 := by
          apply congrArg (fun z => z / 3)
          have h32 : (3 : RatQ) = 2 + 1 := by decide
          rw [h32, RatQ.add_mul, RatQ.one_mul, RatQ.mul_sub, RatQ.sub_eq_add_neg,
              RatQ.sub_eq_add_neg, RatQ.neg_add]
          calc 2 * B.hi + B.hi + (-(2 * B.lo) + -B.hi)
              = 2 * B.hi + -(2 * B.lo) + (B.hi + -B.hi) := by
                  simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
            _ = 2 * B.hi + -(2 * B.lo) := by rw [RatQ.add_neg_cancel, RatQ.add_zero]
  · have h3 : (3 * B.lo) / 3 = B.lo := by
      rw [RatQ.mul_comm, RatQ.mul_div_cancel _ (by decide : (3 : RatQ) ≠ 0)]
    rw [RatQ.div_mul_eq_mul_div]
    calc (B.lo + 2 * B.hi) / 3 - B.lo
        = (B.lo + 2 * B.hi) / 3 - (3 * B.lo) / 3 := by rw [h3]
      _ = (B.lo + 2 * B.hi - 3 * B.lo) / 3 := RatQ.div_sub_div_same _ _ _
      _ = 2 * (B.hi - B.lo) / 3 := by
          apply congrArg (fun z => z / 3)
          have h32 : (3 : RatQ) = 1 + 2 := by decide
          rw [h32, RatQ.add_mul, RatQ.one_mul, RatQ.mul_sub, RatQ.sub_eq_add_neg,
              RatQ.sub_eq_add_neg, RatQ.neg_add]
          calc B.lo + 2 * B.hi + (-B.lo + -(2 * B.lo))
              = 2 * B.hi + -(2 * B.lo) + (B.lo + -B.lo) := by
                  simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
            _ = 2 * B.hi + -(2 * B.lo) := by rw [RatQ.add_neg_cancel, RatQ.add_zero]

theorem trisectIter_width {target : RatQ} (B0 : TrisectBox target) : ∀ n : Nat,
    (trisectIter B0 n).hi - (trisectIter B0 n).lo = ((2 : RatQ) / 3) ^ n * (B0.hi - B0.lo)
  | 0 => by rw [RatQ.pow_zero, RatQ.one_mul]; rfl
  | n + 1 => by
    change (trisectStep (trisectIter B0 n)).hi - (trisectStep (trisectIter B0 n)).lo = _
    rw [trisectStep_width, trisectIter_width B0 n, ← RatQ.mul_assoc, RatQ.pow_succ, RatQ.mul_comm _ ((2 : RatQ) / 3)]

def trisectTower {target : RatQ} (B0 : TrisectBox target) : NestedTower where
  iv k := ⟨(trisectIter B0 (2 * k)).lo, (trisectIter B0 (2 * k)).hi, (trisectIter B0 (2 * k)).valid⟩
  nested k := by
    have h1 := trisectStep_nested (trisectIter B0 (2 * k))
    have h2 := trisectStep_nested (trisectIter B0 (2 * k + 1))
    have he : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    change (trisectIter B0 (2 * k)).lo ≤ (trisectIter B0 (2 * (k + 1))).lo ∧
      (trisectIter B0 (2 * (k + 1))).hi ≤ (trisectIter B0 (2 * k)).hi
    rw [he]
    exact ⟨RatQ.le_trans h1.1 h2.1, RatQ.le_trans h2.2 h1.2⟩
  width_bound k := by
    change (trisectIter B0 (2 * k)).hi - (trisectIter B0 (2 * k)).lo ≤ RatQ.invNat (k + 1)
    rw [trisectIter_width]
    have hpow : ((2 : RatQ) / 3) ^ (2 * k) ≤ 1 / RatQ.ofNat (2 ^ k) := by
      induction k with
      | zero =>
        rw [Nat.mul_zero, RatQ.pow_zero, Nat.pow_zero]
        have : (1 : RatQ) / RatQ.ofNat 1 = 1 := RatQ.div_one 1
        rw [this]; exact RatQ.le_refl 1
      | succ k ih =>
        have he : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [he, RatQ.pow_succ, RatQ.pow_succ, RatQ.mul_assoc]
        have h49 : ((2 : RatQ) / 3) * (2 / 3) ≤ 1 / 2 := by decide
        have hnn : 0 ≤ ((2 : RatQ) / 3) ^ (2 * k) := by
          clear ih
          induction (2 * k) with
          | zero => rw [RatQ.pow_zero]; exact RatQ.ofNat_nonneg 1
          | succ m ihm => rw [RatQ.pow_succ]; exact RatQ.mul_nonneg ihm (by decide)
        have h1 := RatQ.mul_le_mul_of_nonneg hnn ih (by decide) h49
        have hdiv : 1 / RatQ.ofNat (2 ^ k) * (1 / 2) = 1 / RatQ.ofNat (2 ^ (k + 1)) := by
          have h2k : RatQ.ofNat (2 ^ k) ≠ 0 := RatQ.ofNat_ne_zero (Nat.ne_of_gt (Nat.pow_pos (by omega)))
          have h2ne : (2 : RatQ) ≠ 0 := RatQ.ofNat_ne_zero (n := 2) (by decide)
          rw [RatQ.div_mul_div _ _ _ _ h2k h2ne, RatQ.one_mul, Nat.pow_succ, RatQ.ofNat_mul]; rfl
        rwa [hdiv] at h1
    have hle1 : B0.hi - B0.lo ≤ 1 := RatQ.le_trans B0.w_le (by decide)
    have hnn_pow : 0 ≤ ((2 : RatQ) / 3) ^ (2 * k) := by
      induction (2 * k) with
      | zero => rw [RatQ.pow_zero]; exact RatQ.ofNat_nonneg 1
      | succ m ihm => rw [RatQ.pow_succ]; exact RatQ.mul_nonneg ihm (by decide)
    have h1 := RatQ.mul_le_mul_of_nonneg hnn_pow hpow (RatQ.sub_nonneg_iff.mpr B0.valid) hle1
    rw [RatQ.mul_one] at h1
    have h2 : 1 / RatQ.ofNat (2 ^ k) ≤ RatQ.invNat (k + 1) := by
      rw [RatQ.invNat_eq_one_div (k + 1) (Nat.succ_pos k),
          RatQ.le_div_iff (RatQ.ofNat_pos (Nat.succ_pos k)), RatQ.div_mul_eq_mul_div,
          RatQ.one_mul, RatQ.div_le_iff (RatQ.ofNat_pos (Nat.pow_pos (by omega))), RatQ.one_mul]
      exact RatQ.ofNat_le_ofNat (succ_le_two_pow k)
    exact RatQ.le_trans h1 h2

theorem cosCReal_trisectTower {target : RatQ} (B0 : TrisectBox target) :
    cosCReal (trisectTower B0).toCReal = CReal.ofRat target := by
  let T := trisectTower B0
  let x := T.toCReal
  apply CReal.le_antisymm
  · -- cosCReal x <= target: for all k, cosCReal x <= cosQ hi_k + 3*w_k <= target + 3/(k+1)
    have hle : ∀ k : Nat, cosCReal x ≤ CReal.ofRat target + CReal.ofRat (3 * RatQ.invNat (k + 1)) := by
      intro k
      have hx_lo := T.lo_le_toCReal k
      have hx_hi := T.toCReal_le_hi k
      have hw : CReal.ofRat (T.iv k).hi - x ≤ CReal.ofRat (T.iv k).width := by
        have h1 := creal_sub_le_sub (CReal.le_refl (CReal.ofRat (T.iv k).hi)) hx_lo
        rwa [← CReal.ofRat_sub] at h1
      have hlip := (cosCReal_lipschitz_le (T.iv k).width_nonneg hx_hi hw).1
      rw [cosCReal_ofRat] at hlip
      have hhi_le : cosQ (T.iv k).hi ≤ CReal.ofRat target := (trisectIter B0 (2 * k)).cos_hi
      have hstep : cosCReal x ≤ cosQ (T.iv k).hi + CReal.ofRat (3 * (T.iv k).width) := by
        have h := creal_add_le_add hlip (CReal.le_refl (cosQ (T.iv k).hi))
        rwa [CReal.sub_add_cancel, CReal.add_comm] at h
      have hw_le : 3 * (T.iv k).width ≤ 3 * RatQ.invNat (k + 1) :=
        RatQ.mul_le_mul_of_nonneg_left (T.width_bound k) (RatQ.ofNat_nonneg 3)
      exact CReal.le_trans hstep (creal_add_le_add hhi_le (CReal.ofRat_le_ofRat.mpr hw_le))
    -- From ∀ k, cosCReal x <= target + 3/(k+1), deduce cosCReal x <= target
    let u := cosRegC T.toRegReal
    refine ⟨?_⟩
    change RegReal.le u (RegReal.ofRat target)
    apply RegReal.le_of_forall_eps
    intro eps heps
    let M := RatQ.ceilNat (RatQ.ofNat 5 / eps)
    refine ⟨M, ?_⟩
    intro m hm
    have hk := hle m
    rw [← CReal.ofRat_add] at hk
    have hm_le : u.approx m ≤ (target + 3 * RatQ.invNat (m + 1)) + RatQ.ofNat 2 * RatQ.invNat (m + 1) := hk.raw m
    have h5 : RatQ.ofNat 5 * RatQ.invNat (m + 1) ≤ eps := by
      rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
          RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
      have hM : RatQ.ofNat 5 / eps ≤ RatQ.ofNat (m + 1) :=
        RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
      have := (RatQ.div_le_iff heps).mp hM
      rwa [RatQ.mul_comm] at this
    have hre : (target + 3 * RatQ.invNat (m + 1)) + RatQ.ofNat 2 * RatQ.invNat (m + 1) =
        target + RatQ.ofNat 5 * RatQ.invNat (m + 1) := by
      have h32 : (3 : RatQ) + RatQ.ofNat 2 = RatQ.ofNat 5 := by decide
      rw [RatQ.add_assoc, ← RatQ.add_mul, h32]
    rw [hre] at hm_le
    exact RatQ.le_trans hm_le (RatQ.add_le_add_left h5 target)
  · -- target <= cosCReal x: symmetric using lo_k
    have hge : ∀ k : Nat, CReal.ofRat target ≤ cosCReal x + CReal.ofRat (3 * RatQ.invNat (k + 1)) := by
      intro k
      have hx_lo := T.lo_le_toCReal k
      have hx_hi := T.toCReal_le_hi k
      have hw : x - CReal.ofRat (T.iv k).lo ≤ CReal.ofRat (T.iv k).width := by
        have h1 := creal_sub_le_sub hx_hi (CReal.le_refl (CReal.ofRat (T.iv k).lo))
        rwa [← CReal.ofRat_sub] at h1
      have hlip := (cosCReal_lipschitz_le (T.iv k).width_nonneg hx_lo hw).1
      rw [cosCReal_ofRat] at hlip
      have hlo_ge : CReal.ofRat target ≤ cosQ (T.iv k).lo := (trisectIter B0 (2 * k)).cos_lo
      have hstep : cosQ (T.iv k).lo ≤ cosCReal x + CReal.ofRat (3 * (T.iv k).width) := by
        have h := creal_add_le_add hlip (CReal.le_refl (cosCReal x))
        rwa [CReal.sub_add_cancel, CReal.add_comm] at h
      have hw_le : 3 * (T.iv k).width ≤ 3 * RatQ.invNat (k + 1) :=
        RatQ.mul_le_mul_of_nonneg_left (T.width_bound k) (RatQ.ofNat_nonneg 3)
      exact CReal.le_trans hlo_ge (CReal.le_trans hstep (creal_add_le_add (CReal.le_refl _) (CReal.ofRat_le_ofRat.mpr hw_le)))
    let u := cosRegC T.toRegReal
    refine ⟨?_⟩
    change RegReal.le (RegReal.ofRat target) u
    apply RegReal.le_of_forall_eps
    intro eps heps
    let M := RatQ.ceilNat (RatQ.ofNat 8 / eps)
    refine ⟨M, ?_⟩
    intro m hm
    have hk := hge m
    have hm_le : target ≤ (RegReal.add u (RegReal.ofRat (3 * RatQ.invNat (m + 1)))).approx m +
        RatQ.ofNat 2 * RatQ.invNat (m + 1) := hk.raw m
    have hadd_app := RegReal.approx_add_sub_le u (RegReal.ofRat (3 * RatQ.invNat (m + 1))) m
    have hu_add : (RegReal.add u (RegReal.ofRat (3 * RatQ.invNat (m + 1)))).approx m ≤
        (u.approx m + 3 * RatQ.invNat (m + 1)) + RatQ.ofNat 3 * RatQ.invNat (m + 1) := by
      have ha := (RatQ.abs_le_iff.mp hadd_app).2
      change (RegReal.add u (RegReal.ofRat (3 * RatQ.invNat (m + 1)))).approx m -
        (u.approx m + 3 * RatQ.invNat (m + 1)) ≤ _ at ha
      have hb := RatQ.add_le_add_right ha (u.approx m + 3 * RatQ.invNat (m + 1))
      rwa [RatQ.sub_add_cancel, RatQ.add_comm] at hb
    have h8 : RatQ.ofNat 8 * RatQ.invNat (m + 1) ≤ eps := by
      rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
          RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
      have hM : RatQ.ofNat 8 / eps ≤ RatQ.ofNat (m + 1) :=
        RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
      have := (RatQ.div_le_iff heps).mp hM
      rwa [RatQ.mul_comm] at this
    have h1 := RatQ.le_trans hm_le (RatQ.add_le_add_right hu_add _)
    have hre : u.approx m + 3 * RatQ.invNat (m + 1) + RatQ.ofNat 3 * RatQ.invNat (m + 1) +
        RatQ.ofNat 2 * RatQ.invNat (m + 1) = u.approx m + RatQ.ofNat 8 * RatQ.invNat (m + 1) := by
      have hsum : (3 : RatQ) + (RatQ.ofNat 3 + RatQ.ofNat 2) = RatQ.ofNat 8 := by decide
      calc u.approx m + 3 * RatQ.invNat (m + 1) + RatQ.ofNat 3 * RatQ.invNat (m + 1) +
            RatQ.ofNat 2 * RatQ.invNat (m + 1)
          = u.approx m + (3 * RatQ.invNat (m + 1) +
            (RatQ.ofNat 3 * RatQ.invNat (m + 1) + RatQ.ofNat 2 * RatQ.invNat (m + 1))) := by
              simp only [RatQ.add_assoc]
        _ = u.approx m + ((3 : RatQ) + (RatQ.ofNat 3 + RatQ.ofNat 2)) * RatQ.invNat (m + 1) := by
              rw [← RatQ.add_mul, ← RatQ.add_mul]
        _ = u.approx m + RatQ.ofNat 8 * RatQ.invNat (m + 1) := by rw [hsum]
    rw [hre] at h1
    exact RatQ.le_trans h1 (RatQ.add_le_add_left h8 _)

/-! ### Part 5: Unconditional construction of `piHalf`, `piCReal`, `arccosOneThird`, `arccosThreeFifths` -/

def piHalfBox : TrisectBox 0 where
  lo := (3 : RatQ) / 2
  hi := (8 : RatQ) / 5
  lo_ge := by decide
  valid := by decide
  hi_le := by decide
  w_le := by decide
  cos_lo := by
    have h := cosQ_ge_partial_four_mul (x := (3 : RatQ) / 2) (by decide) (by decide) 2 (by omega)
    exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide)) h
  cos_hi := by
    have h := cosQ_le_partial_four_mul_add_two (x := (8 : RatQ) / 5) (by decide) (by decide) 2 (by omega)
    exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))

def piHalf : CReal := (trisectTower piHalfBox).toCReal
def piCReal : CReal := piHalf + piHalf

theorem cosCReal_piHalf : cosCReal piHalf = 0 := cosCReal_trisectTower piHalfBox

theorem cosCReal_pi : cosCReal piCReal = CReal.ofRat (-1) := by
  unfold piCReal
  rw [cosCReal_double, cosCReal_piHalf, CReal.mul_zero, CReal.zero_sub]
  rfl

theorem sinCReal_pi : sinCReal piCReal = 0 := by
  unfold piCReal
  rw [sinCReal_add, cosCReal_piHalf, CReal.mul_zero, CReal.zero_mul, CReal.add_zero]

theorem cosCReal_two_pi : cosCReal (piCReal + piCReal) = 1 := by
  rw [cosCReal_double, cosCReal_pi]
  change CReal.ofRat 2 * CReal.ofRat (-1) * CReal.ofRat (-1) - CReal.ofRat 1 = CReal.ofRat 1
  rw [← CReal.ofRat_mul, ← CReal.ofRat_mul, ← CReal.ofRat_sub]
  exact congrArg CReal.ofRat (by decide)

theorem sinCReal_two_pi : sinCReal (piCReal + piCReal) = 0 := by
  rw [sinCReal_add, sinCReal_pi, CReal.zero_mul, CReal.mul_zero, CReal.add_zero]

theorem cosCReal_two_nat_mul_pi : ∀ m : Nat,
    cosCReal (CReal.ofRat (RatQ.ofNat (2 * m)) * piCReal) = 1 ∧
    sinCReal (CReal.ofRat (RatQ.ofNat (2 * m)) * piCReal) = 0
  | 0 => by
    change cosCReal (0 * piCReal) = 1 ∧ sinCReal (0 * piCReal) = 0
    rw [CReal.zero_mul]; exact ⟨cosCReal_zero, sinCReal_zero⟩
  | m + 1 => by
    have ih := cosCReal_two_nat_mul_pi m
    have hsplit : CReal.ofRat (RatQ.ofNat (2 * (m + 1))) * piCReal =
        CReal.ofRat (RatQ.ofNat (2 * m)) * piCReal + (piCReal + piCReal) := by
      have he : 2 * (m + 1) = 2 * m + 2 := by omega
      have h2 : CReal.ofRat (RatQ.ofNat 2) * piCReal = piCReal + piCReal := by
        have h2q : RatQ.ofNat 2 = 1 + 1 := by decide
        rw [h2q, CReal.ofRat_add, CReal.add_mul]
        change (1 : CReal) * piCReal + (1 : CReal) * piCReal = piCReal + piCReal
        rw [CReal.one_mul]
      rw [he, RatQ.ofNat_add, CReal.ofRat_add, CReal.add_mul, h2]
    rw [hsplit, cosCReal_add (CReal.ofRat (RatQ.ofNat (2 * m)) * piCReal),
        sinCReal_add (CReal.ofRat (RatQ.ofNat (2 * m)) * piCReal),
        ih.1, ih.2, cosCReal_two_pi, sinCReal_two_pi]
    constructor
    · rw [CReal.mul_one, CReal.zero_mul, CReal.sub_zero]
    · rw [CReal.zero_mul, CReal.mul_zero, CReal.add_zero]

theorem cosCReal_two_int_mul_pi (m : Int) :
    cosCReal (CReal.ofRat (RatQ.ofInt (2 * m)) * piCReal) = 1 := by
  cases m with
  | ofNat k =>
    exact (cosCReal_two_nat_mul_pi k).1
  | negSucc k =>
    have he : RatQ.ofInt (2 * Int.negSucc k) = -RatQ.ofNat (2 * (k + 1)) := by
      rw [RatQ.ofNat_eq_ofInt, ← RatQ.ofInt_neg]
      exact congrArg RatQ.ofInt (by omega)
    rw [he, CReal.ofRat_neg, CReal.neg_mul, cosCReal_neg]
    exact (cosCReal_two_nat_mul_pi (k + 1)).1

def arccosOneThirdBox : TrisectBox ((1 : RatQ) / 3) where
  lo := 1
  hi := (5 : RatQ) / 4
  lo_ge := by decide
  valid := by decide
  hi_le := by decide
  w_le := by decide
  cos_lo := by
    have h := cosQ_ge_partial_four_mul (x := 1) (by decide) (by decide) 1 (by omega)
    exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide)) h
  cos_hi := by
    have h := cosQ_le_partial_four_mul_add_two (x := (5 : RatQ) / 4) (by decide) (by decide) 1 (by omega)
    exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))

def arccosOneThird : CReal := (trisectTower arccosOneThirdBox).toCReal

theorem cosCReal_arccosOneThird : cosCReal arccosOneThird = CReal.ofRat ((1 : RatQ) / 3) :=
  cosCReal_trisectTower arccosOneThirdBox

def arccosThreeFifthsBox : TrisectBox ((3 : RatQ) / 5) where
  lo := (4 : RatQ) / 5
  hi := 1
  lo_ge := by decide
  valid := by decide
  hi_le := by decide
  w_le := by decide
  cos_lo := by
    have h := cosQ_ge_partial_four_mul (x := (4 : RatQ) / 5) (by decide) (by decide) 1 (by omega)
    exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr (by decide)) h
  cos_hi := by
    have h := cosQ_le_partial_four_mul_add_two (x := 1) (by decide) (by decide) 1 (by omega)
    exact CReal.le_trans h (CReal.ofRat_le_ofRat.mpr (by decide))

def arccosThreeFifths : CReal := (trisectTower arccosThreeFifthsBox).toCReal

theorem cosCReal_arccosThreeFifths : cosCReal arccosThreeFifths = CReal.ofRat ((3 : RatQ) / 5) :=
  cosCReal_trisectTower arccosThreeFifthsBox

/-! ### Part 6: Integer Chebyshev valuation growth and Niven's Theorem (`θ / π ∉ ℚ`) -/

def cheb2Int (a b : Int) : Nat → Int
  | 0 => 2
  | 1 => a
  | n + 2 => a * cheb2Int a b (n + 1) - b * b * cheb2Int a b n

theorem cheb2Rat_eq_cheb2Int_div (a : Int) (b : Nat) (hb : 0 < b) : ∀ n : Nat,
    cheb2Rat n (RatQ.ofInt a / RatQ.ofNat b) =
      RatQ.ofInt (cheb2Int a (b : Int) n) / (RatQ.ofNat b) ^ n
  | 0 => by
    unfold cheb2Rat cheb2Int
    rw [RatQ.pow_zero, RatQ.div_one]; rfl
  | 1 => by
    unfold cheb2Rat cheb2Int
    rw [RatQ.pow_one]
  | n + 2 => by
    unfold cheb2Rat cheb2Int
    rw [cheb2Rat_eq_cheb2Int_div a b hb (n + 1), cheb2Rat_eq_cheb2Int_div a b hb n]
    have hb_ne : RatQ.ofNat b ≠ 0 := RatQ.ofNat_ne_zero (by omega)
    have hbn_ne : ∀ k : Nat, (RatQ.ofNat b) ^ k ≠ 0 := by
      intro k
      induction k with
      | zero => rw [RatQ.pow_zero]; exact RatQ.ofNat_ne_zero (n := 1) (by decide)
      | succ k ihk => rw [RatQ.pow_succ]; exact RatQ.mul_ne_zero ihk hb_ne
    have ht1 : (RatQ.ofInt a / RatQ.ofNat b) * (RatQ.ofInt (cheb2Int a b (n + 1)) / (RatQ.ofNat b) ^ (n + 1)) =
        (RatQ.ofInt a * RatQ.ofInt (cheb2Int a b (n + 1))) / (RatQ.ofNat b) ^ (n + 2) := by
      rw [RatQ.div_mul_div _ _ _ _ hb_ne (hbn_ne (n + 1)), RatQ.mul_comm (RatQ.ofNat b), ← RatQ.pow_succ]
    have ht2 : RatQ.ofInt (cheb2Int a b n) / (RatQ.ofNat b) ^ n =
        (RatQ.ofInt b * RatQ.ofInt b * RatQ.ofInt (cheb2Int a b n)) / (RatQ.ofNat b) ^ (n + 2) := by
      have hbb_ne : RatQ.ofNat b * RatQ.ofNat b ≠ 0 := RatQ.mul_ne_zero hb_ne hb_ne
      have hpow2 : (RatQ.ofNat b) ^ (n + 2) = (RatQ.ofNat b) ^ n * (RatQ.ofNat b * RatQ.ofNat b) := by
        rw [RatQ.pow_succ, RatQ.pow_succ, RatQ.mul_assoc]
      rw [hpow2]
      calc RatQ.ofInt (cheb2Int a b n) / (RatQ.ofNat b) ^ n
          = (RatQ.ofInt (cheb2Int a b n) / (RatQ.ofNat b) ^ n) *
            ((RatQ.ofNat b * RatQ.ofNat b) / (RatQ.ofNat b * RatQ.ofNat b)) := by
              rw [RatQ.div_self hbb_ne, RatQ.mul_one]
        _ = (RatQ.ofInt (cheb2Int a b n) * (RatQ.ofNat b * RatQ.ofNat b)) /
            ((RatQ.ofNat b) ^ n * (RatQ.ofNat b * RatQ.ofNat b)) :=
              RatQ.div_mul_div _ _ _ _ (hbn_ne n) hbb_ne
        _ = (RatQ.ofInt b * RatQ.ofInt b * RatQ.ofInt (cheb2Int a b n)) /
            ((RatQ.ofNat b) ^ n * (RatQ.ofNat b * RatQ.ofNat b)) := by
              rw [RatQ.mul_comm (RatQ.ofInt (cheb2Int a b n))]; rfl
    rw [ht1, ht2, RatQ.div_sub_div_same, RatQ.ofInt_sub, RatQ.ofInt_mul, RatQ.ofInt_mul, RatQ.ofInt_mul]

private def leastDivFrom (b : Nat) : Nat → Nat → Nat
  | _, 0 => b
  | d, fuel + 1 => if d ∣ b then d else leastDivFrom b (d + 1) fuel

private theorem leastDivFrom_spec (b : Nat) (hb : 2 ≤ b) :
    ∀ (d fuel : Nat), 2 ≤ d → d ≤ b → b - d ≤ fuel →
      (∀ k : Nat, 2 ≤ k → k < d → ¬ (k ∣ b)) →
      let p := leastDivFrom b d fuel
      2 ≤ p ∧ p ∣ b ∧ ∀ k : Nat, 2 ≤ k → k < p → ¬ (k ∣ b) := by
  intro d fuel
  induction fuel generalizing d with
  | zero =>
    intro hd hdb hle hnone
    have hdb_eq : d = b := by omega
    subst hdb_eq
    exact ⟨hd, Nat.dvd_refl d, hnone⟩
  | succ fuel ih =>
    intro hd hdb hle hnone
    unfold leastDivFrom
    split
    · rename_i hdvd
      exact ⟨hd, hdvd, hnone⟩
    · rename_i hdvd
      have hne : d ≠ b := fun h => hdvd (h ▸ Nat.dvd_refl b)
      exact ih (d + 1) (by omega) (by omega) (by omega) (fun k hk1 hk2 => by
        by_cases hkd : k = d
        · subst hkd; exact hdvd
        · exact hnone k hk1 (by omega))

private def bezoutAux : Nat → Nat → Nat → Int × Int
  | _, 0, _ => (1, 0)
  | _, _, 0 => (1, 0)
  | a, b + 1, fuel + 1 =>
    let uv := bezoutAux (b + 1) (a % (b + 1)) fuel
    (uv.2, uv.1 - ((a / (b + 1) : Nat) : Int) * uv.2)

private theorem bezoutAux_spec : ∀ (fuel a b : Nat), b ≤ fuel →
    (bezoutAux a b fuel).1 * (a : Int) + (bezoutAux a b fuel).2 * (b : Int) = (Nat.gcd a b : Int)
  | _, a, 0, _ => by
    unfold bezoutAux
    simp only [Nat.gcd_zero_right, Int.natCast_zero, Int.one_mul, Int.mul_zero, Int.add_zero]
  | 0, _, b + 1, hle => by omega
  | fuel + 1, a, b + 1, hle => by
    unfold bezoutAux
    have hlt : a % (b + 1) < b + 1 := Nat.mod_lt a (Nat.succ_pos b)
    have ih := bezoutAux_spec fuel (b + 1) (a % (b + 1)) (by omega)
    have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd, ← ih]
    have hmod_nat : (b + 1) * (a / (b + 1)) + a % (b + 1) = a := Nat.div_add_mod a (b + 1)
    have hmod : ((a % (b + 1) : Nat) : Int) = (a : Int) - ((a / (b + 1) : Nat) : Int) * ((b + 1 : Nat) : Int) := by
      have hcast : (((b + 1) * (a / (b + 1)) + a % (b + 1) : Nat) : Int) = (a : Int) :=
        congrArg (fun n : Nat => (n : Int)) hmod_nat
      rw [Int.natCast_add, Int.natCast_mul, Int.mul_comm] at hcast
      omega
    rw [hmod]
    let u := (bezoutAux (b + 1) (a % (b + 1)) fuel).1
    let v := (bezoutAux (b + 1) (a % (b + 1)) fuel).2
    let q : Int := ((a / (b + 1) : Nat) : Int)
    let m : Int := ((b + 1 : Nat) : Int)
    change v * (a : Int) + (u - q * v) * m = u * m + v * ((a : Int) - q * m)
    rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc, Int.mul_left_comm q v m, ← Int.mul_assoc]
    omega

private theorem prime_euclid_nat {p : Nat} (hp2 : 2 ≤ p)
    (hmin : ∀ k : Nat, 2 ≤ k → k < p → ¬ (k ∣ p)) :
    ∀ x y : Nat, p ∣ x * y → p ∣ x ∨ p ∣ y := by
  intro x y hdvd
  by_cases hpx : p ∣ x
  · exact Or.inl hpx
  · right
    have hcop : Nat.gcd x p = 1 := by
      have hgd : Nat.gcd x p ∣ p := Nat.gcd_dvd_right x p
      have hgx : Nat.gcd x p ∣ x := Nat.gcd_dvd_left x p
      have hg_pos : 0 < Nat.gcd x p := Nat.gcd_pos_of_pos_right x (by omega)
      have hg_le : Nat.gcd x p ≤ p := Nat.le_of_dvd (by omega) hgd
      by_cases h1 : Nat.gcd x p = 1
      · exact h1
      · by_cases hgp : Nat.gcd x p = p
        · rw [hgp] at hgx; exact absurd hgx hpx
        · exact absurd hgd (hmin (Nat.gcd x p) (by omega) (by omega))
    obtain ⟨k, hk⟩ := hdvd
    have hbez := bezoutAux_spec p x p (Nat.le_refl p)
    rw [hcop] at hbez
    let u := (bezoutAux x p p).1
    let v := (bezoutAux x p p).2
    have hy_eq : (y : Int) = (p : Int) * (u * (k : Int) + v * (y : Int)) := by
      have h1 : (y : Int) = (u * (x : Int) + v * (p : Int)) * (y : Int) := by
        rw [hbez, Int.natCast_one, Int.one_mul]
      have hxy : (x : Int) * (y : Int) = (p : Int) * (k : Int) := by
        have hcast : ((x * y : Nat) : Int) = ((p * k : Nat) : Int) := congrArg (fun n : Nat => (n : Int)) hk
        simpa only [Int.natCast_mul] using hcast
      calc (y : Int)
          = (u * (x : Int) + v * (p : Int)) * (y : Int) := h1
        _ = u * ((x : Int) * (y : Int)) + v * (p : Int) * (y : Int) := by
            rw [Int.add_mul, Int.mul_assoc]
        _ = u * ((p : Int) * (k : Int)) + v * (p : Int) * (y : Int) := by rw [hxy]
        _ = (p : Int) * (u * (k : Int) + v * (y : Int)) := by
            rw [Int.mul_add, Int.mul_left_comm u, Int.mul_comm v (p : Int), Int.mul_assoc]
    have hdvd_int : (p : Int) ∣ (y : Int) := ⟨u * (k : Int) + v * (y : Int), hy_eq⟩
    exact Int.ofNat_dvd.mp hdvd_int

private theorem exists_prime_dvd {b : Nat} (hb : 2 ≤ b) :
    ∃ p : Nat, 2 ≤ p ∧ p ∣ b ∧ ∀ x y : Int, (p : Int) ∣ x * y → (p : Int) ∣ x ∨ (p : Int) ∣ y := by
  have hspec := leastDivFrom_spec b hb 2 b (Nat.le_refl 2) hb (by omega) (fun k hk1 hk2 => by omega)
  let p := leastDivFrom b 2 b
  have hp2 : 2 ≤ p := hspec.1
  have hpb : p ∣ b := hspec.2.1
  have hmin_p : ∀ k : Nat, 2 ≤ k → k < p → ¬ (k ∣ p) := fun k hk1 hk2 hkp =>
    hspec.2.2 k hk1 hk2 (Nat.dvd_trans hkp hpb)
  refine ⟨p, hp2, hpb, ?_⟩
  intro x y hdvd
  have hnat : p ∣ x.natAbs * y.natAbs := by
    rw [← Int.natAbs_mul]
    exact Int.ofNat_dvd_left.mp hdvd
  rcases prime_euclid_nat hp2 hmin_p x.natAbs y.natAbs hnat with hx | hy
  · exact Or.inl (Int.ofNat_dvd_left.mpr hx)
  · exact Or.inr (Int.ofNat_dvd_left.mpr hy)

theorem not_dvd_cheb2Int {p : Nat} (hprime : ∀ x y : Int, (p : Int) ∣ x * y → (p : Int) ∣ x ∨ (p : Int) ∣ y)
    {a b : Int} (hpb : (p : Int) ∣ b) (hpa : ¬ ((p : Int) ∣ a)) :
    ∀ n : Nat, ¬ ((p : Int) ∣ cheb2Int a b (n + 1))
  | 0 => hpa
  | n + 1 => by
    have ih := not_dvd_cheb2Int hprime hpb hpa n
    intro hdvd
    unfold cheb2Int at hdvd
    have hbb : (p : Int) ∣ b * b * cheb2Int a b n := by
      obtain ⟨c, hc⟩ := hpb
      exact ⟨c * b * cheb2Int a b n, by rw [hc]; simp only [Int.mul_assoc]⟩
    have hprod : (p : Int) ∣ a * cheb2Int a b (n + 1) := by
      have hsum := Int.dvd_add hdvd hbb
      have hcancel : a * cheb2Int a b (n + 1) - b * b * cheb2Int a b n + b * b * cheb2Int a b n =
          a * cheb2Int a b (n + 1) := by omega
      rwa [hcancel] at hsum
    rcases hprime a (cheb2Int a b (n + 1)) hprod with ha | hn
    · exact hpa ha
    · exact ih hn

theorem cheb2Rat_ne_ofInt (a : Int) (b : Nat) (hb : 2 ≤ b)
    (hcop : Nat.gcd a.natAbs b = 1) (n : Nat) (hn : 1 ≤ n) (k : Int) :
    cheb2Rat n (RatQ.ofInt a / RatQ.ofNat b) ≠ RatQ.ofInt k := by
  obtain ⟨p, hp2, hpb, hprime⟩ := exists_prime_dvd hb
  have hpa : ¬ ((p : Int) ∣ a) := by
    intro hdvd
    have hnat : p ∣ a.natAbs := Int.ofNat_dvd_left.mp hdvd
    have hgd : p ∣ Nat.gcd a.natAbs b := Nat.dvd_gcd hnat hpb
    rw [hcop] at hgd
    have hle := Nat.le_of_dvd Nat.zero_lt_one hgd
    omega
  intro heq
  rw [cheb2Rat_eq_cheb2Int_div a b (by omega) n] at heq
  have hb_ne : RatQ.ofNat b ≠ 0 := RatQ.ofNat_ne_zero (by omega)
  have hbn_ne : (RatQ.ofNat b) ^ n ≠ 0 := by
    clear heq hn
    induction n with
    | zero => rw [RatQ.pow_zero]; exact RatQ.ofNat_ne_zero (n := 1) (by decide)
    | succ m ihm => rw [RatQ.pow_succ]; exact RatQ.mul_ne_zero ihm hb_ne
  have hmul := congrArg (fun z => z * (RatQ.ofNat b) ^ n) heq
  rw [RatQ.div_mul_cancel _ hbn_ne, RatQ.ofNat_eq_ofInt, ← RatQ.ofInt_pow, ← RatQ.ofInt_mul] at hmul
  have hint : cheb2Int a (b : Int) n = k * (b : Int) ^ n := RatQ.ofInt_inj hmul
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1m : 1 + m = m + 1 := by omega
  rw [h1m] at hint
  have hpb_int : (p : Int) ∣ (b : Int) := Int.ofNat_dvd.mpr hpb
  have hdvd_rhs : (p : Int) ∣ k * (b : Int) ^ (m + 1) := by
    obtain ⟨c, hc⟩ := hpb_int
    refine ⟨k * (b : Int) ^ m * c, ?_⟩
    calc k * (b : Int) ^ (m + 1)
        = k * ((b : Int) ^ m * (b : Int)) := by rw [Int.pow_succ]
      _ = k * ((b : Int) ^ m * ((p : Int) * c)) := by rw [hc]
      _ = (p : Int) * (k * (b : Int) ^ m * c) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [← hint] at hdvd_rhs
  exact not_dvd_cheb2Int hprime hpb_int hpa m hdvd_rhs

/-- End-to-end unconditional Niven irrationality theorem on pure-Init `CReal`:
    if `2 * cosCReal θ` is a non-integer rational `a / b` (`b ≥ 2`, `gcd |a| b = 1`),
    then `θ` cannot be any rational multiple `(m / q) * piCReal` (`q > 0`). -/
theorem niven_irrational_over_pi (θ : CReal) (a : Int) (b : Nat)
    (hb : 2 ≤ b) (hcop : Nat.gcd a.natAbs b = 1)
    (hcos : 2 * cosCReal θ = CReal.ofRat (RatQ.ofInt a / RatQ.ofNat b)) :
    ∀ (m : Int) (q : Nat), 0 < q →
      CReal.ofRat (RatQ.ofNat q) * θ ≠ CReal.ofRat (RatQ.ofInt m) * piCReal := by
  intro m q hq hrat
  have hmul2 := congrArg (fun z => (2 : CReal) * z) hrat
  have hL : (2 : CReal) * (CReal.ofRat (RatQ.ofNat q) * θ) =
      CReal.ofRat (RatQ.ofNat (2 * q)) * θ := by
    rw [← CReal.mul_assoc]
    apply congrArg (fun z => z * θ)
    change CReal.ofRat (RatQ.ofNat 2) * CReal.ofRat (RatQ.ofNat q) = _
    rw [← CReal.ofRat_mul, ← RatQ.ofNat_mul]
  have hR : (2 : CReal) * (CReal.ofRat (RatQ.ofInt m) * piCReal) =
      CReal.ofRat (RatQ.ofInt (2 * m)) * piCReal := by
    rw [← CReal.mul_assoc]
    apply congrArg (fun z => z * piCReal)
    change CReal.ofRat (RatQ.ofInt 2) * CReal.ofRat (RatQ.ofInt m) = _
    rw [← CReal.ofRat_mul, ← RatQ.ofInt_mul]
  rw [hL, hR] at hmul2
  have hcos_eq := congrArg (fun z => (2 : CReal) * cosCReal z) hmul2
  rw [two_mul_cosCReal_nat_mul θ (2 * q), hcos, cheb2_ofRat,
      cosCReal_two_int_mul_pi m, CReal.mul_one] at hcos_eq
  have hrat_eq : cheb2Rat (2 * q) (RatQ.ofInt a / RatQ.ofNat b) = RatQ.ofInt 2 :=
    CReal.ofRat_injective hcos_eq
  exact cheb2Rat_ne_ofInt a b hb hcop (2 * q) (by omega) 2 hrat_eq

/-- Unconditional zero-hypothesis irrationality witness: `arccos(1/3) / π ∉ ℚ`. -/
theorem arccos_one_third_irrational_over_pi :
    ∀ (m : Int) (q : Nat), 0 < q →
      CReal.ofRat (RatQ.ofNat q) * arccosOneThird ≠ CReal.ofRat (RatQ.ofInt m) * piCReal := by
  apply niven_irrational_over_pi arccosOneThird 2 3 (by decide) (by decide)
  rw [cosCReal_arccosOneThird]
  change CReal.ofRat 2 * CReal.ofRat ((1 : RatQ) / 3) = CReal.ofRat (RatQ.ofInt 2 / RatQ.ofNat 3)
  rw [← CReal.ofRat_mul]
  exact congrArg CReal.ofRat (by decide)

/-- Unconditional zero-hypothesis irrationality witness: `arccos(3/5) / π ∉ ℚ` (3-4-5 right triangle). -/
theorem arccos_three_fifths_irrational_over_pi :
    ∀ (m : Int) (q : Nat), 0 < q →
      CReal.ofRat (RatQ.ofNat q) * arccosThreeFifths ≠ CReal.ofRat (RatQ.ofInt m) * piCReal := by
  apply niven_irrational_over_pi arccosThreeFifths 6 5 (by decide) (by decide)
  rw [cosCReal_arccosThreeFifths]
  change CReal.ofRat 2 * CReal.ofRat ((3 : RatQ) / 5) = CReal.ofRat (RatQ.ofInt 6 / RatQ.ofNat 5)
  rw [← CReal.ofRat_mul]
  exact congrArg CReal.ofRat (by decide)

/-- Domain-valid R5 rational-angle control: for `cos(π/3) = 1/2` (`2 cos θ = 1 ∈ ℤ`),
    Chebyshev returns exact finite-order values `T_3(1) = -2` and `T_6(1) = 2`. -/
theorem rational_angle_one_half_control :
    cheb2Rat 3 1 = -2 ∧ cheb2Rat 6 1 = 2 := by
  decide

end TrigCReal

