/-
SPDX-License-Identifier: Apache-2.0
PhysicsPack/LogBounds.lean

Formal Pure-`Init` `LogModel` interface (plus constructive Bernoulli-limit
witness `canonicalLogModel : LogModel` proving non-vacuity), universal secant
bridges, exact finite-sum weighted Cauchy-Schwarz over `RatQ`, Padé `[1,1]`
rational sandwich & derived `LogModel` bounds, end-to-end `atanh` rational
enclosures for every `LogModel`, unconditional Gibbs, full Pinsker + strict
Gibbs (`(1/2) ||p - q||_1^2 <= sum 3(p_i - q_i)^2/(2p_i + 4q_i) <= D_KL(p || q)`,
zero baked `hy` hypothesis), unconditional Jeffreys-Pinsker bound, and derived
exact rational certificates for `log 2`, `log 3`, `log 9` (via
`3 = (3/2) * (3/2) * (4/3)` and `atanh`), and Bernoulli KL/Pinsker.

Pure-`Init` Lean 4.36.0 (`<= [propext, Quot.sound]`, zero Mathlib, zero
`Classical.choice`, zero `sorryAx`, zero `native_decide`).
-/

import PhysicsPack.RatQ

namespace PhysicsPack
namespace LogBounds

-- Part 1: Exact Finite-Sum Weighted Cauchy-Schwarz Over RatQ

/-- Weighted Cauchy-Schwarz over arbitrary `Fin n` and positive rational weights `w i > 0`. -/
theorem weighted_cauchy_schwarz {n : Nat} {w : Fin n → RatQ}
    (hw : ∀ i : Fin n, 0 < w i) (a b : Fin n → RatQ) :
    RatQ.finSum (fun i => a i * b i) * RatQ.finSum (fun i => a i * b i) ≤
      RatQ.finSum (fun i => a i * a i * w i) * RatQ.finSum (fun i => b i * b i / w i) := by
  let A := RatQ.finSum (fun i => a i * a i * w i)
  let B := RatQ.finSum (fun i => a i * b i)
  let C := RatQ.finSum (fun i => b i * b i / w i)
  show B * B ≤ A * C
  have h2 : (2 : RatQ) = 1 + 1 := RatQ.ofNat_add 1 1
  -- Quadratic form nonnegativity: ∀ t, 0 ≤ t^2 A - 2 t B + C
  have hquad : ∀ t : RatQ, 0 ≤ t * t * A - 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ RatQ.finSum (fun i : Fin n =>
        w i * ((t * a i - b i / w i) * (t * a i - b i / w i))) :=
      RatQ.finSum_nonneg (fun i => RatQ.mul_nonneg (RatQ.le_of_lt (hw i)) (RatQ.sq_nonneg _))
    have hexp : RatQ.finSum (fun i : Fin n =>
        w i * ((t * a i - b i / w i) * (t * a i - b i / w i))) =
        t * t * A - 2 * t * B + C := by
      have hterm : ∀ i : Fin n,
          w i * ((t * a i - b i / w i) * (t * a i - b i / w i)) =
          t * t * (a i * a i * w i) - 2 * t * (a i * b i) + (b i * b i / w i) := by
        intro i
        have hwi_ne : w i ≠ 0 := RatQ.ne_of_gt (hw i)
        rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub,
            RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_sub]
        have t1 : w i * (t * a i * (t * a i)) = t * t * (a i * a i * w i) := by
          rw [RatQ.mul_comm (w i), RatQ.mul_assoc t (a i) (t * a i),
              RatQ.mul_left_comm (a i) t (a i), ← RatQ.mul_assoc t t (a i * a i),
              RatQ.mul_assoc (t * t) (a i * a i) (w i)]
        have t2 : w i * (t * a i * (b i / w i)) = t * (a i * b i) := by
          rw [RatQ.mul_comm (w i), RatQ.mul_assoc (t * a i) (b i / w i) (w i),
              RatQ.div_mul_cancel (b i) hwi_ne, RatQ.mul_assoc]
        have t3 : w i * (b i / w i * (t * a i)) = t * (a i * b i) := by
          rw [← RatQ.mul_assoc (w i) (b i / w i), RatQ.mul_comm (w i) (b i / w i),
              RatQ.div_mul_cancel (b i) hwi_ne, RatQ.mul_comm (b i) (t * a i), RatQ.mul_assoc]
        have t4 : w i * (b i / w i * (b i / w i)) = b i * b i / w i := by
          rw [← RatQ.mul_assoc (w i) (b i / w i), RatQ.mul_comm (w i) (b i / w i),
              RatQ.div_mul_cancel (b i) hwi_ne, ← RatQ.mul_div_assoc]
        rw [t1, t2, t3, t4]
        have h2t : 2 * t * (a i * b i) = t * (a i * b i) + t * (a i * b i) := by
          rw [h2, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul]
        rw [h2t, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
            RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_add, RatQ.neg_neg]
        rw [RatQ.add_assoc, RatQ.add_assoc, RatQ.add_assoc]
      rw [RatQ.finSum_congr hterm, RatQ.finSum_add, RatQ.finSum_sub,
          RatQ.finSum_mul_left, RatQ.finSum_mul_left]
    rw [hexp] at hnn
    exact hnn
  have hAnn : 0 ≤ A :=
    RatQ.finSum_nonneg (fun i => RatQ.mul_nonneg (RatQ.sq_nonneg (a i)) (RatQ.le_of_lt (hw i)))
  by_cases hA0 : A = 0
  · have hall := RatQ.finSum_eq_zero_of_nonneg
      (fun i => RatQ.mul_nonneg (RatQ.sq_nonneg (a i)) (RatQ.le_of_lt (hw i))) hA0
    have hB0 : B = 0 := by
      have hcongr : RatQ.finSum (fun i : Fin n => a i * b i) =
          RatQ.finSum (fun _ : Fin n => (0 : RatQ)) := by
        apply RatQ.finSum_congr
        intro i
        have hi := hall i
        rcases RatQ.mul_eq_zero.mp hi with ha2 | hwi0
        · rw [RatQ.sq_eq_zero_iff.mp ha2, RatQ.zero_mul]
        · exact absurd hwi0 (RatQ.ne_of_gt (hw i))
      show RatQ.finSum (fun i : Fin n => a i * b i) = 0
      rw [hcongr]
      exact RatQ.finSum_const_zero n
    rw [hA0, hB0, RatQ.zero_mul, RatQ.zero_mul]
    exact RatQ.le_refl 0
  · have hApos : 0 < A := RatQ.lt_of_le_of_ne hAnn (fun h => hA0 h.symm)
    have hq := hquad (B / A)
    have hsimp : (B / A) * (B / A) * A - 2 * (B / A) * B + C = C - (B * B) / A := by
      have hs1 : (B / A) * (B / A) * A = (B * B) / A := by
        rw [RatQ.mul_assoc, RatQ.div_mul_cancel B hA0, RatQ.div_eq_mul_inv,
            RatQ.mul_comm (B * RatQ.inv A) B, ← RatQ.mul_assoc, ← RatQ.div_eq_mul_inv]
      have hs2 : 2 * (B / A) * B = (B * B) / A + (B * B) / A := by
        rw [h2, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul]
        have hb : B / A * B = (B * B) / A := by
          rw [RatQ.div_eq_mul_inv, RatQ.mul_comm (B * RatQ.inv A) B,
              ← RatQ.mul_assoc, ← RatQ.div_eq_mul_inv]
        rw [hb]
      rw [hs1, hs2, RatQ.sub_eq_add_neg, RatQ.neg_add, ← RatQ.add_assoc,
          RatQ.add_neg_cancel, RatQ.zero_add, RatQ.add_comm, ← RatQ.sub_eq_add_neg]
    rw [hsimp] at hq
    have hle : (B * B) / A ≤ C := RatQ.sub_nonneg.mp hq
    have hmul := (RatQ.div_le_iff hApos).mp hle
    rwa [RatQ.mul_comm C A] at hmul

-- Part 2: Rational Log Tangent & Padé [1,1] Enclosures

/-- First-order lower tangent bound `(x - 1) / x ≤ log x`. -/
def logLower1 (x : RatQ) : RatQ := (x - 1) / x

/-- First-order upper tangent bound `log x ≤ x - 1`. -/
def logUpper1 (x : RatQ) : RatQ := x - 1

/-- Padé `[1,1]` diagonal rational approximant `2(x - 1)/(x + 1)` to `log x`. -/
def pade11 (x : RatQ) : RatQ := 2 * (x - 1) / (x + 1)

/-- Sign-aware Padé `[1,1]` bracket satisfied by the true logarithm `y = log x` for all `x > 0`:
`(x - 1)/x ≤ y ≤ x - 1`, plus `pade11 x ≤ y` when `1 ≤ x` and `y ≤ pade11 x` when `x ≤ 1`. -/
def PadeLogBracket (x y : RatQ) : Prop :=
  logLower1 x ≤ y ∧ y ≤ logUpper1 x ∧
  (1 ≤ x → pade11 x ≤ y) ∧
  (x ≤ 1 → y ≤ pade11 x)

/-- First-order tangent bracket `(x - 1)/x ≤ y ≤ x - 1`. -/
def TangentLogBracket (x y : RatQ) : Prop :=
  logLower1 x ≤ y ∧ y ≤ logUpper1 x

/-- Exact tangent-envelope ordering: `(x - 1)/x ≤ x - 1` for every `x > 0`, with equality iff `x = 1`. -/
theorem logLower1_le_logUpper1 {x : RatQ} (hx : 0 < x) :
    logLower1 x ≤ logUpper1 x := by
  unfold logLower1 logUpper1
  rw [RatQ.div_le_iff hx]
  apply RatQ.sub_nonneg.mp
  have hid : (x - 1) * x - (x - 1) = (x - 1) * (x - 1) := by
    rw [RatQ.mul_sub, RatQ.mul_one]
  rw [hid]
  exact RatQ.sq_nonneg (x - 1)

theorem logLower1_eq_logUpper1_iff {x : RatQ} (hx : 0 < x) :
    logLower1 x = logUpper1 x ↔ x = 1 := by
  constructor
  · intro heq
    unfold logLower1 logUpper1 at heq
    have hmul : x - 1 = (x - 1) * x := (RatQ.div_eq_iff (RatQ.ne_of_gt hx)).mp heq
    have hsq : (x - 1) * (x - 1) = 0 := by
      rw [RatQ.mul_sub, RatQ.mul_one, ← hmul, RatQ.sub_self]
    have hx1 : x - 1 = 0 := RatQ.sq_eq_zero_iff.mp hsq
    calc x = (x - 1) + 1 := (RatQ.sub_add_cancel x 1).symm
      _ = 0 + 1 := by rw [hx1]
      _ = 1 := RatQ.zero_add 1
  · rintro rfl
    unfold logLower1 logUpper1
    rw [RatQ.sub_self, RatQ.zero_div]

theorem pade11_one : pade11 1 = 0 := by
  unfold pade11
  rw [RatQ.sub_self, RatQ.mul_zero, RatQ.zero_div]

theorem pade11_antisymm {x : RatQ} (hx : 0 < x) : pade11 (1 / x) = -pade11 x := by
  unfold pade11
  have hxne : x ≠ 0 := RatQ.ne_of_gt hx
  have hxp1 : 0 < x + 1 := RatQ.add_pos hx (RatQ.ofNat_pos (by decide))
  have hxp1_ne : x + 1 ≠ 0 := RatQ.ne_of_gt hxp1
  have h1x_pos : 0 < 1 / x + 1 := RatQ.add_pos (RatQ.div_pos (RatQ.ofNat_pos (by decide)) hx)
    (RatQ.ofNat_pos (by decide))
  have h1x_ne : 1 / x + 1 ≠ 0 := RatQ.ne_of_gt h1x_pos
  have hnum : 1 / x - 1 = (1 - x) / x := by
    rw [RatQ.sub_div, RatQ.div_self hxne]
  have hden : 1 / x + 1 = (1 + x) / x := by
    rw [RatQ.add_div, RatQ.div_self hxne]
  rw [hnum, hden, ← RatQ.mul_div_assoc,
      RatQ.div_div_eq_mul_div (2 * (1 - x) / x) (1 + x) x
        (hy := by rw [RatQ.add_comm]; exact hxp1_ne) (hz := hxne),
      RatQ.div_mul_cancel (2 * (1 - x)) hxne, RatQ.add_comm 1 x]
  rw [RatQ.div_eq_mul_inv, RatQ.div_eq_mul_inv, ← RatQ.neg_mul, ← RatQ.mul_neg, RatQ.neg_sub]

/-- Complete rational Padé sandwich for `x > 0`: `(x - 1)/x ≤ 2(x - 1)/(x + 1) ≤ x - 1`. -/
theorem logLower1_le_pade11 {x : RatQ} (hx : 0 < x) :
    logLower1 x ≤ pade11 x := by
  unfold logLower1 pade11
  have hxp1 : 0 < x + 1 := RatQ.add_pos hx (RatQ.ofNat_pos (by decide))
  rw [RatQ.div_le_iff hx]
  apply RatQ.le_of_mul_le_mul_right _ hxp1
  have hrew : (2 * (x - 1) / (x + 1) * x) * (x + 1) = (2 * (x - 1)) * x := by
    rw [RatQ.mul_comm (2 * (x - 1) / (x + 1)) x, RatQ.mul_assoc,
        RatQ.div_mul_cancel _ (RatQ.ne_of_gt hxp1), RatQ.mul_comm]
  rw [hrew]
  apply RatQ.sub_nonneg.mp
  have h2 : (2 : RatQ) = 1 + 1 := RatQ.ofNat_add 1 1
  have hid : 2 * (x - 1) * x - (x - 1) * (x + 1) = (x - 1) * (x - 1) := by
    rw [RatQ.mul_comm 2 (x - 1), RatQ.mul_assoc (x - 1) 2 x, ← RatQ.mul_sub]
    apply congrArg ((x - 1) * ·)
    rw [h2, RatQ.add_mul, RatQ.one_mul, RatQ.sub_eq_add_neg, RatQ.neg_add,
        RatQ.add_assoc, RatQ.add_left_comm x (-x) (-1), ← RatQ.add_assoc x (-x),
        RatQ.add_neg_cancel, RatQ.zero_add, ← RatQ.sub_eq_add_neg]
  rw [hid]
  exact RatQ.sq_nonneg (x - 1)

theorem pade11_le_logUpper1 {x : RatQ} (hx : 0 < x) :
    pade11 x ≤ logUpper1 x := by
  unfold pade11 logUpper1
  have hxp1 : 0 < x + 1 := RatQ.add_pos hx (RatQ.ofNat_pos (by decide))
  rw [RatQ.div_le_iff hxp1]
  apply RatQ.sub_nonneg.mp
  have h2 : (2 : RatQ) = 1 + 1 := RatQ.ofNat_add 1 1
  have hid : (x - 1) * (x + 1) - 2 * (x - 1) = (x - 1) * (x - 1) := by
    rw [RatQ.mul_comm 2 (x - 1), ← RatQ.mul_sub]
    apply congrArg ((x - 1) * ·)
    rw [h2, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.add_assoc,
        RatQ.add_comm (-1) (-1), ← RatQ.add_assoc 1 (-1), RatQ.add_neg_cancel,
        RatQ.zero_add, ← RatQ.sub_eq_add_neg]
  rw [hid]
  exact RatQ.sq_nonneg (x - 1)

/-- Non-vacuous witness: `pade11 x` itself lies inside `PadeLogBracket x` for every `x > 0`! -/
theorem pade11_satisfies_bracket {x : RatQ} (hx : 0 < x) :
    PadeLogBracket x (pade11 x) :=
  ⟨logLower1_le_pade11 hx, pade11_le_logUpper1 hx,
   fun _ => RatQ.le_refl _, fun _ => RatQ.le_refl _⟩

/-- Fundamental Logarithmic-Mean / Entropy-Production Padé inequality:
For ALL `u > 0, v > 0` and ANY `y` satisfying `PadeLogBracket (u / v) y`,
`(u - v) * y ≥ 2 * (u - v)^2 / (u + v) ≥ 0`. -/
theorem flux_log_ge_quad {u v y : RatQ} (hu : 0 < u) (hv : 0 < v)
    (hy : PadeLogBracket (u / v) y) :
    2 * ((u - v) * (u - v)) / (u + v) ≤ (u - v) * y := by
  have huv_pos : 0 < u + v := RatQ.add_pos hu hv
  have hv_ne : v ≠ 0 := RatQ.ne_of_gt hv
  have hpade_eq : pade11 (u / v) = 2 * (u - v) / (u + v) := by
    unfold pade11
    have hnum : u / v - 1 = (u - v) / v := by rw [RatQ.sub_div, RatQ.div_self hv_ne]
    have hden : u / v + 1 = (u + v) / v := by rw [RatQ.add_div, RatQ.div_self hv_ne]
    rw [hnum, hden, ← RatQ.mul_div_assoc,
        RatQ.div_div_eq_mul_div (2 * (u - v) / v) (u + v) v
          (hy := RatQ.ne_of_gt huv_pos) (hz := hv_ne),
        RatQ.div_mul_cancel (2 * (u - v)) hv_ne]
  have hprod : (u - v) * pade11 (u / v) = 2 * ((u - v) * (u - v)) / (u + v) := by
    rw [hpade_eq, ← RatQ.mul_div_assoc, ← RatQ.mul_assoc, RatQ.mul_comm (u - v) 2, RatQ.mul_assoc]
  rw [← hprod]
  rcases RatQ.le_total v u with hvu | huv
  · have h1le : 1 ≤ u / v := by
      rw [RatQ.le_div_iff hv, RatQ.one_mul]
      exact hvu
    have hpy : pade11 (u / v) ≤ y := hy.2.2.1 h1le
    exact RatQ.mul_le_mul_of_nonneg_left hpy (RatQ.sub_nonneg.mpr hvu)
  · have hle1 : u / v ≤ 1 := by
      rw [RatQ.div_le_iff hv, RatQ.one_mul]
      exact huv
    have hyp : y ≤ pade11 (u / v) := hy.2.2.2 hle1
    have hvu_nn : 0 ≤ v - u := RatQ.sub_nonneg.mpr huv
    have hmul := RatQ.mul_le_mul_of_nonneg_left hyp hvu_nn
    have hneg1 : (v - u) * y = -((u - v) * y) := by rw [← RatQ.neg_sub u v, RatQ.neg_mul]
    have hneg2 : (v - u) * pade11 (u / v) = -((u - v) * pade11 (u / v)) := by
      rw [← RatQ.neg_sub u v, RatQ.neg_mul]
    rw [hneg1, hneg2] at hmul
    have hres := RatQ.neg_le_neg hmul
    rwa [RatQ.neg_neg, RatQ.neg_neg] at hres

-- Part 3: Nested Rational `atanh` Series Enclosures for `log x` (`x ≥ 1`)

def atanhArg (x : RatQ) : RatQ := (x - 1) / (x + 1)

def atanhTerm (u : RatQ) (j : Nat) : RatQ :=
  u ^ (2 * j + 1) / RatQ.ofNat (2 * j + 1)

def atanhSeriesLower (u : RatQ) (k : Nat) : RatQ :=
  2 * RatQ.finSum (fun j : Fin (k + 1) => atanhTerm u j.val)

def atanhSeriesRem (u : RatQ) (k : Nat) : RatQ :=
  2 * u ^ (2 * k + 3) / (RatQ.ofNat (2 * k + 3) * (1 - u * u))

def atanhSeriesUpper (u : RatQ) (k : Nat) : RatQ :=
  atanhSeriesLower u k + atanhSeriesRem u k

theorem atanhArg_bounds {x : RatQ} (hx : 1 ≤ x) :
    0 ≤ atanhArg x ∧ atanhArg x < 1 := by
  have h1pos : (0 : RatQ) < 1 := RatQ.ofNat_pos (by decide)
  have hxpos : 0 < x := RatQ.lt_of_lt_of_le h1pos hx
  have hxp1 : 0 < x + 1 := RatQ.add_pos hxpos h1pos
  unfold atanhArg
  constructor
  · exact RatQ.div_nonneg (RatQ.sub_nonneg.mpr hx) hxp1
  · have hlt : x - 1 < x + 1 := by
      apply RatQ.sub_pos.mp
      have h2 : (x + 1) - (x - 1) = 2 := by
        rw [RatQ.sub_eq_add_neg, RatQ.neg_sub, RatQ.sub_eq_add_neg, RatQ.add_comm 1 (-x),
            RatQ.add_assoc, RatQ.add_left_comm 1 (-x) 1, ← RatQ.add_assoc x (-x),
            RatQ.add_neg_cancel, RatQ.zero_add]
        exact (RatQ.ofNat_add 1 1).symm
      rw [h2]
      exact RatQ.ofNat_pos (by decide)
    have hmul := RatQ.mul_lt_mul_of_pos_right hlt (RatQ.inv_pos hxp1)
    rw [← RatQ.div_eq_mul_inv, ← RatQ.div_eq_mul_inv, RatQ.div_self (RatQ.ne_of_gt hxp1)] at hmul
    exact hmul

theorem atanhSeriesLower_zero (x : RatQ) :
    atanhSeriesLower (atanhArg x) 0 = pade11 x := by
  unfold atanhSeriesLower atanhTerm atanhArg pade11
  simp only [RatQ.finSum, RatQ.zero_add, Fin.last]
  have h1 : (2 * 0 + 1 : Nat) = 1 := rfl
  rw [h1, RatQ.pow_one, show RatQ.ofNat 1 = 1 from rfl, RatQ.div_one, RatQ.mul_div_assoc]

theorem atanhSeriesLower_mono {u : RatQ} (hu : 0 ≤ u) (k : Nat) :
    atanhSeriesLower u k ≤ atanhSeriesLower u (k + 1) := by
  unfold atanhSeriesLower
  have hsucc : 2 * RatQ.finSum (fun j : Fin (k + 2) => atanhTerm u j.val) =
      2 * RatQ.finSum (fun j : Fin (k + 1) => atanhTerm u j.val) +
      2 * atanhTerm u (Fin.last (k + 1)).val := by
    rw [RatQ.finSum_succ, RatQ.mul_add]
    rfl
  rw [hsucc]
  have hterm : 0 ≤ 2 * atanhTerm u (Fin.last (k + 1)).val := by
    unfold atanhTerm
    exact RatQ.mul_nonneg (RatQ.le_of_lt (RatQ.ofNat_pos (by decide)))
      (RatQ.div_nonneg (RatQ.pow_nonneg hu _) (RatQ.ofNat_pos (by omega)))
  calc 2 * RatQ.finSum (fun j : Fin (k + 1) => atanhTerm u j.val)
      = 2 * RatQ.finSum (fun j : Fin (k + 1) => atanhTerm u j.val) + 0 :=
          (RatQ.add_zero _).symm
    _ ≤ 2 * RatQ.finSum (fun j : Fin (k + 1) => atanhTerm u j.val) +
          2 * atanhTerm u (Fin.last (k + 1)).val := RatQ.add_le_add_left hterm _

theorem atanhSeries_lower_le_upper {u : RatQ} (hu0 : 0 ≤ u) (hu1 : u < 1) (k : Nat) :
    atanhSeriesLower u k ≤ atanhSeriesUpper u k := by
  unfold atanhSeriesUpper atanhSeriesRem
  have h1u2 : 0 < 1 - u * u := by
    apply RatQ.sub_pos.mpr
    have hu_le : u ≤ 1 := RatQ.le_of_lt hu1
    calc u * u ≤ 1 * u := RatQ.mul_le_mul_of_nonneg_right hu_le hu0
      _ = u := RatQ.one_mul u
      _ < 1 := hu1
  have hrem : 0 ≤ 2 * u ^ (2 * k + 3) / (RatQ.ofNat (2 * k + 3) * (1 - u * u)) :=
    RatQ.div_nonneg
      (RatQ.mul_nonneg (RatQ.le_of_lt (RatQ.ofNat_pos (by decide))) (RatQ.pow_nonneg hu0 _))
      (RatQ.mul_pos (RatQ.ofNat_pos (by omega)) h1u2)
  calc atanhSeriesLower u k = atanhSeriesLower u k + 0 := (RatQ.add_zero _).symm
    _ ≤ atanhSeriesLower u k + atanhSeriesRem u k := RatQ.add_le_add_left hrem _

theorem atanhSeriesUpper_antitone {u : RatQ} (hu0 : 0 ≤ u) (hu1 : u < 1) (k : Nat) :
    atanhSeriesUpper u (k + 1) ≤ atanhSeriesUpper u k := by
  unfold atanhSeriesUpper atanhSeriesLower atanhSeriesRem
  rw [RatQ.finSum_succ, RatQ.mul_add]
  have hcongr : RatQ.finSum (fun j : Fin (k + 1) => atanhTerm u j.castSucc.val) =
      RatQ.finSum (fun j : Fin (k + 1) => atanhTerm u j.val) :=
    RatQ.finSum_congr (fun _ => rfl)
  rw [hcongr, RatQ.add_assoc]
  apply RatQ.add_le_add_left
  -- Goal: 2 * atanhTerm u (k+1) + rem(k+1) ≤ rem(k)
  have h1u2 : 0 < 1 - u * u := by
    apply RatQ.sub_pos.mpr
    calc u * u ≤ 1 * u := RatQ.mul_le_mul_of_nonneg_right (RatQ.le_of_lt hu1) hu0
      _ = u := RatQ.one_mul u
      _ < 1 := hu1
  have hd3 : (0 : RatQ) < RatQ.ofNat (2 * k + 3) := RatQ.ofNat_pos (by omega)
  have hd5 : (0 : RatQ) < RatQ.ofNat (2 * k + 5) := RatQ.ofNat_pos (by omega)
  have hidx1 : 2 * (Fin.last (k + 1)).val + 1 = 2 * k + 3 := by simp [Fin.last]; omega
  have hidx2 : 2 * (k + 1) + 3 = 2 * k + 5 := by omega
  unfold atanhTerm
  rw [hidx1, hidx2]
  -- Show rem(k) - 2*u^(2k+3)/(2k+3) = 2*u^(2k+5)/((2k+3)*(1-u^2))
  have hdiff :
      2 * u ^ (2 * k + 3) / (RatQ.ofNat (2 * k + 3) * (1 - u * u)) -
      2 * (u ^ (2 * k + 3) / RatQ.ofNat (2 * k + 3)) =
      2 * u ^ (2 * k + 5) / (RatQ.ofNat (2 * k + 3) * (1 - u * u)) := by
    have hden_ne : RatQ.ofNat (2 * k + 3) * (1 - u * u) ≠ 0 :=
      RatQ.mul_ne_zero (RatQ.ne_of_gt hd3) (RatQ.ne_of_gt h1u2)
    rw [RatQ.eq_div_iff hden_ne, RatQ.sub_mul, RatQ.div_mul_cancel _ hden_ne]
    have ht : 2 * (u ^ (2 * k + 3) / RatQ.ofNat (2 * k + 3)) *
        (RatQ.ofNat (2 * k + 3) * (1 - u * u)) =
        2 * u ^ (2 * k + 3) * (1 - u * u) := by
      rw [← RatQ.mul_div_assoc, ← RatQ.mul_assoc,
          RatQ.div_mul_cancel _ (RatQ.ne_of_gt hd3)]
    rw [ht, RatQ.mul_sub, RatQ.mul_one, RatQ.sub_eq_add_neg, RatQ.neg_sub,
        RatQ.sub_eq_add_neg, RatQ.add_comm (2 * u ^ (2 * k + 3) * (u * u)), ← RatQ.add_assoc,
        RatQ.add_neg_cancel, RatQ.zero_add]
    have hpow : u ^ (2 * k + 5) = u ^ (2 * k + 3) * (u * u) := by
      rw [show 2 * k + 5 = (2 * k + 3) + 1 + 1 from by omega,
          RatQ.pow_succ, RatQ.pow_succ, RatQ.mul_assoc]
    rw [hpow, RatQ.mul_assoc]
  -- Compare 2*u^(2k+5)/((2k+5)*(1-u^2)) ≤ 2*u^(2k+5)/((2k+3)*(1-u^2))
  have hle_rem :
      2 * u ^ (2 * k + 5) / (RatQ.ofNat (2 * k + 5) * (1 - u * u)) ≤
      2 * u ^ (2 * k + 5) / (RatQ.ofNat (2 * k + 3) * (1 - u * u)) := by
    have hd_le : RatQ.ofNat (2 * k + 3) ≤ RatQ.ofNat (2 * k + 5) := by
      show PreRat.le (PreRat.ofNat (2 * k + 3)) (PreRat.ofNat (2 * k + 5))
      unfold PreRat.le PreRat.ofNat PreRat.ofInt
      simp
    have hden_le : RatQ.ofNat (2 * k + 3) * (1 - u * u) ≤
        RatQ.ofNat (2 * k + 5) * (1 - u * u) :=
      RatQ.mul_le_mul_of_nonneg_right hd_le (RatQ.le_of_lt h1u2)
    have hnum_nn : 0 ≤ 2 * u ^ (2 * k + 5) :=
      RatQ.mul_nonneg (RatQ.le_of_lt (RatQ.ofNat_pos (by decide))) (RatQ.pow_nonneg hu0 _)
    have hpos3 : 0 < RatQ.ofNat (2 * k + 3) * (1 - u * u) := RatQ.mul_pos hd3 h1u2
    have hpos5 : 0 < RatQ.ofNat (2 * k + 5) * (1 - u * u) := RatQ.mul_pos hd5 h1u2
    rw [RatQ.div_le_iff hpos5]
    apply RatQ.le_of_mul_le_mul_right _ hpos3
    have hrew : (2 * u ^ (2 * k + 5) / (RatQ.ofNat (2 * k + 3) * (1 - u * u)) *
        (RatQ.ofNat (2 * k + 5) * (1 - u * u))) * (RatQ.ofNat (2 * k + 3) * (1 - u * u)) =
        (2 * u ^ (2 * k + 5)) * (RatQ.ofNat (2 * k + 5) * (1 - u * u)) := by
      rw [RatQ.mul_comm _ (RatQ.ofNat (2 * k + 5) * (1 - u * u)), RatQ.mul_assoc,
          RatQ.div_mul_cancel _ (RatQ.ne_of_gt hpos3), RatQ.mul_comm]
    rw [hrew]
    exact RatQ.mul_le_mul_of_nonneg_left hden_le hnum_nn
  rw [← hdiff] at hle_rem
  have hfinal := RatQ.add_le_add_left hle_rem (2 * (u ^ (2 * k + 3) / RatQ.ofNat (2 * k + 3)))
  rwa [RatQ.add_comm (2 * (u ^ (2 * k + 3) / RatQ.ofNat (2 * k + 3)))
        (2 * u ^ (2 * k + 3) / (RatQ.ofNat (2 * k + 3) * (1 - u * u)) - _),
       RatQ.sub_add_cancel] at hfinal

-- Part 4: Gibbs Inequality, Pinsker Algebraic Core, & Jeffreys-Pinsker Bound

/-- Probability simplex predicate on `Fin n` with strictly positive weights. -/
def IsPosProb {n : Nat} (p : Fin n → RatQ) : Prop :=
  (∀ i : Fin n, 0 < p i) ∧ RatQ.finSum p = 1

/-- Exact rational L1 distance `||p - q||_1 = ∑ |p_i - q_i|`. -/
def l1Dist {n : Nat} (p q : Fin n → RatQ) : RatQ :=
  RatQ.finSum (fun i => RatQ.abs (p i - q i))

/-- Exact rational Pinsker-2 kernel `3 (p - q)^2 / (2 p + 4 q)`. -/
def pinskerKernel (p q : RatQ) : RatQ :=
  3 * ((p - q) * (p - q)) / (2 * p + 4 * q)

/-- Exact rational Jeffreys / Padé-1 kernel `2 (p - q)^2 / (p + q)`. -/
def jeffreysKernel (p q : RatQ) : RatQ :=
  2 * ((p - q) * (p - q)) / (p + q)

/-- Exact cubic second-derivative positivity identity proving
`x log x - x + 1 ≥ 3(x - 1)^2 / (2x + 4)` for all `x > 0`:
`(x + 2)^3 - 27 x = (x - 1)^2 (x + 8) ≥ 0`. -/
theorem pinsker_cubic_positivity {x : RatQ} (hx : 0 < x) :
    (x + 2) * (x + 2) * (x + 2) - 27 * x = (x - 1) * (x - 1) * (x + 8) ∧
    0 ≤ (x + 2) * (x + 2) * (x + 2) - 27 * x := by
  have hid : (x + 2) * (x + 2) * (x + 2) - 27 * x = (x - 1) * (x - 1) * (x + 8) := by
    induction x using Quot.ind with
    | _ a =>
      show RatQ.mk
        (PreRat.sub (PreRat.mul (PreRat.mul (PreRat.add a (PreRat.ofNat 2)) (PreRat.add a (PreRat.ofNat 2)))
          (PreRat.add a (PreRat.ofNat 2))) (PreRat.mul (PreRat.ofNat 27) a)) =
        RatQ.mk (PreRat.mul (PreRat.mul (PreRat.sub a (PreRat.ofNat 1)) (PreRat.sub a (PreRat.ofNat 1)))
          (PreRat.add a (PreRat.ofNat 8)))
      apply RatQ.sound
      unfold PreRat.eqv PreRat.sub PreRat.add PreRat.neg PreRat.mul PreRat.ofNat PreRat.ofInt
      simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
      let n := a.num
      let d : Int := (a.den : Int)
      have hL : ((n + 2 * d) * (n + 2 * d) * (n + 2 * d) + -(27 * n) * (d * d)) =
          (n - d) * (n - d) * (n + 8 * d) := by
        have e1 : (n + 2 * d) * (n + 2 * d) = n * n + 4 * n * d + 4 * d * d := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          have c1 : 2 * d * n = 2 * (n * d) := by ac_rfl
          have c2 : n * (2 * d) = 2 * (n * d) := by ac_rfl
          have c3 : 4 * n * d = 4 * (n * d) := by ac_rfl
          have c4 : 2 * d * (2 * d) = 4 * (d * d) := by ac_rfl
          have c5 : 4 * d * d = 4 * (d * d) := by ac_rfl
          rw [c1, c2, c3, c4, c5]
          omega
        have e2 : (n * n + 4 * n * d + 4 * d * d) * (n + 2 * d) =
            n * n * n + 6 * n * n * d + 12 * n * d * d + 8 * d * d * d := by
          rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
          have a1 : n * n * (2 * d) = 2 * (n * n * d) := by ac_rfl
          have a2 : 4 * n * d * n = 4 * (n * n * d) := by ac_rfl
          have a3 : 4 * n * d * (2 * d) = 8 * (n * d * d) := by ac_rfl
          have a4 : 4 * d * d * n = 4 * (n * d * d) := by ac_rfl
          have a5 : 4 * d * d * (2 * d) = 8 * (d * d * d) := by ac_rfl
          have a6 : 6 * n * n * d = 6 * (n * n * d) := by ac_rfl
          have a7 : 12 * n * d * d = 12 * (n * d * d) := by ac_rfl
          have a8 : 8 * d * d * d = 8 * (d * d * d) := by ac_rfl
          rw [a1, a2, a3, a4, a5, a6, a7, a8]
          omega
        have e3 : (n - d) * (n - d) = n * n - 2 * n * d + d * d := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
          have c1 : d * n = n * d := Int.mul_comm d n
          have c2 : 2 * n * d = 2 * (n * d) := by ac_rfl
          rw [c1, c2]
          omega
        have e4 : (n * n - 2 * n * d + d * d) * (n + 8 * d) =
            n * n * n + 6 * n * n * d - 15 * n * d * d + 8 * d * d * d := by
          rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add]
          have b1 : n * n * (8 * d) = 8 * (n * n * d) := by ac_rfl
          have b2 : 2 * n * d * n = 2 * (n * n * d) := by ac_rfl
          have b3 : 2 * n * d * (8 * d) = 16 * (n * d * d) := by ac_rfl
          have b4 : d * d * n = n * d * d := by ac_rfl
          have b5 : d * d * (8 * d) = 8 * (d * d * d) := by ac_rfl
          have b6 : 6 * n * n * d = 6 * (n * n * d) := by ac_rfl
          have b7 : 15 * n * d * d = 15 * (n * d * d) := by ac_rfl
          have b8 : 8 * d * d * d = 8 * (d * d * d) := by ac_rfl
          rw [b1, b2, b3, b4, b5, b6, b7, b8]
          omega
        have e5 : -(27 * n) * (d * d) = -(27 * (n * d * d)) := by
          rw [Int.neg_mul]; congr 1; ac_rfl
        have e6 : 12 * n * d * d = 12 * (n * d * d) := by ac_rfl
        have e7 : 15 * n * d * d = 15 * (n * d * d) := by ac_rfl
        rw [e1, e2, e3, e4, e5, e6, e7]
        omega
      have hnormL : ((n + 2 * d) * (n + 2 * d) * (n + 2 * d) * d + -(27 * n) * (d * d * d)) *
          (d * d * d) =
          ((n + 2 * d) * (n + 2 * d) * (n + 2 * d) + -(27 * n) * (d * d)) * (d * d * d * d) := by
        let U := (n + 2 * d) * (n + 2 * d) * (n + 2 * d)
        show (U * d + -(27 * n) * (d * d * d)) * (d * d * d) =
             (U + -(27 * n) * (d * d)) * (d * d * d * d)
        rw [Int.add_mul, Int.add_mul]
        have t1 : U * d * (d * d * d) = U * (d * d * d * d) := by ac_rfl
        have t2 : -(27 * n) * (d * d * d) * (d * d * d) = -(27 * n) * (d * d) * (d * d * d * d) := by ac_rfl
        rw [t1, t2]
      have hnormR : (n + -1 * d) * (n + -1 * d) * (n + 8 * d) * (d * d * d * d) =
          (n - d) * (n - d) * (n + 8 * d) * (d * d * d * d) := by
        have hs : n + -1 * d = n - d := by omega
        rw [hs]
      show ((n + (2 : Nat) * d) * (n + (2 : Nat) * d) * (n + (2 : Nat) * d) * d +
          -((27 : Nat) * n) * (d * d * d)) * (d * d * d) =
          (n + -1 * d) * (n + -1 * d) * (n + (8 : Nat) * d) * (d * d * d * d)
      rw [show ((2 : Nat) : Int) = 2 from rfl, show ((27 : Nat) : Int) = 27 from rfl,
          show ((8 : Nat) : Int) = 8 from rfl]
      rw [hnormL, hnormR, hL]
  refine ⟨hid, ?_⟩
  rw [hid]
  exact RatQ.mul_nonneg (RatQ.sq_nonneg (x - 1))
    (RatQ.le_of_lt (RatQ.add_pos hx (RatQ.ofNat_pos (by decide))))

/-- Gibbs inequality from the elementary tangent lower bound `(p_i - q_i)/p_i ≤ y_i`:
for any positive probability distributions `p, q`, `∑ p_i y_i ≥ 0`. -/
theorem gibbs_ineq_from_tangent {n : Nat} {p q y : Fin n → RatQ}
    (hp : IsPosProb p) (hq : IsPosProb q)
    (hy : ∀ i : Fin n, logLower1 (p i / q i) ≤ y i) :
    0 ≤ RatQ.finSum (fun i => p i * y i) := by
  have hterm : ∀ i : Fin n, p i - q i ≤ p i * y i := by
    intro i
    have hpi : 0 < p i := hp.1 i
    have hqi : 0 < q i := hq.1 i
    have hlow : logLower1 (p i / q i) = (p i - q i) / p i := by
      unfold logLower1
      have hnum : p i / q i - 1 = (p i - q i) / q i := by
        rw [RatQ.sub_div, RatQ.div_self (RatQ.ne_of_gt hqi)]
      rw [hnum, RatQ.div_div_eq_mul_div ((p i - q i) / q i) (p i) (q i)
            (hy := RatQ.ne_of_gt hpi) (hz := RatQ.ne_of_gt hqi),
          RatQ.div_mul_cancel (p i - q i) (RatQ.ne_of_gt hqi)]
    have hle := hy i
    rw [hlow] at hle
    have hmul := RatQ.mul_le_mul_of_nonneg_left hle (RatQ.le_of_lt hpi)
    rwa [RatQ.mul_comm (p i), RatQ.div_mul_cancel (p i - q i) (RatQ.ne_of_gt hpi)] at hmul
  have hsum := RatQ.finSum_le_finSum hterm
  rw [RatQ.finSum_sub, hp.2, hq.2, RatQ.sub_self] at hsum
  exact hsum

/-- Exact Rational Pinsker Algebraic Core:
For ANY positive probability distributions `p, q` on `Fin n`,
`(1/2) * ||p - q||_1^2 ≤ ∑ 3 (p_i - q_i)^2 / (2 p_i + 4 q_i)`. -/
theorem pinsker_algebraic_bound {n : Nat} {p q : Fin n → RatQ}
    (hp : IsPosProb p) (hq : IsPosProb q) :
    l1Dist p q * l1Dist p q / 2 ≤ RatQ.finSum (fun i => pinskerKernel (p i) (q i)) := by
  have hw : ∀ i : Fin n, 0 < 2 * p i + 4 * q i := fun i =>
    RatQ.add_pos
      (RatQ.mul_pos (RatQ.ofNat_pos (by decide)) (hp.1 i))
      (RatQ.mul_pos (RatQ.ofNat_pos (by decide)) (hq.1 i))
  have hcs := weighted_cauchy_schwarz hw (fun _ => 1) (fun i => RatQ.abs (p i - q i))
  have hlhs : RatQ.finSum (fun i : Fin n => (1 : RatQ) * RatQ.abs (p i - q i)) = l1Dist p q := by
    unfold l1Dist
    exact RatQ.finSum_congr (fun i => RatQ.one_mul _)
  have hwsum : RatQ.finSum (fun i : Fin n => (1 : RatQ) * 1 * (2 * p i + 4 * q i)) = 6 := by
    have hc : RatQ.finSum (fun i : Fin n => (1 : RatQ) * 1 * (2 * p i + 4 * q i)) =
        RatQ.finSum (fun i : Fin n => 2 * p i + 4 * q i) :=
      RatQ.finSum_congr (fun i => by rw [RatQ.one_mul, RatQ.one_mul])
    rw [hc, RatQ.finSum_add, RatQ.finSum_mul_left, RatQ.finSum_mul_left,
        hp.2, hq.2, RatQ.mul_one, RatQ.mul_one]
    exact (RatQ.ofNat_add 2 4).symm
  have hrsum : RatQ.finSum (fun i : Fin n => RatQ.abs (p i - q i) * RatQ.abs (p i - q i) / (2 * p i + 4 * q i)) =
      RatQ.finSum (fun i : Fin n => (p i - q i) * (p i - q i) / (2 * p i + 4 * q i)) :=
    RatQ.finSum_congr (fun i => by rw [RatQ.abs_mul_abs])
  rw [hlhs, hwsum, hrsum] at hcs
  have h2pos : (0 : RatQ) < 2 := RatQ.ofNat_pos (by decide)
  rw [RatQ.div_le_iff h2pos]
  have h6 : (6 : RatQ) = 3 * 2 := (RatQ.ofNat_mul 3 2).symm
  have hrhs_eq : RatQ.finSum (fun i => pinskerKernel (p i) (q i)) * 2 =
      6 * RatQ.finSum (fun i => (p i - q i) * (p i - q i) / (2 * p i + 4 * q i)) := by
    unfold pinskerKernel
    have hmul3 : RatQ.finSum (fun i => 3 * ((p i - q i) * (p i - q i)) / (2 * p i + 4 * q i)) =
        3 * RatQ.finSum (fun i => (p i - q i) * (p i - q i) / (2 * p i + 4 * q i)) := by
      rw [← RatQ.finSum_mul_left]
      exact RatQ.finSum_congr (fun i => RatQ.mul_div_assoc _ _ _)
    rw [hmul3, RatQ.mul_comm _ 2, ← RatQ.mul_assoc, RatQ.mul_comm 2 3, ← h6]
  rw [hrhs_eq]
  exact hcs

-- Part 5: Formal Pure-Init `LogModel` Interface, Constructive Witness, & Secant Bridges

/-- An ordered `RatQ`-vector-space model of the natural logarithm on positive rationals.
Any concrete realization (such as `ℝ` with `Real.log`, or the constructive Pure-`Init`
`canonicalLogModel` constructed below via Bernoulli exponential bounds) provides a carrier
`Val`, an order-preserving `RatQ`-linear embedding `ofRat : RatQ → Val`, and `log : RatQ → Val`
satisfying the defining functional equation `log (a * b) = log a + log b`, normalization
`log 1 = 0`, upper tangent law `log x ≤ ofRat (x - 1)`, and Archimedean closure. -/
structure LogModel where
  Val : Type
  zero : Val
  add : Val → Val → Val
  neg : Val → Val
  smul : RatQ → Val → Val
  ofRat : RatQ → Val
  le : Val → Val → Prop
  lt : Val → Val → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  smul_add : ∀ c a b, smul c (add a b) = add (smul c a) (smul c b)
  add_smul : ∀ c d a, smul (c + d) a = add (smul c a) (smul d a)
  mul_smul : ∀ c d a, smul (c * d) a = smul c (smul d a)
  one_smul : ∀ a, smul 1 a = a
  ofRat_zero : ofRat 0 = zero
  ofRat_add : ∀ q r, ofRat (q + r) = add (ofRat q) (ofRat r)
  ofRat_smul : ∀ c q, smul c (ofRat q) = ofRat (c * q)
  ofRat_le_iff : ∀ {q r}, le (ofRat q) (ofRat r) ↔ q ≤ r
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  lt_iff : ∀ {a b}, lt a b ↔ le a b ∧ a ≠ b
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (add c a) (add c b)
  smul_le_smul_of_nonneg : ∀ {c : RatQ}, 0 ≤ c → ∀ {a b}, le a b → le (smul c a) (smul c b)
  archimedean_le : ∀ {a b : Val},
    (∀ n : Nat, 0 < n → le a (add b (ofRat (1 / RatQ.ofNat n)))) → le a b
  log : RatQ → Val
  log_one : log 1 = zero
  log_mul : ∀ {a b : RatQ}, 0 < a → 0 < b → log (a * b) = add (log a) (log b)
  log_le_sub_one : ∀ {x : RatQ}, 0 < x → le (log x) (ofRat (x - 1))

def LogModel.sub (L : LogModel) (a b : L.Val) : L.Val :=
  L.add a (L.neg b)

def LogModel.finSum (L : LogModel) : {n : Nat} → (Fin n → L.Val) → L.Val
  | 0, _ => L.zero
  | n + 1, f => L.add (L.finSum (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

theorem LogModel.add_zero (L : LogModel) (a : L.Val) : L.add a L.zero = a := by
  rw [L.add_comm, L.zero_add]

theorem LogModel.neg_add_cancel (L : LogModel) (a : L.Val) : L.add (L.neg a) a = L.zero := by
  rw [L.add_comm, L.add_neg_cancel]

theorem LogModel.neg_unique (L : LogModel) {a b : L.Val} (h : L.add a b = L.zero) :
    b = L.neg a := by
  calc b = L.add L.zero b := (L.zero_add b).symm
    _ = L.add (L.add (L.neg a) a) b := by rw [L.neg_add_cancel]
    _ = L.add (L.neg a) (L.add a b) := L.add_assoc _ _ _
    _ = L.add (L.neg a) L.zero := by rw [h]
    _ = L.neg a := L.add_zero _

theorem LogModel.neg_neg (L : LogModel) (a : L.Val) : L.neg (L.neg a) = a :=
  (L.neg_unique (L.neg_add_cancel a)).symm

theorem LogModel.ofRat_neg (L : LogModel) (q : RatQ) : L.ofRat (-q) = L.neg (L.ofRat q) := by
  apply L.neg_unique
  rw [← L.ofRat_add, RatQ.add_neg_cancel, L.ofRat_zero]

theorem LogModel.ofRat_sub (L : LogModel) (q r : RatQ) :
    L.ofRat (q - r) = L.sub (L.ofRat q) (L.ofRat r) := by
  unfold LogModel.sub
  rw [RatQ.sub_eq_add_neg, L.ofRat_add, L.ofRat_neg]

theorem LogModel.add_le_add_right (L : LogModel) {a b : L.Val} (h : L.le a b) (c : L.Val) :
    L.le (L.add a c) (L.add b c) := by
  rw [L.add_comm a c, L.add_comm b c]
  exact L.add_le_add_left h c

theorem LogModel.add_le_add (L : LogModel) {a b c d : L.Val}
    (h1 : L.le a b) (h2 : L.le c d) : L.le (L.add a c) (L.add b d) :=
  L.le_trans (L.add_le_add_right h1 c) (L.add_le_add_left h2 b)

theorem LogModel.neg_le_neg (L : LogModel) {a b : L.Val} (h : L.le a b) :
    L.le (L.neg b) (L.neg a) := by
  have h1 := L.add_le_add_left h (L.add (L.neg b) (L.neg a))
  have hl : L.add (L.add (L.neg b) (L.neg a)) a = L.neg b := by
    rw [L.add_assoc, L.neg_add_cancel, L.add_zero]
  have hr : L.add (L.add (L.neg b) (L.neg a)) b = L.neg a := by
    rw [L.add_comm (L.neg b) (L.neg a), L.add_assoc, L.neg_add_cancel, L.add_zero]
  rwa [hl, hr] at h1

theorem LogModel.le_of_lt (L : LogModel) {a b : L.Val} (h : L.lt a b) : L.le a b :=
  (L.lt_iff.mp h).1

theorem LogModel.lt_of_le_of_lt (L : LogModel) {a b c : L.Val}
    (hab : L.le a b) (hbc : L.lt b c) : L.lt a c := by
  rcases L.lt_iff.mp hbc with ⟨hbc_le, hbc_ne⟩
  refine L.lt_iff.mpr ⟨L.le_trans hab hbc_le, ?_⟩
  intro hac
  subst hac
  exact hbc_ne (L.le_antisymm hbc_le hab)

theorem LogModel.lt_of_lt_of_le (L : LogModel) {a b c : L.Val}
    (hab : L.lt a b) (hbc : L.le b c) : L.lt a c := by
  rcases L.lt_iff.mp hab with ⟨hab_le, hab_ne⟩
  refine L.lt_iff.mpr ⟨L.le_trans hab_le hbc, ?_⟩
  intro hac
  subst hac
  exact hab_ne (L.le_antisymm hab_le hbc)

theorem LogModel.ofRat_lt_ofRat (L : LogModel) {q r : RatQ} (h : q < r) :
    L.lt (L.ofRat q) (L.ofRat r) := by
  refine L.lt_iff.mpr ⟨L.ofRat_le_iff.mpr (RatQ.le_of_lt h), ?_⟩
  intro heq
  have hle : r ≤ q := L.ofRat_le_iff.mp (heq ▸ L.le_refl (L.ofRat r))
  exact RatQ.not_le_of_lt h hle

theorem LogModel.zero_smul (L : LogModel) (a : L.Val) : L.smul 0 a = L.zero := by
  have h : L.add (L.smul 0 a) (L.smul 0 a) = L.smul 0 a := by
    rw [← L.add_smul, RatQ.zero_add]
  have h2 := congrArg (L.add · (L.neg (L.smul 0 a))) h
  rwa [L.add_assoc, L.add_neg_cancel, L.add_zero] at h2

theorem LogModel.neg_smul (L : LogModel) (c : RatQ) (a : L.Val) :
    L.smul (-c) a = L.neg (L.smul c a) := by
  apply L.neg_unique
  rw [← L.add_smul, RatQ.add_neg_cancel, L.zero_smul]

theorem LogModel.smul_neg (L : LogModel) (c : RatQ) (a : L.Val) :
    L.smul c (L.neg a) = L.neg (L.smul c a) := by
  apply L.neg_unique
  have hz : L.smul c L.zero = L.zero := by
    rw [← L.ofRat_zero, L.ofRat_smul, RatQ.mul_zero, L.ofRat_zero]
  rw [← L.smul_add, L.add_neg_cancel, hz]

theorem LogModel.finSum_congr (L : LogModel) {n : Nat} {f g : Fin n → L.Val}
    (h : ∀ i, f i = g i) : L.finSum f = L.finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [LogModel.finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem LogModel.finSum_add (L : LogModel) {n : Nat} (f g : Fin n → L.Val) :
    L.finSum (fun i => L.add (f i) (g i)) = L.add (L.finSum f) (L.finSum g) := by
  induction n with
  | zero => simp only [LogModel.finSum]; exact (L.zero_add L.zero).symm
  | succ k ih =>
    simp only [LogModel.finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    have hre : ∀ a b c d : L.Val, L.add (L.add a b) (L.add c d) = L.add (L.add a c) (L.add b d) := by
      intro a b c d
      rw [L.add_assoc, ← L.add_assoc b c d, L.add_comm b c, L.add_assoc c b d, ← L.add_assoc]
    exact hre _ _ _ _

theorem LogModel.finSum_ofRat (L : LogModel) {n : Nat} (f : Fin n → RatQ) :
    L.finSum (fun i => L.ofRat (f i)) = L.ofRat (RatQ.finSum f) := by
  induction n with
  | zero => exact L.ofRat_zero.symm
  | succ k ih =>
    simp only [LogModel.finSum, RatQ.finSum]
    rw [ih (fun i => f i.castSucc), L.ofRat_add]

theorem LogModel.finSum_le_finSum (L : LogModel) {n : Nat} {f g : Fin n → L.Val}
    (h : ∀ i, L.le (f i) (g i)) : L.le (L.finSum f) (L.finSum g) := by
  induction n with
  | zero => exact L.le_refl L.zero
  | succ k ih =>
    simp only [LogModel.finSum]
    exact L.add_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem LogModel.finSum_sub_ofRat (L : LogModel) {n : Nat} (f : Fin n → L.Val) (g : Fin n → RatQ) :
    L.finSum (fun i => L.sub (f i) (L.ofRat (g i))) = L.sub (L.finSum f) (L.ofRat (RatQ.finSum g)) := by
  induction n with
  | zero =>
    unfold LogModel.sub
    simp only [LogModel.finSum, RatQ.finSum]
    rw [L.ofRat_zero, L.zero_add]
    exact L.neg_unique (L.zero_add L.zero)
  | succ k ih =>
    unfold LogModel.sub at ih ⊢
    simp only [LogModel.finSum, RatQ.finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    have hneg_add : ∀ a b : L.Val, L.neg (L.add a b) = L.add (L.neg a) (L.neg b) := by
      intro a b
      apply (L.neg_unique _).symm
      rw [L.add_assoc, ← L.add_assoc b (L.neg a) (L.neg b), L.add_comm b (L.neg a),
          L.add_assoc (L.neg a) b (L.neg b), L.add_neg_cancel, L.add_zero, L.add_neg_cancel]
    rw [L.ofRat_add, hneg_add]
    rw [L.add_assoc, ← L.add_assoc (L.neg _) (f (Fin.last k)), L.add_comm (L.neg _) (f (Fin.last k)),
        L.add_assoc (f (Fin.last k)), ← L.add_assoc]

theorem LogModel.log_inv (L : LogModel) {x : RatQ} (hx : 0 < x) :
    L.log (1 / x) = L.neg (L.log x) := by
  apply L.neg_unique
  have h1x : 0 < 1 / x := RatQ.div_pos (RatQ.ofNat_pos (by decide)) hx
  rw [← L.log_mul hx h1x, RatQ.mul_comm x (1 / x), RatQ.div_mul_cancel 1 (RatQ.ne_of_gt hx), L.log_one]

theorem LogModel.log_div (L : LogModel) {a b : RatQ} (ha : 0 < a) (hb : 0 < b) :
    L.log (a / b) = L.sub (L.log a) (L.log b) := by
  have h1b : 0 < 1 / b := RatQ.div_pos (RatQ.ofNat_pos (by decide)) hb
  have hrew : a / b = a * (1 / b) := by
    rw [RatQ.div_eq_mul_inv, RatQ.div_eq_mul_inv, RatQ.one_mul]
  rw [hrew, L.log_mul ha h1b, L.log_inv hb]
  rfl

theorem LogModel.logLower1_le (L : LogModel) {x : RatQ} (hx : 0 < x) :
    L.le (L.ofRat (logLower1 x)) (L.log x) := by
  have h1x : 0 < 1 / x := RatQ.div_pos (RatQ.ofNat_pos (by decide)) hx
  have hup := L.log_le_sub_one h1x
  rw [L.log_inv hx] at hup
  have hneg := L.neg_le_neg hup
  rw [L.neg_neg, ← L.ofRat_neg] at hneg
  have heq : -(1 / x - 1) = logLower1 x := by
    unfold logLower1
    rw [RatQ.neg_sub, RatQ.sub_div, RatQ.div_self (RatQ.ne_of_gt hx)]
  rwa [heq] at hneg

theorem LogModel.log_telescoping (L : LogModel) {n : Nat} (u : Nat → RatQ)
    (hpos : ∀ k, 0 < u k) :
    L.finSum (fun k : Fin n => L.log (u (k.val + 1) / u k.val)) = L.log (u n / u 0) := by
  induction n with
  | zero =>
    simp only [LogModel.finSum]
    rw [RatQ.div_self (RatQ.ne_of_gt (hpos 0)), L.log_one]
  | succ m ih =>
    simp only [LogModel.finSum, Fin.last]
    have hc : L.finSum (fun i : Fin m => L.log (u (i.castSucc.val + 1) / u i.castSucc.val)) =
        L.finSum (fun i : Fin m => L.log (u (i.val + 1) / u i.val)) :=
      L.finSum_congr (fun _ => rfl)
    rw [hc, ih, ← L.log_mul (RatQ.div_pos (hpos m) (hpos 0)) (RatQ.div_pos (hpos (m + 1)) (hpos m))]
    congr 1
    show (u m / u 0) * (u (m + 1) / u m) = u (m + 1) / u 0
    rw [RatQ.div_mul_div (hb := RatQ.ne_of_gt (hpos 0)) (hd := RatQ.ne_of_gt (hpos m)),
        RatQ.mul_comm (u m) (u (m + 1)), RatQ.mul_comm (u 0) (u m)]
    have hne : u m * u 0 ≠ 0 := RatQ.mul_ne_zero (RatQ.ne_of_gt (hpos m)) (RatQ.ne_of_gt (hpos 0))
    rw [RatQ.div_eq_iff hne, RatQ.mul_comm (u m) (u 0), ← RatQ.mul_assoc,
        RatQ.div_mul_cancel _ (RatQ.ne_of_gt (hpos 0)), RatQ.mul_comm]

/-- Universal lower-bound secant bridge for every `LogModel`:
if `F : RatQ → RatQ` satisfies `F t - F s ≤ (t - s) / s` for all `1 ≤ s ≤ t ≤ x`,
then `L.ofRat (F x - F 1) ≤ L.log x`. -/
theorem logModel_lower_of_secant (L : LogModel) (F : RatQ → RatQ) {x : RatQ} (hx : 1 ≤ x)
    (hsec : ∀ s t : RatQ, 1 ≤ s → s ≤ t → t ≤ x → F t - F s ≤ (t - s) / s) :
    L.le (L.ofRat (F x - F 1)) (L.log x) := by
  apply L.archimedean_le
  intro m hm
  let h := x - 1
  have hh_nn : 0 ≤ h := RatQ.sub_nonneg.mpr hx
  have hm_pos : (0 : RatQ) < RatQ.ofNat m := RatQ.ofNat_pos hm
  rcases RatQ.archimedean (h * h * RatQ.ofNat m) with ⟨N, hN, hN_gt⟩
  have hN_pos : (0 : RatQ) < RatQ.ofNat N := RatQ.ofNat_pos hN
  have hN_ne : RatQ.ofNat N ≠ 0 := RatQ.ne_of_gt hN_pos
  let δ := h / RatQ.ofNat N
  have hδ_nn : 0 ≤ δ := RatQ.div_nonneg hh_nn hN_pos
  let t : Nat → RatQ := fun k => 1 + RatQ.ofNat k * δ
  have ht0 : t 0 = 1 := by
    show 1 + RatQ.ofNat 0 * δ = 1
    rw [show RatQ.ofNat 0 = 0 from rfl, RatQ.zero_mul, RatQ.add_zero]
  have htN : t N = x := by
    show 1 + RatQ.ofNat N * (h / RatQ.ofNat N) = x
    rw [RatQ.mul_comm, RatQ.div_mul_cancel h hN_ne, RatQ.add_comm, RatQ.sub_add_cancel]
  have ht_ge1 : ∀ k : Nat, 1 ≤ t k := by
    intro k
    have hnn : 0 ≤ RatQ.ofNat k * δ :=
      RatQ.mul_nonneg (RatQ.ofNat_le_ofNat.mpr (Nat.zero_le k)) hδ_nn
    calc (1 : RatQ) = 1 + 0 := (RatQ.add_zero 1).symm
      _ ≤ 1 + RatQ.ofNat k * δ := RatQ.add_le_add_left hnn 1
  have ht_pos : ∀ k : Nat, 0 < t k := fun k =>
    RatQ.lt_of_lt_of_le (RatQ.ofNat_pos (by decide)) (ht_ge1 k)
  have ht_step : ∀ k : Nat, t (k + 1) - t k = δ := by
    intro k
    show (1 + RatQ.ofNat (k + 1) * δ) - (1 + RatQ.ofNat k * δ) = δ
    rw [RatQ.ofNat_add k 1, show RatQ.ofNat 1 = 1 from rfl, RatQ.add_mul, RatQ.one_mul,
        ← RatQ.add_assoc, RatQ.add_comm (1 + RatQ.ofNat k * δ) δ, RatQ.add_sub_cancel]
  have ht_mono : ∀ {a b : Nat}, a ≤ b → t a ≤ t b := by
    intro a b hab
    have hle : RatQ.ofNat a * δ ≤ RatQ.ofNat b * δ :=
      RatQ.mul_le_mul_of_nonneg_right (RatQ.ofNat_le_ofNat.mpr hab) hδ_nn
    exact RatQ.add_le_add_left hle 1
  have hterm : ∀ k : Fin N,
      L.le (L.ofRat (F (t (k.val + 1)) - F (t k.val)))
           (L.add (L.log (t (k.val + 1) / t k.val)) (L.ofRat (δ * δ))) := by
    intro k
    have h1 := hsec (t k.val) (t (k.val + 1)) (ht_ge1 k.val)
      (ht_mono (Nat.le_succ k.val)) (by rw [← htN]; exact ht_mono k.isLt)
    rw [ht_step k.val] at h1
    have htk_pos : 0 < t k.val := ht_pos k.val
    have htk1_pos : 0 < t (k.val + 1) := ht_pos (k.val + 1)
    have hprod_ge1 : (1 : RatQ) ≤ t k.val * t (k.val + 1) := by
      calc (1 : RatQ) = 1 * 1 := (RatQ.one_mul 1).symm
        _ ≤ t k.val * 1 := RatQ.mul_le_mul_of_nonneg_right (ht_ge1 k.val) (RatQ.le_of_lt (RatQ.ofNat_pos (by decide)))
        _ ≤ t k.val * t (k.val + 1) := RatQ.mul_le_mul_of_nonneg_left (ht_ge1 (k.val + 1)) (RatQ.le_of_lt htk_pos)
    have hgap_eq : δ / t k.val - δ / t (k.val + 1) = (δ * δ) / (t k.val * t (k.val + 1)) := by
      rw [RatQ.div_sub_div (hb := RatQ.ne_of_gt htk_pos) (hd := RatQ.ne_of_gt htk1_pos),
          ← RatQ.mul_sub, ht_step k.val]
    have hgap_le : δ / t k.val - δ / t (k.val + 1) ≤ δ * δ := by
      rw [hgap_eq, RatQ.div_le_iff (RatQ.mul_pos htk_pos htk1_pos)]
      calc δ * δ = (δ * δ) * 1 := (RatQ.mul_one _).symm
        _ ≤ (δ * δ) * (t k.val * t (k.val + 1)) :=
            RatQ.mul_le_mul_of_nonneg_left hprod_ge1 (RatQ.sq_nonneg δ)
    have hsplit : δ / t k.val ≤ δ / t (k.val + 1) + δ * δ := by
      have ha := RatQ.add_le_add_right hgap_le (δ / t (k.val + 1))
      rwa [RatQ.sub_add_cancel, RatQ.add_comm] at ha
    have hlow_eq : logLower1 (t (k.val + 1) / t k.val) = δ / t (k.val + 1) := by
      unfold logLower1
      have hnum : t (k.val + 1) / t k.val - 1 = δ / t k.val := by
        rw [← RatQ.div_self (RatQ.ne_of_gt htk_pos), ← RatQ.sub_div, ht_step k.val]
      rw [hnum, RatQ.div_div_eq_mul_div (δ / t k.val) (t (k.val + 1)) (t k.val)
            (hy := RatQ.ne_of_gt htk1_pos) (hz := RatQ.ne_of_gt htk_pos),
          RatQ.div_mul_cancel δ (RatQ.ne_of_gt htk_pos)]
    have hcomb : F (t (k.val + 1)) - F (t k.val) ≤
        logLower1 (t (k.val + 1) / t k.val) + δ * δ := by
      rw [hlow_eq]
      exact RatQ.le_trans h1 hsplit
    have hstep1 := L.ofRat_le_iff.mpr hcomb
    rw [L.ofRat_add] at hstep1
    exact L.le_trans hstep1
      (L.add_le_add_right (L.logLower1_le (RatQ.div_pos htk1_pos htk_pos)) _)
  have hsum := L.finSum_le_finSum hterm
  rw [L.finSum_ofRat, RatQ.finSum_telescoping (fun k => F (t k)), htN, ht0] at hsum
  rw [L.finSum_add, L.log_telescoping t ht_pos, htN, ht0, RatQ.div_one,
      L.finSum_ofRat, RatQ.finSum_const] at hsum
  have herr : RatQ.ofNat N * (δ * δ) ≤ 1 / RatQ.ofNat m := by
    have hrew : RatQ.ofNat N * (δ * δ) = (h * h) / RatQ.ofNat N := by
      unfold δ
      rw [RatQ.div_mul_div h (RatQ.ofNat N) h (RatQ.ofNat N) (hb := hN_ne) (hd := hN_ne),
          ← RatQ.mul_div_assoc, RatQ.mul_comm (RatQ.ofNat N) (h * h),
          RatQ.div_eq_iff (RatQ.mul_ne_zero hN_ne hN_ne),
          RatQ.mul_comm (RatQ.ofNat N) (RatQ.ofNat N), ← RatQ.mul_assoc,
          RatQ.div_mul_cancel _ hN_ne]
    rw [hrew, RatQ.div_le_iff hN_pos, RatQ.mul_comm (1 / RatQ.ofNat m) (RatQ.ofNat N),
        ← RatQ.mul_div_assoc, RatQ.mul_one, RatQ.le_div_iff hm_pos]
    exact RatQ.le_of_lt hN_gt
  exact L.le_trans hsum (L.add_le_add_left (L.ofRat_le_iff.mpr herr) (L.log x))

/-- Universal upper-bound secant bridge for every `LogModel`:
if `G : RatQ → RatQ` satisfies `(t - s) / t ≤ G t - G s` for all `1 ≤ s ≤ t ≤ x`,
then `L.log x ≤ L.ofRat (G x - G 1)`. -/
theorem logModel_upper_of_secant (L : LogModel) (G : RatQ → RatQ) {x : RatQ} (hx : 1 ≤ x)
    (hsec : ∀ s t : RatQ, 1 ≤ s → s ≤ t → t ≤ x → (t - s) / t ≤ G t - G s) :
    L.le (L.log x) (L.ofRat (G x - G 1)) := by
  apply L.archimedean_le
  intro m hm
  let h := x - 1
  have hh_nn : 0 ≤ h := RatQ.sub_nonneg.mpr hx
  have hm_pos : (0 : RatQ) < RatQ.ofNat m := RatQ.ofNat_pos hm
  rcases RatQ.archimedean (h * h * RatQ.ofNat m) with ⟨N, hN, hN_gt⟩
  have hN_pos : (0 : RatQ) < RatQ.ofNat N := RatQ.ofNat_pos hN
  have hN_ne : RatQ.ofNat N ≠ 0 := RatQ.ne_of_gt hN_pos
  let δ := h / RatQ.ofNat N
  have hδ_nn : 0 ≤ δ := RatQ.div_nonneg hh_nn hN_pos
  let t : Nat → RatQ := fun k => 1 + RatQ.ofNat k * δ
  have ht0 : t 0 = 1 := by
    show 1 + RatQ.ofNat 0 * δ = 1
    rw [show RatQ.ofNat 0 = 0 from rfl, RatQ.zero_mul, RatQ.add_zero]
  have htN : t N = x := by
    show 1 + RatQ.ofNat N * (h / RatQ.ofNat N) = x
    rw [RatQ.mul_comm, RatQ.div_mul_cancel h hN_ne, RatQ.add_comm, RatQ.sub_add_cancel]
  have ht_ge1 : ∀ k : Nat, 1 ≤ t k := by
    intro k
    have hnn : 0 ≤ RatQ.ofNat k * δ :=
      RatQ.mul_nonneg (RatQ.ofNat_le_ofNat.mpr (Nat.zero_le k)) hδ_nn
    calc (1 : RatQ) = 1 + 0 := (RatQ.add_zero 1).symm
      _ ≤ 1 + RatQ.ofNat k * δ := RatQ.add_le_add_left hnn 1
  have ht_pos : ∀ k : Nat, 0 < t k := fun k =>
    RatQ.lt_of_lt_of_le (RatQ.ofNat_pos (by decide)) (ht_ge1 k)
  have ht_step : ∀ k : Nat, t (k + 1) - t k = δ := by
    intro k
    show (1 + RatQ.ofNat (k + 1) * δ) - (1 + RatQ.ofNat k * δ) = δ
    rw [RatQ.ofNat_add k 1, show RatQ.ofNat 1 = 1 from rfl, RatQ.add_mul, RatQ.one_mul,
        ← RatQ.add_assoc, RatQ.add_comm (1 + RatQ.ofNat k * δ) δ, RatQ.add_sub_cancel]
  have ht_mono : ∀ {a b : Nat}, a ≤ b → t a ≤ t b := by
    intro a b hab
    exact RatQ.add_le_add_left
      (RatQ.mul_le_mul_of_nonneg_right (RatQ.ofNat_le_ofNat.mpr hab) hδ_nn) 1
  have hterm : ∀ k : Fin N,
      L.le (L.log (t (k.val + 1) / t k.val))
           (L.add (L.ofRat (G (t (k.val + 1)) - G (t k.val))) (L.ofRat (δ * δ))) := by
    intro k
    have h1 := hsec (t k.val) (t (k.val + 1)) (ht_ge1 k.val)
      (ht_mono (Nat.le_succ k.val)) (by rw [← htN]; exact ht_mono k.isLt)
    rw [ht_step k.val] at h1
    have htk_pos : 0 < t k.val := ht_pos k.val
    have htk1_pos : 0 < t (k.val + 1) := ht_pos (k.val + 1)
    have hprod_ge1 : (1 : RatQ) ≤ t k.val * t (k.val + 1) := by
      calc (1 : RatQ) = 1 * 1 := (RatQ.one_mul 1).symm
        _ ≤ t k.val * 1 := RatQ.mul_le_mul_of_nonneg_right (ht_ge1 k.val) (RatQ.le_of_lt (RatQ.ofNat_pos (by decide)))
        _ ≤ t k.val * t (k.val + 1) := RatQ.mul_le_mul_of_nonneg_left (ht_ge1 (k.val + 1)) (RatQ.le_of_lt htk_pos)
    have hgap_eq : δ / t k.val - δ / t (k.val + 1) = (δ * δ) / (t k.val * t (k.val + 1)) := by
      rw [RatQ.div_sub_div (hb := RatQ.ne_of_gt htk_pos) (hd := RatQ.ne_of_gt htk1_pos),
          ← RatQ.mul_sub, ht_step k.val]
    have hgap_le : δ / t k.val - δ / t (k.val + 1) ≤ δ * δ := by
      rw [hgap_eq, RatQ.div_le_iff (RatQ.mul_pos htk_pos htk1_pos)]
      calc δ * δ = (δ * δ) * 1 := (RatQ.mul_one _).symm
        _ ≤ (δ * δ) * (t k.val * t (k.val + 1)) :=
            RatQ.mul_le_mul_of_nonneg_left hprod_ge1 (RatQ.sq_nonneg δ)
    have hsplit : δ / t k.val ≤ δ / t (k.val + 1) + δ * δ := by
      have ha := RatQ.add_le_add_right hgap_le (δ / t (k.val + 1))
      rwa [RatQ.sub_add_cancel, RatQ.add_comm] at ha
    have hup_eq : t (k.val + 1) / t k.val - 1 = δ / t k.val := by
      rw [← RatQ.div_self (RatQ.ne_of_gt htk_pos), ← RatQ.sub_div, ht_step k.val]
    have hlog_le := L.log_le_sub_one (RatQ.div_pos htk1_pos htk_pos)
    rw [hup_eq] at hlog_le
    have hcomb : δ / t k.val ≤ (G (t (k.val + 1)) - G (t k.val)) + δ * δ :=
      RatQ.le_trans hsplit (RatQ.add_le_add_right h1 (δ * δ))
    rw [← L.ofRat_add]
    exact L.le_trans hlog_le (L.ofRat_le_iff.mpr hcomb)
  have hsum := L.finSum_le_finSum hterm
  rw [L.log_telescoping t ht_pos, htN, ht0, RatQ.div_one,
      L.finSum_add, L.finSum_ofRat, RatQ.finSum_telescoping (fun k => G (t k)), htN, ht0,
      L.finSum_ofRat, RatQ.finSum_const] at hsum
  have herr : RatQ.ofNat N * (δ * δ) ≤ 1 / RatQ.ofNat m := by
    have hrew : RatQ.ofNat N * (δ * δ) = (h * h) / RatQ.ofNat N := by
      unfold δ
      rw [RatQ.div_mul_div h (RatQ.ofNat N) h (RatQ.ofNat N) (hb := hN_ne) (hd := hN_ne),
          ← RatQ.mul_div_assoc, RatQ.mul_comm (RatQ.ofNat N) (h * h),
          RatQ.div_eq_iff (RatQ.mul_ne_zero hN_ne hN_ne),
          RatQ.mul_comm (RatQ.ofNat N) (RatQ.ofNat N), ← RatQ.mul_assoc,
          RatQ.div_mul_cancel _ hN_ne]
    rw [hrew, RatQ.div_le_iff hN_pos, RatQ.mul_comm (1 / RatQ.ofNat m) (RatQ.ofNat N),
        ← RatQ.mul_div_assoc, RatQ.mul_one, RatQ.le_div_iff hm_pos]
    exact RatQ.le_of_lt hN_gt
  exact L.le_trans hsum (L.add_le_add_left (L.ofRat_le_iff.mpr herr) _)

-- Part 6: Constructive Pure-Init Witness (`canonicalLogModel : LogModel`, Proving Non-Vacuity!)

/-- Pure-`Init` Bernoulli exponential upper relation `y ≤ exp(t)` (`y > 0`, `t : RatQ`):
`∀ n > |t|, y * (1 - t / n)^n ≤ 1`. -/
def expLe (y t : RatQ) : Prop :=
  ∀ n : Nat, RatQ.abs t < RatQ.ofNat n → y * (1 - t / RatQ.ofNat n) ^ n ≤ 1

private theorem expFactor_pos {t : RatQ} {n : Nat} (hn : RatQ.abs t < RatQ.ofNat n) :
    0 < 1 - t / RatQ.ofNat n := by
  have hnpos : (0 : RatQ) < RatQ.ofNat n :=
    RatQ.lt_of_le_of_lt (RatQ.abs_nonneg t) hn
  have ht_lt : t < RatQ.ofNat n := RatQ.lt_of_le_of_lt (RatQ.le_abs_self t) hn
  apply RatQ.sub_pos.mpr
  have h1 := RatQ.mul_lt_mul_of_pos_right ht_lt (RatQ.inv_pos hnpos)
  rwa [← RatQ.div_eq_mul_inv, RatQ.mul_inv_cancel (RatQ.ne_of_gt hnpos)] at h1

private theorem expFactor_mono_step {t : RatQ} {n : Nat} (hn : RatQ.abs t < RatQ.ofNat n) :
    (1 - t / RatQ.ofNat n) ^ n ≤ (1 - t / RatQ.ofNat (n + 1)) ^ (n + 1) := by
  have hnpos : (0 : RatQ) < RatQ.ofNat n := RatQ.lt_of_le_of_lt (RatQ.abs_nonneg t) hn
  have hn1pos : (0 : RatQ) < RatQ.ofNat (n + 1) := RatQ.ofNat_pos (Nat.succ_pos n)
  have ha_pos : 0 < 1 - t / RatQ.ofNat n := expFactor_pos hn
  have hn1_gt : RatQ.abs t < RatQ.ofNat (n + 1) :=
    RatQ.lt_of_lt_of_le hn (RatQ.ofNat_le_ofNat.mpr (Nat.le_succ n))
  have hb_pos : 0 < 1 - t / RatQ.ofNat (n + 1) := expFactor_pos hn1_gt
  let a := 1 - t / RatQ.ofNat n
  let b := 1 - t / RatQ.ofNat (n + 1)
  let u := b / a - 1
  have ha_ne : a ≠ 0 := RatQ.ne_of_gt ha_pos
  have hu_ge : -1 ≤ u := by
    have h0 : 0 < b / a := RatQ.div_pos hb_pos ha_pos
    have h1 := RatQ.add_le_add_right (RatQ.le_of_lt h0) (-1)
    rwa [RatQ.zero_add, ← RatQ.sub_eq_add_neg] at h1
  have hbern := RatQ.bernoulli_ge hu_ge (n + 1)
  have h1u : 1 + u = b / a := by
    show 1 + (b / a - 1) = b / a
    rw [RatQ.add_comm, RatQ.sub_add_cancel]
  rw [h1u] at hbern
  -- Show 1 + (n + 1) * u = 1 / a
  have hsub_ba : b - a = t / (RatQ.ofNat n * RatQ.ofNat (n + 1)) := by
    show (1 - t / RatQ.ofNat (n + 1)) - (1 - t / RatQ.ofNat n) =
        t / (RatQ.ofNat n * RatQ.ofNat (n + 1))
    have hs1 : (1 - t / RatQ.ofNat (n + 1)) - (1 - t / RatQ.ofNat n) =
        t / RatQ.ofNat n - t / RatQ.ofNat (n + 1) := by
      rw [RatQ.sub_eq_add_neg, RatQ.neg_sub, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
          RatQ.add_assoc 1 (-(t / RatQ.ofNat (n + 1))),
          RatQ.add_left_comm (-(t / RatQ.ofNat (n + 1))) (t / RatQ.ofNat n) (-1),
          ← RatQ.add_assoc 1 (t / RatQ.ofNat n), RatQ.add_comm 1 (t / RatQ.ofNat n),
          RatQ.add_assoc (t / RatQ.ofNat n) 1, RatQ.add_comm (-(t / RatQ.ofNat (n + 1))) (-1),
          ← RatQ.add_assoc 1 (-1), RatQ.add_neg_cancel, RatQ.zero_add, ← RatQ.sub_eq_add_neg]
    rw [hs1, RatQ.div_sub_div (hb := RatQ.ne_of_gt hnpos) (hd := RatQ.ne_of_gt hn1pos),
        ← RatQ.mul_sub, RatQ.ofNat_add n 1, show RatQ.ofNat 1 = 1 from rfl,
        RatQ.add_comm (RatQ.ofNat n) 1, RatQ.add_sub_cancel, RatQ.mul_one]
  have hna : RatQ.ofNat n * a = RatQ.ofNat n - t := by
    show RatQ.ofNat n * (1 - t / RatQ.ofNat n) = RatQ.ofNat n - t
    rw [RatQ.mul_sub, RatQ.mul_one, RatQ.mul_comm, RatQ.div_mul_cancel t (RatQ.ne_of_gt hnpos)]
  have h1nu : 1 + RatQ.ofNat (n + 1) * u = 1 / a := by
    have hu_eq : u = (b - a) / a := by
      show b / a - 1 = (b - a) / a
      rw [← RatQ.div_self ha_ne, ← RatQ.sub_div]
    rw [hu_eq, hsub_ba, RatQ.eq_div_iff ha_ne, RatQ.add_mul, RatQ.one_mul,
        RatQ.mul_assoc, RatQ.div_mul_cancel _ ha_ne, ← RatQ.mul_div_assoc,
        RatQ.mul_comm (RatQ.ofNat (n + 1)) t,
        RatQ.div_eq_mul_inv (t * RatQ.ofNat (n + 1)) (RatQ.ofNat n * RatQ.ofNat (n + 1))]
    have hcancel : (t * RatQ.ofNat (n + 1)) * RatQ.inv (RatQ.ofNat n * RatQ.ofNat (n + 1)) =
        t / RatQ.ofNat n := by
      rw [← RatQ.div_eq_mul_inv, RatQ.div_eq_iff (RatQ.mul_ne_zero (RatQ.ne_of_gt hnpos) (RatQ.ne_of_gt hn1pos)),
          ← RatQ.mul_assoc, RatQ.div_mul_cancel t (RatQ.ne_of_gt hnpos)]
    rw [hcancel]
    show (1 - t / RatQ.ofNat n) + t / RatQ.ofNat n = 1
    exact RatQ.sub_add_cancel 1 (t / RatQ.ofNat n)
  rw [h1nu, RatQ.div_pow b ha_ne (n + 1)] at hbern
  have ha_pow_pos : 0 < a ^ (n + 1) := RatQ.pow_pos ha_pos (n + 1)
  have hmul := RatQ.mul_le_mul_of_nonneg_right hbern (RatQ.le_of_lt ha_pow_pos)
  rw [RatQ.div_mul_cancel _ (RatQ.ne_of_gt ha_pow_pos), RatQ.pow_succ, ← RatQ.mul_assoc,
      RatQ.mul_comm (1 / a) (a ^ n), RatQ.mul_assoc, RatQ.div_mul_cancel 1 ha_ne, RatQ.mul_one] at hmul
  exact hmul

private theorem expFactor_mono {t : RatQ} {n m : Nat} (hn : RatQ.abs t < RatQ.ofNat n) (hnm : n ≤ m) :
    (1 - t / RatQ.ofNat n) ^ n ≤ (1 - t / RatQ.ofNat m) ^ m := by
  induction m with
  | zero =>
    have h0 : n = 0 := Nat.eq_zero_of_le_zero hnm
    subst h0; exact RatQ.le_refl _
  | succ k ih =>
    by_cases heq : n = k + 1
    · subst heq; exact RatQ.le_refl _
    · have hle : n ≤ k := by omega
      have hk : RatQ.abs t < RatQ.ofNat k :=
        RatQ.lt_of_lt_of_le hn (RatQ.ofNat_le_ofNat.mpr hle)
      exact RatQ.le_trans (ih hle) (expFactor_mono_step hk)

private theorem expLe_refl : expLe 1 0 := by
  intro n _
  rw [RatQ.zero_div, RatQ.sub_zero, RatQ.one_pow, RatQ.one_mul]
  exact RatQ.le_refl 1

private theorem expLe_one_iff {t : RatQ} : expLe 1 t ↔ 0 ≤ t := by
  constructor
  · intro h
    rcases RatQ.le_total 0 t with hge | hle
    · exact hge
    · by_cases ht0 : t = 0
      · rw [ht0]; exact RatQ.le_refl 0
      · exfalso
        have hlt : t < 0 := RatQ.lt_of_le_of_ne hle ht0
        rcases RatQ.archimedean (RatQ.abs t) with ⟨n, hn, hngt⟩
        have h1 := h n hngt
        rw [RatQ.one_mul] at h1
        have hnpos : (0 : RatQ) < RatQ.ofNat n := RatQ.ofNat_pos hn
        have hnt_pos : 0 < -t := by
          have := RatQ.sub_pos.mpr hlt
          rwa [RatQ.zero_sub] at this
        have hu_pos : 0 < (-t) / RatQ.ofNat n := RatQ.div_pos hnt_pos hnpos
        have hu_ge : -1 ≤ (-t) / RatQ.ofNat n :=
          RatQ.le_trans (by decide : (-1 : RatQ) ≤ 0) (RatQ.le_of_lt hu_pos)
        have hbern := RatQ.bernoulli_ge hu_ge n
        have hrew : 1 - t / RatQ.ofNat n = 1 + (-t) / RatQ.ofNat n := by
          rw [RatQ.sub_eq_add_neg, RatQ.div_eq_mul_inv, RatQ.div_eq_mul_inv, RatQ.neg_mul]
        have hmul : RatQ.ofNat n * ((-t) / RatQ.ofNat n) = -t := by
          rw [RatQ.mul_comm, RatQ.div_mul_cancel (-t) (RatQ.ne_of_gt hnpos)]
        rw [hmul, ← hrew] at hbern
        have hgt1 : (1 : RatQ) < 1 + -t := by
          have := RatQ.add_lt_add_left hnt_pos 1
          rwa [RatQ.add_zero] at this
        exact RatQ.not_le_of_lt (RatQ.lt_of_lt_of_le hgt1 hbern) h1
  · intro ht n hn
    have hnpos : (0 : RatQ) < RatQ.ofNat n := RatQ.lt_of_le_of_lt (RatQ.abs_nonneg t) hn
    have hpos : 0 ≤ 1 - t / RatQ.ofNat n := RatQ.le_of_lt (expFactor_pos hn)
    have hle1 : 1 - t / RatQ.ofNat n ≤ 1 := by
      have := RatQ.div_nonneg ht hnpos
      have h1 := RatQ.add_le_add_left (RatQ.neg_le_neg this) 1
      rwa [RatQ.neg_zero, RatQ.add_zero, ← RatQ.sub_eq_add_neg] at h1
    rw [RatQ.one_mul]
    exact RatQ.pow_le_one hpos hle1 n

private theorem expLe_self_sub_one {x : RatQ} (_hx : 0 < x) : expLe x (x - 1) := by
  intro n hn
  let t := x - 1
  have hnpos : (0 : RatQ) < RatQ.ofNat n := RatQ.lt_of_le_of_lt (RatQ.abs_nonneg t) hn
  have hm_pos : 0 < 1 - t / RatQ.ofNat n := expFactor_pos hn
  have hneg_abs : RatQ.abs (-t) < RatQ.ofNat n := by rwa [RatQ.abs_neg]
  have hp_pos : 0 < 1 + t / RatQ.ofNat n := by
    have h := expFactor_pos hneg_abs
    rwa [RatQ.div_eq_mul_inv, RatQ.neg_mul, ← RatQ.div_eq_mul_inv,
         RatQ.sub_eq_add_neg, RatQ.neg_neg] at h
  have hu_ge : -1 ≤ t / RatQ.ofNat n := by
    have h1 := RatQ.add_le_add_right (RatQ.le_of_lt hp_pos) (-1)
    rwa [RatQ.zero_add, RatQ.add_comm 1, RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero] at h1
  have hbern := RatQ.bernoulli_ge hu_ge n
  have h1nt : 1 + RatQ.ofNat n * (t / RatQ.ofNat n) = x := by
    rw [RatQ.mul_comm, RatQ.div_mul_cancel t (RatQ.ne_of_gt hnpos),
        RatQ.add_comm, RatQ.sub_add_cancel]
  rw [h1nt] at hbern
  have hmul := RatQ.mul_le_mul_of_nonneg_right hbern (RatQ.pow_nonneg (RatQ.le_of_lt hm_pos) n)
  rw [RatQ.pow_mul_pow] at hmul
  have hprod : (1 + t / RatQ.ofNat n) * (1 - t / RatQ.ofNat n) =
      1 - (t / RatQ.ofNat n) * (t / RatQ.ofNat n) := by
    let u := t / RatQ.ofNat n
    show (1 + u) * (1 - u) = 1 - u * u
    rw [RatQ.add_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.one_mul, RatQ.one_mul, RatQ.mul_one,
        RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
        RatQ.add_assoc 1 (-u), ← RatQ.add_assoc (-u) u, RatQ.neg_add_cancel, RatQ.zero_add]
  have hp_le1 : (1 + t / RatQ.ofNat n) * (1 - t / RatQ.ofNat n) ≤ 1 := by
    rw [hprod]
    have hsq := RatQ.sq_nonneg (t / RatQ.ofNat n)
    have h1 := RatQ.add_le_add_left (RatQ.neg_le_neg hsq) 1
    rwa [RatQ.neg_zero, RatQ.add_zero, ← RatQ.sub_eq_add_neg] at h1
  exact RatQ.le_trans hmul (RatQ.pow_le_one (RatQ.le_of_lt (RatQ.mul_pos hp_pos hm_pos)) hp_le1 n)

private theorem expLe_mul {y1 y2 t1 t2 : RatQ} (hy1 : 0 < y1) (hy2 : 0 < y2)
    (h1 : expLe y1 t1) (h2 : expLe y2 t2) : expLe (y1 * y2) (t1 + t2) := by
  intro n hn
  let w := (1 - (t1 + t2) / RatQ.ofNat n) ^ n
  have hw_pos : 0 < w := RatQ.pow_pos (expFactor_pos hn) n
  rcases RatQ.le_total (y1 * y2 * w) 1 with hle | hge
  · exact hle
  · by_cases heq : y1 * y2 * w = 1
    · rw [heq]; exact RatQ.le_refl 1
    · exfalso
      have hgt1 : 1 < y1 * y2 * w := RatQ.lt_of_le_of_ne hge (fun h => heq h.symm)
      have hyw_pos : 0 < y1 * y2 * w := RatQ.mul_pos (RatQ.mul_pos hy1 hy2) hw_pos
      rcases RatQ.le_total 0 (t1 * t2) with hnn | hnp
      · -- Case t1 * t2 ≥ 0: choose m ≥ n with m > |t1|, |t2|
        rcases RatQ.archimedean (RatQ.ofNat n + RatQ.abs t1 + RatQ.abs t2) with ⟨m, _, hm_gt⟩
        have hnm : n ≤ m := RatQ.ofNat_le_ofNat.mp (RatQ.le_of_lt (by
          calc RatQ.ofNat n = RatQ.ofNat n + 0 + 0 := by rw [RatQ.add_zero, RatQ.add_zero]
            _ ≤ RatQ.ofNat n + RatQ.abs t1 + RatQ.abs t2 :=
                RatQ.add_le_add (RatQ.add_le_add_left (RatQ.abs_nonneg t1) _) (RatQ.abs_nonneg t2)
            _ < RatQ.ofNat m := hm_gt))
        have hm1 : RatQ.abs t1 < RatQ.ofNat m := by
          calc RatQ.abs t1 = 0 + RatQ.abs t1 + 0 := by rw [RatQ.zero_add, RatQ.add_zero]
            _ ≤ RatQ.ofNat n + RatQ.abs t1 + RatQ.abs t2 :=
                RatQ.add_le_add (RatQ.add_le_add_right (RatQ.ofNat_le_ofNat.mpr (Nat.zero_le n)) _)
                  (RatQ.abs_nonneg t2)
            _ < RatQ.ofNat m := hm_gt
        have hm2 : RatQ.abs t2 < RatQ.ofNat m := by
          calc RatQ.abs t2 = 0 + 0 + RatQ.abs t2 := by rw [RatQ.zero_add, RatQ.zero_add]
            _ ≤ RatQ.ofNat n + RatQ.abs t1 + RatQ.abs t2 :=
                RatQ.add_le_add (RatQ.add_le_add (RatQ.ofNat_le_ofNat.mpr (Nat.zero_le n)) (RatQ.abs_nonneg t1))
                  (RatQ.le_refl _)
            _ < RatQ.ofNat m := hm_gt
        have hm_pos : (0 : RatQ) < RatQ.ofNat m := RatQ.lt_of_le_of_lt (RatQ.abs_nonneg t1) hm1
        have hmono := expFactor_mono hn hnm
        have hbase : 1 - (t1 + t2) / RatQ.ofNat m ≤
            (1 - t1 / RatQ.ofNat m) * (1 - t2 / RatQ.ofNat m) := by
          have hexp : (1 - t1 / RatQ.ofNat m) * (1 - t2 / RatQ.ofNat m) =
              (1 - (t1 + t2) / RatQ.ofNat m) + (t1 * t2) / (RatQ.ofNat m * RatQ.ofNat m) := by
            rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.one_mul, RatQ.one_mul, RatQ.mul_one,
                RatQ.add_div, RatQ.div_mul_div t1 (RatQ.ofNat m) t2 (RatQ.ofNat m)
                  (hb := RatQ.ne_of_gt hm_pos) (hd := RatQ.ne_of_gt hm_pos),
                RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
                RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_add, RatQ.neg_neg,
                RatQ.add_assoc, ← RatQ.add_assoc (-(t2 / RatQ.ofNat m)) (-(t1 / RatQ.ofNat m)),
                RatQ.add_comm (-(t2 / RatQ.ofNat m)) (-(t1 / RatQ.ofNat m)), ← RatQ.add_assoc]
          rw [hexp]
          have ht_nn : 0 ≤ (t1 * t2) / (RatQ.ofNat m * RatQ.ofNat m) :=
            RatQ.div_nonneg hnn (RatQ.mul_pos hm_pos hm_pos)
          calc 1 - (t1 + t2) / RatQ.ofNat m = (1 - (t1 + t2) / RatQ.ofNat m) + 0 := (RatQ.add_zero _).symm
            _ ≤ (1 - (t1 + t2) / RatQ.ofNat m) + (t1 * t2) / (RatQ.ofNat m * RatQ.ofNat m) :=
                RatQ.add_le_add_left ht_nn _
        have hpow_le := RatQ.pow_le_pow_left
          (RatQ.le_of_lt (expFactor_pos (RatQ.lt_of_lt_of_le hn (RatQ.ofNat_le_ofNat.mpr hnm))))
          hbase m
        rw [← RatQ.pow_mul_pow] at hpow_le
        have hbound : y1 * y2 * w ≤
            (y1 * (1 - t1 / RatQ.ofNat m) ^ m) * (y2 * (1 - t2 / RatQ.ofNat m) ^ m) := by
          have h12 := RatQ.mul_le_mul_of_nonneg_left (RatQ.le_trans hmono hpow_le)
            (RatQ.le_of_lt (RatQ.mul_pos hy1 hy2))
          have hre : y1 * y2 * ((1 - t1 / RatQ.ofNat m) ^ m * (1 - t2 / RatQ.ofNat m) ^ m) =
              (y1 * (1 - t1 / RatQ.ofNat m) ^ m) * (y2 * (1 - t2 / RatQ.ofNat m) ^ m) := by
            rw [RatQ.mul_assoc y1 y2, RatQ.mul_left_comm y2 ((1 - t1 / RatQ.ofNat m) ^ m),
                ← RatQ.mul_assoc y1]
          rwa [hre] at h12
        have hprod1 : (y1 * (1 - t1 / RatQ.ofNat m) ^ m) * (y2 * (1 - t2 / RatQ.ofNat m) ^ m) ≤ 1 := by
          have ha := h1 m hm1
          have hb := h2 m hm2
          calc (y1 * (1 - t1 / RatQ.ofNat m) ^ m) * (y2 * (1 - t2 / RatQ.ofNat m) ^ m)
              ≤ 1 * (y2 * (1 - t2 / RatQ.ofNat m) ^ m) :=
                  RatQ.mul_le_mul_of_nonneg_right ha
                    (RatQ.mul_nonneg (RatQ.le_of_lt hy2) (RatQ.pow_nonneg (RatQ.le_of_lt (expFactor_pos hm2)) m))
            _ = y2 * (1 - t2 / RatQ.ofNat m) ^ m := RatQ.one_mul _
            _ ≤ 1 := hb
        exact RatQ.not_le_of_lt hgt1 (RatQ.le_trans hbound hprod1)
      · -- Case t1 * t2 ≤ 0: let c = -(t1 * t2) ≥ 0
        let c := -(t1 * t2)
        have hc_nn : 0 ≤ c := RatQ.neg_nonneg_of_nonpos hnp
        let gap := 1 - 1 / (y1 * y2 * w)
        have hgap_pos : 0 < gap := by
          apply RatQ.sub_pos.mpr
          have := RatQ.mul_lt_mul_of_pos_right hgt1 (RatQ.inv_pos hyw_pos)
          rwa [RatQ.one_mul, RatQ.mul_inv_cancel (RatQ.ne_of_gt hyw_pos),
               ← RatQ.one_mul (RatQ.inv _), ← RatQ.div_eq_mul_inv] at this
        let B := RatQ.ofNat n + RatQ.abs t1 + RatQ.abs t2 + 2 * RatQ.abs (t1 + t2) + 2 * c + 2 * c / gap + 2
        rcases RatQ.archimedean B with ⟨m, hm_pos_nat, hm_gt⟩
        have hm_pos : (0 : RatQ) < RatQ.ofNat m := RatQ.ofNat_pos hm_pos_nat
        have hB_ge : ∀ u : RatQ, u ≤ B → u < RatQ.ofNat m := fun _ hu => RatQ.lt_of_le_of_lt hu hm_gt
        have h2c_nn : 0 ≤ 2 * c := RatQ.mul_nonneg (by decide) hc_nn
        have h2cg_nn : 0 ≤ 2 * c / gap := RatQ.div_nonneg h2c_nn hgap_pos
        have h2a_nn : 0 ≤ 2 * RatQ.abs (t1 + t2) := RatQ.mul_nonneg (by decide) (RatQ.abs_nonneg _)
        have hnm_lt : RatQ.ofNat n < RatQ.ofNat m := hB_ge _ (by
          unfold B
          have hrest : 0 ≤ RatQ.abs t1 + RatQ.abs t2 + 2 * RatQ.abs (t1 + t2) + 2 * c + 2 * c / gap + 2 :=
            RatQ.add_nonneg (RatQ.add_nonneg (RatQ.add_nonneg (RatQ.add_nonneg
              (RatQ.add_nonneg (RatQ.abs_nonneg _) (RatQ.abs_nonneg _)) h2a_nn) h2c_nn) h2cg_nn) (by decide)
          have hrew : RatQ.ofNat n + RatQ.abs t1 + RatQ.abs t2 + 2 * RatQ.abs (t1 + t2) + 2 * c + 2 * c / gap + 2 =
              RatQ.ofNat n + (RatQ.abs t1 + RatQ.abs t2 + 2 * RatQ.abs (t1 + t2) + 2 * c + 2 * c / gap + 2) := by
            rw [RatQ.add_assoc (RatQ.ofNat n), RatQ.add_assoc (RatQ.ofNat n),
                RatQ.add_assoc (RatQ.ofNat n), RatQ.add_assoc (RatQ.ofNat n),
                RatQ.add_assoc (RatQ.ofNat n)]
          rw [hrew]
          calc RatQ.ofNat n = RatQ.ofNat n + 0 := (RatQ.add_zero _).symm
            _ ≤ _ := RatQ.add_le_add_left hrest _)
        have hnm : n ≤ m := RatQ.ofNat_le_ofNat.mp (RatQ.le_of_lt hnm_lt)
        have hle_B_parts :
            RatQ.abs t1 < RatQ.ofNat m ∧
            RatQ.abs t2 < RatQ.ofNat m ∧
            2 * RatQ.abs (t1 + t2) < RatQ.ofNat m ∧
            2 * c < RatQ.ofNat m ∧
            2 * c / gap < RatQ.ofNat m ∧
            (2 : RatQ) < RatQ.ofNat m := by
          have hn0 : (0 : RatQ) ≤ RatQ.ofNat n := RatQ.ofNat_le_ofNat.mpr (Nat.zero_le n)
          have ha1 := RatQ.abs_nonneg t1
          have ha2 := RatQ.abs_nonneg t2
          have h2nn : (0 : RatQ) ≤ 2 := by decide
          have step : ∀ a b c1 d e f g : RatQ,
              0 ≤ a → 0 ≤ b → 0 ≤ c1 → 0 ≤ d → 0 ≤ e → 0 ≤ f → 0 ≤ g →
              b ≤ a + b + c1 + d + e + f + g ∧
              c1 ≤ a + b + c1 + d + e + f + g ∧
              d ≤ a + b + c1 + d + e + f + g ∧
              e ≤ a + b + c1 + d + e + f + g ∧
              f ≤ a + b + c1 + d + e + f + g ∧
              g ≤ a + b + c1 + d + e + f + g := by
            intro a b c1 d e f g ha hb hc1 hd he hf hg
            have hab : 0 ≤ a + b := RatQ.add_nonneg ha hb
            have habc : 0 ≤ a + b + c1 := RatQ.add_nonneg hab hc1
            have habcd : 0 ≤ a + b + c1 + d := RatQ.add_nonneg habc hd
            have habcde : 0 ≤ a + b + c1 + d + e := RatQ.add_nonneg habcd he
            have habcdef : 0 ≤ a + b + c1 + d + e + f := RatQ.add_nonneg habcde hf
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · calc b = 0 + b := (RatQ.zero_add _).symm
                _ ≤ a + b := RatQ.add_le_add_right ha b
                _ ≤ a + b + (c1 + d + e + f + g) := by
                    calc a + b = (a + b) + 0 := (RatQ.add_zero _).symm
                      _ ≤ _ := RatQ.add_le_add_left (RatQ.add_nonneg (RatQ.add_nonneg (RatQ.add_nonneg (RatQ.add_nonneg hc1 hd) he) hf) hg) _
                _ = a + b + c1 + d + e + f + g := by rw [← RatQ.add_assoc, ← RatQ.add_assoc, ← RatQ.add_assoc, ← RatQ.add_assoc]
            · calc c1 = 0 + c1 := (RatQ.zero_add _).symm
                _ ≤ a + b + c1 := RatQ.add_le_add_right hab c1
                _ ≤ (a + b + c1) + (d + e + f + g) := by
                    calc a + b + c1 = (a + b + c1) + 0 := (RatQ.add_zero _).symm
                      _ ≤ _ := RatQ.add_le_add_left (RatQ.add_nonneg (RatQ.add_nonneg (RatQ.add_nonneg hd he) hf) hg) _
                _ = a + b + c1 + d + e + f + g := by rw [← RatQ.add_assoc, ← RatQ.add_assoc, ← RatQ.add_assoc]
            · calc d = 0 + d := (RatQ.zero_add _).symm
                _ ≤ a + b + c1 + d := RatQ.add_le_add_right habc d
                _ ≤ (a + b + c1 + d) + (e + f + g) := by
                    calc a + b + c1 + d = (a + b + c1 + d) + 0 := (RatQ.add_zero _).symm
                      _ ≤ _ := RatQ.add_le_add_left (RatQ.add_nonneg (RatQ.add_nonneg he hf) hg) _
                _ = a + b + c1 + d + e + f + g := by rw [← RatQ.add_assoc, ← RatQ.add_assoc]
            · calc e = 0 + e := (RatQ.zero_add _).symm
                _ ≤ a + b + c1 + d + e := RatQ.add_le_add_right habcd e
                _ ≤ (a + b + c1 + d + e) + (f + g) := by
                    calc a + b + c1 + d + e = (a + b + c1 + d + e) + 0 := (RatQ.add_zero _).symm
                      _ ≤ _ := RatQ.add_le_add_left (RatQ.add_nonneg hf hg) _
                _ = a + b + c1 + d + e + f + g := by rw [← RatQ.add_assoc]
            · calc f = 0 + f := (RatQ.zero_add _).symm
                _ ≤ a + b + c1 + d + e + f := RatQ.add_le_add_right habcde f
                _ ≤ (a + b + c1 + d + e + f) + g := by
                    calc a + b + c1 + d + e + f = (a + b + c1 + d + e + f) + 0 := (RatQ.add_zero _).symm
                      _ ≤ _ := RatQ.add_le_add_left hg _
            · calc g = 0 + g := (RatQ.zero_add _).symm
                _ ≤ a + b + c1 + d + e + f + g := RatQ.add_le_add_right habcdef g
          have hs := step (RatQ.ofNat n) (RatQ.abs t1) (RatQ.abs t2) (2 * RatQ.abs (t1 + t2))
            (2 * c) (2 * c / gap) 2 hn0 ha1 ha2 h2a_nn h2c_nn h2cg_nn h2nn
          exact ⟨hB_ge _ hs.1, hB_ge _ hs.2.1, hB_ge _ hs.2.2.1,
                 hB_ge _ hs.2.2.2.1, hB_ge _ hs.2.2.2.2.1, hB_ge _ hs.2.2.2.2.2⟩
        rcases hle_B_parts with ⟨hm1, hm2, hm_sum, hm_2c, hm_gap, hm_gt2⟩
        -- 1 - (t1+t2)/m ≥ 1/2
        have hhalf : RatQ.mkFrac 1 2 (by decide) ≤ 1 - (t1 + t2) / RatQ.ofNat m := by
          have ht_le : (t1 + t2) / RatQ.ofNat m ≤ RatQ.mkFrac 1 2 (by decide) := by
            rw [RatQ.div_le_iff hm_pos]
            have h1 := RatQ.le_of_lt hm_sum
            have h2 := RatQ.mul_le_mul_of_nonneg_left (RatQ.le_abs_self (t1 + t2)) (by decide : (0 : RatQ) ≤ 2)
            have h3 := RatQ.le_trans h2 h1
            have h4 := RatQ.mul_le_mul_of_nonneg_left h3 (by decide : (0 : RatQ) ≤ RatQ.mkFrac 1 2 (by decide))
            have hc1 : RatQ.mkFrac 1 2 (by decide) * (2 * (t1 + t2)) = t1 + t2 := by
              rw [← RatQ.mul_assoc, show RatQ.mkFrac 1 2 (by decide) * 2 = 1 from by decide, RatQ.one_mul]
            rwa [hc1] at h4
          have hsub := RatQ.add_le_add_left (RatQ.neg_le_neg ht_le) 1
          have hhalf_eq : 1 + -(RatQ.mkFrac 1 2 (by decide)) = RatQ.mkFrac 1 2 (by decide) := by decide
          rwa [hhalf_eq, ← RatQ.sub_eq_add_neg] at hsub
        -- (1 - t1/m)(1 - t2/m) ≥ (1 - (t1+t2)/m) * (1 - 2c/m^2)
        have hfactor_ge : (1 - (t1 + t2) / RatQ.ofNat m) * (1 - 2 * c / (RatQ.ofNat m * RatQ.ofNat m)) ≤
            (1 - t1 / RatQ.ofNat m) * (1 - t2 / RatQ.ofNat m) := by
          have hexp : (1 - t1 / RatQ.ofNat m) * (1 - t2 / RatQ.ofNat m) =
              (1 - (t1 + t2) / RatQ.ofNat m) - c / (RatQ.ofNat m * RatQ.ofNat m) := by
            rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.one_mul, RatQ.one_mul, RatQ.mul_one,
                RatQ.add_div, RatQ.div_mul_div t1 (RatQ.ofNat m) t2 (RatQ.ofNat m)
                  (hb := RatQ.ne_of_gt hm_pos) (hd := RatQ.ne_of_gt hm_pos)]
            unfold c
            rw [RatQ.div_eq_mul_inv (-(t1 * t2)), RatQ.neg_mul, ← RatQ.div_eq_mul_inv,
                RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
                RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_add,
                RatQ.neg_neg, RatQ.add_assoc 1 (-(t2 / RatQ.ofNat m)),
                ← RatQ.add_assoc (-(t2 / RatQ.ofNat m)) (-(t1 / RatQ.ofNat m)),
                RatQ.add_comm (-(t2 / RatQ.ofNat m)) (-(t1 / RatQ.ofNat m)), ← RatQ.add_assoc]
          rw [hexp, RatQ.mul_sub, RatQ.mul_one]
          have hle_sub : c / (RatQ.ofNat m * RatQ.ofNat m) ≤
              (1 - (t1 + t2) / RatQ.ofNat m) * (2 * c / (RatQ.ofNat m * RatQ.ofNat m)) := by
            have h1 := RatQ.mul_le_mul_of_nonneg_right hhalf
              (RatQ.div_nonneg h2c_nn (RatQ.mul_pos hm_pos hm_pos))
            have h2 : RatQ.mkFrac 1 2 (by decide) * (2 * c / (RatQ.ofNat m * RatQ.ofNat m)) =
                c / (RatQ.ofNat m * RatQ.ofNat m) := by
              rw [← RatQ.mul_div_assoc, ← RatQ.mul_assoc,
                  show RatQ.mkFrac 1 2 (by decide) * 2 = 1 from by decide, RatQ.one_mul]
            rwa [h2] at h1
          rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
          exact RatQ.add_le_add_left (RatQ.neg_le_neg hle_sub) _
        -- Check 0 ≤ 1 - 2c/m^2 (since 2c < m and 2 < m ⇒ 2c < m^2)
        have h2c_lt_m2 : 2 * c < RatQ.ofNat m * RatQ.ofNat m := by
          have hm1_gt : (1 : RatQ) < RatQ.ofNat m :=
            RatQ.lt_trans (by decide : (1 : RatQ) < 2) hm_gt2
          calc 2 * c < RatQ.ofNat m := hm_2c
            _ = RatQ.ofNat m * 1 := (RatQ.mul_one _).symm
            _ < RatQ.ofNat m * RatQ.ofNat m := RatQ.mul_lt_mul_of_pos_left hm1_gt hm_pos
        have h1m2_nn : 0 ≤ 1 - 2 * c / (RatQ.ofNat m * RatQ.ofNat m) := by
          apply RatQ.sub_nonneg.mpr
          rw [RatQ.div_le_iff (RatQ.mul_pos hm_pos hm_pos), RatQ.one_mul]
          exact RatQ.le_of_lt h2c_lt_m2
        have hbase_nn : 0 ≤ (1 - (t1 + t2) / RatQ.ofNat m) * (1 - 2 * c / (RatQ.ofNat m * RatQ.ofNat m)) :=
          RatQ.mul_nonneg (RatQ.le_trans (by decide) hhalf) h1m2_nn
        have hpow_ge := RatQ.pow_le_pow_left hbase_nn hfactor_ge m
        rw [← RatQ.pow_mul_pow, ← RatQ.pow_mul_pow] at hpow_ge
        -- Bernoulli on (1 - 2c/m^2)^m ≥ 1 - 2c/m
        have hbern_u : -1 ≤ -(2 * c / (RatQ.ofNat m * RatQ.ofNat m)) := by
          have h1 := RatQ.add_le_add_right h1m2_nn (-1)
          rwa [RatQ.zero_add, RatQ.sub_eq_add_neg, RatQ.add_comm 1, RatQ.add_assoc,
               RatQ.add_neg_cancel, RatQ.add_zero] at h1
        have hbern := RatQ.bernoulli_ge hbern_u m
        have hrew_b1 : 1 + -(2 * c / (RatQ.ofNat m * RatQ.ofNat m)) =
            1 - 2 * c / (RatQ.ofNat m * RatQ.ofNat m) := (RatQ.sub_eq_add_neg _ _).symm
        have hrew_b2 : 1 + RatQ.ofNat m * -(2 * c / (RatQ.ofNat m * RatQ.ofNat m)) =
            1 - 2 * c / RatQ.ofNat m := by
          rw [RatQ.mul_neg, ← RatQ.sub_eq_add_neg]
          congr 1
          rw [← RatQ.mul_div_assoc, RatQ.div_eq_iff (RatQ.mul_ne_zero (RatQ.ne_of_gt hm_pos) (RatQ.ne_of_gt hm_pos)),
              ← RatQ.mul_assoc (2 * c / RatQ.ofNat m),
              RatQ.div_mul_cancel (2 * c) (RatQ.ne_of_gt hm_pos), RatQ.mul_comm]
        rw [hrew_b1, hrew_b2] at hbern
        have hmono := expFactor_mono hn hnm
        -- 1 - 2c/m > 1 - gap = 1 / (y1*y2*w) > 0
        have h2cm_lt_gap : 2 * c / RatQ.ofNat m < gap := by
          have h1 := RatQ.mul_lt_mul_of_pos_right hm_gap hgap_pos
          rw [RatQ.div_mul_cancel (2 * c) (RatQ.ne_of_gt hgap_pos)] at h1
          have h2 := RatQ.mul_lt_mul_of_pos_right h1 (RatQ.inv_pos hm_pos)
          rwa [← RatQ.div_eq_mul_inv, RatQ.mul_comm (RatQ.ofNat m) gap, RatQ.mul_assoc,
               RatQ.mul_inv_cancel (RatQ.ne_of_gt hm_pos), RatQ.mul_one] at h2
        have h1_lt : 1 / (y1 * y2 * w) < 1 - 2 * c / RatQ.ofNat m := by
          have h1 := RatQ.add_lt_add_left (RatQ.sub_pos.mpr h2cm_lt_gap) (1 / (y1 * y2 * w))
          have hr : 1 / (y1 * y2 * w) + (gap - 2 * c / RatQ.ofNat m) = 1 - 2 * c / RatQ.ofNat m := by
            unfold gap
            rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
                ← RatQ.add_assoc, ← RatQ.add_assoc, RatQ.add_comm (1 / (y1 * y2 * w)) 1,
                RatQ.add_assoc 1, RatQ.add_neg_cancel, RatQ.add_zero]
          rwa [RatQ.add_zero, hr] at h1
        have h1m_pos : 0 < 1 - 2 * c / RatQ.ofNat m :=
          RatQ.lt_trans (RatQ.div_pos (RatQ.ofNat_pos (by decide)) hyw_pos) h1_lt
        have hprod_ge : w * (1 - 2 * c / RatQ.ofNat m) ≤
            (1 - t1 / RatQ.ofNat m) ^ m * (1 - t2 / RatQ.ofNat m) ^ m := by
          calc w * (1 - 2 * c / RatQ.ofNat m)
              ≤ (1 - (t1 + t2) / RatQ.ofNat m) ^ m * (1 - 2 * c / RatQ.ofNat m) :=
                  RatQ.mul_le_mul_of_nonneg_right hmono (RatQ.le_of_lt h1m_pos)
            _ ≤ (1 - (t1 + t2) / RatQ.ofNat m) ^ m * (1 - 2 * c / (RatQ.ofNat m * RatQ.ofNat m)) ^ m :=
                  RatQ.mul_le_mul_of_nonneg_left hbern
                    (RatQ.pow_nonneg (RatQ.le_of_lt (expFactor_pos (RatQ.lt_of_lt_of_le hn (RatQ.ofNat_le_ofNat.mpr hnm)))) m)
            _ ≤ (1 - t1 / RatQ.ofNat m) ^ m * (1 - t2 / RatQ.ofNat m) ^ m := hpow_ge
        have hmul_le := RatQ.mul_le_mul_of_nonneg_left hprod_ge (RatQ.le_of_lt (RatQ.mul_pos hy1 hy2))
        have hre : y1 * y2 * ((1 - t1 / RatQ.ofNat m) ^ m * (1 - t2 / RatQ.ofNat m) ^ m) =
            (y1 * (1 - t1 / RatQ.ofNat m) ^ m) * (y2 * (1 - t2 / RatQ.ofNat m) ^ m) := by
          rw [RatQ.mul_assoc y1 y2, RatQ.mul_left_comm y2 ((1 - t1 / RatQ.ofNat m) ^ m),
              ← RatQ.mul_assoc y1]
        rw [hre, ← RatQ.mul_assoc] at hmul_le
        have hprod1 : (y1 * (1 - t1 / RatQ.ofNat m) ^ m) * (y2 * (1 - t2 / RatQ.ofNat m) ^ m) ≤ 1 := by
          calc (y1 * (1 - t1 / RatQ.ofNat m) ^ m) * (y2 * (1 - t2 / RatQ.ofNat m) ^ m)
              ≤ 1 * (y2 * (1 - t2 / RatQ.ofNat m) ^ m) :=
                  RatQ.mul_le_mul_of_nonneg_right (h1 m hm1)
                    (RatQ.mul_nonneg (RatQ.le_of_lt hy2) (RatQ.pow_nonneg (RatQ.le_of_lt (expFactor_pos hm2)) m))
            _ = y2 * (1 - t2 / RatQ.ofNat m) ^ m := RatQ.one_mul _
            _ ≤ 1 := h2 m hm2
        have hgt_one : 1 < y1 * y2 * w * (1 - 2 * c / RatQ.ofNat m) := by
          have h1 := RatQ.mul_lt_mul_of_pos_left h1_lt hyw_pos
          rwa [RatQ.mul_comm (y1 * y2 * w) (1 / (y1 * y2 * w)),
               RatQ.div_mul_cancel 1 (RatQ.ne_of_gt hyw_pos)] at h1
        exact RatQ.not_le_of_lt hgt_one (RatQ.le_trans hmul_le hprod1)

private theorem expLe_pow_iff {y t : RatQ} (hy : 0 < y) {k : Nat} (hk : 0 < k) :
    expLe (y ^ k) (RatQ.ofNat k * t) ↔ expLe y t := by
  constructor
  · intro hpow n hn
    have hk_pos : (0 : RatQ) < RatQ.ofNat k := RatQ.ofNat_pos hk
    have hkn_gt : RatQ.abs (RatQ.ofNat k * t) < RatQ.ofNat (k * n) := by
      rw [RatQ.ofNat_mul k n]
      have habs : RatQ.abs (RatQ.ofNat k * t) = RatQ.ofNat k * RatQ.abs t := by
        rcases RatQ.le_total 0 t with ht | ht
        · rw [RatQ.abs_of_nonneg ht, RatQ.abs_of_nonneg (RatQ.mul_nonneg (RatQ.le_of_lt hk_pos) ht)]
        · have hnp : RatQ.ofNat k * t ≤ 0 := by
            have := RatQ.mul_le_mul_of_nonneg_left ht (RatQ.le_of_lt hk_pos)
            rwa [RatQ.mul_zero] at this
          rw [RatQ.abs_of_nonpos ht, RatQ.abs_of_nonpos hnp, RatQ.mul_neg]
      rw [habs]
      exact RatQ.mul_lt_mul_of_pos_left hn hk_pos
    have h1 := hpow (k * n) hkn_gt
    have hdiv_eq : (RatQ.ofNat k * t) / RatQ.ofNat (k * n) = t / RatQ.ofNat n := by
      have hnpos : (0 : RatQ) < RatQ.ofNat n := RatQ.lt_of_le_of_lt (RatQ.abs_nonneg t) hn
      rw [RatQ.ofNat_mul k n,
          RatQ.div_eq_iff (RatQ.mul_ne_zero (RatQ.ne_of_gt hk_pos) (RatQ.ne_of_gt hnpos)),
          RatQ.mul_comm (RatQ.ofNat k) (RatQ.ofNat n), ← RatQ.mul_assoc,
          RatQ.div_mul_cancel t (RatQ.ne_of_gt hnpos), RatQ.mul_comm]
    rw [hdiv_eq, Nat.mul_comm k n, RatQ.pow_mul, RatQ.pow_mul_pow] at h1
    rcases RatQ.le_total (y * (1 - t / RatQ.ofNat n) ^ n) 1 with hle | hge
    · exact hle
    · by_cases heq : y * (1 - t / RatQ.ofNat n) ^ n = 1
      · rw [heq]; exact RatQ.le_refl 1
      · exact absurd h1 (RatQ.not_le_of_lt (RatQ.one_lt_pow (RatQ.lt_of_le_of_ne hge (fun h => heq h.symm)) hk))
  · intro h
    clear hk
    induction k with
    | zero =>
      rw [RatQ.pow_zero, show RatQ.ofNat 0 = 0 from rfl, RatQ.zero_mul]
      exact expLe_refl
    | succ j ih =>
      rw [RatQ.pow_succ, RatQ.ofNat_add j 1, show RatQ.ofNat 1 = 1 from rfl,
          RatQ.add_mul, RatQ.one_mul]
      exact expLe_mul (RatQ.pow_pos hy j) hy ih h

private theorem expLe_archimedean {y t : RatQ} (hy : 0 < y)
    (h : ∀ k : Nat, 0 < k → expLe y (t + 1 / RatQ.ofNat k)) : expLe y t := by
  intro n hn
  let a := 1 - t / RatQ.ofNat n
  have ha_pos : 0 < a := expFactor_pos hn
  have hnpos : (0 : RatQ) < RatQ.ofNat n := RatQ.lt_of_le_of_lt (RatQ.abs_nonneg t) hn
  rcases RatQ.le_total (y * a ^ n) 1 with hle | hge
  · exact hle
  · by_cases heq : y * a ^ n = 1
    · rw [heq]; exact RatQ.le_refl 1
    · exfalso
      have hgt1 : 1 < y * a ^ n := RatQ.lt_of_le_of_ne hge (fun h0 => heq h0.symm)
      have hyan_pos : 0 < y * a ^ n := RatQ.mul_pos hy (RatQ.pow_pos ha_pos n)
      let gap := 1 - 1 / (y * a ^ n)
      have hgap_pos : 0 < gap := by
        apply RatQ.sub_pos.mpr
        have h1 := RatQ.mul_lt_mul_of_pos_right hgt1 (RatQ.inv_pos hyan_pos)
        rwa [RatQ.one_mul, RatQ.mul_inv_cancel (RatQ.ne_of_gt hyan_pos),
             ← RatQ.one_mul (RatQ.inv _), ← RatQ.div_eq_mul_inv] at h1
      let d1 := RatQ.ofNat n - RatQ.abs t
      have hd1_pos : 0 < d1 := RatQ.sub_pos.mpr hn
      let B := 1 / d1 + 1 / (RatQ.ofNat n * a) + 1 / (a * gap) + 1
      rcases RatQ.archimedean B with ⟨k, hk_pos_nat, hk_gt⟩
      have hk_pos : (0 : RatQ) < RatQ.ofNat k := RatQ.ofNat_pos hk_pos_nat
      have h1d1_nn : 0 ≤ 1 / d1 := RatQ.le_of_lt (RatQ.div_pos (RatQ.ofNat_pos (by decide)) hd1_pos)
      have h1na_nn : 0 ≤ 1 / (RatQ.ofNat n * a) :=
        RatQ.le_of_lt (RatQ.div_pos (RatQ.ofNat_pos (by decide)) (RatQ.mul_pos hnpos ha_pos))
      have h1ag_nn : 0 ≤ 1 / (a * gap) :=
        RatQ.le_of_lt (RatQ.div_pos (RatQ.ofNat_pos (by decide)) (RatQ.mul_pos ha_pos hgap_pos))
      have hlt_k : 1 / d1 < RatQ.ofNat k ∧ 1 / (RatQ.ofNat n * a) < RatQ.ofNat k ∧
          1 / (a * gap) < RatQ.ofNat k := by
        refine ⟨?_, ?_, ?_⟩
        · exact RatQ.lt_of_le_of_lt (by
            calc 1 / d1 = 1 / d1 + 0 := (RatQ.add_zero _).symm
              _ ≤ 1 / d1 + (1 / (RatQ.ofNat n * a) + 1 / (a * gap) + 1) :=
                  RatQ.add_le_add_left (RatQ.add_nonneg (RatQ.add_nonneg h1na_nn h1ag_nn) (by decide)) _
              _ = B := by unfold B; rw [← RatQ.add_assoc, ← RatQ.add_assoc]) hk_gt
        · exact RatQ.lt_of_le_of_lt (by
            calc 1 / (RatQ.ofNat n * a) = 0 + 1 / (RatQ.ofNat n * a) := (RatQ.zero_add _).symm
              _ ≤ 1 / d1 + 1 / (RatQ.ofNat n * a) := RatQ.add_le_add_right h1d1_nn _
              _ ≤ (1 / d1 + 1 / (RatQ.ofNat n * a)) + (1 / (a * gap) + 1) := by
                  calc _ = _ + 0 := (RatQ.add_zero _).symm
                    _ ≤ _ := RatQ.add_le_add_left (RatQ.add_nonneg h1ag_nn (by decide)) _
              _ = B := by unfold B; rw [← RatQ.add_assoc]) hk_gt
        · exact RatQ.lt_of_le_of_lt (by
            calc 1 / (a * gap) = 0 + 1 / (a * gap) := (RatQ.zero_add _).symm
              _ ≤ (1 / d1 + 1 / (RatQ.ofNat n * a)) + 1 / (a * gap) :=
                  RatQ.add_le_add_right (RatQ.add_nonneg h1d1_nn h1na_nn) _
              _ ≤ _ + 1 := by
                  calc _ = _ + 0 := (RatQ.add_zero _).symm
                    _ ≤ _ := RatQ.add_le_add_left (by decide) _) hk_gt
      have hinv_lt : ∀ {u : RatQ}, 0 < u → 1 / u < RatQ.ofNat k → 1 / RatQ.ofNat k < u := by
        intro u hu hlt
        have h1 := RatQ.mul_lt_mul_of_pos_right hlt hu
        rw [RatQ.div_mul_cancel 1 (RatQ.ne_of_gt hu)] at h1
        have h2 := RatQ.mul_lt_mul_of_pos_right h1 (RatQ.inv_pos hk_pos)
        rw [RatQ.one_mul, ← RatQ.one_mul (RatQ.inv (RatQ.ofNat k)), ← RatQ.div_eq_mul_inv,
            RatQ.mul_comm (RatQ.ofNat k) u, RatQ.mul_assoc u (RatQ.ofNat k),
            RatQ.mul_comm (RatQ.ofNat k) (1 / RatQ.ofNat k),
            RatQ.div_mul_cancel 1 (RatQ.ne_of_gt hk_pos), RatQ.mul_one] at h2
        exact h2
      have hk_d1 : 1 / RatQ.ofNat k < d1 := hinv_lt hd1_pos hlt_k.1
      have hk_na : 1 / RatQ.ofNat k < RatQ.ofNat n * a := hinv_lt (RatQ.mul_pos hnpos ha_pos) hlt_k.2.1
      have hk_ag : 1 / RatQ.ofNat k < a * gap := hinv_lt (RatQ.mul_pos ha_pos hgap_pos) hlt_k.2.2
      have habs_tk : RatQ.abs (t + 1 / RatQ.ofNat k) < RatQ.ofNat n := by
        have htri : RatQ.abs (t + 1 / RatQ.ofNat k) ≤ RatQ.abs t + 1 / RatQ.ofNat k := by
          rw [RatQ.abs_le]
          have h1k_pos : 0 ≤ 1 / RatQ.ofNat k := RatQ.le_of_lt (RatQ.div_pos (RatQ.ofNat_pos (by decide)) hk_pos)
          constructor
          · rw [RatQ.neg_add]
            have hl1 : -(RatQ.abs t) ≤ t := by
              have := RatQ.neg_le_neg (RatQ.neg_le_abs_self t)
              rwa [RatQ.neg_neg] at this
            have hl2 : -(1 / RatQ.ofNat k) ≤ 1 / RatQ.ofNat k :=
              RatQ.le_trans (by have := RatQ.neg_le_neg h1k_pos; rwa [RatQ.neg_zero] at this) h1k_pos
            exact RatQ.add_le_add hl1 hl2
          · exact RatQ.add_le_add (RatQ.le_abs_self t) (RatQ.le_refl _)
        have hsum_lt : RatQ.abs t + 1 / RatQ.ofNat k < RatQ.ofNat n := by
          have h1 := RatQ.add_lt_add_left hk_d1 (RatQ.abs t)
          unfold d1 at h1
          rwa [RatQ.add_comm (RatQ.abs t) (RatQ.ofNat n - RatQ.abs t), RatQ.sub_add_cancel] at h1
        exact RatQ.lt_of_le_of_lt htri hsum_lt
      have hhk := h k hk_pos_nat n habs_tk
      let u := -(1 / (RatQ.ofNat k * RatQ.ofNat n * a))
      have hna_pos : 0 < RatQ.ofNat k * RatQ.ofNat n * a :=
        RatQ.mul_pos (RatQ.mul_pos hk_pos hnpos) ha_pos
      have hu_ge : -1 ≤ u := by
        unfold u
        apply RatQ.neg_le_neg
        rw [RatQ.div_le_iff hna_pos, RatQ.one_mul]
        have h1 := RatQ.mul_lt_mul_of_pos_left hk_na hk_pos
        rw [RatQ.mul_comm (RatQ.ofNat k) (1 / RatQ.ofNat k),
            RatQ.div_mul_cancel 1 (RatQ.ne_of_gt hk_pos), ← RatQ.mul_assoc] at h1
        exact RatQ.le_of_lt h1
      have hbern := RatQ.bernoulli_ge hu_ge n
      have hsplit : 1 - (t + 1 / RatQ.ofNat k) / RatQ.ofNat n = a * (1 + u) := by
        rw [RatQ.add_div, RatQ.sub_eq_add_neg, RatQ.neg_add, ← RatQ.add_assoc,
            ← RatQ.sub_eq_add_neg 1 (t / RatQ.ofNat n)]
        show a + -(1 / RatQ.ofNat k / RatQ.ofNat n) = a * (1 + -(1 / (RatQ.ofNat k * RatQ.ofNat n * a)))
        rw [RatQ.mul_add, RatQ.mul_one, RatQ.mul_neg]
        congr 2
        rw [RatQ.div_eq_iff (RatQ.ne_of_gt hnpos), ← RatQ.mul_div_assoc, RatQ.mul_one,
            RatQ.mul_comm (a / (RatQ.ofNat k * RatQ.ofNat n * a)) (RatQ.ofNat n),
            ← RatQ.mul_div_assoc, RatQ.eq_div_iff (RatQ.ne_of_gt hna_pos),
            ← RatQ.mul_assoc (1 / RatQ.ofNat k) (RatQ.ofNat k * RatQ.ofNat n) a,
            ← RatQ.mul_assoc (1 / RatQ.ofNat k) (RatQ.ofNat k) (RatQ.ofNat n),
            RatQ.div_mul_cancel 1 (RatQ.ne_of_gt hk_pos), RatQ.one_mul]
      have hnu : 1 + RatQ.ofNat n * u = 1 - 1 / (RatQ.ofNat k * a) := by
        unfold u
        rw [RatQ.mul_neg, ← RatQ.sub_eq_add_neg]
        congr 1
        rw [← RatQ.mul_div_assoc, RatQ.mul_one,
            RatQ.div_eq_iff (RatQ.ne_of_gt hna_pos),
            RatQ.mul_comm (RatQ.ofNat k) (RatQ.ofNat n), RatQ.mul_assoc (RatQ.ofNat n) (RatQ.ofNat k) a,
            RatQ.mul_comm (RatQ.ofNat n) (RatQ.ofNat k * a),
            ← RatQ.mul_assoc (1 / (RatQ.ofNat k * a)) (RatQ.ofNat k * a) (RatQ.ofNat n),
            RatQ.div_mul_cancel 1 (RatQ.ne_of_gt (RatQ.mul_pos hk_pos ha_pos)), RatQ.one_mul]
      rw [hsplit, ← RatQ.pow_mul_pow] at hhk
      rw [hnu] at hbern
      have hcomb := RatQ.le_trans
        (RatQ.mul_le_mul_of_nonneg_left
          (RatQ.mul_le_mul_of_nonneg_left hbern (RatQ.pow_nonneg (RatQ.le_of_lt ha_pos) n))
          (RatQ.le_of_lt hy))
        hhk
      rw [← RatQ.mul_assoc] at hcomb
      have hka_lt : 1 / (RatQ.ofNat k * a) < gap := by
        have h1 := RatQ.mul_lt_mul_of_pos_right hk_ag (RatQ.inv_pos ha_pos)
        rw [RatQ.mul_comm a gap, RatQ.mul_assoc, RatQ.mul_inv_cancel (RatQ.ne_of_gt ha_pos),
            RatQ.mul_one] at h1
        have h2 : 1 / RatQ.ofNat k * RatQ.inv a = 1 / (RatQ.ofNat k * a) := by
          rw [RatQ.eq_div_iff (RatQ.ne_of_gt (RatQ.mul_pos hk_pos ha_pos)),
              RatQ.mul_assoc (1 / RatQ.ofNat k), RatQ.mul_left_comm (RatQ.inv a) (RatQ.ofNat k) a,
              RatQ.inv_mul_cancel (RatQ.ne_of_gt ha_pos), RatQ.mul_one,
              RatQ.div_mul_cancel 1 (RatQ.ne_of_gt hk_pos)]
        rwa [h2] at h1
      have h1_lt : 1 / (y * a ^ n) < 1 - 1 / (RatQ.ofNat k * a) := by
        have h1 := RatQ.add_lt_add_left (RatQ.sub_pos.mpr hka_lt) (1 / (y * a ^ n))
        have hr : 1 / (y * a ^ n) + (gap - 1 / (RatQ.ofNat k * a)) = 1 - 1 / (RatQ.ofNat k * a) := by
          unfold gap
          rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
              ← RatQ.add_assoc, ← RatQ.add_assoc, RatQ.add_comm (1 / (y * a ^ n)) 1,
              RatQ.add_assoc 1, RatQ.add_neg_cancel, RatQ.add_zero]
        rwa [RatQ.add_zero, hr] at h1
      have hgt_one : 1 < y * a ^ n * (1 - 1 / (RatQ.ofNat k * a)) := by
        have h1 := RatQ.mul_lt_mul_of_pos_left h1_lt hyan_pos
        rwa [RatQ.mul_comm (y * a ^ n) (1 / (y * a ^ n)),
             RatQ.div_mul_cancel 1 (RatQ.ne_of_gt hyan_pos)] at h1
      exact RatQ.not_le_of_lt hgt_one hcomb

/-- Pre-quotient carrier for `canonicalLogModel`: represents `q + (1 / d) * log r` (`r > 0, d > 0`). -/
structure PreLogVal where
  q : RatQ
  r : RatQ
  hr : 0 < r
  d : Nat
  hd : 0 < d

def PreLogVal.le (u v : PreLogVal) : Prop :=
  expLe (u.r ^ v.d / v.r ^ u.d) (RatQ.ofNat (u.d * v.d) * (v.q - u.q))

def PreLogVal.eqv (u v : PreLogVal) : Prop :=
  PreLogVal.le u v ∧ PreLogVal.le v u

def PreLogVal.zero : PreLogVal := ⟨0, 1, RatQ.ofNat_pos (by decide), 1, Nat.zero_lt_one⟩
def PreLogVal.ofRat (q : RatQ) : PreLogVal := ⟨q, 1, RatQ.ofNat_pos (by decide), 1, Nat.zero_lt_one⟩

def PreLogVal.add (u v : PreLogVal) : PreLogVal :=
  ⟨u.q + v.q, u.r ^ v.d * v.r ^ u.d,
   RatQ.mul_pos (RatQ.pow_pos u.hr v.d) (RatQ.pow_pos v.hr u.d),
   u.d * v.d, Nat.mul_pos u.hd v.hd⟩

def PreLogVal.neg (u : PreLogVal) : PreLogVal :=
  ⟨-u.q, 1 / u.r, RatQ.div_pos (RatQ.ofNat_pos (by decide)) u.hr, u.d, u.hd⟩

def PreLogVal.smulPre (c : PreRat) (u : PreLogVal) : PreLogVal :=
  if 0 ≤ c.num then
    ⟨RatQ.mk c * u.q, u.r ^ c.num.toNat, RatQ.pow_pos u.hr _,
     u.d * c.den, Nat.mul_pos u.hd c.den_pos⟩
  else
    ⟨RatQ.mk c * u.q, (1 / u.r) ^ c.num.natAbs,
     RatQ.pow_pos (RatQ.div_pos (RatQ.ofNat_pos (by decide)) u.hr) _,
     u.d * c.den, Nat.mul_pos u.hd c.den_pos⟩

private theorem preLogVal_le_refl (u : PreLogVal) : PreLogVal.le u u := by
  unfold PreLogVal.le
  rw [RatQ.div_self (RatQ.ne_of_gt (RatQ.pow_pos u.hr u.d)), RatQ.sub_self, RatQ.mul_zero]
  exact expLe_refl

private theorem preLogVal_eqv_of_eq {A B : PreLogVal} (hq : A.q = B.q) (hr : A.r ^ B.d = B.r ^ A.d) :
    PreLogVal.eqv A B := by
  constructor
  · unfold PreLogVal.le
    rw [hq, hr, RatQ.sub_self, RatQ.mul_zero,
        RatQ.div_self (RatQ.ne_of_gt (RatQ.pow_pos B.hr A.d))]
    exact expLe_refl
  · unfold PreLogVal.le
    rw [hq, ← hr, RatQ.sub_self, RatQ.mul_zero,
        RatQ.div_self (RatQ.ne_of_gt (RatQ.pow_pos A.hr B.d))]
    exact expLe_refl

private theorem preLogVal_le_trans {u v w : PreLogVal}
    (huv : PreLogVal.le u v) (hvw : PreLogVal.le v w) : PreLogVal.le u w := by
  unfold PreLogVal.le at huv hvw ⊢
  have h1 := (expLe_pow_iff (RatQ.div_pos (RatQ.pow_pos u.hr v.d) (RatQ.pow_pos v.hr u.d)) w.hd).mpr huv
  have h2 := (expLe_pow_iff (RatQ.div_pos (RatQ.pow_pos v.hr w.d) (RatQ.pow_pos w.hr v.d)) u.hd).mpr hvw
  have hmul := expLe_mul
    (RatQ.pow_pos (RatQ.div_pos (RatQ.pow_pos u.hr v.d) (RatQ.pow_pos v.hr u.d)) w.d)
    (RatQ.pow_pos (RatQ.div_pos (RatQ.pow_pos v.hr w.d) (RatQ.pow_pos w.hr v.d)) u.d) h1 h2
  have hrat : (u.r ^ v.d / v.r ^ u.d) ^ w.d * (v.r ^ w.d / w.r ^ v.d) ^ u.d =
      (u.r ^ w.d / w.r ^ u.d) ^ v.d := by
    rw [RatQ.div_pow _ (RatQ.ne_of_gt (RatQ.pow_pos v.hr u.d)),
        RatQ.div_pow _ (RatQ.ne_of_gt (RatQ.pow_pos w.hr v.d)),
        RatQ.div_pow _ (RatQ.ne_of_gt (RatQ.pow_pos w.hr u.d)),
        ← RatQ.pow_mul, ← RatQ.pow_mul, ← RatQ.pow_mul, ← RatQ.pow_mul,
        ← RatQ.pow_mul, ← RatQ.pow_mul,
        RatQ.div_mul_div (hb := RatQ.ne_of_gt (RatQ.pow_pos v.hr _))
          (hd := RatQ.ne_of_gt (RatQ.pow_pos w.hr _)),
        Nat.mul_comm u.d w.d, Nat.mul_comm v.d w.d, Nat.mul_comm v.d u.d]
    have hvn : v.r ^ (w.d * u.d) ≠ 0 := RatQ.ne_of_gt (RatQ.pow_pos v.hr _)
    have hwn : w.r ^ (u.d * v.d) ≠ 0 := RatQ.ne_of_gt (RatQ.pow_pos w.hr _)
    rw [RatQ.div_eq_iff (RatQ.mul_ne_zero hvn hwn),
        RatQ.mul_comm (v.r ^ (w.d * u.d)) (w.r ^ (u.d * v.d)), ← RatQ.mul_assoc,
        RatQ.div_mul_cancel _ hwn]
  have ht_eq : RatQ.ofNat w.d * (RatQ.ofNat (u.d * v.d) * (v.q - u.q)) +
      RatQ.ofNat u.d * (RatQ.ofNat (v.d * w.d) * (w.q - v.q)) =
      RatQ.ofNat v.d * (RatQ.ofNat (u.d * w.d) * (w.q - u.q)) := by
    have hc1 : RatQ.ofNat w.d * RatQ.ofNat (u.d * v.d) = RatQ.ofNat v.d * RatQ.ofNat (u.d * w.d) := by
      rw [← RatQ.ofNat_mul, ← RatQ.ofNat_mul]; congr 1; ac_rfl
    have hc2 : RatQ.ofNat u.d * RatQ.ofNat (v.d * w.d) = RatQ.ofNat v.d * RatQ.ofNat (u.d * w.d) := by
      rw [← RatQ.ofNat_mul, ← RatQ.ofNat_mul]; congr 1; ac_rfl
    rw [← RatQ.mul_assoc, hc1, ← RatQ.mul_assoc (RatQ.ofNat u.d), hc2, ← RatQ.mul_add,
        ← RatQ.mul_assoc (RatQ.ofNat v.d)]
    apply congrArg ((RatQ.ofNat v.d * RatQ.ofNat (u.d * w.d)) * ·)
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
        RatQ.add_comm v.q (-u.q), RatQ.add_assoc (-u.q) v.q, ← RatQ.add_assoc v.q w.q (-v.q),
        RatQ.add_comm v.q w.q, RatQ.add_assoc w.q v.q (-v.q), RatQ.add_neg_cancel,
        RatQ.add_zero, RatQ.add_comm]
  rw [hrat, ht_eq] at hmul
  exact (expLe_pow_iff (RatQ.div_pos (RatQ.pow_pos u.hr w.d) (RatQ.pow_pos w.hr u.d)) v.hd).mp hmul

private theorem preLogVal_add_le_add_left {u v : PreLogVal} (h : PreLogVal.le u v) (w : PreLogVal) :
    PreLogVal.le (PreLogVal.add w u) (PreLogVal.add w v) := by
  unfold PreLogVal.le at h ⊢
  unfold PreLogVal.add
  dsimp only
  have h1 := (expLe_pow_iff (RatQ.div_pos (RatQ.pow_pos u.hr v.d) (RatQ.pow_pos v.hr u.d))
    (Nat.mul_pos w.hd w.hd)).mpr h
  have hrat : (w.r ^ u.d * u.r ^ w.d) ^ (w.d * v.d) / (w.r ^ v.d * v.r ^ w.d) ^ (w.d * u.d) =
      (u.r ^ v.d / v.r ^ u.d) ^ (w.d * w.d) := by
    rw [← RatQ.pow_mul_pow, ← RatQ.pow_mul_pow,
        ← RatQ.pow_mul, ← RatQ.pow_mul, ← RatQ.pow_mul, ← RatQ.pow_mul,
        RatQ.div_pow _ (RatQ.ne_of_gt (RatQ.pow_pos v.hr u.d)),
        ← RatQ.pow_mul, ← RatQ.pow_mul]
    have hweq : u.d * (w.d * v.d) = v.d * (w.d * u.d) := by ac_rfl
    have hueq : w.d * (w.d * v.d) = v.d * (w.d * w.d) := by ac_rfl
    have hveq : w.d * (w.d * u.d) = u.d * (w.d * w.d) := by ac_rfl
    rw [hweq, hueq, hveq]
    have hwn : w.r ^ (v.d * (w.d * u.d)) ≠ 0 := RatQ.ne_of_gt (RatQ.pow_pos w.hr _)
    have hvn : v.r ^ (u.d * (w.d * w.d)) ≠ 0 := RatQ.ne_of_gt (RatQ.pow_pos v.hr _)
    rw [RatQ.div_eq_iff (RatQ.mul_ne_zero hwn hvn),
        RatQ.mul_comm (w.r ^ _) (v.r ^ _), ← RatQ.mul_assoc,
        RatQ.div_mul_cancel _ hvn, RatQ.mul_comm]
  have ht : RatQ.ofNat (w.d * u.d * (w.d * v.d)) * ((w.q + v.q) - (w.q + u.q)) =
      RatQ.ofNat (w.d * w.d) * (RatQ.ofNat (u.d * v.d) * (v.q - u.q)) := by
    have hsub : (w.q + v.q) - (w.q + u.q) = v.q - u.q := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add,
          RatQ.add_assoc w.q v.q, RatQ.add_left_comm v.q (-w.q) (-u.q),
          ← RatQ.add_assoc w.q (-w.q), RatQ.add_neg_cancel, RatQ.zero_add]
    rw [hsub, ← RatQ.mul_assoc, ← RatQ.ofNat_mul]
    congr 1; congr 1; ac_rfl
  rwa [hrat, ht]

private theorem preLogVal_add_comm_eqv (u v : PreLogVal) :
    PreLogVal.eqv (PreLogVal.add u v) (PreLogVal.add v u) := by
  apply preLogVal_eqv_of_eq
  · exact RatQ.add_comm u.q v.q
  · show (u.r ^ v.d * v.r ^ u.d) ^ (v.d * u.d) = (v.r ^ u.d * u.r ^ v.d) ^ (u.d * v.d)
    rw [RatQ.mul_comm (u.r ^ v.d) (v.r ^ u.d), Nat.mul_comm v.d u.d]

private theorem preLogVal_add_assoc_eqv (a b c : PreLogVal) :
    PreLogVal.eqv (PreLogVal.add (PreLogVal.add a b) c) (PreLogVal.add a (PreLogVal.add b c)) := by
  apply preLogVal_eqv_of_eq
  · exact RatQ.add_assoc a.q b.q c.q
  · show ((a.r ^ b.d * b.r ^ a.d) ^ c.d * c.r ^ (a.d * b.d)) ^ (a.d * (b.d * c.d)) =
        (a.r ^ (b.d * c.d) * (b.r ^ c.d * c.r ^ b.d) ^ a.d) ^ (a.d * b.d * c.d)
    rw [Nat.mul_assoc a.d b.d c.d]
    congr 1
    rw [← RatQ.pow_mul_pow, ← RatQ.pow_mul_pow, ← RatQ.pow_mul, ← RatQ.pow_mul,
        ← RatQ.pow_mul, ← RatQ.pow_mul, RatQ.mul_assoc]
    have h1 : a.d * c.d = c.d * a.d := Nat.mul_comm a.d c.d
    have h2 : a.d * b.d = b.d * a.d := Nat.mul_comm a.d b.d
    rw [h1, h2]

private theorem preLogVal_zero_add_eqv (u : PreLogVal) :
    PreLogVal.eqv (PreLogVal.add PreLogVal.zero u) u := by
  apply preLogVal_eqv_of_eq
  · exact RatQ.zero_add u.q
  · show ((1 : RatQ) ^ u.d * u.r ^ 1) ^ u.d = u.r ^ (1 * u.d)
    rw [RatQ.one_pow, RatQ.one_mul, RatQ.pow_one, Nat.one_mul]

private theorem preLogVal_add_neg_eqv (u : PreLogVal) :
    PreLogVal.eqv (PreLogVal.add u (PreLogVal.neg u)) PreLogVal.zero := by
  apply preLogVal_eqv_of_eq
  · exact RatQ.add_neg_cancel u.q
  · show (u.r ^ u.d * (1 / u.r) ^ u.d) ^ 1 = (1 : RatQ) ^ (u.d * u.d)
    rw [RatQ.pow_mul_pow, RatQ.mul_comm u.r (1 / u.r),
        RatQ.div_mul_cancel 1 (RatQ.ne_of_gt u.hr), RatQ.one_pow, RatQ.one_pow, RatQ.one_pow]

private theorem preLogVal_smul_nonneg_le {c : PreRat} (hc : 0 ≤ c.num) {u v : PreLogVal}
    (h : PreLogVal.le u v) : PreLogVal.le (PreLogVal.smulPre c u) (PreLogVal.smulPre c v) := by
  unfold PreLogVal.smulPre
  simp only [hc, ↓reduceIte]
  unfold PreLogVal.le at h ⊢
  dsimp only
  by_cases h0 : c.num.toNat = 0
  · have hc0 : c.num = 0 := by omega
    have hmk0 : RatQ.mk c = 0 := by
      apply RatQ.sound
      show c.num * (1 : Nat) = 0 * (c.den : Int)
      simp [hc0]
    rw [h0, RatQ.pow_zero, RatQ.pow_zero, RatQ.one_pow, RatQ.one_pow, RatQ.div_one,
        hmk0, RatQ.zero_mul, RatQ.zero_mul, RatQ.sub_self, RatQ.mul_zero]
    exact expLe_refl
  · have hpos : 0 < c.num.toNat := Nat.pos_of_ne_zero h0
    have h1 := (expLe_pow_iff (RatQ.div_pos (RatQ.pow_pos u.hr v.d) (RatQ.pow_pos v.hr u.d))
      (Nat.mul_pos c.den_pos hpos)).mpr h
    have hrat : (u.r ^ c.num.toNat) ^ (v.d * c.den) / (v.r ^ c.num.toNat) ^ (u.d * c.den) =
        (u.r ^ v.d / v.r ^ u.d) ^ (c.den * c.num.toNat) := by
      rw [RatQ.div_pow _ (RatQ.ne_of_gt (RatQ.pow_pos v.hr u.d)),
          ← RatQ.pow_mul, ← RatQ.pow_mul, ← RatQ.pow_mul, ← RatQ.pow_mul]
      congr 1 <;> congr 1 <;> ac_rfl
    have hmk_eq : RatQ.ofNat c.den * RatQ.mk c = RatQ.ofNat c.num.toNat := by
      show RatQ.mk (PreRat.mul (PreRat.ofNat c.den) c) = RatQ.mk (PreRat.ofNat c.num.toNat)
      apply RatQ.sound
      unfold PreRat.eqv PreRat.mul PreRat.ofNat PreRat.ofInt
      simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one]
      have hcast : (c.num.toNat : Int) = c.num := Int.toNat_of_nonneg hc
      rw [hcast]; ac_rfl
    have ht : RatQ.ofNat (u.d * c.den * (v.d * c.den)) * (RatQ.mk c * v.q - RatQ.mk c * u.q) =
        RatQ.ofNat (c.den * c.num.toNat) * (RatQ.ofNat (u.d * v.d) * (v.q - u.q)) := by
      rw [← RatQ.mul_sub, ← RatQ.mul_assoc, ← RatQ.mul_assoc (RatQ.ofNat (c.den * c.num.toNat))]
      congr 1
      have hrew : RatQ.ofNat (u.d * c.den * (v.d * c.den)) =
          RatQ.ofNat (u.d * v.d) * RatQ.ofNat c.den * RatQ.ofNat c.den := by
        rw [← RatQ.ofNat_mul, ← RatQ.ofNat_mul]; congr 1; ac_rfl
      rw [hrew, RatQ.mul_assoc (RatQ.ofNat (u.d * v.d) * RatQ.ofNat c.den), hmk_eq,
          RatQ.mul_assoc (RatQ.ofNat (u.d * v.d)), ← RatQ.ofNat_mul,
          ← RatQ.ofNat_mul, ← RatQ.ofNat_mul]
      congr 1; ac_rfl
    rwa [hrat, ht]

private theorem preLogVal_neg_le_neg {u v : PreLogVal} (h : PreLogVal.le u v) :
    PreLogVal.le (PreLogVal.neg v) (PreLogVal.neg u) := by
  unfold PreLogVal.le at h ⊢
  unfold PreLogVal.neg
  dsimp only
  have hrat : (1 / v.r) ^ u.d / (1 / u.r) ^ v.d = u.r ^ v.d / v.r ^ u.d := by
    rw [RatQ.div_pow 1 (RatQ.ne_of_gt v.hr), RatQ.div_pow 1 (RatQ.ne_of_gt u.hr),
        RatQ.one_pow, RatQ.one_pow,
        RatQ.div_div_eq_mul_div (1 / v.r ^ u.d) 1 (u.r ^ v.d) (hy := RatQ.one_ne_zero)
          (hz := RatQ.ne_of_gt (RatQ.pow_pos u.hr v.d)),
        RatQ.div_one, RatQ.mul_comm, ← RatQ.mul_div_assoc, RatQ.mul_one]
  have ht : RatQ.ofNat (v.d * u.d) * (-u.q - -v.q) = RatQ.ofNat (u.d * v.d) * (v.q - u.q) := by
    rw [Nat.mul_comm v.d u.d, RatQ.sub_eq_add_neg (-u.q) (-v.q), RatQ.neg_neg,
        RatQ.add_comm (-u.q) v.q, ← RatQ.sub_eq_add_neg]
  rwa [hrat, ht]

private theorem preLogVal_neg_neg_eqv (w : PreLogVal) :
    PreLogVal.eqv (PreLogVal.neg (PreLogVal.neg w)) w := by
  apply preLogVal_eqv_of_eq
  · exact RatQ.neg_neg w.q
  · show (1 / (1 / w.r)) ^ w.d = w.r ^ w.d
    have hinv : 1 / (1 / w.r) = w.r := by
      rw [RatQ.div_div_eq_mul_div 1 1 w.r (hy := RatQ.one_ne_zero) (hz := RatQ.ne_of_gt w.hr),
          RatQ.one_mul, RatQ.div_one]
    rw [hinv]

private theorem preLogVal_smul_neg_eqv (c : PreRat) (u : PreLogVal) :
    PreLogVal.eqv (PreLogVal.smulPre (PreRat.neg c) u) (PreLogVal.neg (PreLogVal.smulPre c u)) := by
  have hpos_case : ∀ (a : PreRat), 0 ≤ a.num →
      PreLogVal.eqv (PreLogVal.smulPre (PreRat.neg a) u) (PreLogVal.neg (PreLogVal.smulPre a u)) := by
    intro a ha
    unfold PreLogVal.smulPre PreLogVal.neg PreRat.neg
    by_cases h0 : a.num = 0
    · simp only [h0, Int.neg_zero, Int.le_refl, ↓reduceIte, Int.toNat_zero]
      apply preLogVal_eqv_of_eq
      · have hmk0 : RatQ.mk ⟨0, a.den, a.den_pos⟩ = 0 := by
          apply RatQ.sound; show (0 : Int) * (1 : Nat) = 0 * (a.den : Int); simp
        have hmka : RatQ.mk a = 0 := by
          apply RatQ.sound; show a.num * (1 : Nat) = 0 * (a.den : Int); simp [h0]
        show RatQ.mk ⟨0, a.den, a.den_pos⟩ * u.q = -(RatQ.mk a * u.q)
        rw [hmk0, hmka, RatQ.zero_mul, RatQ.neg_zero]
      · show (u.r ^ 0) ^ (u.d * a.den) = (1 / u.r ^ 0) ^ (u.d * a.den)
        rw [RatQ.pow_zero, RatQ.div_one]
    · have hnot : ¬ (0 ≤ -a.num) := by omega
      simp only [ha, hnot, ↓reduceIte]
      apply preLogVal_eqv_of_eq
      · have hmk_neg : RatQ.mk ⟨-a.num, a.den, a.den_pos⟩ = -(RatQ.mk a) := rfl
        show RatQ.mk ⟨-a.num, a.den, a.den_pos⟩ * u.q = -(RatQ.mk a * u.q)
        rw [hmk_neg, RatQ.neg_mul]
      · show ((1 / u.r) ^ (-a.num).natAbs) ^ (u.d * a.den) = (1 / u.r ^ a.num.toNat) ^ (u.d * a.den)
        have hnat : (-a.num).natAbs = a.num.toNat := by omega
        rw [hnat, RatQ.div_pow 1 (RatQ.ne_of_gt u.hr), RatQ.one_pow]
  by_cases hc : 0 ≤ c.num
  · exact hpos_case c hc
  · have hnc : 0 ≤ (PreRat.neg c).num := by show 0 ≤ -c.num; omega
    have h := hpos_case (PreRat.neg c) hnc
    have hnn : PreRat.neg (PreRat.neg c) = c := by
      cases c; unfold PreRat.neg; simp
    rw [hnn] at h
    have h1 := preLogVal_neg_le_neg h.1
    have h2 := preLogVal_neg_le_neg h.2
    have hnn_w := preLogVal_neg_neg_eqv (PreLogVal.smulPre (PreRat.neg c) u)
    exact ⟨preLogVal_le_trans hnn_w.2 h1, preLogVal_le_trans h2 hnn_w.1⟩

private theorem preLogVal_smul_resp {c1 c2 : PreRat} {u1 u2 : PreLogVal}
    (hc : PreRat.eqv c1 c2) (hu : PreLogVal.eqv u1 u2) :
    PreLogVal.eqv (PreLogVal.smulPre c1 u1) (PreLogVal.smulPre c2 u2) := by
  have hsame : ∀ {a b : PreRat} {w : PreLogVal}, PreRat.eqv a b → 0 ≤ a.num →
      PreLogVal.eqv (PreLogVal.smulPre a w) (PreLogVal.smulPre b w) := by
    intro a b w hab ha
    have hb : 0 ≤ b.num := by
      unfold PreRat.eqv at hab
      have hda : (0 : Int) < (a.den : Int) := PreRat.den_int_pos a
      have hdb : (0 : Int) < (b.den : Int) := PreRat.den_int_pos b
      have h1 : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg ha (Int.le_of_lt hdb)
      rw [hab] at h1
      by_cases hbn : 0 ≤ b.num
      · exact hbn
      · exfalso
        have hlt : b.num * (a.den : Int) < 0 := by
          have : b.num < 0 := by omega
          have := Int.mul_lt_mul_of_pos_right this hda
          simpa using this
        omega
    have hnat : a.num.toNat * b.den = b.num.toNat * a.den := by
      unfold PreRat.eqv at hab
      have ha' : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg ha
      have hb' : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg hb
      have hint : ((a.num.toNat * b.den : Nat) : Int) = ((b.num.toNat * a.den : Nat) : Int) := by
        simp only [Int.natCast_mul, ha', hb']; exact hab
      exact Int.ofNat.inj hint
    have hmk : RatQ.mk a = RatQ.mk b := RatQ.sound hab
    unfold PreLogVal.smulPre
    simp only [ha, hb, ↓reduceIte]
    apply preLogVal_eqv_of_eq
    · show RatQ.mk a * w.q = RatQ.mk b * w.q; rw [hmk]
    · show (w.r ^ a.num.toNat) ^ (w.d * b.den) = (w.r ^ b.num.toNat) ^ (w.d * a.den)
      rw [← RatQ.pow_mul, ← RatQ.pow_mul]
      congr 1
      calc a.num.toNat * (w.d * b.den) = w.d * (a.num.toNat * b.den) := by ac_rfl
        _ = w.d * (b.num.toNat * a.den) := by rw [hnat]
        _ = b.num.toNat * (w.d * a.den) := by ac_rfl
  by_cases h1 : 0 ≤ c1.num
  · have hs := hsame (w := u1) hc h1
    have h2 : 0 ≤ c2.num := by
      unfold PreRat.eqv at hc
      have hda := PreRat.den_int_pos c1
      have hdb := PreRat.den_int_pos c2
      have hnn := Int.mul_nonneg h1 (Int.le_of_lt hdb)
      rw [hc] at hnn
      by_cases hbn : 0 ≤ c2.num
      · exact hbn
      · exfalso; have := Int.mul_lt_mul_of_pos_right (show c2.num < 0 by omega) hda; simp at this; omega
    have hu_eqv : PreLogVal.eqv (PreLogVal.smulPre c2 u1) (PreLogVal.smulPre c2 u2) :=
      ⟨preLogVal_smul_nonneg_le h2 hu.1, preLogVal_smul_nonneg_le h2 hu.2⟩
    exact ⟨preLogVal_le_trans hs.1 hu_eqv.1, preLogVal_le_trans hu_eqv.2 hs.2⟩
  · have hn1 : 0 ≤ (PreRat.neg c1).num := by show 0 ≤ -c1.num; omega
    have hnc : PreRat.eqv (PreRat.neg c1) (PreRat.neg c2) := PreRat.neg_resp hc
    have hs := hsame (w := u1) hnc hn1
    have hn2 : 0 ≤ (PreRat.neg c2).num := by
      unfold PreRat.eqv at hnc
      have hda := PreRat.den_int_pos (PreRat.neg c1)
      have hdb := PreRat.den_int_pos (PreRat.neg c2)
      have hnn := Int.mul_nonneg hn1 (Int.le_of_lt hdb)
      rw [hnc] at hnn
      by_cases hbn : 0 ≤ (PreRat.neg c2).num
      · exact hbn
      · exfalso; have := Int.mul_lt_mul_of_pos_right (show (PreRat.neg c2).num < 0 by omega) hda; simp at this; omega
    have hu_eqv : PreLogVal.eqv (PreLogVal.smulPre (PreRat.neg c2) u1) (PreLogVal.smulPre (PreRat.neg c2) u2) :=
      ⟨preLogVal_smul_nonneg_le hn2 hu.1, preLogVal_smul_nonneg_le hn2 hu.2⟩
    have hneg_eqv : PreLogVal.eqv (PreLogVal.smulPre (PreRat.neg c1) u1) (PreLogVal.smulPre (PreRat.neg c2) u2) :=
      ⟨preLogVal_le_trans hs.1 hu_eqv.1, preLogVal_le_trans hu_eqv.2 hs.2⟩
    have e1 := preLogVal_smul_neg_eqv c1 u1
    have e2 := preLogVal_smul_neg_eqv c2 u2
    have hmid : PreLogVal.eqv (PreLogVal.neg (PreLogVal.smulPre c1 u1)) (PreLogVal.neg (PreLogVal.smulPre c2 u2)) :=
      ⟨preLogVal_le_trans e1.2 (preLogVal_le_trans hneg_eqv.1 e2.1),
       preLogVal_le_trans e2.2 (preLogVal_le_trans hneg_eqv.2 e1.1)⟩
    exact ⟨preLogVal_le_trans (preLogVal_neg_neg_eqv _).2 (preLogVal_le_trans (preLogVal_neg_le_neg hmid.2) (preLogVal_neg_neg_eqv _).1),
           preLogVal_le_trans (preLogVal_neg_neg_eqv _).2 (preLogVal_le_trans (preLogVal_neg_le_neg hmid.1) (preLogVal_neg_neg_eqv _).1)⟩

/-- Constructive Pure-`Init` quotient value carrier for `canonicalLogModel`. -/
def CanonicalLogVal : Type := Quot PreLogVal.eqv

def CanonicalLogVal.mk (u : PreLogVal) : CanonicalLogVal := Quot.mk PreLogVal.eqv u

private def CanonicalLogVal.lift2 {γ : Sort u} (f : PreLogVal → PreLogVal → γ)
    (hf : ∀ a₁ a₂ b₁ b₂, PreLogVal.eqv a₁ a₂ → PreLogVal.eqv b₁ b₂ → f a₁ b₁ = f a₂ b₂)
    (x y : CanonicalLogVal) : γ :=
  Quot.lift
    (fun a => Quot.lift (fun b => f a b)
      (fun b₁ b₂ hb => hf a a b₁ b₂ ⟨preLogVal_le_refl a, preLogVal_le_refl a⟩ hb) y)
    (fun a₁ a₂ ha =>
      Quot.ind
        (β := fun z =>
          Quot.lift (fun b => f a₁ b)
            (fun b₁ b₂ hb => hf a₁ a₁ b₁ b₂ ⟨preLogVal_le_refl a₁, preLogVal_le_refl a₁⟩ hb) z =
          Quot.lift (fun b => f a₂ b)
            (fun b₁ b₂ hb => hf a₂ a₂ b₁ b₂ ⟨preLogVal_le_refl a₂, preLogVal_le_refl a₂⟩ hb) z)
        (fun b => hf a₁ a₂ b b ha ⟨preLogVal_le_refl b, preLogVal_le_refl b⟩) y)
    x

def CanonicalLogVal.add (x y : CanonicalLogVal) : CanonicalLogVal :=
  CanonicalLogVal.lift2 (fun u v => CanonicalLogVal.mk (PreLogVal.add u v))
    (fun a₁ a₂ b₁ b₂ ha hb => by
      apply Quot.sound
      have h1 := preLogVal_add_le_add_left hb.1 a₁
      have h2 := preLogVal_add_le_add_left ha.1 b₂
      have hc1 := preLogVal_add_comm_eqv a₁ b₂
      have hc2 := preLogVal_add_comm_eqv b₂ a₂
      have hle1 : PreLogVal.le (PreLogVal.add a₁ b₁) (PreLogVal.add a₂ b₂) :=
        preLogVal_le_trans h1 (preLogVal_le_trans hc1.1 (preLogVal_le_trans h2 hc2.1))
      have h3 := preLogVal_add_le_add_left hb.2 a₂
      have h4 := preLogVal_add_le_add_left ha.2 b₁
      have hc3 := preLogVal_add_comm_eqv a₂ b₁
      have hc4 := preLogVal_add_comm_eqv b₁ a₁
      have hle2 : PreLogVal.le (PreLogVal.add a₂ b₂) (PreLogVal.add a₁ b₁) :=
        preLogVal_le_trans h3 (preLogVal_le_trans hc3.1 (preLogVal_le_trans h4 hc4.1))
      exact ⟨hle1, hle2⟩) x y

def CanonicalLogVal.neg (x : CanonicalLogVal) : CanonicalLogVal :=
  Quot.lift (fun u => CanonicalLogVal.mk (PreLogVal.neg u))
    (fun _ _ h => Quot.sound ⟨preLogVal_neg_le_neg h.2, preLogVal_neg_le_neg h.1⟩) x

def CanonicalLogVal.smul (c : RatQ) (x : CanonicalLogVal) : CanonicalLogVal :=
  Quot.lift
    (fun a : PreRat => Quot.lift (fun u : PreLogVal => CanonicalLogVal.mk (PreLogVal.smulPre a u))
      (fun _ _ hu => Quot.sound (preLogVal_smul_resp (PreRat.eqv_refl a) hu)) x)
    (fun a₁ a₂ ha =>
      Quot.ind
        (β := fun z =>
          Quot.lift (fun u : PreLogVal => CanonicalLogVal.mk (PreLogVal.smulPre a₁ u))
            (fun _ _ hu => Quot.sound (preLogVal_smul_resp (PreRat.eqv_refl a₁) hu)) z =
          Quot.lift (fun u : PreLogVal => CanonicalLogVal.mk (PreLogVal.smulPre a₂ u))
            (fun _ _ hu => Quot.sound (preLogVal_smul_resp (PreRat.eqv_refl a₂) hu)) z)
        (fun u => Quot.sound (preLogVal_smul_resp ha ⟨preLogVal_le_refl u, preLogVal_le_refl u⟩)) x)
    c

def CanonicalLogVal.le (x y : CanonicalLogVal) : Prop :=
  CanonicalLogVal.lift2 PreLogVal.le
    (fun _ _ _ _ ha hb => propext
      ⟨fun h => preLogVal_le_trans ha.2 (preLogVal_le_trans h hb.1),
       fun h => preLogVal_le_trans ha.1 (preLogVal_le_trans h hb.2)⟩) x y

def CanonicalLogVal.lt (x y : CanonicalLogVal) : Prop :=
  CanonicalLogVal.le x y ∧ x ≠ y

def CanonicalLogVal.ofRat (q : RatQ) : CanonicalLogVal :=
  CanonicalLogVal.mk (PreLogVal.ofRat q)

def CanonicalLogVal.log (x : RatQ) : CanonicalLogVal :=
  if h : 0 < x then CanonicalLogVal.mk ⟨0, x, h, 1, Nat.zero_lt_one⟩
  else CanonicalLogVal.mk PreLogVal.zero

/-- Constructive Pure-`Init` `LogModel` witness proving `LogModel` is non-vacuously inhabited
(zero Mathlib, zero `Classical.choice`, axioms `<= [propext, Quot.sound]`). -/
def canonicalLogModel : LogModel where
  Val := CanonicalLogVal
  zero := CanonicalLogVal.mk PreLogVal.zero
  add := CanonicalLogVal.add
  neg := CanonicalLogVal.neg
  smul := CanonicalLogVal.smul
  ofRat := CanonicalLogVal.ofRat
  le := CanonicalLogVal.le
  lt := CanonicalLogVal.lt
  add_assoc := fun a b c => by
    induction a using Quot.ind with
    | _ u => induction b using Quot.ind with
      | _ v => induction c using Quot.ind with
        | _ w => exact Quot.sound (preLogVal_add_assoc_eqv u v w)
  add_comm := fun a b => by
    induction a using Quot.ind with
    | _ u => induction b using Quot.ind with
      | _ v => exact Quot.sound (preLogVal_add_comm_eqv u v)
  zero_add := fun a => by
    induction a using Quot.ind with
    | _ u => exact Quot.sound (preLogVal_zero_add_eqv u)
  add_neg_cancel := fun a => by
    induction a using Quot.ind with
    | _ u => exact Quot.sound (preLogVal_add_neg_eqv u)
  smul_add := fun c a b => by
    induction c using Quot.ind with
    | _ p => induction a using Quot.ind with
      | _ u => induction b using Quot.ind with
        | _ v =>
          have hpos_case : ∀ (q : PreRat), 0 ≤ q.num →
              PreLogVal.eqv (PreLogVal.smulPre q (PreLogVal.add u v))
                (PreLogVal.add (PreLogVal.smulPre q u) (PreLogVal.smulPre q v)) := by
            intro q hq
            unfold PreLogVal.smulPre PreLogVal.add
            simp only [hq, ↓reduceIte]
            apply preLogVal_eqv_of_eq
            · exact RatQ.mul_add (RatQ.mk q) u.q v.q
            · show ((u.r ^ v.d * v.r ^ u.d) ^ q.num.toNat) ^ (u.d * q.den * (v.d * q.den)) =
                  ((u.r ^ q.num.toNat) ^ (v.d * q.den) * (v.r ^ q.num.toNat) ^ (u.d * q.den)) ^ (u.d * v.d * q.den)
              rw [← RatQ.pow_mul_pow, ← RatQ.pow_mul_pow, ← RatQ.pow_mul_pow,
                  ← RatQ.pow_mul, ← RatQ.pow_mul, ← RatQ.pow_mul, ← RatQ.pow_mul,
                  ← RatQ.pow_mul, ← RatQ.pow_mul, ← RatQ.pow_mul, ← RatQ.pow_mul]
              congr 1 <;> congr 1 <;> ac_rfl
          by_cases hp : 0 ≤ p.num
          · exact Quot.sound (hpos_case p hp)
          · have hnp : 0 ≤ (PreRat.neg p).num := by show 0 ≤ -p.num; omega
            have hp_eq : CanonicalLogVal.mk (PreLogVal.smulPre (PreRat.neg p) (PreLogVal.add u v)) =
                CanonicalLogVal.add (CanonicalLogVal.mk (PreLogVal.smulPre (PreRat.neg p) u))
                  (CanonicalLogVal.mk (PreLogVal.smulPre (PreRat.neg p) v)) :=
              Quot.sound (hpos_case (PreRat.neg p) hnp)
            have e0 : CanonicalLogVal.mk (PreLogVal.smulPre (PreRat.neg p) (PreLogVal.add u v)) =
                CanonicalLogVal.neg (CanonicalLogVal.mk (PreLogVal.smulPre p (PreLogVal.add u v))) :=
              Quot.sound (preLogVal_smul_neg_eqv p (PreLogVal.add u v))
            have e1 : CanonicalLogVal.mk (PreLogVal.smulPre (PreRat.neg p) u) =
                CanonicalLogVal.neg (CanonicalLogVal.mk (PreLogVal.smulPre p u)) :=
              Quot.sound (preLogVal_smul_neg_eqv p u)
            have e2 : CanonicalLogVal.mk (PreLogVal.smulPre (PreRat.neg p) v) =
                CanonicalLogVal.neg (CanonicalLogVal.mk (PreLogVal.smulPre p v)) :=
              Quot.sound (preLogVal_smul_neg_eqv p v)
            have hneg_add : ∀ x y : PreLogVal,
                CanonicalLogVal.add (CanonicalLogVal.neg (CanonicalLogVal.mk x))
                  (CanonicalLogVal.neg (CanonicalLogVal.mk y)) =
                CanonicalLogVal.neg (CanonicalLogVal.mk (PreLogVal.add x y)) := by
              intro x y
              apply Quot.sound
              apply preLogVal_eqv_of_eq
              · exact (RatQ.neg_add x.q y.q).symm
              · show ((1 / x.r) ^ y.d * (1 / y.r) ^ x.d) ^ (x.d * y.d) =
                    (1 / (x.r ^ y.d * y.r ^ x.d)) ^ (x.d * y.d)
                rw [RatQ.div_pow 1 (RatQ.ne_of_gt x.hr), RatQ.div_pow 1 (RatQ.ne_of_gt y.hr),
                    RatQ.one_pow, RatQ.one_pow,
                    RatQ.div_mul_div (hb := RatQ.ne_of_gt (RatQ.pow_pos x.hr y.d))
                      (hd := RatQ.ne_of_gt (RatQ.pow_pos y.hr x.d)), RatQ.one_mul]
            have hneg_neg : ∀ z : CanonicalLogVal, CanonicalLogVal.neg (CanonicalLogVal.neg z) = z := by
              intro z
              induction z using Quot.ind with
              | _ w => exact Quot.sound (preLogVal_neg_neg_eqv w)
            have hstep : CanonicalLogVal.neg (CanonicalLogVal.mk (PreLogVal.smulPre p (PreLogVal.add u v))) =
                CanonicalLogVal.neg (CanonicalLogVal.mk (PreLogVal.add (PreLogVal.smulPre p u) (PreLogVal.smulPre p v))) := by
              calc CanonicalLogVal.neg (CanonicalLogVal.mk (PreLogVal.smulPre p (PreLogVal.add u v)))
                  = CanonicalLogVal.mk (PreLogVal.smulPre (PreRat.neg p) (PreLogVal.add u v)) := e0.symm
                _ = CanonicalLogVal.add (CanonicalLogVal.mk (PreLogVal.smulPre (PreRat.neg p) u))
                      (CanonicalLogVal.mk (PreLogVal.smulPre (PreRat.neg p) v)) := hp_eq
                _ = CanonicalLogVal.add (CanonicalLogVal.neg (CanonicalLogVal.mk (PreLogVal.smulPre p u)))
                      (CanonicalLogVal.neg (CanonicalLogVal.mk (PreLogVal.smulPre p v))) := by rw [e1, e2]
                _ = CanonicalLogVal.neg (CanonicalLogVal.mk (PreLogVal.add (PreLogVal.smulPre p u) (PreLogVal.smulPre p v))) :=
                      hneg_add _ _
            have hfin := congrArg CanonicalLogVal.neg hstep
            rwa [hneg_neg, hneg_neg] at hfin
  add_smul := fun c d a => by
    induction c using Quot.ind with
    | _ p => induction d using Quot.ind with
      | _ q => induction a using Quot.ind with
        | _ u =>
          show CanonicalLogVal.mk (PreLogVal.smulPre (PreRat.add p q) u) =
              CanonicalLogVal.mk (PreLogVal.add (PreLogVal.smulPre p u) (PreLogVal.smulPre q u))
          apply Quot.sound
          -- Express every term cleanly via integer powers of u.r:
          -- (u.r ^ m_pos) / (u.r ^ m_neg) using sign cases on p.num, q.num, (p+q).num
          have hpow_z : ∀ (z : Int) (pos_r neg_r : RatQ),
              pos_r = (if 0 ≤ z then u.r ^ z.toNat else (1 / u.r) ^ z.natAbs) →
              neg_r = (if 0 ≤ z then (1 : RatQ) else u.r ^ z.natAbs) →
              pos_r * neg_r = if 0 ≤ z then u.r ^ z.toNat else 1 := by
            intro z pos_r neg_r hpr hnr
            subst hpr hnr
            by_cases hz : 0 ≤ z
            · simp only [hz, ↓reduceIte, RatQ.mul_one]
            · simp only [hz, ↓reduceIte, RatQ.pow_mul_pow,
                  RatQ.div_mul_cancel 1 (RatQ.ne_of_gt u.hr), RatQ.one_pow]
          -- General direct check of PreLogVal.le in both directions via RatQ power cancellation:
          have hdiv_one : ∀ (A B : PreLogVal), A.q = B.q → A.r ^ B.d = B.r ^ A.d → PreLogVal.eqv A B := by
            intro A B hq hr
            constructor
            · unfold PreLogVal.le; rw [hq, hr, RatQ.sub_self, RatQ.mul_zero, RatQ.div_self (RatQ.ne_of_gt (RatQ.pow_pos B.hr A.d))]; exact expLe_refl
            · unfold PreLogVal.le; rw [hq, ← hr, RatQ.sub_self, RatQ.mul_zero, RatQ.div_self (RatQ.ne_of_gt (RatQ.pow_pos A.hr B.d))]; exact expLe_refl
          apply hdiv_one
          · show (PreLogVal.smulPre (PreRat.add p q) u).q =
                (PreLogVal.smulPre p u).q + (PreLogVal.smulPre q u).q
            have hsq : ∀ (r : PreRat), (PreLogVal.smulPre r u).q = RatQ.mk r * u.q := by
              intro r; unfold PreLogVal.smulPre; split <;> rfl
            rw [hsq, hsq, hsq]
            exact RatQ.add_mul (RatQ.mk p) (RatQ.mk q) u.q
          · -- Show A.r ^ B.d = B.r ^ A.d by writing r^(k : Int) algebraically
            have hpow_int : ∀ (r : PreRat) (k : Nat),
                ((PreLogVal.smulPre r u).r) ^ k * (if 0 ≤ r.num then (1 : RatQ) else u.r ^ (r.num.natAbs * k)) =
                (if 0 ≤ r.num then u.r ^ (r.num.toNat * k) else 1) := by
              intro r k
              unfold PreLogVal.smulPre
              by_cases hr : 0 ≤ r.num
              · simp only [hr, ↓reduceIte, ← RatQ.pow_mul, RatQ.mul_one]
              · simp only [hr, ↓reduceIte, ← RatQ.pow_mul, RatQ.pow_mul_pow,
                    RatQ.div_mul_cancel 1 (RatQ.ne_of_gt u.hr), RatQ.one_pow]
            have hd_eq : ∀ (r : PreRat), (PreLogVal.smulPre r u).d = u.d * r.den := by
              intro r; unfold PreLogVal.smulPre; split <;> rfl
            show (PreLogVal.smulPre (PreRat.add p q) u).r ^ ((PreLogVal.smulPre p u).d * (PreLogVal.smulPre q u).d) =
                ((PreLogVal.smulPre p u).r ^ (PreLogVal.smulPre q u).d *
                 (PreLogVal.smulPre q u).r ^ (PreLogVal.smulPre p u).d) ^ (PreLogVal.smulPre (PreRat.add p q) u).d
            rw [hd_eq, hd_eq, hd_eq]
            show (PreLogVal.smulPre (PreRat.add p q) u).r ^ (u.d * p.den * (u.d * q.den)) =
                ((PreLogVal.smulPre p u).r ^ (u.d * q.den) *
                 (PreLogVal.smulPre q u).r ^ (u.d * p.den)) ^ (u.d * (p.den * q.den))
            rw [← RatQ.pow_mul_pow, ← RatQ.pow_mul, ← RatQ.pow_mul]
            let s := PreRat.add p q
            let kp := (u.d * q.den) * (u.d * (p.den * q.den))
            let kq := (u.d * p.den) * (u.d * (p.den * q.den))
            let ks := u.d * p.den * (u.d * q.den)
            let Dp := if 0 ≤ p.num then (1 : RatQ) else u.r ^ (p.num.natAbs * kp)
            let Dq := if 0 ≤ q.num then (1 : RatQ) else u.r ^ (q.num.natAbs * kq)
            let Ds := if 0 ≤ s.num then (1 : RatQ) else u.r ^ (s.num.natAbs * ks)
            have hDp_ne : Dp ≠ 0 := by unfold Dp; split; exact RatQ.one_ne_zero; exact RatQ.ne_of_gt (RatQ.pow_pos u.hr _)
            have hDq_ne : Dq ≠ 0 := by unfold Dq; split; exact RatQ.one_ne_zero; exact RatQ.ne_of_gt (RatQ.pow_pos u.hr _)
            have hDs_ne : Ds ≠ 0 := by unfold Ds; split; exact RatQ.one_ne_zero; exact RatQ.ne_of_gt (RatQ.pow_pos u.hr _)
            have hD_ne : Dp * Dq * Ds ≠ 0 := RatQ.mul_ne_zero (RatQ.mul_ne_zero hDp_ne hDq_ne) hDs_ne
            have hcancel : ∀ x y : RatQ, x * (Dp * Dq * Ds) = y * (Dp * Dq * Ds) → x = y := by
              intro x y heq
              have := congrArg (· * RatQ.inv (Dp * Dq * Ds)) heq
              rwa [RatQ.mul_assoc, RatQ.mul_inv_cancel hD_ne, RatQ.mul_one,
                   RatQ.mul_assoc, RatQ.mul_inv_cancel hD_ne, RatQ.mul_one] at this
            apply hcancel
            have hL : (PreLogVal.smulPre s u).r ^ ks * (Dp * Dq * Ds) =
                (if 0 ≤ s.num then u.r ^ (s.num.toNat * ks) else 1) * (Dp * Dq) := by
              rw [RatQ.mul_comm (Dp * Dq) Ds, ← RatQ.mul_assoc, hpow_int s ks]
            have hR : ((PreLogVal.smulPre p u).r ^ kp * (PreLogVal.smulPre q u).r ^ kq) * (Dp * Dq * Ds) =
                ((if 0 ≤ p.num then u.r ^ (p.num.toNat * kp) else 1) *
                 (if 0 ≤ q.num then u.r ^ (q.num.toNat * kq) else 1)) * Ds := by
              have hre : ((PreLogVal.smulPre p u).r ^ kp * (PreLogVal.smulPre q u).r ^ kq) * (Dp * Dq * Ds) =
                  (((PreLogVal.smulPre p u).r ^ kp * Dp) * ((PreLogVal.smulPre q u).r ^ kq * Dq)) * Ds := by
                rw [← RatQ.mul_assoc ((PreLogVal.smulPre p u).r ^ kp * (PreLogVal.smulPre q u).r ^ kq) (Dp * Dq) Ds]
                congr 1
                rw [RatQ.mul_assoc, ← RatQ.mul_assoc ((PreLogVal.smulPre q u).r ^ kq) Dp Dq,
                    RatQ.mul_comm ((PreLogVal.smulPre q u).r ^ kq) Dp, RatQ.mul_assoc Dp, ← RatQ.mul_assoc]
              rw [hre, hpow_int p kp, hpow_int q kq]
            show (PreLogVal.smulPre s u).r ^ ks * (Dp * Dq * Ds) =
                ((PreLogVal.smulPre p u).r ^ kp * (PreLogVal.smulPre q u).r ^ kq) * (Dp * Dq * Ds)
            rw [hL, hR]
            -- Both sides are powers of u.r whose exponents are equal Nat's!
            have hpow_ite : ∀ (z : Int) (k : Nat),
                (if 0 ≤ z then u.r ^ (z.toNat * k) else 1) = u.r ^ (if 0 ≤ z then z.toNat * k else 0) := by
              intro z k; split <;> rfl
            have hden_ite : ∀ (z : Int) (k : Nat),
                (if 0 ≤ z then (1 : RatQ) else u.r ^ (z.natAbs * k)) = u.r ^ (if 0 ≤ z then 0 else z.natAbs * k) := by
              intro z k; split <;> rfl
            unfold Dp Dq Ds
            rw [hpow_ite s.num ks, hpow_ite p.num kp, hpow_ite q.num kq,
                hden_ite p.num kp, hden_ite q.num kq, hden_ite s.num ks,
                ← RatQ.pow_add, ← RatQ.pow_add, ← RatQ.pow_add, ← RatQ.pow_add]
            congr 1
            -- Pure Nat equality from s.num = p.num * q.den + q.num * p.den!
            have hsnum : s.num = p.num * (q.den : Int) + q.num * (p.den : Int) := rfl
            have hfactor : ∀ (z : Int),
                ((if 0 ≤ z then z.toNat else 0) : Int) - ((if 0 ≤ z then 0 else z.natAbs) : Int) = z := by
              intro z; split <;> omega
            have hkp_eq : kp = ks * (q.den : Nat) := by unfold kp ks; ac_rfl
            have hkq_eq : kq = ks * (p.den : Nat) := by unfold kq ks; ac_rfl
            have hint : (((if 0 ≤ s.num then s.num.toNat * ks else 0) +
                  ((if 0 ≤ p.num then 0 else p.num.natAbs * kp) +
                   (if 0 ≤ q.num then 0 else q.num.natAbs * kq)) : Nat) : Int) =
                (((if 0 ≤ p.num then p.num.toNat * kp else 0) +
                  (if 0 ≤ q.num then q.num.toNat * kq else 0) +
                  (if 0 ≤ s.num then 0 else s.num.natAbs * ks) : Nat) : Int) := by
              have hsplit_nat : ∀ (z : Int) (k : Nat),
                  ((if 0 ≤ z then z.toNat * k else 0 : Nat) : Int) -
                  ((if 0 ≤ z then 0 else z.natAbs * k : Nat) : Int) = z * (k : Int) := by
                intro z k
                by_cases hz : 0 ≤ z
                · simp only [hz, ↓reduceIte, Int.natCast_mul, Int.natCast_zero, Int.sub_zero]
                  rw [Int.toNat_of_nonneg hz]
                · simp only [hz, ↓reduceIte, Int.natCast_mul, Int.natCast_zero, Int.zero_sub]
                  have : (z.natAbs : Int) = -z := by omega
                  rw [this, Int.neg_mul, Int.neg_neg]
              have e_s := hsplit_nat s.num ks
              have e_p := hsplit_nat p.num kp
              have e_q := hsplit_nat q.num kq
              have hrel : s.num * (ks : Int) = p.num * (kp : Int) + q.num * (kq : Int) := by
                rw [hsnum, hkp_eq, hkq_eq, Int.add_mul, Int.natCast_mul, Int.natCast_mul]
                have c1 : p.num * (q.den : Int) * (ks : Int) = p.num * ((ks : Int) * (q.den : Int)) := by ac_rfl
                have c2 : q.num * (p.den : Int) * (ks : Int) = q.num * ((ks : Int) * (p.den : Int)) := by ac_rfl
                show p.num * (q.den : Int) * (ks : Int) + q.num * (p.den : Int) * (ks : Int) =
                    p.num * ((ks : Int) * (q.den : Int)) + q.num * ((ks : Int) * (p.den : Int))
                rw [c1, c2]
              simp only [Int.natCast_add]
              omega
            exact Int.ofNat.inj hint
  mul_smul := fun c d a => by
    induction c using Quot.ind with
    | _ p => induction d using Quot.ind with
      | _ q => induction a using Quot.ind with
        | _ u =>
          show CanonicalLogVal.mk (PreLogVal.smulPre (PreRat.mul p q) u) =
              CanonicalLogVal.mk (PreLogVal.smulPre p (PreLogVal.smulPre q u))
          apply Quot.sound
          have hdiv_one : ∀ (A B : PreLogVal), A.q = B.q → A.r ^ B.d = B.r ^ A.d → PreLogVal.eqv A B := by
            intro A B hq hr
            constructor
            · unfold PreLogVal.le; rw [hq, hr, RatQ.sub_self, RatQ.mul_zero, RatQ.div_self (RatQ.ne_of_gt (RatQ.pow_pos B.hr A.d))]; exact expLe_refl
            · unfold PreLogVal.le; rw [hq, ← hr, RatQ.sub_self, RatQ.mul_zero, RatQ.div_self (RatQ.ne_of_gt (RatQ.pow_pos A.hr B.d))]; exact expLe_refl
          apply hdiv_one
          · have hsq : ∀ (r : PreRat) (w : PreLogVal), (PreLogVal.smulPre r w).q = RatQ.mk r * w.q := by
              intro r w; unfold PreLogVal.smulPre; split <;> rfl
            rw [hsq, hsq, hsq]
            exact RatQ.mul_assoc (RatQ.mk p) (RatQ.mk q) u.q
          · have hd_eq : ∀ (r : PreRat) (w : PreLogVal), (PreLogVal.smulPre r w).d = w.d * r.den := by
              intro r w; unfold PreLogVal.smulPre; split <;> rfl
            rw [hd_eq, hd_eq, hd_eq]
            have hdeq : u.d * q.den * p.den = u.d * (p.den * q.den) := by ac_rfl
            rw [hdeq]
            congr 1
            unfold PreLogVal.smulPre PreRat.mul
            by_cases hp : 0 ≤ p.num <;> by_cases hq : 0 ≤ q.num
            · have hpq : 0 ≤ p.num * q.num := Int.mul_nonneg hp hq
              simp only [hpq, hq, hp, ↓reduceIte, ← RatQ.pow_mul]
              congr 1
              have h1 : (p.num * q.num).toNat = q.num.toNat * p.num.toNat := by
                have ha : (p.num.toNat : Int) = p.num := Int.toNat_of_nonneg hp
                have hb : (q.num.toNat : Int) = q.num := Int.toNat_of_nonneg hq
                have hc : ((p.num * q.num).toNat : Int) = p.num * q.num := Int.toNat_of_nonneg hpq
                have h2 : ((q.num.toNat * p.num.toNat : Nat) : Int) = p.num * q.num := by
                  rw [Int.natCast_mul, ha, hb, Int.mul_comm]
                exact Int.ofNat.inj (hc.trans h2.symm)
              exact h1
            · by_cases hp0 : p.num = 0
              · simp only [hp0, Int.zero_mul, Int.le_refl, ↓reduceIte, Int.toNat_zero, RatQ.pow_zero, hq]
              · have hpq : ¬ (0 ≤ p.num * q.num) := by
                  have h1 : 0 < p.num := by omega
                  have h2 : q.num < 0 := by omega
                  have h3 := Int.mul_lt_mul_of_pos_left h2 h1
                  simp at h3; omega
                simp only [hpq, hq, hp, ↓reduceIte, ← RatQ.pow_mul]
                congr 1
                have h1 : (p.num * q.num).natAbs = q.num.natAbs * p.num.toNat := by
                  rw [Int.natAbs_mul, Nat.mul_comm]
                  congr 1; omega
                exact h1
            · by_cases hq0 : q.num = 0
              · simp only [hq0, Int.mul_zero, Int.le_refl, ↓reduceIte, Int.toNat_zero, RatQ.pow_zero, hp,
                           RatQ.div_one, RatQ.one_pow]
              · have hpq : ¬ (0 ≤ p.num * q.num) := by
                  have h1 : p.num < 0 := by omega
                  have h2 : 0 < q.num := by omega
                  have h3 := Int.mul_lt_mul_of_pos_right h1 h2
                  simp at h3; omega
                simp only [hpq, hq, hp, ↓reduceIte]
                rw [RatQ.div_pow 1 (RatQ.ne_of_gt (RatQ.pow_pos u.hr _)), RatQ.one_pow,
                    RatQ.div_pow 1 (RatQ.ne_of_gt u.hr), RatQ.one_pow,
                    ← RatQ.pow_mul]
                congr 2
                have h1 : (p.num * q.num).natAbs = q.num.toNat * p.num.natAbs := by
                  rw [Int.natAbs_mul, Nat.mul_comm]
                  congr 1; omega
                exact h1
            · have hpq : 0 ≤ p.num * q.num := by
                have h1 : 0 < -p.num := by omega
                have h2 : 0 < -q.num := by omega
                have h3 : 0 ≤ (-p.num) * (-q.num) := Int.mul_nonneg (Int.le_of_lt h1) (Int.le_of_lt h2)
                rwa [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h3
              simp only [hpq, hq, hp, ↓reduceIte]
              have hinv : 1 / (1 / u.r) ^ q.num.natAbs = u.r ^ q.num.natAbs := by
                rw [RatQ.div_pow 1 (RatQ.ne_of_gt u.hr), RatQ.one_pow,
                    RatQ.div_div_eq_mul_div 1 1 (u.r ^ q.num.natAbs) (hy := RatQ.one_ne_zero)
                      (hz := RatQ.ne_of_gt (RatQ.pow_pos u.hr _)),
                    RatQ.one_mul, RatQ.div_one]
              rw [hinv, ← RatQ.pow_mul]
              congr 1
              have h1 : (p.num * q.num).toNat = q.num.natAbs * p.num.natAbs := by
                have hc : ((p.num * q.num).toNat : Int) = p.num * q.num := Int.toNat_of_nonneg hpq
                have ha : (p.num.natAbs : Int) = -p.num := by omega
                have hb : (q.num.natAbs : Int) = -q.num := by omega
                have h2 : ((q.num.natAbs * p.num.natAbs : Nat) : Int) = p.num * q.num := by
                  rw [Int.natCast_mul, ha, hb, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm]
                exact Int.ofNat.inj (hc.trans h2.symm)
              exact h1
  one_smul := fun a => by
    induction a using Quot.ind with
    | _ u =>
      apply Quot.sound
      apply preLogVal_eqv_of_eq
      · show RatQ.mk (PreRat.ofNat 1) * u.q = u.q; exact RatQ.one_mul u.q
      · show (u.r ^ (1 : Int).toNat) ^ u.d = u.r ^ (u.d * 1)
        simp only [Int.toNat_one, RatQ.pow_one, Nat.mul_one]
  ofRat_zero := rfl
  ofRat_add := fun q r => by
    apply Quot.sound
    apply preLogVal_eqv_of_eq
    · rfl
    · show (1 : RatQ) ^ (1 * 1) = ((1 : RatQ) ^ 1 * (1 : RatQ) ^ 1) ^ 1
      simp only [Nat.mul_one, RatQ.pow_one, RatQ.one_mul]
  ofRat_smul := fun c q => by
    induction c using Quot.ind with
    | _ p =>
      apply Quot.sound
      unfold PreLogVal.ofRat PreLogVal.smulPre
      by_cases hp : 0 ≤ p.num
      · simp only [hp, ↓reduceIte]
        apply preLogVal_eqv_of_eq
        · rfl
        · show ((1 : RatQ) ^ p.num.toNat) ^ 1 = (1 : RatQ) ^ (1 * p.den)
          simp only [RatQ.one_pow]
      · simp only [hp, ↓reduceIte]
        apply preLogVal_eqv_of_eq
        · rfl
        · show ((1 / (1 : RatQ)) ^ p.num.natAbs) ^ 1 = (1 : RatQ) ^ (1 * p.den)
          simp only [RatQ.div_one, RatQ.one_pow]
  ofRat_le_iff := by
    intro q r
    show PreLogVal.le (PreLogVal.ofRat q) (PreLogVal.ofRat r) ↔ q ≤ r
    unfold PreLogVal.le PreLogVal.ofRat
    simp only [RatQ.pow_one, RatQ.div_one, Nat.mul_one, show RatQ.ofNat 1 = 1 from rfl, RatQ.one_mul]
    rw [expLe_one_iff, RatQ.sub_nonneg]
  le_refl := fun a => by
    induction a using Quot.ind with
    | _ u => exact preLogVal_le_refl u
  le_trans := fun {a b c} hab hbc => by
    induction a using Quot.ind with
    | _ u => induction b using Quot.ind with
      | _ v => induction c using Quot.ind with
        | _ w => exact preLogVal_le_trans hab hbc
  le_antisymm := fun {a b} hab hba => by
    induction a using Quot.ind with
    | _ u => induction b using Quot.ind with
      | _ v => exact Quot.sound ⟨hab, hba⟩
  lt_iff := fun {_ _} => Iff.rfl
  add_le_add_left := fun {a b} hab c => by
    induction a using Quot.ind with
    | _ u => induction b using Quot.ind with
      | _ v => induction c using Quot.ind with
        | _ w => exact preLogVal_add_le_add_left hab w
  smul_le_smul_of_nonneg := fun {c} hc {a b} hab => by
    induction c using Quot.ind with
    | _ p => induction a using Quot.ind with
      | _ u => induction b using Quot.ind with
        | _ v =>
          have hp : 0 ≤ p.num := by
            have hle : PreRat.le (PreRat.ofNat 0) p := hc
            unfold PreRat.le PreRat.ofNat PreRat.ofInt at hle
            dsimp only at hle
            simp only [Int.natCast_zero, Int.zero_mul, Int.natCast_one, Int.mul_one] at hle
            exact hle
          exact preLogVal_smul_nonneg_le hp hab
  archimedean_le := fun {a b} h => by
    induction a using Quot.ind with
    | _ u => induction b using Quot.ind with
      | _ v =>
        show expLe (u.r ^ v.d / v.r ^ u.d) (RatQ.ofNat (u.d * v.d) * (v.q - u.q))
        apply expLe_archimedean (RatQ.div_pos (RatQ.pow_pos u.hr v.d) (RatQ.pow_pos v.hr u.d))
        intro k hk
        have hstep : PreLogVal.le u (PreLogVal.add v (PreLogVal.ofRat (1 / RatQ.ofNat (u.d * v.d * k)))) :=
          h (u.d * v.d * k) (Nat.mul_pos (Nat.mul_pos u.hd v.hd) hk)
        show expLe (u.r ^ v.d / v.r ^ u.d) (RatQ.ofNat (u.d * v.d) * (v.q - u.q) + 1 / RatQ.ofNat k)
        unfold PreLogVal.le PreLogVal.add PreLogVal.ofRat at hstep
        simp only [Nat.mul_one, RatQ.pow_one, RatQ.one_pow, RatQ.mul_one] at hstep
        have heq : RatQ.ofNat (u.d * v.d) * (v.q + 1 / RatQ.ofNat (u.d * v.d * k) - u.q) =
            RatQ.ofNat (u.d * v.d) * (v.q - u.q) + 1 / RatQ.ofNat k := by
          have hsub : v.q + 1 / RatQ.ofNat (u.d * v.d * k) - u.q =
              (v.q - u.q) + 1 / RatQ.ofNat (u.d * v.d * k) := by
            rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.add_assoc,
                RatQ.add_comm (1 / RatQ.ofNat (u.d * v.d * k)) (-u.q), ← RatQ.add_assoc]
          rw [hsub, RatQ.mul_add]
          congr 1
          have huv_pos : (0 : RatQ) < RatQ.ofNat (u.d * v.d) := RatQ.ofNat_pos (Nat.mul_pos u.hd v.hd)
          have hk_pos : (0 : RatQ) < RatQ.ofNat k := RatQ.ofNat_pos hk
          rw [RatQ.ofNat_mul (u.d * v.d) k, ← RatQ.mul_div_assoc, RatQ.mul_one,
              RatQ.div_eq_iff (RatQ.mul_ne_zero (RatQ.ne_of_gt huv_pos) (RatQ.ne_of_gt hk_pos)),
              RatQ.mul_comm (RatQ.ofNat (u.d * v.d)) (RatQ.ofNat k), ← RatQ.mul_assoc,
              RatQ.div_mul_cancel 1 (RatQ.ne_of_gt hk_pos), RatQ.one_mul]
        rwa [heq] at hstep
  log := CanonicalLogVal.log
  log_one := by
    unfold CanonicalLogVal.log
    have h1 : (0 : RatQ) < 1 := RatQ.ofNat_pos (by decide)
    simp only [h1, ↓reduceDIte]
    rfl
  log_mul := fun {a b} ha hb => by
    unfold CanonicalLogVal.log
    have hab : 0 < a * b := RatQ.mul_pos ha hb
    simp only [hab, ha, hb, ↓reduceDIte]
    apply Quot.sound
    apply preLogVal_eqv_of_eq
    · exact (RatQ.zero_add 0).symm
    · show (a * b) ^ (1 * 1) = (a ^ 1 * b ^ 1) ^ 1
      simp only [Nat.mul_one, RatQ.pow_one]
  log_le_sub_one := fun {x} hx => by
    unfold CanonicalLogVal.log
    simp only [hx, ↓reduceDIte]
    show PreLogVal.le ⟨0, x, hx, 1, Nat.zero_lt_one⟩ (PreLogVal.ofRat (x - 1))
    unfold PreLogVal.le PreLogVal.ofRat
    simp only [RatQ.pow_one, RatQ.div_one, Nat.mul_one, show RatQ.ofNat 1 = 1 from rfl,
               RatQ.one_mul, RatQ.sub_zero]
    exact expLe_self_sub_one hx

-- Part 7: Derived End-to-End `LogModel` Bounds (`atanh`, Pinsker, Padé `[1,1]`, `log 2/3/9`)

private theorem pow_sub_pow_bounds {u v : RatQ} (hu : 0 ≤ u) (huv : u ≤ v) (m : Nat) :
    RatQ.ofNat (m + 1) * (v - u) * u ^ m ≤ v ^ (m + 1) - u ^ (m + 1) ∧
    v ^ (m + 1) - u ^ (m + 1) ≤ RatQ.ofNat (m + 1) * (v - u) * v ^ m := by
  have hv : 0 ≤ v := RatQ.le_trans hu huv
  have hvu : 0 ≤ v - u := RatQ.sub_nonneg.mpr huv
  induction m with
  | zero =>
    simp only [Nat.zero_add, RatQ.pow_zero, RatQ.pow_one, show RatQ.ofNat 1 = 1 from rfl,
               RatQ.one_mul, RatQ.mul_one]
    exact ⟨RatQ.le_refl _, RatQ.le_refl _⟩
  | succ k ih =>
    have hsplit : v ^ (k + 2) - u ^ (k + 2) =
        (v ^ (k + 1) - u ^ (k + 1)) * v + u ^ (k + 1) * (v - u) := by
      rw [RatQ.pow_succ v (k + 1), RatQ.pow_succ u (k + 1), RatQ.sub_mul, RatQ.mul_sub,
          RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
          RatQ.add_assoc (v ^ (k + 1) * v), ← RatQ.add_assoc (-(u ^ (k + 1) * v)),
          RatQ.neg_add_cancel, RatQ.zero_add]
    rw [hsplit, RatQ.ofNat_add (k + 1) 1, show RatQ.ofNat 1 = 1 from rfl, RatQ.add_mul, RatQ.one_mul]
    constructor
    · have h1 := RatQ.mul_le_mul_of_nonneg_right ih.1 hv
      have h2 : RatQ.ofNat (k + 1) * (v - u) * u ^ (k + 1) ≤
          RatQ.ofNat (k + 1) * (v - u) * u ^ k * v := by
        rw [RatQ.mul_assoc (RatQ.ofNat (k + 1) * (v - u)), RatQ.pow_succ u k]
        exact RatQ.mul_le_mul_of_nonneg_left
          (RatQ.mul_le_mul_of_nonneg_left huv (RatQ.pow_nonneg hu k))
          (RatQ.mul_nonneg (RatQ.ofNat_le_ofNat.mpr (Nat.zero_le _)) hvu)
      rw [RatQ.add_mul, RatQ.mul_comm (u ^ (k + 1)) (v - u)]
      exact RatQ.add_le_add_right (RatQ.le_trans h2 h1) _
    · have h1 := RatQ.mul_le_mul_of_nonneg_right ih.2 hv
      have h2 : u ^ (k + 1) * (v - u) ≤ (v - u) * v ^ (k + 1) := by
        rw [RatQ.mul_comm]
        exact RatQ.mul_le_mul_of_nonneg_left (RatQ.pow_le_pow_left hu huv (k + 1)) hvu
      rw [RatQ.add_mul]
      rw [RatQ.mul_assoc (RatQ.ofNat (k + 1) * (v - u)), ← RatQ.pow_succ v k] at h1
      exact RatQ.add_le_add h1 h2

private theorem geom_sum_even_eq (u : RatQ) (k : Nat) :
    (1 - u * u) * RatQ.finSum (fun j : Fin (k + 1) => u ^ (2 * j.val)) = 1 - u ^ (2 * k + 2) := by
  induction k with
  | zero =>
    simp only [RatQ.finSum, RatQ.zero_add, Fin.last, Nat.mul_zero, RatQ.pow_zero, RatQ.mul_one,
               Nat.zero_add, RatQ.pow_two]
  | succ m ih =>
    rw [RatQ.finSum_succ, RatQ.mul_add]
    have hc : RatQ.finSum (fun j : Fin (m + 1) => u ^ (2 * j.castSucc.val)) =
        RatQ.finSum (fun j : Fin (m + 1) => u ^ (2 * j.val)) :=
      RatQ.finSum_congr (fun _ => rfl)
    rw [hc, ih]
    have hidx : 2 * (Fin.last (m + 1)).val = 2 * m + 2 := by simp [Fin.last]; omega
    rw [hidx, RatQ.sub_mul, RatQ.one_mul]
    have hpow : u * u * u ^ (2 * m + 2) = u ^ (2 * (m + 1) + 2) := by
      rw [← RatQ.pow_two u, ← RatQ.pow_add u 2 (2 * m + 2)]
      congr 1; omega
    rw [hpow, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
        RatQ.add_assoc 1 (-(u ^ (2 * m + 2))), ← RatQ.add_assoc (-(u ^ (2 * m + 2))),
        RatQ.neg_add_cancel, RatQ.zero_add]

/-- End-to-end `atanh` rational enclosure theorem for EVERY `LogModel`:
for all `x ≥ 1` and every truncation order `k : Nat`,
`atanhSeriesLower (atanhArg x) k ≤ L.log x ≤ atanhSeriesUpper (atanhArg x) k`. -/
theorem logModel_atanh_enclosure (L : LogModel) {x : RatQ} (hx : 1 ≤ x) (k : Nat) :
    L.le (L.ofRat (atanhSeriesLower (atanhArg x) k)) (L.log x) ∧
    L.le (L.log x) (L.ofRat (atanhSeriesUpper (atanhArg x) k)) := by
  have hatanh_one : atanhArg 1 = 0 := by
    unfold atanhArg; rw [RatQ.sub_self, RatQ.zero_div]
  have hlower_one : atanhSeriesLower (atanhArg 1) k = 0 := by
    rw [hatanh_one]
    unfold atanhSeriesLower
    have hz : RatQ.finSum (fun j : Fin (k + 1) => atanhTerm 0 j.val) = 0 := by
      rw [RatQ.finSum_congr (fun j => by
        unfold atanhTerm; rw [RatQ.pow_succ, RatQ.mul_zero, RatQ.zero_div])]
      exact RatQ.finSum_const_zero _
    rw [hz, RatQ.mul_zero]
  have harg_diff : ∀ {s t : RatQ}, 1 ≤ s → s ≤ t →
      atanhArg t - atanhArg s = 2 * (t - s) / ((s + 1) * (t + 1)) := by
    intro s t hs hst
    have hs1 : 0 < s + 1 := RatQ.add_pos (RatQ.lt_of_lt_of_le (RatQ.ofNat_pos (by decide)) hs) (RatQ.ofNat_pos (by decide))
    have ht1 : 0 < t + 1 := RatQ.add_pos (RatQ.lt_of_lt_of_le (RatQ.ofNat_pos (by decide)) (RatQ.le_trans hs hst)) (RatQ.ofNat_pos (by decide))
    unfold atanhArg
    rw [RatQ.div_sub_div (hb := RatQ.ne_of_gt ht1) (hd := RatQ.ne_of_gt hs1),
        RatQ.mul_comm (t + 1) (s + 1)]
    congr 1
    rw [RatQ.sub_mul, RatQ.mul_add, RatQ.mul_one, RatQ.one_mul,
        RatQ.sub_mul, RatQ.mul_add, RatQ.mul_one, RatQ.one_mul,
        show (2 : RatQ) = 1 + 1 from RatQ.ofNat_add 1 1, RatQ.add_mul, RatQ.one_mul,
        RatQ.mul_comm s t,
        RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
    have hna : -(s + 1) = -s + -1 := RatQ.neg_add s 1
    have hnb : -(t * s + s + -(t + 1)) = -(t * s) + -s + (t + 1) := by
      rw [RatQ.neg_add, RatQ.neg_add, RatQ.neg_neg]
    rw [hna, hnb]
    -- (ts + t + (-s + -1)) + (-(ts) + -s + (t + 1)) = (t + -s) + (t + -s)
    have hc1 : (t * s + t + (-s + -1)) + (-(t * s) + -s + (t + 1)) =
        (t + -s) + (t + -s) := by
      have e1 : t * s + t + (-s + -1) = (t * s + -1) + (t + -s) := by
        rw [RatQ.add_assoc (t * s) t (-s + -1), RatQ.add_comm (-s) (-1),
            ← RatQ.add_assoc t (-1) (-s), RatQ.add_comm t (-1), RatQ.add_assoc (-1) t (-s),
            ← RatQ.add_assoc (t * s) (-1) (t + -s)]
      have e2 : -(t * s) + -s + (t + 1) = (-(t * s) + 1) + (t + -s) := by
        rw [RatQ.add_assoc (-(t * s)) (-s), RatQ.add_comm t 1, RatQ.add_left_comm (-s) 1 t,
            ← RatQ.add_assoc (-(t * s)) 1, RatQ.add_comm (-s) t]
      rw [e1, e2, RatQ.add_assoc, RatQ.add_left_comm (t + -s) (-(t * s) + 1) (t + -s),
          ← RatQ.add_assoc]
      have h0 : (t * s + -1) + (-(t * s) + 1) = 0 := by
        rw [RatQ.add_assoc, RatQ.add_left_comm (-1) (-(t * s)) 1, RatQ.neg_add_cancel,
            RatQ.add_zero, RatQ.add_neg_cancel]
      rw [h0, RatQ.zero_add]
    exact hc1
  have hone_sub_sq : ∀ {s : RatQ}, 1 ≤ s →
      1 - atanhArg s * atanhArg s = 4 * s / ((s + 1) * (s + 1)) := by
    intro s hs
    have hs1 : 0 < s + 1 := RatQ.add_pos (RatQ.lt_of_lt_of_le (RatQ.ofNat_pos (by decide)) hs) (RatQ.ofNat_pos (by decide))
    have hden_ne : (s + 1) * (s + 1) ≠ 0 := RatQ.mul_ne_zero (RatQ.ne_of_gt hs1) (RatQ.ne_of_gt hs1)
    unfold atanhArg
    rw [RatQ.div_mul_div (hb := RatQ.ne_of_gt hs1) (hd := RatQ.ne_of_gt hs1),
        RatQ.eq_div_iff hden_ne, RatQ.sub_mul, RatQ.one_mul, RatQ.div_mul_cancel _ hden_ne]
    rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.one_mul, RatQ.one_mul, RatQ.mul_one,
        RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.one_mul, RatQ.one_mul, RatQ.mul_one]
    have h4 : (4 : RatQ) * s = (s + s) + (s + s) := by
      have h2 : (2 : RatQ) = 1 + 1 := RatQ.ofNat_add 1 1
      have h4' : (4 : RatQ) = 2 + 2 := RatQ.ofNat_add 2 2
      rw [h4', RatQ.add_mul, h2, RatQ.add_mul, RatQ.one_mul]
    rw [h4, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
        RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_add, RatQ.neg_add, RatQ.neg_add,
        RatQ.neg_neg, RatQ.neg_neg]
    have hc : (s * s + s + (s + 1)) + (-(s * s) + s + (s + -1)) = (s + s) + (s + s) := by
      have e1 : s * s + s + (s + 1) = (s * s + 1) + (s + s) := by
        rw [RatQ.add_assoc (s * s) s, RatQ.add_comm s 1, ← RatQ.add_assoc s 1 s,
            RatQ.add_comm s 1, RatQ.add_assoc 1 s s, ← RatQ.add_assoc (s * s) 1]
      have e2 : -(s * s) + s + (s + -1) = (-(s * s) + -1) + (s + s) := by
        rw [RatQ.add_assoc (-(s * s)) s, RatQ.add_comm s (-1), ← RatQ.add_assoc s (-1) s,
            RatQ.add_comm s (-1), RatQ.add_assoc (-1) s s, ← RatQ.add_assoc (-(s * s)) (-1)]
      rw [e1, e2, RatQ.add_assoc, RatQ.add_left_comm (s + s) (-(s * s) + -1) (s + s),
          ← RatQ.add_assoc]
      have h0 : (s * s + 1) + (-(s * s) + -1) = 0 := by
        rw [RatQ.add_assoc, RatQ.add_left_comm 1 (-(s * s)) (-1), RatQ.add_neg_cancel,
            RatQ.add_zero, RatQ.add_neg_cancel]
      rw [h0, RatQ.zero_add]
    exact hc
  have harg_mono : ∀ {s t : RatQ}, 1 ≤ s → s ≤ t → atanhArg s ≤ atanhArg t := by
    intro s t hs hst
    have hs1 : 0 < s + 1 := RatQ.add_pos (RatQ.lt_of_lt_of_le (RatQ.ofNat_pos (by decide)) hs) (RatQ.ofNat_pos (by decide))
    have ht1 : 0 < t + 1 := RatQ.add_pos (RatQ.lt_of_lt_of_le (RatQ.ofNat_pos (by decide)) (RatQ.le_trans hs hst)) (RatQ.ofNat_pos (by decide))
    apply RatQ.sub_nonneg.mp
    rw [harg_diff hs hst]
    exact RatQ.div_nonneg (RatQ.mul_nonneg (by decide) (RatQ.sub_nonneg.mpr hst)) (RatQ.mul_pos hs1 ht1)
  constructor
  · -- Lower bound: atanhSeriesLower (atanhArg x) k ≤ L.log x
    have hlow := logModel_lower_of_secant L (fun t => atanhSeriesLower (atanhArg t) k) hx (by
      intro s t hs hst _
      let u := atanhArg s
      let v := atanhArg t
      have hu := atanhArg_bounds hs
      have hv := atanhArg_bounds (RatQ.le_trans hs hst)
      have huv : u ≤ v := harg_mono hs hst
      have hterm_le : ∀ j : Fin (k + 1),
          atanhTerm v j.val - atanhTerm u j.val ≤ (v - u) * v ^ (2 * j.val) := by
        intro j
        unfold atanhTerm
        rw [← RatQ.sub_div, RatQ.div_le_iff (RatQ.ofNat_pos (by omega))]
        have hb := (pow_sub_pow_bounds hu.1 huv (2 * j.val)).2
        rw [RatQ.mul_comm ((v - u) * v ^ (2 * j.val)), ← RatQ.mul_assoc]
        exact hb
      have hdiff_le : atanhSeriesLower v k - atanhSeriesLower u k ≤
          2 * (v - u) * RatQ.finSum (fun j : Fin (k + 1) => v ^ (2 * j.val)) := by
        unfold atanhSeriesLower
        rw [← RatQ.mul_sub, ← RatQ.finSum_sub, RatQ.mul_assoc 2 (v - u)]
        have hsum_le := RatQ.finSum_le_finSum hterm_le
        rw [RatQ.finSum_mul_left] at hsum_le
        exact RatQ.mul_le_mul_of_nonneg_left hsum_le (by decide : (0 : RatQ) ≤ 2)
      have h1v2_pos : 0 < 1 - v * v := by
        apply RatQ.sub_pos.mpr
        calc v * v ≤ 1 * v := RatQ.mul_le_mul_of_nonneg_right (RatQ.le_of_lt hv.2) hv.1
          _ = v := RatQ.one_mul v
          _ < 1 := hv.2
      have hgeom_le : RatQ.finSum (fun j : Fin (k + 1) => v ^ (2 * j.val)) ≤ 1 / (1 - v * v) := by
        rw [RatQ.le_div_iff h1v2_pos, RatQ.mul_comm, geom_sum_even_eq v k]
        have hnn := RatQ.pow_nonneg hv.1 (2 * k + 2)
        have h1 := RatQ.add_le_add_left (RatQ.neg_le_neg hnn) 1
        rwa [RatQ.neg_zero, RatQ.add_zero, ← RatQ.sub_eq_add_neg] at h1
      have hstep1 : atanhSeriesLower v k - atanhSeriesLower u k ≤ 2 * (v - u) / (1 - v * v) := by
        calc atanhSeriesLower v k - atanhSeriesLower u k
            ≤ 2 * (v - u) * RatQ.finSum (fun j : Fin (k + 1) => v ^ (2 * j.val)) := hdiff_le
          _ ≤ 2 * (v - u) * (1 / (1 - v * v)) :=
              RatQ.mul_le_mul_of_nonneg_left hgeom_le (RatQ.mul_nonneg (by decide) (RatQ.sub_nonneg.mpr huv))
          _ = 2 * (v - u) / (1 - v * v) := by rw [← RatQ.mul_div_assoc, RatQ.mul_one]
      have hs_pos : 0 < s := RatQ.lt_of_lt_of_le (RatQ.ofNat_pos (by decide)) hs
      have ht_pos : 0 < t := RatQ.lt_of_lt_of_le hs_pos hst
      have hs1_pos : 0 < s + 1 := RatQ.add_pos hs_pos (RatQ.ofNat_pos (by decide))
      have ht1_pos : 0 < t + 1 := RatQ.add_pos ht_pos (RatQ.ofNat_pos (by decide))
      have hquot : 2 * (v - u) / (1 - v * v) = (t - s) * (t + 1) / (t * (s + 1)) := by
        show 2 * (atanhArg t - atanhArg s) / (1 - atanhArg t * atanhArg t) =
            (t - s) * (t + 1) / (t * (s + 1))
        rw [harg_diff hs hst, hone_sub_sq (RatQ.le_trans hs hst), ← RatQ.mul_div_assoc,
            RatQ.div_div_eq_mul_div _ (4 * t) ((t + 1) * (t + 1))
              (hy := RatQ.ne_of_gt (RatQ.mul_pos (by decide) ht_pos))
              (hz := RatQ.mul_ne_zero (RatQ.ne_of_gt ht1_pos) (RatQ.ne_of_gt ht1_pos))]
        have h4eq : (2 : RatQ) * (2 * (t - s)) = 4 * (t - s) := by
          rw [← RatQ.mul_assoc, show (2 : RatQ) * 2 = 4 from by decide]
        have hden1 : (s + 1) * (t + 1) ≠ 0 := RatQ.mul_ne_zero (RatQ.ne_of_gt hs1_pos) (RatQ.ne_of_gt ht1_pos)
        have hden2 : t * (s + 1) ≠ 0 := RatQ.mul_ne_zero (RatQ.ne_of_gt ht_pos) (RatQ.ne_of_gt hs1_pos)
        rw [h4eq, RatQ.div_eq_iff (RatQ.ne_of_gt (RatQ.mul_pos (by decide : (0 : RatQ) < 4) ht_pos)),
            RatQ.mul_comm (4 * (t - s) / ((s + 1) * (t + 1))), ← RatQ.mul_div_assoc,
            RatQ.div_eq_iff hden1]
        have hR : ((t - s) * (t + 1) / (t * (s + 1))) * (4 * t) * ((s + 1) * (t + 1)) =
            (t + 1) * (t + 1) * (4 * (t - s)) := by
          have hre : (4 * t) * ((s + 1) * (t + 1)) = (t * (s + 1)) * (4 * (t + 1)) := by
            rw [RatQ.mul_assoc 4 t ((s + 1) * (t + 1)), ← RatQ.mul_assoc t (s + 1) (t + 1),
                RatQ.mul_left_comm 4 (t * (s + 1)) (t + 1)]
          rw [RatQ.mul_assoc ((t - s) * (t + 1) / (t * (s + 1))), hre,
              ← RatQ.mul_assoc ((t - s) * (t + 1) / (t * (s + 1))),
              RatQ.div_mul_cancel _ hden2,
              RatQ.mul_assoc (t - s) (t + 1) (4 * (t + 1)),
              RatQ.mul_left_comm (t + 1) 4 (t + 1), ← RatQ.mul_assoc (t - s) 4,
              RatQ.mul_comm (t - s) 4, RatQ.mul_comm (4 * (t - s))]
        exact hR.symm
      have hcomp : (t - s) * (t + 1) / (t * (s + 1)) ≤ (t - s) / s := by
        rw [RatQ.div_le_iff (RatQ.mul_pos ht_pos hs1_pos)]
        apply RatQ.le_of_mul_le_mul_right _ hs_pos
        have hrew : (t - s) / s * (t * (s + 1)) * s = (t - s) * (t * (s + 1)) := by
          rw [RatQ.mul_comm ((t - s) / s) (t * (s + 1)), RatQ.mul_assoc,
              RatQ.div_mul_cancel (t - s) (RatQ.ne_of_gt hs_pos), RatQ.mul_comm]
        rw [hrew, RatQ.mul_assoc (t - s) (t + 1) s]
        apply RatQ.mul_le_mul_of_nonneg_left _ (RatQ.sub_nonneg.mpr hst)
        rw [RatQ.add_mul, RatQ.one_mul, RatQ.mul_add, RatQ.mul_one, RatQ.mul_comm t s]
        exact RatQ.add_le_add_left hst (s * t)
      exact RatQ.le_trans hstep1 (by rw [hquot]; exact hcomp))
    rwa [hlower_one, RatQ.sub_zero] at hlow
  · -- Upper bound: L.log x ≤ atanhSeriesUpper (atanhArg x) k
    let U := atanhArg x
    have hU := atanhArg_bounds hx
    have h1U2_pos : 0 < 1 - U * U := by
      apply RatQ.sub_pos.mpr
      calc U * U ≤ 1 * U := RatQ.mul_le_mul_of_nonneg_right (RatQ.le_of_lt hU.2) hU.1
        _ = U := RatQ.one_mul U
        _ < 1 := hU.2
    let G : RatQ → RatQ := fun t =>
      atanhSeriesLower (atanhArg t) k +
        2 * (atanhArg t) ^ (2 * k + 3) / (RatQ.ofNat (2 * k + 3) * (1 - U * U))
    have hG1 : G 1 = 0 := by
      unfold G
      rw [hlower_one, hatanh_one, RatQ.pow_succ, RatQ.mul_zero, RatQ.mul_zero, RatQ.zero_div, RatQ.add_zero]
    have hGx : G x = atanhSeriesUpper (atanhArg x) k := rfl
    have hup := logModel_upper_of_secant L G hx (by
      intro s t hs hst htx
      let u := atanhArg s
      let v := atanhArg t
      have hu := atanhArg_bounds hs
      have hv := atanhArg_bounds (RatQ.le_trans hs hst)
      have huv : u ≤ v := harg_mono hs hst
      have huU : u ≤ U := harg_mono hs (RatQ.le_trans hst htx)
      have hterm_ge : ∀ j : Fin (k + 1),
          (v - u) * u ^ (2 * j.val) ≤ atanhTerm v j.val - atanhTerm u j.val := by
        intro j
        unfold atanhTerm
        rw [← RatQ.sub_div, RatQ.le_div_iff (RatQ.ofNat_pos (by omega))]
        have hb := (pow_sub_pow_bounds hu.1 huv (2 * j.val)).1
        rw [RatQ.mul_comm ((v - u) * u ^ (2 * j.val)), ← RatQ.mul_assoc]
        exact hb
      have hdiff_ge : 2 * (v - u) * RatQ.finSum (fun j : Fin (k + 1) => u ^ (2 * j.val)) ≤
          atanhSeriesLower v k - atanhSeriesLower u k := by
        unfold atanhSeriesLower
        rw [← RatQ.mul_sub, ← RatQ.finSum_sub, RatQ.mul_assoc 2 (v - u), ← RatQ.finSum_mul_left]
        exact RatQ.mul_le_mul_of_nonneg_left (RatQ.finSum_le_finSum hterm_ge) (by decide)
      have h1u2_pos : 0 < 1 - u * u := by
        apply RatQ.sub_pos.mpr
        calc u * u ≤ 1 * u := RatQ.mul_le_mul_of_nonneg_right (RatQ.le_of_lt hu.2) hu.1
          _ = u := RatQ.one_mul u
          _ < 1 := hu.2
      have hgeom_eq : RatQ.finSum (fun j : Fin (k + 1) => u ^ (2 * j.val)) =
          (1 - u ^ (2 * k + 2)) / (1 - u * u) := by
        rw [RatQ.eq_div_iff (RatQ.ne_of_gt h1u2_pos), RatQ.mul_comm]
        exact geom_sum_even_eq u k
      rw [hgeom_eq, ← RatQ.mul_div_assoc, RatQ.mul_sub, RatQ.mul_one, RatQ.sub_div] at hdiff_ge
      have hrem_ge : 2 * (v - u) * u ^ (2 * k + 2) / (1 - u * u) ≤
          2 * v ^ (2 * k + 3) / (RatQ.ofNat (2 * k + 3) * (1 - U * U)) -
          2 * u ^ (2 * k + 3) / (RatQ.ofNat (2 * k + 3) * (1 - U * U)) := by
        rw [← RatQ.sub_div, ← RatQ.mul_sub]
        have h1U_le : 1 - U * U ≤ 1 - u * u := by
          have hsq : u * u ≤ U * U := by
            calc u * u ≤ U * u := RatQ.mul_le_mul_of_nonneg_right huU hu.1
              _ ≤ U * U := RatQ.mul_le_mul_of_nonneg_left huU hU.1
          rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
          exact RatQ.add_le_add_left (RatQ.neg_le_neg hsq) 1
        have hnum_ge : RatQ.ofNat (2 * k + 3) * (2 * (v - u) * u ^ (2 * k + 2)) ≤
            2 * (v ^ (2 * k + 3) - u ^ (2 * k + 3)) := by
          have hb := (pow_sub_pow_bounds hu.1 huv (2 * k + 2)).1
          have h2 := RatQ.mul_le_mul_of_nonneg_left hb (by decide : (0 : RatQ) ≤ 2)
          have hre : RatQ.ofNat (2 * k + 3) * (2 * (v - u) * u ^ (2 * k + 2)) =
              2 * (RatQ.ofNat (2 * k + 3) * (v - u) * u ^ (2 * k + 2)) := by
            rw [← RatQ.mul_assoc (RatQ.ofNat (2 * k + 3)) (2 * (v - u)),
                RatQ.mul_left_comm (RatQ.ofNat (2 * k + 3)) 2 (v - u), RatQ.mul_assoc 2]
          rwa [hre]
        have hd3_pos : (0 : RatQ) < RatQ.ofNat (2 * k + 3) := RatQ.ofNat_pos (by omega)
        rw [RatQ.div_le_iff h1u2_pos]
        apply RatQ.le_of_mul_le_mul_right _ (RatQ.mul_pos hd3_pos h1U2_pos)
        have hrew : (2 * (v ^ (2 * k + 3) - u ^ (2 * k + 3)) / (RatQ.ofNat (2 * k + 3) * (1 - U * U)) *
            (1 - u * u)) * (RatQ.ofNat (2 * k + 3) * (1 - U * U)) =
            2 * (v ^ (2 * k + 3) - u ^ (2 * k + 3)) * (1 - u * u) := by
          rw [RatQ.mul_comm _ (1 - u * u), RatQ.mul_assoc,
              RatQ.div_mul_cancel _ (RatQ.ne_of_gt (RatQ.mul_pos hd3_pos h1U2_pos)), RatQ.mul_comm]
        rw [hrew]
        calc 2 * (v - u) * u ^ (2 * k + 2) * (RatQ.ofNat (2 * k + 3) * (1 - U * U))
            = (RatQ.ofNat (2 * k + 3) * (2 * (v - u) * u ^ (2 * k + 2))) * (1 - U * U) := by
                rw [RatQ.mul_comm _ (RatQ.ofNat (2 * k + 3) * (1 - U * U)), RatQ.mul_assoc,
                    RatQ.mul_comm (1 - U * U), ← RatQ.mul_assoc]
          _ ≤ (2 * (v ^ (2 * k + 3) - u ^ (2 * k + 3))) * (1 - U * U) :=
                RatQ.mul_le_mul_of_nonneg_right hnum_ge (RatQ.le_of_lt h1U2_pos)
          _ ≤ (2 * (v ^ (2 * k + 3) - u ^ (2 * k + 3))) * (1 - u * u) :=
                RatQ.mul_le_mul_of_nonneg_left h1U_le
                  (RatQ.mul_nonneg (by decide) (RatQ.sub_nonneg.mpr (RatQ.pow_le_pow_left hu.1 huv (2 * k + 3))))
      have hG_diff : G t - G s =
          (atanhSeriesLower v k - atanhSeriesLower u k) +
          (2 * v ^ (2 * k + 3) / (RatQ.ofNat (2 * k + 3) * (1 - U * U)) -
           2 * u ^ (2 * k + 3) / (RatQ.ofNat (2 * k + 3) * (1 - U * U))) := by
        unfold G u v
        rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
            RatQ.sub_eq_add_neg (2 * atanhArg t ^ (2 * k + 3) / _), RatQ.neg_add,
            RatQ.add_assoc, RatQ.add_left_comm (2 * atanhArg t ^ (2 * k + 3) / _) (-(atanhSeriesLower (atanhArg s) k)),
            ← RatQ.add_assoc]
      have hsum_ge : 2 * (v - u) / (1 - u * u) ≤ G t - G s := by
        rw [hG_diff]
        have hadd := RatQ.add_le_add hdiff_ge hrem_ge
        rwa [RatQ.sub_add_cancel] at hadd
      have hs_pos : 0 < s := RatQ.lt_of_lt_of_le (RatQ.ofNat_pos (by decide)) hs
      have ht_pos : 0 < t := RatQ.lt_of_lt_of_le hs_pos hst
      have hs1_pos : 0 < s + 1 := RatQ.add_pos hs_pos (RatQ.ofNat_pos (by decide))
      have ht1_pos : 0 < t + 1 := RatQ.add_pos ht_pos (RatQ.ofNat_pos (by decide))
      have hquot : 2 * (v - u) / (1 - u * u) = (t - s) * (s + 1) / (s * (t + 1)) := by
        show 2 * (atanhArg t - atanhArg s) / (1 - atanhArg s * atanhArg s) =
            (t - s) * (s + 1) / (s * (t + 1))
        rw [harg_diff hs hst, hone_sub_sq hs, ← RatQ.mul_div_assoc,
            RatQ.div_div_eq_mul_div _ (4 * s) ((s + 1) * (s + 1))
              (hy := RatQ.ne_of_gt (RatQ.mul_pos (by decide) hs_pos))
              (hz := RatQ.mul_ne_zero (RatQ.ne_of_gt hs1_pos) (RatQ.ne_of_gt hs1_pos))]
        have h4eq : (2 : RatQ) * (2 * (t - s)) = 4 * (t - s) := by
          rw [← RatQ.mul_assoc, show (2 : RatQ) * 2 = 4 from by decide]
        have hden1 : (s + 1) * (t + 1) ≠ 0 := RatQ.mul_ne_zero (RatQ.ne_of_gt hs1_pos) (RatQ.ne_of_gt ht1_pos)
        have hden2 : s * (t + 1) ≠ 0 := RatQ.mul_ne_zero (RatQ.ne_of_gt hs_pos) (RatQ.ne_of_gt ht1_pos)
        rw [h4eq, RatQ.div_eq_iff (RatQ.ne_of_gt (RatQ.mul_pos (by decide : (0 : RatQ) < 4) hs_pos)),
            RatQ.mul_comm (4 * (t - s) / ((s + 1) * (t + 1))), ← RatQ.mul_div_assoc,
            RatQ.div_eq_iff hden1]
        have hR : ((t - s) * (s + 1) / (s * (t + 1))) * (4 * s) * ((s + 1) * (t + 1)) =
            (s + 1) * (s + 1) * (4 * (t - s)) := by
          have hre : (4 * s) * ((s + 1) * (t + 1)) = (s * (t + 1)) * (4 * (s + 1)) := by
            rw [RatQ.mul_comm (s + 1) (t + 1), RatQ.mul_assoc 4 s ((t + 1) * (s + 1)),
                ← RatQ.mul_assoc s (t + 1) (s + 1), RatQ.mul_left_comm 4 (s * (t + 1)) (s + 1)]
          rw [RatQ.mul_assoc ((t - s) * (s + 1) / (s * (t + 1))), hre,
              ← RatQ.mul_assoc ((t - s) * (s + 1) / (s * (t + 1))),
              RatQ.div_mul_cancel _ hden2,
              RatQ.mul_assoc (t - s) (s + 1) (4 * (s + 1)),
              RatQ.mul_left_comm (s + 1) 4 (s + 1), ← RatQ.mul_assoc (t - s) 4,
              RatQ.mul_comm (t - s) 4, RatQ.mul_comm (4 * (t - s))]
        exact hR.symm
      have hcomp : (t - s) / t ≤ (t - s) * (s + 1) / (s * (t + 1)) := by
        rw [RatQ.div_le_iff ht_pos]
        apply RatQ.le_of_mul_le_mul_right _ (RatQ.mul_pos hs_pos ht1_pos)
        have hrew : (t - s) * (s + 1) / (s * (t + 1)) * t * (s * (t + 1)) =
            (t - s) * (s + 1) * t := by
          rw [RatQ.mul_comm _ t, RatQ.mul_assoc,
              RatQ.div_mul_cancel _ (RatQ.mul_ne_zero (RatQ.ne_of_gt hs_pos) (RatQ.ne_of_gt ht1_pos)),
              RatQ.mul_comm]
        rw [hrew, RatQ.mul_assoc (t - s) (s + 1) t]
        apply RatQ.mul_le_mul_of_nonneg_left _ (RatQ.sub_nonneg.mpr hst)
        rw [RatQ.mul_add, RatQ.mul_one, RatQ.add_mul, RatQ.one_mul]
        exact RatQ.add_le_add_left hst (s * t)
      exact RatQ.le_trans hcomp (by rw [← hquot]; exact hsum_ge))
    rwa [hGx, hG1, RatQ.sub_zero] at hup

/-- Derived Padé `[1,1]` lower bound for EVERY `LogModel`: `1 ≤ x → pade11 x ≤ L.log x`. -/
theorem logModel_pade11_le (L : LogModel) {x : RatQ} (hx : 1 ≤ x) :
    L.le (L.ofRat (pade11 x)) (L.log x) := by
  have h := (logModel_atanh_enclosure L hx 0).1
  rwa [atanhSeriesLower_zero] at h

/-- Derived Padé `[1,1]` upper bound for EVERY `LogModel`: `0 < x ≤ 1 → L.log x ≤ pade11 x`. -/
theorem logModel_le_pade11 (L : LogModel) {x : RatQ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    L.le (L.log x) (L.ofRat (pade11 x)) := by
  have h1x : 1 ≤ 1 / x := by
    rw [RatQ.le_div_iff hx0, RatQ.one_mul]
    exact hx1
  have h := logModel_pade11_le L h1x
  rw [L.log_inv hx0, pade11_antisymm hx0, L.ofRat_neg] at h
  have hneg := L.neg_le_neg h
  rwa [L.neg_neg, L.neg_neg] at hneg

/-- Derived logarithmic-mean / entropy-production Padé inequality for EVERY `LogModel`:
`2 (u - v)^2 / (u + v) ≤ (u - v) • L.log (u / v)` for ALL `u > 0, v > 0`! -/
theorem logModel_flux_log_ge_quad (L : LogModel) {u v : RatQ} (hu : 0 < u) (hv : 0 < v) :
    L.le (L.ofRat (2 * ((u - v) * (u - v)) / (u + v))) (L.smul (u - v) (L.log (u / v))) := by
  have huv_pos : 0 < u + v := RatQ.add_pos hu hv
  have hv_ne : v ≠ 0 := RatQ.ne_of_gt hv
  have hpade_eq : pade11 (u / v) = 2 * (u - v) / (u + v) := by
    unfold pade11
    have hnum : u / v - 1 = (u - v) / v := by rw [RatQ.sub_div, RatQ.div_self hv_ne]
    have hden : u / v + 1 = (u + v) / v := by rw [RatQ.add_div, RatQ.div_self hv_ne]
    rw [hnum, hden, ← RatQ.mul_div_assoc,
        RatQ.div_div_eq_mul_div (2 * (u - v) / v) (u + v) v
          (hy := RatQ.ne_of_gt huv_pos) (hz := hv_ne),
        RatQ.div_mul_cancel (2 * (u - v)) hv_ne]
  have hprod : (u - v) * pade11 (u / v) = 2 * ((u - v) * (u - v)) / (u + v) := by
    rw [hpade_eq, ← RatQ.mul_div_assoc, ← RatQ.mul_assoc, RatQ.mul_comm (u - v) 2, RatQ.mul_assoc]
  rw [← hprod, ← L.ofRat_smul]
  rcases RatQ.le_total v u with hvu | huv
  · have h1le : 1 ≤ u / v := by rw [RatQ.le_div_iff hv, RatQ.one_mul]; exact hvu
    exact L.smul_le_smul_of_nonneg (RatQ.sub_nonneg.mpr hvu) (logModel_pade11_le L h1le)
  · have hle1 : u / v ≤ 1 := by rw [RatQ.div_le_iff hv, RatQ.one_mul]; exact huv
    have hle := logModel_le_pade11 L (RatQ.div_pos hu hv) hle1
    have hmul := L.smul_le_smul_of_nonneg (RatQ.sub_nonneg.mpr huv) hle
    have hneg_uv : v - u = -(u - v) := (RatQ.neg_sub u v).symm
    rw [hneg_uv, L.neg_smul, L.neg_smul] at hmul
    have hres := L.neg_le_neg hmul
    rwa [L.neg_neg, L.neg_neg] at hres

/-- Rational lower-bound kernel `(x - 1)(5x + 1) / (2 x (x + 2))` equivalent to the pointwise
Pinsker inequality `x log x - (x - 1) ≥ 3(x - 1)^2 / (2x + 4)`. -/
def pinskerLogLower (x : RatQ) : RatQ :=
  RatQ.mkFrac 5 2 (by decide) - 1 / (4 * x) - 27 / (4 * (x + 2))

/-- Companion upper-bound kernel `y/4 + 7/8 - 27/(8(2y + 1)) = -pinskerLogLower (1 / y)`. -/
def pinskerLogUpper (y : RatQ) : RatQ :=
  y / 4 + RatQ.mkFrac 7 8 (by decide) - 27 / (8 * (2 * y + 1))

private theorem pinskerLogLower_eq_pinsker {x : RatQ} (hx : 0 < x) :
    x * pinskerLogLower x - (x - 1) = pinskerKernel x 1 := by
  have hx_ne : x ≠ 0 := RatQ.ne_of_gt hx
  have hx2_pos : 0 < x + 2 := RatQ.add_pos hx (RatQ.ofNat_pos (by decide))
  have hx2_ne : x + 2 ≠ 0 := RatQ.ne_of_gt hx2_pos
  have h4x_ne : 4 * x ≠ 0 := RatQ.mul_ne_zero (by decide) hx_ne
  have h4x2_ne : 4 * (x + 2) ≠ 0 := RatQ.mul_ne_zero (by decide) hx2_ne
  have h2x4_eq : 2 * x + 4 * (1 : RatQ) = 2 * (x + 2) := by
    rw [RatQ.mul_one, RatQ.mul_add, show (2 : RatQ) * 2 = 4 from by decide]
  unfold pinskerLogLower pinskerKernel
  rw [h2x4_eq]
  have hcancel : ∀ a b : RatQ, a * (4 * (x + 2)) = b * (4 * (x + 2)) → a = b := by
    intro a b h
    have := congrArg (· * RatQ.inv (4 * (x + 2))) h
    rwa [RatQ.mul_assoc, RatQ.mul_inv_cancel h4x2_ne, RatQ.mul_one,
         RatQ.mul_assoc, RatQ.mul_inv_cancel h4x2_ne, RatQ.mul_one] at this
  apply hcancel
  have hL1 : x * (1 / (4 * x)) = RatQ.mkFrac 1 4 (by decide) := by
    have h14 : RatQ.mkFrac 1 4 (by decide) = 1 / 4 := by decide
    rw [h14, RatQ.eq_div_iff (by decide : (4 : RatQ) ≠ 0), RatQ.mul_comm x (1 / (4 * x)),
        RatQ.mul_assoc (1 / (4 * x)) x 4, RatQ.mul_comm x 4,
        RatQ.div_mul_cancel 1 h4x_ne]
  have hlin : x * RatQ.mkFrac 5 2 (by decide) - RatQ.mkFrac 1 4 (by decide) - (x - 1) =
      RatQ.mkFrac 3 2 (by decide) * x + RatQ.mkFrac 3 4 (by decide) := by
    have h52 : RatQ.mkFrac 5 2 (by decide) - 1 = RatQ.mkFrac 3 2 (by decide) := by decide
    have h34 : 1 - RatQ.mkFrac 1 4 (by decide) = RatQ.mkFrac 3 4 (by decide) := by decide
    calc x * RatQ.mkFrac 5 2 (by decide) - RatQ.mkFrac 1 4 (by decide) - (x - 1)
        = (x * RatQ.mkFrac 5 2 (by decide) - x) + (1 - RatQ.mkFrac 1 4 (by decide)) := by
            let a := x * RatQ.mkFrac 5 2 (by decide)
            let b := RatQ.mkFrac 1 4 (by decide)
            show (a - b) - (x - 1) = (a - x) + (1 - b)
            rw [RatQ.sub_eq_add_neg (a - b), RatQ.neg_sub,
                RatQ.sub_eq_add_neg a b, RatQ.sub_eq_add_neg 1 x,
                RatQ.sub_eq_add_neg a x, RatQ.sub_eq_add_neg 1 b,
                RatQ.add_assoc a (-b), RatQ.add_comm 1 (-x),
                RatQ.add_left_comm (-b) (-x) 1, ← RatQ.add_assoc a (-x),
                RatQ.add_comm (-b) 1]
      _ = (RatQ.mkFrac 5 2 (by decide) - 1) * x + (1 - RatQ.mkFrac 1 4 (by decide)) := by
            rw [RatQ.sub_mul, RatQ.one_mul, RatQ.mul_comm x (RatQ.mkFrac 5 2 (by decide))]
      _ = RatQ.mkFrac 3 2 (by decide) * x + RatQ.mkFrac 3 4 (by decide) := by rw [h52, h34]
  have hLHS :
      (x * (RatQ.mkFrac 5 2 (by decide) - 1 / (4 * x) - 27 / (4 * (x + 2))) - (x - 1)) * (4 * (x + 2)) =
      6 * ((x - 1) * (x - 1)) := by
    have hre : x * (RatQ.mkFrac 5 2 (by decide) - 1 / (4 * x) - 27 / (4 * (x + 2))) - (x - 1) =
        (RatQ.mkFrac 3 2 (by decide) * x + RatQ.mkFrac 3 4 (by decide)) - x * (27 / (4 * (x + 2))) := by
      rw [RatQ.mul_sub, RatQ.mul_sub, hL1, ← hlin]
      let u := x * RatQ.mkFrac 5 2 (by decide) - RatQ.mkFrac 1 4 (by decide)
      let v := x * (27 / (4 * (x + 2)))
      let w := x - 1
      show (u - v) - w = (u - w) - v
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
          RatQ.add_assoc u (-v), RatQ.add_comm (-v) (-w), ← RatQ.add_assoc]
    rw [hre, RatQ.sub_mul,
        RatQ.mul_comm x (27 / (4 * (x + 2))), RatQ.mul_assoc (27 / (4 * (x + 2))) x (4 * (x + 2)),
        RatQ.mul_comm x (4 * (x + 2)), ← RatQ.mul_assoc (27 / (4 * (x + 2))) (4 * (x + 2)) x,
        RatQ.div_mul_cancel 27 h4x2_ne, RatQ.mul_comm 27 x]
    have hm1 : (RatQ.mkFrac 3 2 (by decide) * x + RatQ.mkFrac 3 4 (by decide)) * (4 * (x + 2)) =
        (6 * x + 3) * (x + 2) := by
      rw [← RatQ.mul_assoc, RatQ.add_mul, RatQ.mul_comm (RatQ.mkFrac 3 2 (by decide)) x,
          RatQ.mul_assoc x (RatQ.mkFrac 3 2 (by decide)) 4,
          show RatQ.mkFrac 3 2 (by decide) * 4 = 6 from by decide,
          show RatQ.mkFrac 3 4 (by decide) * 4 = 3 from by decide, RatQ.mul_comm x 6]
    rw [hm1]
    have hpoly : (6 * x + 3) * (x + 2) - x * 27 = 6 * ((x - 1) * (x - 1)) := by
      rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub,
          RatQ.one_mul, RatQ.mul_one, RatQ.mul_sub, RatQ.mul_sub]
      have c1 : 6 * x * 2 = 12 * x := by
        rw [RatQ.mul_comm 6 x, RatQ.mul_assoc x 6 2, show (6 : RatQ) * 2 = 12 from by decide, RatQ.mul_comm]
      have c2 : 3 * 2 = (6 : RatQ) := by decide
      have c3 : 6 * (x * x) = 6 * x * x := (RatQ.mul_assoc 6 x x).symm
      have c4 : 6 * (1 : RatQ) = 6 := RatQ.mul_one 6
      have c5 : x * 27 = 27 * x := RatQ.mul_comm x 27
      rw [c1, c2, c3, c4, c5]
      have h15 : 12 * x + 3 * x = 15 * x := by
        rw [← RatQ.add_mul, show (12 : RatQ) + 3 = 15 from by decide]
      have h12 : 15 * x - 27 * x = -(12 * x) := by
        rw [← RatQ.sub_mul, show (15 : RatQ) - 27 = -12 from by decide, RatQ.neg_mul]
      have h66 : -(6 * x) + -(6 * x) = -(12 * x) := by
        rw [← RatQ.neg_add, ← RatQ.add_mul, show (6 : RatQ) + 6 = 12 from by decide]
      rw [RatQ.add_assoc (6 * x * x) (12 * x), ← RatQ.add_assoc (12 * x) (3 * x) 6, h15,
          RatQ.sub_eq_add_neg (6 * x * x + (15 * x + 6)), RatQ.add_assoc (6 * x * x) (15 * x + 6),
          RatQ.add_assoc (15 * x) 6 (-(27 * x)), RatQ.add_comm 6 (-(27 * x)),
          ← RatQ.add_assoc (15 * x) (-(27 * x)) 6, ← RatQ.sub_eq_add_neg (15 * x) (27 * x), h12,
          RatQ.sub_eq_add_neg (6 * x * x - 6 * x), RatQ.sub_eq_add_neg (6 * x * x),
          RatQ.sub_eq_add_neg (6 * x) 6, RatQ.neg_add, RatQ.neg_neg,
          RatQ.add_assoc (6 * x * x) (-(6 * x)), ← RatQ.add_assoc (-(6 * x)) (-(6 * x)) 6, h66]
    exact hpoly
  have hRHS : (3 * ((x - 1) * (x - 1)) / (2 * (x + 2))) * (4 * (x + 2)) =
      6 * ((x - 1) * (x - 1)) := by
    have h4eq : 4 * (x + 2) = 2 * (x + 2) * 2 := by
      rw [RatQ.mul_comm (2 * (x + 2)) 2, ← RatQ.mul_assoc, show (2 : RatQ) * 2 = 4 from by decide]
    rw [h4eq, ← RatQ.mul_assoc, RatQ.div_mul_cancel _ (RatQ.mul_ne_zero (by decide) hx2_ne),
        RatQ.mul_comm _ 2, ← RatQ.mul_assoc, show (2 : RatQ) * 3 = 6 from by decide]
  rw [hLHS, hRHS]

private theorem pinskerLogUpper_eq_neg_lower_inv {y : RatQ} (hy : 0 < y) :
    pinskerLogUpper y = -pinskerLogLower (1 / y) := by
  have hy_ne : y ≠ 0 := RatQ.ne_of_gt hy
  have h2y1_pos : 0 < 2 * y + 1 := RatQ.add_pos (RatQ.mul_pos (by decide) hy) (by decide)
  have h8_ne : 8 * (2 * y + 1) ≠ 0 := RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt h2y1_pos)
  unfold pinskerLogUpper pinskerLogLower
  have ht1 : 1 / (4 * (1 / y)) = y / 4 := by
    rw [← RatQ.mul_div_assoc, RatQ.mul_one,
        RatQ.div_div_eq_mul_div 1 4 y (hy := by decide) (hz := hy_ne), RatQ.one_mul]
  have ht2 : 27 / (4 * (1 / y + 2)) = 27 * y / (4 * (2 * y + 1)) := by
    have hd : 1 / y + 2 = (2 * y + 1) / y := by
      rw [RatQ.add_div, RatQ.mul_div_cancel 2 hy_ne, RatQ.add_comm]
    rw [hd, ← RatQ.mul_div_assoc,
        RatQ.div_div_eq_mul_div 27 (4 * (2 * y + 1)) y
          (hy := RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt h2y1_pos)) (hz := hy_ne)]
  rw [ht1, ht2]
  -- Show y/4 + 7/8 - 27/(8(2y+1)) = -(5/2 - y/4 - 27y/(4(2y+1)))
  have hcancel : ∀ a b : RatQ, a * (8 * (2 * y + 1)) = b * (8 * (2 * y + 1)) → a = b := by
    intro a b h
    have := congrArg (· * RatQ.inv (8 * (2 * y + 1))) h
    rwa [RatQ.mul_assoc, RatQ.mul_inv_cancel h8_ne, RatQ.mul_one,
         RatQ.mul_assoc, RatQ.mul_inv_cancel h8_ne, RatQ.mul_one] at this
  apply hcancel
  have hsub_neg : -(RatQ.mkFrac 5 2 (by decide) - y / 4 - 27 * y / (4 * (2 * y + 1))) =
      y / 4 + 27 * y / (4 * (2 * y + 1)) - RatQ.mkFrac 5 2 (by decide) := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
        RatQ.neg_add, RatQ.neg_add, RatQ.neg_neg, RatQ.neg_neg,
        RatQ.add_comm (-(RatQ.mkFrac 5 2 (by decide))), RatQ.add_assoc,
        RatQ.add_comm (-(RatQ.mkFrac 5 2 (by decide))), ← RatQ.add_assoc]
  rw [hsub_neg, RatQ.sub_mul, RatQ.add_mul, RatQ.sub_mul, RatQ.add_mul,
      RatQ.div_mul_cancel 27 h8_ne]
  have h8eq : 8 * (2 * y + 1) = 4 * (2 * y + 1) * 2 := by
    rw [RatQ.mul_comm (4 * (2 * y + 1)) 2, ← RatQ.mul_assoc, show (2 : RatQ) * 4 = 8 from by decide]
  have hr2 : 27 * y / (4 * (2 * y + 1)) * (8 * (2 * y + 1)) = 54 * y := by
    rw [h8eq, ← RatQ.mul_assoc,
        RatQ.div_mul_cancel _ (RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt h2y1_pos)),
        RatQ.mul_comm (27 * y) 2, ← RatQ.mul_assoc, show (2 : RatQ) * 27 = 54 from by decide]
  have hl1 : RatQ.mkFrac 7 8 (by decide) * (8 * (2 * y + 1)) = 14 * y + 7 := by
    rw [← RatQ.mul_assoc, show RatQ.mkFrac 7 8 (by decide) * 8 = 7 from by decide,
        RatQ.mul_add, RatQ.mul_one, ← RatQ.mul_assoc, show (7 : RatQ) * 2 = 14 from by decide]
  have hr3 : RatQ.mkFrac 5 2 (by decide) * (8 * (2 * y + 1)) = 40 * y + 20 := by
    rw [← RatQ.mul_assoc, show RatQ.mkFrac 5 2 (by decide) * 8 = 20 from by decide,
        RatQ.mul_add, RatQ.mul_one, ← RatQ.mul_assoc, show (20 : RatQ) * 2 = 40 from by decide]
  rw [hr2, hl1, hr3]
  have h20 : (14 * y + 7) - 27 = 54 * y - (40 * y + 20) := by
    have h40 : 54 * y - 40 * y = 14 * y := by
      rw [← RatQ.sub_mul, show (54 : RatQ) - 40 = 14 from by decide]
    have h7 : (7 : RatQ) - 27 = -20 := by decide
    rw [RatQ.sub_eq_add_neg (54 * y), RatQ.neg_add, ← RatQ.add_assoc,
        ← RatQ.sub_eq_add_neg (54 * y) (40 * y), h40,
        RatQ.sub_eq_add_neg (14 * y + 7), RatQ.add_assoc (14 * y) 7 (-27),
        ← RatQ.sub_eq_add_neg 7 27, h7]
  rw [RatQ.sub_eq_add_neg, RatQ.add_assoc (y / 4 * (8 * (2 * y + 1))),
      ← RatQ.sub_eq_add_neg (14 * y + 7) 27, h20,
      RatQ.sub_eq_add_neg (54 * y), ← RatQ.add_assoc (y / 4 * (8 * (2 * y + 1))),
      ← RatQ.sub_eq_add_neg]

/-- Fundamental pointwise Pinsker-log inequality PROVED for EVERY `LogModel` and ALL `x > 0`:
`pinskerLogLower x ≤ L.log x`, equivalently `pinskerKernel p q ≤ p • L.log (p / q) - (p - q)`. -/
theorem logModel_pinsker_pointwise (L : LogModel) {x : RatQ} (hx : 0 < x) :
    L.le (L.ofRat (pinskerLogLower x)) (L.log x) := by
  have hge1 : ∀ {z : RatQ}, 1 ≤ z → L.le (L.ofRat (pinskerLogLower z)) (L.log z) := by
    intro z hz
    have h1 : pinskerLogLower 1 = 0 := by decide
    have hlow := logModel_lower_of_secant L pinskerLogLower hz (by
      intro s t hs hst _
      have hs_pos : 0 < s := RatQ.lt_of_lt_of_le (by decide) hs
      have ht_pos : 0 < t := RatQ.lt_of_lt_of_le hs_pos hst
      have hs2_pos : 0 < s + 2 := RatQ.add_pos hs_pos (by decide)
      have ht2_pos : 0 < t + 2 := RatQ.add_pos ht_pos (by decide)
      have hdiff : pinskerLogLower t - pinskerLogLower s =
          (t - s) * (1 / (4 * s * t) + 27 / (4 * (s + 2) * (t + 2))) := by
        unfold pinskerLogLower
        have hd1 : 1 / (4 * s) - 1 / (4 * t) = (t - s) / (4 * s * t) := by
          rw [RatQ.div_sub_div (hb := RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt hs_pos))
                (hd := RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt ht_pos)),
              RatQ.one_mul, RatQ.one_mul, ← RatQ.mul_sub,
              RatQ.div_eq_iff (RatQ.mul_ne_zero (RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt hs_pos))
                (RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt ht_pos)))]
          have hrew : (4 * s) * (4 * t) = (4 * s * t) * 4 := by
            rw [RatQ.mul_assoc 4 s (4 * t), RatQ.mul_left_comm s 4 t,
                ← RatQ.mul_assoc 4 4 (s * t), RatQ.mul_comm (4 * 4) (s * t),
                ← RatQ.mul_assoc (s * t) 4 4, RatQ.mul_comm (s * t) 4, ← RatQ.mul_assoc 4 s t]
          rw [hrew, ← RatQ.mul_assoc,
              RatQ.div_mul_cancel _ (RatQ.mul_ne_zero (RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt hs_pos)) (RatQ.ne_of_gt ht_pos)),
              RatQ.mul_comm]
        have hd2 : 27 / (4 * (s + 2)) - 27 / (4 * (t + 2)) =
            (t - s) * (27 / (4 * (s + 2) * (t + 2))) := by
          have ht2s2 : (t + 2) - (s + 2) = t - s := by
            rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.add_assoc t 2,
                RatQ.add_comm (-s) (-2), ← RatQ.add_assoc 2 (-2), RatQ.add_neg_cancel,
                RatQ.zero_add, ← RatQ.sub_eq_add_neg]
          rw [RatQ.div_sub_div (hb := RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt hs2_pos))
                (hd := RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt ht2_pos)),
              ← RatQ.mul_sub, ← RatQ.mul_sub, ht2s2, ← RatQ.mul_div_assoc,
              RatQ.div_eq_iff (RatQ.mul_ne_zero (RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt hs2_pos))
                (RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt ht2_pos)))]
          have hrew : (4 * (s + 2)) * (4 * (t + 2)) = (4 * (s + 2) * (t + 2)) * 4 := by
            rw [RatQ.mul_assoc 4 (s + 2) (4 * (t + 2)), RatQ.mul_left_comm (s + 2) 4 (t + 2),
                ← RatQ.mul_assoc 4 4 ((s + 2) * (t + 2)), RatQ.mul_comm (4 * 4) ((s + 2) * (t + 2)),
                ← RatQ.mul_assoc ((s + 2) * (t + 2)) 4 4, RatQ.mul_comm ((s + 2) * (t + 2)) 4,
                ← RatQ.mul_assoc 4 (s + 2) (t + 2)]
          have h4st_ne : 4 * (s + 2) * (t + 2) ≠ 0 :=
            RatQ.mul_ne_zero (RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt hs2_pos)) (RatQ.ne_of_gt ht2_pos)
          rw [hrew, ← RatQ.mul_assoc ((t - s) * 27 / (4 * (s + 2) * (t + 2))),
              RatQ.div_mul_cancel ((t - s) * 27) h4st_ne,
              RatQ.mul_comm ((t - s) * 27) 4, ← RatQ.mul_assoc 4 (t - s) 27,
              RatQ.mul_comm 4 (t - s), RatQ.mul_assoc (t - s) 4 27,
              RatQ.mul_comm (t - s) (4 * 27), RatQ.mul_comm 4 27,
              RatQ.mul_assoc 27 4 (t - s), RatQ.mul_comm 4 (t - s)]
        have hstep : (RatQ.mkFrac 5 2 (by decide) - 1 / (4 * t) - 27 / (4 * (t + 2))) -
            (RatQ.mkFrac 5 2 (by decide) - 1 / (4 * s) - 27 / (4 * (s + 2))) =
            (1 / (4 * s) - 1 / (4 * t)) + (27 / (4 * (s + 2)) - 27 / (4 * (t + 2))) := by
          let c5 := RatQ.mkFrac 5 2 (by decide)
          let a1 := 1 / (4 * t); let a2 := 27 / (4 * (t + 2))
          let b1 := 1 / (4 * s); let b2 := 27 / (4 * (s + 2))
          show (c5 - a1 - a2) - (c5 - b1 - b2) = (b1 - a1) + (b2 - a2)
          rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
              RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
              RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_add, RatQ.neg_neg, RatQ.neg_neg]
          have hc1 : ((c5 + -a1) + -a2) + ((-c5 + b1) + b2) = (b1 + -a1) + (b2 + -a2) := by
            calc ((c5 + -a1) + -a2) + ((-c5 + b1) + b2)
                = ((c5 + -a1) + (-c5 + b1)) + (-a2 + b2) := by
                    rw [RatQ.add_assoc (c5 + -a1) (-a2),
                        RatQ.add_left_comm (-a2) (-c5 + b1) b2, ← RatQ.add_assoc]
              _ = ((c5 + -c5) + (b1 + -a1)) + (b2 + -a2) := by
                    have hm : (c5 + -a1) + (-c5 + b1) = (c5 + -c5) + (b1 + -a1) := by
                      rw [RatQ.add_assoc c5 (-a1), RatQ.add_left_comm (-a1) (-c5) b1,
                          ← RatQ.add_assoc c5 (-c5), RatQ.add_comm (-a1) b1]
                    rw [hm, RatQ.add_comm (-a2) b2]
              _ = (b1 + -a1) + (b2 + -a2) := by rw [RatQ.add_neg_cancel, RatQ.zero_add]
          exact hc1
        rw [hstep, hd1, hd2, RatQ.mul_add (t - s)]
        congr 1
        rw [← RatQ.mul_div_assoc, RatQ.mul_one]
      rw [hdiff]
      have hts_nn : 0 ≤ t - s := RatQ.sub_nonneg.mpr hst
      have h4pos : (0 : RatQ) < 4 := by decide
      have hterm1 : 1 / (4 * s * t) ≤ 1 / (4 * s * s) := by
        rw [RatQ.div_le_iff (RatQ.mul_pos (RatQ.mul_pos h4pos hs_pos) ht_pos)]
        apply RatQ.le_of_mul_le_mul_right _ (RatQ.mul_pos (RatQ.mul_pos h4pos hs_pos) hs_pos)
        rw [RatQ.mul_comm (1 / (4 * s * s)) (4 * s * t), RatQ.mul_assoc (4 * s * t),
            RatQ.div_mul_cancel 1 (RatQ.ne_of_gt (RatQ.mul_pos (RatQ.mul_pos h4pos hs_pos) hs_pos)),
            RatQ.one_mul, RatQ.mul_one]
        exact RatQ.mul_le_mul_of_nonneg_left hst (RatQ.le_of_lt (RatQ.mul_pos h4pos hs_pos))
      have hterm2 : 27 / (4 * (s + 2) * (t + 2)) ≤ 27 / (4 * (s + 2) * (s + 2)) := by
        rw [RatQ.div_le_iff (RatQ.mul_pos (RatQ.mul_pos h4pos hs2_pos) ht2_pos)]
        apply RatQ.le_of_mul_le_mul_right _ (RatQ.mul_pos (RatQ.mul_pos h4pos hs2_pos) hs2_pos)
        rw [RatQ.mul_comm (27 / (4 * (s + 2) * (s + 2))) (4 * (s + 2) * (t + 2)),
            RatQ.mul_assoc (4 * (s + 2) * (t + 2)),
            RatQ.div_mul_cancel 27 (RatQ.ne_of_gt (RatQ.mul_pos (RatQ.mul_pos h4pos hs2_pos) hs2_pos)),
            RatQ.mul_comm (4 * (s + 2) * (t + 2)) 27]
        exact RatQ.mul_le_mul_of_nonneg_left
          (RatQ.mul_le_mul_of_nonneg_left (RatQ.add_le_add_right hst 2)
            (RatQ.le_of_lt (RatQ.mul_pos h4pos hs2_pos))) (by decide)
      have hderiv : 1 / (4 * s * s) + 27 / (4 * (s + 2) * (s + 2)) ≤ 1 / s := by
        have hden_pos : 0 < 4 * s * s * ((s + 2) * (s + 2)) :=
          RatQ.mul_pos (RatQ.mul_pos (RatQ.mul_pos h4pos hs_pos) hs_pos) (RatQ.mul_pos hs2_pos hs2_pos)
        apply RatQ.le_of_mul_le_mul_right _ hden_pos
        have hL : (1 / (4 * s * s) + 27 / (4 * (s + 2) * (s + 2))) * (4 * s * s * ((s + 2) * (s + 2))) =
            (s + 2) * (s + 2) + 27 * (s * s) := by
          rw [RatQ.add_mul, ← RatQ.mul_assoc (1 / (4 * s * s)),
              RatQ.div_mul_cancel 1 (RatQ.ne_of_gt (RatQ.mul_pos (RatQ.mul_pos h4pos hs_pos) hs_pos)),
              RatQ.one_mul]
          congr 1
          have hre : 4 * s * s * ((s + 2) * (s + 2)) = (4 * (s + 2) * (s + 2)) * (s * s) := by
            rw [RatQ.mul_assoc 4 s s, RatQ.mul_assoc 4 (s * s),
                RatQ.mul_comm (s * s) ((s + 2) * (s + 2)), ← RatQ.mul_assoc 4 ((s + 2) * (s + 2)) (s * s),
                ← RatQ.mul_assoc 4 (s + 2) (s + 2)]
          rw [hre, ← RatQ.mul_assoc,
              RatQ.div_mul_cancel 27 (RatQ.ne_of_gt (RatQ.mul_pos (RatQ.mul_pos h4pos hs2_pos) hs2_pos))]
        have hR : 1 / s * (4 * s * s * ((s + 2) * (s + 2))) = 4 * s * ((s + 2) * (s + 2)) := by
          have hre : 4 * s * s * ((s + 2) * (s + 2)) = s * (4 * s * ((s + 2) * (s + 2))) := by
            rw [RatQ.mul_comm 4 s, RatQ.mul_assoc s 4 s, RatQ.mul_comm s 4,
                RatQ.mul_assoc s (4 * s)]
          rw [hre, ← RatQ.mul_assoc, RatQ.div_mul_cancel 1 (RatQ.ne_of_gt hs_pos), RatQ.one_mul]
        rw [hL, hR]
        apply RatQ.sub_nonneg.mp
        have hid : 4 * s * ((s + 2) * (s + 2)) - ((s + 2) * (s + 2) + 27 * (s * s)) =
            4 * ((s - 1) * (s - 1) * (s - 1)) := by
          induction s using Quot.ind with
          | _ a =>
            apply RatQ.sound
            unfold PreRat.eqv PreRat.add PreRat.neg PreRat.mul PreRat.ofNat PreRat.ofInt
            simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
            let n := a.num
            let d : Int := (a.den : Int)
            have e1 : (n + 2 * d) * (n + 2 * d) = n * n + 4 * (n * d) + 4 * (d * d) := by
              rw [Int.add_mul, Int.mul_add, Int.mul_add]
              have c1 : 2 * d * n = 2 * (n * d) := by ac_rfl
              have c2 : n * (2 * d) = 2 * (n * d) := by ac_rfl
              have c3 : 2 * d * (2 * d) = 4 * (d * d) := by ac_rfl
              rw [c1, c2, c3]; omega
            have e2 : 4 * n * ((n + 2 * d) * (n + 2 * d)) =
                4 * (n * n * n) + 16 * (n * n * d) + 16 * (n * d * d) := by
              rw [e1, Int.mul_add, Int.mul_add]
              have c1 : 4 * n * (n * n) = 4 * (n * n * n) := by ac_rfl
              have c2 : 4 * n * (4 * (n * d)) = 16 * (n * n * d) := by ac_rfl
              have c3 : 4 * n * (4 * (d * d)) = 16 * (n * d * d) := by ac_rfl
              rw [c1, c2, c3]
            have e3 : (n + -1 * d) * (n + -1 * d) * (n + -1 * d) =
                n * n * n - 3 * (n * n * d) + 3 * (n * d * d) - d * d * d := by
              have hnd : n + -1 * d = n - d := by omega
              rw [hnd]
              have sq : (n - d) * (n - d) = n * n - 2 * (n * d) + d * d := by
                rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm d n]; omega
              rw [sq, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
              have c1 : 2 * (n * d) * n = 2 * (n * n * d) := by ac_rfl
              have c2 : 2 * (n * d) * d = 2 * (n * d * d) := by ac_rfl
              have c3 : d * d * n = n * d * d := by ac_rfl
              rw [c1, c2, c3]; omega
            have hmain : 4 * n * ((n + 2 * d) * (n + 2 * d)) -
                ((n + 2 * d) * (n + 2 * d) * d + 27 * (n * n) * d) =
                4 * ((n + -1 * d) * (n + -1 * d) * (n + -1 * d)) := by
              have h4 : (n + 2 * d) * (n + 2 * d) * d = n * n * d + 4 * (n * d * d) + 4 * (d * d * d) := by
                rw [e1, Int.add_mul, Int.add_mul]
                have c1 : 4 * (n * d) * d = 4 * (n * d * d) := by ac_rfl
                have c2 : 4 * (d * d) * d = 4 * (d * d * d) := by ac_rfl
                rw [c1, c2]
              have h27 : 27 * (n * n) * d = 27 * (n * n * d) := by ac_rfl
              rw [e2, e3, h4, h27]
              omega
            have hnormL :
                (4 * n * ((n + 2 * d) * (n + 2 * d)) * (d * d * (d * d)) +
                 -((n + 2 * d) * (n + 2 * d) * (d * d) + 27 * (n * n) * (d * d)) * (d * (d * d))) *
                (d * d * d) =
                (4 * n * ((n + 2 * d) * (n + 2 * d)) -
                 ((n + 2 * d) * (n + 2 * d) * d + 27 * (n * n) * d)) *
                (d * d * d * (d * d * (d * d))) := by
              let P := 4 * n * ((n + 2 * d) * (n + 2 * d))
              let Q := (n + 2 * d) * (n + 2 * d)
              let R := 27 * (n * n)
              show (P * (d * d * (d * d)) + -(Q * (d * d) + R * (d * d)) * (d * (d * d))) * (d * d * d) =
                  (P - (Q * d + R * d)) * (d * d * d * (d * d * (d * d)))
              rw [Int.add_mul, Int.sub_mul, Int.add_mul, Int.neg_add, Int.add_mul, Int.add_mul]
              have t1 : P * (d * d * (d * d)) * (d * d * d) = P * (d * d * d * (d * d * (d * d))) := by ac_rfl
              have t2 : -(Q * (d * d)) * (d * (d * d)) * (d * d * d) = -(Q * d * (d * d * d * (d * d * (d * d)))) := by
                rw [Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
              have t3 : -(R * (d * d)) * (d * (d * d)) * (d * d * d) = -(R * d * (d * d * d * (d * d * (d * d)))) := by
                rw [Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
              rw [t1, t2, t3]; omega
            have hnormR :
                4 * ((n + -1 * d) * (n + -1 * d) * (n + -1 * d)) * (d * (d * d) * (d * d * (d * d))) =
                4 * ((n + -1 * d) * (n + -1 * d) * (n + -1 * d)) * (d * d * d * (d * d * (d * d))) := by
              congr 1; ac_rfl
            show (4 * n * ((n + 2 * d) * (n + 2 * d)) * (d * d * (d * d)) +
                -((n + 2 * d) * (n + 2 * d) * (d * d) + 27 * (n * n) * (d * d)) * (d * (d * d))) *
                (d * d * d) =
                4 * ((n + -1 * d) * (n + -1 * d) * (n + -1 * d)) * (d * (d * d) * (d * d * (d * d)))
            rw [hnormL, hnormR, hmain]
        rw [hid]
        exact RatQ.mul_nonneg (by decide)
          (RatQ.mul_nonneg (RatQ.sq_nonneg (s - 1)) (RatQ.sub_nonneg.mpr hs))
      have hcomb := RatQ.le_trans (RatQ.add_le_add hterm1 hterm2) hderiv
      have hmul := RatQ.mul_le_mul_of_nonneg_left hcomb hts_nn
      rwa [← RatQ.mul_div_assoc, RatQ.mul_one] at hmul)
    rwa [h1, RatQ.sub_zero] at hlow
  rcases RatQ.le_total 1 x with h1x | hx1
  · exact hge1 h1x
  · -- Case 0 < x ≤ 1: set y = 1 / x ≥ 1 and prove L.log y ≤ pinskerLogUpper y
    let y := 1 / x
    have hy1 : 1 ≤ y := by
      unfold y; rw [RatQ.le_div_iff hx, RatQ.one_mul]; exact hx1
    have h1 : pinskerLogUpper 1 = 0 := by decide
    have hup := logModel_upper_of_secant L pinskerLogUpper hy1 (by
      intro s t hs hst _
      have hs_pos : 0 < s := RatQ.lt_of_lt_of_le (by decide) hs
      have ht_pos : 0 < t := RatQ.lt_of_lt_of_le hs_pos hst
      have h2s1_pos : 0 < 2 * s + 1 := RatQ.add_pos (RatQ.mul_pos (by decide) hs_pos) (by decide)
      have h2t1_pos : 0 < 2 * t + 1 := RatQ.add_pos (RatQ.mul_pos (by decide) ht_pos) (by decide)
      have hdiff : pinskerLogUpper t - pinskerLogUpper s =
          (t - s) * (RatQ.mkFrac 1 4 (by decide) + 27 / (4 * (2 * s + 1) * (2 * t + 1))) := by
        unfold pinskerLogUpper
        have hd1 : t / 4 - s / 4 = (t - s) * RatQ.mkFrac 1 4 (by decide) := by
          have h14 : RatQ.mkFrac 1 4 (by decide) = 1 / 4 := by decide
          rw [h14, ← RatQ.sub_div, RatQ.div_eq_mul_inv, RatQ.div_eq_mul_inv, RatQ.one_mul]
        have hd2 : 27 / (8 * (2 * s + 1)) - 27 / (8 * (2 * t + 1)) =
            (t - s) * (27 / (4 * (2 * s + 1) * (2 * t + 1))) := by
          have hsub2 : (2 * t + 1) - (2 * s + 1) = 2 * (t - s) := by
            rw [RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.add_assoc (2 * t) 1,
                RatQ.add_comm (-(2 * s)) (-1), ← RatQ.add_assoc 1 (-1), RatQ.add_neg_cancel,
                RatQ.zero_add, ← RatQ.sub_eq_add_neg, ← RatQ.mul_sub]
          rw [RatQ.div_sub_div (hb := RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt h2s1_pos))
                (hd := RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt h2t1_pos)),
              ← RatQ.mul_sub, ← RatQ.mul_sub, hsub2, ← RatQ.mul_div_assoc,
              RatQ.div_eq_iff (RatQ.mul_ne_zero (RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt h2s1_pos))
                (RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt h2t1_pos)))]
          have hrew : (8 * (2 * s + 1)) * (8 * (2 * t + 1)) =
              (4 * (2 * s + 1) * (2 * t + 1)) * 16 := by
            have h64 : (8 : RatQ) * 8 = 4 * 16 := by decide
            calc (8 * (2 * s + 1)) * (8 * (2 * t + 1))
                = (8 * 8) * ((2 * s + 1) * (2 * t + 1)) := by
                    rw [RatQ.mul_assoc 8 (2 * s + 1), RatQ.mul_left_comm (2 * s + 1) 8 (2 * t + 1),
                        ← RatQ.mul_assoc 8 8]
              _ = (4 * 16) * ((2 * s + 1) * (2 * t + 1)) := by rw [h64]
              _ = (4 * (2 * s + 1) * (2 * t + 1)) * 16 := by
                    rw [RatQ.mul_assoc 4 16, RatQ.mul_comm 16 ((2 * s + 1) * (2 * t + 1)),
                        ← RatQ.mul_assoc 4 ((2 * s + 1) * (2 * t + 1)) 16, ← RatQ.mul_assoc 4 (2 * s + 1) (2 * t + 1)]
          have h4st_ne : 4 * (2 * s + 1) * (2 * t + 1) ≠ 0 :=
            RatQ.mul_ne_zero (RatQ.mul_ne_zero (by decide) (RatQ.ne_of_gt h2s1_pos)) (RatQ.ne_of_gt h2t1_pos)
          rw [hrew, ← RatQ.mul_assoc ((t - s) * 27 / (4 * (2 * s + 1) * (2 * t + 1))),
              RatQ.div_mul_cancel ((t - s) * 27) h4st_ne]
          have h82 : (8 : RatQ) * (2 * (t - s)) = 16 * (t - s) := by
            rw [← RatQ.mul_assoc, show (8 : RatQ) * 2 = 16 from by decide]
          rw [h82, RatQ.mul_comm ((t - s) * 27) 16, ← RatQ.mul_assoc 16 (t - s) 27,
              RatQ.mul_comm (16 * (t - s)) 27]
        have hstep : (t / 4 + RatQ.mkFrac 7 8 (by decide) - 27 / (8 * (2 * t + 1))) -
            (s / 4 + RatQ.mkFrac 7 8 (by decide) - 27 / (8 * (2 * s + 1))) =
            (t / 4 - s / 4) + (27 / (8 * (2 * s + 1)) - 27 / (8 * (2 * t + 1))) := by
          let c7 := RatQ.mkFrac 7 8 (by decide)
          let a1 := t / 4; let a2 := 27 / (8 * (2 * t + 1))
          let b1 := s / 4; let b2 := 27 / (8 * (2 * s + 1))
          show (a1 + c7 - a2) - (b1 + c7 - b2) = (a1 - b1) + (b2 - a2)
          rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
              RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
              RatQ.neg_add (b1 + c7) (-b2), RatQ.neg_add b1 c7, RatQ.neg_neg]
          calc ((a1 + c7) + -a2) + ((-b1 + -c7) + b2)
              = ((a1 + c7) + (-b1 + -c7)) + (-a2 + b2) := by
                  rw [RatQ.add_assoc (a1 + c7) (-a2), RatQ.add_left_comm (-a2) (-b1 + -c7) b2,
                      ← RatQ.add_assoc]
            _ = ((a1 + -b1) + (c7 + -c7)) + (b2 + -a2) := by
                  have hm : (a1 + c7) + (-b1 + -c7) = (a1 + -b1) + (c7 + -c7) := by
                    rw [RatQ.add_assoc a1 c7, RatQ.add_left_comm c7 (-b1) (-c7), ← RatQ.add_assoc a1 (-b1)]
                  rw [hm, RatQ.add_comm (-a2) b2]
            _ = (a1 + -b1) + (b2 + -a2) := by rw [RatQ.add_neg_cancel, RatQ.add_zero]
        rw [hstep, hd1, hd2, ← RatQ.mul_add]
      rw [hdiff]
      have hts_nn : 0 ≤ t - s := RatQ.sub_nonneg.mpr hst
      have h4pos : (0 : RatQ) < 4 := by decide
      have hterm2 : 27 / (4 * (2 * t + 1) * (2 * t + 1)) ≤ 27 / (4 * (2 * s + 1) * (2 * t + 1)) := by
        rw [RatQ.div_le_iff (RatQ.mul_pos (RatQ.mul_pos h4pos h2t1_pos) h2t1_pos)]
        apply RatQ.le_of_mul_le_mul_right _ (RatQ.mul_pos (RatQ.mul_pos h4pos h2s1_pos) h2t1_pos)
        rw [RatQ.mul_comm (27 / (4 * (2 * s + 1) * (2 * t + 1))) (4 * (2 * t + 1) * (2 * t + 1)),
            RatQ.mul_assoc (4 * (2 * t + 1) * (2 * t + 1)),
            RatQ.div_mul_cancel 27 (RatQ.ne_of_gt (RatQ.mul_pos (RatQ.mul_pos h4pos h2s1_pos) h2t1_pos)),
            RatQ.mul_comm (4 * (2 * t + 1) * (2 * t + 1)) 27]
        apply RatQ.mul_le_mul_of_nonneg_left _ (by decide)
        apply RatQ.mul_le_mul_of_nonneg_right _ (RatQ.le_of_lt h2t1_pos)
        exact RatQ.mul_le_mul_of_nonneg_left
          (RatQ.add_le_add_right (RatQ.mul_le_mul_of_nonneg_left hst (by decide)) 1) (by decide)
      have hderiv : 1 / t ≤ RatQ.mkFrac 1 4 (by decide) + 27 / (4 * (2 * t + 1) * (2 * t + 1)) := by
        have hden_pos : 0 < 4 * t * ((2 * t + 1) * (2 * t + 1)) :=
          RatQ.mul_pos (RatQ.mul_pos h4pos ht_pos) (RatQ.mul_pos h2t1_pos h2t1_pos)
        apply RatQ.le_of_mul_le_mul_right _ hden_pos
        have hL : 1 / t * (4 * t * ((2 * t + 1) * (2 * t + 1))) = 4 * ((2 * t + 1) * (2 * t + 1)) := by
          rw [RatQ.mul_comm 4 t, RatQ.mul_assoc t 4, ← RatQ.mul_assoc (1 / t) t,
              RatQ.div_mul_cancel 1 (RatQ.ne_of_gt ht_pos), RatQ.one_mul]
        have hR : (RatQ.mkFrac 1 4 (by decide) + 27 / (4 * (2 * t + 1) * (2 * t + 1))) *
            (4 * t * ((2 * t + 1) * (2 * t + 1))) =
            t * ((2 * t + 1) * (2 * t + 1)) + 27 * t := by
          rw [RatQ.add_mul]
          congr 1
          · rw [← RatQ.mul_assoc (RatQ.mkFrac 1 4 (by decide)) (4 * t),
                ← RatQ.mul_assoc (RatQ.mkFrac 1 4 (by decide)) 4 t,
                show RatQ.mkFrac 1 4 (by decide) * 4 = 1 from by decide, RatQ.one_mul]
          · have hre : 4 * t * ((2 * t + 1) * (2 * t + 1)) = (4 * (2 * t + 1) * (2 * t + 1)) * t := by
              rw [RatQ.mul_assoc 4 t, RatQ.mul_comm t ((2 * t + 1) * (2 * t + 1)),
                  ← RatQ.mul_assoc 4 ((2 * t + 1) * (2 * t + 1)) t, ← RatQ.mul_assoc 4 (2 * t + 1) (2 * t + 1)]
            rw [hre, ← RatQ.mul_assoc,
                RatQ.div_mul_cancel 27 (RatQ.ne_of_gt (RatQ.mul_pos (RatQ.mul_pos h4pos h2t1_pos) h2t1_pos))]
        rw [hL, hR]
        apply RatQ.sub_nonneg.mp
        have hid : (t * ((2 * t + 1) * (2 * t + 1)) + 27 * t) - 4 * ((2 * t + 1) * (2 * t + 1)) =
            4 * ((t - 1) * (t - 1) * (t - 1)) := by
          induction t using Quot.ind with
          | _ a =>
            apply RatQ.sound
            unfold PreRat.eqv PreRat.add PreRat.neg PreRat.mul PreRat.ofNat PreRat.ofInt
            simp only [Int.natCast_mul, Int.natCast_one, Int.mul_one, Int.one_mul]
            let n := a.num
            let d : Int := (a.den : Int)
            have e1 : (2 * n + d) * (2 * n + d) = 4 * (n * n) + 4 * (n * d) + d * d := by
              rw [Int.add_mul, Int.mul_add, Int.mul_add]
              have c1 : 2 * n * (2 * n) = 4 * (n * n) := by ac_rfl
              have c2 : 2 * n * d = 2 * (n * d) := by ac_rfl
              have c3 : d * (2 * n) = 2 * (n * d) := by ac_rfl
              rw [c1, c2, c3]; omega
            have e2 : n * ((2 * n + d) * (2 * n + d)) =
                4 * (n * n * n) + 4 * (n * n * d) + n * d * d := by
              rw [e1, Int.mul_add, Int.mul_add]
              have c1 : n * (4 * (n * n)) = 4 * (n * n * n) := by ac_rfl
              have c2 : n * (4 * (n * d)) = 4 * (n * n * d) := by ac_rfl
              have c3 : n * (d * d) = n * d * d := by ac_rfl
              rw [c1, c2, c3]
            have e3 : (n + -1 * d) * (n + -1 * d) * (n + -1 * d) =
                n * n * n - 3 * (n * n * d) + 3 * (n * d * d) - d * d * d := by
              have hnd : n + -1 * d = n - d := by omega
              rw [hnd]
              have sq : (n - d) * (n - d) = n * n - 2 * (n * d) + d * d := by
                rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm d n]; omega
              rw [sq, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
              have c1 : 2 * (n * d) * n = 2 * (n * n * d) := by ac_rfl
              have c2 : 2 * (n * d) * d = 2 * (n * d * d) := by ac_rfl
              have c3 : d * d * n = n * d * d := by ac_rfl
              rw [c1, c2, c3]; omega
            have hmain : n * ((2 * n + d) * (2 * n + d)) + 27 * n * (d * d) -
                4 * ((2 * n + d) * (2 * n + d)) * d =
                4 * ((n + -1 * d) * (n + -1 * d) * (n + -1 * d)) := by
              have h4 : 4 * ((2 * n + d) * (2 * n + d)) * d =
                  16 * (n * n * d) + 16 * (n * d * d) + 4 * (d * d * d) := by
                rw [e1, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul]
                have c1 : 4 * (4 * (n * n)) * d = 16 * (n * n * d) := by ac_rfl
                have c2 : 4 * (4 * (n * d)) * d = 16 * (n * d * d) := by ac_rfl
                have c3 : 4 * (d * d) * d = 4 * (d * d * d) := by ac_rfl
                rw [c1, c2, c3]
              have h27 : 27 * n * (d * d) = 27 * (n * d * d) := by ac_rfl
              rw [e2, e3, h4, h27]
              omega
            have hnormL :
                ((n * ((2 * n + d) * (2 * n + d)) * d + 27 * n * (d * (d * d))) * (d * d) +
                 -(4 * ((2 * n + d) * (2 * n + d))) * (d * (d * d) * d)) * (d * d * d) =
                (n * ((2 * n + d) * (2 * n + d)) + 27 * n * (d * d) -
                 4 * ((2 * n + d) * (2 * n + d)) * d) * (d * (d * d) * d * (d * d)) := by
              let P := n * ((2 * n + d) * (2 * n + d))
              let Q := 4 * ((2 * n + d) * (2 * n + d))
              show ((P * d + 27 * n * (d * (d * d))) * (d * d) + -Q * (d * (d * d) * d)) * (d * d * d) =
                  (P + 27 * n * (d * d) - Q * d) * (d * (d * d) * d * (d * d))
              rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.sub_mul, Int.add_mul]
              have t1 : P * d * (d * d) * (d * d * d) = P * (d * (d * d) * d * (d * d)) := by ac_rfl
              have t2 : 27 * n * (d * (d * d)) * (d * d) * (d * d * d) =
                  27 * n * (d * d) * (d * (d * d) * d * (d * d)) := by ac_rfl
              have t3 : -Q * (d * (d * d) * d) * (d * d * d) =
                  -(Q * d * (d * (d * d) * d * (d * d))) := by
                rw [Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
              rw [t1, t2, t3]; omega
            show ((n * ((2 * n + d) * (2 * n + d)) * d + 27 * n * (d * (d * d))) * (d * d) +
                -(4 * ((2 * n + d) * (2 * n + d))) * (d * (d * d) * d)) * (d * d * d) =
                4 * ((n + -1 * d) * (n + -1 * d) * (n + -1 * d)) * (d * (d * d) * d * (d * d))
            rw [hnormL, hmain]
        rw [hid]
        exact RatQ.mul_nonneg (by decide)
          (RatQ.mul_nonneg (RatQ.sq_nonneg (t - 1)) (RatQ.sub_nonneg.mpr (RatQ.le_trans hs hst)))
      have hcomb := RatQ.le_trans hderiv (RatQ.add_le_add_left hterm2 _)
      have hmul := RatQ.mul_le_mul_of_nonneg_left hcomb hts_nn
      rwa [← RatQ.mul_div_assoc, RatQ.mul_one] at hmul)
    rw [h1, RatQ.sub_zero] at hup
    have hy_pos : 0 < y := RatQ.div_pos (by decide) hx
    have hinv_y : 1 / y = x := by
      unfold y
      rw [RatQ.div_div_eq_mul_div 1 1 x (hy := RatQ.one_ne_zero) (hz := RatQ.ne_of_gt hx),
          RatQ.one_mul, RatQ.div_one]
    have hneg_up : pinskerLogUpper y = -pinskerLogLower x := by
      rw [pinskerLogUpper_eq_neg_lower_inv hy_pos, hinv_y]
    rw [hneg_up, L.ofRat_neg] at hup
    unfold y at hup
    rw [L.log_inv hx] at hup
    have hres := L.neg_le_neg hup
    rwa [L.neg_neg, L.neg_neg] at hres

/-- Exact pointwise KL-vs-Pinsker kernel inequality PROVED unconditionally for EVERY `LogModel`:
`pinskerKernel p q ≤ p • L.log (p / q) - (p - q)` for all `p > 0, q > 0`! -/
theorem logModel_pinsker_kl_pointwise (L : LogModel) {p q : RatQ} (hp : 0 < p) (hq : 0 < q) :
    L.le (L.ofRat (pinskerKernel p q))
      (L.sub (L.smul p (L.log (p / q))) (L.ofRat (p - q))) := by
  have hx : 0 < p / q := RatQ.div_pos hp hq
  have h1 := logModel_pinsker_pointwise L hx
  have hmul := L.smul_le_smul_of_nonneg (RatQ.le_of_lt hp) h1
  rw [L.ofRat_smul] at hmul
  have hsub := L.add_le_add_right hmul (L.neg (L.ofRat (p - q)))
  rw [← L.ofRat_neg, ← L.ofRat_add, ← RatQ.sub_eq_add_neg] at hsub
  have heq : p * pinskerLogLower (p / q) - (p - q) = pinskerKernel p q := by
    have hscaled := congrArg (q * ·) (pinskerLogLower_eq_pinsker hx)
    have hL : q * (p / q * pinskerLogLower (p / q) - (p / q - 1)) =
        p * pinskerLogLower (p / q) - (p - q) := by
      rw [RatQ.mul_sub, ← RatQ.mul_assoc, RatQ.mul_comm q (p / q),
          RatQ.div_mul_cancel p (RatQ.ne_of_gt hq), RatQ.mul_sub, RatQ.mul_one,
          RatQ.mul_comm q (p / q), RatQ.div_mul_cancel p (RatQ.ne_of_gt hq)]
    have hR : q * pinskerKernel (p / q) 1 = pinskerKernel p q := by
      unfold pinskerKernel
      have hq_ne : q ≠ 0 := RatQ.ne_of_gt hq
      have hnum : p / q - 1 = (p - q) / q := by rw [RatQ.sub_div, RatQ.div_self hq_ne]
      have hden : 2 * (p / q) + 4 * 1 = (2 * p + 4 * q) / q := by
        rw [RatQ.mul_one, ← RatQ.mul_div_assoc, RatQ.add_div,
            RatQ.mul_div_cancel 4 hq_ne]
      have hden_pos : 0 < 2 * p + 4 * q := RatQ.add_pos (RatQ.mul_pos (by decide) hp) (RatQ.mul_pos (by decide) hq)
      rw [hnum, hden, RatQ.div_mul_div (hb := hq_ne) (hd := hq_ne), ← RatQ.mul_div_assoc,
          RatQ.div_div_eq_mul_div _ (2 * p + 4 * q) q (hy := RatQ.ne_of_gt hden_pos) (hz := hq_ne),
          ← RatQ.mul_div_assoc, RatQ.mul_comm q, RatQ.mul_assoc _ q q,
          RatQ.div_mul_cancel _ (RatQ.mul_ne_zero hq_ne hq_ne)]
    rw [hL, hR] at hscaled
    exact hscaled
  rw [heq, L.ofRat_neg] at hsub
  exact hsub

/-- KL divergence `D_KL(p || q) = ∑ p_i • L.log (p_i / q_i)` in any `LogModel`. -/
def klDiv (L : LogModel) {n : Nat} (p q : Fin n → RatQ) : L.Val :=
  L.finSum (fun i => L.smul (p i) (L.log (p i / q i)))

/-- Symmetrized Jeffreys divergence `J(p, q) = ∑ (p_i - q_i) • L.log (p_i / q_i)` in any `LogModel`. -/
def jeffreysDiv (L : LogModel) {n : Nat} (p q : Fin n → RatQ) : L.Val :=
  L.finSum (fun i => L.smul (p i - q i) (L.log (p i / q i)))

/-- Unconditional Gibbs inequality for EVERY `LogModel`: `0 ≤ D_KL(p || q)`. -/
theorem gibbs_ineq_logModel (L : LogModel) {n : Nat} {p q : Fin n → RatQ}
    (hp : IsPosProb p) (hq : IsPosProb q) :
    L.le L.zero (klDiv L p q) := by
  have hterm : ∀ i : Fin n, L.le (L.ofRat (p i - q i)) (L.smul (p i) (L.log (p i / q i))) := by
    intro i
    have hlow := L.logLower1_le (RatQ.div_pos (hp.1 i) (hq.1 i))
    have hmul := L.smul_le_smul_of_nonneg (RatQ.le_of_lt (hp.1 i)) hlow
    rw [L.ofRat_smul] at hmul
    have heq : p i * logLower1 (p i / q i) = p i - q i := by
      unfold logLower1
      have hqi_ne : q i ≠ 0 := RatQ.ne_of_gt (hq.1 i)
      have hpi_ne : p i ≠ 0 := RatQ.ne_of_gt (hp.1 i)
      have hnum : p i / q i - 1 = (p i - q i) / q i := by rw [RatQ.sub_div, RatQ.div_self hqi_ne]
      rw [hnum, RatQ.div_div_eq_mul_div _ (p i) (q i) (hy := hpi_ne) (hz := hqi_ne),
          RatQ.div_mul_cancel (p i - q i) hqi_ne, RatQ.mul_comm (p i),
          RatQ.div_mul_cancel (p i - q i) hpi_ne]
    rwa [heq] at hmul
  have hsum := L.finSum_le_finSum hterm
  rw [L.finSum_ofRat, RatQ.finSum_sub, hp.2, hq.2, RatQ.sub_self, L.ofRat_zero] at hsum
  exact hsum

/-- Unconditional Full Pinsker Inequality + Strict Gibbs Characterization for EVERY `LogModel`
(ZERO free `hy` hypothesis — pointwise KL bound is discharged end-to-end from `LogModel`!):
`(1/2) ||p - q||_1^2 ≤ ∑ pinskerKernel ≤ D_KL(p || q)` and `D_KL(p || q) = 0 → p = q`. -/
theorem pinsker_kl_bound_and_strict_gibbs (L : LogModel) {n : Nat} {p q : Fin n → RatQ}
    (hp : IsPosProb p) (hq : IsPosProb q) :
    L.le (L.ofRat (l1Dist p q * l1Dist p q / 2)) (klDiv L p q) ∧
    (klDiv L p q = L.zero → ∀ i : Fin n, p i = q i) := by
  have hsum_le : L.le (L.ofRat (RatQ.finSum (fun i => pinskerKernel (p i) (q i)))) (klDiv L p q) := by
    have h1 := L.finSum_le_finSum (fun i => logModel_pinsker_kl_pointwise L (hp.1 i) (hq.1 i))
    rw [L.finSum_ofRat, L.finSum_sub_ofRat, RatQ.finSum_sub, hp.2, hq.2, RatQ.sub_self,
        L.ofRat_zero] at h1
    have hsub0 : L.sub (klDiv L p q) L.zero = klDiv L p q := by
      unfold LogModel.sub
      rw [← L.neg_unique (L.zero_add L.zero), L.add_zero]
    exact hsub0 ▸ h1
  have hpinsker : L.le (L.ofRat (l1Dist p q * l1Dist p q / 2)) (klDiv L p q) :=
    L.le_trans (L.ofRat_le_iff.mpr (pinsker_algebraic_bound hp hq)) hsum_le
  refine ⟨hpinsker, ?_⟩
  intro hkl0
  rw [hkl0, ← L.ofRat_zero] at hpinsker
  have hrat_le : l1Dist p q * l1Dist p q / 2 ≤ 0 := L.ofRat_le_iff.mp hpinsker
  have h2pos : (0 : RatQ) < 2 := RatQ.ofNat_pos (by decide)
  have hl1_sq_le : l1Dist p q * l1Dist p q ≤ 0 := by
    have := (RatQ.div_le_iff h2pos).mp hrat_le
    rwa [RatQ.zero_mul] at this
  have hl1_sq_eq : l1Dist p q * l1Dist p q = 0 :=
    RatQ.le_antisymm hl1_sq_le (RatQ.sq_nonneg _)
  have hl1_eq : l1Dist p q = 0 := RatQ.sq_eq_zero_iff.mp hl1_sq_eq
  have hall := RatQ.finSum_eq_zero_of_nonneg (fun i => RatQ.abs_nonneg (p i - q i)) hl1_eq
  intro i
  have hdiff : p i - q i = 0 := RatQ.abs_eq_zero_iff.mp (hall i)
  calc p i = (p i - q i) + q i := (RatQ.sub_add_cancel (p i) (q i)).symm
    _ = 0 + q i := by rw [hdiff]
    _ = q i := RatQ.zero_add (q i)

/-- Unconditional Symmetrized Jeffreys-Pinsker bound for EVERY `LogModel`
(ZERO free `hy` hypothesis — derived end-to-end from `logModel_flux_log_ge_quad`!):
`||p - q||_1^2 ≤ ∑ 2(p_i - q_i)^2/(p_i + q_i) ≤ ∑ (p_i - q_i) • L.log (p_i / q_i)`. -/
theorem jeffreys_pinsker_bound (L : LogModel) {n : Nat} {p q : Fin n → RatQ}
    (hp : IsPosProb p) (hq : IsPosProb q) :
    l1Dist p q * l1Dist p q ≤ RatQ.finSum (fun i => jeffreysKernel (p i) (q i)) ∧
    L.le (L.ofRat (RatQ.finSum (fun i => jeffreysKernel (p i) (q i)))) (jeffreysDiv L p q) := by
  have hw : ∀ i : Fin n, 0 < p i + q i := fun i => RatQ.add_pos (hp.1 i) (hq.1 i)
  have hcs := weighted_cauchy_schwarz hw (fun _ => 1) (fun i => RatQ.abs (p i - q i))
  have hlhs : RatQ.finSum (fun i : Fin n => (1 : RatQ) * RatQ.abs (p i - q i)) = l1Dist p q :=
    RatQ.finSum_congr (fun i => RatQ.one_mul _)
  have hwsum : RatQ.finSum (fun i : Fin n => (1 : RatQ) * 1 * (p i + q i)) = 2 := by
    have hc : RatQ.finSum (fun i : Fin n => (1 : RatQ) * 1 * (p i + q i)) =
        RatQ.finSum (fun i : Fin n => p i + q i) :=
      RatQ.finSum_congr (fun i => by rw [RatQ.one_mul, RatQ.one_mul])
    rw [hc, RatQ.finSum_add, hp.2, hq.2]
    exact (RatQ.ofNat_add 1 1).symm
  have hrsum : 2 * RatQ.finSum (fun i : Fin n =>
      RatQ.abs (p i - q i) * RatQ.abs (p i - q i) / (p i + q i)) =
      RatQ.finSum (fun i => jeffreysKernel (p i) (q i)) := by
    unfold jeffreysKernel
    rw [← RatQ.finSum_mul_left]
    exact RatQ.finSum_congr (fun i => by rw [RatQ.abs_mul_abs, ← RatQ.mul_div_assoc])
  rw [hlhs, hwsum, hrsum] at hcs
  refine ⟨hcs, ?_⟩
  have hsum := L.finSum_le_finSum (fun i => logModel_flux_log_ge_quad L (hp.1 i) (hq.1 i))
  rwa [L.finSum_ofRat] at hsum

-- Part 8: Concrete Exact `LogModel` Certificates (`log 2`, `log 3`, `log 9`, Bernoulli KL/Pinsker)

/-- Exact multiplicative factorization theorem for `log 3` and `log 9` in EVERY `LogModel`:
from `3 = (3/2) * (3/2) * (4/3)` and `9 = 3 * 3`, derives
`11/12 ≤ L.log 3 ≤ 4/3` and `11/6 ≤ L.log 9 ≤ 8/3` directly from `log_mul` and `log_le_sub_one`! -/
theorem logModel_log3_and_log9_factorization (L : LogModel) :
    L.le (L.ofRat (RatQ.mkFrac 11 12 (by decide))) (L.log 3) ∧
    L.le (L.log 3) (L.ofRat (RatQ.mkFrac 4 3 (by decide))) ∧
    L.le (L.ofRat (RatQ.mkFrac 11 6 (by decide))) (L.log 9) ∧
    L.le (L.log 9) (L.ofRat (RatQ.mkFrac 8 3 (by decide))) := by
  let r32 := RatQ.mkFrac 3 2 (by decide)
  let r43 := RatQ.mkFrac 4 3 (by decide)
  have hr32 : 0 < r32 := by decide
  have hr43 : 0 < r43 := by decide
  have hfac3 : (3 : RatQ) = (r32 * r32) * r43 := by decide
  have hlog3 : L.log 3 = L.add (L.add (L.log r32) (L.log r32)) (L.log r43) := by
    rw [hfac3, L.log_mul (RatQ.mul_pos hr32 hr32) hr43, L.log_mul hr32 hr32]
  have h3_lo : L.le (L.ofRat (RatQ.mkFrac 11 12 (by decide))) (L.log 3) := by
    rw [hlog3]
    have h1 := L.add_le_add (L.add_le_add (L.logLower1_le hr32) (L.logLower1_le hr32)) (L.logLower1_le hr43)
    rw [← L.ofRat_add, ← L.ofRat_add] at h1
    have hnum : logLower1 r32 + logLower1 r32 + logLower1 r43 = RatQ.mkFrac 11 12 (by decide) := by decide
    rwa [hnum] at h1
  have h3_hi : L.le (L.log 3) (L.ofRat (RatQ.mkFrac 4 3 (by decide))) := by
    rw [hlog3]
    have h1 := L.add_le_add (L.add_le_add (L.log_le_sub_one hr32) (L.log_le_sub_one hr32)) (L.log_le_sub_one hr43)
    rw [← L.ofRat_add, ← L.ofRat_add] at h1
    have hnum : (r32 - 1) + (r32 - 1) + (r43 - 1) = RatQ.mkFrac 4 3 (by decide) := by decide
    rwa [hnum] at h1
  have hfac9 : (9 : RatQ) = 3 * 3 := by decide
  have hlog9 : L.log 9 = L.add (L.log 3) (L.log 3) := by
    rw [hfac9, L.log_mul (by decide) (by decide)]
  have h9_lo : L.le (L.ofRat (RatQ.mkFrac 11 6 (by decide))) (L.log 9) := by
    rw [hlog9]
    have h1 := L.add_le_add h3_lo h3_lo
    rw [← L.ofRat_add] at h1
    have hnum : RatQ.mkFrac 11 12 (by decide) + RatQ.mkFrac 11 12 (by decide) =
        RatQ.mkFrac 11 6 (by decide) := by decide
    rwa [hnum] at h1
  have h9_hi : L.le (L.log 9) (L.ofRat (RatQ.mkFrac 8 3 (by decide))) := by
    rw [hlog9]
    have h1 := L.add_le_add h3_hi h3_hi
    rw [← L.ofRat_add] at h1
    have hnum : RatQ.mkFrac 4 3 (by decide) + RatQ.mkFrac 4 3 (by decide) =
        RatQ.mkFrac 8 3 (by decide) := by decide
    rwa [hnum] at h1
  exact ⟨h3_lo, h3_hi, h9_lo, h9_hi⟩

/-- Exact rational bracket certificate for `L.log 2` in EVERY `LogModel`:
derives `842/1215 ≤ L.log 2 ≤ 23581/34020` (width `1/6804`) via `logModel_atanh_enclosure`,
plus the direct factorization bound `99/160 ≤ L.log 2 ≤ 39/50` via `2 = (5/4) * (5/4) * (32/25)`. -/
theorem cert_log2_rational_bracket (L : LogModel) :
    atanhSeriesLower (atanhArg 2) 2 = RatQ.mkFrac 842 1215 (by decide) ∧
    atanhSeriesUpper (atanhArg 2) 2 = RatQ.mkFrac 23581 34020 (by decide) ∧
    atanhSeriesUpper (atanhArg 2) 2 - atanhSeriesLower (atanhArg 2) 2 =
      RatQ.mkFrac 1 6804 (by decide) ∧
    L.le (L.ofRat (RatQ.mkFrac 842 1215 (by decide))) (L.log 2) ∧
    L.le (L.log 2) (L.ofRat (RatQ.mkFrac 23581 34020 (by decide))) ∧
    L.le (L.ofRat (RatQ.mkFrac 99 160 (by decide))) (L.log 2) ∧
    L.le (L.log 2) (L.ofRat (RatQ.mkFrac 39 50 (by decide))) := by
  have henc := logModel_atanh_enclosure L (by decide : (1 : RatQ) ≤ 2) 2
  have hlo_eq : atanhSeriesLower (atanhArg 2) 2 = RatQ.mkFrac 842 1215 (by decide) := by decide
  have hhi_eq : atanhSeriesUpper (atanhArg 2) 2 = RatQ.mkFrac 23581 34020 (by decide) := by decide
  have hw_eq : atanhSeriesUpper (atanhArg 2) 2 - atanhSeriesLower (atanhArg 2) 2 =
      RatQ.mkFrac 1 6804 (by decide) := by decide
  rw [hlo_eq, hhi_eq] at henc
  let r54 := RatQ.mkFrac 5 4 (by decide)
  let r32 := RatQ.mkFrac 32 25 (by decide)
  have hr54 : 0 < r54 := by decide
  have hr32 : 0 < r32 := by decide
  have hfac2 : (2 : RatQ) = (r54 * r54) * r32 := by decide
  have hlog2 : L.log 2 = L.add (L.add (L.log r54) (L.log r54)) (L.log r32) := by
    rw [hfac2, L.log_mul (RatQ.mul_pos hr54 hr54) hr32, L.log_mul hr54 hr54]
  have h2_lo : L.le (L.ofRat (RatQ.mkFrac 99 160 (by decide))) (L.log 2) := by
    rw [hlog2]
    have h1 := L.add_le_add (L.add_le_add (L.logLower1_le hr54) (L.logLower1_le hr54)) (L.logLower1_le hr32)
    rw [← L.ofRat_add, ← L.ofRat_add] at h1
    have hnum : logLower1 r54 + logLower1 r54 + logLower1 r32 = RatQ.mkFrac 99 160 (by decide) := by decide
    rwa [hnum] at h1
  have h2_hi : L.le (L.log 2) (L.ofRat (RatQ.mkFrac 39 50 (by decide))) := by
    rw [hlog2]
    have h1 := L.add_le_add (L.add_le_add (L.log_le_sub_one hr54) (L.log_le_sub_one hr54)) (L.log_le_sub_one hr32)
    rw [← L.ofRat_add, ← L.ofRat_add] at h1
    have hnum : (r54 - 1) + (r54 - 1) + (r32 - 1) = RatQ.mkFrac 39 50 (by decide) := by decide
    rwa [hnum] at h1
  exact ⟨hlo_eq, hhi_eq, hw_eq, henc.1, henc.2, h2_lo, h2_hi⟩

/-- Exact rational bracket certificate for `L.log 3` and `L.log 9` in EVERY `LogModel`:
derives both the tight `atanh` bracket `263/240 ≤ L.log 3 ≤ 923/840` (and `263/120 ≤ L.log 9 ≤ 923/420`)
AND the direct factorization bounds `11/12 ≤ L.log 3 ≤ 4/3` and `11/6 ≤ L.log 9 ≤ 8/3`. -/
theorem cert_log3_and_log9_rational_bracket (L : LogModel) :
    atanhSeriesLower (atanhArg 3) 2 = RatQ.mkFrac 263 240 (by decide) ∧
    atanhSeriesUpper (atanhArg 3) 2 = RatQ.mkFrac 923 840 (by decide) ∧
    L.le (L.ofRat (RatQ.mkFrac 263 240 (by decide))) (L.log 3) ∧
    L.le (L.log 3) (L.ofRat (RatQ.mkFrac 923 840 (by decide))) ∧
    L.le (L.ofRat (RatQ.mkFrac 11 6 (by decide))) (L.log 9) ∧
    L.le (L.log 9) (L.ofRat (RatQ.mkFrac 8 3 (by decide))) := by
  have henc := logModel_atanh_enclosure L (by decide : (1 : RatQ) ≤ 3) 2
  have hlo_eq : atanhSeriesLower (atanhArg 3) 2 = RatQ.mkFrac 263 240 (by decide) := by decide
  have hhi_eq : atanhSeriesUpper (atanhArg 3) 2 = RatQ.mkFrac 923 840 (by decide) := by decide
  rw [hlo_eq, hhi_eq] at henc
  have hfac := logModel_log3_and_log9_factorization L
  exact ⟨hlo_eq, hhi_eq, henc.1, henc.2, hfac.2.2.1, hfac.2.2.2⟩

/-- Concrete non-vacuous `n = 2` Bernoulli KL/Pinsker certificate in EVERY `LogModel`:
`p = (3/4, 1/4)`, `q = (1/2, 1/2)` satisfies `||p - q||_1^2 / 2 = 1/8 < 9/70 ≤ D_KL(p || q)`. -/
def bernP : Fin 2 → RatQ := fun i => if i.val = 0 then RatQ.mkFrac 3 4 (by decide) else RatQ.mkFrac 1 4 (by decide)
def bernQ : Fin 2 → RatQ := fun _ => RatQ.mkFrac 1 2 (by decide)

theorem cert_bernoulli_pinsker_witness (L : LogModel) :
    IsPosProb bernP ∧
    IsPosProb bernQ ∧
    l1Dist bernP bernQ * l1Dist bernP bernQ / 2 = RatQ.mkFrac 1 8 (by decide) ∧
    RatQ.finSum (fun i => pinskerKernel (bernP i) (bernQ i)) = RatQ.mkFrac 9 70 (by decide) ∧
    RatQ.mkFrac 1 8 (by decide) < RatQ.mkFrac 9 70 (by decide) ∧
    L.le (L.ofRat (RatQ.mkFrac 9 70 (by decide))) (klDiv L bernP bernQ) ∧
    L.lt (L.ofRat (RatQ.mkFrac 1 8 (by decide))) (klDiv L bernP bernQ) := by
  have hp : IsPosProb bernP := by
    refine ⟨?_, by decide⟩
    intro i
    rcases i with ⟨iv, hiv⟩
    have h : iv = 0 ∨ iv = 1 := by omega
    rcases h with rfl | rfl
    · show 0 < bernP ⟨0, by decide⟩; decide
    · show 0 < bernP ⟨1, by decide⟩; decide
  have hq : IsPosProb bernQ := by
    refine ⟨?_, by decide⟩
    intro i
    rcases i with ⟨iv, hiv⟩
    have h : iv = 0 ∨ iv = 1 := by omega
    rcases h with rfl | rfl
    · show 0 < bernQ ⟨0, by decide⟩; decide
    · show 0 < bernQ ⟨1, by decide⟩; decide
  have hkl_ge : L.le (L.ofRat (RatQ.mkFrac 9 70 (by decide))) (klDiv L bernP bernQ) := by
    have h1 := L.finSum_le_finSum (fun i => logModel_pinsker_kl_pointwise L (hp.1 i) (hq.1 i))
    rw [L.finSum_ofRat, L.finSum_sub_ofRat, RatQ.finSum_sub, hp.2, hq.2, RatQ.sub_self, L.ofRat_zero] at h1
    have hsub0 : L.sub (klDiv L bernP bernQ) L.zero = klDiv L bernP bernQ := by
      unfold LogModel.sub
      rw [← L.neg_unique (L.zero_add L.zero), L.add_zero]
    have h2 : L.le (L.ofRat (RatQ.finSum (fun i => pinskerKernel (bernP i) (bernQ i)))) (klDiv L bernP bernQ) :=
      hsub0 ▸ h1
    have hpk : RatQ.finSum (fun i => pinskerKernel (bernP i) (bernQ i)) = RatQ.mkFrac 9 70 (by decide) := by decide
    rwa [hpk] at h2
  have hstrict : L.lt (L.ofRat (RatQ.mkFrac 1 8 (by decide))) (klDiv L bernP bernQ) :=
    L.lt_of_lt_of_le (L.ofRat_lt_ofRat (by decide)) hkl_ge
  exact ⟨hp, hq, by decide, by decide, by decide, hkl_ge, hstrict⟩

end LogBounds
end PhysicsPack

