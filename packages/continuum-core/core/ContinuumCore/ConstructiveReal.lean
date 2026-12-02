/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 The ContinuumCore Authors

ContinuumCore/ConstructiveReal.lean
Exact rational interval arithmetic (RatInterval), Bishop-regular constructive reals
(RegReal, CReal), nested interval towers, the Machin rational interval tower for pi
(223/71 < lo, hi < 22/7, and a 5-digit bracket at level 2), and two constructive
limits with explicit moduli:
  1. steklov_continuum_limit_constructive: the rational Steklov enclosure's upper
     endpoint converges to the Riesz lower endpoint 2/(pi_hi^2 d^2). The enclosure is
     proved to contain the actual coupling 2/(N^2 S_n(p d/N)^2), built from the Maclaurin
     sine series, in `ContinuumCore.SinEnclosure` (`steklovCouplingAt_mem`).
  2. bruhat_tits_resistance_limit_constructive: the Schur recurrence R_L(p, rho)
     converges to p/(p - rho) for 0 <= rho < p.
"pi" here means the Machin interval tower. That the Machin series encloses the real
number pi is classical prior art and is not proved in this library.

Axioms used: propext and Quot.sound only.
-/

import ContinuumCore.RatQ

namespace ContinuumCore.ConstructiveReal

open ContinuumCore

/-! ### Part 1: Outward-Sound Exact Rational Interval Arithmetic (`RatInterval`) -/

/-- Exact rational interval [lo, hi] with lo <= hi. -/
structure RatInterval where
  lo    : RatQ
  hi    : RatQ
  valid : RatQ.le lo hi

namespace RatInterval

def width (I : RatInterval) : RatQ := RatQ.sub I.hi I.lo

theorem width_nonneg (I : RatInterval) : RatQ.le RatQ.zero I.width :=
  RatQ.sub_nonneg_iff.mpr I.valid

def contains (I : RatInterval) (x : RatQ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

def subInterval (I J : RatInterval) : Prop :=
  J.lo ≤ I.lo ∧ I.hi ≤ J.hi

theorem subInterval_contains {I J : RatInterval} (h : subInterval I J) {x : RatQ}
    (hx : I.contains x) : J.contains x :=
  ⟨RatQ.le_trans h.1 hx.1, RatQ.le_trans hx.2 h.2⟩

theorem subInterval_width_le {I J : RatInterval} (h : subInterval I J) :
    I.width ≤ J.width :=
  RatQ.sub_le_sub h.2 h.1

theorem abs_sub_le_width {I : RatInterval} {x y : RatQ}
    (hx : I.contains x) (hy : I.contains y) :
    RatQ.abs (x - y) ≤ I.width := by
  rw [RatQ.abs_le_iff]
  constructor
  · have h1 : -(I.hi - I.lo) = I.lo - I.hi := RatQ.neg_sub I.hi I.lo
    change -(I.hi - I.lo) ≤ x - y
    rw [h1]
    exact RatQ.sub_le_sub hx.1 hy.2
  · exact RatQ.sub_le_sub hx.2 hy.1

def point (q : RatQ) : RatInterval :=
  ⟨q, q, RatQ.le_refl q⟩

theorem contains_point (q : RatQ) : (point q).contains q :=
  ⟨RatQ.le_refl q, RatQ.le_refl q⟩

theorem width_point (q : RatQ) : (point q).width = 0 :=
  RatQ.sub_self q

def midpoint (I : RatInterval) : RatQ :=
  (I.lo + I.hi) / 2

theorem midpoint_mem (I : RatInterval) : I.contains I.midpoint := by
  have h2 : (0 : RatQ) < 2 := by decide
  have htwo : (2 : RatQ) = 1 + 1 := by decide
  constructor
  · unfold midpoint
    rw [RatQ.le_div_iff h2, htwo, RatQ.mul_add, RatQ.mul_one]
    exact RatQ.add_le_add_left I.valid I.lo
  · unfold midpoint
    rw [RatQ.div_le_iff h2, htwo, RatQ.mul_add, RatQ.mul_one]
    exact RatQ.add_le_add_right I.valid I.hi

def iadd (I J : RatInterval) : RatInterval :=
  ⟨I.lo + J.lo, I.hi + J.hi, RatQ.add_le_add I.valid J.valid⟩

theorem iadd_sound {I J : RatInterval} {x y : RatQ}
    (hx : I.contains x) (hy : J.contains y) :
    (iadd I J).contains (x + y) :=
  ⟨RatQ.add_le_add hx.1 hy.1, RatQ.add_le_add hx.2 hy.2⟩

theorem iadd_width (I J : RatInterval) : (iadd I J).width = I.width + J.width := by
  unfold width iadd
  change (I.hi + J.hi) - (I.lo + J.lo) = (I.hi - I.lo) + (J.hi - J.lo)
  rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
  simp only [RatQ.add_assoc, RatQ.add_left_comm]

def ineg (I : RatInterval) : RatInterval :=
  ⟨-I.hi, -I.lo, RatQ.neg_le_neg I.valid⟩

theorem ineg_sound {I : RatInterval} {x : RatQ} (hx : I.contains x) :
    (ineg I).contains (-x) :=
  ⟨RatQ.neg_le_neg hx.2, RatQ.neg_le_neg hx.1⟩

theorem ineg_width (I : RatInterval) : (ineg I).width = I.width := by
  unfold width ineg
  change (-I.lo) - (-I.hi) = I.hi - I.lo
  rw [RatQ.sub_eq_add_neg, RatQ.neg_neg, RatQ.add_comm, ← RatQ.sub_eq_add_neg]

def isub (I J : RatInterval) : RatInterval := iadd I (ineg J)

theorem isub_sound {I J : RatInterval} {x y : RatQ}
    (hx : I.contains x) (hy : J.contains y) :
    (isub I J).contains (x - y) :=
  iadd_sound hx (ineg_sound hy)

theorem isub_width (I J : RatInterval) : (isub I J).width = I.width + J.width := by
  unfold isub
  rw [iadd_width, ineg_width]

def iscalePos (c : RatQ) (hc : 0 ≤ c) (I : RatInterval) : RatInterval :=
  ⟨c * I.lo, c * I.hi, RatQ.mul_le_mul_of_nonneg_left I.valid hc⟩

theorem iscalePos_sound {c : RatQ} (hc : 0 ≤ c) {I : RatInterval} {x : RatQ}
    (hx : I.contains x) :
    (iscalePos c hc I).contains (c * x) :=
  ⟨RatQ.mul_le_mul_of_nonneg_left hx.1 hc, RatQ.mul_le_mul_of_nonneg_left hx.2 hc⟩

theorem iscalePos_width (c : RatQ) (hc : 0 ≤ c) (I : RatInterval) :
    (iscalePos c hc I).width = c * I.width := by
  unfold width iscalePos
  change c * I.hi - c * I.lo = c * (I.hi - I.lo)
  exact (RatQ.mul_sub c I.hi I.lo).symm

private def min4 (a b c d : RatQ) : RatQ :=
  RatQ.min (RatQ.min a b) (RatQ.min c d)

private def max4 (a b c d : RatQ) : RatQ :=
  RatQ.max (RatQ.max a b) (RatQ.max c d)

private theorem min4_le_max4 (a b c d : RatQ) : min4 a b c d ≤ max4 a b c d :=
  RatQ.le_trans (RatQ.le_trans (RatQ.min_le_left _ _) (RatQ.min_le_left _ _))
    (RatQ.le_trans (RatQ.le_max_left a b) (RatQ.le_max_left _ _))

/-- Exact 4-corner interval multiplication, sound for arbitrary signs. -/
def imul (I J : RatInterval) : RatInterval :=
  let c1 := I.lo * J.lo
  let c2 := I.lo * J.hi
  let c3 := I.hi * J.lo
  let c4 := I.hi * J.hi
  ⟨min4 c1 c2 c3 c4, max4 c1 c2 c3 c4, min4_le_max4 c1 c2 c3 c4⟩

theorem imul_sound {I J : RatInterval} {x y : RatQ}
    (hx : I.contains x) (hy : J.contains y) :
    (imul I J).contains (x * y) := by
  have hy_step := RatQ.mul_between_endpoints hy.1 hy.2 x
  have hxc := RatQ.mul_between_endpoints hx.1 hx.2 J.lo
  have hxd := RatQ.mul_between_endpoints hx.1 hx.2 J.hi
  rw [RatQ.mul_comm J.lo x, RatQ.mul_comm J.hi x, RatQ.mul_comm y x] at hy_step
  constructor
  · apply RatQ.le_trans _ hy_step.1
    apply RatQ.le_min
    · apply RatQ.le_trans _ hxc.1
      apply RatQ.le_min
      · exact RatQ.le_trans (RatQ.min_le_left _ _) (RatQ.min_le_left _ _)
      · exact RatQ.le_trans (RatQ.min_le_right _ _) (RatQ.min_le_left _ _)
    · apply RatQ.le_trans _ hxd.1
      apply RatQ.le_min
      · exact RatQ.le_trans (RatQ.min_le_left _ _) (RatQ.min_le_right _ _)
      · exact RatQ.le_trans (RatQ.min_le_right _ _) (RatQ.min_le_right _ _)
  · apply RatQ.le_trans hy_step.2
    apply RatQ.max_le
    · apply RatQ.le_trans hxc.2
      apply RatQ.max_le
      · exact RatQ.le_trans (RatQ.le_max_left _ _) (RatQ.le_max_left _ _)
      · exact RatQ.le_trans (RatQ.le_max_left _ _) (RatQ.le_max_right _ _)
    · apply RatQ.le_trans hxd.2
      apply RatQ.max_le
      · exact RatQ.le_trans (RatQ.le_max_right _ _) (RatQ.le_max_left _ _)
      · exact RatQ.le_trans (RatQ.le_max_right _ _) (RatQ.le_max_right _ _)

/-- Exact interval reciprocal for strictly positive intervals. -/
def iinv (I : RatInterval) (hpos : RatQ.lt RatQ.zero I.lo) : RatInterval :=
  ⟨RatQ.inv I.hi, RatQ.inv I.lo,
   RatQ.inv_le_inv hpos (RatQ.lt_of_lt_of_le hpos I.valid) I.valid⟩

theorem iinv_sound {I : RatInterval} (hpos : RatQ.lt RatQ.zero I.lo) {x : RatQ}
    (hx : I.contains x) :
    (iinv I hpos).contains (RatQ.inv x) := by
  have hxpos : 0 < x := RatQ.lt_of_lt_of_le hpos hx.1
  have hhipos : 0 < I.hi := RatQ.lt_of_lt_of_le hxpos hx.2
  exact ⟨RatQ.inv_le_inv hxpos hhipos hx.2, RatQ.inv_le_inv hpos hxpos hx.1⟩

/-- Exact interval division I / J for strictly positive denominator interval J. -/
def idiv (I J : RatInterval) (hpos : RatQ.lt RatQ.zero J.lo) : RatInterval :=
  imul I (iinv J hpos)

theorem idiv_sound {I J : RatInterval} (hpos : RatQ.lt RatQ.zero J.lo) {x y : RatQ}
    (hx : I.contains x) (hy : J.contains y) :
    (idiv I J hpos).contains (x / y) :=
  imul_sound hx (iinv_sound hpos hy)

/-- Sharp sign-aware interval square (always preserves nonnegativity). -/
def isq (I : RatInterval) : RatInterval :=
  if hlo : 0 ≤ I.lo then
    ⟨I.lo * I.lo, I.hi * I.hi,
     RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left I.valid hlo)
       (RatQ.mul_le_mul_of_nonneg_right I.valid (RatQ.le_trans hlo I.valid))⟩
  else if hhi : I.hi ≤ 0 then
    ⟨I.hi * I.hi, I.lo * I.lo,
     RatQ.le_trans (RatQ.mul_le_mul_of_nonpos_right I.valid hhi)
       (by
         rw [RatQ.mul_comm I.lo I.hi, RatQ.mul_comm I.lo I.lo]
         exact RatQ.mul_le_mul_of_nonpos_right I.valid (RatQ.le_trans I.valid hhi))⟩
  else
    ⟨0, RatQ.max (I.lo * I.lo) (I.hi * I.hi),
     RatQ.le_trans (RatQ.sq_nonneg I.lo) (RatQ.le_max_left _ _)⟩

theorem isq_nonneg (I : RatInterval) : 0 ≤ (isq I).lo := by
  unfold isq
  split
  · exact RatQ.sq_nonneg I.lo
  · split
    · exact RatQ.sq_nonneg I.hi
    · exact RatQ.le_refl 0

theorem isq_sound {I : RatInterval} {x : RatQ} (hx : I.contains x) :
    (isq I).contains (x * x) := by
  unfold isq
  split
  · next hlo =>
    have hx0 : 0 ≤ x := RatQ.le_trans hlo hx.1
    have hhi0 : 0 ≤ I.hi := RatQ.le_trans hx0 hx.2
    exact ⟨RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hx.1 hlo)
             (RatQ.mul_le_mul_of_nonneg_right hx.1 hx0),
           RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hx.2 hx0)
             (RatQ.mul_le_mul_of_nonneg_right hx.2 hhi0)⟩
  · split
    · next _ hhi =>
      have hx0 : x ≤ 0 := RatQ.le_trans hx.2 hhi
      have hlo0 : I.lo ≤ 0 := RatQ.le_trans hx.1 hx0
      constructor
      · calc I.hi * I.hi ≤ x * I.hi := RatQ.mul_le_mul_of_nonpos_right hx.2 hhi
          _ = I.hi * x := RatQ.mul_comm _ _
          _ ≤ x * x := RatQ.mul_le_mul_of_nonpos_right hx.2 hx0
      · calc x * x ≤ I.lo * x := RatQ.mul_le_mul_of_nonpos_right hx.1 hx0
          _ = x * I.lo := RatQ.mul_comm _ _
          _ ≤ I.lo * I.lo := RatQ.mul_le_mul_of_nonpos_right hx.1 hlo0
    · next _ _ =>
      constructor
      · exact RatQ.sq_nonneg x
      · rcases RatQ.le_total 0 x with hx0 | hx0
        · have hhi0 : 0 ≤ I.hi := RatQ.le_trans hx0 hx.2
          have h1 : x * x ≤ I.hi * I.hi :=
            RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hx.2 hx0)
              (RatQ.mul_le_mul_of_nonneg_right hx.2 hhi0)
          exact RatQ.le_trans h1 (RatQ.le_max_right _ _)
        · have hlo0 : I.lo ≤ 0 := RatQ.le_trans hx.1 hx0
          have h1 : x * x ≤ I.lo * I.lo := by
            calc x * x ≤ I.lo * x := RatQ.mul_le_mul_of_nonpos_right hx.1 hx0
              _ = x * I.lo := RatQ.mul_comm _ _
              _ ≤ I.lo * I.lo := RatQ.mul_le_mul_of_nonpos_right hx.1 hlo0
          exact RatQ.le_trans h1 (RatQ.le_max_left _ _)

/-- Positive-interval multiplication: [a,b]*[c,d] = [ac,bd] for a,c >= 0. -/
def imulPos (I J : RatInterval) (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo) : RatInterval :=
  ⟨I.lo * J.lo, I.hi * J.hi,
   RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left J.valid hI)
     (RatQ.mul_le_mul_of_nonneg_right I.valid (RatQ.le_trans hJ J.valid))⟩

theorem imulPos_sound {I J : RatInterval} (hI : 0 ≤ I.lo) (hJ : 0 ≤ J.lo)
    {x y : RatQ} (hx : I.contains x) (hy : J.contains y) :
    (imulPos I J hI hJ).contains (x * y) := by
  have hx0 : 0 ≤ x := RatQ.le_trans hI hx.1
  have hy0 : 0 ≤ y := RatQ.le_trans hJ hy.1
  exact ⟨RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hy.1 hI)
           (RatQ.mul_le_mul_of_nonneg_right hx.1 hy0),
         RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hy.2 hx0)
           (RatQ.mul_le_mul_of_nonneg_right hx.2 (RatQ.le_trans hy0 hy.2))⟩

end RatInterval

/-! ### Part 2: Bishop Modulated Regular Constructive Reals (`RegReal` & `CReal`) -/

/-- Bishop-regular constructive real: |x_m - x_n| <= 1/(m+1) + 1/(n+1). -/
structure RegReal where
  approx  : Nat → RatQ
  regular : ∀ m n : Nat,
    RatQ.le (RatQ.abs (RatQ.sub (approx m) (approx n)))
            (RatQ.add (RatQ.invNat (m + 1)) (RatQ.invNat (n + 1)))

namespace RegReal

def equiv (x y : RegReal) : Prop :=
  ∀ n : Nat, RatQ.le (RatQ.abs (RatQ.sub (x.approx n) (y.approx n)))
                     (RatQ.mul (RatQ.ofNat 2) (RatQ.invNat (n + 1)))

def le (x y : RegReal) : Prop :=
  ∀ n : Nat, x.approx n ≤ y.approx n + RatQ.ofNat 2 * RatQ.invNat (n + 1)

theorem equiv_refl (x : RegReal) : equiv x x := by
  intro n
  change RatQ.abs (x.approx n - x.approx n) ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1)
  rw [RatQ.sub_self, RatQ.abs_zero]
  exact RatQ.mul_nonneg (RatQ.ofNat_le_ofNat (Nat.zero_le 2)) (RatQ.invNat_nonneg (Nat.succ_pos n))

theorem equiv_symm {x y : RegReal} (h : equiv x y) : equiv y x := by
  intro n
  change RatQ.abs (y.approx n - x.approx n) ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1)
  rw [RatQ.abs_sub_comm]
  exact h n

theorem equiv_of_forall_eps {x y : RegReal}
    (h : ∀ eps : RatQ, 0 < eps → ∃ N0 : Nat, ∀ m : Nat, N0 ≤ m →
           RatQ.abs (x.approx m - y.approx m) ≤ eps) :
    equiv x y := by
  intro n
  change RatQ.abs (x.approx n - y.approx n) ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1)
  apply RatQ.le_of_forall_add_invNat (c := RatQ.ofNat 3) (RatQ.ofNat_le_ofNat (Nat.zero_le 3))
  intro k
  obtain ⟨N0, hN0⟩ := h (RatQ.invNat (k + 1)) (RatQ.invNat_pos (Nat.succ_pos k))
  let m := Nat.max N0 k
  have hmN : N0 ≤ m := Nat.le_max_left N0 k
  have hmk : k ≤ m := Nat.le_max_right N0 k
  have htri : RatQ.abs (x.approx n - y.approx n) ≤
      RatQ.abs (x.approx n - x.approx m) + RatQ.abs (x.approx m - y.approx m) +
      RatQ.abs (y.approx m - y.approx n) := by
    have h1 := RatQ.abs_sub_le (x.approx n) (x.approx m) (y.approx n)
    have h2 := RatQ.abs_sub_le (x.approx m) (y.approx m) (y.approx n)
    have h12 := RatQ.le_trans h1 (RatQ.add_le_add_left h2 _)
    simpa only [RatQ.add_assoc] using h12
  have hinv_le : RatQ.invNat (m + 1) ≤ RatQ.invNat (k + 1) :=
    RatQ.invNat_le_invNat (Nat.succ_pos k) (Nat.succ_le_succ hmk)
  have hsum : RatQ.abs (x.approx n - x.approx m) + RatQ.abs (x.approx m - y.approx m) +
      RatQ.abs (y.approx m - y.approx n) ≤
      (RatQ.invNat (n + 1) + RatQ.invNat (k + 1)) + RatQ.invNat (k + 1) +
      (RatQ.invNat (k + 1) + RatQ.invNat (n + 1)) := by
    have hx := RatQ.le_trans (x.regular n m) (RatQ.add_le_add_left hinv_le _)
    have hm := hN0 m hmN
    have hy := RatQ.le_trans (y.regular m n) (RatQ.add_le_add_right hinv_le _)
    exact RatQ.add_le_add (RatQ.add_le_add hx hm) hy
  have hrhs : (RatQ.invNat (n + 1) + RatQ.invNat (k + 1)) + RatQ.invNat (k + 1) +
      (RatQ.invNat (k + 1) + RatQ.invNat (n + 1)) =
      RatQ.ofNat 2 * RatQ.invNat (n + 1) + RatQ.ofNat 3 * RatQ.invNat (k + 1) := by
    let a := RatQ.invNat (n + 1)
    let b := RatQ.invNat (k + 1)
    have h2 : (RatQ.ofNat 2 : RatQ) = 1 + 1 := by decide
    have h3 : (RatQ.ofNat 3 : RatQ) = 1 + 1 + 1 := by decide
    change (a + b) + b + (b + a) = RatQ.ofNat 2 * a + RatQ.ofNat 3 * b
    rw [h2, h3]
    simp only [RatQ.add_mul, RatQ.one_mul, RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
  rw [← hrhs]
  exact RatQ.le_trans htri hsum

theorem equiv_trans {x y z : RegReal} (hxy : equiv x y) (hyz : equiv y z) : equiv x z := by
  apply equiv_of_forall_eps
  intro eps heps
  let M := RatQ.ceilNat (RatQ.ofNat 4 / eps)
  refine ⟨M, ?_⟩
  intro m hm
  have h1 := RatQ.abs_sub_le (x.approx m) (y.approx m) (z.approx m)
  have h2 := RatQ.add_le_add (hxy m) (hyz m)
  have h4 : RatQ.ofNat 2 * RatQ.invNat (m + 1) + RatQ.ofNat 2 * RatQ.invNat (m + 1) =
      RatQ.ofNat 4 * RatQ.invNat (m + 1) := by
    rw [← RatQ.add_mul]
    have : RatQ.ofNat 2 + RatQ.ofNat 2 = RatQ.ofNat 4 := by decide
    rw [this]
  have hM : RatQ.ofNat 4 / eps ≤ RatQ.ofNat (m + 1) := by
    calc RatQ.ofNat 4 / eps ≤ RatQ.ofNat M := RatQ.ceilNat_ge _
      _ ≤ RatQ.ofNat (m + 1) := RatQ.ofNat_le_ofNat (by omega)
  have h4le : RatQ.ofNat 4 * RatQ.invNat (m + 1) ≤ eps := by
    have hmpos : (0 : RatQ) < RatQ.ofNat (m + 1) := RatQ.ofNat_pos (Nat.succ_pos m)
    have hmul : RatQ.ofNat 4 ≤ RatQ.ofNat (m + 1) * eps := (RatQ.div_le_iff heps).mp hM
    rw [RatQ.mul_comm] at hmul
    change RatQ.ofNat 4 / RatQ.ofNat (m + 1) ≤ eps
    exact (RatQ.div_le_iff hmpos).mpr hmul
  exact RatQ.le_trans (RatQ.le_trans h1 (by rw [← h4]; exact h2)) h4le

theorem le_refl (x : RegReal) : le x x := by
  intro n
  have h0 : 0 ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1) :=
    RatQ.mul_nonneg (RatQ.ofNat_le_ofNat (Nat.zero_le 2)) (RatQ.invNat_nonneg (Nat.succ_pos n))
  have := RatQ.add_le_add_left h0 (x.approx n)
  rwa [RatQ.add_zero] at this

theorem le_antisymm_equiv {x y : RegReal} (hxy : le x y) (hyx : le y x) : equiv x y := by
  intro n
  change RatQ.abs (x.approx n - y.approx n) ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1)
  rw [RatQ.abs_le_iff]
  constructor
  · have h1 := hyx n
    have h4 := RatQ.add_le_add_right h1 (-y.approx n)
    rw [RatQ.add_neg_cancel] at h4
    have h5 := RatQ.add_le_add_right h4 (-(RatQ.ofNat 2 * RatQ.invNat (n + 1)))
    rw [RatQ.zero_add] at h5
    have heq : x.approx n + RatQ.ofNat 2 * RatQ.invNat (n + 1) + -y.approx n +
               -(RatQ.ofNat 2 * RatQ.invNat (n + 1)) = x.approx n - y.approx n := by
      let d := RatQ.ofNat 2 * RatQ.invNat (n + 1)
      change x.approx n + d + -y.approx n + -d = x.approx n - y.approx n
      rw [RatQ.sub_eq_add_neg, RatQ.add_assoc (x.approx n) d (-y.approx n),
          RatQ.add_assoc (x.approx n) (d + -y.approx n) (-d),
          RatQ.add_assoc d (-y.approx n) (-d),
          RatQ.add_comm (-y.approx n) (-d),
          ← RatQ.add_assoc d (-d) (-y.approx n),
          RatQ.add_neg_cancel, RatQ.zero_add]
    rwa [heq] at h5
  · have h1 := RatQ.add_le_add_right (hxy n) (-y.approx n)
    rw [RatQ.add_comm (y.approx n), RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero] at h1
    exact h1

def ofRat (q : RatQ) : RegReal where
  approx := fun _ => q
  regular := fun m n => by
    change RatQ.abs (q - q) ≤ RatQ.invNat (m + 1) + RatQ.invNat (n + 1)
    rw [RatQ.sub_self, RatQ.abs_zero]
    have h1 := RatQ.invNat_nonneg (Nat.succ_pos m)
    have h2 := RatQ.invNat_nonneg (Nat.succ_pos n)
    have := RatQ.add_le_add h1 h2
    rwa [RatQ.add_zero] at this

def neg (x : RegReal) : RegReal where
  approx := fun n => -(x.approx n)
  regular := fun m n => by
    change RatQ.abs (-(x.approx m) - -(x.approx n)) ≤ RatQ.invNat (m + 1) + RatQ.invNat (n + 1)
    have h : -(x.approx m) - -(x.approx n) = -(x.approx m - x.approx n) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
    rw [h, RatQ.abs_neg]
    exact x.regular m n

theorem neg_resp_equiv {x y : RegReal} (h : equiv x y) : equiv (neg x) (neg y) := by
  intro n
  change RatQ.abs (-(x.approx n) - -(y.approx n)) ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1)
  have heq : -(x.approx n) - -(y.approx n) = -(x.approx n - y.approx n) := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
  rw [heq, RatQ.abs_neg]
  exact h n

def add (x y : RegReal) : RegReal where
  approx := fun n => x.approx (2 * n + 1) + y.approx (2 * n + 1)
  regular := fun m n => by
    change RatQ.abs ((x.approx (2 * m + 1) + y.approx (2 * m + 1)) -
                     (x.approx (2 * n + 1) + y.approx (2 * n + 1))) ≤
           RatQ.invNat (m + 1) + RatQ.invNat (n + 1)
    have hsub : (x.approx (2 * m + 1) + y.approx (2 * m + 1)) -
                (x.approx (2 * n + 1) + y.approx (2 * n + 1)) =
                (x.approx (2 * m + 1) - x.approx (2 * n + 1)) +
                (y.approx (2 * m + 1) - y.approx (2 * n + 1)) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
      simp only [RatQ.add_assoc, RatQ.add_left_comm]
    rw [hsub]
    have htri := RatQ.abs_add_le
      (x.approx (2 * m + 1) - x.approx (2 * n + 1))
      (y.approx (2 * m + 1) - y.approx (2 * n + 1))
    have hreg : RatQ.abs (x.approx (2 * m + 1) - x.approx (2 * n + 1)) +
                RatQ.abs (y.approx (2 * m + 1) - y.approx (2 * n + 1)) ≤
                (RatQ.invNat (2 * m + 1 + 1) + RatQ.invNat (2 * n + 1 + 1)) +
                (RatQ.invNat (2 * m + 1 + 1) + RatQ.invNat (2 * n + 1 + 1)) :=
      RatQ.add_le_add (x.regular (2 * m + 1) (2 * n + 1)) (y.regular (2 * m + 1) (2 * n + 1))
    have hm2 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have hn2 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [hm2, hn2] at hreg
    have hrhs : (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) +
                (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) =
                RatQ.invNat (m + 1) + RatQ.invNat (n + 1) := by
      rw [← RatQ.invNat_double (m + 1) (Nat.succ_pos m),
          ← RatQ.invNat_double (n + 1) (Nat.succ_pos n)]
      simp only [RatQ.add_assoc, RatQ.add_left_comm]
    rw [hrhs] at hreg
    exact RatQ.le_trans htri hreg

def sub (x y : RegReal) : RegReal := add x (neg y)

theorem add_resp_equiv {x1 x2 y1 y2 : RegReal}
    (hx : equiv x1 x2) (hy : equiv y1 y2) : equiv (add x1 y1) (add x2 y2) := by
  intro n
  change RatQ.abs ((x1.approx (2 * n + 1) + y1.approx (2 * n + 1)) -
                   (x2.approx (2 * n + 1) + y2.approx (2 * n + 1))) ≤
         RatQ.ofNat 2 * RatQ.invNat (n + 1)
  have hsub : (x1.approx (2 * n + 1) + y1.approx (2 * n + 1)) -
              (x2.approx (2 * n + 1) + y2.approx (2 * n + 1)) =
              (x1.approx (2 * n + 1) - x2.approx (2 * n + 1)) +
              (y1.approx (2 * n + 1) - y2.approx (2 * n + 1)) := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
    simp only [RatQ.add_assoc, RatQ.add_left_comm]
  rw [hsub]
  have htri := RatQ.abs_add_le
    (x1.approx (2 * n + 1) - x2.approx (2 * n + 1))
    (y1.approx (2 * n + 1) - y2.approx (2 * n + 1))
  have hsum : RatQ.abs (x1.approx (2 * n + 1) - x2.approx (2 * n + 1)) +
              RatQ.abs (y1.approx (2 * n + 1) - y2.approx (2 * n + 1)) ≤
              RatQ.ofNat 2 * RatQ.invNat (2 * n + 1 + 1) +
              RatQ.ofNat 2 * RatQ.invNat (2 * n + 1 + 1) :=
    RatQ.add_le_add (hx (2 * n + 1)) (hy (2 * n + 1))
  have hn2 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
  rw [hn2, ← RatQ.mul_add, RatQ.invNat_double (n + 1) (Nat.succ_pos n)] at hsum
  exact RatQ.le_trans htri hsum

theorem add_comm_equiv (x y : RegReal) : equiv (add x y) (add y x) := by
  intro n
  change RatQ.abs ((x.approx (2 * n + 1) + y.approx (2 * n + 1)) -
                   (y.approx (2 * n + 1) + x.approx (2 * n + 1))) ≤ _
  rw [RatQ.add_comm (x.approx (2 * n + 1)), RatQ.sub_self, RatQ.abs_zero]
  exact RatQ.mul_nonneg (RatQ.ofNat_le_ofNat (Nat.zero_le 2)) (RatQ.invNat_nonneg (Nat.succ_pos n))

theorem add_zero_equiv (x : RegReal) : equiv (add x (ofRat 0)) x := by
  intro n
  change RatQ.abs ((x.approx (2 * n + 1) + 0) - x.approx n) ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1)
  rw [RatQ.add_zero]
  have hreg := x.regular (2 * n + 1) n
  have hinv : RatQ.invNat (2 * n + 1 + 1) ≤ RatQ.invNat (n + 1) :=
    RatQ.invNat_le_invNat (Nat.succ_pos n) (by omega)
  have h2 : RatQ.invNat (n + 1) + RatQ.invNat (n + 1) = RatQ.ofNat 2 * RatQ.invNat (n + 1) := by
    have : (RatQ.ofNat 2 : RatQ) = 1 + 1 := by decide
    rw [this, RatQ.add_mul, RatQ.one_mul]
  exact RatQ.le_trans hreg (by rw [← h2]; exact RatQ.add_le_add_right hinv _)

theorem add_neg_cancel_equiv (x : RegReal) : equiv (add x (neg x)) (ofRat 0) := by
  intro n
  change RatQ.abs ((x.approx (2 * n + 1) + -(x.approx (2 * n + 1))) - 0) ≤ _
  rw [RatQ.add_neg_cancel, RatQ.sub_self, RatQ.abs_zero]
  exact RatQ.mul_nonneg (RatQ.ofNat_le_ofNat (Nat.zero_le 2)) (RatQ.invNat_nonneg (Nat.succ_pos n))

/-- Constructive uniform bound on all approximations of a RegReal: |x.approx k| <= boundNat x. -/
def boundNat (x : RegReal) : Nat :=
  RatQ.ceilNat (RatQ.abs (x.approx 0)) + 2

theorem boundNat_pos (x : RegReal) : 0 < boundNat x := by
  unfold boundNat; omega

theorem abs_approx_le_boundNat (x : RegReal) (k : Nat) :
    RatQ.abs (x.approx k) ≤ RatQ.ofNat (boundNat x) := by
  have h1 : x.approx k = (x.approx k - x.approx 0) + x.approx 0 :=
    (RatQ.sub_add_cancel _ _).symm
  have htri : RatQ.abs (x.approx k) ≤
      RatQ.abs (x.approx k - x.approx 0) + RatQ.abs (x.approx 0) := by
    have h0 := RatQ.abs_add_le (x.approx k - x.approx 0) (x.approx 0)
    rwa [← h1] at h0
  have hreg := x.regular k 0
  have hinvk : RatQ.invNat (k + 1) ≤ RatQ.invNat 1 :=
    RatQ.invNat_le_invNat Nat.zero_lt_one (Nat.succ_le_succ (Nat.zero_le k))
  have hinv1 : RatQ.invNat 1 = 1 := by decide
  have hreg2 : RatQ.abs (x.approx k - x.approx 0) ≤ RatQ.ofNat 2 := by
    have : RatQ.invNat (k + 1) + RatQ.invNat 1 ≤ RatQ.ofNat 2 := by
      have hsum := RatQ.add_le_add_right hinvk (RatQ.invNat 1)
      rw [hinv1] at hsum
      have h11 : (1 : RatQ) + 1 = RatQ.ofNat 2 := by decide
      rwa [h11] at hsum
    exact RatQ.le_trans hreg this
  have hceil : RatQ.abs (x.approx 0) ≤ RatQ.ofNat (RatQ.ceilNat (RatQ.abs (x.approx 0))) :=
    RatQ.ceilNat_ge _
  have hsum := RatQ.add_le_add hreg2 hceil
  unfold boundNat
  rw [RatQ.ofNat_add, RatQ.add_comm]
  exact RatQ.le_trans htri hsum

/-- Computable multiplication of Bishop-regular reals. -/
def mul (x y : RegReal) : RegReal where
  approx := fun n =>
    let B := Nat.max (boundNat x) (boundNat y)
    let idx := 2 * B * (n + 1) - 1
    x.approx idx * y.approx idx
  regular := fun m n => by
    let B := Nat.max (boundNat x) (boundNat y)
    have hBpos : 0 < B := Nat.lt_of_lt_of_le (boundNat_pos x) (Nat.le_max_left _ _)
    have hBx : RatQ.ofNat (boundNat x) ≤ RatQ.ofNat B := RatQ.ofNat_le_ofNat (Nat.le_max_left _ _)
    have hBy : RatQ.ofNat (boundNat y) ≤ RatQ.ofNat B := RatQ.ofNat_le_ofNat (Nat.le_max_right _ _)
    let iM := 2 * B * (m + 1) - 1
    let iN := 2 * B * (n + 1) - 1
    have hiM : iM + 1 = 2 * B * (m + 1) := by
      have : 1 ≤ 2 * B * (m + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hBpos) (Nat.succ_pos m)
      omega
    have hiN : iN + 1 = 2 * B * (n + 1) := by
      have : 1 ≤ 2 * B * (n + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hBpos) (Nat.succ_pos n)
      omega
    change RatQ.abs (x.approx iM * y.approx iM - x.approx iN * y.approx iN) ≤
           RatQ.invNat (m + 1) + RatQ.invNat (n + 1)
    have hsplit : x.approx iM * y.approx iM - x.approx iN * y.approx iN =
        x.approx iM * (y.approx iM - y.approx iN) + (x.approx iM - x.approx iN) * y.approx iN := by
      rw [RatQ.mul_sub, RatQ.sub_mul, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
      rw [RatQ.add_assoc, ← RatQ.add_assoc (-(x.approx iM * y.approx iN)) (x.approx iM * y.approx iN),
          RatQ.neg_add_cancel, RatQ.zero_add]
    rw [hsplit]
    have htri := RatQ.abs_add_le (x.approx iM * (y.approx iM - y.approx iN))
                                 ((x.approx iM - x.approx iN) * y.approx iN)
    rw [RatQ.abs_mul, RatQ.abs_mul] at htri
    have hxB : RatQ.abs (x.approx iM) ≤ RatQ.ofNat B :=
      RatQ.le_trans (abs_approx_le_boundNat x iM) hBx
    have hyB : RatQ.abs (y.approx iN) ≤ RatQ.ofNat B :=
      RatQ.le_trans (abs_approx_le_boundNat y iN) hBy
    have hB0 : 0 ≤ RatQ.ofNat B := RatQ.ofNat_le_ofNat (Nat.zero_le B)
    have hterm1 : RatQ.abs (x.approx iM) * RatQ.abs (y.approx iM - y.approx iN) ≤
        RatQ.ofNat B * (RatQ.invNat (2 * B * (m + 1)) + RatQ.invNat (2 * B * (n + 1))) := by
      have hyr := y.regular iM iN
      rw [hiM, hiN] at hyr
      exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hxB (RatQ.abs_nonneg _))
        (RatQ.mul_le_mul_of_nonneg_left hyr hB0)
    have hterm2 : RatQ.abs (x.approx iM - x.approx iN) * RatQ.abs (y.approx iN) ≤
        RatQ.ofNat B * (RatQ.invNat (2 * B * (m + 1)) + RatQ.invNat (2 * B * (n + 1))) := by
      have hxr := x.regular iM iN
      rw [hiM, hiN] at hxr
      rw [RatQ.mul_comm (RatQ.abs (x.approx iM - x.approx iN))]
      exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hyB (RatQ.abs_nonneg _))
        (RatQ.mul_le_mul_of_nonneg_left hxr hB0)
    have hsum := RatQ.add_le_add hterm1 hterm2
    have h2B : RatQ.ofNat B * (RatQ.invNat (2 * B * (m + 1)) + RatQ.invNat (2 * B * (n + 1))) +
               RatQ.ofNat B * (RatQ.invNat (2 * B * (m + 1)) + RatQ.invNat (2 * B * (n + 1))) =
               RatQ.invNat (m + 1) + RatQ.invNat (n + 1) := by
      rw [← RatQ.add_mul, ← RatQ.ofNat_add]
      have hBB : B + B = 2 * B := by omega
      rw [hBB, RatQ.mul_add]
      rw [RatQ.mul_invNat_mul (by omega : 0 < 2 * B) (Nat.succ_pos m),
          RatQ.mul_invNat_mul (by omega : 0 < 2 * B) (Nat.succ_pos n)]
    rw [h2B] at hsum
    exact RatQ.le_trans htri hsum

theorem mul_comm_equiv (x y : RegReal) : equiv (mul x y) (mul y x) := by
  intro n
  have hmax : Nat.max (boundNat x) (boundNat y) = Nat.max (boundNat y) (boundNat x) :=
    Nat.max_comm _ _
  change RatQ.abs (x.approx (2 * Nat.max (boundNat x) (boundNat y) * (n + 1) - 1) *
                   y.approx (2 * Nat.max (boundNat x) (boundNat y) * (n + 1) - 1) -
                   y.approx (2 * Nat.max (boundNat y) (boundNat x) * (n + 1) - 1) *
                   x.approx (2 * Nat.max (boundNat y) (boundNat x) * (n + 1) - 1)) ≤ _
  rw [hmax, RatQ.mul_comm (y.approx _), RatQ.sub_self, RatQ.abs_zero]
  exact RatQ.mul_nonneg (RatQ.ofNat_le_ofNat (Nat.zero_le 2)) (RatQ.invNat_nonneg (Nat.succ_pos n))

theorem mul_resp_equiv {x1 x2 y1 y2 : RegReal}
    (hx : equiv x1 x2) (hy : equiv y1 y2) : equiv (mul x1 y1) (mul x2 y2) := by
  apply equiv_of_forall_eps
  intro eps heps
  let B1 := Nat.max (boundNat x1) (boundNat y1)
  let B2 := Nat.max (boundNat x2) (boundNat y2)
  let B := Nat.max B1 B2
  have hBpos : 0 < B := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (boundNat_pos x1) (Nat.le_max_left _ _))
    (Nat.le_max_left _ _)
  let M := RatQ.ceilNat (RatQ.ofNat (8 * B) / eps)
  refine ⟨M, ?_⟩
  intro m hm
  let i1 := 2 * B1 * (m + 1) - 1
  let i2 := 2 * B2 * (m + 1) - 1
  have hB1pos : 0 < B1 := Nat.lt_of_lt_of_le (boundNat_pos x1) (Nat.le_max_left _ _)
  have hB2pos : 0 < B2 := Nat.lt_of_lt_of_le (boundNat_pos x2) (Nat.le_max_left _ _)
  have hi1 : i1 + 1 = 2 * B1 * (m + 1) := by
    have : 1 ≤ 2 * B1 * (m + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hB1pos) (Nat.succ_pos m)
    omega
  have hi2 : i2 + 1 = 2 * B2 * (m + 1) := by
    have : 1 ≤ 2 * B2 * (m + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hB2pos) (Nat.succ_pos m)
    omega
  have hmi1 : m + 1 ≤ i1 + 1 := by
    rw [hi1]
    have : 1 ≤ 2 * B1 := by omega
    calc m + 1 = 1 * (m + 1) := (Nat.one_mul _).symm
      _ ≤ (2 * B1) * (m + 1) := Nat.mul_le_mul_right _ this
  have hmi2 : m + 1 ≤ i2 + 1 := by
    rw [hi2]
    have : 1 ≤ 2 * B2 := by omega
    calc m + 1 = 1 * (m + 1) := (Nat.one_mul _).symm
      _ ≤ (2 * B2) * (m + 1) := Nat.mul_le_mul_right _ this
  change RatQ.abs (x1.approx i1 * y1.approx i1 - x2.approx i2 * y2.approx i2) ≤ eps
  have hsplit : x1.approx i1 * y1.approx i1 - x2.approx i2 * y2.approx i2 =
      x1.approx i1 * (y1.approx i1 - y2.approx i2) +
      (x1.approx i1 - x2.approx i2) * y2.approx i2 := by
    rw [RatQ.mul_sub, RatQ.sub_mul, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
    rw [RatQ.add_assoc, ← RatQ.add_assoc (-(x1.approx i1 * y2.approx i2)) (x1.approx i1 * y2.approx i2),
        RatQ.neg_add_cancel, RatQ.zero_add]
  rw [hsplit]
  have htri := RatQ.abs_add_le (x1.approx i1 * (y1.approx i1 - y2.approx i2))
                               ((x1.approx i1 - x2.approx i2) * y2.approx i2)
  rw [RatQ.abs_mul, RatQ.abs_mul] at htri
  have hx1B : RatQ.abs (x1.approx i1) ≤ RatQ.ofNat B :=
    RatQ.le_trans (abs_approx_le_boundNat x1 i1)
      (RatQ.ofNat_le_ofNat (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
  have hy2B : RatQ.abs (y2.approx i2) ≤ RatQ.ofNat B :=
    RatQ.le_trans (abs_approx_le_boundNat y2 i2)
      (RatQ.ofNat_le_ofNat (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  have hdx : RatQ.abs (x1.approx i1 - x2.approx i2) ≤ RatQ.ofNat 4 * RatQ.invNat (m + 1) := by
    have h1 := RatQ.abs_sub_le (x1.approx i1) (x1.approx i2) (x2.approx i2)
    have h2 := RatQ.add_le_add (x1.regular i1 i2) (hx i2)
    have ha := RatQ.invNat_le_invNat (Nat.succ_pos m) hmi1
    have hb := RatQ.invNat_le_invNat (Nat.succ_pos m) hmi2
    have hbound : (RatQ.invNat (i1 + 1) + RatQ.invNat (i2 + 1)) +
        RatQ.ofNat 2 * RatQ.invNat (i2 + 1) ≤ RatQ.ofNat 4 * RatQ.invNat (m + 1) := by
      have hs := RatQ.add_le_add (RatQ.add_le_add ha hb)
        (RatQ.mul_le_mul_of_nonneg_left hb (RatQ.ofNat_le_ofNat (Nat.zero_le 2)))
      have heq4 : (RatQ.invNat (m + 1) + RatQ.invNat (m + 1)) +
          RatQ.ofNat 2 * RatQ.invNat (m + 1) = RatQ.ofNat 4 * RatQ.invNat (m + 1) := by
        have h21 : (RatQ.ofNat 2 : RatQ) = 1 + 1 := by decide
        have h41 : (RatQ.ofNat 4 : RatQ) = (1 + 1) + (1 + 1) := by decide
        rw [h21, h41]; simp only [RatQ.add_mul, RatQ.one_mul]
      rwa [heq4] at hs
    exact RatQ.le_trans (RatQ.le_trans h1 h2) hbound
  have hdy : RatQ.abs (y1.approx i1 - y2.approx i2) ≤ RatQ.ofNat 4 * RatQ.invNat (m + 1) := by
    have h1 := RatQ.abs_sub_le (y1.approx i1) (y1.approx i2) (y2.approx i2)
    have h2 := RatQ.add_le_add (y1.regular i1 i2) (hy i2)
    have ha := RatQ.invNat_le_invNat (Nat.succ_pos m) hmi1
    have hb := RatQ.invNat_le_invNat (Nat.succ_pos m) hmi2
    have hbound : (RatQ.invNat (i1 + 1) + RatQ.invNat (i2 + 1)) +
        RatQ.ofNat 2 * RatQ.invNat (i2 + 1) ≤ RatQ.ofNat 4 * RatQ.invNat (m + 1) := by
      have hs := RatQ.add_le_add (RatQ.add_le_add ha hb)
        (RatQ.mul_le_mul_of_nonneg_left hb (RatQ.ofNat_le_ofNat (Nat.zero_le 2)))
      have heq4 : (RatQ.invNat (m + 1) + RatQ.invNat (m + 1)) +
          RatQ.ofNat 2 * RatQ.invNat (m + 1) = RatQ.ofNat 4 * RatQ.invNat (m + 1) := by
        have h21 : (RatQ.ofNat 2 : RatQ) = 1 + 1 := by decide
        have h41 : (RatQ.ofNat 4 : RatQ) = (1 + 1) + (1 + 1) := by decide
        rw [h21, h41]; simp only [RatQ.add_mul, RatQ.one_mul]
      rwa [heq4] at hs
    exact RatQ.le_trans (RatQ.le_trans h1 h2) hbound
  have hB0 : 0 ≤ RatQ.ofNat B := RatQ.ofNat_le_ofNat (Nat.zero_le B)
  have ht1 : RatQ.abs (x1.approx i1) * RatQ.abs (y1.approx i1 - y2.approx i2) ≤
      RatQ.ofNat B * (RatQ.ofNat 4 * RatQ.invNat (m + 1)) :=
    RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hx1B (RatQ.abs_nonneg _))
      (RatQ.mul_le_mul_of_nonneg_left hdy hB0)
  have ht2 : RatQ.abs (x1.approx i1 - x2.approx i2) * RatQ.abs (y2.approx i2) ≤
      RatQ.ofNat B * (RatQ.ofNat 4 * RatQ.invNat (m + 1)) := by
    rw [RatQ.mul_comm (RatQ.abs (x1.approx i1 - x2.approx i2))]
    exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_right hy2B (RatQ.abs_nonneg _))
      (RatQ.mul_le_mul_of_nonneg_left hdx hB0)
  have h8 : RatQ.ofNat B * (RatQ.ofNat 4 * RatQ.invNat (m + 1)) +
      RatQ.ofNat B * (RatQ.ofNat 4 * RatQ.invNat (m + 1)) =
      RatQ.ofNat (8 * B) * RatQ.invNat (m + 1) := by
    rw [← RatQ.add_mul, ← RatQ.ofNat_add, ← RatQ.mul_assoc, ← RatQ.ofNat_mul]
    have : (B + B) * 4 = 8 * B := by omega
    rw [this]
  have h8le : RatQ.ofNat (8 * B) * RatQ.invNat (m + 1) ≤ eps := by
    have hM : RatQ.ofNat (8 * B) / eps ≤ RatQ.ofNat (m + 1) :=
      RatQ.le_trans (RatQ.ceilNat_ge _) (RatQ.ofNat_le_ofNat (by omega))
    have hmul : RatQ.ofNat (8 * B) ≤ eps * RatQ.ofNat (m + 1) := by
      have := (RatQ.div_le_iff heps).mp hM
      rwa [RatQ.mul_comm] at this
    change RatQ.ofNat (8 * B) / RatQ.ofNat (m + 1) ≤ eps
    exact (RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))).mpr hmul
  exact RatQ.le_trans (RatQ.le_trans htri (by rw [← h8]; exact RatQ.add_le_add ht1 ht2)) h8le

end RegReal

/-- Constructive reals as the quotient CReal = RegReal / RegReal.equiv. -/
def CReal : Type := Quot RegReal.equiv

namespace CReal

private def lift₂ {β : Sort u} (f : RegReal → RegReal → β)
    (h1 : ∀ a b1 b2, RegReal.equiv b1 b2 → f a b1 = f a b2)
    (h2 : ∀ a1 a2 b, RegReal.equiv a1 a2 → f a1 b = f a2 b) : CReal → CReal → β :=
  Quot.lift (fun a => Quot.lift (f a) (h1 a))
    (fun a1 a2 ha => funext fun q => by
      induction q using Quot.ind with | _ b => exact h2 a1 a2 b ha)

def mk (x : RegReal) : CReal := Quot.mk RegReal.equiv x
def ofRat (q : RatQ) : CReal := mk (RegReal.ofRat q)

def neg : CReal → CReal :=
  Quot.lift (fun x => mk (RegReal.neg x))
    (fun _ _ h => Quot.sound (RegReal.neg_resp_equiv h))

def add : CReal → CReal → CReal :=
  lift₂ (fun x y => mk (RegReal.add x y))
    (fun a _ _ hb => Quot.sound (RegReal.add_resp_equiv (RegReal.equiv_refl a) hb))
    (fun _ _ b ha => Quot.sound (RegReal.add_resp_equiv ha (RegReal.equiv_refl b)))

def mul : CReal → CReal → CReal :=
  lift₂ (fun x y => mk (RegReal.mul x y))
    (fun a _ _ hb => Quot.sound (RegReal.mul_resp_equiv (RegReal.equiv_refl a) hb))
    (fun _ _ b ha => Quot.sound (RegReal.mul_resp_equiv ha (RegReal.equiv_refl b)))

theorem add_comm (x y : CReal) : add x y = add y x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  exact Quot.sound (RegReal.add_comm_equiv a b)

theorem add_zero (x : CReal) : add x (ofRat 0) = x := by
  induction x using Quot.ind with | _ a =>
  exact Quot.sound (RegReal.add_zero_equiv a)

theorem add_neg_cancel (x : CReal) : add x (neg x) = ofRat 0 := by
  induction x using Quot.ind with | _ a =>
  exact Quot.sound (RegReal.add_neg_cancel_equiv a)

theorem mul_comm (x y : CReal) : mul x y = mul y x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  exact Quot.sound (RegReal.mul_comm_equiv a b)

end CReal

/-! ### Part 3: Nested Shrinking Interval Towers (`NestedTower` -> `RegReal`) -/

def IsNestedTower (iv : Nat → RatInterval) : Prop :=
  ∀ n : Nat, RatQ.le (iv n).lo (iv (n + 1)).lo ∧ RatQ.le (iv (n + 1)).hi (iv n).hi

/-- Nested shrinking interval tower -> automatically yields a Bishop RegReal. -/
structure NestedTower where
  iv     : Nat → RatInterval
  nested : IsNestedTower iv
  rate   : ∀ n, RatQ.le (iv n).width (RatQ.invNat (n + 1))

namespace NestedTower

theorem nested_le (T : NestedTower) {m n : Nat} (h : m ≤ n) :
    (T.iv m).lo ≤ (T.iv n).lo ∧ (T.iv n).hi ≤ (T.iv m).hi := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    exact ⟨RatQ.le_refl _, RatQ.le_refl _⟩
  | succ k ih =>
    rcases Decidable.em (m ≤ k) with hmk | hmk
    · have h1 := ih hmk
      have h2 := T.nested k
      exact ⟨RatQ.le_trans h1.1 h2.1, RatQ.le_trans h2.2 h1.2⟩
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      exact ⟨RatQ.le_refl _, RatQ.le_refl _⟩

theorem lo_le_hi_any (T : NestedTower) (m n : Nat) : (T.iv m).lo ≤ (T.iv n).hi := by
  rcases Nat.le_total m n with hmn | hnm
  · exact RatQ.le_trans (T.nested_le hmn).1 (T.iv n).valid
  · exact RatQ.le_trans (T.iv m).valid (T.nested_le hnm).2

def toRegReal (T : NestedTower) : RegReal where
  approx := fun n => (T.iv n).lo
  regular := fun m n => by
    change RatQ.abs ((T.iv m).lo - (T.iv n).lo) ≤ RatQ.invNat (m + 1) + RatQ.invNat (n + 1)
    rcases Nat.le_total m n with hmn | hnm
    · have hnes := T.nested_le hmn
      have hlo : (T.iv m).lo ≤ (T.iv n).lo := hnes.1
      have hhi : (T.iv n).lo ≤ (T.iv m).hi := RatQ.le_trans (T.iv n).valid hnes.2
      rw [RatQ.abs_sub_comm, RatQ.abs_sub_of_le hlo]
      have hsub : (T.iv n).lo - (T.iv m).lo ≤ (T.iv m).width :=
        RatQ.sub_le_sub hhi (RatQ.le_refl _)
      have hrate := T.rate m
      have hadd := RatQ.add_le_add_left (RatQ.invNat_nonneg (Nat.succ_pos n)) (RatQ.invNat (m + 1))
      rw [RatQ.add_zero] at hadd
      exact RatQ.le_trans (RatQ.le_trans hsub hrate) hadd
    · have hnes := T.nested_le hnm
      have hlo : (T.iv n).lo ≤ (T.iv m).lo := hnes.1
      have hhi : (T.iv m).lo ≤ (T.iv n).hi := RatQ.le_trans (T.iv m).valid hnes.2
      rw [RatQ.abs_sub_of_le hlo]
      have hsub : (T.iv m).lo - (T.iv n).lo ≤ (T.iv n).width :=
        RatQ.sub_le_sub hhi (RatQ.le_refl _)
      have hrate := T.rate n
      have hadd := RatQ.add_le_add_right (RatQ.invNat_nonneg (Nat.succ_pos m)) (RatQ.invNat (n + 1))
      rw [RatQ.zero_add] at hadd
      exact RatQ.le_trans (RatQ.le_trans hsub hrate) hadd

def toRegRealHi (T : NestedTower) : RegReal where
  approx := fun n => (T.iv n).hi
  regular := fun m n => by
    change RatQ.abs ((T.iv m).hi - (T.iv n).hi) ≤ RatQ.invNat (m + 1) + RatQ.invNat (n + 1)
    rcases Nat.le_total m n with hmn | hnm
    · have hnes := T.nested_le hmn
      have hhi : (T.iv n).hi ≤ (T.iv m).hi := hnes.2
      have hlo : (T.iv m).lo ≤ (T.iv n).hi := RatQ.le_trans hnes.1 (T.iv n).valid
      rw [RatQ.abs_sub_of_le hhi]
      have hsub : (T.iv m).hi - (T.iv n).hi ≤ (T.iv m).width :=
        RatQ.sub_le_sub (RatQ.le_refl _) hlo
      have hrate := T.rate m
      have hadd := RatQ.add_le_add_left (RatQ.invNat_nonneg (Nat.succ_pos n)) (RatQ.invNat (m + 1))
      rw [RatQ.add_zero] at hadd
      exact RatQ.le_trans (RatQ.le_trans hsub hrate) hadd
    · have hnes := T.nested_le hnm
      have hhi : (T.iv m).hi ≤ (T.iv n).hi := hnes.2
      have hlo : (T.iv n).lo ≤ (T.iv m).hi := RatQ.le_trans hnes.1 (T.iv m).valid
      rw [RatQ.abs_sub_comm, RatQ.abs_sub_of_le hhi]
      have hsub : (T.iv n).hi - (T.iv m).hi ≤ (T.iv n).width :=
        RatQ.sub_le_sub (RatQ.le_refl _) hlo
      have hrate := T.rate n
      have hadd := RatQ.add_le_add_right (RatQ.invNat_nonneg (Nat.succ_pos m)) (RatQ.invNat (n + 1))
      rw [RatQ.zero_add] at hadd
      exact RatQ.le_trans (RatQ.le_trans hsub hrate) hadd

theorem toRegReal_equiv_hi (T : NestedTower) : RegReal.equiv T.toRegReal T.toRegRealHi := by
  intro n
  change RatQ.abs ((T.iv n).lo - (T.iv n).hi) ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1)
  rw [RatQ.abs_sub_comm, RatQ.abs_sub_of_le (T.iv n).valid]
  have h1 : RatQ.invNat (n + 1) ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1) := by
    have h2 : (1 : RatQ) ≤ RatQ.ofNat 2 := by decide
    have := RatQ.mul_le_mul_of_nonneg_right h2 (RatQ.invNat_nonneg (Nat.succ_pos n))
    rwa [RatQ.one_mul] at this
  exact RatQ.le_trans (T.rate n) h1

theorem approx_mem (T : NestedTower) {m n : Nat} (h : m ≤ n) :
    (T.iv m).contains (T.toRegReal.approx n) :=
  ⟨(T.nested_le h).1, RatQ.le_trans (T.iv n).valid (T.nested_le h).2⟩

end NestedTower

/-! ### Part 4: Machin rational interval tower -/

/-- j-th Gregory-Madhava-Leibniz arctan term magnitude: x^(2j+1) / (2j+1). -/
def arctanTerm (x : RatQ) (j : Nat) : RatQ :=
  (x ^ (2 * j + 1)) / RatQ.ofNat (2 * j + 1)

def arctanSum (x : RatQ) (m : Nat) : RatQ :=
  RatQ.sumNat m (fun j => if j % 2 = 0 then arctanTerm x j else -(arctanTerm x j))

theorem arctanTerm_pos {x : RatQ} (hx : 0 < x) (j : Nat) : 0 < arctanTerm x j :=
  RatQ.div_pos (RatQ.pow_pos hx (2 * j + 1)) (RatQ.ofNat_pos (by omega))

theorem arctanTerm_nonneg {x : RatQ} (hx : 0 ≤ x) (j : Nat) : 0 ≤ arctanTerm x j :=
  RatQ.div_nonneg (RatQ.pow_nonneg hx (2 * j + 1)) (RatQ.ofNat_pos (by omega))

theorem arctanTerm_decreasing {x : RatQ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (j : Nat) :
    arctanTerm x (j + 1) ≤ arctanTerm x j := by
  unfold arctanTerm
  have hpow : x ^ (2 * (j + 1) + 1) ≤ x ^ (2 * j + 1) := by
    have hexp : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
    rw [hexp, RatQ.pow_add]
    have hx2 : x ^ 2 ≤ 1 := by
      have := RatQ.pow_le_pow hx0 hx1 2
      rwa [RatQ.one_pow] at this
    have := RatQ.mul_le_mul_of_nonneg_left hx2 (RatQ.pow_nonneg hx0 (2 * j + 1))
    rwa [RatQ.mul_one] at this
  have hstep1 : x ^ (2 * (j + 1) + 1) / RatQ.ofNat (2 * (j + 1) + 1) ≤
      x ^ (2 * j + 1) / RatQ.ofNat (2 * (j + 1) + 1) :=
    RatQ.div_le_div_of_nonneg_right hpow (RatQ.ofNat_pos (by omega))
  have hstep2 : x ^ (2 * j + 1) / RatQ.ofNat (2 * (j + 1) + 1) ≤
      x ^ (2 * j + 1) / RatQ.ofNat (2 * j + 1) :=
    RatQ.div_le_div_of_nonneg_left (RatQ.pow_nonneg hx0 _)
      (RatQ.ofNat_pos (by omega)) (RatQ.ofNat_pos (by omega))
      (RatQ.ofNat_le_ofNat (by omega))
  exact RatQ.le_trans hstep1 hstep2

theorem arctanSum_even_succ (x : RatQ) (k : Nat) :
    arctanSum x (2 * k + 1) = arctanSum x (2 * k) + arctanTerm x (2 * k) := by
  unfold arctanSum
  rw [RatQ.sumNat_succ]
  have hmod : (2 * k) % 2 = 0 := by omega
  simp [hmod]

theorem arctanSum_odd_succ (x : RatQ) (k : Nat) :
    arctanSum x (2 * (k + 1)) = arctanSum x (2 * k + 1) - arctanTerm x (2 * k + 1) := by
  have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [heq]
  unfold arctanSum
  rw [RatQ.sumNat_succ]
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  simp [RatQ.sub_eq_add_neg]

/-- Exact alternating-series interval enclosure [S_{2k}(x), S_{2k+1}(x)] for arctan(x). -/
def arctanInterval (x : RatQ) (hx0 : 0 ≤ x) (k : Nat) : RatInterval where
  lo := arctanSum x (2 * k)
  hi := arctanSum x (2 * k + 1)
  valid := by
    rw [arctanSum_even_succ]
    have := RatQ.add_le_add_left (arctanTerm_nonneg hx0 (2 * k)) (arctanSum x (2 * k))
    rwa [RatQ.add_zero] at this

theorem arctanInterval_nested {x : RatQ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    IsNestedTower (arctanInterval x hx0) := by
  intro k
  constructor
  · change arctanSum x (2 * k) ≤ arctanSum x (2 * (k + 1))
    rw [arctanSum_odd_succ, arctanSum_even_succ, RatQ.sub_eq_add_neg, RatQ.add_assoc]
    have hdiff : 0 ≤ arctanTerm x (2 * k) + -(arctanTerm x (2 * k + 1)) :=
      RatQ.sub_nonneg_iff.mpr (arctanTerm_decreasing hx0 hx1 (2 * k))
    have := RatQ.add_le_add_left hdiff (arctanSum x (2 * k))
    rwa [RatQ.add_zero] at this
  · change arctanSum x (2 * (k + 1) + 1) ≤ arctanSum x (2 * k + 1)
    rw [arctanSum_even_succ, arctanSum_odd_succ]
    have hdiff : arctanTerm x (2 * (k + 1)) ≤ arctanTerm x (2 * k + 1) := by
      have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [heq]
      exact arctanTerm_decreasing hx0 hx1 (2 * k + 1)
    have hsub_nonpos : arctanTerm x (2 * (k + 1)) - arctanTerm x (2 * k + 1) ≤ 0 := by
      have := RatQ.sub_le_sub hdiff (RatQ.le_refl (arctanTerm x (2 * k + 1)))
      rwa [RatQ.sub_self] at this
    have hrew : (arctanSum x (2 * k + 1) - arctanTerm x (2 * k + 1)) + arctanTerm x (2 * (k + 1)) =
        arctanSum x (2 * k + 1) + (arctanTerm x (2 * (k + 1)) - arctanTerm x (2 * k + 1)) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.add_comm (-(arctanTerm x (2 * k + 1)))]
    rw [hrew]
    have := RatQ.add_le_add_left hsub_nonpos (arctanSum x (2 * k + 1))
    rwa [RatQ.add_zero] at this

theorem arctanInterval_width {x : RatQ} (hx0 : 0 ≤ x) (k : Nat) :
    (arctanInterval x hx0 k).width = arctanTerm x (2 * k) := by
  unfold RatInterval.width arctanInterval
  change arctanSum x (2 * k + 1) - arctanSum x (2 * k) = arctanTerm x (2 * k)
  rw [arctanSum_even_succ, RatQ.add_comm, RatQ.add_sub_cancel]

/-- Constructive Machin rational pi interval: 16 * arctan(1/5) - 4 * arctan(1/239). -/
def piMachinInterval (k : Nat) : RatInterval :=
  RatInterval.isub
    (RatInterval.iscalePos (RatQ.ofNat 16) (by decide) (arctanInterval (RatQ.mk 1 5) (by decide) k))
    (RatInterval.iscalePos (RatQ.ofNat 4) (by decide) (arctanInterval (RatQ.mk 1 239) (by decide) k))

theorem piMachinInterval_nested : IsNestedTower piMachinInterval := by
  intro k
  have h5 := arctanInterval_nested (x := RatQ.mk 1 5) (by decide) (by decide) k
  have h239 := arctanInterval_nested (x := RatQ.mk 1 239) (by decide) (by decide) k
  have h16 : (0 : RatQ) ≤ RatQ.ofNat 16 := by decide
  have h4 : (0 : RatQ) ≤ RatQ.ofNat 4 := by decide
  constructor
  · exact RatQ.add_le_add
      (RatQ.mul_le_mul_of_nonneg_left h5.1 h16)
      (RatQ.neg_le_neg (RatQ.mul_le_mul_of_nonneg_left h239.2 h4))
  · exact RatQ.add_le_add
      (RatQ.mul_le_mul_of_nonneg_left h5.2 h16)
      (RatQ.neg_le_neg (RatQ.mul_le_mul_of_nonneg_left h239.1 h4))

theorem piMachinInterval_width (k : Nat) :
    (piMachinInterval k).width =
      RatQ.ofNat 16 * arctanTerm (RatQ.mk 1 5) (2 * k) +
      RatQ.ofNat 4 * arctanTerm (RatQ.mk 1 239) (2 * k) := by
  unfold piMachinInterval
  rw [RatInterval.isub_width, RatInterval.iscalePos_width, RatInterval.iscalePos_width,
      arctanInterval_width, arctanInterval_width]

theorem piMachinInterval_rate (n : Nat) :
    (piMachinInterval (n + 1)).width ≤ RatQ.invNat (n + 1) := by
  rw [piMachinInterval_width]
  have h239_le_5 : arctanTerm (RatQ.mk 1 239) (2 * (n + 1)) ≤ arctanTerm (RatQ.mk 1 5) (2 * (n + 1)) := by
    unfold arctanTerm
    have hpow := RatQ.pow_le_pow (by decide : (0 : RatQ) ≤ RatQ.mk 1 239)
      (by decide : RatQ.mk 1 239 ≤ RatQ.mk 1 5) (2 * (2 * (n + 1)) + 1)
    exact RatQ.div_le_div_of_nonneg_right hpow (RatQ.ofNat_pos (by omega))
  have hstep1 : RatQ.ofNat 16 * arctanTerm (RatQ.mk 1 5) (2 * (n + 1)) +
      RatQ.ofNat 4 * arctanTerm (RatQ.mk 1 239) (2 * (n + 1)) ≤
      RatQ.ofNat 20 * arctanTerm (RatQ.mk 1 5) (2 * (n + 1)) := by
    have h := RatQ.add_le_add_left
      (RatQ.mul_le_mul_of_nonneg_left h239_le_5 (by decide : (0 : RatQ) ≤ RatQ.ofNat 4))
      (RatQ.ofNat 16 * arctanTerm (RatQ.mk 1 5) (2 * (n + 1)))
    rw [← RatQ.add_mul] at h
    have h164 : RatQ.ofNat 16 + RatQ.ofNat 4 = RatQ.ofNat 20 := by decide
    rwa [h164] at h
  have hpow5 : (RatQ.mk 1 5) ^ (2 * (2 * (n + 1)) + 1) ≤ (RatQ.mk 1 5) ^ 5 := by
    have hexp : 2 * (2 * (n + 1)) + 1 = 5 + 4 * n := by omega
    rw [hexp, RatQ.pow_add]
    have htail : (RatQ.mk 1 5) ^ (4 * n) ≤ 1 := by
      have := RatQ.pow_le_pow (by decide : (0 : RatQ) ≤ RatQ.mk 1 5)
        (by decide : RatQ.mk 1 5 ≤ 1) (4 * n)
      rwa [RatQ.one_pow] at this
    have := RatQ.mul_le_mul_of_nonneg_left htail (RatQ.pow_nonneg (by decide : (0 : RatQ) ≤ RatQ.mk 1 5) 5)
    rwa [RatQ.mul_one] at this
  have hden : RatQ.ofNat (4 * (n + 1)) ≤ RatQ.ofNat (2 * (2 * (n + 1)) + 1) :=
    RatQ.ofNat_le_ofNat (by omega)
  have hterm : arctanTerm (RatQ.mk 1 5) (2 * (n + 1)) ≤
      ((RatQ.mk 1 5) ^ 5) / RatQ.ofNat (4 * (n + 1)) := by
    unfold arctanTerm
    have ha := RatQ.div_le_div_of_nonneg_right hpow5 (RatQ.ofNat_pos (by omega : 0 < 2 * (2 * (n + 1)) + 1))
    have hb := RatQ.div_le_div_of_nonneg_left (RatQ.pow_nonneg (by decide : (0 : RatQ) ≤ RatQ.mk 1 5) 5)
      (RatQ.ofNat_pos (by omega : 0 < 4 * (n + 1))) (RatQ.ofNat_pos (by omega : 0 < 2 * (2 * (n + 1)) + 1)) hden
    exact RatQ.le_trans ha hb
  have h20 : RatQ.ofNat 20 * (((RatQ.mk 1 5) ^ 5) / RatQ.ofNat (4 * (n + 1))) ≤
      RatQ.invNat (n + 1) := by
    have hrew : RatQ.ofNat 20 * (((RatQ.mk 1 5) ^ 5) / RatQ.ofNat (4 * (n + 1))) =
        (RatQ.ofNat 20 * ((RatQ.mk 1 5) ^ 5) / RatQ.ofNat 4) * RatQ.invNat (n + 1) := by
      unfold RatQ.invNat
      have h4_ne : (RatQ.ofNat 4 : RatQ) ≠ 0 := by decide
      have hn_ne : RatQ.ofNat (n + 1) ≠ 0 := RatQ.ne_of_gt (RatQ.ofNat_pos (Nat.succ_pos n))
      change RatQ.ofNat 20 * (((RatQ.mk 1 5) ^ 5) * RatQ.inv (RatQ.ofNat (4 * (n + 1)))) =
             (RatQ.ofNat 20 * ((RatQ.mk 1 5) ^ 5) * RatQ.inv (RatQ.ofNat 4)) * RatQ.inv (RatQ.ofNat (n + 1))
      rw [RatQ.ofNat_mul, RatQ.inv_mul_rev h4_ne hn_ne, RatQ.mul_comm (RatQ.inv (RatQ.ofNat (n + 1)))]
      simp only [RatQ.mul_assoc]
    rw [hrew]
    have hcoeff : RatQ.ofNat 20 * ((RatQ.mk 1 5) ^ 5) / RatQ.ofNat 4 ≤ 1 := by decide
    have := RatQ.mul_le_mul_of_nonneg_right hcoeff (RatQ.invNat_nonneg (Nat.succ_pos n))
    rwa [RatQ.one_mul] at this
  exact RatQ.le_trans hstep1
    (RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hterm (by decide : (0 : RatQ) ≤ RatQ.ofNat 20)) h20)

/-- Constructive nested shrinking Machin pi tower with rate <= 1/(n+1) for all n. -/
def piMachinTower : NestedTower where
  iv := fun n => piMachinInterval (n + 1)
  nested := fun n => piMachinInterval_nested (n + 1)
  rate := piMachinInterval_rate

/-- Bishop-regular real defined by the Machin interval tower. That it equals the real number
    pi is classical prior art and is not proved in this library. -/
def piCReal : RegReal := piMachinTower.toRegReal

theorem piMachin_k1_bounds :
    RatQ.ofNat 3 < (piMachinInterval 1).lo ∧ (piMachinInterval 1).hi < RatQ.mk 22 7 := by
  constructor <;> decide

/-- Nesting of the Machin tower and the bounds 223/71 < lo, hi < 22/7 at level 2. -/
theorem piMachin_nested_and_archimedes :
    IsNestedTower piMachinInterval ∧
    RatQ.lt (RatQ.mk 223 71) (piMachinInterval 2).lo ∧
    RatQ.lt (piMachinInterval 2).hi (RatQ.mk 22 7) :=
  ⟨piMachinInterval_nested, by decide, by decide⟩

/-- Sharp 5-decimal-digit Machin pi bracket at k = 2: 3.14159 < pi < 3.14160. -/
theorem piMachin_five_digits :
    RatQ.lt (RatQ.mk 314159 100000) (piMachinInterval 2).lo ∧
    RatQ.lt (piMachinInterval 2).hi (RatQ.mk 31416 10000) :=
  ⟨by decide, by decide⟩

theorem piMachinTower_bounds (n : Nat) :
    RatQ.ofNat 3 < (piMachinTower.iv n).lo ∧ (piMachinTower.iv n).hi < RatQ.mk 22 7 := by
  have hnes := piMachinTower.nested_le (Nat.zero_le n)
  have hk1 := piMachin_k1_bounds
  exact ⟨RatQ.lt_of_lt_of_le hk1.1 hnes.1, RatQ.lt_of_le_of_lt hnes.2 hk1.2⟩

theorem piMachinTower_lt_four (n : Nat) : (piMachinTower.iv n).hi < RatQ.ofNat 4 :=
  RatQ.lt_trans (piMachinTower_bounds n).2 (by decide)

theorem piMachinTower_lo_pos (n : Nat) : (0 : RatQ) < (piMachinTower.iv n).lo :=
  RatQ.lt_trans (by decide) (piMachinTower_bounds n).1

/-! ### Part 5: Steklov coupling enclosure and its constructive limit -/

/-- Exact algebraic defect-ratio sandwich over RatQ:
    For 0 < t < 3 and t*(1 - t/3) <= s <= t*(1 - t/3 + 2*t^2/45),
    1 + t/3 <= t/s <= 1 + t/(3 - t). -/
theorem steklov_defect_ratio_sandwich (t s : RatQ)
    (ht_pos : 0 < t) (ht_lt3 : t < RatQ.ofNat 3) (hs_pos : 0 < s)
    (hs_lo : t * (1 - t / RatQ.ofNat 3) ≤ s)
    (hs_hi : s ≤ t * (1 - t / RatQ.ofNat 3 + (RatQ.mk 2 45) * (t * t))) :
    1 + t / RatQ.ofNat 3 ≤ t / s ∧ t / s ≤ 1 + t / (RatQ.ofNat 3 - t) := by
  have h3t_pos : 0 < RatQ.ofNat 3 - t := RatQ.sub_pos_iff.mpr ht_lt3
  constructor
  · -- Lower bound: (1 + t/3) * (1 - t/3 + 2t^2/45) <= 1
    have hprod_id :
        (1 + t / RatQ.ofNat 3) * (1 - t / RatQ.ofNat 3 + (RatQ.mk 2 45) * (t * t)) =
        1 - (RatQ.mk 1 135) * ((t * t) * (RatQ.ofNat 9 - RatQ.ofNat 2 * t)) := by
      have h13 : t / RatQ.ofNat 3 = RatQ.mk 1 3 * t := by
        change t * RatQ.inv (RatQ.ofNat 3) = RatQ.mk 1 3 * t
        have : RatQ.inv (RatQ.ofNat 3) = RatQ.mk 1 3 := by decide
        rw [this, RatQ.mul_comm]
      rw [h13]
      let c13 := RatQ.mk 1 3
      let c245 := RatQ.mk 2 45
      let c1135 := RatQ.mk 1 135
      have hc1 : c13 * c13 = RatQ.mk 1 9 := by decide
      have hc2 : c13 * c245 = RatQ.mk 2 135 := by decide
      have hc3 : RatQ.mk 1 9 - c245 = c1135 * RatQ.ofNat 9 := by decide
      have hc4 : RatQ.mk 2 135 = c1135 * RatQ.ofNat 2 := by decide
      -- Expand LHS: (1 + c13*t)*(1 - c13*t + c245*t^2) = 1 - (1/9 - 2/45)*t^2 + (2/135)*t^3
      have hdiffsq : (1 + c13 * t) * (1 - c13 * t) = 1 - (c13 * c13) * (t * t) := by
        rw [RatQ.add_mul, RatQ.one_mul, RatQ.mul_sub, RatQ.mul_one,
            RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
        have hmid : (1 + -(c13 * t)) + (c13 * t + -((c13 * t) * (c13 * t))) =
            1 + -((c13 * t) * (c13 * t)) := by
          rw [RatQ.add_assoc, ← RatQ.add_assoc (-(c13 * t)) (c13 * t), RatQ.neg_add_cancel, RatQ.zero_add]
        rw [hmid]
        have hmul : (c13 * t) * (c13 * t) = (c13 * c13) * (t * t) := by
          simp only [RatQ.mul_assoc, RatQ.mul_left_comm]
        rw [hmul]
      calc (1 + c13 * t) * (1 - c13 * t + c245 * (t * t))
          = (1 + c13 * t) * (1 - c13 * t) + (1 + c13 * t) * (c245 * (t * t)) := RatQ.mul_add _ _ _
        _ = (1 - RatQ.mk 1 9 * (t * t)) + (c245 * (t * t) + (c13 * c245) * ((t * t) * t)) := by
            rw [hdiffsq, hc1, RatQ.add_mul, RatQ.one_mul]
            congr 2
            simp only [RatQ.mul_assoc, RatQ.mul_left_comm, RatQ.mul_comm]
        _ = 1 - ((RatQ.mk 1 9 - c245) * (t * t) - RatQ.mk 2 135 * ((t * t) * t)) := by
            rw [hc2, RatQ.sub_mul, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
                RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg, RatQ.neg_add, RatQ.neg_neg]
            simp only [RatQ.add_assoc]
        _ = 1 - c1135 * ((t * t) * (RatQ.ofNat 9 - RatQ.ofNat 2 * t)) := by
            rw [hc3, hc4, RatQ.mul_sub, RatQ.mul_sub]
            congr 1
            have ha : c1135 * RatQ.ofNat 9 * (t * t) = c1135 * ((t * t) * RatQ.ofNat 9) := by
              simp only [RatQ.mul_assoc, RatQ.mul_left_comm, RatQ.mul_comm]
            have hb : c1135 * RatQ.ofNat 2 * ((t * t) * t) =
                c1135 * ((t * t) * (RatQ.ofNat 2 * t)) := by
              simp only [RatQ.mul_assoc, RatQ.mul_left_comm, RatQ.mul_comm]
            rw [ha, hb]
    have h9sub : 0 ≤ RatQ.ofNat 9 - RatQ.ofNat 2 * t := by
      have h2t : RatQ.ofNat 2 * t ≤ RatQ.ofNat 9 := by
        have h1 : RatQ.ofNat 2 * t ≤ RatQ.ofNat 2 * RatQ.ofNat 3 :=
          RatQ.mul_le_mul_of_nonneg_left (RatQ.le_of_lt ht_lt3) (by decide)
        exact RatQ.le_trans h1 (by decide)
      exact RatQ.sub_nonneg_iff.mpr h2t
    have hprod_le_one :
        (1 + t / RatQ.ofNat 3) * (1 - t / RatQ.ofNat 3 + (RatQ.mk 2 45) * (t * t)) ≤ 1 := by
      rw [hprod_id]
      have hrem : 0 ≤ (RatQ.mk 1 135) * ((t * t) * (RatQ.ofNat 9 - RatQ.ofNat 2 * t)) :=
        RatQ.mul_nonneg (by decide) (RatQ.mul_nonneg (RatQ.sq_nonneg t) h9sub)
      have := RatQ.sub_le_sub (RatQ.le_refl 1) hrem
      rwa [RatQ.sub_zero] at this
    have hlo_nonneg : 0 ≤ 1 + t / RatQ.ofNat 3 :=
      RatQ.le_trans (by decide : (0 : RatQ) ≤ 1)
        (by have := RatQ.add_le_add_left (RatQ.div_nonneg (RatQ.le_of_lt ht_pos) (by decide : (0 : RatQ) < RatQ.ofNat 3)) 1
            rwa [RatQ.add_zero] at this)
    rw [RatQ.le_div_iff hs_pos]
    calc (1 + t / RatQ.ofNat 3) * s
        ≤ (1 + t / RatQ.ofNat 3) * (t * (1 - t / RatQ.ofNat 3 + (RatQ.mk 2 45) * (t * t))) :=
          RatQ.mul_le_mul_of_nonneg_left hs_hi hlo_nonneg
      _ = t * ((1 + t / RatQ.ofNat 3) * (1 - t / RatQ.ofNat 3 + (RatQ.mk 2 45) * (t * t))) := by
          simp only [RatQ.mul_left_comm]
      _ ≤ t * 1 := RatQ.mul_le_mul_of_nonneg_left hprod_le_one (RatQ.le_of_lt ht_pos)
      _ = t := RatQ.mul_one t
  · -- Upper bound: t / s <= 1 + t / (3 - t) = 3 / (3 - t)
    have hhi_eq : 1 + t / (RatQ.ofNat 3 - t) = RatQ.ofNat 3 / (RatQ.ofNat 3 - t) := by
      have hne := RatQ.ne_of_gt h3t_pos
      calc 1 + t / (RatQ.ofNat 3 - t)
          = (RatQ.ofNat 3 - t) / (RatQ.ofNat 3 - t) + t / (RatQ.ofNat 3 - t) := by
              rw [RatQ.div_self hne]
        _ = ((RatQ.ofNat 3 - t) + t) / (RatQ.ofNat 3 - t) := RatQ.div_add_div_same _ _ _
        _ = RatQ.ofNat 3 / (RatQ.ofNat 3 - t) := by rw [RatQ.sub_add_cancel]
    have hfac : 1 - t / RatQ.ofNat 3 = (RatQ.ofNat 3 - t) / RatQ.ofNat 3 := by
      have h3ne : (RatQ.ofNat 3 : RatQ) ≠ 0 := by decide
      calc 1 - t / RatQ.ofNat 3
          = RatQ.ofNat 3 / RatQ.ofNat 3 - t / RatQ.ofNat 3 := by rw [RatQ.div_self h3ne]
        _ = (RatQ.ofNat 3 - t) / RatQ.ofNat 3 := RatQ.div_sub_div_same _ _ _
    rw [hhi_eq, RatQ.div_le_iff hs_pos, RatQ.div_mul_eq_mul_div, RatQ.le_div_iff h3t_pos]
    rw [hfac, RatQ.mul_div_assoc] at hs_lo
    have h3pos : (0 : RatQ) < RatQ.ofNat 3 := by decide
    have := (RatQ.div_le_iff h3pos).mp hs_lo
    rwa [RatQ.mul_comm s (RatQ.ofNat 3)] at this

/-- Rational interval [2/(pi_hi^2 d^2), 2/(pi_lo^2 d^2)] built from the Machin interval at level k. -/
def rieszLimitInterval (d : Nat) (hd : 1 ≤ d) (k : Nat) : RatInterval where
  lo := RatQ.ofNat 2 / (((piMachinTower.iv k).hi * (piMachinTower.iv k).hi) *
        (RatQ.ofNat d * RatQ.ofNat d))
  hi := RatQ.ofNat 2 / (((piMachinTower.iv k).lo * (piMachinTower.iv k).lo) *
        (RatQ.ofNat d * RatQ.ofNat d))
  valid := by
    have hlo_pos := piMachinTower_lo_pos k
    have hhi_pos := RatQ.lt_of_lt_of_le hlo_pos (piMachinTower.iv k).valid
    have hd_pos : (0 : RatQ) < RatQ.ofNat d := RatQ.ofNat_pos (by omega)
    have hsq_le : (piMachinTower.iv k).lo * (piMachinTower.iv k).lo ≤
        (piMachinTower.iv k).hi * (piMachinTower.iv k).hi :=
      RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left (piMachinTower.iv k).valid (RatQ.le_of_lt hlo_pos))
        (RatQ.mul_le_mul_of_nonneg_right (piMachinTower.iv k).valid (RatQ.le_of_lt hhi_pos))
    exact RatQ.div_le_div_of_nonneg_left (by decide)
      (RatQ.mul_pos (RatQ.mul_pos hlo_pos hlo_pos) (RatQ.mul_pos hd_pos hd_pos))
      (RatQ.mul_pos (RatQ.mul_pos hhi_pos hhi_pos) (RatQ.mul_pos hd_pos hd_pos))
      (RatQ.mul_le_mul_of_nonneg_right hsq_le (RatQ.sq_nonneg (RatQ.ofNat d)))

theorem rieszLimitInterval_nested (d : Nat) (hd : 1 ≤ d) :
    IsNestedTower (rieszLimitInterval d hd) := by
  intro k
  have hnes := piMachinTower.nested k
  have hd_pos : (0 : RatQ) < RatQ.ofNat d := RatQ.ofNat_pos (by omega)
  have hlo0 := piMachinTower_lo_pos k
  have hlo1 := piMachinTower_lo_pos (k + 1)
  have hhi0 := RatQ.lt_of_lt_of_le hlo0 (piMachinTower.iv k).valid
  have hhi1 := RatQ.lt_of_lt_of_le hlo1 (piMachinTower.iv (k + 1)).valid
  constructor
  · have hsq : (piMachinTower.iv (k + 1)).hi * (piMachinTower.iv (k + 1)).hi ≤
        (piMachinTower.iv k).hi * (piMachinTower.iv k).hi :=
      RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hnes.2 (RatQ.le_of_lt hhi1))
        (RatQ.mul_le_mul_of_nonneg_right hnes.2 (RatQ.le_of_lt hhi0))
    exact RatQ.div_le_div_of_nonneg_left (by decide)
      (RatQ.mul_pos (RatQ.mul_pos hhi1 hhi1) (RatQ.mul_pos hd_pos hd_pos))
      (RatQ.mul_pos (RatQ.mul_pos hhi0 hhi0) (RatQ.mul_pos hd_pos hd_pos))
      (RatQ.mul_le_mul_of_nonneg_right hsq (RatQ.sq_nonneg (RatQ.ofNat d)))
  · have hsq : (piMachinTower.iv k).lo * (piMachinTower.iv k).lo ≤
        (piMachinTower.iv (k + 1)).lo * (piMachinTower.iv (k + 1)).lo :=
      RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hnes.1 (RatQ.le_of_lt hlo0))
        (RatQ.mul_le_mul_of_nonneg_right hnes.1 (RatQ.le_of_lt hlo1))
    exact RatQ.div_le_div_of_nonneg_left (by decide)
      (RatQ.mul_pos (RatQ.mul_pos hlo0 hlo0) (RatQ.mul_pos hd_pos hd_pos))
      (RatQ.mul_pos (RatQ.mul_pos hlo1 hlo1) (RatQ.mul_pos hd_pos hd_pos))
      (RatQ.mul_le_mul_of_nonneg_right hsq (RatQ.sq_nonneg (RatQ.ofNat d)))

theorem rieszLimitInterval_rate (d : Nat) (hd : 1 ≤ d) (k : Nat) :
    (rieszLimitInterval d hd k).width ≤ RatQ.invNat (k + 1) := by
  let a := (piMachinTower.iv k).lo
  let b := (piMachinTower.iv k).hi
  let dd := RatQ.ofNat d * RatQ.ofNat d
  have ha3 : RatQ.ofNat 3 < a := (piMachinTower_bounds k).1
  have hb4 : b < RatQ.ofNat 4 := piMachinTower_lt_four k
  have hab : a ≤ b := (piMachinTower.iv k).valid
  have ha_pos : 0 < a := RatQ.lt_trans (by decide) ha3
  have hb_pos : 0 < b := RatQ.lt_of_lt_of_le ha_pos hab
  have hd_ge1 : (1 : RatQ) ≤ RatQ.ofNat d := RatQ.ofNat_le_ofNat hd
  have hdd_ge1 : (1 : RatQ) ≤ dd := by
    have := RatQ.mul_le_mul_of_nonneg_left hd_ge1 (by decide : (0 : RatQ) ≤ 1)
    have h2 := RatQ.mul_le_mul_of_nonneg_right hd_ge1 (RatQ.le_trans (by decide) hd_ge1)
    rw [RatQ.one_mul] at this
    exact RatQ.le_trans this h2
  have hdd_pos : 0 < dd := RatQ.lt_of_lt_of_le (by decide) hdd_ge1
  have ha2_ne : a * a * dd ≠ 0 := RatQ.ne_of_gt (RatQ.mul_pos (RatQ.mul_pos ha_pos ha_pos) hdd_pos)
  have hb2_ne : b * b * dd ≠ 0 := RatQ.ne_of_gt (RatQ.mul_pos (RatQ.mul_pos hb_pos hb_pos) hdd_pos)
  have hw_eq : (rieszLimitInterval d hd k).width =
      (RatQ.ofNat 2 * ((b - a) * (b + a))) / ((a * a) * (b * b) * dd) := by
    change RatQ.ofNat 2 / (a * a * dd) - RatQ.ofNat 2 / (b * b * dd) = _
    have hbb_ne : b * b ≠ 0 := RatQ.ne_of_gt (RatQ.mul_pos hb_pos hb_pos)
    have haa_ne : a * a ≠ 0 := RatQ.ne_of_gt (RatQ.mul_pos ha_pos ha_pos)
    have h1 : RatQ.ofNat 2 / (a * a * dd) =
        (RatQ.ofNat 2 * (b * b)) / ((a * a) * (b * b) * dd) := by
      calc RatQ.ofNat 2 / (a * a * dd)
          = (RatQ.ofNat 2 / (a * a * dd)) * ((b * b) / (b * b)) := by rw [RatQ.div_self hbb_ne, RatQ.mul_one]
        _ = (RatQ.ofNat 2 * (b * b)) / ((a * a * dd) * (b * b)) := RatQ.div_mul_div _ _ _ _ ha2_ne hbb_ne
        _ = (RatQ.ofNat 2 * (b * b)) / ((a * a) * (b * b) * dd) := by
            congr 1; simp only [RatQ.mul_left_comm, RatQ.mul_comm]
    have h2 : RatQ.ofNat 2 / (b * b * dd) =
        (RatQ.ofNat 2 * (a * a)) / ((a * a) * (b * b) * dd) := by
      calc RatQ.ofNat 2 / (b * b * dd)
          = (RatQ.ofNat 2 / (b * b * dd)) * ((a * a) / (a * a)) := by rw [RatQ.div_self haa_ne, RatQ.mul_one]
        _ = (RatQ.ofNat 2 * (a * a)) / ((b * b * dd) * (a * a)) := RatQ.div_mul_div _ _ _ _ hb2_ne haa_ne
        _ = (RatQ.ofNat 2 * (a * a)) / ((a * a) * (b * b) * dd) := by
            congr 1; simp only [RatQ.mul_left_comm, RatQ.mul_comm]
    rw [h1, h2, RatQ.div_sub_div_same, ← RatQ.mul_sub]
    congr 2
    rw [RatQ.sub_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_comm a b,
        RatQ.sub_eq_add_neg (b * b + b * a), RatQ.neg_add,
        RatQ.add_assoc (b * b), ← RatQ.add_assoc (b * a) (-(b * a)),
        RatQ.add_neg_cancel, RatQ.zero_add, ← RatQ.sub_eq_add_neg]
  rw [hw_eq]
  have hba_le : b - a ≤ RatQ.invNat (k + 1) := piMachinTower.rate k
  have hba_nn : 0 ≤ b - a := RatQ.sub_nonneg_iff.mpr hab
  have hsum_le8 : b + a ≤ RatQ.ofNat 8 := by
    have ha4 : a ≤ RatQ.ofNat 4 := RatQ.le_of_lt (RatQ.lt_of_le_of_lt hab hb4)
    have h8 : RatQ.ofNat 4 + RatQ.ofNat 4 = RatQ.ofNat 8 := by decide
    rw [← h8]
    exact RatQ.add_le_add (RatQ.le_of_lt hb4) ha4
  have hnum_le : RatQ.ofNat 2 * ((b - a) * (b + a)) ≤ RatQ.ofNat 16 * RatQ.invNat (k + 1) := by
    have h1 : (b - a) * (b + a) ≤ RatQ.invNat (k + 1) * RatQ.ofNat 8 :=
      RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hsum_le8 hba_nn)
        (RatQ.mul_le_mul_of_nonneg_right hba_le (by decide))
    have h2 := RatQ.mul_le_mul_of_nonneg_left h1 (by decide : (0 : RatQ) ≤ RatQ.ofNat 2)
    have hr : RatQ.ofNat 2 * (RatQ.invNat (k + 1) * RatQ.ofNat 8) =
        RatQ.ofNat 16 * RatQ.invNat (k + 1) := by
      have : RatQ.ofNat 2 * RatQ.ofNat 8 = RatQ.ofNat 16 := by decide
      rw [← this, RatQ.mul_comm (RatQ.invNat (k + 1)), RatQ.mul_assoc]
    rwa [hr] at h2
  have hden_ge81 : RatQ.ofNat 81 ≤ (a * a) * (b * b) * dd := by
    have ha9 : RatQ.ofNat 9 ≤ a * a := by
      have h33 : RatQ.ofNat 3 * RatQ.ofNat 3 = RatQ.ofNat 9 := by decide
      rw [← h33]
      exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left (RatQ.le_of_lt ha3) (by decide))
        (RatQ.mul_le_mul_of_nonneg_right (RatQ.le_of_lt ha3) (RatQ.le_of_lt ha_pos))
    have hb9 : RatQ.ofNat 9 ≤ b * b :=
      RatQ.le_trans ha9 (RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hab (RatQ.le_of_lt ha_pos))
        (RatQ.mul_le_mul_of_nonneg_right hab (RatQ.le_of_lt hb_pos)))
    have h81 : RatQ.ofNat 81 ≤ (a * a) * (b * b) := by
      have h99 : RatQ.ofNat 9 * RatQ.ofNat 9 = RatQ.ofNat 81 := by decide
      rw [← h99]
      exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left hb9 (by decide))
        (RatQ.mul_le_mul_of_nonneg_right ha9 (RatQ.sq_nonneg b))
    have h1 := RatQ.mul_le_mul_of_nonneg_left hdd_ge1 (RatQ.le_trans (by decide) h81)
    rw [RatQ.mul_one] at h1
    exact RatQ.le_trans h81 h1
  have hden_pos : 0 < (a * a) * (b * b) * dd := RatQ.lt_of_lt_of_le (by decide) hden_ge81
  have hstep1 := RatQ.div_le_div_of_nonneg_right hnum_le hden_pos
  have hstep2 := RatQ.div_le_div_of_nonneg_left
    (RatQ.mul_nonneg (by decide : (0 : RatQ) ≤ RatQ.ofNat 16) (RatQ.invNat_nonneg (Nat.succ_pos k)))
    (by decide : (0 : RatQ) < RatQ.ofNat 81) hden_pos hden_ge81
  have hstep3 : (RatQ.ofNat 16 * RatQ.invNat (k + 1)) / RatQ.ofNat 81 ≤ RatQ.invNat (k + 1) := by
    rw [← RatQ.div_mul_eq_mul_div, RatQ.mul_comm (RatQ.ofNat 16 / RatQ.ofNat 81)]
    have h1681 : RatQ.ofNat 16 / RatQ.ofNat 81 ≤ 1 := by decide
    have := RatQ.mul_le_mul_of_nonneg_left h1681 (RatQ.invNat_nonneg (Nat.succ_pos k))
    rwa [RatQ.mul_one] at this
  exact RatQ.le_trans (RatQ.le_trans hstep1 hstep2) hstep3

def rieszLimitTower (d : Nat) (hd : 1 ≤ d) : NestedTower where
  iv := rieszLimitInterval d hd
  nested := rieszLimitInterval_nested d hd
  rate := rieszLimitInterval_rate d hd

def rieszLimitCReal (d : Nat) (hd : 1 ≤ d) : RegReal :=
  (rieszLimitTower d hd).toRegReal

theorem thetaHi_sq_lt_one (d N k : Nat) (hd : 1 ≤ d) (hN : 4 * d ≤ N) :
    let thHi := (piMachinTower.iv k).hi * RatQ.ofNat d / RatQ.ofNat N
    thHi * thHi < 1 := by
  intro thHi
  have hNpos : (0 : RatQ) < RatQ.ofNat N := RatQ.ofNat_pos (by omega)
  have hdpos : (0 : RatQ) < RatQ.ofNat d := RatQ.ofNat_pos (by omega)
  have hpi4 : (piMachinTower.iv k).hi < RatQ.ofNat 4 := piMachinTower_lt_four k
  have hpi0 : 0 < (piMachinTower.iv k).hi :=
    RatQ.lt_of_lt_of_le (piMachinTower_lo_pos k) (piMachinTower.iv k).valid
  have hth0 : 0 < thHi := RatQ.div_pos (RatQ.mul_pos hpi0 hdpos) hNpos
  have hth1 : thHi < 1 := by
    unfold thHi
    rw [RatQ.div_lt_iff hNpos, RatQ.one_mul]
    have h1 : (piMachinTower.iv k).hi * RatQ.ofNat d < RatQ.ofNat 4 * RatQ.ofNat d :=
      RatQ.mul_lt_mul_of_pos_right hpi4 hdpos
    have h2 : RatQ.ofNat 4 * RatQ.ofNat d ≤ RatQ.ofNat N := by
      rw [← RatQ.ofNat_mul]; exact RatQ.ofNat_le_ofNat hN
    exact RatQ.lt_of_lt_of_le h1 h2
  have hsq := RatQ.mul_lt_mul_of_pos_left hth1 hth0
  rw [RatQ.mul_one] at hsq
  exact RatQ.lt_trans hsq hth1

/-- Rational interval for the normalized Steklov coupling
    g_d(N) = 2 / (N^2 * sin^2(pi*d/N)) = (2 / (pi^2 d^2)) * (theta^2 / sin^2(theta)),
    built from the defect sandwich [1 + t/3, 1 + t/(3-t)] and the Machin interval.
    `steklovCouplingAt_mem` (in ContinuumCore.SinEnclosure) proves that it contains
    2 / (N^2 * S_n(p*d/N)^2) for every rational p in the Machin interval and every
    Maclaurin order n >= 2. -/
def steklovCouplingInterval (d N k : Nat) (hd : 1 ≤ d) (hN : 4 * d ≤ N) : RatInterval :=
  let piIv := piMachinTower.iv k
  let thLo := piIv.lo * RatQ.ofNat d / RatQ.ofNat N
  let thHi := piIv.hi * RatQ.ofNat d / RatQ.ofNat N
  let tLo := thLo * thLo
  let tHi := thHi * thHi
  let hNpos : (0 : RatQ) < RatQ.ofNat N := RatQ.ofNat_pos (by omega)
  let hdpos : (0 : RatQ) < RatQ.ofNat d := RatQ.ofNat_pos (by omega)
  let hthLo_nn : 0 ≤ thLo := RatQ.div_nonneg
    (RatQ.mul_nonneg (RatQ.le_of_lt (piMachinTower_lo_pos k)) (RatQ.le_of_lt hdpos)) hNpos
  let hth_le : thLo ≤ thHi := RatQ.div_le_div_of_nonneg_right
    (RatQ.mul_le_mul_of_nonneg_right piIv.valid (RatQ.le_of_lt hdpos)) hNpos
  let ht_le : tLo ≤ tHi := RatQ.le_trans
    (RatQ.mul_le_mul_of_nonneg_left hth_le hthLo_nn)
    (RatQ.mul_le_mul_of_nonneg_right hth_le (RatQ.le_trans hthLo_nn hth_le))
  let htHi_lt1 : tHi < 1 := thetaHi_sq_lt_one d N k hd hN
  let h3sub_pos : 0 < RatQ.ofNat 3 - tHi :=
    RatQ.sub_pos_iff.mpr (RatQ.lt_trans htHi_lt1 (by decide))
  let h3sub_le3 : RatQ.ofNat 3 - tHi ≤ RatQ.ofNat 3 := by
    have := RatQ.sub_le_sub (RatQ.le_refl (RatQ.ofNat 3)) (RatQ.sq_nonneg thHi)
    rwa [RatQ.sub_zero] at this
  let defectIv : RatInterval :=
    ⟨1 + tLo / RatQ.ofNat 3, 1 + tHi / (RatQ.ofNat 3 - tHi),
     RatQ.add_le_add_left
       (RatQ.le_trans
         (RatQ.div_le_div_of_nonneg_right ht_le (by decide : (0 : RatQ) < RatQ.ofNat 3))
         (RatQ.div_le_div_of_nonneg_left (RatQ.sq_nonneg thHi) h3sub_pos (by decide) h3sub_le3)) 1⟩
  let rIv := rieszLimitInterval d hd k
  let hrLo_nn : 0 ≤ rIv.lo := by
    have hhi_pos := RatQ.lt_of_lt_of_le (piMachinTower_lo_pos k) piIv.valid
    exact RatQ.div_nonneg (by decide)
      (RatQ.mul_pos (RatQ.mul_pos hhi_pos hhi_pos) (RatQ.mul_pos hdpos hdpos))
  let hdLo_nn : 0 ≤ defectIv.lo := by
    have h1 := RatQ.add_le_add_left (RatQ.div_nonneg (RatQ.sq_nonneg thLo) (by decide : (0 : RatQ) < RatQ.ofNat 3)) 1
    rw [RatQ.add_zero] at h1
    exact RatQ.le_trans (by decide : (0 : RatQ) ≤ 1) h1
  RatInterval.imulPos rIv defectIv hrLo_nn hdLo_nn

def rieszLimitApprox (d k : Nat) : RatQ :=
  if hd : 1 ≤ d then (rieszLimitInterval d hd k).lo else 0

def steklovCouplingApprox (d N k : Nat) : RatQ :=
  if h : 1 ≤ d ∧ 4 * d ≤ N then (steklovCouplingInterval d N k h.1 h.2).hi else 0

theorem steklov_interval_above_rieszLo (d N k : Nat) (hd : 1 ≤ d) (hN : 4 * d ≤ N) :
    (rieszLimitInterval d hd k).lo ≤ (steklovCouplingInterval d N k hd hN).lo := by
  unfold steklovCouplingInterval RatInterval.imulPos
  dsimp only
  have h1 : (1 : RatQ) ≤ 1 + ((piMachinTower.iv k).lo * RatQ.ofNat d / RatQ.ofNat N) *
      ((piMachinTower.iv k).lo * RatQ.ofNat d / RatQ.ofNat N) / RatQ.ofNat 3 := by
    have := RatQ.add_le_add_left
      (RatQ.div_nonneg (RatQ.sq_nonneg ((piMachinTower.iv k).lo * RatQ.ofNat d / RatQ.ofNat N))
        (by decide : (0 : RatQ) < RatQ.ofNat 3)) 1
    rwa [RatQ.add_zero] at this
  have hrLo_nn : 0 ≤ (rieszLimitInterval d hd k).lo := by
    have hhi_pos := RatQ.lt_of_lt_of_le (piMachinTower_lo_pos k) (piMachinTower.iv k).valid
    have hdpos : (0 : RatQ) < RatQ.ofNat d := RatQ.ofNat_pos (by omega)
    exact RatQ.div_nonneg (by decide)
      (RatQ.mul_pos (RatQ.mul_pos hhi_pos hhi_pos) (RatQ.mul_pos hdpos hdpos))
  have := RatQ.mul_le_mul_of_nonneg_left h1 hrLo_nn
  rwa [RatQ.mul_one] at this

theorem steklov_interval_hi_minus_rieszLo (d N k : Nat) (hd : 1 ≤ d) (hN : 4 * d ≤ N) :
    (steklovCouplingInterval d N k hd hN).hi - (rieszLimitInterval d hd k).lo ≤
      RatQ.invNat (k + 1) + RatQ.ofNat 2 * RatQ.invNat N := by
  let piLo := (piMachinTower.iv k).lo
  let piHi := (piMachinTower.iv k).hi
  let thHi := piHi * RatQ.ofNat d / RatQ.ofNat N
  let tHi := thHi * thHi
  let rLo := (rieszLimitInterval d hd k).lo
  let rHi := (rieszLimitInterval d hd k).hi
  have hsplit : (steklovCouplingInterval d N k hd hN).hi - rLo =
      (rHi - rLo) + rHi * (tHi / (RatQ.ofNat 3 - tHi)) := by
    change rHi * (1 + tHi / (RatQ.ofNat 3 - tHi)) - rLo =
           (rHi - rLo) + rHi * (tHi / (RatQ.ofNat 3 - tHi))
    rw [RatQ.mul_add, RatQ.mul_one,
        RatQ.sub_eq_add_neg (rHi + rHi * (tHi / (RatQ.ofNat 3 - tHi))),
        RatQ.sub_eq_add_neg rHi,
        RatQ.add_assoc, RatQ.add_comm (rHi * (tHi / (RatQ.ofNat 3 - tHi))) (-rLo),
        ← RatQ.add_assoc]
  rw [hsplit]
  have hw := rieszLimitInterval_rate d hd k
  have hpiLo_pos := piMachinTower_lo_pos k
  have hpiHi_pos := RatQ.lt_of_lt_of_le hpiLo_pos (piMachinTower.iv k).valid
  have hd_pos : (0 : RatQ) < RatQ.ofNat d := RatQ.ofNat_pos (by omega)
  have hN_pos : (0 : RatQ) < RatQ.ofNat N := RatQ.ofNat_pos (by omega)
  have hrHi_nn : 0 ≤ rHi := RatQ.div_nonneg (by decide)
    (RatQ.mul_pos (RatQ.mul_pos hpiLo_pos hpiLo_pos) (RatQ.mul_pos hd_pos hd_pos))
  have htHi_lt1 : tHi < 1 := thetaHi_sq_lt_one d N k hd hN
  have h2lt : RatQ.ofNat 2 < RatQ.ofNat 3 - tHi := by
    have h32 : RatQ.ofNat 3 - 1 = RatQ.ofNat 2 := by decide
    rw [← h32]
    exact RatQ.add_lt_add_left (RatQ.neg_lt_neg htHi_lt1) (RatQ.ofNat 3)
  have hfrac_le : tHi / (RatQ.ofNat 3 - tHi) ≤ tHi / RatQ.ofNat 2 :=
    RatQ.div_le_div_of_nonneg_left (RatQ.sq_nonneg thHi) (by decide)
      (RatQ.lt_trans (by decide) h2lt) (RatQ.le_of_lt h2lt)
  have hcancel : rHi * (tHi / RatQ.ofNat 2) =
      ((piHi * piHi) / (piLo * piLo)) * (RatQ.invNat N * RatQ.invNat N) := by
    have hd2_ne : RatQ.ofNat d * RatQ.ofNat d ≠ 0 :=
      RatQ.ne_of_gt (RatQ.mul_pos hd_pos hd_pos)
    have h2_ne : (RatQ.ofNat 2 : RatQ) ≠ 0 := by decide
    have hpiLo2_ne : piLo * piLo ≠ 0 := RatQ.ne_of_gt (RatQ.mul_pos hpiLo_pos hpiLo_pos)
    have hN_ne : RatQ.ofNat N ≠ 0 := RatQ.ne_of_gt hN_pos
    have htHi_eq : tHi = (piHi * piHi) * (RatQ.ofNat d * RatQ.ofNat d) *
        (RatQ.invNat N * RatQ.invNat N) := by
      change (piHi * RatQ.ofNat d * RatQ.inv (RatQ.ofNat N)) *
             (piHi * RatQ.ofNat d * RatQ.inv (RatQ.ofNat N)) = _
      unfold RatQ.invNat
      simp only [RatQ.mul_assoc, RatQ.mul_left_comm]
    change (RatQ.ofNat 2 * RatQ.inv ((piLo * piLo) * (RatQ.ofNat d * RatQ.ofNat d))) *
           (tHi * RatQ.inv (RatQ.ofNat 2)) =
           ((piHi * piHi) * RatQ.inv (piLo * piLo)) * (RatQ.invNat N * RatQ.invNat N)
    rw [htHi_eq, RatQ.inv_mul_rev hpiLo2_ne hd2_ne]
    calc (RatQ.ofNat 2 * (RatQ.inv (RatQ.ofNat d * RatQ.ofNat d) * RatQ.inv (piLo * piLo))) *
           ((piHi * piHi) * (RatQ.ofNat d * RatQ.ofNat d) * (RatQ.invNat N * RatQ.invNat N) * RatQ.inv (RatQ.ofNat 2))
        = (RatQ.ofNat 2 * RatQ.inv (RatQ.ofNat 2)) *
          ((RatQ.ofNat d * RatQ.ofNat d) * RatQ.inv (RatQ.ofNat d * RatQ.ofNat d)) *
          (((piHi * piHi) * RatQ.inv (piLo * piLo)) * (RatQ.invNat N * RatQ.invNat N)) := by
            simp only [RatQ.mul_assoc, RatQ.mul_left_comm, RatQ.mul_comm]
      _ = 1 * 1 * (((piHi * piHi) * RatQ.inv (piLo * piLo)) * (RatQ.invNat N * RatQ.invNat N)) := by
            rw [RatQ.mul_inv_cancel h2_ne, RatQ.mul_inv_cancel hd2_ne]
      _ = ((piHi * piHi) * RatQ.inv (piLo * piLo)) * (RatQ.invNat N * RatQ.invNat N) := by
            rw [RatQ.one_mul, RatQ.one_mul]
  have hratio_le2 : (piHi * piHi) / (piLo * piLo) ≤ RatQ.ofNat 2 := by
    have hpiHi_le4 : piHi * piHi ≤ RatQ.ofNat 16 := by
      have h4 := RatQ.le_of_lt (piMachinTower_lt_four k)
      have h16 : RatQ.ofNat 4 * RatQ.ofNat 4 = RatQ.ofNat 16 := by decide
      rw [← h16]
      exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left h4 (RatQ.le_of_lt hpiHi_pos))
        (RatQ.mul_le_mul_of_nonneg_right h4 (by decide))
    have hpiLo_ge9 : RatQ.ofNat 9 ≤ piLo * piLo := by
      have h3 := RatQ.le_of_lt (piMachinTower_bounds k).1
      have h9 : RatQ.ofNat 3 * RatQ.ofNat 3 = RatQ.ofNat 9 := by decide
      rw [← h9]
      exact RatQ.le_trans (RatQ.mul_le_mul_of_nonneg_left h3 (by decide))
        (RatQ.mul_le_mul_of_nonneg_right h3 (RatQ.le_of_lt hpiLo_pos))
    have h1 := RatQ.div_le_div_of_nonneg_right hpiHi_le4 (RatQ.mul_pos hpiLo_pos hpiLo_pos)
    have h2 := RatQ.div_le_div_of_nonneg_left (by decide : (0 : RatQ) ≤ RatQ.ofNat 16)
      (by decide : (0 : RatQ) < RatQ.ofNat 9)
      (RatQ.mul_pos hpiLo_pos hpiLo_pos) hpiLo_ge9
    exact RatQ.le_trans (RatQ.le_trans h1 h2) (by decide : RatQ.ofNat 16 / RatQ.ofNat 9 ≤ RatQ.ofNat 2)
  have hinvN_sq : RatQ.invNat N * RatQ.invNat N ≤ RatQ.invNat N := by
    have hle1 : RatQ.invNat N ≤ 1 := by
      have h1 := RatQ.invNat_le_invNat Nat.zero_lt_one (by omega : 1 ≤ N)
      have heq1 : RatQ.invNat 1 = 1 := by decide
      rwa [heq1] at h1
    have := RatQ.mul_le_mul_of_nonneg_right hle1 (RatQ.invNat_nonneg (by omega : 0 < N))
    rwa [RatQ.one_mul] at this
  have htail : rHi * (tHi / (RatQ.ofNat 3 - tHi)) ≤ RatQ.ofNat 2 * RatQ.invNat N := by
    calc rHi * (tHi / (RatQ.ofNat 3 - tHi))
        ≤ rHi * (tHi / RatQ.ofNat 2) := RatQ.mul_le_mul_of_nonneg_left hfrac_le hrHi_nn
      _ = ((piHi * piHi) / (piLo * piLo)) * (RatQ.invNat N * RatQ.invNat N) := hcancel
      _ ≤ RatQ.ofNat 2 * (RatQ.invNat N * RatQ.invNat N) :=
          RatQ.mul_le_mul_of_nonneg_right hratio_le2 (RatQ.sq_nonneg (RatQ.invNat N))
      _ ≤ RatQ.ofNat 2 * RatQ.invNat N :=
          RatQ.mul_le_mul_of_nonneg_left hinvN_sq (by decide)
  exact RatQ.add_le_add hw htail

/-- Explicit computable convergence modulus for the normalized Steklov Riesz continuum limit. -/
def steklovModulus (d : Nat) (eps : RatQ) : Nat :=
  Nat.max (4 * d) (RatQ.ceilNat (RatQ.ofNat 4 / eps) + 1)

/-- Constructive limit of the Steklov enclosure: for all eps > 0, the upper endpoint of
    `steklovCouplingInterval d N k` is within eps of the Riesz lower endpoint at level k
    whenever N, k >= max(4d, ceil(4/eps) + 1). The statement about the actual coupling is
    `steklov_coupling_converges_constructive` in ContinuumCore.SinEnclosure. -/
theorem steklov_continuum_limit_constructive (d : Nat) (hd : 1 ≤ d)
    (eps : RatQ) (heps : RatQ.lt RatQ.zero eps) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → ∀ k : Nat, N0 ≤ k →
      RatQ.le (RatQ.abs (RatQ.sub (steklovCouplingApprox d N k)
                                  (rieszLimitApprox d k))) eps := by
  refine ⟨steklovModulus d eps, ?_⟩
  intro N hN k hk
  have h4d : 4 * d ≤ N := Nat.le_trans (Nat.le_max_left _ _) hN
  have hNpos : 0 < N := by omega
  have hM : RatQ.ceilNat (RatQ.ofNat 4 / eps) + 1 ≤ N :=
    Nat.le_trans (Nat.le_max_right _ _) hN
  have hkM : RatQ.ceilNat (RatQ.ofNat 4 / eps) + 1 ≤ k + 1 :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans hk (Nat.le_succ k))
  change RatQ.abs (steklovCouplingApprox d N k - rieszLimitApprox d k) ≤ eps
  unfold steklovCouplingApprox rieszLimitApprox
  have hcond : 1 ≤ d ∧ 4 * d ≤ N := ⟨hd, h4d⟩
  have h1 : (if h : 1 ≤ d ∧ 4 * d ≤ N then (steklovCouplingInterval d N k h.1 h.2).hi else 0) =
      (steklovCouplingInterval d N k hd h4d).hi := by
    split
    · rfl
    · next h => exact absurd hcond h
  have h2 : (if hd' : 1 ≤ d then (rieszLimitInterval d hd' k).lo else 0) =
      (rieszLimitInterval d hd k).lo := by
    split
    · rfl
    · next h => exact absurd hd h
  rw [h1, h2]
  have hlo_le_hi : (rieszLimitInterval d hd k).lo ≤ (steklovCouplingInterval d N k hd h4d).hi :=
    RatQ.le_trans (steklov_interval_above_rieszLo d N k hd h4d) (steklovCouplingInterval d N k hd h4d).valid
  rw [RatQ.abs_sub_of_le hlo_le_hi]
  have hbound := steklov_interval_hi_minus_rieszLo d N k hd h4d
  have hinv_eps : ∀ m : Nat, RatQ.ceilNat (RatQ.ofNat 4 / eps) + 1 ≤ m →
      RatQ.invNat m ≤ eps / RatQ.ofNat 4 := by
    intro m hm
    have h4e : RatQ.ofNat 4 / eps ≤ RatQ.ofNat m :=
      RatQ.le_trans (RatQ.ceilNat_ge _) (RatQ.ofNat_le_ofNat (by omega))
    have hmul : RatQ.ofNat 4 ≤ RatQ.ofNat m * eps := (RatQ.div_le_iff heps).mp h4e
    have hmpos : (0 : RatQ) < RatQ.ofNat m := RatQ.ofNat_pos (by omega)
    have h4pos : (0 : RatQ) < RatQ.ofNat 4 := by decide
    have h1 : RatQ.ofNat 4 / RatQ.ofNat m ≤ eps := by
      rw [RatQ.div_le_iff hmpos]; rwa [RatQ.mul_comm]
    have h2 : RatQ.invNat m = (RatQ.ofNat 4 / RatQ.ofNat m) / RatQ.ofNat 4 := by
      unfold RatQ.invNat
      have h4ne : (RatQ.ofNat 4 : RatQ) ≠ 0 := by decide
      change RatQ.inv (RatQ.ofNat m) = (RatQ.ofNat 4 * RatQ.inv (RatQ.ofNat m)) * RatQ.inv (RatQ.ofNat 4)
      rw [RatQ.mul_comm (RatQ.ofNat 4), RatQ.mul_assoc, RatQ.mul_inv_cancel h4ne, RatQ.mul_one]
    rw [h2]
    exact RatQ.div_le_div_of_nonneg_right h1 h4pos
  have hk_le := hinv_eps (k + 1) hkM
  have hN_le := hinv_eps N hM
  have htot : RatQ.invNat (k + 1) + RatQ.ofNat 2 * RatQ.invNat N ≤ eps := by
    have hsum := RatQ.add_le_add hk_le
      (RatQ.mul_le_mul_of_nonneg_left hN_le (by decide : (0 : RatQ) ≤ RatQ.ofNat 2))
    have h34 : eps / RatQ.ofNat 4 + RatQ.ofNat 2 * (eps / RatQ.ofNat 4) ≤ eps := by
      have hrew : eps / RatQ.ofNat 4 + RatQ.ofNat 2 * (eps / RatQ.ofNat 4) =
          (RatQ.ofNat 3 / RatQ.ofNat 4) * eps := by
        have h12 : (1 : RatQ) + RatQ.ofNat 2 = RatQ.ofNat 3 := by decide
        calc eps / RatQ.ofNat 4 + RatQ.ofNat 2 * (eps / RatQ.ofNat 4)
            = (1 + RatQ.ofNat 2) * (eps / RatQ.ofNat 4) := by rw [RatQ.add_mul, RatQ.one_mul]
          _ = RatQ.ofNat 3 * (eps / RatQ.ofNat 4) := by rw [h12]
          _ = (RatQ.ofNat 3 / RatQ.ofNat 4) * eps := by
              rw [RatQ.mul_div_assoc, RatQ.div_mul_eq_mul_div]
      rw [hrew]
      have h34le1 : RatQ.ofNat 3 / RatQ.ofNat 4 ≤ 1 := by decide
      have := RatQ.mul_le_mul_of_nonneg_right h34le1 (RatQ.le_of_lt heps)
      rwa [RatQ.one_mul] at this
    exact RatQ.le_trans hsum h34
  exact RatQ.le_trans hbound htot

/-- Interval-level convergence of BOTH endpoints of steklovCouplingInterval to rieszLimitCReal,
    used by the Steklov `ContinuumTower` instance. -/
theorem steklov_interval_converges_to_rieszCReal (d : Nat) (hd : 1 ≤ d)
    (eps : RatQ) (heps : RatQ.lt RatQ.zero eps) :
    ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n → ∀ k : Nat, N0 ≤ k →
      let I := steklovCouplingInterval d (4 * d + 2 * n) n hd (by omega)
      RatQ.abs (I.lo - (rieszLimitCReal d hd).approx k) ≤ eps ∧
      RatQ.abs (I.hi - (rieszLimitCReal d hd).approx k) ≤ eps := by
  let M := RatQ.ceilNat (RatQ.ofNat 6 / eps) + 1
  refine ⟨M, ?_⟩
  intro n hn k hk
  dsimp only
  let I := steklovCouplingInterval d (4 * d + 2 * n) n hd (by omega)
  let rLoN := (rieszLimitInterval d hd n).lo
  let rLoK := (rieszLimitCReal d hd).approx k
  have h1 := steklov_interval_above_rieszLo d (4 * d + 2 * n) n hd (by omega)
  have h2 := steklov_interval_hi_minus_rieszLo d (4 * d + 2 * n) n hd (by omega)
  have hreg := (rieszLimitCReal d hd).regular n k
  have hinv_eps : ∀ m : Nat, M ≤ m → RatQ.invNat m ≤ eps / RatQ.ofNat 6 := by
    intro m hm
    have h6e : RatQ.ofNat 6 / eps ≤ RatQ.ofNat m :=
      RatQ.le_trans (RatQ.ceilNat_ge _) (RatQ.ofNat_le_ofNat (by omega))
    have hmul : RatQ.ofNat 6 ≤ RatQ.ofNat m * eps := (RatQ.div_le_iff heps).mp h6e
    have hmpos : (0 : RatQ) < RatQ.ofNat m := RatQ.ofNat_pos (by omega)
    have h6pos : (0 : RatQ) < RatQ.ofNat 6 := by decide
    have ha : RatQ.ofNat 6 / RatQ.ofNat m ≤ eps := by
      rw [RatQ.div_le_iff hmpos]; rwa [RatQ.mul_comm]
    have hb : RatQ.invNat m = (RatQ.ofNat 6 / RatQ.ofNat m) / RatQ.ofNat 6 := by
      unfold RatQ.invNat
      have h6ne : (RatQ.ofNat 6 : RatQ) ≠ 0 := by decide
      change RatQ.inv (RatQ.ofNat m) = (RatQ.ofNat 6 * RatQ.inv (RatQ.ofNat m)) * RatQ.inv (RatQ.ofNat 6)
      rw [RatQ.mul_comm (RatQ.ofNat 6), RatQ.mul_assoc, RatQ.mul_inv_cancel h6ne, RatQ.mul_one]
    rw [hb]
    exact RatQ.div_le_div_of_nonneg_right ha h6pos
  have hNge : M ≤ 4 * d + 2 * n := by omega
  have hnge : M ≤ n + 1 := by omega
  have hkge : M ≤ k + 1 := by omega
  have h56 : RatQ.invNat (n + 1) + RatQ.ofNat 2 * RatQ.invNat (4 * d + 2 * n) +
      (RatQ.invNat (n + 1) + RatQ.invNat (k + 1)) ≤ eps := by
    have ha := hinv_eps (n + 1) hnge
    have hb := hinv_eps (4 * d + 2 * n) hNge
    have hc := hinv_eps (k + 1) hkge
    have hsum := RatQ.add_le_add
      (RatQ.add_le_add ha (RatQ.mul_le_mul_of_nonneg_left hb (by decide : (0 : RatQ) ≤ RatQ.ofNat 2)))
      (RatQ.add_le_add ha hc)
    have h5e : eps / RatQ.ofNat 6 + RatQ.ofNat 2 * (eps / RatQ.ofNat 6) +
        (eps / RatQ.ofNat 6 + eps / RatQ.ofNat 6) = (RatQ.ofNat 5 / RatQ.ofNat 6) * eps := by
      have h5 : (1 : RatQ) + RatQ.ofNat 2 + (1 + 1) = RatQ.ofNat 5 := by decide
      let q := eps / RatQ.ofNat 6
      have hfactor : q + RatQ.ofNat 2 * q + (q + q) = (1 + RatQ.ofNat 2 + (1 + 1)) * q := by
        simp only [RatQ.add_mul, RatQ.one_mul]
      change q + RatQ.ofNat 2 * q + (q + q) = (RatQ.ofNat 5 / RatQ.ofNat 6) * eps
      rw [hfactor, h5]
      unfold q
      rw [RatQ.mul_div_assoc, RatQ.div_mul_eq_mul_div]
    rw [h5e] at hsum
    have h56le : RatQ.ofNat 5 / RatQ.ofNat 6 ≤ 1 := by decide
    have h1 := RatQ.mul_le_mul_of_nonneg_right h56le (RatQ.le_of_lt heps)
    rw [RatQ.one_mul] at h1
    exact RatQ.le_trans hsum h1
  have hhi_dist : RatQ.abs (I.hi - rLoK) ≤ eps := by
    have htri := RatQ.abs_sub_le I.hi rLoN rLoK
    have hle : rLoN ≤ I.hi := RatQ.le_trans h1 I.valid
    rw [RatQ.abs_sub_of_le hle] at htri
    exact RatQ.le_trans (RatQ.le_trans htri (RatQ.add_le_add h2 hreg)) h56
  have hlo_dist : RatQ.abs (I.lo - rLoK) ≤ eps := by
    have htri := RatQ.abs_sub_le I.lo rLoN rLoK
    rw [RatQ.abs_sub_of_le h1] at htri
    have hlo_le : I.lo - rLoN ≤ I.hi - rLoN := RatQ.sub_le_sub I.valid (RatQ.le_refl _)
    exact RatQ.le_trans (RatQ.le_trans htri (RatQ.add_le_add (RatQ.le_trans hlo_le h2) hreg)) h56
  exact ⟨hlo_dist, hhi_dist⟩

/-! ### Part 6: Bruhat-Tits Schur recurrence and its constructive limit -/

/-- Depth-L Bruhat-Tits p-ary tree Schur decimation resistance recurrence (the physical resistance interpretation is not formalized):
    R_0(p, rho) = 0, R_{L+1}(p, rho) = 1 + (rho / p) * R_L(p, rho). -/
def schurRes (p : Nat) (rho : RatQ) : Nat → RatQ
  | 0 => 0
  | L + 1 => 1 + (rho / RatQ.ofNat p) * schurRes p rho L

def schurResInf (p : Nat) (rho : RatQ) : RatQ :=
  RatQ.ofNat p / (RatQ.ofNat p - rho)

private theorem geomSum_step (q : RatQ) (k : Nat) :
    1 + q * RatQ.sumNat k (fun j => q ^ j) = RatQ.sumNat (k + 1) (fun j => q ^ j) := by
  induction k with
  | zero =>
    rw [RatQ.sumNat_zero, RatQ.mul_zero, RatQ.add_zero, RatQ.sumNat_succ, RatQ.sumNat_zero,
        RatQ.zero_add, RatQ.pow_zero]
  | succ m ihm =>
    rw [RatQ.sumNat_succ, RatQ.mul_add, ← RatQ.add_assoc, ihm]
    rw [RatQ.sumNat_succ (m + 1), RatQ.pow_succ, RatQ.mul_comm (q ^ m) q]

theorem schurRes_eq_geomSum (p : Nat) (rho : RatQ) (L : Nat) :
    schurRes p rho L = RatQ.sumNat L (fun k => (rho / RatQ.ofNat p) ^ k) := by
  induction L with
  | zero => rfl
  | succ k ih => rw [schurRes, ih]; exact geomSum_step (rho / RatQ.ofNat p) k

private theorem geomSum_cleared (q : RatQ) (L : Nat) :
    (1 - q) * RatQ.sumNat L (fun k => q ^ k) = 1 - q ^ L := by
  induction L with
  | zero => rw [RatQ.sumNat_zero, RatQ.mul_zero, RatQ.pow_zero, RatQ.sub_self]
  | succ k ih =>
    rw [← geomSum_step q k, RatQ.mul_add, RatQ.mul_one, ← RatQ.mul_assoc,
        RatQ.mul_comm (1 - q) q, RatQ.mul_assoc, ih, RatQ.mul_sub, RatQ.mul_one]
    have hpow : q * q ^ k = q ^ (k + 1) := by rw [RatQ.pow_succ, RatQ.mul_comm]
    rw [hpow, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
    rw [RatQ.add_assoc, ← RatQ.add_assoc (-q) q, RatQ.neg_add_cancel, RatQ.zero_add]

theorem schurRes_cleared_closed_form (p : Nat) (hp : 2 ≤ p) (rho : RatQ) (L : Nat) :
    (RatQ.ofNat p - rho) * schurRes p rho L =
      RatQ.ofNat p * (1 - (rho / RatQ.ofNat p) ^ L) := by
  have hp_ne : RatQ.ofNat p ≠ 0 := RatQ.ne_of_gt (RatQ.ofNat_pos (by omega))
  have hfac : RatQ.ofNat p - rho = RatQ.ofNat p * (1 - rho / RatQ.ofNat p) := by
    rw [RatQ.mul_sub, RatQ.mul_one, RatQ.mul_div_assoc, RatQ.mul_comm (RatQ.ofNat p) rho,
        RatQ.mul_div_cancel hp_ne]
  rw [hfac, RatQ.mul_assoc, schurRes_eq_geomSum, geomSum_cleared]

theorem schurRes_subcritical_limit_gap (p : Nat) (hp : 2 ≤ p) (rho : RatQ)
    (hlt : rho < RatQ.ofNat p) (L : Nat) :
    schurResInf p rho - schurRes p rho L =
      schurResInf p rho * (rho / RatQ.ofNat p) ^ L := by
  have hd_pos : 0 < RatQ.ofNat p - rho := RatQ.sub_pos_iff.mpr hlt
  have hd_ne : RatQ.ofNat p - rho ≠ 0 := RatQ.ne_of_gt hd_pos
  have hcl := schurRes_cleared_closed_form p hp rho L
  have hRL : schurRes p rho L =
      (RatQ.ofNat p * (1 - (rho / RatQ.ofNat p) ^ L)) / (RatQ.ofNat p - rho) := by
    rw [← hcl, RatQ.mul_comm, RatQ.mul_div_cancel hd_ne]
  rw [hRL]
  unfold schurResInf
  rw [RatQ.div_sub_div_same, RatQ.mul_sub, RatQ.mul_one]
  have hnum : RatQ.ofNat p - (RatQ.ofNat p - RatQ.ofNat p * (rho / RatQ.ofNat p) ^ L) =
      RatQ.ofNat p * (rho / RatQ.ofNat p) ^ L := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg,
        ← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]
  rw [hnum, RatQ.div_mul_eq_mul_div]

theorem schurRes_le_inf (p : Nat) (hp : 2 ≤ p) (rho : RatQ)
    (hrho0 : 0 ≤ rho) (hlt : rho < RatQ.ofNat p) (L : Nat) :
    schurRes p rho L ≤ schurResInf p rho := by
  rw [← RatQ.sub_nonneg_iff, schurRes_subcritical_limit_gap p hp rho hlt L]
  have hinf : 0 < schurResInf p rho :=
    RatQ.div_pos (RatQ.ofNat_pos (by omega)) (RatQ.sub_pos_iff.mpr hlt)
  have hq : 0 ≤ rho / RatQ.ofNat p := RatQ.div_nonneg hrho0 (RatQ.ofNat_pos (by omega))
  exact RatQ.mul_nonneg (RatQ.le_of_lt hinf) (RatQ.pow_nonneg hq L)

/-- Explicit computable Bernoulli modulus for subcritical convergence of the Schur recurrence. -/
def bruhatModulus (p : Nat) (rho eps : RatQ) : Nat :=
  Nat.max 1 (RatQ.ceilNat ((RatQ.ofNat p * rho) / (eps * ((RatQ.ofNat p - rho) * (RatQ.ofNat p - rho)))))

/-- Constructive limit of the Schur recurrence (no logarithms needed):
    In the subcritical regime 0 <= rho < p (p >= 2), the Schur recurrence R_L(p, rho)
    converges constructively for all eps > 0 to p / (p - rho) via Bernoulli's inequality. -/
theorem bruhat_tits_resistance_limit_constructive (p : Nat) (hp : 2 ≤ p)
    (rho eps : RatQ) (hrho0 : RatQ.le RatQ.zero rho) (hrho : RatQ.lt rho (RatQ.ofNat p))
    (heps : RatQ.lt RatQ.zero eps) :
    ∃ L0 : Nat, ∀ L : Nat, L0 ≤ L →
      RatQ.le (RatQ.abs (RatQ.sub (schurRes p rho L)
                                  (RatQ.div (RatQ.ofNat p) (RatQ.sub (RatQ.ofNat p) rho))))
              eps := by
  refine ⟨bruhatModulus p rho eps, ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := Nat.le_trans (Nat.le_max_left _ _) hL
  have hle_inf := schurRes_le_inf p hp rho hrho0 hrho L
  change RatQ.abs (schurRes p rho L - schurResInf p rho) ≤ eps
  rw [RatQ.abs_sub_comm, RatQ.abs_sub_of_le hle_inf, schurRes_subcritical_limit_gap p hp rho hrho L]
  rcases Decidable.em (rho = 0) with hrho_zero | hrho_zero
  · subst hrho_zero
    cases L with
    | zero => omega
    | succ k =>
      rw [RatQ.zero_div, RatQ.pow_succ, RatQ.mul_zero, RatQ.mul_zero]
      exact RatQ.le_of_lt heps
  · have hrho_pos : 0 < rho := RatQ.lt_iff_le_and_ne.mpr ⟨hrho0, Ne.symm hrho_zero⟩
    have hp_pos : (0 : RatQ) < RatQ.ofNat p := RatQ.ofNat_pos (by omega)
    have hdiff_pos : 0 < RatQ.ofNat p - rho := RatQ.sub_pos_iff.mpr hrho
    let x := (RatQ.ofNat p - rho) / rho
    have hx_pos : 0 < x := RatQ.div_pos hdiff_pos hrho_pos
    have h1x : 1 + x = RatQ.ofNat p / rho := by
      unfold x
      have hrne := RatQ.ne_of_gt hrho_pos
      calc 1 + (RatQ.ofNat p - rho) / rho
          = rho / rho + (RatQ.ofNat p - rho) / rho := by rw [RatQ.div_self hrne]
        _ = (rho + (RatQ.ofNat p - rho)) / rho := RatQ.div_add_div_same _ _ _
        _ = RatQ.ofNat p / rho := by rw [RatQ.add_comm, RatQ.sub_add_cancel]
    have hbern := RatQ.bernoulli_ineq (RatQ.le_of_lt hx_pos) L
    rw [h1x] at hbern
    have hLx_pos : 0 < RatQ.ofNat L * x := RatQ.mul_pos (RatQ.ofNat_pos (by omega)) hx_pos
    have hLx_le : RatQ.ofNat L * x ≤ (RatQ.ofNat p / rho) ^ L := by
      have h1 := RatQ.add_le_add_right (by decide : (0 : RatQ) ≤ 1) (RatQ.ofNat L * x)
      rw [RatQ.zero_add] at h1
      exact RatQ.le_trans h1 hbern
    have hq_inv : (rho / RatQ.ofNat p) ^ L = RatQ.inv ((RatQ.ofNat p / rho) ^ L) := by
      have hinv_eq : rho / RatQ.ofNat p = RatQ.inv (RatQ.ofNat p / rho) :=
        (RatQ.inv_div (RatQ.ne_of_gt hp_pos) (RatQ.ne_of_gt hrho_pos)).symm
      rw [hinv_eq, RatQ.inv_pow (RatQ.div_ne_zero (RatQ.ne_of_gt hp_pos) (RatQ.ne_of_gt hrho_pos))]
    have hq_le : (rho / RatQ.ofNat p) ^ L ≤ RatQ.inv (RatQ.ofNat L * x) := by
      rw [hq_inv]
      exact RatQ.inv_le_inv hLx_pos (RatQ.pow_pos (RatQ.div_pos hp_pos hrho_pos) L) hLx_le
    have hinf_pos : 0 < schurResInf p rho := RatQ.div_pos hp_pos hdiff_pos
    have hstep1 := RatQ.mul_le_mul_of_nonneg_left hq_le (RatQ.le_of_lt hinf_pos)
    have hsimp : schurResInf p rho * RatQ.inv (RatQ.ofNat L * x) =
        (RatQ.ofNat p * rho) / (RatQ.ofNat L * ((RatQ.ofNat p - rho) * (RatQ.ofNat p - rho))) := by
      unfold schurResInf x
      have hLne : RatQ.ofNat L ≠ 0 := RatQ.ne_of_gt (RatQ.ofNat_pos (by omega))
      have hdne : RatQ.ofNat p - rho ≠ 0 := RatQ.ne_of_gt hdiff_pos
      have hrne : rho ≠ 0 := RatQ.ne_of_gt hrho_pos
      have hxne : (RatQ.ofNat p - rho) / rho ≠ 0 := RatQ.div_ne_zero hdne hrne
      rw [RatQ.inv_mul_rev hLne hxne, RatQ.inv_div hdne hrne]
      change (RatQ.ofNat p * RatQ.inv (RatQ.ofNat p - rho)) *
             ((rho * RatQ.inv (RatQ.ofNat p - rho)) * RatQ.inv (RatQ.ofNat L)) =
             (RatQ.ofNat p * rho) * RatQ.inv (RatQ.ofNat L * ((RatQ.ofNat p - rho) * (RatQ.ofNat p - rho)))
      rw [RatQ.inv_mul_rev hLne (RatQ.mul_ne_zero hdne hdne), RatQ.inv_mul_rev hdne hdne]
      simp only [RatQ.mul_assoc, RatQ.mul_left_comm, RatQ.mul_comm]
    rw [hsimp] at hstep1
    have hceil : (RatQ.ofNat p * rho) / (eps * ((RatQ.ofNat p - rho) * (RatQ.ofNat p - rho))) ≤
        RatQ.ofNat L :=
      RatQ.le_trans (RatQ.ceilNat_ge _)
        (RatQ.ofNat_le_ofNat (Nat.le_trans (Nat.le_max_right _ _) hL))
    have hdenom_pos : 0 < eps * ((RatQ.ofNat p - rho) * (RatQ.ofNat p - rho)) :=
      RatQ.mul_pos heps (RatQ.mul_pos hdiff_pos hdiff_pos)
    have hmul := (RatQ.div_le_iff hdenom_pos).mp hceil
    have hmul' : RatQ.ofNat p * rho ≤
        eps * (RatQ.ofNat L * ((RatQ.ofNat p - rho) * (RatQ.ofNat p - rho))) := by
      have hr : RatQ.ofNat L * (eps * ((RatQ.ofNat p - rho) * (RatQ.ofNat p - rho))) =
          eps * (RatQ.ofNat L * ((RatQ.ofNat p - rho) * (RatQ.ofNat p - rho))) := by
        simp only [RatQ.mul_left_comm]
      rwa [hr] at hmul
    have hLdd_pos : 0 < RatQ.ofNat L * ((RatQ.ofNat p - rho) * (RatQ.ofNat p - rho)) :=
      RatQ.mul_pos (RatQ.ofNat_pos (by omega)) (RatQ.mul_pos hdiff_pos hdiff_pos)
    have hstep2 := (RatQ.div_le_iff hLdd_pos).mpr hmul'
    exact RatQ.le_trans hstep1 hstep2

/-- Critical/supercritical pinch divergence (sharp dichotomy):
    for rho >= p (p >= 2), R_L(p, rho) >= L for all L, so no finite upper bound exists. -/
theorem bruhat_tits_critical_lower (p : Nat) (hp : 2 ≤ p) (rho : RatQ)
    (hge : RatQ.ofNat p ≤ rho) (L : Nat) :
    RatQ.ofNat L ≤ schurRes p rho L := by
  rw [schurRes_eq_geomSum]
  have hp_pos : (0 : RatQ) < RatQ.ofNat p := RatQ.ofNat_pos (by omega)
  have hq1 : (1 : RatQ) ≤ rho / RatQ.ofNat p := by
    rw [RatQ.le_div_iff hp_pos, RatQ.one_mul]; exact hge
  have hconst : RatQ.ofNat L = RatQ.sumNat L (fun _ => (1 : RatQ)) := by
    rw [RatQ.sumNat_const, RatQ.mul_one]
  rw [hconst]
  apply RatQ.sumNat_le_sumNat
  intro k _
  have := RatQ.pow_le_pow (by decide : (0 : RatQ) ≤ 1) hq1 k
  rwa [RatQ.one_pow] at this

theorem bruhat_tits_critical_diverges (p : Nat) (hp : 2 ≤ p) (rho : RatQ)
    (hge : RatQ.ofNat p ≤ rho) :
    ¬ ∃ M : RatQ, ∀ L : Nat, schurRes p rho L ≤ M := by
  intro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := RatQ.archimedean_nat M
  have h1 := bruhat_tits_critical_lower p hp rho hge N
  have h2 := hM N
  exact RatQ.not_lt_of_le (RatQ.le_trans h1 h2) hN

end ContinuumCore.ConstructiveReal
