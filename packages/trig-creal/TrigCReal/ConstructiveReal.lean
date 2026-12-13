/-
SPDX-License-Identifier: Apache-2.0
TrigCReal/ConstructiveReal.lean

Exact rational intervals (`RatInterval`), Bishop-regular constructive reals
(`RegReal`, `CReal`), ring & order axioms on `CReal`, and nested rational interval
towers (`NestedTower`), self-contained over pure-Init `RatQ`.

Axioms used: propext and Quot.sound only (zero Classical.choice, zero sorryAx).
-/

import TrigCReal.RatQ

namespace TrigCReal

/-! ### Part 1: Outward-Sound Exact Rational Interval Arithmetic (`RatInterval`) -/

structure RatInterval where
  lo    : RatQ
  hi    : RatQ
  valid : lo ≤ hi

namespace RatInterval

def width (I : RatInterval) : RatQ := I.hi - I.lo

theorem width_nonneg (I : RatInterval) : (0 : RatQ) ≤ I.width :=
  RatQ.sub_nonneg_iff.mpr I.valid

def contains (I : RatInterval) (x : RatQ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

def subInterval (I J : RatInterval) : Prop :=
  J.lo ≤ I.lo ∧ I.hi ≤ J.hi

theorem subInterval_contains {I J : RatInterval} (h : subInterval I J) {x : RatQ}
    (hx : I.contains x) : J.contains x :=
  ⟨RatQ.le_trans h.1 hx.1, RatQ.le_trans hx.2 h.2⟩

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

def point (q : RatQ) : RatInterval := ⟨q, q, RatQ.le_refl q⟩

def midpoint (I : RatInterval) : RatQ := (I.lo + I.hi) / 2

theorem midpoint_mem (I : RatInterval) : I.contains I.midpoint := by
  have h2 : (0 : RatQ) < 2 := RatQ.ofNat_pos (n := 2) (by decide)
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

def ineg (I : RatInterval) : RatInterval :=
  ⟨-I.hi, -I.lo, RatQ.neg_le_neg I.valid⟩

def isub (I J : RatInterval) : RatInterval := iadd I (ineg J)

end RatInterval

/-! ### Part 2: Bishop-Regular Constructive Reals (`RegReal`) -/

structure RegReal where
  approx  : Nat → RatQ
  regular : ∀ m n : Nat,
    RatQ.abs (approx m - approx n) ≤ RatQ.invNat (m + 1) + RatQ.invNat (n + 1)

namespace RegReal

private theorem invNat_mul_invNat (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    RatQ.invNat a * RatQ.invNat b = RatQ.invNat (a * b) := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  rw [RatQ.invNat_eq_one_div a ha, RatQ.invNat_eq_one_div b hb, RatQ.invNat_eq_one_div (a * b) hab]
  rw [RatQ.div_mul_div _ _ _ _ (RatQ.ofNat_ne_zero (by omega)) (RatQ.ofNat_ne_zero (by omega)),
      RatQ.one_mul, RatQ.ofNat_mul]

private theorem ofNat_mul_invNat_mul (c k : Nat) (hc : 0 < c) (hk : 0 < k) :
    RatQ.ofNat c * RatQ.invNat (c * k) = RatQ.invNat k := by
  rw [← invNat_mul_invNat c k hc hk, ← RatQ.mul_assoc, RatQ.invNat_eq_one_div c hc,
      ← RatQ.mul_div_assoc, RatQ.mul_one, RatQ.div_self (RatQ.ofNat_ne_zero (by omega)), RatQ.one_mul]

private theorem invNat_double_add (k : Nat) (hk : 0 < k) :
    RatQ.invNat (2 * k) + RatQ.invNat (2 * k) = RatQ.invNat k := by
  have h2 : RatQ.ofNat 2 = 1 + 1 := by decide
  have h1 : RatQ.invNat (2 * k) + RatQ.invNat (2 * k) = RatQ.ofNat 2 * RatQ.invNat (2 * k) := by
    rw [h2, RatQ.add_mul, RatQ.one_mul]
  rw [h1, ofNat_mul_invNat_mul 2 k (by omega) hk]

def equiv (x y : RegReal) : Prop :=
  ∀ n : Nat, RatQ.abs (x.approx n - y.approx n) ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1)

def le (x y : RegReal) : Prop :=
  ∀ n : Nat, x.approx n ≤ y.approx n + RatQ.ofNat 2 * RatQ.invNat (n + 1)

theorem equiv_refl (x : RegReal) : equiv x x := by
  intro n
  rw [RatQ.sub_self, RatQ.abs_zero]
  exact RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) (RatQ.invNat_nonneg (Nat.succ_pos n))

theorem equiv_symm {x y : RegReal} (h : equiv x y) : equiv y x := by
  intro n
  rw [RatQ.abs_sub_comm]
  exact h n

theorem equiv_of_forall_eps {x y : RegReal}
    (h : ∀ eps : RatQ, 0 < eps → ∃ N0 : Nat, ∀ m : Nat, N0 ≤ m →
      RatQ.abs (x.approx m - y.approx m) ≤ eps) :
    equiv x y := by
  intro n
  apply RatQ.le_of_forall_add_invNat (c := RatQ.ofNat 3) (RatQ.ofNat_nonneg 3)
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
    have h22 : RatQ.ofNat 2 + RatQ.ofNat 2 = RatQ.ofNat 4 := by decide
    rw [← RatQ.add_mul, h22]
  have hbound : RatQ.ofNat 4 * RatQ.invNat (m + 1) ≤ eps := by
    rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
        RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
    have hM : RatQ.ofNat 4 / eps ≤ RatQ.ofNat (m + 1) :=
      RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
    have := (RatQ.div_le_iff heps).mp hM
    rwa [RatQ.mul_comm] at this
  exact RatQ.le_trans (RatQ.le_trans h1 (by rwa [h4] at h2)) hbound

theorem le_refl (x : RegReal) : le x x := by
  intro n
  have h0 : (0 : RatQ) ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1) :=
    RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) (RatQ.invNat_nonneg (Nat.succ_pos n))
  have := RatQ.add_le_add_left h0 (x.approx n)
  rwa [RatQ.add_zero] at this

theorem le_of_forall_eps {x y : RegReal}
    (h : ∀ eps : RatQ, 0 < eps → ∃ N0 : Nat, ∀ m : Nat, N0 ≤ m → x.approx m ≤ y.approx m + eps) :
    le x y := by
  intro n
  apply RatQ.le_of_forall_add_invNat (c := RatQ.ofNat 3) (RatQ.ofNat_nonneg 3)
  intro k
  obtain ⟨N0, hN0⟩ := h (RatQ.invNat (k + 1)) (RatQ.invNat_pos (Nat.succ_pos k))
  let m := Nat.max N0 k
  have hmN : N0 ≤ m := Nat.le_max_left N0 k
  have hmk : k ≤ m := Nat.le_max_right N0 k
  have hinv_le : RatQ.invNat (m + 1) ≤ RatQ.invNat (k + 1) :=
    RatQ.invNat_le_invNat (Nat.succ_pos k) (Nat.succ_le_succ hmk)
  have hx : x.approx n - x.approx m ≤ RatQ.invNat (n + 1) + RatQ.invNat (k + 1) :=
    RatQ.le_trans (RatQ.le_abs_self _) (RatQ.le_trans (x.regular n m) (RatQ.add_le_add_left hinv_le _))
  have hy : y.approx m - y.approx n ≤ RatQ.invNat (k + 1) + RatQ.invNat (n + 1) :=
    RatQ.le_trans (RatQ.le_abs_self _) (RatQ.le_trans (y.regular m n) (RatQ.add_le_add_right hinv_le _))
  have hm : x.approx m - y.approx m ≤ RatQ.invNat (k + 1) := by
    have := RatQ.add_le_add_right (hN0 m hmN) (-y.approx m)
    rw [RatQ.add_comm (y.approx m) (RatQ.invNat (k + 1))] at this
    change x.approx m - y.approx m ≤ (RatQ.invNat (k + 1) + y.approx m) - y.approx m at this
    rwa [RatQ.add_sub_cancel] at this
  have hsum : (x.approx n - x.approx m) + (x.approx m - y.approx m) + (y.approx m - y.approx n) ≤
      (RatQ.invNat (n + 1) + RatQ.invNat (k + 1)) + RatQ.invNat (k + 1) +
      (RatQ.invNat (k + 1) + RatQ.invNat (n + 1)) :=
    RatQ.add_le_add (RatQ.add_le_add hx hm) hy
  have hlhs : (x.approx n - x.approx m) + (x.approx m - y.approx m) + (y.approx m - y.approx n) =
      x.approx n - y.approx n := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
    calc x.approx n + -x.approx m + (x.approx m + -y.approx m) + (y.approx m + -y.approx n)
        = x.approx n + (-x.approx m + x.approx m) + (-y.approx m + y.approx m) + -y.approx n := by
            simp only [RatQ.add_assoc]
      _ = x.approx n + -y.approx n := by
            rw [RatQ.neg_add_cancel, RatQ.add_zero, RatQ.neg_add_cancel, RatQ.add_zero]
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
  rw [hlhs, hrhs] at hsum
  have hfin := RatQ.add_le_add_left hsum (y.approx n)
  have hcancel : y.approx n + (x.approx n - y.approx n) = x.approx n := by
    rw [RatQ.add_comm, RatQ.sub_add_cancel]
  rw [hcancel] at hfin
  simpa only [RatQ.add_assoc] using hfin

theorem le_trans {x y z : RegReal} (hxy : le x y) (hyz : le y z) : le x z := by
  apply le_of_forall_eps
  intro eps heps
  let M := RatQ.ceilNat (RatQ.ofNat 4 / eps)
  refine ⟨M, ?_⟩
  intro m hm
  have h1 : x.approx m ≤ z.approx m + (RatQ.ofNat 2 * RatQ.invNat (m + 1) +
      RatQ.ofNat 2 * RatQ.invNat (m + 1)) := by
    have hsum := RatQ.le_trans (hxy m) (RatQ.add_le_add_right (hyz m) _)
    simpa only [RatQ.add_assoc] using hsum
  have h4 : RatQ.ofNat 2 * RatQ.invNat (m + 1) + RatQ.ofNat 2 * RatQ.invNat (m + 1) =
      RatQ.ofNat 4 * RatQ.invNat (m + 1) := by
    have h22 : RatQ.ofNat 2 + RatQ.ofNat 2 = RatQ.ofNat 4 := by decide
    rw [← RatQ.add_mul, h22]
  have hbound : RatQ.ofNat 4 * RatQ.invNat (m + 1) ≤ eps := by
    rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
        RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
    have hM : RatQ.ofNat 4 / eps ≤ RatQ.ofNat (m + 1) :=
      RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
    have := (RatQ.div_le_iff heps).mp hM
    rwa [RatQ.mul_comm] at this
  exact RatQ.le_trans h1 (RatQ.add_le_add_left (by rwa [h4]) _)

theorem le_antisymm_equiv {x y : RegReal} (hxy : le x y) (hyx : le y x) : equiv x y := by
  intro n
  rw [RatQ.abs_le_iff]
  constructor
  · have h1 := RatQ.add_le_add_right (hyx n) (-y.approx n)
    have h2 : y.approx n - y.approx n = 0 := RatQ.sub_self _
    have h3 : (x.approx n + RatQ.ofNat 2 * RatQ.invNat (n + 1)) + -y.approx n =
        (x.approx n - y.approx n) + RatQ.ofNat 2 * RatQ.invNat (n + 1) := by
      rw [RatQ.sub_eq_add_neg, RatQ.add_assoc, RatQ.add_comm (RatQ.ofNat 2 * RatQ.invNat (n + 1)),
          ← RatQ.add_assoc]
    change y.approx n - y.approx n ≤ (x.approx n + RatQ.ofNat 2 * RatQ.invNat (n + 1)) + -y.approx n at h1
    rw [h2, h3] at h1
    have h4 := RatQ.add_le_add_right h1 (-(RatQ.ofNat 2 * RatQ.invNat (n + 1)))
    rw [RatQ.zero_add, RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.add_zero] at h4
    exact h4
  · have h1 := RatQ.add_le_add_right (hxy n) (-y.approx n)
    rw [RatQ.add_comm (y.approx n)] at h1
    change x.approx n - y.approx n ≤ (RatQ.ofNat 2 * RatQ.invNat (n + 1) + y.approx n) - y.approx n at h1
    rwa [RatQ.add_sub_cancel] at h1

theorem le_resp_equiv {x1 x2 y1 y2 : RegReal} (hx : equiv x1 x2) (hy : equiv y1 y2)
    (h : le x1 y1) : le x2 y2 := by
  have hx21 : le x2 x1 := by
    intro n
    have h1 := (RatQ.abs_le_iff.mp (equiv_symm hx n)).2
    have h2 := RatQ.add_le_add_right h1 (x1.approx n)
    rwa [RatQ.sub_add_cancel, RatQ.add_comm] at h2
  have hy12 : le y1 y2 := by
    intro n
    have h1 := (RatQ.abs_le_iff.mp (hy n)).2
    have h2 := RatQ.add_le_add_right h1 (y2.approx n)
    rwa [RatQ.sub_add_cancel, RatQ.add_comm] at h2
  exact le_trans (le_trans hx21 h) hy12

def ofRat (q : RatQ) : RegReal where
  approx _ := q
  regular m n := by
    rw [RatQ.sub_self, RatQ.abs_zero]
    exact RatQ.add_le_add (RatQ.invNat_nonneg (Nat.succ_pos m))
      (RatQ.invNat_nonneg (Nat.succ_pos n))

theorem ofRat_equiv_iff (p q : RatQ) : equiv (ofRat p) (ofRat q) ↔ p = q := by
  constructor
  · intro h
    have h0 : RatQ.abs (p - q) ≤ 0 := by
      apply RatQ.le_of_forall_add_invNat (c := RatQ.ofNat 2) (RatQ.ofNat_nonneg 2)
      intro k
      rw [RatQ.zero_add]
      exact h k
    have hzero : RatQ.abs (p - q) = 0 := RatQ.le_antisymm h0 (RatQ.abs_nonneg _)
    have hsub : p - q = 0 := RatQ.abs_eq_zero_iff.mp hzero
    calc p = (p - q) + q := (RatQ.sub_add_cancel p q).symm
      _ = 0 + q := by rw [hsub]
      _ = q := RatQ.zero_add q
  · intro h; rw [h]; exact equiv_refl _

theorem ofRat_le_iff (p q : RatQ) : le (ofRat p) (ofRat q) ↔ p ≤ q := by
  constructor
  · intro h
    apply RatQ.le_of_forall_add_invNat (c := RatQ.ofNat 2) (RatQ.ofNat_nonneg 2)
    intro k
    exact h k
  · intro h n
    have h0 : (0 : RatQ) ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1) :=
      RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) (RatQ.invNat_nonneg (Nat.succ_pos n))
    have := RatQ.add_le_add h h0
    rwa [RatQ.add_zero] at this

def neg (x : RegReal) : RegReal where
  approx n := -x.approx n
  regular m n := by
    have heq : -x.approx m - -x.approx n = -(x.approx m - x.approx n) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
    rw [heq, RatQ.abs_neg]
    exact x.regular m n

theorem neg_resp_equiv {x y : RegReal} (h : equiv x y) : equiv (neg x) (neg y) := by
  intro n
  change RatQ.abs (-x.approx n - -y.approx n) ≤ RatQ.ofNat 2 * RatQ.invNat (n + 1)
  have heq : -x.approx n - -y.approx n = -(x.approx n - y.approx n) := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
  rw [heq, RatQ.abs_neg]
  exact h n

def add (x y : RegReal) : RegReal where
  approx n := x.approx (2 * n + 1) + y.approx (2 * n + 1)
  regular m n := by
    have hsplit : (x.approx (2 * m + 1) + y.approx (2 * m + 1)) -
        (x.approx (2 * n + 1) + y.approx (2 * n + 1)) =
        (x.approx (2 * m + 1) - x.approx (2 * n + 1)) +
        (y.approx (2 * m + 1) - y.approx (2 * n + 1)) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
      simp only [RatQ.add_assoc, RatQ.add_left_comm]
    rw [hsplit]
    have htri := RatQ.abs_add_le (x.approx (2 * m + 1) - x.approx (2 * n + 1))
      (y.approx (2 * m + 1) - y.approx (2 * n + 1))
    have hxy := RatQ.add_le_add (x.regular (2 * m + 1) (2 * n + 1))
      (y.regular (2 * m + 1) (2 * n + 1))
    have hm_eq : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
    have hn_eq : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    rw [hm_eq, hn_eq] at hxy
    have hsum : (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) +
        (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) =
        RatQ.invNat (m + 1) + RatQ.invNat (n + 1) := by
      have hre : (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) +
          (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) =
          (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (m + 1))) +
          (RatQ.invNat (2 * (n + 1)) + RatQ.invNat (2 * (n + 1))) := by
        simp only [RatQ.add_assoc, RatQ.add_left_comm]
      rw [hre, invNat_double_add (m + 1) (Nat.succ_pos m),
          invNat_double_add (n + 1) (Nat.succ_pos n)]
    rw [hsum] at hxy
    exact RatQ.le_trans htri hxy

def sub (x y : RegReal) : RegReal := add x (neg y)

theorem add_resp_equiv {x1 x2 y1 y2 : RegReal}
    (hx : equiv x1 x2) (hy : equiv y1 y2) : equiv (add x1 y1) (add x2 y2) := by
  intro n
  change RatQ.abs ((x1.approx (2 * n + 1) + y1.approx (2 * n + 1)) -
      (x2.approx (2 * n + 1) + y2.approx (2 * n + 1))) ≤
    RatQ.ofNat 2 * RatQ.invNat (n + 1)
  have hsplit : (x1.approx (2 * n + 1) + y1.approx (2 * n + 1)) -
      (x2.approx (2 * n + 1) + y2.approx (2 * n + 1)) =
      (x1.approx (2 * n + 1) - x2.approx (2 * n + 1)) +
      (y1.approx (2 * n + 1) - y2.approx (2 * n + 1)) := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
    simp only [RatQ.add_assoc, RatQ.add_left_comm]
  rw [hsplit]
  have h1 := RatQ.le_trans (RatQ.abs_add_le _ _) (RatQ.add_le_add (hx (2 * n + 1)) (hy (2 * n + 1)))
  have heq : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
  rw [heq, ← RatQ.mul_add, invNat_double_add (n + 1) (Nat.succ_pos n)] at h1
  exact h1

def boundNat (x : RegReal) : Nat :=
  RatQ.ceilNat (RatQ.abs (x.approx 0)) + 2

theorem boundNat_pos (x : RegReal) : 0 < boundNat x := by
  unfold boundNat; omega

theorem abs_approx_le_boundNat (x : RegReal) (k : Nat) :
    RatQ.abs (x.approx k) ≤ RatQ.ofNat (boundNat x) := by
  have h1 : RatQ.abs (x.approx k) ≤ RatQ.abs (x.approx k - x.approx 0) + RatQ.abs (x.approx 0) := by
    have heq : x.approx k = (x.approx k - x.approx 0) + x.approx 0 := (RatQ.sub_add_cancel _ _).symm
    conv => lhs; rw [heq]
    exact RatQ.abs_add_le _ _
  have hreg := x.regular k 0
  have hinv0 : RatQ.invNat 1 = 1 := by
    rw [RatQ.invNat_eq_one_div 1 (by omega)]
    exact RatQ.div_one 1
  have hinv1 : RatQ.invNat (k + 1) ≤ 1 := by
    have := RatQ.invNat_le_invNat (m := 1) (n := k + 1) (by omega) (by omega)
    rwa [hinv0] at this
  have hdiff : RatQ.abs (x.approx k - x.approx 0) ≤ RatQ.ofNat 2 := by
    have h2 : RatQ.ofNat 2 = (1 : RatQ) + 1 := by decide
    rw [h2]
    exact RatQ.le_trans hreg (by rw [hinv0]; exact RatQ.add_le_add_right hinv1 1)
  have hceil : RatQ.abs (x.approx 0) ≤ RatQ.ofNat (RatQ.ceilNat (RatQ.abs (x.approx 0))) :=
    RatQ.le_ceilNat _
  unfold boundNat
  rw [RatQ.ofNat_add, RatQ.add_comm]
  exact RatQ.le_trans h1 (RatQ.add_le_add hdiff hceil)

def mul (x y : RegReal) : RegReal where
  approx n :=
    let K := Nat.max (boundNat x) (boundNat y)
    x.approx (2 * K * (n + 1) - 1) * y.approx (2 * K * (n + 1) - 1)
  regular m n := by
    let K := Nat.max (boundNat x) (boundNat y)
    have hKpos : 0 < K := Nat.lt_of_lt_of_le (boundNat_pos x) (Nat.le_max_left _ _)
    have hKx : RatQ.ofNat (boundNat x) ≤ RatQ.ofNat K := RatQ.ofNat_le_ofNat (Nat.le_max_left _ _)
    have hKy : RatQ.ofNat (boundNat y) ≤ RatQ.ofNat K := RatQ.ofNat_le_ofNat (Nat.le_max_right _ _)
    let im := 2 * K * (m + 1) - 1
    let jn := 2 * K * (n + 1) - 1
    have him : im + 1 = 2 * K * (m + 1) := by
      have : 1 ≤ 2 * K * (m + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hKpos) (Nat.succ_pos m)
      omega
    have hjn : jn + 1 = 2 * K * (n + 1) := by
      have : 1 ≤ 2 * K * (n + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hKpos) (Nat.succ_pos n)
      omega
    have hsplit : x.approx im * y.approx im - x.approx jn * y.approx jn =
        (x.approx im - x.approx jn) * y.approx im +
        x.approx jn * (y.approx im - y.approx jn) := by
      rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
          RatQ.add_assoc, ← RatQ.add_assoc (-(x.approx jn * y.approx im)), RatQ.neg_add_cancel,
          RatQ.zero_add]
    change RatQ.abs (x.approx im * y.approx im - x.approx jn * y.approx jn) ≤
      RatQ.invNat (m + 1) + RatQ.invNat (n + 1)
    rw [hsplit]
    have htri := RatQ.abs_add_le ((x.approx im - x.approx jn) * y.approx im)
      (x.approx jn * (y.approx im - y.approx jn))
    rw [RatQ.abs_mul, RatQ.abs_mul] at htri
    have hx_bd : RatQ.abs (x.approx jn) ≤ RatQ.ofNat K :=
      RatQ.le_trans (abs_approx_le_boundNat x jn) hKx
    have hy_bd : RatQ.abs (y.approx im) ≤ RatQ.ofNat K :=
      RatQ.le_trans (abs_approx_le_boundNat y im) hKy
    have hregx := x.regular im jn
    have hregy := y.regular im jn
    rw [him, hjn] at hregx hregy
    have hterm1 : RatQ.abs (x.approx im - x.approx jn) * RatQ.abs (y.approx im) ≤
        (RatQ.invNat (2 * K * (m + 1)) + RatQ.invNat (2 * K * (n + 1))) * RatQ.ofNat K :=
      RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hregx (RatQ.abs_nonneg _) hy_bd
    have hterm2 : RatQ.abs (x.approx jn) * RatQ.abs (y.approx im - y.approx jn) ≤
        RatQ.ofNat K * (RatQ.invNat (2 * K * (m + 1)) + RatQ.invNat (2 * K * (n + 1))) :=
      RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hx_bd (RatQ.abs_nonneg _) hregy
    have hsimp : ∀ r : Nat, 0 < r →
        RatQ.ofNat K * RatQ.invNat (2 * K * r) = RatQ.invNat (2 * r) := by
      intro r hr
      have he : 2 * K * r = K * (2 * r) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm]
      rw [he]
      exact ofNat_mul_invNat_mul K (2 * r) hKpos (Nat.mul_pos (by omega) hr)
    have ht : RatQ.ofNat K * (RatQ.invNat (2 * K * (m + 1)) + RatQ.invNat (2 * K * (n + 1))) =
        RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1)) := by
      rw [RatQ.mul_add, hsimp (m + 1) (Nat.succ_pos m), hsimp (n + 1) (Nat.succ_pos n)]
    rw [RatQ.mul_comm _ (RatQ.ofNat K), ht] at hterm1
    rw [ht] at hterm2
    have hsum := RatQ.add_le_add hterm1 hterm2
    have hre : (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) +
        (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) =
        RatQ.invNat (m + 1) + RatQ.invNat (n + 1) := by
      have h1 : (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) +
          (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (n + 1))) =
          (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (m + 1))) +
          (RatQ.invNat (2 * (n + 1)) + RatQ.invNat (2 * (n + 1))) := by
        simp only [RatQ.add_assoc, RatQ.add_left_comm]
      rw [h1, invNat_double_add (m + 1) (Nat.succ_pos m),
          invNat_double_add (n + 1) (Nat.succ_pos n)]
    rw [hre] at hsum
    exact RatQ.le_trans htri hsum

theorem mul_resp_equiv {x1 x2 y1 y2 : RegReal}
    (hx : equiv x1 x2) (hy : equiv y1 y2) : equiv (mul x1 y1) (mul x2 y2) := by
  apply equiv_of_forall_eps
  intro eps heps
  let K1 := Nat.max (boundNat x1) (boundNat y1)
  let K2 := Nat.max (boundNat x2) (boundNat y2)
  let B := Nat.max K1 K2
  have hBpos : 0 < B := Nat.lt_of_lt_of_le (boundNat_pos x1)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have hK1pos : 0 < K1 := Nat.lt_of_lt_of_le (boundNat_pos x1) (Nat.le_max_left _ _)
  have hK2pos : 0 < K2 := Nat.lt_of_lt_of_le (boundNat_pos x2) (Nat.le_max_left _ _)
  let C := 8 * B
  let M := RatQ.ceilNat (RatQ.ofNat C / eps)
  refine ⟨M, ?_⟩
  intro m hm
  let i1 := 2 * K1 * (m + 1) - 1
  let i2 := 2 * K2 * (m + 1) - 1
  have hi1 : i1 + 1 = 2 * K1 * (m + 1) := by
    have : 1 ≤ 2 * K1 * (m + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hK1pos) (Nat.succ_pos m)
    omega
  have hi2 : i2 + 1 = 2 * K2 * (m + 1) := by
    have : 1 ≤ 2 * K2 * (m + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hK2pos) (Nat.succ_pos m)
    omega
  change RatQ.abs (x1.approx i1 * y1.approx i1 - x2.approx i2 * y2.approx i2) ≤ eps
  have hsplit : x1.approx i1 * y1.approx i1 - x2.approx i2 * y2.approx i2 =
      (x1.approx i1 - x2.approx i2) * y1.approx i1 +
      x2.approx i2 * (y1.approx i1 - y2.approx i2) := by
    rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
        RatQ.add_assoc, ← RatQ.add_assoc (-(x2.approx i2 * y1.approx i1)), RatQ.neg_add_cancel,
        RatQ.zero_add]
  rw [hsplit]
  have htri := RatQ.abs_add_le ((x1.approx i1 - x2.approx i2) * y1.approx i1)
    (x2.approx i2 * (y1.approx i1 - y2.approx i2))
  rw [RatQ.abs_mul, RatQ.abs_mul] at htri
  have hx12 : RatQ.abs (x1.approx i1 - x2.approx i2) ≤ RatQ.ofNat 4 * RatQ.invNat (m + 1) := by
    have h1 := RatQ.abs_sub_le (x1.approx i1) (x1.approx i2) (x2.approx i2)
    have h2 := RatQ.add_le_add (x1.regular i1 i2) (hx i2)
    rw [hi1, hi2] at h2
    have hle1 : RatQ.invNat (2 * K1 * (m + 1)) ≤ RatQ.invNat (m + 1) :=
      RatQ.invNat_le_invNat (Nat.succ_pos m) (by
        have : 1 ≤ 2 * K1 := by omega
        have := Nat.mul_le_mul_right (m + 1) this
        rwa [Nat.one_mul] at this)
    have hle2 : RatQ.invNat (2 * K2 * (m + 1)) ≤ RatQ.invNat (m + 1) :=
      RatQ.invNat_le_invNat (Nat.succ_pos m) (by
        have : 1 ≤ 2 * K2 := by omega
        have := Nat.mul_le_mul_right (m + 1) this
        rwa [Nat.one_mul] at this)
    have hle3 : RatQ.ofNat 2 * RatQ.invNat (2 * K2 * (m + 1)) ≤ RatQ.ofNat 2 * RatQ.invNat (m + 1) :=
      RatQ.mul_le_mul_of_nonneg_left hle2 (RatQ.ofNat_nonneg 2)
    have h4 : (RatQ.invNat (m + 1) + RatQ.invNat (m + 1)) + RatQ.ofNat 2 * RatQ.invNat (m + 1) =
        RatQ.ofNat 4 * RatQ.invNat (m + 1) := by
      have h2eq : RatQ.ofNat 2 = 1 + 1 := by decide
      have h4eq : RatQ.ofNat 4 = 1 + 1 + (1 + 1) := by decide
      rw [h2eq, h4eq]
      simp only [RatQ.add_mul, RatQ.one_mul, RatQ.add_assoc]
    exact RatQ.le_trans (RatQ.le_trans h1 h2) (by rw [← h4]; exact RatQ.add_le_add (RatQ.add_le_add hle1 hle2) hle3)
  have hy12 : RatQ.abs (y1.approx i1 - y2.approx i2) ≤ RatQ.ofNat 4 * RatQ.invNat (m + 1) := by
    have h1 := RatQ.abs_sub_le (y1.approx i1) (y1.approx i2) (y2.approx i2)
    have h2 := RatQ.add_le_add (y1.regular i1 i2) (hy i2)
    rw [hi1, hi2] at h2
    have hle1 : RatQ.invNat (2 * K1 * (m + 1)) ≤ RatQ.invNat (m + 1) :=
      RatQ.invNat_le_invNat (Nat.succ_pos m) (by
        have : 1 ≤ 2 * K1 := by omega
        have := Nat.mul_le_mul_right (m + 1) this
        rwa [Nat.one_mul] at this)
    have hle2 : RatQ.invNat (2 * K2 * (m + 1)) ≤ RatQ.invNat (m + 1) :=
      RatQ.invNat_le_invNat (Nat.succ_pos m) (by
        have : 1 ≤ 2 * K2 := by omega
        have := Nat.mul_le_mul_right (m + 1) this
        rwa [Nat.one_mul] at this)
    have hle3 : RatQ.ofNat 2 * RatQ.invNat (2 * K2 * (m + 1)) ≤ RatQ.ofNat 2 * RatQ.invNat (m + 1) :=
      RatQ.mul_le_mul_of_nonneg_left hle2 (RatQ.ofNat_nonneg 2)
    have h4 : (RatQ.invNat (m + 1) + RatQ.invNat (m + 1)) + RatQ.ofNat 2 * RatQ.invNat (m + 1) =
        RatQ.ofNat 4 * RatQ.invNat (m + 1) := by
      have h2eq : RatQ.ofNat 2 = 1 + 1 := by decide
      have h4eq : RatQ.ofNat 4 = 1 + 1 + (1 + 1) := by decide
      rw [h2eq, h4eq]
      simp only [RatQ.add_mul, RatQ.one_mul, RatQ.add_assoc]
    exact RatQ.le_trans (RatQ.le_trans h1 h2) (by rw [← h4]; exact RatQ.add_le_add (RatQ.add_le_add hle1 hle2) hle3)
  have hy1_bd : RatQ.abs (y1.approx i1) ≤ RatQ.ofNat B :=
    RatQ.le_trans (abs_approx_le_boundNat y1 i1)
      (RatQ.ofNat_le_ofNat (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
  have hx2_bd : RatQ.abs (x2.approx i2) ≤ RatQ.ofNat B :=
    RatQ.le_trans (abs_approx_le_boundNat x2 i2)
      (RatQ.ofNat_le_ofNat (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
  have ht1 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hx12 (RatQ.abs_nonneg _) hy1_bd
  have ht2 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hx2_bd (RatQ.abs_nonneg _) hy12
  have hsum : RatQ.ofNat 4 * RatQ.invNat (m + 1) * RatQ.ofNat B +
      RatQ.ofNat B * (RatQ.ofNat 4 * RatQ.invNat (m + 1)) =
      RatQ.ofNat C * RatQ.invNat (m + 1) := by
    have h44 : RatQ.ofNat 4 + RatQ.ofNat 4 = RatQ.ofNat 8 := by decide
    change RatQ.ofNat 4 * RatQ.invNat (m + 1) * RatQ.ofNat B +
      RatQ.ofNat B * (RatQ.ofNat 4 * RatQ.invNat (m + 1)) =
      RatQ.ofNat (8 * B) * RatQ.invNat (m + 1)
    rw [RatQ.ofNat_mul, ← h44, RatQ.add_mul, RatQ.add_mul]
    congr 1
    · simp only [RatQ.mul_assoc, RatQ.mul_comm]
    · simp only [RatQ.mul_assoc, RatQ.mul_comm]
  have hbound : RatQ.ofNat C * RatQ.invNat (m + 1) ≤ eps := by
    rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
        RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
    have hM : RatQ.ofNat C / eps ≤ RatQ.ofNat (m + 1) :=
      RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
    have := (RatQ.div_le_iff heps).mp hM
    rwa [RatQ.mul_comm] at this
  exact RatQ.le_trans (RatQ.le_trans htri (RatQ.add_le_add ht1 ht2)) (by rw [hsum]; exact hbound)

/-! ### Helper for proving RegReal algebraic identities via fast epsilon limits -/

theorem approx_add_sub_le (x y : RegReal) (m : Nat) :
    RatQ.abs ((add x y).approx m - (x.approx m + y.approx m)) ≤
      RatQ.ofNat 3 * RatQ.invNat (m + 1) := by
  change RatQ.abs ((x.approx (2 * m + 1) + y.approx (2 * m + 1)) - (x.approx m + y.approx m)) ≤ _
  have hsplit : (x.approx (2 * m + 1) + y.approx (2 * m + 1)) - (x.approx m + y.approx m) =
      (x.approx (2 * m + 1) - x.approx m) + (y.approx (2 * m + 1) - y.approx m) := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
    simp only [RatQ.add_assoc, RatQ.add_left_comm]
  rw [hsplit]
  have h1 := RatQ.le_trans (RatQ.abs_add_le _ _)
    (RatQ.add_le_add (x.regular (2 * m + 1) m) (y.regular (2 * m + 1) m))
  have hm_eq : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
  rw [hm_eq] at h1
  have hsum : (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (m + 1)) +
      (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (m + 1)) =
      RatQ.ofNat 3 * RatQ.invNat (m + 1) := by
    have hre : (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (m + 1)) +
        (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (m + 1)) =
        (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (m + 1))) +
        (RatQ.invNat (m + 1) + RatQ.invNat (m + 1)) := by
      simp only [RatQ.add_assoc, RatQ.add_left_comm]
    rw [hre, invNat_double_add (m + 1) (Nat.succ_pos m)]
    have h3 : RatQ.ofNat 3 = 1 + (1 + 1) := by decide
    rw [h3]
    simp only [RatQ.add_mul, RatQ.one_mul]
  rwa [hsum] at h1

theorem approx_mul_sub_le (x y : RegReal) (m : Nat) :
    RatQ.abs ((mul x y).approx m - x.approx m * y.approx m) ≤
      RatQ.ofNat (4 * Nat.max (boundNat x) (boundNat y)) * RatQ.invNat (m + 1) := by
  let K := Nat.max (boundNat x) (boundNat y)
  have hKpos : 0 < K := Nat.lt_of_lt_of_le (boundNat_pos x) (Nat.le_max_left _ _)
  let i := 2 * K * (m + 1) - 1
  have hi : i + 1 = 2 * K * (m + 1) := by
    have : 1 ≤ 2 * K * (m + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hKpos) (Nat.succ_pos m)
    omega
  change RatQ.abs (x.approx i * y.approx i - x.approx m * y.approx m) ≤
    RatQ.ofNat (4 * K) * RatQ.invNat (m + 1)
  have hsplit : x.approx i * y.approx i - x.approx m * y.approx m =
      (x.approx i - x.approx m) * y.approx i + x.approx m * (y.approx i - y.approx m) := by
    rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
        RatQ.add_assoc, ← RatQ.add_assoc (-(x.approx m * y.approx i)), RatQ.neg_add_cancel,
        RatQ.zero_add]
  rw [hsplit]
  have htri := RatQ.abs_add_le ((x.approx i - x.approx m) * y.approx i)
    (x.approx m * (y.approx i - y.approx m))
  rw [RatQ.abs_mul, RatQ.abs_mul] at htri
  have hle_i : RatQ.invNat (2 * K * (m + 1)) ≤ RatQ.invNat (m + 1) :=
    RatQ.invNat_le_invNat (Nat.succ_pos m) (by
      have : 1 ≤ 2 * K := by omega
      have := Nat.mul_le_mul_right (m + 1) this
      rwa [Nat.one_mul] at this)
  have h2eq : RatQ.invNat (m + 1) + RatQ.invNat (m + 1) = RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
    have h2 : RatQ.ofNat 2 = 1 + 1 := by decide
    rw [h2, RatQ.add_mul, RatQ.one_mul]
  have hrx : RatQ.abs (x.approx i - x.approx m) ≤ RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
    have h := x.regular i m
    rw [hi] at h
    exact RatQ.le_trans h (by rw [← h2eq]; exact RatQ.add_le_add_right hle_i _)
  have hry : RatQ.abs (y.approx i - y.approx m) ≤ RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
    have h := y.regular i m
    rw [hi] at h
    exact RatQ.le_trans h (by rw [← h2eq]; exact RatQ.add_le_add_right hle_i _)
  have hx_bd : RatQ.abs (x.approx m) ≤ RatQ.ofNat K :=
    RatQ.le_trans (abs_approx_le_boundNat x m) (RatQ.ofNat_le_ofNat (Nat.le_max_left _ _))
  have hy_bd : RatQ.abs (y.approx i) ≤ RatQ.ofNat K :=
    RatQ.le_trans (abs_approx_le_boundNat y i) (RatQ.ofNat_le_ofNat (Nat.le_max_right _ _))
  have ht1 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hrx (RatQ.abs_nonneg _) hy_bd
  have ht2 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hx_bd (RatQ.abs_nonneg _) hry
  have hsum : RatQ.ofNat 2 * RatQ.invNat (m + 1) * RatQ.ofNat K +
      RatQ.ofNat K * (RatQ.ofNat 2 * RatQ.invNat (m + 1)) =
      RatQ.ofNat (4 * K) * RatQ.invNat (m + 1) := by
    have h22 : RatQ.ofNat 2 + RatQ.ofNat 2 = RatQ.ofNat 4 := by decide
    rw [RatQ.ofNat_mul, ← h22, RatQ.add_mul, RatQ.add_mul]
    congr 1
    · simp only [RatQ.mul_assoc, RatQ.mul_comm]
    · simp only [RatQ.mul_assoc, RatQ.mul_comm]
  exact RatQ.le_trans (RatQ.le_trans htri (RatQ.add_le_add ht1 ht2)) (RatQ.le_of_eq hsum)

private theorem equiv_of_const_invNat {x y : RegReal} (C : Nat)
    (h : ∀ m : Nat, RatQ.abs (x.approx m - y.approx m) ≤ RatQ.ofNat C * RatQ.invNat (m + 1)) :
    equiv x y := by
  apply equiv_of_forall_eps
  intro eps heps
  let M := RatQ.ceilNat (RatQ.ofNat C / eps)
  refine ⟨M, ?_⟩
  intro m hm
  have hbound : RatQ.ofNat C * RatQ.invNat (m + 1) ≤ eps := by
    rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
        RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
    have hM : RatQ.ofNat C / eps ≤ RatQ.ofNat (m + 1) :=
      RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
    have := (RatQ.div_le_iff heps).mp hM
    rwa [RatQ.mul_comm] at this
  exact RatQ.le_trans (h m) hbound

theorem add_comm_equiv (x y : RegReal) : equiv (add x y) (add y x) := by
  intro n
  change RatQ.abs ((x.approx (2 * n + 1) + y.approx (2 * n + 1)) -
      (y.approx (2 * n + 1) + x.approx (2 * n + 1))) ≤ _
  rw [RatQ.add_comm (y.approx (2 * n + 1)), RatQ.sub_self, RatQ.abs_zero]
  exact RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) (RatQ.invNat_nonneg (Nat.succ_pos n))

theorem add_assoc_equiv (x y z : RegReal) : equiv (add (add x y) z) (add x (add y z)) := by
  apply equiv_of_const_invNat 12
  intro m
  have h1 := approx_add_sub_le (add x y) z m
  have h2 := approx_add_sub_le x y m
  have h3 := approx_add_sub_le x (add y z) m
  have h4 := approx_add_sub_le y z m
  have hL : RatQ.abs ((add (add x y) z).approx m - ((x.approx m + y.approx m) + z.approx m)) ≤
      RatQ.ofNat 6 * RatQ.invNat (m + 1) := by
    have htri := RatQ.abs_sub_le ((add (add x y) z).approx m) ((add x y).approx m + z.approx m)
      ((x.approx m + y.approx m) + z.approx m)
    have hmid : ((add x y).approx m + z.approx m) - ((x.approx m + y.approx m) + z.approx m) =
        (add x y).approx m - (x.approx m + y.approx m) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add,
          RatQ.add_assoc, RatQ.add_comm (-(x.approx m + y.approx m)) (-z.approx m),
          ← RatQ.add_assoc (z.approx m), RatQ.add_neg_cancel, RatQ.zero_add]
    rw [hmid] at htri
    have h6 : RatQ.ofNat 3 * RatQ.invNat (m + 1) + RatQ.ofNat 3 * RatQ.invNat (m + 1) =
        RatQ.ofNat 6 * RatQ.invNat (m + 1) := by
      have : RatQ.ofNat 3 + RatQ.ofNat 3 = RatQ.ofNat 6 := by decide
      rw [← RatQ.add_mul, this]
    exact RatQ.le_trans htri (by rw [← h6]; exact RatQ.add_le_add h1 h2)
  have hR : RatQ.abs ((add x (add y z)).approx m - (x.approx m + (y.approx m + z.approx m))) ≤
      RatQ.ofNat 6 * RatQ.invNat (m + 1) := by
    have htri := RatQ.abs_sub_le ((add x (add y z)).approx m) (x.approx m + (add y z).approx m)
      (x.approx m + (y.approx m + z.approx m))
    have hmid : (x.approx m + (add y z).approx m) - (x.approx m + (y.approx m + z.approx m)) =
        (add y z).approx m - (y.approx m + z.approx m) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add,
          RatQ.add_comm (x.approx m), RatQ.add_assoc, ← RatQ.add_assoc (x.approx m),
          RatQ.add_neg_cancel, RatQ.zero_add]
    rw [hmid] at htri
    have h6 : RatQ.ofNat 3 * RatQ.invNat (m + 1) + RatQ.ofNat 3 * RatQ.invNat (m + 1) =
        RatQ.ofNat 6 * RatQ.invNat (m + 1) := by
      have : RatQ.ofNat 3 + RatQ.ofNat 3 = RatQ.ofNat 6 := by decide
      rw [← RatQ.add_mul, this]
    exact RatQ.le_trans htri (by rw [← h6]; exact RatQ.add_le_add h3 h4)
  have htri := RatQ.abs_sub_le ((add (add x y) z).approx m)
    ((x.approx m + y.approx m) + z.approx m) ((add x (add y z)).approx m)
  rw [RatQ.add_assoc (x.approx m) (y.approx m) (z.approx m)] at hL
  rw [RatQ.add_assoc (x.approx m) (y.approx m) (z.approx m),
      RatQ.abs_sub_comm (x.approx m + (y.approx m + z.approx m))] at htri
  have h12 : RatQ.ofNat 6 * RatQ.invNat (m + 1) + RatQ.ofNat 6 * RatQ.invNat (m + 1) =
      RatQ.ofNat 12 * RatQ.invNat (m + 1) := by
    have : RatQ.ofNat 6 + RatQ.ofNat 6 = RatQ.ofNat 12 := by decide
    rw [← RatQ.add_mul, this]
  exact RatQ.le_trans htri (by rw [← h12]; exact RatQ.add_le_add hL hR)

theorem add_zero_equiv (x : RegReal) : equiv (add x (ofRat 0)) x := by
  apply equiv_of_const_invNat 3
  intro m
  have h := approx_add_sub_le x (ofRat 0) m
  change RatQ.abs ((add x (ofRat 0)).approx m - (x.approx m + 0)) ≤ _ at h
  rwa [RatQ.add_zero] at h

theorem add_neg_cancel_equiv (x : RegReal) : equiv (add x (neg x)) (ofRat 0) := by
  intro n
  change RatQ.abs ((x.approx (2 * n + 1) + -x.approx (2 * n + 1)) - 0) ≤ _
  rw [RatQ.add_neg_cancel, RatQ.sub_zero, RatQ.abs_zero]
  exact RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) (RatQ.invNat_nonneg (Nat.succ_pos n))

theorem mul_comm_equiv (x y : RegReal) : equiv (mul x y) (mul y x) := by
  apply equiv_of_const_invNat (8 * Nat.max (boundNat x) (boundNat y))
  intro m
  have h1 := approx_mul_sub_le x y m
  have h2 := approx_mul_sub_le y x m
  have hmc : Nat.max (boundNat y) (boundNat x) = Nat.max (boundNat x) (boundNat y) :=
    Nat.max_comm _ _
  rw [hmc, RatQ.mul_comm (y.approx m)] at h2
  have htri := RatQ.abs_sub_le ((mul x y).approx m) (x.approx m * y.approx m) ((mul y x).approx m)
  rw [RatQ.abs_sub_comm (x.approx m * y.approx m)] at htri
  have h8 : RatQ.ofNat (4 * Nat.max (boundNat x) (boundNat y)) * RatQ.invNat (m + 1) +
      RatQ.ofNat (4 * Nat.max (boundNat x) (boundNat y)) * RatQ.invNat (m + 1) =
      RatQ.ofNat (8 * Nat.max (boundNat x) (boundNat y)) * RatQ.invNat (m + 1) := by
    rw [← RatQ.add_mul, ← RatQ.ofNat_add]
    have he : 4 * Nat.max (boundNat x) (boundNat y) + 4 * Nat.max (boundNat x) (boundNat y) =
        8 * Nat.max (boundNat x) (boundNat y) := by omega
    rw [he]
  exact RatQ.le_trans htri (by rw [← h8]; exact RatQ.add_le_add h1 h2)

theorem one_mul_equiv (x : RegReal) : equiv (mul (ofRat 1) x) x := by
  apply equiv_of_const_invNat (4 * Nat.max (boundNat (ofRat 1)) (boundNat x))
  intro m
  have h := approx_mul_sub_le (ofRat 1) x m
  change RatQ.abs ((mul (ofRat 1) x).approx m - 1 * x.approx m) ≤ _ at h
  rwa [RatQ.one_mul] at h

theorem mul_assoc_equiv (x y z : RegReal) : equiv (mul (mul x y) z) (mul x (mul y z)) := by
  let Kxy := Nat.max (boundNat x) (boundNat y)
  let Kyz := Nat.max (boundNat y) (boundNat z)
  let K1 := Nat.max (boundNat (mul x y)) (boundNat z)
  let K2 := Nat.max (boundNat x) (boundNat (mul y z))
  let C := 4 * K1 + 4 * Kxy * boundNat z + 4 * K2 + 4 * Kyz * boundNat x
  apply equiv_of_const_invNat C
  intro m
  have hL1 := approx_mul_sub_le (mul x y) z m
  have hL2 := approx_mul_sub_le x y m
  have hR1 := approx_mul_sub_le x (mul y z) m
  have hR2 := approx_mul_sub_le y z m
  have hz_bd := abs_approx_le_boundNat z m
  have hx_bd := abs_approx_le_boundNat x m
  have hL : RatQ.abs ((mul (mul x y) z).approx m - x.approx m * y.approx m * z.approx m) ≤
      RatQ.ofNat (4 * K1 + 4 * Kxy * boundNat z) * RatQ.invNat (m + 1) := by
    have htri := RatQ.abs_sub_le ((mul (mul x y) z).approx m)
      ((mul x y).approx m * z.approx m) (x.approx m * y.approx m * z.approx m)
    rw [← RatQ.sub_mul, RatQ.abs_mul] at htri
    have hm2 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hL2 (RatQ.abs_nonneg _) hz_bd
    have hsum : RatQ.ofNat (4 * K1) * RatQ.invNat (m + 1) +
        RatQ.ofNat (4 * Kxy) * RatQ.invNat (m + 1) * RatQ.ofNat (boundNat z) =
        RatQ.ofNat (4 * K1 + 4 * Kxy * boundNat z) * RatQ.invNat (m + 1) := by
      rw [RatQ.ofNat_add, RatQ.add_mul]
      congr 1
      rw [RatQ.ofNat_mul (4 * Kxy), RatQ.mul_assoc, RatQ.mul_comm (RatQ.invNat (m + 1)), ← RatQ.mul_assoc]
    exact RatQ.le_trans htri (by rw [← hsum]; exact RatQ.add_le_add hL1 hm2)
  have hR : RatQ.abs ((mul x (mul y z)).approx m - x.approx m * (y.approx m * z.approx m)) ≤
      RatQ.ofNat (4 * K2 + 4 * Kyz * boundNat x) * RatQ.invNat (m + 1) := by
    have htri := RatQ.abs_sub_le ((mul x (mul y z)).approx m)
      (x.approx m * (mul y z).approx m) (x.approx m * (y.approx m * z.approx m))
    rw [← RatQ.mul_sub, RatQ.abs_mul] at htri
    have hm2 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hx_bd (RatQ.abs_nonneg _) hR2
    have hsum : RatQ.ofNat (4 * K2) * RatQ.invNat (m + 1) +
        RatQ.ofNat (boundNat x) * (RatQ.ofNat (4 * Kyz) * RatQ.invNat (m + 1)) =
        RatQ.ofNat (4 * K2 + 4 * Kyz * boundNat x) * RatQ.invNat (m + 1) := by
      rw [RatQ.ofNat_add, RatQ.add_mul]
      congr 1
      rw [RatQ.ofNat_mul (4 * Kyz), ← RatQ.mul_assoc, RatQ.mul_comm (RatQ.ofNat (boundNat x))]
    exact RatQ.le_trans htri (by rw [← hsum]; exact RatQ.add_le_add hR1 hm2)
  rw [RatQ.mul_assoc] at hL
  have htri := RatQ.abs_sub_le ((mul (mul x y) z).approx m)
    (x.approx m * (y.approx m * z.approx m)) ((mul x (mul y z)).approx m)
  rw [RatQ.abs_sub_comm (x.approx m * (y.approx m * z.approx m))] at htri
  have hC : RatQ.ofNat (4 * K1 + 4 * Kxy * boundNat z) * RatQ.invNat (m + 1) +
      RatQ.ofNat (4 * K2 + 4 * Kyz * boundNat x) * RatQ.invNat (m + 1) =
      RatQ.ofNat C * RatQ.invNat (m + 1) := by
    rw [← RatQ.add_mul, ← RatQ.ofNat_add]
    have he : (4 * K1 + 4 * Kxy * boundNat z) + (4 * K2 + 4 * Kyz * boundNat x) = C := by omega
    rw [he]
  exact RatQ.le_trans htri (by rw [← hC]; exact RatQ.add_le_add hL hR)

theorem mul_add_equiv (x y z : RegReal) : equiv (mul x (add y z)) (add (mul x y) (mul x z)) := by
  let K1 := Nat.max (boundNat x) (boundNat (add y z))
  let Kxy := Nat.max (boundNat x) (boundNat y)
  let Kxz := Nat.max (boundNat x) (boundNat z)
  let C := 4 * K1 + 3 * boundNat x + 3 + 4 * Kxy + 4 * Kxz
  apply equiv_of_const_invNat C
  intro m
  have hL1 := approx_mul_sub_le x (add y z) m
  have hL2 := approx_add_sub_le y z m
  have hR1 := approx_add_sub_le (mul x y) (mul x z) m
  have hR2 := approx_mul_sub_le x y m
  have hR3 := approx_mul_sub_le x z m
  have hx_bd := abs_approx_le_boundNat x m
  have hL : RatQ.abs ((mul x (add y z)).approx m - x.approx m * (y.approx m + z.approx m)) ≤
      RatQ.ofNat (4 * K1 + 3 * boundNat x) * RatQ.invNat (m + 1) := by
    have htri := RatQ.abs_sub_le ((mul x (add y z)).approx m)
      (x.approx m * (add y z).approx m) (x.approx m * (y.approx m + z.approx m))
    rw [← RatQ.mul_sub, RatQ.abs_mul] at htri
    have hm2 := RatQ.mul_le_mul_of_nonneg (RatQ.abs_nonneg _) hx_bd (RatQ.abs_nonneg _) hL2
    have hsum : RatQ.ofNat (4 * K1) * RatQ.invNat (m + 1) +
        RatQ.ofNat (boundNat x) * (RatQ.ofNat 3 * RatQ.invNat (m + 1)) =
        RatQ.ofNat (4 * K1 + 3 * boundNat x) * RatQ.invNat (m + 1) := by
      rw [RatQ.ofNat_add, RatQ.add_mul]
      congr 1
      rw [RatQ.ofNat_mul, ← RatQ.mul_assoc, RatQ.mul_comm (RatQ.ofNat (boundNat x))]
    exact RatQ.le_trans htri (by rw [← hsum]; exact RatQ.add_le_add hL1 hm2)
  have hR : RatQ.abs ((add (mul x y) (mul x z)).approx m -
      (x.approx m * y.approx m + x.approx m * z.approx m)) ≤
      RatQ.ofNat (3 + 4 * Kxy + 4 * Kxz) * RatQ.invNat (m + 1) := by
    have htri := RatQ.abs_sub_le ((add (mul x y) (mul x z)).approx m)
      ((mul x y).approx m + (mul x z).approx m)
      (x.approx m * y.approx m + x.approx m * z.approx m)
    have hsplit : ((mul x y).approx m + (mul x z).approx m) -
        (x.approx m * y.approx m + x.approx m * z.approx m) =
        ((mul x y).approx m - x.approx m * y.approx m) +
        ((mul x z).approx m - x.approx m * z.approx m) := by
      rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add]
      simp only [RatQ.add_assoc, RatQ.add_left_comm]
    rw [hsplit] at htri
    have hmid := RatQ.le_trans (RatQ.abs_add_le _ _) (RatQ.add_le_add hR2 hR3)
    have hsum : RatQ.ofNat 3 * RatQ.invNat (m + 1) +
        (RatQ.ofNat (4 * Kxy) * RatQ.invNat (m + 1) + RatQ.ofNat (4 * Kxz) * RatQ.invNat (m + 1)) =
        RatQ.ofNat (3 + 4 * Kxy + 4 * Kxz) * RatQ.invNat (m + 1) := by
      rw [← RatQ.add_mul, ← RatQ.add_mul, ← RatQ.ofNat_add, ← RatQ.ofNat_add]
      have he : 3 + (4 * Kxy + 4 * Kxz) = 3 + 4 * Kxy + 4 * Kxz := by omega
      rw [he]
    exact RatQ.le_trans htri (by rw [← hsum]; exact RatQ.add_le_add hR1 hmid)
  rw [RatQ.mul_add] at hL
  have htri := RatQ.abs_sub_le ((mul x (add y z)).approx m)
    (x.approx m * y.approx m + x.approx m * z.approx m) ((add (mul x y) (mul x z)).approx m)
  rw [RatQ.abs_sub_comm (x.approx m * y.approx m + x.approx m * z.approx m)] at htri
  have hC : RatQ.ofNat (4 * K1 + 3 * boundNat x) * RatQ.invNat (m + 1) +
      RatQ.ofNat (3 + 4 * Kxy + 4 * Kxz) * RatQ.invNat (m + 1) =
      RatQ.ofNat C * RatQ.invNat (m + 1) := by
    rw [← RatQ.add_mul, ← RatQ.ofNat_add]
    have he : (4 * K1 + 3 * boundNat x) + (3 + 4 * Kxy + 4 * Kxz) = C := by omega
    rw [he]
  exact RatQ.le_trans htri (by rw [← hC]; exact RatQ.add_le_add hL hR)

theorem ofRat_add_equiv (p q : RatQ) : equiv (ofRat (p + q)) (add (ofRat p) (ofRat q)) :=
  equiv_refl (ofRat (p + q))

theorem ofRat_neg_equiv (p : RatQ) : equiv (ofRat (-p)) (neg (ofRat p)) :=
  equiv_refl (ofRat (-p))

theorem ofRat_mul_equiv (p q : RatQ) : equiv (ofRat (p * q)) (mul (ofRat p) (ofRat q)) :=
  equiv_refl (ofRat (p * q))

end RegReal

/-! ### Part 3: Constructive Real Quotient (`CReal`) -/

def CReal : Type := Quot RegReal.equiv

namespace CReal

def mk (x : RegReal) : CReal := Quot.mk RegReal.equiv x
def ofRat (q : RatQ) : CReal := mk (RegReal.ofRat q)

theorem sound {x y : RegReal} (h : RegReal.equiv x y) : mk x = mk y :=
  Quot.sound h

private theorem equiv_of_mk_eq {x y : RegReal} (h : mk x = mk y) : RegReal.equiv x y := by
  let P : CReal → Prop := Quot.lift (fun z => RegReal.equiv x z)
    (fun _ _ hz => propext ⟨fun h1 => RegReal.equiv_trans h1 hz,
      fun h2 => RegReal.equiv_trans h2 (RegReal.equiv_symm hz)⟩)
  have hx : P (mk x) := RegReal.equiv_refl x
  rw [h] at hx
  exact hx

theorem mk_eq_mk_iff (x y : RegReal) : mk x = mk y ↔ RegReal.equiv x y :=
  ⟨equiv_of_mk_eq, sound⟩

theorem ofRat_injective {p q : RatQ} (h : ofRat p = ofRat q) : p = q :=
  (RegReal.ofRat_equiv_iff p q).mp (equiv_of_mk_eq h)

private def lift2 {γ : Sort u} (f : RegReal → RegReal → γ)
    (hf : ∀ x1 x2 y1 y2, RegReal.equiv x1 x2 → RegReal.equiv y1 y2 → f x1 y1 = f x2 y2)
    (x y : CReal) : γ :=
  Quot.lift
    (fun a => Quot.lift (fun b => f a b)
      (fun b1 b2 hb => hf a a b1 b2 (RegReal.equiv_refl a) hb) y)
    (fun a1 a2 ha =>
      Quot.ind
        (β := fun z =>
          Quot.lift (fun b => f a1 b)
            (fun b1 b2 hb => hf a1 a1 b1 b2 (RegReal.equiv_refl a1) hb) z =
          Quot.lift (fun b => f a2 b)
            (fun b1 b2 hb => hf a2 a2 b1 b2 (RegReal.equiv_refl a2) hb) z)
        (fun b => hf a1 a2 b b ha (RegReal.equiv_refl b)) y)
    x

def neg : CReal → CReal :=
  Quot.lift (fun x => mk (RegReal.neg x)) (fun _ _ h => sound (RegReal.neg_resp_equiv h))

def add (x y : CReal) : CReal :=
  lift2 (fun a b => mk (RegReal.add a b))
    (fun _ _ _ _ hx hy => sound (RegReal.add_resp_equiv hx hy)) x y

def sub (x y : CReal) : CReal := add x (neg y)

def mul (x y : CReal) : CReal :=
  lift2 (fun a b => mk (RegReal.mul a b))
    (fun _ _ _ _ hx hy => sound (RegReal.mul_resp_equiv hx hy)) x y

def leRaw (x y : CReal) : Prop :=
  lift2 RegReal.le
    (fun _ _ _ _ hx hy => propext ⟨RegReal.le_resp_equiv hx hy,
      RegReal.le_resp_equiv (RegReal.equiv_symm hx) (RegReal.equiv_symm hy)⟩) x y

/-- Order predicate wrapped in a 1-field `Prop` structure so kernel `whnf` never unfolds `x ≤ y`
    into a `∀ n` binder on concrete `CReal` expressions such as `piCReal` or `phiCReal`. -/
structure le (x y : CReal) : Prop where
  raw : leRaw x y

instance : Add CReal := ⟨add⟩
instance : Neg CReal := ⟨neg⟩
instance : Sub CReal := ⟨sub⟩
instance : Mul CReal := ⟨mul⟩
instance (n : Nat) : OfNat CReal n := ⟨ofRat (RatQ.ofNat n)⟩
instance : LE CReal := ⟨le⟩

theorem add_comm (x y : CReal) : x + y = y + x := by
  induction x using Quot.ind with
  | _ a => induction y using Quot.ind with | _ b => exact sound (RegReal.add_comm_equiv a b)

theorem add_assoc (x y z : CReal) : (x + y) + z = x + (y + z) := by
  induction x using Quot.ind with
  | _ a => induction y using Quot.ind with | _ b => induction z using Quot.ind with
    | _ c => exact sound (RegReal.add_assoc_equiv a b c)

theorem add_left_comm (x y z : CReal) : x + (y + z) = y + (x + z) := by
  rw [← add_assoc, add_comm x y, add_assoc]

theorem add_zero (x : CReal) : x + 0 = x := by
  induction x using Quot.ind with | _ a => exact sound (RegReal.add_zero_equiv a)

theorem zero_add (x : CReal) : 0 + x = x := by
  rw [add_comm, add_zero]

theorem add_neg_cancel (x : CReal) : x + (-x) = 0 := by
  induction x using Quot.ind with | _ a => exact sound (RegReal.add_neg_cancel_equiv a)

theorem neg_add_cancel (x : CReal) : (-x) + x = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (x y : CReal) : x - y = x + (-y) := rfl
theorem sub_self (x : CReal) : x - x = 0 := add_neg_cancel x

theorem neg_zero : -(0 : CReal) = 0 := by
  have := add_neg_cancel (0 : CReal)
  rwa [zero_add] at this

theorem sub_zero (x : CReal) : x - 0 = x := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (x : CReal) : 0 - x = -x := by
  rw [sub_eq_add_neg, zero_add]

theorem neg_neg (x : CReal) : -(-x) = x := by
  have h : (-x) + x = 0 := neg_add_cancel x
  calc -(-x) = -(-x) + 0 := (add_zero _).symm
    _ = -(-x) + ((-x) + x) := by rw [h]
    _ = (-(-x) + (-x)) + x := (add_assoc _ _ _).symm
    _ = 0 + x := by rw [neg_add_cancel]
    _ = x := zero_add x

theorem neg_add (x y : CReal) : -(x + y) = (-x) + (-y) := by
  have h : (x + y) + ((-x) + (-y)) = 0 := by
    rw [add_assoc, add_left_comm y (-x), ← add_assoc, add_neg_cancel, zero_add, add_neg_cancel]
  calc -(x + y) = -(x + y) + 0 := (add_zero _).symm
    _ = -(x + y) + ((x + y) + ((-x) + (-y))) := by rw [h]
    _ = (-(x + y) + (x + y)) + ((-x) + (-y)) := (add_assoc _ _ _).symm
    _ = 0 + ((-x) + (-y)) := by rw [neg_add_cancel]
    _ = (-x) + (-y) := zero_add _

theorem neg_sub (x y : CReal) : -(x - y) = y - x := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]

theorem sub_add_cancel (x y : CReal) : (x - y) + y = x := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem add_sub_cancel (x y : CReal) : (x + y) - y = x := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem mul_comm (x y : CReal) : x * y = y * x := by
  induction x using Quot.ind with
  | _ a => induction y using Quot.ind with | _ b => exact sound (RegReal.mul_comm_equiv a b)

theorem mul_assoc (x y z : CReal) : (x * y) * z = x * (y * z) := by
  induction x using Quot.ind with
  | _ a => induction y using Quot.ind with | _ b => induction z using Quot.ind with
    | _ c => exact sound (RegReal.mul_assoc_equiv a b c)

theorem mul_left_comm (x y z : CReal) : x * (y * z) = y * (x * z) := by
  rw [← mul_assoc, mul_comm x y, mul_assoc]

theorem one_mul (x : CReal) : 1 * x = x := by
  induction x using Quot.ind with | _ a => exact sound (RegReal.one_mul_equiv a)

theorem mul_one (x : CReal) : x * 1 = x := by
  rw [mul_comm, one_mul]

theorem mul_add (x y z : CReal) : x * (y + z) = x * y + x * z := by
  induction x using Quot.ind with
  | _ a => induction y using Quot.ind with | _ b => induction z using Quot.ind with
    | _ c => exact sound (RegReal.mul_add_equiv a b c)

theorem add_mul (x y z : CReal) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem zero_mul (x : CReal) : (0 : CReal) * x = 0 := by
  have h : (0 : CReal) * x + (0 : CReal) * x = (0 : CReal) * x := by
    rw [← add_mul, add_zero]
  have h2 := congrArg (fun t => t - (0 : CReal) * x) h
  rwa [add_sub_cancel, sub_self] at h2

theorem mul_zero (x : CReal) : x * (0 : CReal) = 0 := by
  rw [mul_comm, zero_mul]

theorem neg_mul (x y : CReal) : (-x) * y = -(x * y) := by
  have h : x * y + (-x) * y = 0 := by rw [← add_mul, add_neg_cancel, zero_mul]
  calc (-x) * y = (-(x * y) + x * y) + (-x) * y := by rw [neg_add_cancel, zero_add]
    _ = -(x * y) + (x * y + (-x) * y) := add_assoc _ _ _
    _ = -(x * y) + 0 := by rw [h]
    _ = -(x * y) := add_zero _

theorem mul_neg (x y : CReal) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem mul_sub (x y z : CReal) : x * (y - z) = x * y - x * z := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (x y z : CReal) : (x - y) * z = x * z - y * z := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem ofRat_add (p q : RatQ) : ofRat (p + q) = ofRat p + ofRat q :=
  sound (RegReal.ofRat_add_equiv p q)

theorem ofRat_neg (p : RatQ) : ofRat (-p) = -ofRat p :=
  sound (RegReal.ofRat_neg_equiv p)

theorem ofRat_sub (p q : RatQ) : ofRat (p - q) = ofRat p - ofRat q := by
  rw [RatQ.sub_eq_add_neg, ofRat_add, ofRat_neg, ← sub_eq_add_neg]

theorem ofRat_mul (p q : RatQ) : ofRat (p * q) = ofRat p * ofRat q :=
  sound (RegReal.ofRat_mul_equiv p q)

theorem le_refl (x : CReal) : x ≤ x := by
  induction x using Quot.ind with | _ a => exact ⟨RegReal.le_refl a⟩

theorem le_trans {x y z : CReal} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  induction x using Quot.ind with
  | _ a => induction y using Quot.ind with | _ b => induction z using Quot.ind with
    | _ c => exact ⟨RegReal.le_trans hxy.raw hyz.raw⟩

theorem le_antisymm {x y : CReal} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  induction x using Quot.ind with
  | _ a => induction y using Quot.ind with | _ b => exact sound (RegReal.le_antisymm_equiv hxy.raw hyx.raw)

theorem ofRat_le_ofRat {p q : RatQ} : ofRat p ≤ ofRat q ↔ p ≤ q :=
  ⟨fun h => (RegReal.ofRat_le_iff p q).mp h.raw, fun h => ⟨(RegReal.ofRat_le_iff p q).mpr h⟩⟩

end CReal

/-! ### Part 4: Nested Interval Towers (`NestedTower`) -/

structure NestedTower where
  iv          : Nat → RatInterval
  nested      : ∀ k : Nat, RatInterval.subInterval (iv (k + 1)) (iv k)
  width_bound : ∀ k : Nat, (iv k).width ≤ RatQ.invNat (k + 1)

namespace NestedTower

theorem subInterval_of_le (T : NestedTower) :
    ∀ {m n : Nat}, m ≤ n → RatInterval.subInterval (T.iv n) (T.iv m) := by
  intro m n h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact ⟨RatQ.le_refl _, RatQ.le_refl _⟩
  | succ d ih =>
    have hstep := T.nested (m + d)
    exact ⟨RatQ.le_trans ih.1 hstep.1, RatQ.le_trans hstep.2 ih.2⟩

def toRegReal (T : NestedTower) : RegReal where
  approx k := (T.iv k).midpoint
  regular m n := by
    rcases Nat.le_total m n with h | h
    · have hsub := T.subInterval_of_le h
      have hmem_m := (T.iv m).midpoint_mem
      have hmem_n := RatInterval.subInterval_contains hsub (T.iv n).midpoint_mem
      have habs := RatInterval.abs_sub_le_width hmem_m hmem_n
      have hle := RatQ.le_trans habs (T.width_bound m)
      have hadd := RatQ.add_le_add_left (RatQ.invNat_nonneg (Nat.succ_pos n)) (RatQ.invNat (m + 1))
      rw [RatQ.add_zero] at hadd
      exact RatQ.le_trans hle hadd
    · have hsub := T.subInterval_of_le h
      have hmem_n := (T.iv n).midpoint_mem
      have hmem_m := RatInterval.subInterval_contains hsub (T.iv m).midpoint_mem
      have habs := RatInterval.abs_sub_le_width hmem_m hmem_n
      have hle := RatQ.le_trans habs (T.width_bound n)
      have hadd := RatQ.add_le_add_right (RatQ.invNat_nonneg (Nat.succ_pos m)) (RatQ.invNat (n + 1))
      rw [RatQ.zero_add] at hadd
      exact RatQ.le_trans hle hadd

def toCReal (T : NestedTower) : CReal := CReal.mk T.toRegReal

theorem lo_le_toCReal (T : NestedTower) (k : Nat) :
    CReal.ofRat (T.iv k).lo ≤ T.toCReal := by
  refine ⟨?_⟩
  change RegReal.le (RegReal.ofRat (T.iv k).lo) T.toRegReal
  apply RegReal.le_of_forall_eps
  intro eps heps
  refine ⟨k, ?_⟩
  intro m hm
  have hsub := T.subInterval_of_le hm
  have hmem := RatInterval.subInterval_contains hsub (T.iv m).midpoint_mem
  have h1 : (T.iv k).lo ≤ (T.iv m).midpoint := hmem.1
  have h2 := RatQ.add_le_add h1 (RatQ.le_of_lt heps)
  rwa [RatQ.add_zero] at h2

theorem toCReal_le_hi (T : NestedTower) (k : Nat) :
    T.toCReal ≤ CReal.ofRat (T.iv k).hi := by
  refine ⟨?_⟩
  change RegReal.le T.toRegReal (RegReal.ofRat (T.iv k).hi)
  apply RegReal.le_of_forall_eps
  intro eps heps
  refine ⟨k, ?_⟩
  intro m hm
  have hsub := T.subInterval_of_le hm
  have hmem := RatInterval.subInterval_contains hsub (T.iv m).midpoint_mem
  have h1 : (T.iv m).midpoint ≤ (T.iv k).hi := hmem.2
  have h2 := RatQ.add_le_add h1 (RatQ.le_of_lt heps)
  rwa [RatQ.add_zero] at h2

end NestedTower

end TrigCReal
