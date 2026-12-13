/-
SPDX-License-Identifier: Apache-2.0
TrigCReal/SqrtCReal.lean

Constructive square roots on pure-Init `CReal` (`sqrtOfCReal`, `sqrtCReal`,
`sqrt2CReal`, `sqrt3CReal`, `sqrt5CReal`, `phiCReal`) and reusable order/algebra
helpers (`creal_le_of_forall_add_invNat`, `creal_le_of_sq_le_of_nonneg`,
`creal_eq_of_sq_eq_of_nonneg`, `creal_eq_zero_of_mul_eq_zero_of_pos_bound`,
`creal_eq_zero_of_sq_eq_zero`, `CReal.lt`, `creal_pow`).

Axioms used: propext and Quot.sound only (zero Classical.choice, zero sorryAx,
zero Lean.ofReduceBool / Lean.ofReduceNat / Lean.trustCompiler, zero Mathlib).
-/

import TrigCReal.ChebyshevNiven

namespace TrigCReal

/-! ### Part 1: Rational max/min/clamp and arithmetic helpers -/

def ratMax (a b : RatQ) : RatQ :=
  if a ≤ b then b else a

def ratMin (a b : RatQ) : RatQ :=
  if a ≤ b then a else b

def ratClamp (lo hi x : RatQ) : RatQ :=
  ratMin hi (ratMax lo x)

theorem ratQ_lt_or_le (x y : RatQ) : x < y ∨ y ≤ x := by
  by_cases h : y ≤ x
  · exact Or.inr h
  · left
    rcases RatQ.le_total x y with hxy | hyx
    · exact (RatQ.lt_iff_le_not_le x y).mpr ⟨hxy, h⟩
    · exact False.elim (h hyx)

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
    rcases RatQ.le_total a b with hab | hba
    · exact False.elim (h hab)
    · exact hba

theorem ratMax_le_iff {a b c : RatQ} : ratMax a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  constructor
  · intro h
    exact ⟨RatQ.le_trans (le_ratMax_left a b) h, RatQ.le_trans (le_ratMax_right a b) h⟩
  · rintro ⟨ha, hb⟩
    unfold ratMax
    split
    · exact hb
    · exact ha

theorem ratMin_le_left (a b : RatQ) : ratMin a b ≤ a := by
  unfold ratMin
  split
  · exact RatQ.le_refl a
  · rename_i h
    rcases RatQ.le_total a b with hab | hba
    · exact False.elim (h hab)
    · exact hba

theorem ratMin_le_right (a b : RatQ) : ratMin a b ≤ b := by
  unfold ratMin
  split
  · assumption
  · exact RatQ.le_refl b

theorem le_ratMin_iff {a b c : RatQ} : c ≤ ratMin a b ↔ c ≤ a ∧ c ≤ b := by
  constructor
  · intro h
    exact ⟨RatQ.le_trans h (ratMin_le_left a b), RatQ.le_trans h (ratMin_le_right a b)⟩
  · rintro ⟨ha, hb⟩
    unfold ratMin
    split
    · exact ha
    · exact hb

theorem ratMax_eq_right {a b : RatQ} (h : a ≤ b) : ratMax a b = b := by
  unfold ratMax; simp [h]

theorem ratMax_eq_left {a b : RatQ} (h : b ≤ a) : ratMax a b = a := by
  unfold ratMax
  split
  · rename_i hab; exact RatQ.le_antisymm h hab
  · rfl

theorem ratMin_eq_left {a b : RatQ} (h : a ≤ b) : ratMin a b = a := by
  unfold ratMin; simp [h]

theorem ratMin_eq_right {a b : RatQ} (h : b ≤ a) : ratMin a b = b := by
  unfold ratMin
  split
  · rename_i hab; exact RatQ.le_antisymm hab h
  · rfl

theorem ratClamp_bounds {lo hi : RatQ} (h : lo ≤ hi) (x : RatQ) :
    lo ≤ ratClamp lo hi x ∧ ratClamp lo hi x ≤ hi := by
  unfold ratClamp
  constructor
  · exact le_ratMin_iff.mpr ⟨h, le_ratMax_left lo x⟩
  · exact ratMin_le_left hi (ratMax lo x)

theorem ratClamp_eq_self {lo hi x : RatQ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    ratClamp lo hi x = x := by
  unfold ratClamp
  rw [ratMax_eq_right hlo, ratMin_eq_right hhi]

theorem abs_ratMax_sub_le (c x y : RatQ) :
    RatQ.abs (ratMax c x - ratMax c y) ≤ RatQ.abs (x - y) := by
  unfold ratMax
  split <;> split
  · exact RatQ.le_refl _
  · rename_i hx hy
    have hy' : y ≤ c := (RatQ.le_total c y).resolve_left hy
    rw [RatQ.abs_of_nonneg (RatQ.sub_nonneg_iff.mpr hx)]
    exact RatQ.le_trans (RatQ.sub_le_sub (RatQ.le_refl x) hy') (RatQ.le_abs_self (x - y))
  · rename_i hx hy
    have hx' : x ≤ c := (RatQ.le_total c x).resolve_left hx
    rw [RatQ.abs_sub_comm c y, RatQ.abs_of_nonneg (RatQ.sub_nonneg_iff.mpr hy), RatQ.abs_sub_comm x y]
    exact RatQ.le_trans (RatQ.sub_le_sub (RatQ.le_refl y) hx') (RatQ.le_abs_self (y - x))
  · rw [RatQ.sub_self, RatQ.abs_zero]; exact RatQ.abs_nonneg _

theorem abs_ratMin_sub_le (c x y : RatQ) :
    RatQ.abs (ratMin c x - ratMin c y) ≤ RatQ.abs (x - y) := by
  unfold ratMin
  split <;> split
  · rw [RatQ.sub_self, RatQ.abs_zero]; exact RatQ.abs_nonneg _
  · rename_i hx hy
    have hy' : y ≤ c := (RatQ.le_total c y).resolve_left hy
    rw [RatQ.abs_of_nonneg (RatQ.sub_nonneg_iff.mpr hy')]
    exact RatQ.le_trans (RatQ.sub_le_sub hx (RatQ.le_refl y)) (RatQ.le_abs_self (x - y))
  · rename_i hx hy
    have hx' : x ≤ c := (RatQ.le_total c x).resolve_left hx
    rw [RatQ.abs_sub_comm x c, RatQ.abs_of_nonneg (RatQ.sub_nonneg_iff.mpr hx'), RatQ.abs_sub_comm x y]
    exact RatQ.le_trans (RatQ.sub_le_sub hy (RatQ.le_refl x)) (RatQ.le_abs_self (y - x))
  · exact RatQ.le_refl _

theorem abs_ratClamp_sub_le (lo hi x y : RatQ) :
    RatQ.abs (ratClamp lo hi x - ratClamp lo hi y) ≤ RatQ.abs (x - y) :=
  RatQ.le_trans (abs_ratMin_sub_le hi _ _) (abs_ratMax_sub_le lo x y)

theorem nat_succ_le_pow_two : ∀ n : Nat, n + 1 ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := nat_succ_le_pow_two n
    rw [Nat.pow_succ]
    omega

theorem ratQ_le_of_sq_le {a b : RatQ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a * a ≤ b * b) :
    a ≤ b := by
  rcases ratQ_lt_or_le b a with hlt | hle
  · have hpos : 0 < a - b := by
      rw [RatQ.lt_iff_le_not_le] at hlt ⊢
      constructor
      · exact RatQ.sub_nonneg_iff.mpr hlt.1
      · intro h0
        have hba := RatQ.add_le_add_right h0 b
        rw [RatQ.sub_add_cancel, RatQ.zero_add] at hba
        exact hlt.2 hba
    have hsum_pos : 0 < a + b := by
      have h1 : 0 < a := RatQ.lt_of_le_of_lt hb hlt
      have h2 := RatQ.add_le_add_left hb a
      rw [RatQ.add_zero] at h2
      exact RatQ.lt_of_lt_of_le h1 h2
    have hprod : 0 < (a - b) * (a + b) := RatQ.mul_pos hpos hsum_pos
    have hdiff : (a - b) * (a + b) = a * a - b * b := by
      rw [RatQ.sub_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_comm b a,
          RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.add_assoc, ← RatQ.add_assoc (a * b),
          RatQ.add_neg_cancel, RatQ.zero_add, ← RatQ.sub_eq_add_neg]
    rw [hdiff] at hprod
    have hle0 : a * a - b * b ≤ 0 := by
      have h1 := RatQ.sub_le_sub h (RatQ.le_refl (b * b))
      rwa [RatQ.sub_self] at h1
    exact False.elim (RatQ.not_le_of_lt hprod hle0)
  · exact hle

/-! ### Part 2: Reusable `CReal` order, power, strict inequality, and zero-product lemmas -/

def creal_pow (x : CReal) : Nat → CReal
  | 0 => 1
  | n + 1 => creal_pow x n * x

theorem creal_pow_zero (x : CReal) : creal_pow x 0 = 1 := rfl
theorem creal_pow_succ (x : CReal) (n : Nat) : creal_pow x (n + 1) = creal_pow x n * x := rfl
theorem creal_pow_one (x : CReal) : creal_pow x 1 = x := CReal.one_mul x

theorem creal_ofRat_pow (q : RatQ) : ∀ n : Nat, CReal.ofRat (q ^ n) = creal_pow (CReal.ofRat q) n
  | 0 => rfl
  | n + 1 => by
    rw [RatQ.pow_succ, CReal.ofRat_mul, creal_ofRat_pow q n, creal_pow_succ]

theorem creal_mul_pow (x y : CReal) : ∀ n : Nat,
    creal_pow (x * y) n = creal_pow x n * creal_pow y n
  | 0 => by rw [creal_pow_zero, creal_pow_zero, creal_pow_zero, CReal.one_mul]
  | n + 1 => by
    rw [creal_pow_succ, creal_mul_pow x y n, creal_pow_succ, creal_pow_succ]
    calc (creal_pow x n * creal_pow y n) * (x * y)
        = creal_pow x n * (creal_pow y n * (x * y)) := CReal.mul_assoc _ _ _
      _ = creal_pow x n * (x * (creal_pow y n * y)) := by rw [CReal.mul_left_comm (creal_pow y n) x y]
      _ = (creal_pow x n * x) * (creal_pow y n * y) := (CReal.mul_assoc _ _ _).symm

theorem creal_pow_add (x : CReal) (m : Nat) : ∀ n : Nat,
    creal_pow x (m + n) = creal_pow x m * creal_pow x n
  | 0 => by rw [Nat.add_zero, creal_pow_zero, CReal.mul_one]
  | n + 1 => by
    rw [Nat.add_succ, creal_pow_succ, creal_pow_add x m n, creal_pow_succ, CReal.mul_assoc]

/-- Bishop constructive strict inequality on `CReal`. -/
def CReal.lt (x y : CReal) : Prop :=
  ∃ eps : RatQ, 0 < eps ∧ x + CReal.ofRat eps ≤ y

theorem creal_not_le_of_lt {x y : CReal} (h : CReal.lt x y) : ¬ (y ≤ x) := by
  intro hyx
  rcases h with ⟨eps, heps, hle⟩
  have h1 : x + CReal.ofRat eps ≤ x := CReal.le_trans hle hyx
  have h2 := creal_add_le_add h1 (CReal.le_refl (-x))
  rw [CReal.add_comm x (CReal.ofRat eps), CReal.add_assoc, CReal.add_neg_cancel, CReal.add_zero] at h2
  have h3 : eps ≤ 0 := CReal.ofRat_le_ofRat.mp h2
  exact RatQ.not_le_of_lt heps h3

theorem creal_ne_of_lt {x y : CReal} (h : CReal.lt x y) : x ≠ y := by
  intro heq
  subst heq
  exact creal_not_le_of_lt h (CReal.le_refl x)

theorem creal_lt_of_ofRat_lt {p q : RatQ} (h : p < q) :
    CReal.lt (CReal.ofRat p) (CReal.ofRat q) := by
  refine ⟨q - p, ?_, ?_⟩
  · rw [RatQ.lt_iff_le_not_le] at h ⊢
    refine ⟨RatQ.sub_nonneg_iff.mpr h.1, ?_⟩
    intro h0
    have h1 := RatQ.add_le_add_right h0 p
    rw [RatQ.sub_add_cancel, RatQ.zero_add] at h1
    exact h.2 h1
  · rw [← CReal.ofRat_add, RatQ.add_comm, RatQ.sub_add_cancel]
    exact CReal.le_refl _

/-- Key workhorse: if `a ≤ b + c / (k + 1)` for all `k : Nat` (with `0 ≤ c`), then `a ≤ b`. -/
theorem creal_le_of_forall_add_invNat {a b : CReal} {c : RatQ} (hc : 0 ≤ c)
    (h : ∀ k : Nat, a ≤ b + CReal.ofRat (c * RatQ.invNat (k + 1))) : a ≤ b := by
  induction a using Quot.ind with
  | _ u =>
    induction b using Quot.ind with
    | _ v =>
      refine ⟨?_⟩
      change RegReal.le u v
      apply RegReal.le_of_forall_eps
      intro eps heps
      let B : RatQ := c + RatQ.ofNat 5
      have hB : 0 < B := by
        have h5 : (0 : RatQ) < RatQ.ofNat 5 := RatQ.ofNat_pos (by decide)
        have := RatQ.add_le_add_left hc (RatQ.ofNat 5)
        rw [RatQ.add_comm] at this
        have hle : RatQ.ofNat 5 ≤ B := by
          have := RatQ.add_le_add_right hc (RatQ.ofNat 5)
          rwa [RatQ.zero_add] at this
        exact RatQ.lt_of_lt_of_le h5 hle
      let M := RatQ.ceilNat (B / eps)
      refine ⟨M, ?_⟩
      intro m hm
      have hk := h m
      have hm_le : u.approx m ≤
          (RegReal.add v (RegReal.ofRat (c * RatQ.invNat (m + 1)))).approx m +
            RatQ.ofNat 2 * RatQ.invNat (m + 1) := hk.raw m
      have hadd_app := RegReal.approx_add_sub_le v (RegReal.ofRat (c * RatQ.invNat (m + 1))) m
      have hv_add : (RegReal.add v (RegReal.ofRat (c * RatQ.invNat (m + 1)))).approx m ≤
          (v.approx m + c * RatQ.invNat (m + 1)) + RatQ.ofNat 3 * RatQ.invNat (m + 1) := by
        have ha := (RatQ.abs_le_iff.mp hadd_app).2
        change (RegReal.add v (RegReal.ofRat (c * RatQ.invNat (m + 1)))).approx m -
          (v.approx m + c * RatQ.invNat (m + 1)) ≤ _ at ha
        have hb := RatQ.add_le_add_right ha (v.approx m + c * RatQ.invNat (m + 1))
        rwa [RatQ.sub_add_cancel, RatQ.add_comm] at hb
      have h1 := RatQ.le_trans hm_le (RatQ.add_le_add_right hv_add _)
      have hre : v.approx m + c * RatQ.invNat (m + 1) + RatQ.ofNat 3 * RatQ.invNat (m + 1) +
          RatQ.ofNat 2 * RatQ.invNat (m + 1) = v.approx m + B * RatQ.invNat (m + 1) := by
        have h32 : RatQ.ofNat 3 + RatQ.ofNat 2 = RatQ.ofNat 5 := by decide
        calc v.approx m + c * RatQ.invNat (m + 1) + RatQ.ofNat 3 * RatQ.invNat (m + 1) +
              RatQ.ofNat 2 * RatQ.invNat (m + 1)
            = v.approx m + (c * RatQ.invNat (m + 1) +
              (RatQ.ofNat 3 * RatQ.invNat (m + 1) + RatQ.ofNat 2 * RatQ.invNat (m + 1))) := by
                simp only [RatQ.add_assoc]
          _ = v.approx m + (c + (RatQ.ofNat 3 + RatQ.ofNat 2)) * RatQ.invNat (m + 1) := by
                rw [← RatQ.add_mul, ← RatQ.add_mul]
          _ = v.approx m + B * RatQ.invNat (m + 1) := by rw [h32]
      rw [hre] at h1
      have hBeps : B * RatQ.invNat (m + 1) ≤ eps := by
        rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
            RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
        have hM : B / eps ≤ RatQ.ofNat (m + 1) :=
          RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
        have := (RatQ.div_le_iff heps).mp hM
        rwa [RatQ.mul_comm] at this
      exact RatQ.le_trans h1 (RatQ.add_le_add_left hBeps _)

theorem creal_nonneg_of_mul_nonneg_cancel_left {x : CReal} {c : RatQ} (hc : 0 < c)
    (h : 0 ≤ CReal.ofRat c * x) : 0 ≤ x := by
  have hinv_pos : 0 < RatQ.inv c := RatQ.inv_pos hc
  have hmul := creal_mul_le_mul_of_nonneg (CReal.le_refl 0)
    (CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt hinv_pos)) (CReal.le_refl 0) h
  rw [CReal.mul_zero, ← CReal.mul_assoc, ← CReal.ofRat_mul,
      RatQ.inv_mul_cancel (RatQ.ne_of_gt hc)] at hmul
  change (0 : CReal) ≤ 1 * x at hmul
  rwa [CReal.one_mul] at hmul

theorem creal_le_of_mul_le_mul_left {a b : CReal} {c : RatQ} (hc : 0 < c)
    (h : CReal.ofRat c * a ≤ CReal.ofRat c * b) : a ≤ b := by
  rw [← creal_sub_nonneg_iff] at h ⊢
  rw [← CReal.mul_sub] at h
  exact creal_nonneg_of_mul_nonneg_cancel_left hc h

theorem creal_eq_of_mul_eq_mul_left {a b : CReal} {c : RatQ} (hc : 0 < c)
    (h : CReal.ofRat c * a = CReal.ofRat c * b) : a = b :=
  CReal.le_antisymm
    (creal_le_of_mul_le_mul_left hc (by rw [h]; exact CReal.le_refl _))
    (creal_le_of_mul_le_mul_left hc (by rw [h]; exact CReal.le_refl _))

/-- If `x * y = 0` and `y` is bounded below by a positive rational `c > 0`, then `x = 0`. -/
theorem creal_eq_zero_of_mul_eq_zero_of_pos_bound {x y : CReal} {c : RatQ}
    (hc : 0 < c) (hy : CReal.ofRat c ≤ y) (hxy : x * y = 0) : x = 0 := by
  have hle0 : ∀ z : CReal, z * y = 0 → z ≤ 0 := by
    intro z hzy
    induction z using Quot.ind with
    | _ u =>
      refine ⟨?_⟩
      change RegReal.le u (RegReal.ofRat 0)
      intro m
      change u.approx m ≤ 0 + RatQ.ofNat 2 * RatQ.invNat (m + 1)
      rw [RatQ.zero_add]
      rcases ratQ_lt_or_le (RatQ.invNat (m + 1)) (u.approx m) with hgt | hle
      · have hpos : 0 < u.approx m - RatQ.invNat (m + 1) := by
          rw [RatQ.lt_iff_le_not_le] at hgt ⊢
          refine ⟨RatQ.sub_nonneg_iff.mpr hgt.1, ?_⟩
          intro h0
          have h1 := RatQ.add_le_add_right h0 (RatQ.invNat (m + 1))
          rw [RatQ.sub_add_cancel, RatQ.zero_add] at h1
          exact hgt.2 h1
        have hub := (regReal_approx_bounds u m).1
        have hzy' : CReal.mk u * y = 0 := hzy
        have hprod := creal_mul_le_mul_of_nonneg
          (CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt hpos)) hub
          (CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt hc)) hy
        rw [hzy', ← CReal.ofRat_mul] at hprod
        have hle_zero : (u.approx m - RatQ.invNat (m + 1)) * c ≤ 0 :=
          CReal.ofRat_le_ofRat.mp hprod
        exact False.elim (RatQ.not_le_of_lt (RatQ.mul_pos hpos hc) hle_zero)
      · have h12 : (1 : RatQ) ≤ RatQ.ofNat 2 := by decide
        have := RatQ.mul_le_mul_of_nonneg_right h12 (RatQ.invNat_nonneg (Nat.succ_pos m))
        rw [RatQ.one_mul] at this
        exact RatQ.le_trans hle this
  apply CReal.le_antisymm (hle0 x hxy)
  have hneg : (-x) * y = 0 := by rw [CReal.neg_mul, hxy, CReal.neg_zero]
  have hnx := hle0 (-x) hneg
  have h1 := creal_neg_le_neg hnx
  rwa [CReal.neg_zero, CReal.neg_neg] at h1

/-- If `x * x = 0` on `CReal`, then `x = 0`. -/
theorem creal_eq_zero_of_sq_eq_zero {x : CReal} (h : x * x = 0) : x = 0 := by
  have hle0 : ∀ z : CReal, z * z = 0 → z ≤ 0 := by
    intro z hzz
    induction z using Quot.ind with
    | _ u =>
      refine ⟨?_⟩
      change RegReal.le u (RegReal.ofRat 0)
      intro m
      change u.approx m ≤ 0 + RatQ.ofNat 2 * RatQ.invNat (m + 1)
      rw [RatQ.zero_add]
      rcases ratQ_lt_or_le (RatQ.invNat (m + 1)) (u.approx m) with hgt | hle
      · have hpos : 0 < u.approx m - RatQ.invNat (m + 1) := by
          rw [RatQ.lt_iff_le_not_le] at hgt ⊢
          refine ⟨RatQ.sub_nonneg_iff.mpr hgt.1, ?_⟩
          intro h0
          have h1 := RatQ.add_le_add_right h0 (RatQ.invNat (m + 1))
          rw [RatQ.sub_add_cancel, RatQ.zero_add] at h1
          exact hgt.2 h1
        have hub := (regReal_approx_bounds u m).1
        have hzz' : CReal.mk u * CReal.mk u = 0 := hzz
        have hprod := creal_mul_le_mul_of_nonneg
          (CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt hpos)) hub
          (CReal.ofRat_le_ofRat.mpr (RatQ.le_of_lt hpos)) hub
        rw [hzz', ← CReal.ofRat_mul] at hprod
        have hle_zero : (u.approx m - RatQ.invNat (m + 1)) * (u.approx m - RatQ.invNat (m + 1)) ≤ 0 :=
          CReal.ofRat_le_ofRat.mp hprod
        exact False.elim (RatQ.not_le_of_lt (RatQ.mul_pos hpos hpos) hle_zero)
      · have h12 : (1 : RatQ) ≤ RatQ.ofNat 2 := by decide
        have := RatQ.mul_le_mul_of_nonneg_right h12 (RatQ.invNat_nonneg (Nat.succ_pos m))
        rw [RatQ.one_mul] at this
        exact RatQ.le_trans hle this
  apply CReal.le_antisymm (hle0 x h)
  have hneg : (-x) * (-x) = 0 := by rw [CReal.neg_mul, CReal.mul_neg, CReal.neg_neg, h]
  have hnx := hle0 (-x) hneg
  have h1 := creal_neg_le_neg hnx
  rwa [CReal.neg_zero, CReal.neg_neg] at h1

theorem creal_clamp_approx_bounds (u : RegReal) {lo hi : RatQ} (hlohi : lo ≤ hi)
    (hlo : CReal.ofRat lo ≤ CReal.mk u) (hhi : CReal.mk u ≤ CReal.ofRat hi) (m : Nat) :
    RatQ.abs (u.approx m - ratClamp lo hi (u.approx m)) ≤ RatQ.invNat (m + 1) := by
  have hub := regReal_approx_bounds u m
  have hlo_le : lo ≤ u.approx m + RatQ.invNat (m + 1) :=
    CReal.ofRat_le_ofRat.mp (CReal.le_trans hlo hub.2)
  have hhi_le : u.approx m - RatQ.invNat (m + 1) ≤ hi :=
    CReal.ofRat_le_ofRat.mp (CReal.le_trans hub.1 hhi)
  rcases RatQ.le_total lo (u.approx m) with h1 | h1
  · rcases RatQ.le_total (u.approx m) hi with h2 | h2
    · rw [ratClamp_eq_self h1 h2, RatQ.sub_self, RatQ.abs_zero]
      exact RatQ.invNat_nonneg (Nat.succ_pos m)
    · unfold ratClamp
      rw [ratMax_eq_right h1, ratMin_eq_left h2]
      rw [RatQ.abs_of_nonneg (RatQ.sub_nonneg_iff.mpr h2)]
      have h3 := RatQ.add_le_add_right hhi_le (RatQ.invNat (m + 1))
      rw [RatQ.sub_add_cancel] at h3
      have h4 := RatQ.sub_le_sub h3 (RatQ.le_refl hi)
      rwa [RatQ.add_comm hi, RatQ.add_sub_cancel] at h4
  · unfold ratClamp
    rw [ratMax_eq_left h1, ratMin_eq_right hlohi]
    rw [RatQ.abs_sub_comm, RatQ.abs_of_nonneg (RatQ.sub_nonneg_iff.mpr h1)]
    have h4 := RatQ.sub_le_sub hlo_le (RatQ.le_refl (u.approx m))
    rwa [RatQ.add_comm (u.approx m), RatQ.add_sub_cancel] at h4

/-- Constructive square-order cancellation for nonnegative `CReal`s:
    `0 ≤ a → 0 ≤ b → a * a ≤ b * b → a ≤ b` (zero `Classical.choice`). -/
theorem creal_le_of_sq_le_of_nonneg {a b : CReal} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsq : a * a ≤ b * b) : a ≤ b := by
  induction a using Quot.ind with
  | _ u =>
    induction b using Quot.ind with
    | _ v =>
      refine ⟨?_⟩
      change RegReal.le u v
      apply RegReal.le_of_forall_eps
      intro eps heps
      let B : RatQ := RatQ.ofNat (RegReal.boundNat u + RegReal.boundNat v + 2)
      have hB_pos : 0 < B := RatQ.ofNat_pos (by omega)
      have hB_nn : 0 ≤ B := RatQ.le_of_lt hB_pos
      have hC_nn : 0 ≤ RatQ.ofNat 4 * B + RatQ.ofNat 2 :=
        RatQ.add_le_add (RatQ.mul_nonneg (RatQ.ofNat_nonneg 4) hB_nn) (RatQ.ofNat_nonneg 2)
      let heps2 : RatQ := eps / 2
      have h2pos : (0 : RatQ) < 2 := RatQ.ofNat_pos (by decide)
      have heps2_pos : 0 < heps2 := RatQ.div_pos heps h2pos
      have heps2_sq_pos : 0 < heps2 * heps2 := RatQ.mul_pos heps2_pos heps2_pos
      let M1 := RatQ.ceilNat (1 / heps2)
      let M2 := RatQ.ceilNat ((RatQ.ofNat 4 * B + RatQ.ofNat 2) / (heps2 * heps2))
      refine ⟨M1 + M2, ?_⟩
      intro m hm
      let um := ratMax 0 (u.approx m)
      let vm := ratMax 0 (v.approx m)
      have hum_nn : 0 ≤ um := le_ratMax_left 0 _
      have hvm_nn : 0 ≤ vm := le_ratMax_left 0 _
      have hu_le_um : u.approx m ≤ um := le_ratMax_right 0 _
      have hv_le_vm : v.approx m ≤ vm := le_ratMax_right 0 _
      have hub := regReal_approx_bounds u m
      have hvb := regReal_approx_bounds v m
      have hinv_nn : 0 ≤ RatQ.invNat (m + 1) := RatQ.invNat_nonneg (Nat.succ_pos m)
      have hinv_le1 : RatQ.invNat (m + 1) ≤ 1 := by
        have h := RatQ.invNat_le_invNat (by omega : 0 < 1) (by omega : 1 ≤ m + 1)
        have h1 : RatQ.invNat 1 = 1 := by decide
        rwa [h1] at h
      have hvm_le_v : vm ≤ v.approx m + RatQ.invNat (m + 1) := by
        apply ratMax_le_iff.mpr
        constructor
        · exact CReal.ofRat_le_ofRat.mp (CReal.le_trans hb hvb.2)
        · have := RatQ.add_le_add_left hinv_nn (v.approx m)
          rwa [RatQ.add_zero] at this
      have hum_le_u : um ≤ u.approx m + RatQ.invNat (m + 1) := by
        apply ratMax_le_iff.mpr
        constructor
        · exact CReal.ofRat_le_ofRat.mp (CReal.le_trans ha hub.2)
        · have := RatQ.add_le_add_left hinv_nn (u.approx m)
          rwa [RatQ.add_zero] at this
      have hum_le_B : um ≤ B := by
        have huB : u.approx m ≤ RatQ.ofNat (RegReal.boundNat u) :=
          RatQ.le_trans (RatQ.le_abs_self _) (RegReal.abs_approx_le_boundNat u m)
        apply ratMax_le_iff.mpr
        exact ⟨hB_nn, RatQ.le_trans huB (RatQ.ofNat_le_ofNat (by omega))⟩
      have hvm_le_B : vm ≤ B := by
        have hvB : v.approx m ≤ RatQ.ofNat (RegReal.boundNat v) :=
          RatQ.le_trans (RatQ.le_abs_self _) (RegReal.abs_approx_le_boundNat v m)
        apply ratMax_le_iff.mpr
        exact ⟨hB_nn, RatQ.le_trans hvB (RatQ.ofNat_le_ofNat (by omega))⟩
      have hinv_le_eps2 : RatQ.invNat (m + 1) ≤ heps2 := by
        rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m),
            RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
        have hM : 1 / heps2 ≤ RatQ.ofNat (m + 1) :=
          RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
        have := (RatQ.div_le_iff heps2_pos).mp hM
        rwa [RatQ.mul_comm] at this
      -- Bound b^2 <= (vm + 1/(m+1))^2 <= vm^2 + (2B + 1)/(m+1)
      have hb_le : CReal.mk v ≤ CReal.ofRat (vm + RatQ.invNat (m + 1)) :=
        CReal.le_trans hvb.2 (CReal.ofRat_le_ofRat.mpr (RatQ.add_le_add_right hv_le_vm _))
      have hbb_le : CReal.mk v * CReal.mk v ≤
          CReal.ofRat (vm * vm + (RatQ.ofNat 2 * B + 1) * RatQ.invNat (m + 1)) := by
        have h1 := creal_mul_le_mul_of_nonneg hb hb_le hb hb_le
        rw [← CReal.ofRat_mul] at h1
        refine CReal.le_trans h1 (CReal.ofRat_le_ofRat.mpr ?_)
        have hexp : (vm + RatQ.invNat (m + 1)) * (vm + RatQ.invNat (m + 1)) =
            vm * vm + (RatQ.ofNat 2 * vm + RatQ.invNat (m + 1)) * RatQ.invNat (m + 1) := by
          have h2 : RatQ.ofNat 2 = 1 + 1 := by decide
          rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.add_mul,
              h2, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul, RatQ.mul_comm (RatQ.invNat (m + 1)) vm]
          simp only [RatQ.add_assoc]
        rw [hexp]
        have hlin : RatQ.ofNat 2 * vm + RatQ.invNat (m + 1) ≤ RatQ.ofNat 2 * B + 1 :=
          RatQ.add_le_add (RatQ.mul_le_mul_of_nonneg_left hvm_le_B (RatQ.ofNat_nonneg 2)) hinv_le1
        exact RatQ.add_le_add_left (RatQ.mul_le_mul_of_nonneg_right hlin hinv_nn) (vm * vm)
      -- Bound um^2 <= a^2 + (2B + 1)/(m+1)
      have hum_sq_le : CReal.ofRat (um * um) ≤
          CReal.mk u * CReal.mk u + CReal.ofRat ((RatQ.ofNat 2 * B + 1) * RatQ.invNat (m + 1)) := by
        rcases RatQ.le_total (RatQ.invNat (m + 1)) um with hge | hlt
        · have hsub_nn : 0 ≤ um - RatQ.invNat (m + 1) := RatQ.sub_nonneg_iff.mpr hge
          have hsub_le_a : CReal.ofRat (um - RatQ.invNat (m + 1)) ≤ CReal.mk u := by
            rcases RatQ.le_total 0 (u.approx m) with h0 | h0
            · have heq : um = u.approx m := ratMax_eq_right h0
              rw [heq]; exact hub.1
            · have heq : um = 0 := ratMax_eq_left h0
              rw [heq, RatQ.zero_sub]
              have hneg : -RatQ.invNat (m + 1) ≤ 0 := by
                have := RatQ.neg_le_neg hinv_nn; rwa [RatQ.neg_zero] at this
              exact CReal.le_trans (CReal.ofRat_le_ofRat.mpr hneg) ha
          have hsq1 := creal_mul_le_mul_of_nonneg
            (CReal.ofRat_le_ofRat.mpr hsub_nn) hsub_le_a
            (CReal.ofRat_le_ofRat.mpr hsub_nn) hsub_le_a
          rw [← CReal.ofRat_mul] at hsq1
          have hrem : um * um ≤ (um - RatQ.invNat (m + 1)) * (um - RatQ.invNat (m + 1)) +
              (RatQ.ofNat 2 * B + 1) * RatQ.invNat (m + 1) := by
            have hid : (um - RatQ.invNat (m + 1)) * (um - RatQ.invNat (m + 1)) +
                RatQ.ofNat 2 * um * RatQ.invNat (m + 1) =
                um * um + RatQ.invNat (m + 1) * RatQ.invNat (m + 1) := by
              have h2 : RatQ.ofNat 2 = 1 + 1 := by decide
              rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_comm (RatQ.invNat (m + 1)) um,
                  h2, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul,
                  RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
                  RatQ.neg_add, RatQ.neg_neg]
              have hr : um * um + -(um * RatQ.invNat (m + 1)) +
                  (-(um * RatQ.invNat (m + 1)) + RatQ.invNat (m + 1) * RatQ.invNat (m + 1)) +
                  (um * RatQ.invNat (m + 1) + um * RatQ.invNat (m + 1)) =
                  um * um + RatQ.invNat (m + 1) * RatQ.invNat (m + 1) := by
                calc um * um + -(um * RatQ.invNat (m + 1)) +
                      (-(um * RatQ.invNat (m + 1)) + RatQ.invNat (m + 1) * RatQ.invNat (m + 1)) +
                      (um * RatQ.invNat (m + 1) + um * RatQ.invNat (m + 1))
                    = um * um + RatQ.invNat (m + 1) * RatQ.invNat (m + 1) +
                      ((-(um * RatQ.invNat (m + 1)) + um * RatQ.invNat (m + 1)) +
                       (-(um * RatQ.invNat (m + 1)) + um * RatQ.invNat (m + 1))) := by
                         simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
                  _ = um * um + RatQ.invNat (m + 1) * RatQ.invNat (m + 1) := by
                         rw [RatQ.neg_add_cancel, RatQ.add_zero, RatQ.add_zero]
              exact hr
            have hstep1 : um * um ≤ um * um + RatQ.invNat (m + 1) * RatQ.invNat (m + 1) := by
              have := RatQ.add_le_add_left (RatQ.sq_nonneg (RatQ.invNat (m + 1))) (um * um)
              rwa [RatQ.add_zero] at this
            rw [← hid] at hstep1
            have hstep2 : RatQ.ofNat 2 * um * RatQ.invNat (m + 1) ≤
                (RatQ.ofNat 2 * B + 1) * RatQ.invNat (m + 1) := by
              apply RatQ.mul_le_mul_of_nonneg_right _ hinv_nn
              have h1 := RatQ.mul_le_mul_of_nonneg_left hum_le_B (RatQ.ofNat_nonneg 2)
              have h2 := RatQ.add_le_add_left (by decide : (0 : RatQ) ≤ 1) (RatQ.ofNat 2 * B)
              rw [RatQ.add_zero] at h2
              exact RatQ.le_trans h1 h2
            exact RatQ.le_trans hstep1 (RatQ.add_le_add_left hstep2 _)
          have hremC := CReal.ofRat_le_ofRat.mpr hrem
          rw [CReal.ofRat_add] at hremC
          exact CReal.le_trans hremC (creal_add_le_add hsq1 (CReal.le_refl _))
        · have hsq_small : um * um ≤ (RatQ.ofNat 2 * B + 1) * RatQ.invNat (m + 1) := by
            have h1 : um * um ≤ RatQ.invNat (m + 1) * RatQ.invNat (m + 1) :=
              RatQ.mul_le_mul_of_nonneg hum_nn hlt hum_nn hlt
            have h2 : RatQ.invNat (m + 1) * RatQ.invNat (m + 1) ≤ 1 * RatQ.invNat (m + 1) :=
              RatQ.mul_le_mul_of_nonneg_right hinv_le1 hinv_nn
            have h3 : (1 : RatQ) ≤ RatQ.ofNat 2 * B + 1 := by
              have := RatQ.add_le_add_right (RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) hB_nn) 1
              rwa [RatQ.zero_add] at this
            exact RatQ.le_trans h1 (RatQ.le_trans h2 (RatQ.mul_le_mul_of_nonneg_right h3 hinv_nn))
          have haa_nn : (0 : CReal) ≤ CReal.mk u * CReal.mk u := by
            have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) ha (CReal.le_refl 0) ha
            rwa [CReal.zero_mul] at this
          have h1 := creal_add_le_add haa_nn (CReal.ofRat_le_ofRat.mpr hsq_small)
          rwa [CReal.zero_add] at h1
      -- Combine: um^2 <= vm^2 + (4B + 2) / (m + 1)
      have hcombC : CReal.ofRat (um * um) ≤
          CReal.ofRat (vm * vm + (RatQ.ofNat 4 * B + RatQ.ofNat 2) * RatQ.invNat (m + 1)) := by
        have h1 := CReal.le_trans hum_sq_le (creal_add_le_add (CReal.le_trans hsq hbb_le) (CReal.le_refl _))
        rw [← CReal.ofRat_add] at h1
        refine CReal.le_trans h1 (CReal.ofRat_le_ofRat.mpr ?_)
        have h42 : (RatQ.ofNat 2 * B + 1) + (RatQ.ofNat 2 * B + 1) = RatQ.ofNat 4 * B + RatQ.ofNat 2 := by
          have h22 : RatQ.ofNat 2 + RatQ.ofNat 2 = RatQ.ofNat 4 := by decide
          have h11 : (1 : RatQ) + 1 = RatQ.ofNat 2 := by decide
          calc (RatQ.ofNat 2 * B + 1) + (RatQ.ofNat 2 * B + 1)
              = (RatQ.ofNat 2 * B + RatQ.ofNat 2 * B) + (1 + 1) := by
                  simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
            _ = (RatQ.ofNat 2 + RatQ.ofNat 2) * B + (1 + 1) := by rw [← RatQ.add_mul]
            _ = RatQ.ofNat 4 * B + RatQ.ofNat 2 := by rw [h22, h11]
        rw [RatQ.add_assoc, ← RatQ.add_mul, h42]
        exact RatQ.le_refl _
      have hcomb : um * um ≤ vm * vm + (RatQ.ofNat 4 * B + RatQ.ofNat 2) * RatQ.invNat (m + 1) :=
        CReal.ofRat_le_ofRat.mp hcombC
      have hdiff_le : um - vm ≤ heps2 := by
        rcases RatQ.le_total um vm with hle | hge
        · have h0 : um - vm ≤ 0 := by
            have := RatQ.sub_le_sub hle (RatQ.le_refl vm); rwa [RatQ.sub_self] at this
          exact RatQ.le_trans h0 (RatQ.le_of_lt heps2_pos)
        · have hd_nn : 0 ≤ um - vm := RatQ.sub_nonneg_iff.mpr hge
          have hd_sq : (um - vm) * (um - vm) ≤ (RatQ.ofNat 4 * B + RatQ.ofNat 2) * RatQ.invNat (m + 1) := by
            have hle_sum : um - vm ≤ um + vm := by
              have hnv : -vm ≤ vm := RatQ.le_trans
                (by have := RatQ.neg_le_neg hvm_nn; rwa [RatQ.neg_zero] at this) hvm_nn
              rw [RatQ.sub_eq_add_neg]; exact RatQ.add_le_add_left hnv um
            have h1 : (um - vm) * (um - vm) ≤ (um - vm) * (um + vm) :=
              RatQ.mul_le_mul_of_nonneg_left hle_sum hd_nn
            have h2 : (um - vm) * (um + vm) = um * um - vm * vm := by
              rw [RatQ.sub_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_comm vm um,
                  RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.add_assoc, ← RatQ.add_assoc (um * vm),
                  RatQ.add_neg_cancel, RatQ.zero_add, ← RatQ.sub_eq_add_neg]
            rw [h2] at h1
            have h3 := RatQ.sub_le_sub hcomb (RatQ.le_refl (vm * vm))
            rw [RatQ.add_comm (vm * vm), RatQ.add_sub_cancel] at h3
            exact RatQ.le_trans h1 h3
          have hbd : (RatQ.ofNat 4 * B + RatQ.ofNat 2) * RatQ.invNat (m + 1) ≤ heps2 * heps2 := by
            rw [RatQ.invNat_eq_one_div (m + 1) (Nat.succ_pos m), ← RatQ.mul_div_assoc, RatQ.mul_one,
                RatQ.div_le_iff (RatQ.ofNat_pos (Nat.succ_pos m))]
            have hM : (RatQ.ofNat 4 * B + RatQ.ofNat 2) / (heps2 * heps2) ≤ RatQ.ofNat (m + 1) :=
              RatQ.le_trans (RatQ.le_ceilNat _) (RatQ.ofNat_le_ofNat (by omega))
            have hM' := (RatQ.div_le_iff heps2_sq_pos).mp hM
            rw [RatQ.mul_comm (RatQ.ofNat (m + 1))] at hM'
            exact hM'
          exact ratQ_le_of_sq_le hd_nn (RatQ.le_of_lt heps2_pos) (RatQ.le_trans hd_sq hbd)
      have h1 : um ≤ vm + heps2 := by
        have := RatQ.add_le_add_right hdiff_le vm
        rwa [RatQ.sub_add_cancel, RatQ.add_comm] at this
      have h2 : u.approx m ≤ v.approx m + RatQ.invNat (m + 1) + heps2 :=
        RatQ.le_trans hu_le_um (RatQ.le_trans h1 (RatQ.add_le_add_right hvm_le_v heps2))
      have h3 : RatQ.invNat (m + 1) + heps2 ≤ eps := by
        have hsum : heps2 + heps2 = eps := by
          dsimp only [heps2]
          rw [RatQ.div_add_div_same]
          have h2 : eps + eps = eps * 2 := by
            have h11 : (2 : RatQ) = 1 + 1 := by decide
            rw [h11, RatQ.mul_add, RatQ.mul_one]
          rw [h2, RatQ.mul_div_cancel _ (by decide : (2 : RatQ) ≠ 0)]
        rw [← hsum]
        exact RatQ.add_le_add_right hinv_le_eps2 heps2
      rw [RatQ.add_assoc] at h2
      exact RatQ.le_trans h2 (RatQ.add_le_add_left h3 _)

theorem creal_eq_of_sq_eq_of_nonneg {a b : CReal} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsq : a * a = b * b) : a = b :=
  CReal.le_antisymm
    (creal_le_of_sq_le_of_nonneg ha hb (by rw [hsq]; exact CReal.le_refl _))
    (creal_le_of_sq_le_of_nonneg hb ha (by rw [hsq]; exact CReal.le_refl _))

/-! ### Part 3: Exact Rational Bisection Square Root (`SqrtBox`) -/

structure SqrtBox (r : RatQ) where
  lo    : RatQ
  hi    : RatQ
  lo_nn : 0 ≤ lo
  valid : lo ≤ hi
  lo_sq : lo * lo ≤ r
  hi_sq : r ≤ hi * hi

private theorem rat_sq_sub_sq (a b : RatQ) : a * a - b * b = (a - b) * (a + b) := by
  rw [RatQ.sub_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_comm b a,
      RatQ.sub_eq_add_neg (a * a + a * b), RatQ.neg_add, RatQ.add_assoc,
      ← RatQ.add_assoc (a * b), RatQ.add_neg_cancel, RatQ.zero_add, ← RatQ.sub_eq_add_neg]

private theorem rat_hi_sub_mid (lo hi : RatQ) : hi - (lo + hi) / 2 = (hi - lo) / 2 := by
  have h2ne : (2 : RatQ) ≠ 0 := by decide
  have hmul : (hi - (lo + hi) / 2) * 2 = ((hi - lo) / 2) * 2 := by
    rw [RatQ.sub_mul, RatQ.div_mul_cancel _ h2ne, RatQ.div_mul_cancel _ h2ne]
    have h2 : (2 : RatQ) = 1 + 1 := by decide
    rw [h2, RatQ.mul_add, RatQ.mul_one, RatQ.sub_eq_add_neg, RatQ.neg_add,
        RatQ.add_assoc, RatQ.add_left_comm hi (-lo), ← RatQ.add_assoc hi,
        RatQ.add_neg_cancel, RatQ.add_zero, ← RatQ.sub_eq_add_neg]
  have hdiv := congrArg (fun z => z / 2) hmul
  rwa [RatQ.mul_div_cancel _ h2ne, RatQ.mul_div_cancel _ h2ne] at hdiv

private theorem rat_mid_sub_lo (lo hi : RatQ) : (lo + hi) / 2 - lo = (hi - lo) / 2 := by
  have h2ne : (2 : RatQ) ≠ 0 := by decide
  have hmul : ((lo + hi) / 2 - lo) * 2 = ((hi - lo) / 2) * 2 := by
    rw [RatQ.sub_mul, RatQ.div_mul_cancel _ h2ne, RatQ.div_mul_cancel _ h2ne]
    have h2 : (2 : RatQ) = 1 + 1 := by decide
    rw [h2, RatQ.mul_add, RatQ.mul_one, RatQ.sub_eq_add_neg, RatQ.neg_add,
        ← RatQ.add_assoc, RatQ.add_assoc lo, RatQ.add_comm hi (-lo),
        ← RatQ.add_assoc lo, RatQ.add_neg_cancel, RatQ.zero_add, ← RatQ.sub_eq_add_neg]
  have hdiv := congrArg (fun z => z / 2) hmul
  rwa [RatQ.mul_div_cancel _ h2ne, RatQ.mul_div_cancel _ h2ne] at hdiv

def log2Ceil (n : Nat) : Nat :=
  if _h : n ≤ 1 then 0 else log2Ceil ((n + 1) / 2) + 1
termination_by n

theorem le_pow_two_log2Ceil (n : Nat) : n ≤ 2 ^ log2Ceil n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold log2Ceil
    split
    · rename_i h; simp; omega
    · rename_i h
      have hlt : (n + 1) / 2 < n := by omega
      have hrec := ih ((n + 1) / 2) hlt
      rw [Nat.pow_succ]
      omega

def sqrtDyadicStep (r : RatQ) (S n a : Nat) : Nat :=
  let m := (2 * a + 1) * S
  let p := 2 ^ (n + 1)
  if RatQ.ofNat (m * m) ≤ r * RatQ.ofNat (p * p) then 2 * a + 1 else 2 * a

def sqrtDyadicIter (r : RatQ) (S : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sqrtDyadicStep r S n (sqrtDyadicIter r S n)

private theorem sqrtDyadic_inv (r : RatQ) (hr : 0 ≤ r) (S : Nat) (hS : r ≤ RatQ.ofNat (S * S)) :
    ∀ n : Nat,
      let a := sqrtDyadicIter r S n
      let p := 2 ^ n
      RatQ.ofNat ((a * S) * (a * S)) ≤ r * RatQ.ofNat (p * p) ∧
      r * RatQ.ofNat (p * p) ≤ RatQ.ofNat (((a + 1) * S) * ((a + 1) * S))
  | 0 => by
    simp only [sqrtDyadicIter, Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.pow_zero, Nat.mul_one]
    exact ⟨RatQ.mul_nonneg hr (by decide : (0 : RatQ) ≤ 1),
      by change r * 1 ≤ RatQ.ofNat (S * S); rwa [RatQ.mul_one]⟩
  | n + 1 => by
    have ih := sqrtDyadic_inv r hr S hS n
    dsimp only at ih
    unfold sqrtDyadicIter sqrtDyadicStep
    dsimp only
    let a := sqrtDyadicIter r S n
    have hp2 : 2 ^ (n + 1) * 2 ^ (n + 1) = (2 ^ n * 2 ^ n) * 4 := by
      rw [Nat.pow_succ]
      calc (2 ^ n * 2) * (2 ^ n * 2)
          = (2 ^ n * 2 ^ n) * (2 * 2) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm 2 (2 ^ n) 2, ← Nat.mul_assoc]
        _ = (2 ^ n * 2 ^ n) * 4 := rfl
    split
    · rename_i hle
      refine ⟨hle, ?_⟩
      have hscale : r * RatQ.ofNat (2 ^ (n + 1) * 2 ^ (n + 1)) =
          (r * RatQ.ofNat (2 ^ n * 2 ^ n)) * RatQ.ofNat 4 := by
        rw [hp2, RatQ.ofNat_mul, RatQ.mul_assoc]
      have h2a : ((2 * a + 1 + 1) * S) * ((2 * a + 1 + 1) * S) =
          (((a + 1) * S) * ((a + 1) * S)) * 4 := by
        have h1 : (2 * a + 1 + 1) * S = ((a + 1) * S) * 2 := by
          have : 2 * a + 1 + 1 = (a + 1) * 2 := by omega
          rw [this, Nat.mul_right_comm]
        rw [h1]
        calc ((a + 1) * S * 2) * ((a + 1) * S * 2)
            = (((a + 1) * S) * ((a + 1) * S)) * (2 * 2) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm 2 ((a + 1) * S) 2, ← Nat.mul_assoc]
          _ = (((a + 1) * S) * ((a + 1) * S)) * 4 := rfl
      rw [hscale, h2a, RatQ.ofNat_mul]
      exact RatQ.mul_le_mul_of_nonneg_right ih.2 (RatQ.ofNat_nonneg 4)
    · rename_i hgt
      have hge : r * RatQ.ofNat (2 ^ (n + 1) * 2 ^ (n + 1)) ≤
          RatQ.ofNat (((2 * a + 1) * S) * ((2 * a + 1) * S)) :=
        (RatQ.le_total _ _).resolve_left hgt
      refine ⟨?_, hge⟩
      have hscale : r * RatQ.ofNat (2 ^ (n + 1) * 2 ^ (n + 1)) =
          (r * RatQ.ofNat (2 ^ n * 2 ^ n)) * RatQ.ofNat 4 := by
        rw [hp2, RatQ.ofNat_mul, RatQ.mul_assoc]
      have h2a : ((2 * a) * S) * ((2 * a) * S) = ((a * S) * (a * S)) * 4 := by
        have h1 : (2 * a) * S = (a * S) * 2 := by rw [Nat.mul_comm 2 a, Nat.mul_right_comm]
        rw [h1]
        calc (a * S * 2) * (a * S * 2)
            = ((a * S) * (a * S)) * (2 * 2) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm 2 (a * S) 2, ← Nat.mul_assoc]
          _ = ((a * S) * (a * S)) * 4 := rfl
      rw [hscale, h2a, RatQ.ofNat_mul]
      exact RatQ.mul_le_mul_of_nonneg_right ih.1 (RatQ.ofNat_nonneg 4)

def sqrtBoxApprox (r : RatQ) (hr : 0 ≤ r) (k : Nat) : SqrtBox r :=
  let S := RatQ.ceilNat r + 1
  let n := log2Ceil S + k + 2
  let a := sqrtDyadicIter r S n
  let p := 2 ^ n
  have hp_pos : (0 : RatQ) < RatQ.ofNat p := RatQ.ofNat_pos (Nat.pow_pos (by decide))
  have hp_ne : RatQ.ofNat p ≠ 0 := RatQ.ne_of_gt hp_pos
  have hp2_pos : (0 : RatQ) < RatQ.ofNat (p * p) := RatQ.ofNat_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  have hS_sq : r ≤ RatQ.ofNat (S * S) := by
    have h1 : r ≤ RatQ.ofNat S := RatQ.le_trans (RatQ.le_ceilNat r) (RatQ.ofNat_le_ofNat (Nat.le_succ _))
    have h2 : S ≤ S * S := Nat.le_mul_of_pos_right S (by omega)
    exact RatQ.le_trans h1 (RatQ.ofNat_le_ofNat h2)
  have hinv := sqrtDyadic_inv r hr S hS_sq n
  { lo := RatQ.ofNat (a * S) / RatQ.ofNat p
    hi := RatQ.ofNat ((a + 1) * S) / RatQ.ofNat p
    lo_nn := RatQ.div_nonneg (RatQ.ofNat_nonneg _) hp_pos
    valid := RatQ.div_le_div_of_nonneg_right
      (RatQ.ofNat_le_ofNat (Nat.mul_le_mul_right S (Nat.le_succ a))) hp_pos
    lo_sq := by
      rw [RatQ.div_mul_div _ _ _ _ hp_ne hp_ne, ← RatQ.ofNat_mul, ← RatQ.ofNat_mul,
          RatQ.div_le_iff hp2_pos]
      exact hinv.1
    hi_sq := by
      rw [RatQ.div_mul_div _ _ _ _ hp_ne hp_ne, ← RatQ.ofNat_mul, ← RatQ.ofNat_mul,
          RatQ.le_div_iff hp2_pos]
      exact hinv.2 }

theorem sqrtBoxApprox_width (r : RatQ) (hr : 0 ≤ r) (k : Nat) :
    (sqrtBoxApprox r hr k).hi - (sqrtBoxApprox r hr k).lo ≤ RatQ.invNat (2 * (k + 1)) := by
  unfold sqrtBoxApprox
  dsimp only
  let S := RatQ.ceilNat r + 1
  let n := log2Ceil S + k + 2
  let a := sqrtDyadicIter r S n
  let p := 2 ^ n
  have hp_pos : (0 : RatQ) < RatQ.ofNat p := RatQ.ofNat_pos (Nat.pow_pos (by decide))
  rw [RatQ.div_sub_div_same]
  have hsub : RatQ.ofNat ((a + 1) * S) - RatQ.ofNat (a * S) = RatQ.ofNat S := by
    have h1 : (a + 1) * S = a * S + S := by rw [Nat.add_mul, Nat.one_mul]
    rw [h1, RatQ.ofNat_add, RatQ.add_comm (RatQ.ofNat (a * S)), RatQ.add_sub_cancel]
  rw [hsub, RatQ.invNat_eq_one_div (2 * (k + 1)) (by omega),
      RatQ.div_le_iff hp_pos, RatQ.div_mul_eq_mul_div, RatQ.one_mul,
      RatQ.le_div_iff (RatQ.ofNat_pos (by omega : 0 < 2 * (k + 1))),
      ← RatQ.ofNat_mul]
  apply RatQ.ofNat_le_ofNat
  have hS2 : S ≤ 2 ^ log2Ceil S := le_pow_two_log2Ceil S
  have hk2 : 2 * (k + 1) ≤ 2 ^ (k + 2) := by
    have h := nat_succ_le_pow_two k
    rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hprod : S * (2 * (k + 1)) ≤ 2 ^ log2Ceil S * 2 ^ (k + 2) :=
    Nat.mul_le_mul hS2 hk2
  rw [← Nat.pow_add] at hprod
  have hexp : log2Ceil S + (k + 2) = n := by omega
  rwa [hexp] at hprod

/-! ### Part 4: Total Constructive Square Root on `CReal` (`sqrtOfCReal` & `sqrtCReal`) -/

private theorem sqrtBox_midpoint_gap_sq {r1 r2 : RatQ} (B1 : SqrtBox r1) (B2 : SqrtBox r2)
    {d1 d2 a : RatQ} (hd1 : B1.hi - B1.lo ≤ d1) (hd2 : B2.hi - B2.lo ≤ d2)
    (ha : 0 < a) (hgap : a + (d1 + d2) / 2 < (B1.lo + B1.hi) / 2 - (B2.lo + B2.hi) / 2) :
    a * a < r1 - r2 := by
  have h2pos : (0 : RatQ) < 2 := by decide
  have hm1 : (B1.lo + B1.hi) / 2 - B1.lo = (B1.hi - B1.lo) / 2 := rat_mid_sub_lo B1.lo B1.hi
  have hm2 : B2.hi - (B2.lo + B2.hi) / 2 = (B2.hi - B2.lo) / 2 := rat_hi_sub_mid B2.lo B2.hi
  have hdiff_id : B1.lo - B2.hi =
      ((B1.lo + B1.hi) / 2 - (B2.lo + B2.hi) / 2) - ((B1.hi - B1.lo) / 2 + (B2.hi - B2.lo) / 2) := by
    rw [← hm1, ← hm2, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
        RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_add, RatQ.neg_add,
        RatQ.neg_neg, RatQ.neg_neg]
    calc B1.lo + -B2.hi
        = B1.lo + -B2.hi +
          (((B1.lo + B1.hi) / 2 + -((B1.lo + B1.hi) / 2)) +
           ((B2.lo + B2.hi) / 2 + -((B2.lo + B2.hi) / 2))) := by
             rw [RatQ.add_neg_cancel, RatQ.add_neg_cancel, RatQ.add_zero, RatQ.add_zero]
      _ = (B1.lo + B1.hi) / 2 + -((B2.lo + B2.hi) / 2) +
          (-((B1.lo + B1.hi) / 2) + B1.lo + (-B2.hi + (B2.lo + B2.hi) / 2)) := by
             simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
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
  have hhi2_nn : 0 ≤ B2.hi := RatQ.le_trans B2.lo_nn B2.valid
  have hlh_pos : 0 < B1.lo - B2.hi := RatQ.lt_trans ha ha_lt_lh
  have hsq_lt : a * a < (B1.lo - B2.hi) * (B1.lo - B2.hi) := by
    have hle1 := RatQ.mul_le_mul_of_nonneg (RatQ.le_of_lt ha) (RatQ.le_of_lt ha_lt_lh)
      (RatQ.le_of_lt ha) (RatQ.le_of_lt ha_lt_lh)
    rw [RatQ.lt_iff_le_not_le]
    refine ⟨hle1, ?_⟩
    intro hge
    have := ratQ_le_of_sq_le (RatQ.le_of_lt hlh_pos) (RatQ.le_of_lt ha) hge
    exact RatQ.not_le_of_lt ha_lt_lh this
  have hsum_ge : B1.lo - B2.hi ≤ B1.lo + B2.hi := by
    have hnv : -B2.hi ≤ B2.hi := RatQ.le_trans
      (by have := RatQ.neg_le_neg hhi2_nn; rwa [RatQ.neg_zero] at this) hhi2_nn
    rw [RatQ.sub_eq_add_neg]; exact RatQ.add_le_add_left hnv B1.lo
  have hdiff_sq : (B1.lo - B2.hi) * (B1.lo - B2.hi) ≤ B1.lo * B1.lo - B2.hi * B2.hi := by
    have h1 := RatQ.mul_le_mul_of_nonneg_left hsum_ge (RatQ.le_of_lt hlh_pos)
    have h2 : (B1.lo - B2.hi) * (B1.lo + B2.hi) = B1.lo * B1.lo - B2.hi * B2.hi := by
      rw [RatQ.sub_mul, RatQ.mul_add, RatQ.mul_add, RatQ.mul_comm B2.hi B1.lo,
          RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.add_assoc, ← RatQ.add_assoc (B1.lo * B2.hi),
          RatQ.add_neg_cancel, RatQ.zero_add, ← RatQ.sub_eq_add_neg]
    rwa [h2] at h1
  have hr_ge : B1.lo * B1.lo - B2.hi * B2.hi ≤ r1 - r2 :=
    RatQ.sub_le_sub B1.lo_sq B2.hi_sq
  exact RatQ.lt_of_lt_of_le hsq_lt (RatQ.le_trans hdiff_sq hr_ge)

private def sqrtIdx (k : Nat) : Nat := 4 * (k + 1) * (k + 1) - 1

private theorem sqrtIdx_succ (k : Nat) : sqrtIdx k + 1 = 4 * (k + 1) * (k + 1) := by
  unfold sqrtIdx
  have h1 : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
  have h4 : 4 * (k + 1) * (k + 1) = 4 * ((k + 1) * (k + 1)) := Nat.mul_assoc 4 (k + 1) (k + 1)
  omega

private theorem invNat_half_sq (k : Nat) :
    RatQ.invNat (2 * (k + 1)) * RatQ.invNat (2 * (k + 1)) = RatQ.invNat (4 * (k + 1) * (k + 1)) := by
  have hpos1 : 0 < 2 * (k + 1) := by omega
  have hpos2 : 0 < 4 * (k + 1) * (k + 1) := by
    have h1 : 0 < (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
    have h4 : 4 * (k + 1) * (k + 1) = 4 * ((k + 1) * (k + 1)) := Nat.mul_assoc 4 (k + 1) (k + 1)
    omega
  rw [RatQ.invNat_eq_one_div _ hpos1, RatQ.invNat_eq_one_div _ hpos2,
      RatQ.div_mul_div _ _ _ _ (RatQ.ofNat_ne_zero (by omega)) (RatQ.ofNat_ne_zero (by omega)),
      RatQ.one_mul, ← RatQ.ofNat_mul]
  apply congrArg (fun z => (1 : RatQ) / RatQ.ofNat z)
  calc 2 * (k + 1) * (2 * (k + 1))
      = 2 * ((k + 1) * (2 * (k + 1))) := Nat.mul_assoc _ _ _
    _ = 2 * (2 * ((k + 1) * (k + 1))) := by rw [Nat.mul_left_comm (k + 1) 2 (k + 1)]
    _ = (2 * 2) * ((k + 1) * (k + 1)) := (Nat.mul_assoc _ _ _).symm
    _ = 4 * (k + 1) * (k + 1) := (Nat.mul_assoc 4 (k + 1) (k + 1)).symm

private theorem invNat_add_half (k : Nat) :
    RatQ.invNat (2 * (k + 1)) + RatQ.invNat (2 * (k + 1)) = RatQ.invNat (k + 1) := by
  have h2 : (2 : RatQ) = 1 + 1 := by decide
  rw [RatQ.invNat_eq_one_div _ (by omega), RatQ.invNat_eq_one_div _ (Nat.succ_pos k),
      RatQ.div_add_div_same, ← h2, RatQ.ofNat_mul]
  have h21 : (2 : RatQ) = 2 * 1 := (RatQ.mul_one 2).symm
  rw [h21, ← RatQ.div_mul_div 2 (RatQ.ofNat 2) 1 (RatQ.ofNat (k + 1))
        (by decide) (RatQ.ofNat_ne_zero (by omega))]
  change ((2 : RatQ) / 2) * (1 / RatQ.ofNat (k + 1)) = 1 / RatQ.ofNat (k + 1)
  rw [RatQ.div_self (by decide : (2 : RatQ) ≠ 0), RatQ.one_mul]

def sqrtReg (u : RegReal) : RegReal where
  approx k :=
    let q := ratMax 0 (u.approx (sqrtIdx k))
    let B := sqrtBoxApprox q (le_ratMax_left 0 _) k
    (B.lo + B.hi) / 2
  regular m n := by
    dsimp only
    have hside : ∀ a b : Nat,
        let qa := ratMax 0 (u.approx (sqrtIdx a))
        let qb := ratMax 0 (u.approx (sqrtIdx b))
        let Ba := sqrtBoxApprox qa (le_ratMax_left 0 _) a
        let Bb := sqrtBoxApprox qb (le_ratMax_left 0 _) b
        (Ba.lo + Ba.hi) / 2 - (Bb.lo + Bb.hi) / 2 ≤ RatQ.invNat (a + 1) + RatQ.invNat (b + 1) := by
      intro a b qa qb Ba Bb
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
                  = (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (a + 1))) +
                    (RatQ.invNat (2 * (b + 1)) + RatQ.invNat (2 * (b + 1))) := by
                      simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
                _ = RatQ.invNat (a + 1) + RatQ.invNat (b + 1) := by
                      rw [invNat_add_half a, invNat_add_half b]
            rwa [hre] at h1
          exact RatQ.lt_of_le_of_lt hle_sum hgt
        have hsq := sqrtBox_midpoint_gap_sq Ba Bb
          (sqrtBoxApprox_width qa (le_ratMax_left 0 _) a)
          (sqrtBoxApprox_width qb (le_ratMax_left 0 _) b) ha_pos hgap
        have hsq_ge : RatQ.invNat (4 * (a + 1) * (a + 1)) + RatQ.invNat (4 * (b + 1) * (b + 1)) ≤
            (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1))) *
            (RatQ.invNat (2 * (a + 1)) + RatQ.invNat (2 * (b + 1))) := by
          rw [← invNat_half_sq a, ← invNat_half_sq b, RatQ.add_mul, RatQ.mul_add, RatQ.mul_add]
          have hcross : 0 ≤ RatQ.invNat (2 * (a + 1)) * RatQ.invNat (2 * (b + 1)) +
              RatQ.invNat (2 * (b + 1)) * RatQ.invNat (2 * (a + 1)) :=
            RatQ.add_le_add
              (RatQ.mul_nonneg (RatQ.invNat_nonneg (by omega)) (RatQ.invNat_nonneg (by omega)))
              (RatQ.mul_nonneg (RatQ.invNat_nonneg (by omega)) (RatQ.invNat_nonneg (by omega)))
          have := RatQ.add_le_add_left hcross
            (RatQ.invNat (2 * (a + 1)) * RatQ.invNat (2 * (a + 1)) +
             RatQ.invNat (2 * (b + 1)) * RatQ.invNat (2 * (b + 1)))
          rw [RatQ.add_zero] at this
          calc RatQ.invNat (2 * (a + 1)) * RatQ.invNat (2 * (a + 1)) +
                RatQ.invNat (2 * (b + 1)) * RatQ.invNat (2 * (b + 1))
              ≤ _ := this
            _ = _ := by simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
        have hq_le : qa - qb ≤ RatQ.invNat (4 * (a + 1) * (a + 1)) + RatQ.invNat (4 * (b + 1) * (b + 1)) := by
          have h1 := RatQ.le_trans (RatQ.le_abs_self (qa - qb)) (abs_ratMax_sub_le 0 _ _)
          have h2 := u.regular (sqrtIdx a) (sqrtIdx b)
          rw [sqrtIdx_succ a, sqrtIdx_succ b] at h2
          exact RatQ.le_trans h1 h2
        exact RatQ.not_le_of_lt (RatQ.lt_of_le_of_lt hsq_ge hsq) hq_le
      · exact hle
    rw [RatQ.abs_le_iff]
    constructor
    · have h := RatQ.neg_le_neg (hside n m)
      rwa [RatQ.neg_sub, RatQ.add_comm (RatQ.invNat (n + 1))] at h
    · exact hside m n

theorem sqrtReg_resp_equiv {u v : RegReal} (h : RegReal.equiv u v) :
    RegReal.equiv (sqrtReg u) (sqrtReg v) := by
  intro m
  have hside : ∀ (x y : RegReal), RegReal.equiv x y →
      (sqrtReg x).approx m - (sqrtReg y).approx m ≤ RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
    intro x y hxy
    rcases ratQ_lt_or_le (RatQ.ofNat 2 * RatQ.invNat (m + 1))
        ((sqrtReg x).approx m - (sqrtReg y).approx m) with hgt | hle
    · exfalso
      let qx := ratMax 0 (x.approx (sqrtIdx m))
      let qy := ratMax 0 (y.approx (sqrtIdx m))
      let Bx := sqrtBoxApprox qx (le_ratMax_left 0 _) m
      let By := sqrtBoxApprox qy (le_ratMax_left 0 _) m
      have ha_pos : 0 < RatQ.invNat (m + 1) := RatQ.invNat_pos (Nat.succ_pos m)
      have hgap : RatQ.invNat (m + 1) +
          (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (m + 1))) / 2 <
          (Bx.lo + Bx.hi) / 2 - (By.lo + By.hi) / 2 := by
        have hle_sum : RatQ.invNat (m + 1) +
            (RatQ.invNat (2 * (m + 1)) + RatQ.invNat (2 * (m + 1))) / 2 ≤
            RatQ.ofNat 2 * RatQ.invNat (m + 1) := by
          rw [invNat_add_half m]
          have hhalf : RatQ.invNat (m + 1) / 2 ≤ RatQ.invNat (m + 1) := by
            rw [RatQ.div_le_iff (by decide : (0 : RatQ) < 2)]
            have := RatQ.mul_le_mul_of_nonneg_left (by decide : (1 : RatQ) ≤ 2) (RatQ.le_of_lt ha_pos)
            rwa [RatQ.mul_one] at this
          have h1 := RatQ.add_le_add_left hhalf (RatQ.invNat (m + 1))
          have h2 : RatQ.ofNat 2 = 1 + 1 := by decide
          rwa [← RatQ.one_mul (RatQ.invNat (m + 1)), ← RatQ.add_mul, ← h2, RatQ.one_mul] at h1
        exact RatQ.lt_of_le_of_lt hle_sum hgt
      have hsq := sqrtBox_midpoint_gap_sq Bx By
        (sqrtBoxApprox_width qx (le_ratMax_left 0 _) m)
        (sqrtBoxApprox_width qy (le_ratMax_left 0 _) m) ha_pos hgap
      have hq_le : qx - qy ≤ RatQ.ofNat 2 * RatQ.invNat (4 * (m + 1) * (m + 1)) := by
        have h1 := RatQ.le_trans (RatQ.le_abs_self (qx - qy)) (abs_ratMax_sub_le 0 _ _)
        have h2 := hxy (sqrtIdx m)
        rw [sqrtIdx_succ m] at h2
        exact RatQ.le_trans h1 h2
      have hcmp : RatQ.ofNat 2 * RatQ.invNat (4 * (m + 1) * (m + 1)) ≤
          RatQ.invNat (m + 1) * RatQ.invNat (m + 1) := by
        have hpos1 : 0 < m + 1 := Nat.succ_pos m
        have hpos2 : 0 < 4 * (m + 1) * (m + 1) := by
          have h1 : 0 < (m + 1) * (m + 1) := Nat.mul_pos hpos1 hpos1
          have h4 : 4 * (m + 1) * (m + 1) = 4 * ((m + 1) * (m + 1)) := Nat.mul_assoc 4 _ _
          omega
        rw [RatQ.invNat_eq_one_div _ hpos2, RatQ.invNat_eq_one_div _ hpos1,
            RatQ.div_mul_div _ _ _ _ (RatQ.ofNat_ne_zero (by omega)) (RatQ.ofNat_ne_zero (by omega)),
            RatQ.one_mul, ← RatQ.mul_div_assoc, RatQ.mul_one, ← RatQ.ofNat_mul,
            RatQ.div_le_iff (RatQ.ofNat_pos hpos2), RatQ.div_mul_eq_mul_div, RatQ.one_mul,
            RatQ.le_div_iff (RatQ.ofNat_pos (Nat.mul_pos hpos1 hpos1)),
            ← RatQ.ofNat_mul]
        exact RatQ.ofNat_le_ofNat (by
          have h4 : 4 * (m + 1) * (m + 1) = 4 * ((m + 1) * (m + 1)) := Nat.mul_assoc 4 _ _
          omega)
      exact RatQ.not_le_of_lt (RatQ.lt_of_le_of_lt hcmp hsq) hq_le
    · exact hle
  rw [RatQ.abs_le_iff]
  constructor
  · have h1 := RatQ.neg_le_neg (hside v u (RegReal.equiv_symm h))
    rwa [RatQ.neg_sub] at h1
  · exact hside u v h

/-- Total constructive square root on `CReal` (computes `√(max 0 x)`). -/
def sqrtOfCReal : CReal → CReal :=
  Quot.lift (fun u => CReal.mk (sqrtReg u)) (fun _ _ h => CReal.sound (sqrtReg_resp_equiv h))

theorem sqrtOfCReal_nonneg (x : CReal) : (0 : CReal) ≤ sqrtOfCReal x := by
  induction x using Quot.ind with
  | _ u =>
    refine ⟨?_⟩
    change RegReal.le (RegReal.ofRat 0) (sqrtReg u)
    intro m
    change (0 : RatQ) ≤ (sqrtReg u).approx m + RatQ.ofNat 2 * RatQ.invNat (m + 1)
    let q := ratMax 0 (u.approx (sqrtIdx m))
    let B := sqrtBoxApprox q (le_ratMax_left 0 _) m
    have hmid_nn : 0 ≤ (B.lo + B.hi) / 2 :=
      RatQ.div_nonneg (RatQ.add_le_add B.lo_nn (RatQ.le_trans B.lo_nn B.valid))
        (RatQ.ofNat_pos (by decide : 0 < 2))
    have := RatQ.add_le_add hmid_nn
      (RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) (RatQ.invNat_nonneg (Nat.succ_pos m)))
    rwa [RatQ.zero_add] at this

theorem sqrtOfCReal_sq {x : CReal} (hx : 0 ≤ x) :
    sqrtOfCReal x * sqrtOfCReal x = x := by
  induction x using Quot.ind with
  | _ u =>
    change CReal.mk (sqrtReg u) * CReal.mk (sqrtReg u) = CReal.mk u
    let s : CReal := CReal.mk (sqrtReg u)
    have hs_nn : 0 ≤ s := sqrtOfCReal_nonneg (CReal.mk u)
    let M : RatQ := RatQ.ofNat (RegReal.boundNat (sqrtReg u) + RegReal.boundNat u + 4)
    have hM_nn : 0 ≤ M := RatQ.ofNat_nonneg _
    have hbound_both : ∀ k : Nat,
        s * s ≤ CReal.mk u + CReal.ofRat ((RatQ.ofNat 8 * M + RatQ.ofNat 4) * RatQ.invNat (k + 1)) ∧
        CReal.mk u ≤ s * s + CReal.ofRat ((RatQ.ofNat 8 * M + RatQ.ofNat 4) * RatQ.invNat (k + 1)) := by
      intro k
      let q := ratMax 0 (u.approx (sqrtIdx k))
      let B := sqrtBoxApprox q (le_ratMax_left 0 _) k
      let a := (B.lo + B.hi) / 2
      have hinv_nn : 0 ≤ RatQ.invNat (k + 1) := RatQ.invNat_nonneg (Nat.succ_pos k)
      have hinv_le1 : RatQ.invNat (k + 1) ≤ 1 := by
        have h := RatQ.invNat_le_invNat (by omega : 0 < 1) (by omega : 1 ≤ k + 1)
        have h1 : RatQ.invNat 1 = 1 := by decide
        rwa [h1] at h
      have hw : B.hi - B.lo ≤ RatQ.invNat (2 * (k + 1)) :=
        sqrtBoxApprox_width q (le_ratMax_left 0 _) k
      have hw_le : B.hi - B.lo ≤ RatQ.invNat (k + 1) :=
        RatQ.le_trans hw (RatQ.invNat_le_invNat (Nat.succ_pos k) (by omega))
      have ha_ge_lo : B.lo ≤ a := by
        dsimp only [a]; rw [RatQ.le_div_iff (by decide : (0 : RatQ) < 2)]
        have h2 : (2 : RatQ) = 1 + 1 := by decide
        rw [h2, RatQ.mul_add, RatQ.mul_one]; exact RatQ.add_le_add_left B.valid B.lo
      have ha_le_hi : a ≤ B.hi := by
        dsimp only [a]; rw [RatQ.div_le_iff (by decide : (0 : RatQ) < 2)]
        have h2 : (2 : RatQ) = 1 + 1 := by decide
        rw [h2, RatQ.mul_add, RatQ.mul_one]; exact RatQ.add_le_add_right B.valid B.hi
      have ha_nn : 0 ≤ a := RatQ.le_trans B.lo_nn ha_ge_lo
      have hs_b := regReal_approx_bounds (sqrtReg u) k
      have hs_lo : CReal.ofRat (a - RatQ.invNat (k + 1)) ≤ s := hs_b.1
      have hs_hi : s ≤ CReal.ofRat (a + RatQ.invNat (k + 1)) := hs_b.2
      have ha_le_M : a ≤ M := by
        have h1 : a ≤ RatQ.ofNat (RegReal.boundNat (sqrtReg u)) :=
          RatQ.le_trans (RatQ.le_abs_self _) (RegReal.abs_approx_le_boundNat (sqrtReg u) k)
        exact RatQ.le_trans h1 (RatQ.ofNat_le_ofNat (by omega))
      have hhi_le_M : B.hi ≤ M := by
        have h1 : B.hi ≤ a + (B.hi - B.lo) := by
          have hadd := RatQ.add_le_add_right ha_ge_lo (B.hi - B.lo)
          rw [RatQ.add_comm B.lo (B.hi - B.lo), RatQ.sub_add_cancel] at hadd
          exact hadd
        have h2 : a + RatQ.invNat (k + 1) ≤ M := by
          have ha1 : a ≤ RatQ.ofNat (RegReal.boundNat (sqrtReg u)) :=
            RatQ.le_trans (RatQ.le_abs_self _) (RegReal.abs_approx_le_boundNat (sqrtReg u) k)
          have hsum := RatQ.add_le_add ha1 hinv_le1
          have : RatQ.ofNat (RegReal.boundNat (sqrtReg u)) + 1 =
              RatQ.ofNat (RegReal.boundNat (sqrtReg u) + 1) := (RatQ.ofNat_add _ 1).symm
          rw [this] at hsum
          exact RatQ.le_trans hsum (RatQ.ofNat_le_ofNat (by omega))
        exact RatQ.le_trans h1 (RatQ.le_trans (RatQ.add_le_add_left hw_le a) h2)
      -- Bound |u - q| <= 1/(k+1)
      have hub := regReal_approx_bounds u (sqrtIdx k)
      have hinvK_le : RatQ.invNat (sqrtIdx k + 1) ≤ RatQ.invNat (k + 1) := by
        rw [sqrtIdx_succ k]
        exact RatQ.invNat_le_invNat (Nat.succ_pos k) (by
          have h1 : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
          have h4 : 4 * (k + 1) * (k + 1) = 4 * ((k + 1) * (k + 1)) := Nat.mul_assoc 4 _ _
          omega)
      have hq_le_u : CReal.ofRat q ≤ CReal.mk u + CReal.ofRat (RatQ.invNat (k + 1)) := by
        rcases RatQ.le_total 0 (u.approx (sqrtIdx k)) with h0 | h0
        · have heq : q = u.approx (sqrtIdx k) := ratMax_eq_right h0
          rw [heq]
          have h1 := creal_add_le_add hub.1 (CReal.le_refl (CReal.ofRat (RatQ.invNat (sqrtIdx k + 1))))
          rw [← CReal.ofRat_add, RatQ.sub_add_cancel] at h1
          exact CReal.le_trans h1 (creal_add_le_add (CReal.le_refl _) (CReal.ofRat_le_ofRat.mpr hinvK_le))
        · have heq : q = 0 := ratMax_eq_left h0
          rw [heq]
          have hzero : (0 : CReal) + CReal.ofRat 0 ≤ CReal.mk u + CReal.ofRat (RatQ.invNat (k + 1)) :=
            creal_add_le_add hx (CReal.ofRat_le_ofRat.mpr hinv_nn)
          rwa [CReal.zero_add] at hzero
      have hu_le_q : CReal.mk u ≤ CReal.ofRat q + CReal.ofRat (RatQ.invNat (k + 1)) := by
        have h1 : CReal.mk u ≤ CReal.ofRat (q + RatQ.invNat (k + 1)) :=
          CReal.le_trans hub.2 (CReal.ofRat_le_ofRat.mpr
            (RatQ.add_le_add (le_ratMax_right 0 _) hinvK_le))
        rwa [CReal.ofRat_add] at h1
      -- Bound |a^2 - q| <= 2*M/(k+1)
      have ha_sq_le_q : a * a ≤ q + RatQ.ofNat 2 * M * RatQ.invNat (k + 1) := by
        have h1 : a * a ≤ B.hi * B.hi := RatQ.mul_le_mul_of_nonneg ha_nn ha_le_hi ha_nn ha_le_hi
        have h2 : B.hi * B.hi - B.lo * B.lo = (B.hi - B.lo) * (B.hi + B.lo) := rat_sq_sub_sq B.hi B.lo
        have hsum_M : B.hi + B.lo ≤ RatQ.ofNat 2 * M := by
          have h2eq : RatQ.ofNat 2 * M = M + M := by
            have h2' : RatQ.ofNat 2 = 1 + 1 := by decide
            rw [h2', RatQ.add_mul, RatQ.one_mul]
          rw [h2eq]
          exact RatQ.add_le_add hhi_le_M (RatQ.le_trans B.valid hhi_le_M)
        have h3 : B.hi * B.hi - B.lo * B.lo ≤ RatQ.ofNat 2 * M * RatQ.invNat (k + 1) := by
          rw [h2, RatQ.mul_comm (RatQ.ofNat 2 * M)]
          exact RatQ.mul_le_mul_of_nonneg (RatQ.sub_nonneg_iff.mpr B.valid) hw_le
            (RatQ.add_le_add (RatQ.le_trans B.lo_nn B.valid) B.lo_nn) hsum_M
        have h4 := RatQ.add_le_add_right h3 (B.lo * B.lo)
        rw [RatQ.sub_add_cancel, RatQ.add_comm] at h4
        exact RatQ.le_trans h1 (RatQ.le_trans h4 (RatQ.add_le_add_right B.lo_sq _))
      have hq_le_a_sq : q ≤ a * a + RatQ.ofNat 2 * M * RatQ.invNat (k + 1) := by
        have h1 : B.lo * B.lo ≤ a * a := RatQ.mul_le_mul_of_nonneg B.lo_nn ha_ge_lo B.lo_nn ha_ge_lo
        have h2 : B.hi * B.hi - B.lo * B.lo = (B.hi - B.lo) * (B.hi + B.lo) := rat_sq_sub_sq B.hi B.lo
        have hsum_M : B.hi + B.lo ≤ RatQ.ofNat 2 * M := by
          have h2eq : RatQ.ofNat 2 * M = M + M := by
            have h2' : RatQ.ofNat 2 = 1 + 1 := by decide
            rw [h2', RatQ.add_mul, RatQ.one_mul]
          rw [h2eq]
          exact RatQ.add_le_add hhi_le_M (RatQ.le_trans B.valid hhi_le_M)
        have h3 : B.hi * B.hi - B.lo * B.lo ≤ RatQ.ofNat 2 * M * RatQ.invNat (k + 1) := by
          rw [h2, RatQ.mul_comm (RatQ.ofNat 2 * M)]
          exact RatQ.mul_le_mul_of_nonneg (RatQ.sub_nonneg_iff.mpr B.valid) hw_le
            (RatQ.add_le_add (RatQ.le_trans B.lo_nn B.valid) B.lo_nn) hsum_M
        have h4 := RatQ.add_le_add_right h3 (B.lo * B.lo)
        rw [RatQ.sub_add_cancel, RatQ.add_comm] at h4
        exact RatQ.le_trans B.hi_sq (RatQ.le_trans h4 (RatQ.add_le_add_right h1 _))
      constructor
      · -- s*s <= u + (8M + 4)/(k+1)
        have hs2 := creal_mul_le_mul_of_nonneg hs_nn hs_hi hs_nn hs_hi
        rw [← CReal.ofRat_mul] at hs2
        have hexp : (a + RatQ.invNat (k + 1)) * (a + RatQ.invNat (k + 1)) ≤
            q + (RatQ.ofNat 4 * M + 1) * RatQ.invNat (k + 1) := by
          have h1 : (a + RatQ.invNat (k + 1)) * (a + RatQ.invNat (k + 1)) =
              a * a + (RatQ.ofNat 2 * a + RatQ.invNat (k + 1)) * RatQ.invNat (k + 1) := by
            have h2 : RatQ.ofNat 2 = 1 + 1 := by decide
            rw [RatQ.add_mul, RatQ.mul_add, RatQ.mul_add, RatQ.add_mul,
                h2, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul, RatQ.mul_comm (RatQ.invNat (k + 1)) a]
            simp only [RatQ.add_assoc]
          rw [h1]
          have h2 : RatQ.ofNat 2 * a + RatQ.invNat (k + 1) ≤ RatQ.ofNat 2 * M + 1 :=
            RatQ.add_le_add (RatQ.mul_le_mul_of_nonneg_left ha_le_M (RatQ.ofNat_nonneg 2)) hinv_le1
          have h3 := RatQ.add_le_add ha_sq_le_q (RatQ.mul_le_mul_of_nonneg_right h2 hinv_nn)
          have h4 : RatQ.ofNat 2 * M + (RatQ.ofNat 2 * M + 1) = RatQ.ofNat 4 * M + 1 := by
            have h22 : RatQ.ofNat 2 + RatQ.ofNat 2 = RatQ.ofNat 4 := by decide
            rw [← RatQ.add_assoc, ← RatQ.add_mul, h22]
          rwa [RatQ.add_assoc, ← RatQ.add_mul, h4] at h3
        have hs3 := CReal.le_trans hs2 (CReal.ofRat_le_ofRat.mpr hexp)
        rw [CReal.ofRat_add] at hs3
        have hs4 := CReal.le_trans hs3 (creal_add_le_add hq_le_u (CReal.le_refl _))
        rw [CReal.add_assoc, ← CReal.ofRat_add] at hs4
        refine CReal.le_trans hs4 (creal_add_le_add (CReal.le_refl _) (CReal.ofRat_le_ofRat.mpr ?_))
        have h1 : RatQ.invNat (k + 1) + (RatQ.ofNat 4 * M + 1) * RatQ.invNat (k + 1) =
            (RatQ.ofNat 4 * M + RatQ.ofNat 2) * RatQ.invNat (k + 1) := by
          have h11 : (1 : RatQ) + 1 = RatQ.ofNat 2 := by decide
          have hc1 : (1 : RatQ) + (RatQ.ofNat 4 * M + 1) = RatQ.ofNat 4 * M + RatQ.ofNat 2 := by
            rw [RatQ.add_comm 1 (RatQ.ofNat 4 * M + 1), RatQ.add_assoc, h11]
          calc RatQ.invNat (k + 1) + (RatQ.ofNat 4 * M + 1) * RatQ.invNat (k + 1)
              = 1 * RatQ.invNat (k + 1) + (RatQ.ofNat 4 * M + 1) * RatQ.invNat (k + 1) := by
                  rw [RatQ.one_mul]
            _ = (1 + (RatQ.ofNat 4 * M + 1)) * RatQ.invNat (k + 1) := (RatQ.add_mul _ _ _).symm
            _ = (RatQ.ofNat 4 * M + RatQ.ofNat 2) * RatQ.invNat (k + 1) := by rw [hc1]
        rw [h1]
        apply RatQ.mul_le_mul_of_nonneg_right _ hinv_nn
        exact RatQ.add_le_add (RatQ.mul_le_mul_of_nonneg_right (by decide : RatQ.ofNat 4 ≤ RatQ.ofNat 8) hM_nn)
          (by decide : RatQ.ofNat 2 ≤ RatQ.ofNat 4)
      · -- u <= s*s + (8M + 4)/(k+1)
        have ha_sq_le_s : CReal.ofRat (a * a) ≤
            s * s + CReal.ofRat ((RatQ.ofNat 2 * M + 1) * RatQ.invNat (k + 1)) := by
          rcases RatQ.le_total (RatQ.invNat (k + 1)) a with hge | hlt
          · have hsub_nn : 0 ≤ a - RatQ.invNat (k + 1) := RatQ.sub_nonneg_iff.mpr hge
            have hsq1 := creal_mul_le_mul_of_nonneg
              (CReal.ofRat_le_ofRat.mpr hsub_nn) hs_lo
              (CReal.ofRat_le_ofRat.mpr hsub_nn) hs_lo
            rw [← CReal.ofRat_mul] at hsq1
            have hrem : a * a ≤ (a - RatQ.invNat (k + 1)) * (a - RatQ.invNat (k + 1)) +
                (RatQ.ofNat 2 * M + 1) * RatQ.invNat (k + 1) := by
              have hid : (a - RatQ.invNat (k + 1)) * (a - RatQ.invNat (k + 1)) +
                  RatQ.ofNat 2 * a * RatQ.invNat (k + 1) =
                  a * a + RatQ.invNat (k + 1) * RatQ.invNat (k + 1) := by
                have h2 : RatQ.ofNat 2 = 1 + 1 := by decide
                rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.mul_comm (RatQ.invNat (k + 1)) a,
                    h2, RatQ.add_mul, RatQ.one_mul, RatQ.add_mul,
                    RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
                    RatQ.neg_add, RatQ.neg_neg]
                calc a * a + -(a * RatQ.invNat (k + 1)) +
                      (-(a * RatQ.invNat (k + 1)) + RatQ.invNat (k + 1) * RatQ.invNat (k + 1)) +
                      (a * RatQ.invNat (k + 1) + a * RatQ.invNat (k + 1))
                    = a * a + RatQ.invNat (k + 1) * RatQ.invNat (k + 1) +
                      ((-(a * RatQ.invNat (k + 1)) + a * RatQ.invNat (k + 1)) +
                       (-(a * RatQ.invNat (k + 1)) + a * RatQ.invNat (k + 1))) := by
                         simp only [RatQ.add_assoc, RatQ.add_left_comm, RatQ.add_comm]
                  _ = a * a + RatQ.invNat (k + 1) * RatQ.invNat (k + 1) := by
                         rw [RatQ.neg_add_cancel, RatQ.add_zero, RatQ.add_zero]
              have hstep1 : a * a ≤ a * a + RatQ.invNat (k + 1) * RatQ.invNat (k + 1) := by
                have := RatQ.add_le_add_left (RatQ.sq_nonneg (RatQ.invNat (k + 1))) (a * a)
                rwa [RatQ.add_zero] at this
              rw [← hid] at hstep1
              have hstep2 : RatQ.ofNat 2 * a * RatQ.invNat (k + 1) ≤
                  (RatQ.ofNat 2 * M + 1) * RatQ.invNat (k + 1) := by
                apply RatQ.mul_le_mul_of_nonneg_right _ hinv_nn
                have h1 := RatQ.mul_le_mul_of_nonneg_left ha_le_M (RatQ.ofNat_nonneg 2)
                have h2 := RatQ.add_le_add_left (by decide : (0 : RatQ) ≤ 1) (RatQ.ofNat 2 * M)
                rw [RatQ.add_zero] at h2
                exact RatQ.le_trans h1 h2
              exact RatQ.le_trans hstep1 (RatQ.add_le_add_left hstep2 _)
            have hremC := CReal.ofRat_le_ofRat.mpr hrem
            rw [CReal.ofRat_add] at hremC
            exact CReal.le_trans hremC (creal_add_le_add hsq1 (CReal.le_refl _))
          · have hsq_small : a * a ≤ (RatQ.ofNat 2 * M + 1) * RatQ.invNat (k + 1) := by
              have h1 := RatQ.mul_le_mul_of_nonneg ha_nn hlt ha_nn hlt
              have h2 := RatQ.mul_le_mul_of_nonneg_right hinv_le1 hinv_nn
              have h3 : (1 : RatQ) ≤ RatQ.ofNat 2 * M + 1 := by
                have := RatQ.add_le_add_right (RatQ.mul_nonneg (RatQ.ofNat_nonneg 2) hM_nn) 1
                rwa [RatQ.zero_add] at this
              exact RatQ.le_trans h1 (RatQ.le_trans h2 (RatQ.mul_le_mul_of_nonneg_right h3 hinv_nn))
            have hss_nn : (0 : CReal) ≤ s * s := by
              have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hs_nn (CReal.le_refl 0) hs_nn
              rwa [CReal.zero_mul] at this
            have h1 := creal_add_le_add hss_nn (CReal.ofRat_le_ofRat.mpr hsq_small)
            rwa [CReal.zero_add] at h1
        have hqC := CReal.ofRat_le_ofRat.mpr hq_le_a_sq
        rw [CReal.ofRat_add] at hqC
        have hu1 := CReal.le_trans hu_le_q (creal_add_le_add hqC (CReal.le_refl _))
        have hu2 := CReal.le_trans hu1 (creal_add_le_add
          (creal_add_le_add ha_sq_le_s (CReal.le_refl _)) (CReal.le_refl _))
        rw [CReal.add_assoc, CReal.add_assoc, ← CReal.ofRat_add, ← CReal.ofRat_add] at hu2
        refine CReal.le_trans hu2 (creal_add_le_add (CReal.le_refl _) (CReal.ofRat_le_ofRat.mpr ?_))
        have hsum : (RatQ.ofNat 2 * M + 1) * RatQ.invNat (k + 1) +
            (RatQ.ofNat 2 * M * RatQ.invNat (k + 1) + RatQ.invNat (k + 1)) =
            (RatQ.ofNat 4 * M + RatQ.ofNat 2) * RatQ.invNat (k + 1) := by
          have h22 : RatQ.ofNat 2 + RatQ.ofNat 2 = RatQ.ofNat 4 := by decide
          have h11 : (1 : RatQ) + 1 = RatQ.ofNat 2 := by decide
          have hc : (RatQ.ofNat 2 * M + 1) + (RatQ.ofNat 2 * M + 1) = RatQ.ofNat 4 * M + RatQ.ofNat 2 := by
            calc (RatQ.ofNat 2 * M + 1) + (RatQ.ofNat 2 * M + 1)
                = RatQ.ofNat 2 * M + (1 + (RatQ.ofNat 2 * M + 1)) := RatQ.add_assoc _ _ _
              _ = RatQ.ofNat 2 * M + (RatQ.ofNat 2 * M + (1 + 1)) := by
                    rw [RatQ.add_left_comm 1 (RatQ.ofNat 2 * M) 1]
              _ = (RatQ.ofNat 2 * M + RatQ.ofNat 2 * M) + (1 + 1) := (RatQ.add_assoc _ _ _).symm
              _ = (RatQ.ofNat 2 + RatQ.ofNat 2) * M + (1 + 1) := by rw [← RatQ.add_mul]
              _ = RatQ.ofNat 4 * M + RatQ.ofNat 2 := by rw [h22, h11]
          calc (RatQ.ofNat 2 * M + 1) * RatQ.invNat (k + 1) +
                (RatQ.ofNat 2 * M * RatQ.invNat (k + 1) + RatQ.invNat (k + 1))
              = (RatQ.ofNat 2 * M + 1) * RatQ.invNat (k + 1) +
                (RatQ.ofNat 2 * M * RatQ.invNat (k + 1) + 1 * RatQ.invNat (k + 1)) := by
                  rw [RatQ.one_mul]
            _ = (RatQ.ofNat 2 * M + 1) * RatQ.invNat (k + 1) +
                (RatQ.ofNat 2 * M + 1) * RatQ.invNat (k + 1) := by
                  rw [← RatQ.add_mul]
            _ = ((RatQ.ofNat 2 * M + 1) + (RatQ.ofNat 2 * M + 1)) * RatQ.invNat (k + 1) :=
                  (RatQ.add_mul _ _ _).symm
            _ = (RatQ.ofNat 4 * M + RatQ.ofNat 2) * RatQ.invNat (k + 1) := by rw [hc]
        rw [hsum]
        apply RatQ.mul_le_mul_of_nonneg_right _ hinv_nn
        exact RatQ.add_le_add (RatQ.mul_le_mul_of_nonneg_right (by decide : RatQ.ofNat 4 ≤ RatQ.ofNat 8) hM_nn)
          (by decide : RatQ.ofNat 2 ≤ RatQ.ofNat 4)
    have hC_nn : 0 ≤ RatQ.ofNat 8 * M + RatQ.ofNat 4 :=
      RatQ.add_le_add (RatQ.mul_nonneg (RatQ.ofNat_nonneg 8) hM_nn) (RatQ.ofNat_nonneg 4)
    exact CReal.le_antisymm
      (creal_le_of_forall_add_invNat hC_nn (fun k => (hbound_both k).1))
      (creal_le_of_forall_add_invNat hC_nn (fun k => (hbound_both k).2))

theorem sqrtOfCReal_unique {x y : CReal} (hy : 0 ≤ y) (hsq : y * y = x) :
    sqrtOfCReal x = y := by
  have hx : 0 ≤ x := by
    rw [← hsq]
    have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hy (CReal.le_refl 0) hy
    rwa [CReal.zero_mul] at this
  exact creal_eq_of_sq_eq_of_nonneg (sqrtOfCReal_nonneg x) hy
    ((sqrtOfCReal_sq hx).trans hsq.symm)

theorem sqrtOfCReal_mono {x y : CReal} (hx : 0 ≤ x) (hxy : x ≤ y) :
    sqrtOfCReal x ≤ sqrtOfCReal y := by
  have hy : 0 ≤ y := CReal.le_trans hx hxy
  apply creal_le_of_sq_le_of_nonneg (sqrtOfCReal_nonneg x) (sqrtOfCReal_nonneg y)
  rw [sqrtOfCReal_sq hx, sqrtOfCReal_sq hy]
  exact hxy

theorem sqrtOfCReal_mul {x y : CReal} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sqrtOfCReal (x * y) = sqrtOfCReal x * sqrtOfCReal y := by
  apply sqrtOfCReal_unique
  · have := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) (sqrtOfCReal_nonneg x)
      (CReal.le_refl 0) (sqrtOfCReal_nonneg y)
    rwa [CReal.zero_mul] at this
  · calc (sqrtOfCReal x * sqrtOfCReal y) * (sqrtOfCReal x * sqrtOfCReal y)
        = (sqrtOfCReal x * sqrtOfCReal x) * (sqrtOfCReal y * sqrtOfCReal y) := by
            rw [CReal.mul_assoc, CReal.mul_left_comm (sqrtOfCReal y), ← CReal.mul_assoc]
      _ = x * y := by rw [sqrtOfCReal_sq hx, sqrtOfCReal_sq hy]

theorem sqrtOfCReal_zero : sqrtOfCReal 0 = 0 :=
  sqrtOfCReal_unique (CReal.le_refl 0) (CReal.zero_mul 0)

theorem sqrtOfCReal_one : sqrtOfCReal 1 = 1 :=
  sqrtOfCReal_unique (CReal.ofRat_le_ofRat.mpr (by decide)) (CReal.one_mul 1)

/-- Constructive square root for nonnegative rationals `r : RatQ`. -/
def sqrtCReal (r : RatQ) (_hr : 0 ≤ r) : CReal :=
  sqrtOfCReal (CReal.ofRat r)

theorem sqrtCReal_nonneg (r : RatQ) (hr : 0 ≤ r) : 0 ≤ sqrtCReal r hr :=
  sqrtOfCReal_nonneg (CReal.ofRat r)

theorem sqrtCReal_sq (r : RatQ) (hr : 0 ≤ r) :
    sqrtCReal r hr * sqrtCReal r hr = CReal.ofRat r :=
  sqrtOfCReal_sq (CReal.ofRat_le_ofRat.mpr hr)

theorem sqrtCReal_unique {r : RatQ} (hr : 0 ≤ r) {y : CReal} (hy : 0 ≤ y)
    (hsq : y * y = CReal.ofRat r) : sqrtCReal r hr = y :=
  sqrtOfCReal_unique hy hsq

theorem sqrtCReal_mono {r s : RatQ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s) :
    sqrtCReal r hr ≤ sqrtCReal s hs :=
  sqrtOfCReal_mono (CReal.ofRat_le_ofRat.mpr hr) (CReal.ofRat_le_ofRat.mpr hrs)

theorem sqrtCReal_mul (r s : RatQ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    sqrtCReal (r * s) (RatQ.mul_nonneg hr hs) = sqrtCReal r hr * sqrtCReal s hs := by
  unfold sqrtCReal
  rw [CReal.ofRat_mul]
  exact sqrtOfCReal_mul (CReal.ofRat_le_ofRat.mpr hr) (CReal.ofRat_le_ofRat.mpr hs)

/-! ### Part 5: Named Algebraic Real Constants (`√2`, `√3`, `√5`, `φ`) -/

def sqrt2CReal : CReal := sqrtCReal 2 (by decide)
def sqrt3CReal : CReal := sqrtCReal 3 (by decide)
def sqrt5CReal : CReal := sqrtCReal 5 (by decide)
def phiCReal   : CReal := CReal.ofRat ((1 : RatQ) / 2) * (1 + sqrt5CReal)

theorem sqrt2CReal_nonneg : (0 : CReal) ≤ sqrt2CReal := sqrtCReal_nonneg 2 (by decide)
theorem sqrt2CReal_sq : sqrt2CReal * sqrt2CReal = 2 := sqrtCReal_sq 2 (by decide)

theorem sqrt3CReal_nonneg : (0 : CReal) ≤ sqrt3CReal := sqrtCReal_nonneg 3 (by decide)
theorem sqrt3CReal_sq : sqrt3CReal * sqrt3CReal = 3 := sqrtCReal_sq 3 (by decide)

theorem sqrt5CReal_nonneg : (0 : CReal) ≤ sqrt5CReal := sqrtCReal_nonneg 5 (by decide)
theorem sqrt5CReal_sq : sqrt5CReal * sqrt5CReal = 5 := sqrtCReal_sq 5 (by decide)

theorem two_mul_phiCReal : 2 * phiCReal = 1 + sqrt5CReal := by
  unfold phiCReal
  rw [← CReal.mul_assoc]
  change CReal.ofRat 2 * CReal.ofRat ((1 : RatQ) / 2) * (1 + sqrt5CReal) = 1 + sqrt5CReal
  rw [← CReal.ofRat_mul]
  have h1 : (2 : RatQ) * ((1 : RatQ) / 2) = 1 := by decide
  rw [h1]
  exact CReal.one_mul _

theorem phiCReal_sq : phiCReal * phiCReal = phiCReal + 1 := by
  apply creal_eq_of_mul_eq_mul_left (c := 4) (by decide)
  have h4eq : CReal.ofRat 4 = (2 : CReal) * 2 := by
    change CReal.ofRat 4 = CReal.ofRat 2 * CReal.ofRat 2
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  have hL : CReal.ofRat 4 * (phiCReal * phiCReal) = (2 * phiCReal) * (2 * phiCReal) := by
    rw [h4eq]
    calc ((2 : CReal) * 2) * (phiCReal * phiCReal)
        = (2 : CReal) * (2 * (phiCReal * phiCReal)) := CReal.mul_assoc _ _ _
      _ = (2 : CReal) * ((2 * phiCReal) * phiCReal) := by rw [CReal.mul_assoc 2 phiCReal phiCReal]
      _ = (2 : CReal) * (phiCReal * (2 * phiCReal)) := by rw [CReal.mul_comm (2 * phiCReal) phiCReal]
      _ = (2 * phiCReal) * (2 * phiCReal) := (CReal.mul_assoc 2 phiCReal (2 * phiCReal)).symm
  have hR : CReal.ofRat 4 * (phiCReal + 1) = 2 * (2 * phiCReal) + 4 := by
    rw [CReal.mul_add, CReal.mul_one]
    change CReal.ofRat 4 * phiCReal + 4 = 2 * (2 * phiCReal) + 4
    rw [h4eq, CReal.mul_assoc]
  rw [hL, hR, two_mul_phiCReal]
  rw [CReal.add_mul, CReal.mul_add, CReal.mul_add, CReal.one_mul, CReal.one_mul, CReal.mul_one,
      sqrt5CReal_sq, CReal.mul_add, CReal.mul_one]
  have h2s : sqrt5CReal + sqrt5CReal = 2 * sqrt5CReal := by
    have h2 : (2 : CReal) = 1 + 1 := by
      change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rw [h2, CReal.add_mul, CReal.one_mul]
  have h15 : (1 : CReal) + 5 = 2 + 4 := by
    change CReal.ofRat 1 + CReal.ofRat 5 = CReal.ofRat 2 + CReal.ofRat 4
    rw [← CReal.ofRat_add, ← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
  calc (1 : CReal) + sqrt5CReal + (sqrt5CReal + 5)
      = 1 + (sqrt5CReal + (sqrt5CReal + 5)) := CReal.add_assoc _ _ _
    _ = 1 + ((sqrt5CReal + sqrt5CReal) + 5) := by rw [← CReal.add_assoc sqrt5CReal sqrt5CReal 5]
    _ = 1 + (5 + (sqrt5CReal + sqrt5CReal)) := by rw [CReal.add_comm (sqrt5CReal + sqrt5CReal) 5]
    _ = (1 + 5) + (sqrt5CReal + sqrt5CReal) := (CReal.add_assoc 1 5 _).symm
    _ = (2 + 4) + 2 * sqrt5CReal := by rw [h15, h2s]
    _ = 2 + (4 + 2 * sqrt5CReal) := CReal.add_assoc _ _ _
    _ = 2 + (2 * sqrt5CReal + 4) := by rw [CReal.add_comm 4 (2 * sqrt5CReal)]
    _ = 2 + 2 * sqrt5CReal + 4 := (CReal.add_assoc _ _ _).symm

theorem phiCReal_ge_one : (1 : CReal) ≤ phiCReal := by
  have h01 : (0 : CReal) ≤ 1 := by
    change CReal.ofRat 0 ≤ CReal.ofRat 1; exact CReal.ofRat_le_ofRat.mpr (by decide)
  have h5 : (1 : CReal) ≤ sqrt5CReal := by
    apply creal_le_of_sq_le_of_nonneg h01 sqrt5CReal_nonneg
    rw [CReal.one_mul, sqrt5CReal_sq]
    change CReal.ofRat 1 ≤ CReal.ofRat 5; exact CReal.ofRat_le_ofRat.mpr (by decide)
  have h2le : CReal.ofRat 2 * (1 : CReal) ≤ CReal.ofRat 2 * phiCReal := by
    change (2 : CReal) * 1 ≤ 2 * phiCReal
    rw [two_mul_phiCReal, CReal.mul_one]
    have h2 : (2 : CReal) = 1 + 1 := by
      change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rw [h2]
    exact creal_add_le_add (CReal.le_refl 1) h5
  exact creal_le_of_mul_le_mul_left (c := 2) (by decide) h2le

theorem phiCReal_nonneg : (0 : CReal) ≤ phiCReal := by
  have h01 : (0 : CReal) ≤ 1 := by
    change CReal.ofRat 0 ≤ CReal.ofRat 1; exact CReal.ofRat_le_ofRat.mpr (by decide)
  exact CReal.le_trans h01 phiCReal_ge_one

theorem phiCReal_le_two : phiCReal ≤ 2 := by
  have h03 : (0 : CReal) ≤ 3 := by
    change CReal.ofRat 0 ≤ CReal.ofRat 3; exact CReal.ofRat_le_ofRat.mpr (by decide)
  have h5 : sqrt5CReal ≤ 3 := by
    apply creal_le_of_sq_le_of_nonneg sqrt5CReal_nonneg h03
    rw [sqrt5CReal_sq]
    change CReal.ofRat 5 ≤ CReal.ofRat 3 * CReal.ofRat 3
    rw [← CReal.ofRat_mul]; exact CReal.ofRat_le_ofRat.mpr (by decide : (5 : RatQ) ≤ 3 * 3)
  have h2le : CReal.ofRat 2 * phiCReal ≤ CReal.ofRat 2 * 2 := by
    change 2 * phiCReal ≤ 2 * 2
    rw [two_mul_phiCReal]
    have h4 : (1 : CReal) + 3 = 2 * 2 := by
      change CReal.ofRat 1 + CReal.ofRat 3 = CReal.ofRat 2 * CReal.ofRat 2
      rw [← CReal.ofRat_add, ← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
    rw [← h4]
    exact creal_add_le_add (CReal.le_refl 1) h5
  exact creal_le_of_mul_le_mul_left (c := 2) (by decide) h2le

end TrigCReal
