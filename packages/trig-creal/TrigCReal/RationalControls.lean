import TrigCReal.AlgebraicBridge

/-!
# TrigCReal.RationalControls — Domain-Valid R5 Exact Rational-Angle Controls on `CReal`

Pure-`Init` constructive proofs (zero Mathlib, zero `Classical.choice`, zero `sorryAx`)
of all eleven exact rational-angle cosine controls on `CReal`, each paired with an
explicit `IsRealPiRational` witness (zero false-positive irrationality):

1.  `cos(0) = 1`
2.  `cos(π) = -1`
3.  `cos(π/2) = 0`
4.  `cos(π/3) = 1/2`
5.  `cos(2π/3) = -1/2`
6.  `cos(π/4) = √2 / 2`
7.  `cos(π/6) = √3 / 2`
8.  `cos(π/5) = φ / 2`
9.  `4 cos²(π/10) = 2 + φ`
10. `4 cos²(π/8) = 2 + √2`
11. `4 cos²(π/12) = 2 + √3`
-/

namespace TrigCReal

/-- Rational fraction of `piCReal`: `piDiv k = (1 / k) * piCReal`. -/
def piDiv (k : Nat) : CReal :=
  CReal.ofRat (RatQ.invNat k) * piCReal

private theorem creal_two_eq_one_add_one : (2 : CReal) = 1 + 1 := by
  change CReal.ofRat 2 = CReal.ofRat 1 + CReal.ofRat 1
  rw [← CReal.ofRat_add]
  exact congrArg CReal.ofRat (by decide)

private theorem creal_four_eq_two_mul_two : (4 : CReal) = 2 * 2 := by
  change CReal.ofRat 4 = CReal.ofRat 2 * CReal.ofRat 2
  rw [← CReal.ofRat_mul]
  exact congrArg CReal.ofRat (by decide)

theorem nat_mul_piDiv {k : Nat} (hk : 0 < k) :
    CReal.ofRat (RatQ.ofNat k) * piDiv k = piCReal := by
  unfold piDiv
  rw [← CReal.mul_assoc, ← CReal.ofRat_mul, RatQ.invNat_eq_one_div k hk,
      ← RatQ.mul_div_assoc, RatQ.mul_one,
      RatQ.div_self (RatQ.ofNat_ne_zero (Nat.ne_of_gt hk))]
  exact CReal.one_mul piCReal

theorem piDiv_isRealPiRational {k : Nat} (hk : 0 < k) : IsRealPiRational (piDiv k) :=
  ⟨1, k, hk, by
    rw [nat_mul_piDiv hk]
    change piCReal = 1 * piCReal
    rw [CReal.one_mul]⟩

theorem nat_mul_piDiv_isRealPiRational (m : Nat) {k : Nat} (hk : 0 < k) :
    IsRealPiRational (CReal.ofRat (RatQ.ofNat m) * piDiv k) :=
  ⟨(m : Int), k, hk, by
    rw [CReal.mul_left_comm, nat_mul_piDiv hk, RatQ.ofNat_eq_ofInt]⟩

theorem piDiv_nonneg {k : Nat} (hk : 0 < k) : (0 : CReal) ≤ piDiv k := by
  unfold piDiv
  have hinv : (0 : CReal) ≤ CReal.ofRat (RatQ.invNat k) := by
    change CReal.ofRat 0 ≤ CReal.ofRat (RatQ.invNat k)
    exact CReal.ofRat_le_ofRat.mpr (RatQ.invNat_nonneg hk)
  have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) hinv (CReal.le_refl 0) piCReal_nonneg
  rwa [CReal.zero_mul] at h

theorem piDiv_le_piDiv {m n : Nat} (hm : 0 < m) (hmn : m ≤ n) :
    piDiv n ≤ piDiv m := by
  unfold piDiv
  have hn : 0 < n := Nat.lt_of_lt_of_le hm hmn
  have hinv_nn : (0 : CReal) ≤ CReal.ofRat (RatQ.invNat n) := by
    change CReal.ofRat 0 ≤ CReal.ofRat (RatQ.invNat n)
    exact CReal.ofRat_le_ofRat.mpr (RatQ.invNat_nonneg hn)
  have hinv_le : CReal.ofRat (RatQ.invNat n) ≤ CReal.ofRat (RatQ.invNat m) :=
    CReal.ofRat_le_ofRat.mpr (RatQ.invNat_le_invNat hm hmn)
  exact creal_mul_le_mul_of_nonneg hinv_nn hinv_le piCReal_nonneg (CReal.le_refl piCReal)

theorem piDiv_le_pi {k : Nat} (hk : 0 < k) : piDiv k ≤ piCReal := by
  have h1 : piDiv 1 = piCReal := by
    have h := nat_mul_piDiv (k := 1) Nat.one_pos
    change 1 * piDiv 1 = piCReal at h
    rwa [CReal.one_mul] at h
  rw [← h1]
  exact piDiv_le_piDiv Nat.one_pos hk

theorem piDiv_two_eq_piHalf : piDiv 2 = piHalf := by
  apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 2)
  change CReal.ofRat (RatQ.ofNat 2) * piDiv 2 = 2 * piHalf
  rw [nat_mul_piDiv (by decide), creal_two_eq_one_add_one, CReal.add_mul, CReal.one_mul]
  rfl

theorem piDiv_double_add {k : Nat} (hk : 0 < k) :
    piDiv (2 * k) + piDiv (2 * k) = piDiv k := by
  apply creal_eq_of_mul_eq_mul_left (RatQ.ofNat_pos hk)
  rw [nat_mul_piDiv hk]
  have h2 : piDiv (2 * k) + piDiv (2 * k) = 2 * piDiv (2 * k) := by
    rw [creal_two_eq_one_add_one, CReal.add_mul, CReal.one_mul]
  rw [h2, ← CReal.mul_assoc]
  have h2k : CReal.ofRat (RatQ.ofNat k) * (2 : CReal) = CReal.ofRat (RatQ.ofNat (2 * k)) := by
    change CReal.ofRat (RatQ.ofNat k) * CReal.ofRat (RatQ.ofNat 2) = _
    rw [← CReal.ofRat_mul, ← RatQ.ofNat_mul, Nat.mul_comm]
  rw [h2k]
  exact nat_mul_piDiv (by omega : 0 < 2 * k)

theorem cosCReal_piDiv_nonneg {k : Nat} (hk : 2 ≤ k) :
    (0 : CReal) ≤ cosCReal (piDiv k) := by
  have h0 : (0 : CReal) ≤ piDiv k := piDiv_nonneg (by omega)
  have hle : piDiv k ≤ piDiv 2 := piDiv_le_piDiv (by decide) hk
  have hpi : piDiv 2 ≤ piCReal := piDiv_le_pi (by decide)
  have hanti := cosCReal_antitone_on_0_pi h0 hle hpi
  rw [piDiv_two_eq_piHalf, cosCReal_piHalf] at hanti
  exact hanti

theorem four_cos_sq_piDiv_double {k : Nat} (hk : 0 < k) :
    4 * cosCReal (piDiv (2 * k)) * cosCReal (piDiv (2 * k)) =
      2 + 2 * cosCReal (piDiv k) := by
  have hcos : cosCReal (piDiv k) =
      2 * cosCReal (piDiv (2 * k)) * cosCReal (piDiv (2 * k)) - 1 := by
    rw [← piDiv_double_add hk, cosCReal_double]
  rw [hcos, CReal.mul_sub, CReal.mul_one, ← CReal.mul_assoc 2, ← CReal.mul_assoc 2,
      ← creal_four_eq_two_mul_two, CReal.add_comm 2, CReal.sub_add_cancel]

/-! ## Exact Controls 1–3: `0`, `π`, `π/2` -/

/-- Control 1: `cos(0) = 1` with `IsRealPiRational 0`. -/
theorem control_cos_zero :
    IsRealPiRational 0 ∧ cosCReal 0 = 1 :=
  ⟨isRealPiRational_zero, cosCReal_zero⟩

/-- Control 2: `cos(π) = -1` with `IsRealPiRational π`. -/
theorem control_cos_pi :
    IsRealPiRational piCReal ∧ cosCReal piCReal = CReal.ofRat (-1) :=
  ⟨isRealPiRational_pi, cosCReal_pi⟩

/-- Control 3: `cos(π/2) = 0` with `IsRealPiRational (π/2)`. -/
theorem control_cos_pi_div_2 :
    IsRealPiRational (piDiv 2) ∧ cosCReal (piDiv 2) = 0 :=
  ⟨piDiv_isRealPiRational (by decide), by rw [piDiv_two_eq_piHalf]; exact cosCReal_piHalf⟩

/-! ## Exact Control 4 & 5: `cos(π/3) = 1/2` and `cos(2π/3) = -1/2` -/

private theorem cheb2_three_add_two_factor (t : CReal) :
    cheb2 3 t + 2 = (t + 2) * ((t - 1) * (t - 1)) := by
  have hc3 : cheb2 3 t = t * (t * t - 2) - t := rfl
  rw [hc3]
  have hL : t * (t * t - 2) - t + 2 = t * (t * t) - 3 * t + 2 := by
    have h3 : (3 : CReal) = 2 + 1 := by
      change CReal.ofRat 3 = CReal.ofRat 2 + CReal.ofRat 1
      rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
    rw [CReal.mul_sub, CReal.mul_comm t 2, h3, CReal.add_mul, CReal.one_mul,
        CReal.sub_eq_add_neg (t * (t * t) - 2 * t),
        CReal.sub_eq_add_neg (t * (t * t)),
        CReal.sub_eq_add_neg (t * (t * t)),
        CReal.neg_add, CReal.add_assoc (t * (t * t))]
  have hsq : (t - 1) * (t - 1) = t * t - 2 * t + 1 := by
    rw [CReal.sub_mul, CReal.mul_sub, CReal.mul_sub, CReal.mul_one, CReal.one_mul,
        creal_two_eq_one_add_one, CReal.add_mul, CReal.one_mul,
        CReal.sub_eq_add_neg (t * t - t),
        CReal.sub_eq_add_neg (t * t),
        CReal.sub_eq_add_neg t 1,
        CReal.neg_add, CReal.neg_neg,
        CReal.sub_eq_add_neg (t * t),
        CReal.neg_add,
        ← CReal.add_assoc (t * t + -t),
        CReal.add_assoc (t * t) (-t) (-t), CReal.one_mul]
  have hR : (t + 2) * (t * t - 2 * t + 1) = t * (t * t) - 3 * t + 2 := by
    rw [CReal.add_mul, CReal.mul_add, CReal.mul_sub, CReal.mul_one,
        CReal.mul_add, CReal.mul_sub, CReal.mul_one]
    have h2t2 : t * (2 * t) = 2 * (t * t) := by
      rw [← CReal.mul_assoc, CReal.mul_comm t 2, CReal.mul_assoc]
    have h4t : (2 : CReal) * (2 * t) = 4 * t := by
      rw [← CReal.mul_assoc, ← creal_four_eq_two_mul_two]
    have h34 : (1 : CReal) * t + -(4 * t) = -(3 * t) := by
      have h14 : (1 : CReal) + -(4 : CReal) = -(3 : CReal) := by
        change CReal.ofRat 1 + -CReal.ofRat 4 = -CReal.ofRat 3
        rw [← CReal.ofRat_neg, ← CReal.ofRat_add, ← CReal.ofRat_neg]
        exact congrArg CReal.ofRat (by decide)
      rw [← CReal.neg_mul, ← CReal.add_mul, h14, CReal.neg_mul]
    rw [h2t2, h4t]
    let a := t * (t * t); let b := (2 : CReal) * (t * t); let d := (4 : CReal) * t
    change (a - b + t) + (b - d + 2) = a - 3 * t + 2
    rw [CReal.sub_eq_add_neg a b, CReal.sub_eq_add_neg b d, CReal.sub_eq_add_neg a (3 * t)]
    calc (a + -b + t) + (b + -d + 2)
        = (a + (-b + b)) + (t + -d) + 2 := by
            calc (a + -b + t) + (b + -d + 2)
                = ((a + -b + t) + (b + -d)) + 2 := (CReal.add_assoc _ _ 2).symm
              _ = ((a + (-b + t)) + (b + -d)) + 2 := by rw [CReal.add_assoc a (-b) t]
              _ = (a + ((-b + t) + (b + -d))) + 2 := by rw [CReal.add_assoc a (-b + t)]
              _ = (a + ((-b + b) + (t + -d))) + 2 := by
                    have hmid : (-b + t) + (b + -d) = (-b + b) + (t + -d) := by
                      calc (-b + t) + (b + -d)
                          = -b + (t + (b + -d)) := CReal.add_assoc _ _ _
                        _ = -b + (b + (t + -d)) := by rw [CReal.add_left_comm t b (-d)]
                        _ = (-b + b) + (t + -d) := (CReal.add_assoc _ _ _).symm
                    rw [hmid]
              _ = (a + (-b + b)) + (t + -d) + 2 := by rw [← CReal.add_assoc a (-b + b)]
      _ = (a + 0) + (1 * t + -d) + 2 := by rw [CReal.add_comm (-b) b, CReal.add_neg_cancel, CReal.one_mul]
      _ = a + -(3 * t) + 2 := by rw [CReal.add_zero, h34]
  rw [hL, hsq, hR]

theorem two_mul_cosCReal_piDiv_three :
    2 * cosCReal (piDiv 3) = 1 := by
  let t := 2 * cosCReal (piDiv 3)
  have hcheb : cheb2 3 t = CReal.ofRat (-2) := by
    change cheb2 3 (2 * cosCReal (piDiv 3)) = CReal.ofRat (-2)
    rw [← two_mul_cosCReal_nat_mul (piDiv 3) 3, nat_mul_piDiv (by decide), cosCReal_pi]
    change CReal.ofRat 2 * CReal.ofRat (-1) = CReal.ofRat (-2)
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  have hzero : cheb2 3 t + 2 = 0 := by
    rw [hcheb]
    change CReal.ofRat (-2) + CReal.ofRat 2 = CReal.ofRat 0
    rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
  rw [cheb2_three_add_two_factor t, CReal.mul_comm] at hzero
  have ht_nn : (0 : CReal) ≤ t := by
    have h02 : (0 : CReal) ≤ 2 := by
      change CReal.ofRat 0 ≤ CReal.ofRat 2; exact CReal.ofRat_le_ofRat.mpr (by decide)
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h02 (CReal.le_refl 0)
      (cosCReal_piDiv_nonneg (k := 3) (by decide))
    rwa [CReal.zero_mul] at h
  have ht2_ge : CReal.ofRat 2 ≤ t + 2 := by
    have h := creal_add_le_add ht_nn (CReal.le_refl (2 : CReal))
    rwa [CReal.zero_add] at h
  have hsq0 : (t - 1) * (t - 1) = 0 :=
    creal_eq_zero_of_mul_eq_zero_of_pos_bound (by decide : (0 : RatQ) < 2) ht2_ge hzero
  have ht1 : t - 1 = 0 := creal_eq_zero_of_sq_eq_zero hsq0
  have h := congrArg (fun z => z + 1) ht1
  rw [CReal.sub_add_cancel, CReal.zero_add] at h
  exact h

theorem cosCReal_piDiv_three :
    cosCReal (piDiv 3) = CReal.ofRat ((1 : RatQ) / 2) := by
  apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 2)
  change 2 * cosCReal (piDiv 3) = CReal.ofRat 2 * CReal.ofRat ((1 : RatQ) / 2)
  rw [two_mul_cosCReal_piDiv_three, ← CReal.ofRat_mul]
  exact congrArg CReal.ofRat (by decide)

/-- Control 4: `cos(π/3) = 1/2` with `IsRealPiRational (π/3)`. -/
theorem control_cos_pi_div_3 :
    IsRealPiRational (piDiv 3) ∧ cosCReal (piDiv 3) = CReal.ofRat ((1 : RatQ) / 2) :=
  ⟨piDiv_isRealPiRational (by decide), cosCReal_piDiv_three⟩

theorem cosCReal_two_mul_piDiv_three :
    cosCReal (2 * piDiv 3) = CReal.ofRat (-(1 : RatQ) / 2) := by
  have hsub : 2 * piDiv 3 = piCReal - piDiv 3 := by
    have hsum : 2 * piDiv 3 + piDiv 3 = piCReal := by
      have h3 : (2 : CReal) + 1 = CReal.ofRat (RatQ.ofNat 3) := by
        change CReal.ofRat 2 + CReal.ofRat 1 = CReal.ofRat 3
        rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
      calc 2 * piDiv 3 + piDiv 3
          = 2 * piDiv 3 + 1 * piDiv 3 := by rw [CReal.one_mul]
        _ = (2 + 1) * piDiv 3 := (CReal.add_mul 2 1 _).symm
        _ = CReal.ofRat (RatQ.ofNat 3) * piDiv 3 := by rw [h3]
        _ = piCReal := nat_mul_piDiv (by decide)
    have h := congrArg (fun z => z - piDiv 3) hsum
    rwa [CReal.add_sub_cancel] at h
  rw [hsub, cosCReal_pi_sub, cosCReal_piDiv_three, ← CReal.ofRat_neg]
  exact congrArg CReal.ofRat (by decide)

/-- Control 5: `cos(2π/3) = -1/2` with `IsRealPiRational (2π/3)`. -/
theorem control_cos_two_pi_div_3 :
    IsRealPiRational (2 * piDiv 3) ∧ cosCReal (2 * piDiv 3) = CReal.ofRat (-(1 : RatQ) / 2) :=
  ⟨nat_mul_piDiv_isRealPiRational 2 (k := 3) (by decide), cosCReal_two_mul_piDiv_three⟩

/-! ## Exact Control 6 & 7: `cos(π/4) = √2/2` and `cos(π/6) = √3/2` -/

theorem two_mul_cosCReal_piDiv_four :
    2 * cosCReal (piDiv 4) = sqrt2CReal := by
  have hnn : (0 : CReal) ≤ 2 * cosCReal (piDiv 4) := by
    have h02 : (0 : CReal) ≤ 2 := by
      change CReal.ofRat 0 ≤ CReal.ofRat 2; exact CReal.ofRat_le_ofRat.mpr (by decide)
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h02 (CReal.le_refl 0)
      (cosCReal_piDiv_nonneg (k := 4) (by decide))
    rwa [CReal.zero_mul] at h
  apply creal_eq_of_sq_eq_of_nonneg hnn sqrt2CReal_nonneg
  have h4 := four_cos_sq_piDiv_double (k := 2) (by decide)
  change 4 * cosCReal (piDiv 4) * cosCReal (piDiv 4) = 2 + 2 * cosCReal (piDiv 2) at h4
  rw [piDiv_two_eq_piHalf, cosCReal_piHalf, CReal.mul_zero, CReal.add_zero] at h4
  calc (2 * cosCReal (piDiv 4)) * (2 * cosCReal (piDiv 4))
      = 4 * cosCReal (piDiv 4) * cosCReal (piDiv 4) := by
          rw [CReal.mul_assoc 2, CReal.mul_left_comm (cosCReal (piDiv 4)) 2,
              ← CReal.mul_assoc 2 2, ← creal_four_eq_two_mul_two, ← CReal.mul_assoc 4]
    _ = 2 := h4
    _ = sqrt2CReal * sqrt2CReal := sqrt2CReal_sq.symm

theorem cosCReal_piDiv_four :
    cosCReal (piDiv 4) = CReal.ofRat ((1 : RatQ) / 2) * sqrt2CReal := by
  apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 2)
  rw [← CReal.mul_assoc, ← CReal.ofRat_mul]
  change 2 * cosCReal (piDiv 4) = CReal.ofRat (2 * ((1 : RatQ) / 2)) * sqrt2CReal
  have h1 : (2 : RatQ) * ((1 : RatQ) / 2) = 1 := by decide
  rw [h1, two_mul_cosCReal_piDiv_four]
  exact (CReal.one_mul sqrt2CReal).symm

/-- Control 6: `cos(π/4) = √2/2` with `IsRealPiRational (π/4)`. -/
theorem control_cos_pi_div_4 :
    IsRealPiRational (piDiv 4) ∧ cosCReal (piDiv 4) = CReal.ofRat ((1 : RatQ) / 2) * sqrt2CReal :=
  ⟨piDiv_isRealPiRational (by decide), cosCReal_piDiv_four⟩

theorem two_mul_cosCReal_piDiv_six :
    2 * cosCReal (piDiv 6) = sqrt3CReal := by
  have hnn : (0 : CReal) ≤ 2 * cosCReal (piDiv 6) := by
    have h02 : (0 : CReal) ≤ 2 := by
      change CReal.ofRat 0 ≤ CReal.ofRat 2; exact CReal.ofRat_le_ofRat.mpr (by decide)
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h02 (CReal.le_refl 0)
      (cosCReal_piDiv_nonneg (k := 6) (by decide))
    rwa [CReal.zero_mul] at h
  apply creal_eq_of_sq_eq_of_nonneg hnn sqrt3CReal_nonneg
  have h4 := four_cos_sq_piDiv_double (k := 3) (by decide)
  change 4 * cosCReal (piDiv 6) * cosCReal (piDiv 6) = 2 + 2 * cosCReal (piDiv 3) at h4
  rw [two_mul_cosCReal_piDiv_three] at h4
  have h21 : (2 : CReal) + 1 = 3 := by
    change CReal.ofRat 2 + CReal.ofRat 1 = CReal.ofRat 3
    rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
  rw [h21] at h4
  calc (2 * cosCReal (piDiv 6)) * (2 * cosCReal (piDiv 6))
      = 4 * cosCReal (piDiv 6) * cosCReal (piDiv 6) := by
          rw [CReal.mul_assoc 2, CReal.mul_left_comm (cosCReal (piDiv 6)) 2,
              ← CReal.mul_assoc 2 2, ← creal_four_eq_two_mul_two, ← CReal.mul_assoc 4]
    _ = 3 := h4
    _ = sqrt3CReal * sqrt3CReal := sqrt3CReal_sq.symm

theorem cosCReal_piDiv_six :
    cosCReal (piDiv 6) = CReal.ofRat ((1 : RatQ) / 2) * sqrt3CReal := by
  apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 2)
  rw [← CReal.mul_assoc, ← CReal.ofRat_mul]
  change 2 * cosCReal (piDiv 6) = CReal.ofRat (2 * ((1 : RatQ) / 2)) * sqrt3CReal
  have h1 : (2 : RatQ) * ((1 : RatQ) / 2) = 1 := by decide
  rw [h1, two_mul_cosCReal_piDiv_six]
  exact (CReal.one_mul sqrt3CReal).symm

/-- Control 7: `cos(π/6) = √3/2` with `IsRealPiRational (π/6)`. -/
theorem control_cos_pi_div_6 :
    IsRealPiRational (piDiv 6) ∧ cosCReal (piDiv 6) = CReal.ofRat ((1 : RatQ) / 2) * sqrt3CReal :=
  ⟨piDiv_isRealPiRational (by decide), cosCReal_piDiv_six⟩

/-! ## Exact Control 8: `cos(π/5) = φ/2` (via `cheb2 5 t + 2 = (t + 2)(t² - t - 1)²`) -/

private def polyAddZ : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAddZ p q

private def polyScaleZ (c : Int) : List Int → List Int
  | [] => []
  | a :: p => (c * a) :: polyScaleZ c p

private def polyMulZ : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => polyAddZ (polyScaleZ a q) (0 :: polyMulZ p q)

private theorem evalPolyCReal_polyAddZ :
    ∀ (p q : List Int) (t : CReal),
      evalPolyCReal (polyAddZ p q) t = evalPolyCReal p t + evalPolyCReal q t
  | [], q, t => by simp only [polyAddZ, evalPolyCReal, CReal.zero_add]
  | a :: p, [], t => by simp only [polyAddZ, evalPolyCReal, CReal.add_zero]
  | a :: p, b :: q, t => by
    simp only [polyAddZ, evalPolyCReal, evalPolyCReal_polyAddZ p q t,
      RatQ.ofInt_add, CReal.ofRat_add, CReal.mul_add]
    let x1 := CReal.ofRat (RatQ.ofInt a); let x2 := CReal.ofRat (RatQ.ofInt b)
    let y1 := t * evalPolyCReal p t; let y2 := t * evalPolyCReal q t
    change (x1 + x2) + (y1 + y2) = (x1 + y1) + (x2 + y2)
    calc (x1 + x2) + (y1 + y2)
        = x1 + (x2 + (y1 + y2)) := CReal.add_assoc _ _ _
      _ = x1 + (y1 + (x2 + y2)) := by rw [CReal.add_left_comm x2 y1 y2]
      _ = (x1 + y1) + (x2 + y2) := (CReal.add_assoc _ _ _).symm

private theorem evalPolyCReal_polyScaleZ (c : Int) :
    ∀ (p : List Int) (t : CReal),
      evalPolyCReal (polyScaleZ c p) t = CReal.ofRat (RatQ.ofInt c) * evalPolyCReal p t
  | [], t => by simp only [polyScaleZ, evalPolyCReal, CReal.mul_zero]
  | a :: p, t => by
    simp only [polyScaleZ, evalPolyCReal, evalPolyCReal_polyScaleZ c p t,
      RatQ.ofInt_mul, CReal.ofRat_mul, CReal.mul_add, CReal.mul_left_comm t]

private theorem evalPolyCReal_polyMulZ :
    ∀ (p q : List Int) (t : CReal),
      evalPolyCReal (polyMulZ p q) t = evalPolyCReal p t * evalPolyCReal q t
  | [], q, t => by simp only [polyMulZ, evalPolyCReal, CReal.zero_mul]
  | a :: p, q, t => by
    simp only [polyMulZ, evalPolyCReal_polyAddZ, evalPolyCReal_polyScaleZ]
    have h0 : evalPolyCReal (0 :: polyMulZ p q) t = t * (evalPolyCReal p t * evalPolyCReal q t) := by
      simp only [evalPolyCReal, evalPolyCReal_polyMulZ p q t]
      change 0 + _ = _; rw [CReal.zero_add]
    rw [h0]
    simp only [evalPolyCReal, CReal.add_mul, CReal.mul_assoc]

private theorem evalPolyCReal_cheb5_add_two (t : CReal) :
    cheb2 5 t + 2 = evalPolyCReal [2, 5, 0, -5, 0, 1] t := by
  have h5 : chebPolyC 5 = [0, 5, 0, -5, 0, 1] := by decide
  have hev := evalPolyCReal_chebPolyC t 5
  rw [h5] at hev
  rw [← hev]
  simp only [evalPolyCReal]
  have h0 : CReal.ofRat (RatQ.ofInt 0) = 0 := rfl
  have h2 : CReal.ofRat (RatQ.ofInt 2) = 2 := rfl
  rw [h0, h2, CReal.zero_add, CReal.add_comm _ 2]

private theorem evalPolyCReal_factor_deg5 (t : CReal) :
    (t + 2) * ((t * t - t - 1) * (t * t - t - 1)) =
      evalPolyCReal [2, 5, 0, -5, 0, 1] t := by
  have hpoly : polyMulZ [2, 1] (polyMulZ [-1, -1, 1] [-1, -1, 1]) = [2, 5, 0, -5, 0, 1] := by
    decide
  rw [← hpoly, evalPolyCReal_polyMulZ, evalPolyCReal_polyMulZ]
  have hlin : evalPolyCReal [2, 1] t = t + 2 := by
    simp only [evalPolyCReal]
    change 2 + t * (1 + t * 0) = t + 2
    rw [CReal.mul_zero, CReal.add_zero, CReal.mul_one, CReal.add_comm]
  have hquad : evalPolyCReal [-1, -1, 1] t = t * t - t - 1 := by
    simp only [evalPolyCReal]
    change CReal.ofRat (-1) + t * (CReal.ofRat (-1) + t * (1 + t * 0)) = t * t - t - 1
    rw [CReal.mul_zero, CReal.add_zero, CReal.mul_one, CReal.mul_add,
        CReal.ofRat_neg, CReal.mul_neg]
    change -(1 : CReal) + (-(t * 1) + t * t) = t * t - t - 1
    rw [CReal.mul_one, CReal.sub_eq_add_neg (t * t - t), CReal.sub_eq_add_neg (t * t),
        CReal.add_comm (-(t : CReal)) (t * t), CReal.add_comm (-(1 : CReal))]
  rw [hlin, hquad]

theorem two_mul_cosCReal_piDiv_five :
    2 * cosCReal (piDiv 5) = phiCReal := by
  let t := 2 * cosCReal (piDiv 5)
  have hcheb : cheb2 5 t = CReal.ofRat (-2) := by
    change cheb2 5 (2 * cosCReal (piDiv 5)) = CReal.ofRat (-2)
    rw [← two_mul_cosCReal_nat_mul (piDiv 5) 5, nat_mul_piDiv (by decide), cosCReal_pi]
    change CReal.ofRat 2 * CReal.ofRat (-1) = CReal.ofRat (-2)
    rw [← CReal.ofRat_mul]; exact congrArg CReal.ofRat (by decide)
  have hzero : cheb2 5 t + 2 = 0 := by
    rw [hcheb]
    change CReal.ofRat (-2) + CReal.ofRat 2 = CReal.ofRat 0
    rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
  rw [evalPolyCReal_cheb5_add_two t, ← evalPolyCReal_factor_deg5 t, CReal.mul_comm] at hzero
  have ht_nn : (0 : CReal) ≤ t := by
    have h02 : (0 : CReal) ≤ 2 := by
      change CReal.ofRat 0 ≤ CReal.ofRat 2; exact CReal.ofRat_le_ofRat.mpr (by decide)
    have h := creal_mul_le_mul_of_nonneg (CReal.le_refl 0) h02 (CReal.le_refl 0)
      (cosCReal_piDiv_nonneg (k := 5) (by decide))
    rwa [CReal.zero_mul] at h
  have ht2_ge : CReal.ofRat 2 ≤ t + 2 := by
    have h := creal_add_le_add ht_nn (CReal.le_refl (2 : CReal))
    rwa [CReal.zero_add] at h
  have hsq0 : (t * t - t - 1) * (t * t - t - 1) = 0 :=
    creal_eq_zero_of_mul_eq_zero_of_pos_bound (by decide : (0 : RatQ) < 2) ht2_ge hzero
  have hq0 : t * t - t - 1 = 0 := creal_eq_zero_of_sq_eq_zero hsq0
  have h2t_sq : (2 * t - 1) * (2 * t - 1) = sqrt5CReal * sqrt5CReal := by
    rw [sqrt5CReal_sq]
    have h4q : 4 * (t * t - t - 1) = 0 := by rw [hq0, CReal.mul_zero]
    have hexp : (2 * t - 1) * (2 * t - 1) = 4 * (t * t - t - 1) + 5 := by
      have h1 : (2 * t - 1) * (2 * t - 1) = 4 * (t * t) - 4 * t + 1 := by
        rw [CReal.sub_mul, CReal.mul_sub, CReal.mul_sub, CReal.mul_one, CReal.one_mul, CReal.mul_one]
        have h4t2 : (2 * t) * (2 * t) = 4 * (t * t) := by
          rw [CReal.mul_assoc 2, CReal.mul_left_comm t 2, ← CReal.mul_assoc 2 2,
              ← creal_four_eq_two_mul_two, CReal.mul_assoc]
        have h22 : (2 : CReal) * t + (2 : CReal) * t = 4 * t := by
          rw [← CReal.add_mul]
          have : (2 : CReal) + 2 = 4 := by
            change CReal.ofRat 2 + CReal.ofRat 2 = CReal.ofRat 4
            rw [← CReal.ofRat_add]; exact congrArg CReal.ofRat (by decide)
          rw [this]
        rw [h4t2, CReal.sub_eq_add_neg (4 * (t * t) - 2 * t),
            CReal.sub_eq_add_neg (4 * (t * t)),
            CReal.sub_eq_add_neg (2 * t) 1,
            CReal.neg_add, CReal.neg_neg,
            ← CReal.add_assoc (4 * (t * t) + -(2 * t)),
            CReal.add_assoc (4 * (t * t)) (-(2 * t)) (-(2 * t)),
            ← CReal.neg_add, h22, CReal.sub_eq_add_neg (4 * (t * t))]
      have h2 : 4 * (t * t - t - 1) + 5 = 4 * (t * t) - 4 * t + 1 := by
        rw [CReal.mul_sub, CReal.mul_sub, CReal.mul_one,
            CReal.sub_eq_add_neg (4 * (t * t) - 4 * t) 4,
            CReal.add_assoc (4 * (t * t) - 4 * t) (-4) 5]
        have h45 : -(4 : CReal) + 5 = 1 := by
          change -CReal.ofRat 4 + CReal.ofRat 5 = CReal.ofRat 1
          rw [← CReal.ofRat_neg, ← CReal.ofRat_add]
          exact congrArg CReal.ofRat (by decide)
        rw [h45]
      rw [h1, h2]
    rw [hexp, h4q, CReal.zero_add]
  have ht_ge1 : (1 : CReal) ≤ t := by
    have hanti := cosCReal_antitone_on_0_pi
      (piDiv_nonneg (k := 5) (by decide))
      (piDiv_le_piDiv (m := 3) (n := 5) (by decide) (by decide))
      (piDiv_le_pi (k := 3) (by decide))
    have h02 : (0 : CReal) ≤ 2 := by
      change CReal.ofRat 0 ≤ CReal.ofRat 2; exact CReal.ofRat_le_ofRat.mpr (by decide)
    have hmul := creal_mul_le_mul_of_nonneg h02 (CReal.le_refl 2)
      (cosCReal_piDiv_nonneg (k := 3) (by decide)) hanti
    rwa [two_mul_cosCReal_piDiv_three] at hmul
  have h2t1_nn : (0 : CReal) ≤ 2 * t - 1 := by
    have h02 : (0 : CReal) ≤ 2 := by
      change CReal.ofRat 0 ≤ CReal.ofRat 2; exact CReal.ofRat_le_ofRat.mpr (by decide)
    have h01 : (0 : CReal) ≤ 1 := by
      change CReal.ofRat 0 ≤ CReal.ofRat 1; exact CReal.ofRat_le_ofRat.mpr (by decide)
    have hge2 : (2 : CReal) ≤ 2 * t := by
      have h := creal_mul_le_mul_of_nonneg h02 (CReal.le_refl 2) h01 ht_ge1
      rwa [CReal.mul_one] at h
    have h12 : (1 : CReal) ≤ 2 := by
      change CReal.ofRat 1 ≤ CReal.ofRat 2; exact CReal.ofRat_le_ofRat.mpr (by decide)
    exact creal_sub_nonneg_iff.mpr (CReal.le_trans h12 hge2)
  have h2t1 : 2 * t - 1 = sqrt5CReal :=
    creal_eq_of_sq_eq_of_nonneg h2t1_nn sqrt5CReal_nonneg h2t_sq
  apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 2)
  change 2 * t = 2 * phiCReal
  rw [two_mul_phiCReal, CReal.add_comm 1 sqrt5CReal, ← h2t1, CReal.sub_add_cancel]

theorem cosCReal_piDiv_five :
    cosCReal (piDiv 5) = CReal.ofRat ((1 : RatQ) / 2) * phiCReal := by
  apply creal_eq_of_mul_eq_mul_left (by decide : (0 : RatQ) < 2)
  rw [← CReal.mul_assoc, ← CReal.ofRat_mul]
  change 2 * cosCReal (piDiv 5) = CReal.ofRat (2 * ((1 : RatQ) / 2)) * phiCReal
  have h1 : (2 : RatQ) * ((1 : RatQ) / 2) = 1 := by decide
  rw [h1, two_mul_cosCReal_piDiv_five]
  exact (CReal.one_mul phiCReal).symm

/-- Control 8: `cos(π/5) = φ/2` with `IsRealPiRational (π/5)`. -/
theorem control_cos_pi_div_5 :
    IsRealPiRational (piDiv 5) ∧ cosCReal (piDiv 5) = CReal.ofRat ((1 : RatQ) / 2) * phiCReal :=
  ⟨piDiv_isRealPiRational (by decide), cosCReal_piDiv_five⟩

/-! ## Exact Controls 9–11: `4 cos²(π/10) = 2 + φ`, `4 cos²(π/8) = 2 + √2`, `4 cos²(π/12) = 2 + √3` -/

theorem four_cos_sq_piDiv_ten :
    4 * cosCReal (piDiv 10) * cosCReal (piDiv 10) = 2 + phiCReal := by
  have h := four_cos_sq_piDiv_double (k := 5) (by decide)
  change 4 * cosCReal (piDiv 10) * cosCReal (piDiv 10) = 2 + 2 * cosCReal (piDiv 5) at h
  rwa [two_mul_cosCReal_piDiv_five] at h

/-- Control 9: `4 cos²(π/10) = 2 + φ` with `IsRealPiRational (π/10)`. -/
theorem control_four_cos_sq_pi_div_10 :
    IsRealPiRational (piDiv 10) ∧
      4 * cosCReal (piDiv 10) * cosCReal (piDiv 10) = 2 + phiCReal :=
  ⟨piDiv_isRealPiRational (by decide), four_cos_sq_piDiv_ten⟩

theorem four_cos_sq_piDiv_eight :
    4 * cosCReal (piDiv 8) * cosCReal (piDiv 8) = 2 + sqrt2CReal := by
  have h := four_cos_sq_piDiv_double (k := 4) (by decide)
  change 4 * cosCReal (piDiv 8) * cosCReal (piDiv 8) = 2 + 2 * cosCReal (piDiv 4) at h
  rwa [two_mul_cosCReal_piDiv_four] at h

/-- Control 10: `4 cos²(π/8) = 2 + √2` with `IsRealPiRational (π/8)`. -/
theorem control_four_cos_sq_pi_div_8 :
    IsRealPiRational (piDiv 8) ∧
      4 * cosCReal (piDiv 8) * cosCReal (piDiv 8) = 2 + sqrt2CReal :=
  ⟨piDiv_isRealPiRational (by decide), four_cos_sq_piDiv_eight⟩

theorem four_cos_sq_piDiv_twelve :
    4 * cosCReal (piDiv 12) * cosCReal (piDiv 12) = 2 + sqrt3CReal := by
  have h := four_cos_sq_piDiv_double (k := 6) (by decide)
  change 4 * cosCReal (piDiv 12) * cosCReal (piDiv 12) = 2 + 2 * cosCReal (piDiv 6) at h
  rwa [two_mul_cosCReal_piDiv_six] at h

/-- Control 11: `4 cos²(π/12) = 2 + √3` with `IsRealPiRational (π/12)`. -/
theorem control_four_cos_sq_pi_div_12 :
    IsRealPiRational (piDiv 12) ∧
      4 * cosCReal (piDiv 12) * cosCReal (piDiv 12) = 2 + sqrt3CReal :=
  ⟨piDiv_isRealPiRational (by decide), four_cos_sq_piDiv_twelve⟩

/-- Bundled certificate witnessing all eleven domain-valid R5 rational-angle controls on `CReal`. -/
theorem all_eleven_rational_controls :
    (IsRealPiRational 0 ∧ cosCReal 0 = 1) ∧
    (IsRealPiRational piCReal ∧ cosCReal piCReal = CReal.ofRat (-1)) ∧
    (IsRealPiRational (piDiv 2) ∧ cosCReal (piDiv 2) = 0) ∧
    (IsRealPiRational (piDiv 3) ∧ cosCReal (piDiv 3) = CReal.ofRat ((1 : RatQ) / 2)) ∧
    (IsRealPiRational (2 * piDiv 3) ∧ cosCReal (2 * piDiv 3) = CReal.ofRat (-(1 : RatQ) / 2)) ∧
    (IsRealPiRational (piDiv 4) ∧ cosCReal (piDiv 4) = CReal.ofRat ((1 : RatQ) / 2) * sqrt2CReal) ∧
    (IsRealPiRational (piDiv 6) ∧ cosCReal (piDiv 6) = CReal.ofRat ((1 : RatQ) / 2) * sqrt3CReal) ∧
    (IsRealPiRational (piDiv 5) ∧ cosCReal (piDiv 5) = CReal.ofRat ((1 : RatQ) / 2) * phiCReal) ∧
    (IsRealPiRational (piDiv 10) ∧ 4 * cosCReal (piDiv 10) * cosCReal (piDiv 10) = 2 + phiCReal) ∧
    (IsRealPiRational (piDiv 8) ∧ 4 * cosCReal (piDiv 8) * cosCReal (piDiv 8) = 2 + sqrt2CReal) ∧
    (IsRealPiRational (piDiv 12) ∧ 4 * cosCReal (piDiv 12) * cosCReal (piDiv 12) = 2 + sqrt3CReal) :=
  ⟨control_cos_zero,
   control_cos_pi,
   control_cos_pi_div_2,
   control_cos_pi_div_3,
   control_cos_two_pi_div_3,
   control_cos_pi_div_4,
   control_cos_pi_div_6,
   control_cos_pi_div_5,
   control_four_cos_sq_pi_div_10,
   control_four_cos_sq_pi_div_8,
   control_four_cos_sq_pi_div_12⟩

end TrigCReal
