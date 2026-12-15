/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.

KahlerSchurPTKrein.KahlerSchur
Part A (1): Cleared-denominator Z[i] Hermitian Kahler-Schur SOS,
Fisher-Rao / Berry-curvature uncertainty bound, arbitrary-dimension block
Hermitian Schur congruence & PSD persistence, dark-mode attenuation &
split Kahler bound for the dark-mode decomposition, and an exact
Bloch-octahedron Bargmann-invariant product (no Chern number is formalized).
Pure-Init Lean 4.36.0 ([propext, Quot.sound] only).
-/
module

public import KahlerSchurPTKrein.GaussInt

@[expose] public section

namespace KahlerSchurPTKrein.KahlerSchur

open KahlerSchurPTKrein

/-! ### Elementary helper lemmas on Int (pure Init) -/

theorem int_nonneg_of_pos_mul_nonneg {d x : Int} (hd : 0 < d) (hdx : 0 ≤ d * x) : 0 ≤ x := by
  by_cases hxneg : x < 0
  · have hneg : 0 < d * (-x) := Int.mul_pos hd (by omega)
    rw [Int.mul_neg] at hneg
    omega
  · omega

theorem int_pos_of_pos_mul_pos {d x : Int} (hd : 0 < d) (hdx : 0 < d * x) : 0 < x := by
  by_cases hxpos : 0 < x
  · exact hxpos
  · have hnn : 0 ≤ d * (-x) := Int.mul_nonneg (Int.le_of_lt hd) (by omega)
    rw [Int.mul_neg] at hnn
    omega

theorem finSumG_two (f : Fin 2 → GaussInt) : finSumG f = f 0 + f 1 := by
  simp only [finSumG, GaussInt.zero_add]
  rfl

/-- Double sum of a symmetric zero-diagonal function equals twice the upper-triangular sum. -/
theorem finSumInt_double_sym_zero_diag {d : Nat} (f : Fin d → Fin d → Int)
    (hsym : ∀ p q, f p q = f q p) (hdiag : ∀ p, f p p = 0) :
    finSumInt (fun p => finSumInt (fun q => f p q)) =
      2 * finSumInt (fun p => finSumInt (fun q => if p.val < q.val then f p q else 0)) := by
  have hsplit : ∀ p q : Fin d,
      f p q = (if p.val < q.val then f p q else 0) + (if q.val < p.val then f p q else 0) := by
    intro p q
    by_cases h1 : p.val < q.val
    · have h2 : ¬(q.val < p.val) := by omega
      simp only [h1, h2, ite_true, ite_false, Int.add_zero]
    · by_cases h2 : q.val < p.val
      · simp only [h1, h2, ite_true, ite_false, Int.zero_add]
      · have heq : p = q := Fin.ext (by omega)
        subst heq
        simp only [h1, ite_false, hdiag p]; rfl
  have h1 : finSumInt (fun p => finSumInt (fun q => f p q)) =
      finSumInt (fun p => finSumInt (fun q =>
        (if p.val < q.val then f p q else 0) + (if q.val < p.val then f p q else 0))) :=
    finSumInt_congr _ _ (fun p => finSumInt_congr _ _ (fun q => hsplit p q))
  have h2 : finSumInt (fun p => finSumInt (fun q =>
        (if p.val < q.val then f p q else 0) + (if q.val < p.val then f p q else 0))) =
      finSumInt (fun p => finSumInt (fun q => if p.val < q.val then f p q else 0)) +
      finSumInt (fun p => finSumInt (fun q => if q.val < p.val then f p q else 0)) := by
    rw [← finSumInt_add]
    exact finSumInt_congr _ _ (fun p => finSumInt_add _ _)
  have hswap : finSumInt (fun p => finSumInt (fun q => if q.val < p.val then f p q else 0)) =
      finSumInt (fun p => finSumInt (fun q => if p.val < q.val then f p q else 0)) := by
    rw [finSumInt_comm]
    apply finSumInt_congr; intro q
    apply finSumInt_congr; intro p
    by_cases h : q.val < p.val
    · simp only [h, ite_true, hsym p q]
    · simp only [h, ite_false]
  rw [h1, h2, hswap]; omega

/-! ### Part A.1: Hermitian Kahler Split (Fisher-Rao metric g & Berry curvature Omega) -/

/-- Real symmetric Fisher-Rao metric part g = Re(G). -/
def metricRe {n : Nat} (G : GMat n n) (i j : Fin n) : Int := (G i j).re

/-- Skew-symmetric Berry curvature 2-form Omega = 2 * Im(G). -/
def berryOmega {n : Nat} (G : GMat n n) (i j : Fin n) : Int := 2 * (G i j).im

theorem kahler_split_sym_skew {n : Nat} (G : GMat n n) (hG : IsHermitian G) :
    (∀ i j, metricRe G j i = metricRe G i j) ∧
    (∀ i j, berryOmega G j i = -(berryOmega G i j)) ∧
    (∀ i, berryOmega G i i = 0) := by
  have hentry : ∀ i j, GaussInt.conj (G i j) = G j i := fun i j =>
    congrFun (congrFun hG j) i
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have h := congrArg GaussInt.re (hentry i j)
    exact h.symm
  · intro i j
    have h := congrArg GaussInt.im (hentry i j)
    simp only [GaussInt.conj_im] at h
    unfold berryOmega
    omega
  · intro i
    have h := congrArg GaussInt.im (hentry i i)
    simp only [GaussInt.conj_im] at h
    unfold berryOmega
    omega

/-! ### Part A.2: Exact 2x2 Hermitian PSD Kahler Uncertainty Bound -/

theorem gQuadForm_2x2_expand (G : GMat 2 2) (hG : IsHermitian G) (v : GVec 2) :
    gQuadFormRe G v =
      (G 0 0).re * GaussInt.normSq (v 0) +
      (G 1 1).re * GaussInt.normSq (v 1) +
      2 * (GaussInt.conj (v 0) * G 0 1 * v 1).re := by
  have h00im : (G 0 0).im = 0 := by
    have h := congrArg GaussInt.im (congrFun (congrFun hG 0) 0)
    simp only [gConjTrans, GaussInt.conj_im] at h; omega
  have h11im : (G 1 1).im = 0 := by
    have h := congrArg GaussInt.im (congrFun (congrFun hG 1) 1)
    simp only [gConjTrans, GaussInt.conj_im] at h; omega
  have h10 : G 1 0 = GaussInt.conj (G 0 1) :=
    (congrFun (congrFun hG 1) 0).symm
  unfold gQuadFormRe gQuadForm gInner gMatVecMul
  rw [finSumG_two, finSumG_two, finSumG_two, h10]
  simp only [GaussInt.add_re, GaussInt.add_im, GaussInt.mul_re, GaussInt.mul_im,
    GaussInt.conj_re, GaussInt.conj_im, GaussInt.normSq, h00im, h11im,
    Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg,
    Int.zero_mul, Int.add_zero, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Any 2x2 Hermitian PSD matrix over Z[i] obeys the exact cleared-denominator Kahler
    uncertainty bound 4 * (g_00 * g_11 - g_01^2) >= Omega_01^2. -/
theorem kahler_uncertainty_2x2_psd (G : GMat 2 2) (hPSD : IsHermIntPSD G) :
    berryOmega G 0 1 * berryOmega G 0 1 ≤
      4 * (metricRe G 0 0 * metricRe G 1 1 - metricRe G 0 1 * metricRe G 0 1) := by
  rcases hPSD with ⟨hHerm, hNonneg⟩
  have hg00 : 0 ≤ (G 0 0).re := by
    let e0 : GVec 2 := fun i => if i = 0 then 1 else 0
    have h := hNonneg e0
    rw [gQuadForm_2x2_expand G hHerm e0] at h
    have he0 : e0 0 = 1 := rfl
    have he1 : e0 1 = 0 := rfl
    simp only [he0, he1, GaussInt.normSq, GaussInt.one_re, GaussInt.one_im,
      GaussInt.zero_re, GaussInt.zero_im, GaussInt.mul_zero, GaussInt.zero_re] at h
    omega
  have hg11 : 0 ≤ (G 1 1).re := by
    let e1 : GVec 2 := fun i => if i = 1 then 1 else 0
    have h := hNonneg e1
    rw [gQuadForm_2x2_expand G hHerm e1] at h
    have he0 : e1 0 = 0 := rfl
    have he1 : e1 1 = 1 := rfl
    simp only [he0, he1, GaussInt.normSq, GaussInt.one_re, GaussInt.one_im,
      GaussInt.zero_re, GaussInt.zero_im, GaussInt.conj_zero, GaussInt.zero_mul] at h
    omega
  unfold metricRe berryOmega
  cases Int.lt_or_eq_of_le hg00 with
  | inl hpos =>
    -- Test v = (-G 0 1, ofInt (G 0 0).re): Q_G(v) = g00 * (g00 * g11 - |G 0 1|^2)
    let v : GVec 2 := fun i => if i = 0 then -(G 0 1) else GaussInt.ofInt (G 0 0).re
    have hq := hNonneg v
    rw [gQuadForm_2x2_expand G hHerm v] at hq
    have hv0 : v 0 = -(G 0 1) := rfl
    have hv1 : v 1 = GaussInt.ofInt (G 0 0).re := rfl
    have hval : (G 0 0).re * GaussInt.normSq (v 0) +
        (G 1 1).re * GaussInt.normSq (v 1) +
        2 * (GaussInt.conj (v 0) * G 0 1 * v 1).re =
        (G 0 0).re * ((G 0 0).re * (G 1 1).re - GaussInt.normSq (G 0 1)) := by
      rw [hv0, hv1]
      simp only [GaussInt.normSq, GaussInt.neg_re, GaussInt.neg_im, GaussInt.ofInt,
        GaussInt.mul_re, GaussInt.mul_im, GaussInt.conj_re, GaussInt.conj_im,
        Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
        Int.neg_add, Int.neg_neg, Int.zero_mul, Int.mul_zero, Int.add_zero,
        Int.mul_comm, Int.mul_assoc]
      omega
    rw [hval] at hq
    have hdet := int_nonneg_of_pos_mul_nonneg hpos hq
    unfold GaussInt.normSq at hdet
    have h4 : 2 * (G 0 1).im * (2 * (G 0 1).im) = 4 * ((G 0 1).im * (G 0 1).im) := by
      simp only [Int.mul_comm, Int.mul_left_comm]
      omega
    rw [h4]; omega
  | inr hzero =>
    have hg00z : (G 0 0).re = 0 := hzero.symm
    -- Test v = (-(k) * G 0 1, 1) with k = g11 + 1 forces |G 0 1|^2 = 0
    let k : Int := (G 1 1).re + 1
    let v : GVec 2 := fun i => if i = 0 then GaussInt.smulInt (-k) (G 0 1) else 1
    have hq := hNonneg v
    rw [gQuadForm_2x2_expand G hHerm v] at hq
    have hv0 : v 0 = GaussInt.smulInt (-k) (G 0 1) := rfl
    have hv1 : v 1 = 1 := rfl
    have hval : (G 0 0).re * GaussInt.normSq (v 0) +
        (G 1 1).re * GaussInt.normSq (v 1) +
        2 * (GaussInt.conj (v 0) * G 0 1 * v 1).re =
        (G 1 1).re - 2 * (k * GaussInt.normSq (G 0 1)) := by
      rw [hg00z, hv0, hv1]
      simp only [GaussInt.normSq, GaussInt.smulInt_re, GaussInt.smulInt_im,
        GaussInt.one_re, GaussInt.one_im, GaussInt.mul_re, GaussInt.mul_im,
        GaussInt.conj_re, GaussInt.conj_im, Int.sub_eq_add_neg, Int.mul_add,
        Int.mul_neg, Int.neg_add, Int.neg_neg, Int.zero_mul, Int.mul_zero,
        Int.add_zero, Int.zero_add, Int.one_mul, Int.mul_one, Int.mul_comm, Int.mul_left_comm]
    rw [hval] at hq
    have hns_nn : 0 ≤ GaussInt.normSq (G 0 1) := GaussInt.normSq_nonneg (G 0 1)
    have hns0 : GaussInt.normSq (G 0 1) = 0 := by
      cases Int.lt_or_eq_of_le hns_nn with
      | inl hnspos =>
        have hmul : k ≤ k * GaussInt.normSq (G 0 1) := by
          have h2 : 0 ≤ k * (GaussInt.normSq (G 0 1) - 1) :=
            Int.mul_nonneg (by omega) (by omega)
          rw [Int.mul_sub, Int.mul_one] at h2
          omega
        omega
      | inr hnsz => exact hnsz.symm
    have hG01 : G 0 1 = 0 := (GaussInt.normSq_eq_zero_iff (G 0 1)).mp hns0
    rw [hg00z, hG01]
    simp only [GaussInt.zero_re, GaussInt.zero_im]
    omega

/-! ### Part A.3: Universal d-dim Cleared-Denominator Kahler-Schur Lagrange SOS Identity -/

def gaussNormSqVec {d : Nat} (w : GVec d) : Int :=
  finSumInt (fun p => GaussInt.normSq (w p))

def gaussReInner {d : Nat} (u v : GVec d) : Int :=
  (gInner u v).re

def gaussImInner {d : Nat} (u v : GVec d) : Int :=
  (gInner u v).im

/-- Sum over strictly ordered pairs p < q of squared 2x2 Plucker minors |u_p v_q - u_q v_p|^2. -/
def sumPairsNormSqDet2 {d : Nat} (u v : GVec d) : Int :=
  finSumInt (fun p => finSumInt (fun q =>
    if p.val < q.val then GaussInt.normSq (u p * v q - u q * v p) else 0))

theorem plucker_term_expand (up uq vp vq : GaussInt) :
    GaussInt.normSq (up * vq - uq * vp) =
      GaussInt.normSq up * GaussInt.normSq vq +
      GaussInt.normSq uq * GaussInt.normSq vp -
      2 * ((GaussInt.conj up * vp) * GaussInt.conj (GaussInt.conj uq * vq)).re := by
  simp only [GaussInt.normSq, GaussInt.sub_re, GaussInt.sub_im, GaussInt.mul_re, GaussInt.mul_im,
    GaussInt.conj_re, GaussInt.conj_im, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg, Int.mul_comm, Int.mul_left_comm]
  omega

/-- Universal all-d Hermitian Lagrange / Cauchy-Binet SOS identity over Z[i]. -/
theorem kahler_schur_lagrange_sos_universal (d : Nat) (w_mu w_nu : GVec d) :
    4 * (gaussNormSqVec w_mu * gaussNormSqVec w_nu -
         gaussReInner w_mu w_nu * gaussReInner w_mu w_nu -
         gaussImInner w_mu w_nu * gaussImInner w_mu w_nu) =
      4 * sumPairsNormSqDet2 w_mu w_nu ∧
    0 ≤ gaussNormSqVec w_mu * gaussNormSqVec w_nu -
        gaussReInner w_mu w_nu * gaussReInner w_mu w_nu -
        gaussImInner w_mu w_nu * gaussImInner w_mu w_nu := by
  let f : Fin d → Fin d → Int := fun p q =>
    GaussInt.normSq (w_mu p * w_nu q - w_mu q * w_nu p)
  have hsym : ∀ p q, f p q = f q p := by
    intro p q
    show GaussInt.normSq (w_mu p * w_nu q - w_mu q * w_nu p) =
         GaussInt.normSq (w_mu q * w_nu p - w_mu p * w_nu q)
    have hneg : w_mu p * w_nu q - w_mu q * w_nu p =
        -(w_mu q * w_nu p - w_mu p * w_nu q) := by
      apply GaussInt.ext <;>
        simp only [GaussInt.sub_re, GaussInt.sub_im, GaussInt.neg_re, GaussInt.neg_im] <;> omega
    rw [hneg, GaussInt.normSq_neg]
  have hdiag : ∀ p, f p p = 0 := by
    intro p
    show GaussInt.normSq (w_mu p * w_nu p - w_mu p * w_nu p) = 0
    rw [GaussInt.sub_self]; rfl
  have hdouble := finSumInt_double_sym_zero_diag f hsym hdiag
  -- Compute double sum directly via plucker_term_expand
  have hprod1 : finSumInt (fun p => finSumInt (fun q =>
      GaussInt.normSq (w_mu p) * GaussInt.normSq (w_nu q))) =
      gaussNormSqVec w_mu * gaussNormSqVec w_nu := by
    unfold gaussNormSqVec
    exact Eq.trans
      (finSumInt_congr _ _ (fun p => finSumInt_mul_left _ _))
      (finSumInt_mul_right _ _)
  have hprod2 : finSumInt (fun p => finSumInt (fun q =>
      GaussInt.normSq (w_mu q) * GaussInt.normSq (w_nu p))) =
      gaussNormSqVec w_mu * gaussNormSqVec w_nu := by
    rw [finSumInt_comm]
    exact hprod1
  have hinner_sq : finSumInt (fun p => finSumInt (fun q =>
      ((GaussInt.conj (w_mu p) * w_nu p) *
       GaussInt.conj (GaussInt.conj (w_mu q) * w_nu q)).re)) =
      GaussInt.normSq (gInner w_mu w_nu) := by
    have hre : (gInner w_mu w_nu * GaussInt.conj (gInner w_mu w_nu)).re =
        GaussInt.normSq (gInner w_mu w_nu) := by
      rw [GaussInt.mul_conj_self]; rfl
    rw [← hre]
    unfold gInner
    rw [finSumG_conj]
    have hmul : finSumG (fun p => GaussInt.conj (w_mu p) * w_nu p) *
        finSumG (fun q => GaussInt.conj (GaussInt.conj (w_mu q) * w_nu q)) =
        finSumG (fun p => finSumG (fun q =>
          (GaussInt.conj (w_mu p) * w_nu p) *
          GaussInt.conj (GaussInt.conj (w_mu q) * w_nu q))) := by
      rw [← finSumG_mul_right]
      apply finSumG_congr; intro p
      rw [← finSumG_mul_left]
    rw [hmul, finSumG_re]
    apply finSumInt_congr; intro p
    exact (finSumG_re _).symm
  have hsum_eval : finSumInt (fun p => finSumInt (fun q => f p q)) =
      2 * (gaussNormSqVec w_mu * gaussNormSqVec w_nu - GaussInt.normSq (gInner w_mu w_nu)) := by
    have hs1 : finSumInt (fun p => finSumInt (fun q => f p q)) =
        finSumInt (fun p => finSumInt (fun q =>
          GaussInt.normSq (w_mu p) * GaussInt.normSq (w_nu q) +
          GaussInt.normSq (w_mu q) * GaussInt.normSq (w_nu p) -
          2 * ((GaussInt.conj (w_mu p) * w_nu p) *
               GaussInt.conj (GaussInt.conj (w_mu q) * w_nu q)).re)) :=
      finSumInt_congr _ _ (fun p => finSumInt_congr _ _ (fun q =>
        plucker_term_expand (w_mu p) (w_mu q) (w_nu p) (w_nu q)))
    have hs2 : finSumInt (fun p => finSumInt (fun q =>
          GaussInt.normSq (w_mu p) * GaussInt.normSq (w_nu q) +
          GaussInt.normSq (w_mu q) * GaussInt.normSq (w_nu p) -
          2 * ((GaussInt.conj (w_mu p) * w_nu p) *
               GaussInt.conj (GaussInt.conj (w_mu q) * w_nu q)).re)) =
        finSumInt (fun p => finSumInt (fun q => GaussInt.normSq (w_mu p) * GaussInt.normSq (w_nu q))) +
        finSumInt (fun p => finSumInt (fun q => GaussInt.normSq (w_mu q) * GaussInt.normSq (w_nu p))) -
        finSumInt (fun p => finSumInt (fun q => 2 * ((GaussInt.conj (w_mu p) * w_nu p) *
          GaussInt.conj (GaussInt.conj (w_mu q) * w_nu q)).re)) := by
      rw [← finSumInt_add, ← finSumInt_sub]
      exact finSumInt_congr _ _ (fun p => by rw [finSumInt_sub, finSumInt_add])
    have h2 : finSumInt (fun p => finSumInt (fun q =>
        2 * ((GaussInt.conj (w_mu p) * w_nu p) *
          GaussInt.conj (GaussInt.conj (w_mu q) * w_nu q)).re)) =
        2 * GaussInt.normSq (gInner w_mu w_nu) :=
      Eq.trans
        (finSumInt_congr _ _ (fun p => finSumInt_mul_left _ _))
        (by rw [finSumInt_mul_left, hinner_sq])
    rw [hs1, hs2, hprod1, hprod2, h2]; omega
  have h2eq : 2 * (gaussNormSqVec w_mu * gaussNormSqVec w_nu - GaussInt.normSq (gInner w_mu w_nu)) =
      2 * sumPairsNormSqDet2 w_mu w_nu :=
    hsum_eval.symm.trans hdouble
  have hmain : gaussNormSqVec w_mu * gaussNormSqVec w_nu -
      GaussInt.normSq (gInner w_mu w_nu) = sumPairsNormSqDet2 w_mu w_nu := by
    omega
  have hnn : 0 ≤ sumPairsNormSqDet2 w_mu w_nu := by
    unfold sumPairsNormSqDet2
    apply finSumInt_nonneg; intro p
    apply finSumInt_nonneg; intro q
    split
    · exact GaussInt.normSq_nonneg _
    · exact Int.le_refl 0
  have hns_def : GaussInt.normSq (gInner w_mu w_nu) =
      gaussReInner w_mu w_nu * gaussReInner w_mu w_nu +
      gaussImInner w_mu w_nu * gaussImInner w_mu w_nu := rfl
  rw [hns_def] at hmain
  constructor
  · omega
  · omega

/-- Ideal Kahler / flat-band saturation holds iff all 2x2 Plucker minors vanish. -/
theorem kahler_saturation_iff_plucker_zero (d : Nat) (w_mu w_nu : GVec d) :
    (gaussNormSqVec w_mu * gaussNormSqVec w_nu -
     gaussReInner w_mu w_nu * gaussReInner w_mu w_nu -
     gaussImInner w_mu w_nu * gaussImInner w_mu w_nu = 0) ↔
    (∀ p q : Fin d, p.val < q.val → w_mu p * w_nu q = w_mu q * w_nu p) := by
  have h := (kahler_schur_lagrange_sos_universal d w_mu w_nu).1
  have heq : gaussNormSqVec w_mu * gaussNormSqVec w_nu -
      gaussReInner w_mu w_nu * gaussReInner w_mu w_nu -
      gaussImInner w_mu w_nu * gaussImInner w_mu w_nu =
      sumPairsNormSqDet2 w_mu w_nu := by omega
  rw [heq]
  unfold sumPairsNormSqDet2
  have hrow_nn : ∀ p : Fin d, 0 ≤ finSumInt (fun q : Fin d =>
      if p.val < q.val then GaussInt.normSq (w_mu p * w_nu q - w_mu q * w_nu p) else 0) := by
    intro p; apply finSumInt_nonneg; intro q
    split
    · exact GaussInt.normSq_nonneg _
    · exact Int.le_refl 0
  rw [finSumInt_eq_zero_iff_of_nonneg _ hrow_nn]
  constructor
  · intro hall p q hpq
    have hp := hall p
    have hcol_nn : ∀ q' : Fin d, 0 ≤ (if p.val < q'.val then
        GaussInt.normSq (w_mu p * w_nu q' - w_mu q' * w_nu p) else 0) := by
      intro q'; split
      · exact GaussInt.normSq_nonneg _
      · exact Int.le_refl 0
    have hq := (finSumInt_eq_zero_iff_of_nonneg _ hcol_nn).mp hp q
    simp only [hpq, ite_true] at hq
    have hsub0 := (GaussInt.normSq_eq_zero_iff _).mp hq
    have hre : (w_mu p * w_nu q).re - (w_mu q * w_nu p).re = 0 := congrArg GaussInt.re hsub0
    have him : (w_mu p * w_nu q).im - (w_mu q * w_nu p).im = 0 := congrArg GaussInt.im hsub0
    exact GaussInt.ext (by omega) (by omega)
  · intro hplucker p
    have hcol_nn : ∀ q' : Fin d, 0 ≤ (if p.val < q'.val then
        GaussInt.normSq (w_mu p * w_nu q' - w_mu q' * w_nu p) else 0) := by
      intro q'; split
      · exact GaussInt.normSq_nonneg _
      · exact Int.le_refl 0
    apply (finSumInt_eq_zero_iff_of_nonneg _ hcol_nn).mpr
    intro q
    split
    · next hpq =>
      rw [hplucker p q hpq, GaussInt.sub_self]; rfl
    · rfl

/-! ### Part A.4: Arbitrary-Dimension Block Hermitian Schur Congruence & Dark-Mode Attenuation -/

/-- Block Hermitian matrix G = [[A, B], [B*, D]] of dimension (m + k) x (m + k). -/
structure BlockHermMat (m k : Nat) where
  A : GMat m m
  B : GMat m k
  D : GMat k k

/-- Block quadratic form Q_G(x, y) = x* A x + x* B y + y* B* x + y* D y. -/
def blockQuadForm {m k : Nat} (G : BlockHermMat m k) (x : GVec m) (y : GVec k) : GaussInt :=
  gQuadForm G.A x + gInner x (gMatVecMul G.B y) +
  gInner y (gMatVecMul (gConjTrans G.B) x) + gQuadForm G.D y

def blockQuadFormRe {m k : Nat} (G : BlockHermMat m k) (x : GVec m) (y : GVec k) : Int :=
  (blockQuadForm G x y).re

def IsBlockHermitian {m k : Nat} (G : BlockHermMat m k) : Prop :=
  IsHermitian G.A ∧ IsHermitian G.D

/-- Block Hermitian and PSD on integer test vectors `(x, y) ∈ ℤ[i]ᵐ × ℤ[i]ᵏ`. -/
def IsBlockHermIntPSD {m k : Nat} (G : BlockHermMat m k) : Prop :=
  IsBlockHermitian G ∧ ∀ (x : GVec m) (y : GVec k), 0 ≤ blockQuadFormRe G x y

/-- Cleared-denominator Schur complement S_d = d * A - B * D_adj * B*. -/
def clearedSchurComp {m k : Nat} (G : BlockHermMat m k) (d : Int) (Dadj : GMat k k) : GMat m m :=
  gMatSub (gMatSmulInt d G.A) (gMatMul G.B (gMatMul Dadj (gConjTrans G.B)))

/-- Dark-mode Hermitian correction L_dark = B * D_adj * B*. -/
def darkModeCorrection {m k : Nat} (B : GMat m k) (Dadj : GMat k k) : GMat m m :=
  gMatMul B (gMatMul Dadj (gConjTrans B))

theorem clearedSchurComp_hermitian {m k : Nat} (G : BlockHermMat m k) (d : Int) (Dadj : GMat k k)
    (hG : IsBlockHermitian G) (hDadj : IsHermitian Dadj) :
    IsHermitian (clearedSchurComp G d Dadj) := by
  unfold IsHermitian clearedSchurComp
  rw [gConjTrans_sub, gConjTrans_smulInt, hG.1, gConjTrans_mul, gConjTrans_mul,
    gConjTrans_conjTrans, hDadj, gMatMul_assoc]

theorem darkModeCorrection_hermitian {m k : Nat} (B : GMat m k) (Dadj : GMat k k)
    (hDadj : IsHermitian Dadj) :
    IsHermitian (darkModeCorrection B Dadj) := by
  unfold IsHermitian darkModeCorrection
  rw [gConjTrans_mul, gConjTrans_mul, gConjTrans_conjTrans, hDadj, gMatMul_assoc]

/-- Exact universal Hermitian Schur Congruence Identity over Z[i] for arbitrary m, k:
    d^2 * Q_G(x, y) = d * Q_{S_d}(x) + Q_D(d*y + D_adj * B* * x). -/
theorem herm_schur_congruence_cleared {m k : Nat} (G : BlockHermMat m k)
    (d : Int) (Dadj : GMat k k)
    (hDadj : IsHermitian Dadj)
    (hInvR : gMatMul G.D Dadj = gMatSmulInt d (gMatId k))
    (hInvL : gMatMul Dadj G.D = gMatSmulInt d (gMatId k))
    (x : GVec m) (y : GVec k) :
    GaussInt.smulInt (d * d) (blockQuadForm G x y) =
      GaussInt.smulInt d (gQuadForm (clearedSchurComp G d Dadj) x) +
      gQuadForm G.D (gVecAdd (gVecSmulInt d y) (gMatVecMul Dadj (gMatVecMul (gConjTrans G.B) x))) := by
  let u : GVec k := gMatVecMul Dadj (gMatVecMul (gConjTrans G.B) x)
  have hDu : gMatVecMul G.D u = gVecSmulInt d (gMatVecMul (gConjTrans G.B) x) := by
    show gMatVecMul G.D (gMatVecMul Dadj (gMatVecMul (gConjTrans G.B) x)) = _
    rw [← gMatVecMul_mul, hInvR, gMatVecMul_matSmulInt, gMatVecMul_id]
  have h1 : gQuadForm G.D (gVecAdd (gVecSmulInt d y) u) =
      GaussInt.smulInt (d * d) (gQuadForm G.D y) +
      GaussInt.smulInt (d * d) (gInner y (gMatVecMul (gConjTrans G.B) x)) +
      GaussInt.smulInt (d * d) (gInner x (gMatVecMul G.B y)) +
      GaussInt.smulInt d (gQuadForm (darkModeCorrection G.B Dadj) x) := by
    unfold gQuadForm
    rw [gMatVecMul_add, gInner_add_left, gInner_add_right, gInner_add_right]
    -- Term (1,1): <d*y, D (d*y)> = d^2 * Q_D(y)
    have t11 : gInner (gVecSmulInt d y) (gMatVecMul G.D (gVecSmulInt d y)) =
        GaussInt.smulInt (d * d) (gInner y (gMatVecMul G.D y)) := by
      rw [gMatVecMul_smulInt, gInner_smulInt_left, gInner_smulInt_right, GaussInt.smulInt_smulInt]
    -- Term (1,2): <d*y, D u> = d^2 * <y, B* x>
    have t12 : gInner (gVecSmulInt d y) (gMatVecMul G.D u) =
        GaussInt.smulInt (d * d) (gInner y (gMatVecMul (gConjTrans G.B) x)) := by
      rw [hDu, gInner_smulInt_left, gInner_smulInt_right, GaussInt.smulInt_smulInt]
    -- Term (2,1): <u, D (d*y)> = d^2 * <x, B y>
    have t21 : gInner u (gMatVecMul G.D (gVecSmulInt d y)) =
        GaussInt.smulInt (d * d) (gInner x (gMatVecMul G.B y)) := by
      rw [gMatVecMul_smulInt, gInner_smulInt_right]
      show GaussInt.smulInt d (gInner (gMatVecMul Dadj (gMatVecMul (gConjTrans G.B) x)) (gMatVecMul G.D y)) = _
      rw [gInner_matVecMul_left, hDadj, ← gMatVecMul_mul, hInvL, gMatVecMul_matSmulInt,
        gMatVecMul_id, gInner_smulInt_right, GaussInt.smulInt_smulInt,
        gInner_matVecMul_left, gConjTrans_conjTrans]
    -- Term (2,2): <u, D u> = d * Q_{B D_adj B*}(x)
    have t22 : gInner u (gMatVecMul G.D u) =
        GaussInt.smulInt d (gInner x (gMatVecMul (darkModeCorrection G.B Dadj) x)) := by
      rw [hDu, gInner_smulInt_right]
      show GaussInt.smulInt d (gInner (gMatVecMul Dadj (gMatVecMul (gConjTrans G.B) x))
          (gMatVecMul (gConjTrans G.B) x)) = _
      rw [gInner_matVecMul_left, hDadj, gInner_matVecMul_left, gConjTrans_conjTrans,
        ← gMatVecMul_mul, ← gMatVecMul_mul, gMatMul_assoc]
      rfl
    rw [t11, t12, t21, t22]
    apply GaussInt.ext <;> simp only [GaussInt.add_re, GaussInt.add_im] <;> omega
  have hS : gQuadForm (clearedSchurComp G d Dadj) x =
      GaussInt.smulInt d (gQuadForm G.A x) - gQuadForm (darkModeCorrection G.B Dadj) x := by
    unfold gQuadForm clearedSchurComp darkModeCorrection
    rw [gMatVecMul_matSub, gInner_sub_right, gMatVecMul_matSmulInt, gInner_smulInt_right]
  rw [h1, hS]
  unfold blockQuadForm
  rw [GaussInt.smulInt_sub, GaussInt.smulInt_smulInt, GaussInt.smulInt_add,
    GaussInt.smulInt_add, GaussInt.smulInt_add]
  apply GaussInt.ext <;>
    simp only [GaussInt.add_re, GaussInt.add_im, GaussInt.sub_re, GaussInt.sub_im] <;> omega

/-- Exact specialization y = -D_adj B* x on x_scaled = d*x: Q_G(d*x, -D_adj B* x) = d * Q_{S_d}(x). -/
theorem herm_schur_diag_eval {m k : Nat} (G : BlockHermMat m k)
    (d : Int) (Dadj : GMat k k)
    (hDadj : IsHermitian Dadj)
    (hInvR : gMatMul G.D Dadj = gMatSmulInt d (gMatId k))
    (x : GVec m) :
    blockQuadForm G (gVecSmulInt d x) (gVecNeg (gMatVecMul Dadj (gMatVecMul (gConjTrans G.B) x))) =
      GaussInt.smulInt d (gQuadForm (clearedSchurComp G d Dadj) x) := by
  let u : GVec k := gMatVecMul Dadj (gMatVecMul (gConjTrans G.B) x)
  have hDu : gMatVecMul G.D u = gVecSmulInt d (gMatVecMul (gConjTrans G.B) x) := by
    show gMatVecMul G.D (gMatVecMul Dadj (gMatVecMul (gConjTrans G.B) x)) = _
    rw [← gMatVecMul_mul, hInvR, gMatVecMul_matSmulInt, gMatVecMul_id]
  have h1 : gQuadForm G.A (gVecSmulInt d x) = GaussInt.smulInt (d * d) (gQuadForm G.A x) := by
    unfold gQuadForm
    rw [gMatVecMul_smulInt, gInner_smulInt_left, gInner_smulInt_right, GaussInt.smulInt_smulInt]
  have h2 : gInner (gVecSmulInt d x) (gMatVecMul G.B (gVecNeg u)) =
      -(GaussInt.smulInt d (gQuadForm (darkModeCorrection G.B Dadj) x)) := by
    rw [gMatVecMul_neg, gInner_neg_right, gInner_smulInt_left]
    unfold gQuadForm darkModeCorrection
    rw [gMatVecMul_mul, gMatVecMul_mul]
  have h3 : gInner (gVecNeg u) (gMatVecMul (gConjTrans G.B) (gVecSmulInt d x)) =
      -(GaussInt.smulInt d (gQuadForm (darkModeCorrection G.B Dadj) x)) := by
    rw [gMatVecMul_smulInt, gInner_neg_left, gInner_smulInt_right]
    show -(GaussInt.smulInt d (gInner (gMatVecMul Dadj (gMatVecMul (gConjTrans G.B) x))
      (gMatVecMul (gConjTrans G.B) x))) = _
    rw [gInner_matVecMul_left, hDadj, gInner_matVecMul_left, gConjTrans_conjTrans]
    unfold gQuadForm darkModeCorrection
    rw [gMatVecMul_mul, gMatVecMul_mul]
  have h4 : gQuadForm G.D (gVecNeg u) =
      GaussInt.smulInt d (gQuadForm (darkModeCorrection G.B Dadj) x) := by
    unfold gQuadForm
    rw [gMatVecMul_neg, gInner_neg_left, gInner_neg_right, GaussInt.neg_neg, hDu, gInner_smulInt_right]
    show GaussInt.smulInt d (gInner (gMatVecMul Dadj (gMatVecMul (gConjTrans G.B) x))
      (gMatVecMul (gConjTrans G.B) x)) = _
    rw [gInner_matVecMul_left, hDadj, gInner_matVecMul_left, gConjTrans_conjTrans]
    unfold darkModeCorrection
    rw [gMatVecMul_mul, gMatVecMul_mul]
  have hS : gQuadForm (clearedSchurComp G d Dadj) x =
      GaussInt.smulInt d (gQuadForm G.A x) - gQuadForm (darkModeCorrection G.B Dadj) x := by
    unfold gQuadForm clearedSchurComp darkModeCorrection
    rw [gMatVecMul_matSub, gInner_sub_right, gMatVecMul_matSmulInt, gInner_smulInt_right]
  unfold blockQuadForm
  rw [h1, h2, h3, h4, hS, GaussInt.smulInt_sub, GaussInt.smulInt_smulInt]
  apply GaussInt.ext <;>
    simp only [GaussInt.add_re, GaussInt.add_im, GaussInt.sub_re, GaussInt.sub_im,
      GaussInt.neg_re, GaussInt.neg_im] <;> omega

/-- Universal PSD Persistence Theorem for arbitrary-dimension Hermitian block matrices:
    when D is PSD with D*D_adj = D_adj*D = d*I (d > 0), G is PSD iff S_d is PSD. -/
theorem herm_schur_psd_iff {m k : Nat} (G : BlockHermMat m k)
    (d : Int) (hd : 0 < d) (Dadj : GMat k k)
    (hG : IsBlockHermitian G) (hDadj : IsHermitian Dadj)
    (hDpsd : IsHermIntPSD G.D)
    (hInvR : gMatMul G.D Dadj = gMatSmulInt d (gMatId k))
    (hInvL : gMatMul Dadj G.D = gMatSmulInt d (gMatId k)) :
    IsBlockHermIntPSD G ↔ IsHermIntPSD (clearedSchurComp G d Dadj) := by
  constructor
  · intro hBlockPSD
    refine ⟨clearedSchurComp_hermitian G d Dadj hG hDadj, ?_⟩
    intro x
    have hq := hBlockPSD.2 (gVecSmulInt d x)
      (gVecNeg (gMatVecMul Dadj (gMatVecMul (gConjTrans G.B) x)))
    unfold blockQuadFormRe at hq
    rw [herm_schur_diag_eval G d Dadj hDadj hInvR x] at hq
    simp only [GaussInt.smulInt_re] at hq
    exact int_nonneg_of_pos_mul_nonneg hd hq
  · intro hSpsd
    refine ⟨hG, ?_⟩
    intro x y
    have hcong := congrArg GaussInt.re
      (herm_schur_congruence_cleared G d Dadj hDadj hInvR hInvL x y)
    simp only [GaussInt.smulInt_re, GaussInt.add_re] at hcong
    have h1 : 0 ≤ d * gQuadFormRe (clearedSchurComp G d Dadj) x :=
      Int.mul_nonneg (Int.le_of_lt hd) (hSpsd.2 x)
    have h2 : 0 ≤ gQuadFormRe G.D
        (gVecAdd (gVecSmulInt d y) (gMatVecMul Dadj (gMatVecMul (gConjTrans G.B) x))) :=
      hDpsd.2 _
    have hdd : 0 < d * d := Int.mul_pos hd hd
    have hsum : 0 ≤ (d * d) * blockQuadFormRe G x y := by
      unfold blockQuadFormRe
      rw [hcong]
      exact Int.add_nonneg h1 h2
    exact int_nonneg_of_pos_mul_nonneg hdd hsum

/-- Dark-Mode Attenuation Theorem: when D is PSD with D_adj*D = d*I (d > 0),
    the hidden-mode correction L_dark = B * D_adj * B* is Hermitian PSD, and
    d * A = S_d + L_dark splits cleanly into Fisher-Rao attenuation + Berry curvature shift. -/
theorem dark_mode_correction_psd {m k : Nat} (G : BlockHermMat m k)
    (d : Int) (hd : 0 < d) (Dadj : GMat k k)
    (hDadj : IsHermitian Dadj) (hDpsd : IsHermIntPSD G.D)
    (hInvR : gMatMul G.D Dadj = gMatSmulInt d (gMatId k)) :
    IsHermIntPSD (darkModeCorrection G.B Dadj) ∧
    (∀ i j, d * metricRe G.A i j =
      metricRe (clearedSchurComp G d Dadj) i j + metricRe (darkModeCorrection G.B Dadj) i j) ∧
    (∀ i j, d * berryOmega G.A i j =
      berryOmega (clearedSchurComp G d Dadj) i j + berryOmega (darkModeCorrection G.B Dadj) i j) := by
  refine ⟨⟨darkModeCorrection_hermitian G.B Dadj hDadj, ?_⟩, ?_, ?_⟩
  · intro x
    let w : GVec k := gMatVecMul (gConjTrans G.B) x
    have hstep : GaussInt.smulInt d (gQuadForm (darkModeCorrection G.B Dadj) x) =
        gQuadForm G.D (gMatVecMul Dadj w) := by
      symm
      unfold gQuadForm darkModeCorrection
      rw [← gMatVecMul_mul G.D Dadj w, hInvR, gMatVecMul_matSmulInt, gMatVecMul_id,
        gInner_smulInt_right, gInner_matVecMul_left, hDadj, gInner_matVecMul_left,
        gConjTrans_conjTrans, gMatVecMul_mul, gMatVecMul_mul]
    have hre := congrArg GaussInt.re hstep
    simp only [GaussInt.smulInt_re] at hre
    have hnn : 0 ≤ d * gQuadFormRe (darkModeCorrection G.B Dadj) x := by
      unfold gQuadFormRe
      rw [hre]
      exact hDpsd.2 (gMatVecMul Dadj w)
    exact int_nonneg_of_pos_mul_nonneg hd hnn
  · intro i j
    unfold metricRe clearedSchurComp darkModeCorrection gMatSub gMatSmulInt
    simp only [GaussInt.sub_re, GaussInt.smulInt_re]
    omega
  · intro i j
    unfold berryOmega clearedSchurComp darkModeCorrection gMatSub gMatSmulInt
    simp only [GaussInt.sub_im, GaussInt.smulInt_im]
    rw [Int.mul_left_comm d 2]
    omega

/-- Exact 2x2 real PSD determinant superadditivity: det(P + Q) >= det(P) + det(Q). -/
theorem det2_superadditive_of_psd (p1 p12 p2 q1 q12 q2 : Int)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hdp : 0 ≤ p1 * p2 - p12 * p12)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hdq : 0 ≤ q1 * q2 - q12 * q12) :
    (p1 * p2 - p12 * p12) + (q1 * q2 - q12 * q12) ≤
      (p1 + q1) * (p2 + q2) - (p12 + q12) * (p12 + q12) := by
  -- Equivalent to 0 <= p1*q2 + p2*q1 - 2*(p12*q12)
  suffices h : 0 ≤ p1 * q2 + p2 * q1 - 2 * (p12 * q12) by
    have hexp : (p1 + q1) * (p2 + q2) - (p12 + q12) * (p12 + q12) -
        ((p1 * p2 - p12 * p12) + (q1 * q2 - q12 * q12)) =
        p1 * q2 + p2 * q1 - 2 * (p12 * q12) := by
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.neg_add, Int.neg_neg, Int.mul_comm]
      omega
    omega
  cases Int.lt_or_eq_of_le hp1 with
  | inr hp1z =>
    have hp10 : p1 = 0 := hp1z.symm
    rw [hp10] at hdp
    have hsq : 0 ≤ p12 * p12 := GaussInt.int_sq_nonneg p12
    have hp12sq : p12 * p12 = 0 := by omega
    have hp120 : p12 = 0 := by
      cases Int.mul_eq_zero.mp hp12sq with | inl h => exact h | inr h => exact h
    rw [hp10, hp120]
    have hnn := Int.mul_nonneg hp2 hq1
    omega
  | inl hp1pos =>
    cases Int.lt_or_eq_of_le hq1 with
    | inr hq1z =>
      have hq10 : q1 = 0 := hq1z.symm
      rw [hq10] at hdq
      have hsq : 0 ≤ q12 * q12 := GaussInt.int_sq_nonneg q12
      have hq12sq : q12 * q12 = 0 := by omega
      have hq120 : q12 = 0 := by
        cases Int.mul_eq_zero.mp hq12sq with | inl h => exact h | inr h => exact h
      rw [hq10, hq120]
      have hnn := Int.mul_nonneg (Int.le_of_lt hp1pos) hq2
      omega
    | inl hq1pos =>
      -- Exact SOS identity: p1*q1*(p1*q2 + p2*q1 - 2*(p12*q12))
      --   = p1^2*det(Q) + q1^2*det(P) + (p1*q12 - q1*p12)^2 >= 0
      have hsos : (p1 * q1) * (p1 * q2 + p2 * q1 - 2 * (p12 * q12)) =
          (p1 * p1) * (q1 * q2 - q12 * q12) +
          (q1 * q1) * (p1 * p2 - p12 * p12) +
          (p1 * q12 - q1 * p12) * (p1 * q12 - q1 * p12) := by
        have h2 : 2 * (p12 * q12) = p12 * q12 + p12 * q12 := by omega
        rw [h2]
        simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add, Int.neg_neg,
          Int.mul_comm, Int.mul_left_comm]
        omega
      have hpos : 0 < p1 * q1 := Int.mul_pos hp1pos hq1pos
      have hrhs : 0 ≤ (p1 * p1) * (q1 * q2 - q12 * q12) +
          (q1 * q1) * (p1 * p2 - p12 * p12) +
          (p1 * q12 - q1 * p12) * (p1 * q12 - q1 * p12) :=
        Int.add_nonneg
          (Int.add_nonneg (Int.mul_nonneg (GaussInt.int_sq_nonneg p1) hdq)
            (Int.mul_nonneg (GaussInt.int_sq_nonneg q1) hdp))
          (GaussInt.int_sq_nonneg _)
      rw [← hsos] at hrhs
      exact int_nonneg_of_pos_mul_nonneg hpos hrhs

/-- Split form of the 2D Kahler uncertainty bound under the dark-mode decomposition
    d*A = S_d + L_dark: 4 * d^2 * det(g_A) >= 4*det(g_{S_d}) + 4*det(g_dark)
    >= Omega_{S_d}^2 + Omega_dark^2.
    Scope note: this is NOT a strengthening of the standard bound
    (d*Omega_A)^2 = (Omega_{S_d} + Omega_dark)^2 <= 4 d^2 det(g_A); the two bounds are
    incomparable, and this one is weaker whenever Omega_{S_d} * Omega_dark > 0. -/
theorem kahler_dark_mode_split_bound {k : Nat} (G : BlockHermMat 2 k)
    (d : Int) (hd : 0 < d) (Dadj : GMat k k)
    (hDadj : IsHermitian Dadj)
    (hBlockPSD : IsBlockHermIntPSD G) (hDpsd : IsHermIntPSD G.D)
    (hInvR : gMatMul G.D Dadj = gMatSmulInt d (gMatId k))
    (hInvL : gMatMul Dadj G.D = gMatSmulInt d (gMatId k)) :
    let Sd := clearedSchurComp G d Dadj
    let Ld := darkModeCorrection G.B Dadj
    berryOmega Sd 0 1 * berryOmega Sd 0 1 + berryOmega Ld 0 1 * berryOmega Ld 0 1 ≤
      4 * (d * d) * (metricRe G.A 0 0 * metricRe G.A 1 1 - metricRe G.A 0 1 * metricRe G.A 0 1) := by
  intro Sd Ld
  have hSdPSD : IsHermIntPSD Sd := (herm_schur_psd_iff G d hd Dadj hBlockPSD.1 hDadj hDpsd hInvR hInvL).mp hBlockPSD
  have hDark := dark_mode_correction_psd G d hd Dadj hDadj hDpsd hInvR
  have hLdPSD : IsHermIntPSD Ld := hDark.1
  have hKSd := kahler_uncertainty_2x2_psd Sd hSdPSD
  have hKLd := kahler_uncertainty_2x2_psd Ld hLdPSD
  have hDiagNN : ∀ (M : GMat 2 2), IsHermIntPSD M → 0 ≤ metricRe M 0 0 ∧ 0 ≤ metricRe M 1 1 := by
    intro M hM
    constructor
    · let e0 : GVec 2 := fun i => if i = 0 then 1 else 0
      have h := hM.2 e0
      rw [gQuadForm_2x2_expand M hM.1 e0] at h
      have he0 : e0 0 = 1 := rfl
      have he1 : e0 1 = 0 := rfl
      simp only [he0, he1, GaussInt.normSq, GaussInt.one_re, GaussInt.one_im,
        GaussInt.zero_re, GaussInt.zero_im, GaussInt.mul_zero] at h
      unfold metricRe; omega
    · let e1 : GVec 2 := fun i => if i = 1 then 1 else 0
      have h := hM.2 e1
      rw [gQuadForm_2x2_expand M hM.1 e1] at h
      have he0 : e1 0 = 0 := rfl
      have he1 : e1 1 = 1 := rfl
      simp only [he0, he1, GaussInt.normSq, GaussInt.one_re, GaussInt.one_im,
        GaussInt.zero_re, GaussInt.zero_im, GaussInt.conj_zero, GaussInt.zero_mul] at h
      unfold metricRe; omega
  have hSdNN := hDiagNN Sd hSdPSD
  have hLdNN := hDiagNN Ld hLdPSD
  have hdetSdNN : 0 ≤ metricRe Sd 0 0 * metricRe Sd 1 1 - metricRe Sd 0 1 * metricRe Sd 0 1 := by
    have hsq := GaussInt.int_sq_nonneg (berryOmega Sd 0 1); omega
  have hdetLdNN : 0 ≤ metricRe Ld 0 0 * metricRe Ld 1 1 - metricRe Ld 0 1 * metricRe Ld 0 1 := by
    have hsq := GaussInt.int_sq_nonneg (berryOmega Ld 0 1); omega
  have hsup := det2_superadditive_of_psd
    (metricRe Sd 0 0) (metricRe Sd 0 1) (metricRe Sd 1 1)
    (metricRe Ld 0 0) (metricRe Ld 0 1) (metricRe Ld 1 1)
    hSdNN.1 hSdNN.2 hdetSdNN hLdNN.1 hLdNN.2 hdetLdNN
  have h00 := hDark.2.1 0 0
  have h01 := hDark.2.1 0 1
  have h11 := hDark.2.1 1 1
  have hsplit : (metricRe Sd 0 0 + metricRe Ld 0 0) * (metricRe Sd 1 1 + metricRe Ld 1 1) -
      (metricRe Sd 0 1 + metricRe Ld 0 1) * (metricRe Sd 0 1 + metricRe Ld 0 1) =
      (d * d) * (metricRe G.A 0 0 * metricRe G.A 1 1 - metricRe G.A 0 1 * metricRe G.A 0 1) := by
    rw [← h00, ← h01, ← h11]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  rw [hsplit] at hsup
  rw [Int.mul_assoc 4 (d * d)]
  omega

/-! ### Part A.5: Rational Bloch-Sphere Octahedron Bargmann-Invariant Product -/

/-- Exact Z[i] spinor states for the 6 octahedral poles of the rational Bloch sphere S^2(Q). -/
def spinorN  : GVec 2 := fun i => if i = 0 then 1 else 0
def spinorS  : GVec 2 := fun i => if i = 0 then 0 else 1
def spinorPX : GVec 2 := fun i => if i = 0 then 1 else 1
def spinorPY : GVec 2 := fun i => if i = 0 then 1 else GaussInt.imagI
def spinorMX : GVec 2 := fun i => if i = 0 then 1 else -1
def spinorMY : GVec 2 := fun i => if i = 0 then 1 else -(GaussInt.imagI)

/-- Discrete Bargmann plaquette invariant B(u, v, w) = <u|v><v|w><w|u>. -/
def bargmannTri (u v w : GVec 2) : GaussInt :=
  gInner u v * gInner v w * gInner w u

/-- The 8 listed octahedral triangles on S^2(Q) each carry the Gaussian-integer Bargmann
    invariant 1 + i, with (1+i)^4 = -4 and (1+i)^8 = 16 (Bargmann invariant: V. Bargmann,
    J. Math. Phys. 5 (1964) 862).
    Scope note: this is a finite Z[i] product identity only. A product of 16 is consistent
    with any total phase in 2*pi*Z; neither the argument sum (Chern number c_1) nor the
    plaquette orientation is part of the statement. -/
theorem octahedron_bargmann_product :
    let b1 := bargmannTri spinorN spinorPX spinorPY
    let b2 := bargmannTri spinorN spinorPY spinorMX
    let b3 := bargmannTri spinorN spinorMX spinorMY
    let b4 := bargmannTri spinorN spinorMY spinorPX
    let b5 := bargmannTri spinorS spinorPY spinorPX
    let b6 := bargmannTri spinorS spinorMX spinorPY
    let b7 := bargmannTri spinorS spinorMY spinorMX
    let b8 := bargmannTri spinorS spinorPX spinorMY
    (b1 = ⟨1, 1⟩ ∧ b2 = ⟨1, 1⟩ ∧ b3 = ⟨1, 1⟩ ∧ b4 = ⟨1, 1⟩ ∧
     b5 = ⟨1, 1⟩ ∧ b6 = ⟨1, 1⟩ ∧ b7 = ⟨1, 1⟩ ∧ b8 = ⟨1, 1⟩) ∧
    (b1 * b2 * b3 * b4 = ⟨-4, 0⟩) ∧
    (b1 * b2 * b3 * b4 * b5 * b6 * b7 * b8 = ⟨16, 0⟩) := by
  decide

end KahlerSchurPTKrein.KahlerSchur

end
