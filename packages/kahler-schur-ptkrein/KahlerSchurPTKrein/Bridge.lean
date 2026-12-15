/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import KahlerSchurPTKrein.Defs
import KahlerSchurPTKrein.GaussInt
import KahlerSchurPTKrein.KahlerSchur
import KahlerSchurPTKrein.SingularAssociator
import KahlerSchurPTKrein.CholeskyDD
import KahlerSchurPTKrein.PTKrein

public section

namespace KahlerSchurPTKrein.Bridge

open KahlerSchurPTKrein

private abbrev KS := KahlerSchurPTKrein.KahlerSchur.BlockHermMat

private theorem two_mul_sq (x : Int) : 2 * x * (2 * x) = 4 * (x * x) := by
  rw [Int.mul_assoc, Int.mul_left_comm x 2 x, ← Int.mul_assoc]; rfl

private theorem int_nonneg_of_pos_mul_nonneg {a b : Int} (ha : 0 < a) (hab : 0 ≤ a * b) : 0 ≤ b := by
  by_cases h : 0 ≤ b
  · exact h
  · have hneg : 0 < a * (-b) := Int.mul_pos ha (by omega)
    rw [Int.mul_neg] at hneg; omega

private theorem int_pos_of_pos_mul_pos {a b : Int} (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by
  by_cases h : 0 < b
  · exact h
  · have hnn : 0 ≤ a * (-b) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_neg] at hnn; omega

/-! ### 1. Exact Isomorphism `ZI ≃ GaussInt` -/

private def toG (x : ZI) : GaussInt := ⟨x.1, x.2⟩
private def ofG (x : GaussInt) : ZI := (x.re, x.im)
private def toGV {n : Nat} (v : ZVec n) : GVec n := fun i => toG (v i)
private def ofGV {n : Nat} (v : GVec n) : ZVec n := fun i => ofG (v i)
private def toGM {m n : Nat} (A : ZMat m n) : GMat m n := fun i j => toG (A i j)

private theorem toG_ofG (x : GaussInt) : toG (ofG x) = x := by cases x; rfl
private theorem ofG_toG (x : ZI) : ofG (toG x) = x := by cases x; rfl
private theorem toG_inj {x y : ZI} (h : toG x = toG y) : x = y := by
  have := congrArg ofG h; rwa [ofG_toG, ofG_toG] at this
private theorem toGV_ofGV {n : Nat} (v : GVec n) : toGV (ofGV v) = v := by
  funext i; exact toG_ofG (v i)
private theorem ofGV_toGV {n : Nat} (v : ZVec n) : ofGV (toGV v) = v := by
  funext i; exact ofG_toG (v i)
private theorem toGV_inj {n : Nat} {u v : ZVec n} (h : toGV u = toGV v) : u = v := by
  have := congrArg ofGV h; rwa [ofGV_toGV, ofGV_toGV] at this
private theorem toGM_inj {m n : Nat} {A B : ZMat m n} (h : toGM A = toGM B) : A = B := by
  funext i j; exact toG_inj (congrFun (congrFun h i) j)

private theorem toG_zero : toG (0, 0) = 0 := rfl
private theorem toG_one : toG (1, 0) = 1 := rfl
private theorem toG_add (x y : ZI) : toG (ziAdd x y) = toG x + toG y := rfl
private theorem toG_sub (x y : ZI) : toG (ziSub x y) = toG x - toG y := rfl
private theorem toG_mul (x y : ZI) : toG (ziMul x y) = toG x * toG y := rfl
private theorem toG_conj (x : ZI) : toG (ziConj x) = GaussInt.conj (toG x) := rfl
private theorem toG_scale (k : Int) (x : ZI) : toG (ziScale k x) = GaussInt.smulInt k (toG x) := rfl
private theorem ziNormSq_eq (x : ZI) : ziNormSq x = GaussInt.normSq (toG x) := rfl
private theorem ziL1_eq (x : ZI) : ziL1 x = GaussInt.l1Norm (toG x) := rfl

private theorem finSum_int_eq : (n : Nat) → (f : Fin n → Int) → finSum 0 (· + ·) n f = finSumInt f
  | 0, _ => rfl
  | n + 1, f => by
    simp only [finSum, finSumInt]
    rw [finSum_int_eq n]
    rfl

private theorem finSum_zi_eq : (n : Nat) → (f : Fin n → ZI) →
    toG (finSum (0, 0) ziAdd n f) = finSumG (fun i => toG (f i))
  | 0, _ => rfl
  | n + 1, f => by
    simp only [finSum, finSumG, toG_add]
    rw [finSum_zi_eq n]
    rfl

private theorem finSum_zi_star_eq : (n : Nat) → (f : Fin n → ZI) →
    toG (finSum (0, 0) ziAdd n f) = SingularAssociator.finSumF (F := GaussInt) (fun i => toG (f i))
  | 0, _ => rfl
  | n + 1, f => by
    simp only [finSum, SingularAssociator.finSumF]
    rw [toG_add, finSum_zi_star_eq n]
    rfl

private theorem toGM_zero (m n : Nat) : toGM (matZero ziOps m n) = gMatZero m n := rfl
private theorem toGM_id (n : Nat) : toGM (matId ziOps n) = gMatId n := by
  funext i j; simp only [toGM, matId, ziOps, gMatId]; split <;> rfl
private theorem toGM_sub {m n : Nat} (A B : ZMat m n) :
    toGM (matSub ziOps A B) = gMatSub (toGM A) (toGM B) := rfl
private theorem toGM_scale {m n : Nat} (k : Int) (A : ZMat m n) :
    toGM (zMatScale k A) = gMatSmulInt k (toGM A) := rfl
private theorem toGM_conjT {m n : Nat} (A : ZMat m n) :
    toGM (zConjT A) = gConjTrans (toGM A) := rfl
private theorem toGM_mul {m k n : Nat} (A : ZMat m k) (B : ZMat k n) :
    toGM (matMul ziOps A B) = gMatMul (toGM A) (toGM B) := by
  funext i j; exact finSum_zi_eq k (fun t => ziMul (A i t) (B t j))
private theorem toGV_matVec {m n : Nat} (A : ZMat m n) (v : ZVec n) :
    toGV (zMatVec A v) = gMatVecMul (toGM A) (toGV v) := by
  funext i; exact finSum_zi_eq n (fun j => ziMul (A i j) (v j))
private theorem toGV_add {n : Nat} (u v : ZVec n) :
    toGV (zVecAdd u v) = gVecAdd (toGV u) (toGV v) := rfl
private theorem toGV_scale {n : Nat} (c : ZI) (v : ZVec n) :
    toGV (zVecScale c v) = gVecSmul (toG c) (toGV v) := rfl
private theorem toGV_scaleInt {n : Nat} (d : Int) (v : ZVec n) :
    toGV (zVecScale (d, 0) v) = gVecSmulInt d (toGV v) := by
  funext i; apply GaussInt.ext <;>
    simp only [toGV, zVecScale, toG, ziMul, gVecSmulInt, GaussInt.smulInt_re, GaussInt.smulInt_im] <;> omega
private theorem toG_inner {n : Nat} (u v : ZVec n) :
    toG (zInner u v) = gInner (toGV u) (toGV v) := finSum_zi_eq n _
private theorem toG_quad {n : Nat} (G : ZMat n n) (v : ZVec n) :
    toG (zQuad G v) = gQuadForm (toGM G) (toGV v) := by
  unfold zQuad gQuadForm; rw [toG_inner, toGV_matVec]
private theorem toG_quad_re {n : Nat} (G : ZMat n n) (v : ZVec n) :
    (zQuad G v).1 = gQuadFormRe (toGM G) (toGV v) := congrArg GaussInt.re (toG_quad G v)
private theorem zHerm_iff {n : Nat} (G : ZMat n n) : zHerm G ↔ IsHermitian (toGM G) := by
  constructor
  · intro h; unfold IsHermitian; rw [← toGM_conjT, h]
  · intro h; unfold IsHermitian at h; apply toGM_inj; rw [toGM_conjT, h]
private theorem zPSD_iff {n : Nat} (G : ZMat n n) : zPSD G ↔ IsHermIntPSD (toGM G) := by
  constructor
  · rintro ⟨hH, hQ⟩; refine ⟨(zHerm_iff G).mp hH, fun v => ?_⟩
    have := hQ (ofGV v); rw [toG_quad_re, toGV_ofGV] at this; exact this
  · rintro ⟨hH, hQ⟩; refine ⟨(zHerm_iff G).mpr hH, fun v => ?_⟩
    rw [toG_quad_re]; exact hQ (toGV v)
private theorem toG_blockQuad {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D : ZMat k k) (x : ZVec m) (y : ZVec k) :
    toG (blockQuad A B D x y) = KahlerSchur.blockQuadForm ⟨toGM A, toGM B, toGM D⟩ (toGV x) (toGV y) := by
  unfold blockQuad KahlerSchur.blockQuadForm
  simp only [toG_add, toG_quad, toG_inner, toGV_matVec, toGM_conjT]
  apply GaussInt.ext <;> simp only [GaussInt.add_re, GaussInt.add_im] <;> omega
private theorem blockPSD_iff {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D : ZMat k k) :
    blockPSD A B D ↔ KahlerSchur.IsBlockHermIntPSD ⟨toGM A, toGM B, toGM D⟩ := by
  constructor
  · rintro ⟨hA, hD, hQ⟩
    refine ⟨⟨(zHerm_iff A).mp hA, (zHerm_iff D).mp hD⟩, fun x y => ?_⟩
    have hthis : 0 ≤ (toG (blockQuad A B D (ofGV x) (ofGV y))).re := hQ (ofGV x) (ofGV y)
    have hre := congrArg GaussInt.re (toG_blockQuad A B D (ofGV x) (ofGV y))
    rw [toGV_ofGV, toGV_ofGV] at hre
    unfold KahlerSchur.blockQuadFormRe; rw [← hre]; exact hthis
  · rintro ⟨⟨hA, hD⟩, hQ⟩
    refine ⟨(zHerm_iff A).mpr hA, (zHerm_iff D).mpr hD, fun x y => ?_⟩
    have hre := congrArg GaussInt.re (toG_blockQuad A B D x y)
    have hq := hQ (toGV x) (toGV y)
    unfold KahlerSchur.blockQuadFormRe at hq
    show 0 ≤ (toG (blockQuad A B D x y)).re
    rw [hre]; exact hq

private theorem toGM_clearedSchur {m k : Nat} (A : ZMat m m) (B : ZMat m k) (d : Int) (Dadj : ZMat k k) :
    toGM (clearedSchur A B d Dadj) = KahlerSchur.clearedSchurComp ⟨toGM A, toGM B, toGM (matZero ziOps k k)⟩ d (toGM Dadj) := by
  unfold clearedSchur KahlerSchur.clearedSchurComp
  rw [toGM_sub, toGM_scale, toGM_mul, toGM_mul, toGM_conjT]
private theorem toGM_darkCorr {m k : Nat} (B : ZMat m k) (Dadj : ZMat k k) :
    toGM (darkCorr B Dadj) = KahlerSchur.darkModeCorrection (toGM B) (toGM Dadj) := by
  unfold darkCorr KahlerSchur.darkModeCorrection
  rw [toGM_mul, toGM_mul, toGM_conjT]
private theorem toGM_singSchur {m k : Nat} (A : ZMat m m) (B : ZMat m k) (Dp : ZMat k k) :
    toGM (singSchur A B Dp) = SingularAssociator.singularSchurComp ⟨toGM A, toGM B, toGM (matZero ziOps k k)⟩ (toGM Dp) := by
  unfold singSchur SingularAssociator.singularSchurComp
  rw [toGM_sub, toGM_mul, toGM_mul, toGM_conjT]

private theorem invL_of_invR {k : Nat} {D Dadj : GMat k k} {d : Int}
    (hD : IsHermitian D) (hDadj : IsHermitian Dadj)
    (hInvR : gMatMul D Dadj = gMatSmulInt d (gMatId k)) :
    gMatMul Dadj D = gMatSmulInt d (gMatId k) := by
  have h := congrArg gConjTrans hInvR
  rw [gConjTrans_mul, hDadj, hD, gConjTrans_smulInt, gConjTrans_id] at h
  exact h

private theorem dPSD_of_blockPSD {m k : Nat} {G : KahlerSchur.BlockHermMat m k}
    (hBlock : KahlerSchur.IsBlockHermIntPSD G) : IsHermIntPSD G.D := by
  refine ⟨hBlock.1.2, fun y => ?_⟩
  have h := hBlock.2 (fun _ => 0) y
  have h0 : KahlerSchur.blockQuadForm G (fun _ => 0) y = gQuadForm G.D y := by
    unfold KahlerSchur.blockQuadForm gQuadForm gInner gMatVecMul
    have hz1 : finSumG (fun i : Fin m => GaussInt.conj (0 : GaussInt) *
        finSumG (fun j : Fin m => G.A i j * 0)) = 0 :=
      Eq.trans (finSumG_congr _ (fun _ => 0) (fun _ => by simp only [GaussInt.conj_zero, GaussInt.zero_mul])) finSumG_zero
    have hz2 : finSumG (fun i : Fin m => GaussInt.conj (0 : GaussInt) *
        finSumG (fun j : Fin k => G.B i j * y j)) = 0 :=
      Eq.trans (finSumG_congr _ (fun _ => 0) (fun _ => by simp only [GaussInt.conj_zero, GaussInt.zero_mul])) finSumG_zero
    have hz3 : finSumG (fun i : Fin k => GaussInt.conj (y i) *
        finSumG (fun j : Fin m => gConjTrans G.B i j * 0)) = 0 :=
      Eq.trans (finSumG_congr _ (fun _ => 0) fun i => by
        have h' : finSumG (fun j : Fin m => gConjTrans G.B i j * 0) = 0 :=
          Eq.trans (finSumG_congr _ (fun _ => 0) (fun _ => GaussInt.mul_zero _)) finSumG_zero
        rw [h', GaussInt.mul_zero]) finSumG_zero
    rw [hz1, hz2, hz3, GaussInt.add_zero, GaussInt.add_zero, GaussInt.zero_add]
  unfold KahlerSchur.blockQuadFormRe at h
  unfold gQuadFormRe
  rw [h0] at h; exact h

/-! ### 2. Part A1 Proofs -/

theorem kahler_split_sym_skew {n : Nat} (G : ZMat n n) (hG : zHerm G) :
    (∀ i j, metricRe G i j = metricRe G j i) ∧ (∀ i j, berryOmega G i j = -berryOmega G j i) ∧
    (∀ i, berryOmega G i i = 0) ∧ (∀ v : ZVec n, (zQuad G v).2 = 0) := by
  have hH : IsHermitian (toGM G) := (zHerm_iff G).mp hG
  have hs := KahlerSchur.kahler_split_sym_skew (toGM G) hH
  refine ⟨fun i j => (hs.1 j i), fun i j => (hs.2.1 j i), hs.2.2, fun v => ?_⟩
  have hq := hermQuadForm_im_zero (toGM G) hH (toGV v)
  exact (congrArg GaussInt.im (toG_quad G v)).trans hq

theorem kahler_uncertainty_2x2_psd_iff (G : ZMat 2 2) (hG : zHerm G) :
    zPSD G ↔ 0 ≤ metricRe G 0 0 ∧ 0 ≤ metricRe G 1 1 ∧
      berryOmega G 0 1 * berryOmega G 0 1 ≤ 4 * (metricRe G 0 0 * metricRe G 1 1 - metricRe G 0 1 * metricRe G 0 1) := by
  have hH : IsHermitian (toGM G) := (zHerm_iff G).mp hG
  rw [zPSD_iff]
  constructor
  · intro hPSD
    have hK := KahlerSchur.kahler_uncertainty_2x2_psd (toGM G) hPSD
    have hg00 : 0 ≤ (toGM G 0 0).re := by
      let e0 : GVec 2 := fun i => if i = 0 then 1 else 0
      have h := hPSD.2 e0; rw [KahlerSchur.gQuadForm_2x2_expand (toGM G) hH e0] at h
      have he0 : e0 0 = 1 := rfl; have he1 : e0 1 = 0 := rfl
      simp only [he0, he1, GaussInt.normSq, GaussInt.one_re, GaussInt.one_im,
        GaussInt.zero_re, GaussInt.zero_im, GaussInt.mul_zero] at h
      omega
    have hg11 : 0 ≤ (toGM G 1 1).re := by
      let e1 : GVec 2 := fun i => if i = 1 then 1 else 0
      have h := hPSD.2 e1; rw [KahlerSchur.gQuadForm_2x2_expand (toGM G) hH e1] at h
      have he0 : e1 0 = 0 := rfl; have he1 : e1 1 = 1 := rfl
      simp only [he0, he1, GaussInt.normSq, GaussInt.one_re, GaussInt.one_im,
        GaussInt.zero_re, GaussInt.zero_im, GaussInt.conj_zero, GaussInt.zero_mul] at h
      omega
    exact ⟨hg00, hg11, hK⟩
  · rintro ⟨hg00, hg11, hdet⟩
    refine ⟨hH, fun v => ?_⟩
    rw [KahlerSchur.gQuadForm_2x2_expand (toGM G) hH v]
    let a : Int := (G 0 0).1
    let d : Int := (G 1 1).1
    let b : Int := (G 0 1).1
    let c : Int := (G 0 1).2
    have hdet' : b * b + c * c ≤ a * d := by
      unfold metricRe berryOmega at hdet
      have h4c := two_mul_sq c
      change 2 * c * (2 * c) ≤ 4 * (a * d - b * b) at hdet
      omega
    cases Int.lt_or_eq_of_le hg00 with
    | inr ha0 =>
      have ha : a = 0 := ha0.symm
      rw [ha] at hdet'
      have hb2 : 0 ≤ b * b := GaussInt.int_sq_nonneg b
      have hc2 : 0 ≤ c * c := GaussInt.int_sq_nonneg c
      have hb0 : b = 0 := by
        have hsq : b * b = 0 := by omega
        cases Int.mul_eq_zero.mp hsq with | inl h => exact h | inr h => exact h
      have hc0 : c = 0 := by
        have hsq : c * c = 0 := by omega
        cases Int.mul_eq_zero.mp hsq with | inl h => exact h | inr h => exact h
      have h01 : toGM G 0 1 = 0 := GaussInt.ext hb0 hc0
      rw [h01]
      have hnn : 0 ≤ d * GaussInt.normSq (v 1) := Int.mul_nonneg hg11 (GaussInt.normSq_nonneg (v 1))
      show 0 ≤ a * GaussInt.normSq (v 0) + d * GaussInt.normSq (v 1) +
        2 * (GaussInt.conj (v 0) * 0 * v 1).re
      rw [ha, GaussInt.mul_zero, GaussInt.zero_mul]
      simp only [GaussInt.zero_re]; omega
    | inl haPos =>
      let u : GaussInt := GaussInt.smulInt a (v 0) + toGM G 0 1 * v 1
      have hident : a * (a * GaussInt.normSq (v 0) + d * GaussInt.normSq (v 1) +
          2 * (GaussInt.conj (v 0) * toGM G 0 1 * v 1).re) =
          GaussInt.normSq u + (a * d - (b * b + c * c)) * GaussInt.normSq (v 1) := by
        have h2 : 2 * (GaussInt.conj (v 0) * toGM G 0 1 * v 1).re =
            (GaussInt.conj (v 0) * toGM G 0 1 * v 1).re +
            (GaussInt.conj (v 0) * toGM G 0 1 * v 1).re := by omega
        rw [h2]
        have hre : (toGM G 0 1).re = b := rfl
        have him : (toGM G 0 1).im = c := rfl
        unfold u GaussInt.normSq
        simp only [GaussInt.add_re, GaussInt.add_im, GaussInt.smulInt_re, GaussInt.smulInt_im,
          GaussInt.mul_re, GaussInt.mul_im, GaussInt.conj_re, GaussInt.conj_im, hre, him,
          Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_mul,
          Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
        omega
      have hrhs : 0 ≤ GaussInt.normSq u + (a * d - (b * b + c * c)) * GaussInt.normSq (v 1) :=
        Int.add_nonneg (GaussInt.normSq_nonneg u) (Int.mul_nonneg (by omega) (GaussInt.normSq_nonneg (v 1)))
      rw [← hident] at hrhs
      exact int_nonneg_of_pos_mul_nonneg haPos hrhs

private theorem vecNormSq_eq {d : Nat} (u : ZVec d) :
    vecNormSq u = KahlerSchur.gaussNormSqVec (toGV u) := finSum_int_eq d _

private theorem pluckerSum_eq {d : Nat} (u v : ZVec d) :
    pluckerSum u v = KahlerSchur.sumPairsNormSqDet2 (toGV u) (toGV v) := by
  unfold pluckerSum KahlerSchur.sumPairsNormSqDet2
  rw [finSum_int_eq]
  apply finSumInt_congr; intro p
  rw [finSum_int_eq]; rfl

theorem kahler_schur_lagrange_sos {d : Nat} (u v : ZVec d) :
    4 * (vecNormSq u * vecNormSq v - (zInner u v).1 * (zInner u v).1) -
      (2 * (zInner u v).2) * (2 * (zInner u v).2) = 4 * pluckerSum u v ∧ 0 ≤ pluckerSum u v := by
  have h := (KahlerSchur.kahler_schur_lagrange_sos_universal d (toGV u) (toGV v)).1
  have hnn := (KahlerSchur.kahler_schur_lagrange_sos_universal d (toGV u) (toGV v)).2
  rw [vecNormSq_eq, vecNormSq_eq, pluckerSum_eq]
  have hre : (zInner u v).1 = KahlerSchur.gaussReInner (toGV u) (toGV v) := congrArg GaussInt.re (toG_inner u v)
  have him : (zInner u v).2 = KahlerSchur.gaussImInner (toGV u) (toGV v) := congrArg GaussInt.im (toG_inner u v)
  rw [hre, him]
  have h4 := two_mul_sq (KahlerSchur.gaussImInner (toGV u) (toGV v))
  constructor
  · omega
  · omega

theorem kahler_saturation_iff_plucker_zero {d : Nat} (u v : ZVec d) :
    4 * (vecNormSq u * vecNormSq v - (zInner u v).1 * (zInner u v).1) = (2 * (zInner u v).2) * (2 * (zInner u v).2) ↔
      ∀ p q : Fin d, p.1 < q.1 → ziSub (ziMul (u p) (v q)) (ziMul (u q) (v p)) = (0, 0) := by
  have h := KahlerSchur.kahler_saturation_iff_plucker_zero d (toGV u) (toGV v)
  have hre : (zInner u v).1 = KahlerSchur.gaussReInner (toGV u) (toGV v) := congrArg GaussInt.re (toG_inner u v)
  have him : (zInner u v).2 = KahlerSchur.gaussImInner (toGV u) (toGV v) := congrArg GaussInt.im (toG_inner u v)
  rw [vecNormSq_eq, vecNormSq_eq, hre, him]
  have h4 := two_mul_sq (KahlerSchur.gaussImInner (toGV u) (toGV v))
  constructor
  · intro heq p q hpq
    have h0 : KahlerSchur.gaussNormSqVec (toGV u) * KahlerSchur.gaussNormSqVec (toGV v) -
        KahlerSchur.gaussReInner (toGV u) (toGV v) * KahlerSchur.gaussReInner (toGV u) (toGV v) -
        KahlerSchur.gaussImInner (toGV u) (toGV v) * KahlerSchur.gaussImInner (toGV u) (toGV v) = 0 := by omega
    have hp := h.mp h0 p q hpq
    apply toG_inj; rw [toG_sub, toG_mul, toG_mul, toG_zero]
    show toGV u p * toGV v q - toGV u q * toGV v p = 0
    rw [hp, GaussInt.sub_self]
  · intro hpl
    have h0 : KahlerSchur.gaussNormSqVec (toGV u) * KahlerSchur.gaussNormSqVec (toGV v) -
        KahlerSchur.gaussReInner (toGV u) (toGV v) * KahlerSchur.gaussReInner (toGV u) (toGV v) -
        KahlerSchur.gaussImInner (toGV u) (toGV v) * KahlerSchur.gaussImInner (toGV u) (toGV v) = 0 := by
      apply h.mpr; intro p q hpq
      have hp := congrArg toG (hpl p q hpq)
      rw [toG_sub, toG_mul, toG_mul, toG_zero] at hp
      have hr : (toGV u p * toGV v q).re - (toGV u q * toGV v p).re = 0 := congrArg GaussInt.re hp
      have hi : (toGV u p * toGV v q).im - (toGV u q * toGV v p).im = 0 := congrArg GaussInt.im hp
      exact GaussInt.ext (by omega) (by omega)
    omega

theorem herm_schur_congruence_cleared {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D Dadj : ZMat k k) (d : Int)
    (hD : zHerm D) (hDadj : zHerm Dadj) (hInvR : matMul ziOps D Dadj = zMatScale d (matId ziOps k)) (x : ZVec m) (y : ZVec k) :
    ziScale (d * d) (blockQuad A B D x y) = ziAdd (ziScale d (zQuad (clearedSchur A B d Dadj) x))
      (zQuad D (zVecAdd (zVecScale (d, 0) y) (zMatVec (matMul ziOps Dadj (zConjT B)) x))) := by
  have hD' : IsHermitian (toGM D) := (zHerm_iff D).mp hD
  have hDadj' : IsHermitian (toGM Dadj) := (zHerm_iff Dadj).mp hDadj
  have hR' : gMatMul (toGM D) (toGM Dadj) = gMatSmulInt d (gMatId k) := by
    rw [← toGM_mul, hInvR, toGM_scale, toGM_id]
  have hL' := invL_of_invR hD' hDadj' hR'
  have hc := KahlerSchur.herm_schur_congruence_cleared ⟨toGM A, toGM B, toGM D⟩ d (toGM Dadj) hDadj' hR' hL' (toGV x) (toGV y)
  apply toG_inj
  rw [toG_scale, toG_blockQuad, toG_add, toG_scale, toG_quad, toGM_clearedSchur, toG_quad,
    toGV_add, toGV_scaleInt, toGV_matVec, toGM_mul, toGM_conjT, gMatVecMul_mul]
  exact hc

theorem herm_schur_psd_iff {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D Dadj : ZMat k k) (d : Int) (hd : 0 < d)
    (hA : zHerm A) (hDadj : zHerm Dadj) (hDpsd : zPSD D) (hInvR : matMul ziOps D Dadj = zMatScale d (matId ziOps k)) :
    blockPSD A B D ↔ zPSD (clearedSchur A B d Dadj) := by
  have hDpsd' : IsHermIntPSD (toGM D) := (zPSD_iff D).mp hDpsd
  have hDadj' : IsHermitian (toGM Dadj) := (zHerm_iff Dadj).mp hDadj
  have hR' : gMatMul (toGM D) (toGM Dadj) = gMatSmulInt d (gMatId k) := by
    rw [← toGM_mul, hInvR, toGM_scale, toGM_id]
  have hL' := invL_of_invR hDpsd'.1 hDadj' hR'
  rw [blockPSD_iff, zPSD_iff, toGM_clearedSchur]
  exact KahlerSchur.herm_schur_psd_iff ⟨toGM A, toGM B, toGM D⟩ d hd (toGM Dadj)
    ⟨(zHerm_iff A).mp hA, hDpsd'.1⟩ hDadj' hDpsd' hR' hL'

theorem dark_mode_correction_psd {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D Dadj : ZMat k k) (d : Int) (hd : 0 < d)
    (hDadj : zHerm Dadj) (hDpsd : zPSD D) (hInvR : matMul ziOps D Dadj = zMatScale d (matId ziOps k)) :
    zPSD (darkCorr B Dadj) ∧
    (∀ i j, d * metricRe A i j = metricRe (clearedSchur A B d Dadj) i j + metricRe (darkCorr B Dadj) i j) ∧
    (∀ i j, d * berryOmega A i j = berryOmega (clearedSchur A B d Dadj) i j + berryOmega (darkCorr B Dadj) i j) := by
  have hDpsd' : IsHermIntPSD (toGM D) := (zPSD_iff D).mp hDpsd
  have hDadj' : IsHermitian (toGM Dadj) := (zHerm_iff Dadj).mp hDadj
  have hR' : gMatMul (toGM D) (toGM Dadj) = gMatSmulInt d (gMatId k) := by
    rw [← toGM_mul, hInvR, toGM_scale, toGM_id]
  have hd' := KahlerSchur.dark_mode_correction_psd ⟨toGM A, toGM B, toGM D⟩ d hd (toGM Dadj) hDadj' hDpsd' hR'
  refine ⟨(zPSD_iff _).mpr (by rw [toGM_darkCorr]; exact hd'.1), fun i j => ?_, fun i j => ?_⟩
  · have h := hd'.2.1 i j
    have hS : metricRe (clearedSchur A B d Dadj) i j =
        KahlerSchur.metricRe (KahlerSchur.clearedSchurComp ⟨toGM A, toGM B, toGM D⟩ d (toGM Dadj)) i j :=
      congrArg GaussInt.re (congrFun (congrFun (toGM_clearedSchur A B d Dadj) i) j)
    have hL : metricRe (darkCorr B Dadj) i j =
        KahlerSchur.metricRe (KahlerSchur.darkModeCorrection (toGM B) (toGM Dadj)) i j :=
      congrArg GaussInt.re (congrFun (congrFun (toGM_darkCorr B Dadj) i) j)
    rw [hS, hL]; exact h
  · have h := hd'.2.2 i j
    have hS : berryOmega (clearedSchur A B d Dadj) i j =
        KahlerSchur.berryOmega (KahlerSchur.clearedSchurComp ⟨toGM A, toGM B, toGM D⟩ d (toGM Dadj)) i j := by
      unfold berryOmega KahlerSchur.berryOmega
      exact congrArg (2 * ·) (congrArg GaussInt.im (congrFun (congrFun (toGM_clearedSchur A B d Dadj) i) j))
    have hL : berryOmega (darkCorr B Dadj) i j =
        KahlerSchur.berryOmega (KahlerSchur.darkModeCorrection (toGM B) (toGM Dadj)) i j := by
      unfold berryOmega KahlerSchur.berryOmega
      exact congrArg (2 * ·) (congrArg GaussInt.im (congrFun (congrFun (toGM_darkCorr B Dadj) i) j))
    rw [hS, hL]; exact h

theorem kahler_dark_mode_split_bound {k : Nat} (A : ZMat 2 2) (B : ZMat 2 k) (D Dadj : ZMat k k) (d : Int) (hd : 0 < d)
    (hDadj : zHerm Dadj) (hInvR : matMul ziOps D Dadj = zMatScale d (matId ziOps k)) (hBlock : blockPSD A B D) :
    let Sd := clearedSchur A B d Dadj; let Ld := darkCorr B Dadj
    berryOmega Sd 0 1 * berryOmega Sd 0 1 + berryOmega Ld 0 1 * berryOmega Ld 0 1 ≤
      4 * (d * d) * (metricRe A 0 0 * metricRe A 1 1 - metricRe A 0 1 * metricRe A 0 1) := by
  have hB' : KahlerSchur.IsBlockHermIntPSD ⟨toGM A, toGM B, toGM D⟩ := (blockPSD_iff A B D).mp hBlock
  have hDpsd' := dPSD_of_blockPSD hB'
  have hDadj' : IsHermitian (toGM Dadj) := (zHerm_iff Dadj).mp hDadj
  have hR' : gMatMul (toGM D) (toGM Dadj) = gMatSmulInt d (gMatId k) := by
    rw [← toGM_mul, hInvR, toGM_scale, toGM_id]
  have hL' := invL_of_invR hDpsd'.1 hDadj' hR'
  have hb := KahlerSchur.kahler_dark_mode_split_bound ⟨toGM A, toGM B, toGM D⟩ d hd (toGM Dadj) hDadj' hB' hDpsd' hR' hL'
  have hS : berryOmega (clearedSchur A B d Dadj) 0 1 =
      KahlerSchur.berryOmega (KahlerSchur.clearedSchurComp ⟨toGM A, toGM B, toGM D⟩ d (toGM Dadj)) 0 1 := by
    unfold berryOmega KahlerSchur.berryOmega
    exact congrArg (2 * ·) (congrArg GaussInt.im (congrFun (congrFun (toGM_clearedSchur A B d Dadj) 0) 1))
  have hL : berryOmega (darkCorr B Dadj) 0 1 =
      KahlerSchur.berryOmega (KahlerSchur.darkModeCorrection (toGM B) (toGM Dadj)) 0 1 := by
    unfold berryOmega KahlerSchur.berryOmega
    exact congrArg (2 * ·) (congrArg GaussInt.im (congrFun (congrFun (toGM_darkCorr B Dadj) 0) 1))
  dsimp only; rw [hS, hL]; exact hb

theorem octahedron_bargmann_product :
    let sN : ZVec 2 := fun i => if i = 0 then (1, 0) else (0, 0)
    let sS : ZVec 2 := fun i => if i = 0 then (0, 0) else (1, 0)
    let pX : ZVec 2 := fun _ => (1, 0); let pY : ZVec 2 := fun i => if i = 0 then (1, 0) else (0, 1)
    let mX : ZVec 2 := fun i => if i = 0 then (1, 0) else (-1, 0); let mY : ZVec 2 := fun i => if i = 0 then (1, 0) else (0, -1)
    let bs := [bargmannTri sN pX pY, bargmannTri sN pY mX, bargmannTri sN mX mY, bargmannTri sN mY pX,
               bargmannTri sS pY pX, bargmannTri sS mX pY, bargmannTri sS mY mX, bargmannTri sS pX mY]
    (∀ b ∈ bs, b = (1, 1)) ∧ (bs.take 4).foldl ziMul (1, 0) = (-4, 0) ∧ bs.foldl ziMul (1, 0) = (16, 0) := by
  decide

/-! ### 3. Part A2 Proofs (`ℤ[i]` and `ℚ(i)` Singular 3-Block Schur Associator & Berry Witness) -/

theorem qi_field_inverse (x : QI) (hx : 0 < x.2) (hne : x.1 ≠ (0, 0)) :
    ∃ y : QI, 0 < y.2 ∧ qiEq (qiMul x y) ((1, 0), 1) ∧ qiEq (qiMul y x) ((1, 0), 1) := by
  have _ := hx
  refine ⟨(ziScale x.2 (ziConj x.1), ziNormSq x.1), ?_, ?_, ?_⟩
  · have hpos : 0 < GaussInt.normSq (toG x.1) := GaussInt.normSq_pos_of_ne_zero (fun h => hne (toG_inj h))
    exact hpos
  · constructor
    · simp only [qiMul, ziMul, ziScale, ziConj, ziNormSq, Int.mul_one, Int.sub_eq_add_neg,
        Int.mul_add, Int.mul_neg, Int.neg_neg, Int.mul_comm, Int.mul_left_comm]
    · simp only [qiMul, ziMul, ziScale, ziConj, ziNormSq, Int.mul_one,
        Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]; omega
  · constructor
    · simp only [qiMul, ziMul, ziScale, ziConj, ziNormSq, Int.mul_one, Int.sub_eq_add_neg,
        Int.mul_add, Int.mul_neg, Int.neg_neg, Int.mul_comm, Int.mul_left_comm]
    · simp only [qiMul, ziMul, ziScale, ziConj, ziNormSq, Int.mul_one,
        Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]; omega

private def toGB2 {c d : Nat} (X : Block2 ZI c d) : SingularAssociator.Block2Mat GaussInt c d :=
  ⟨toGM X.1.1, toGM X.1.2, toGM X.2.1, toGM X.2.2⟩
private def toGR2 {a c d : Nat} (Y : Row2 ZI a c d) : SingularAssociator.RowBlock2 GaussInt a c d :=
  ⟨toGM Y.1, toGM Y.2⟩
private def toGC2 {c d a : Nat} (Z : Col2 ZI c d a) : SingularAssociator.ColBlock2 GaussInt c d a :=
  ⟨toGM Z.1, toGM Z.2⟩
private def toGB3 {a c d : Nat} (M : Block3 ZI a c d) : SingularAssociator.Block3Mat GaussInt a c d :=
  ⟨toGM M.1.1, toGM M.1.2.1, toGM M.1.2.2, toGM M.2.1.1, toGM M.2.1.2.1, toGM M.2.1.2.2,
   toGM M.2.2.1, toGM M.2.2.2.1, toGM M.2.2.2.2⟩

private theorem toGM_sZero (m n : Nat) : toGM (matZero ziOps m n) = SingularAssociator.matZero GaussInt m n := rfl
private theorem toGM_sId (n : Nat) : toGM (matId ziOps n) = SingularAssociator.matId GaussInt n := by
  funext i j; simp only [toGM, matId, ziOps, SingularAssociator.matId]; split <;> rfl
private theorem toGM_sAdd {m n : Nat} (A B : ZMat m n) :
    toGM (matAdd ziOps A B) = SingularAssociator.matAdd (toGM A) (toGM B) := rfl
private theorem toGM_sSub {m n : Nat} (A B : ZMat m n) :
    toGM (matSub ziOps A B) = SingularAssociator.matSub (toGM A) (toGM B) := rfl
private theorem toGM_sMul {m k n : Nat} (A : ZMat m k) (B : ZMat k n) :
    toGM (matMul ziOps A B) = SingularAssociator.matMul (toGM A) (toGM B) := by
  funext i j; exact finSum_zi_star_eq k (fun t => ziMul (A i t) (B t j))
private theorem toGB2_mul {c d : Nat} (X Y : Block2 ZI c d) :
    toGB2 (b2Mul ziOps X Y) = SingularAssociator.block2Mul (toGB2 X) (toGB2 Y) := by
  unfold toGB2 b2Mul SingularAssociator.block2Mul; dsimp only
  simp only [toGM_sAdd, toGM_sMul]
private theorem toGR2_mul {a c d : Nat} (Y : Row2 ZI a c d) (X : Block2 ZI c d) :
    toGR2 (rowB2Mul ziOps Y X) = SingularAssociator.rowBlock2Mul (toGR2 Y) (toGB2 X) := by
  unfold toGR2 rowB2Mul SingularAssociator.rowBlock2Mul toGB2; dsimp only
  simp only [toGM_sAdd, toGM_sMul]
private theorem toGC2_mul {c d a : Nat} (X : Block2 ZI c d) (Z : Col2 ZI c d a) :
    toGC2 (colB2Mul ziOps X Z) = SingularAssociator.colBlock2Mul (toGB2 X) (toGC2 Z) := by
  unfold toGC2 colB2Mul SingularAssociator.colBlock2Mul toGB2; dsimp only
  simp only [toGM_sAdd, toGM_sMul]
private theorem toGM_rowColMul {a c d : Nat} (Y : Row2 ZI a c d) (Z : Col2 ZI c d a) :
    toGM (rowColMul ziOps Y Z) = SingularAssociator.rowColMul (toGR2 Y) (toGC2 Z) := by
  unfold rowColMul SingularAssociator.rowColMul toGR2 toGC2; dsimp only
  simp only [toGM_sAdd, toGM_sMul]
private theorem toGM_zSchurC {a c d : Nat} (M : Block3 ZI a c d) (Dp : ZMat d d) :
    toGM (schurC ziOps M Dp) = SingularAssociator.schurC (toGB3 M) (toGM Dp) := by
  unfold schurC SingularAssociator.schurC toGB3; dsimp only; simp only [toGM_sSub, toGM_sMul]
private theorem toGM_zU {a c d : Nat} (M : Block3 ZI a c d) (Dp : ZMat d d) :
    toGM (darkCrossU ziOps M Dp) = SingularAssociator.darkCrossU (toGB3 M) (toGM Dp) := by
  unfold darkCrossU SingularAssociator.darkCrossU toGB3; dsimp only
  simp only [toGM_sSub, toGM_sMul, toGM_sId]
private theorem toGM_zV {a c d : Nat} (M : Block3 ZI a c d) (Dp : ZMat d d) :
    toGM (darkCrossV ziOps M Dp) = SingularAssociator.darkCrossV (toGB3 M) (toGM Dp) := by
  unfold darkCrossV SingularAssociator.darkCrossV toGB3; dsimp only
  simp only [toGM_sSub, toGM_sMul, toGM_sId]

theorem zi_singular_schur_associator_closed_form {a c d : Nat} (M : Block3 ZI a c d) (Dp : ZMat d d) (Cpp : ZMat c c)
    (BBp : Block2 ZI c d) (Y : Row2 ZI a c d) (Z : Col2 ZI c d a)
    (hD1 : matMul ziOps M.2.2.2.2 (matMul ziOps Dp M.2.2.2.2) = M.2.2.2.2)
    (hD2 : matMul ziOps Dp (matMul ziOps M.2.2.2.2 Dp) = Dp)
    (hC1 : matMul ziOps (schurC ziOps M Dp) (matMul ziOps Cpp (schurC ziOps M Dp)) = schurC ziOps M Dp)
    (hBB : b2Mul ziOps (blockBB M) (b2Mul ziOps BBp (blockBB M)) = blockBB M)
    (hL : (M.1.2.1, M.1.2.2) = rowB2Mul ziOps Y (blockBB M)) (hR : (M.2.1.1, M.2.2.1) = colB2Mul ziOps (blockBB M) Z) :
    schurAssoc ziOps M Dp Cpp BBp = closedAssoc ziOps M Dp Cpp Y Z := by
  have hD1' : SingularAssociator.matMul (toGB3 M).DD (SingularAssociator.matMul (toGM Dp) (toGB3 M).DD) = (toGB3 M).DD := by
    change SingularAssociator.matMul (toGM M.2.2.2.2) (SingularAssociator.matMul (toGM Dp) (toGM M.2.2.2.2)) = toGM M.2.2.2.2
    rw [← toGM_sMul, ← toGM_sMul, hD1]
  have hD2' : SingularAssociator.matMul (toGM Dp) (SingularAssociator.matMul (toGB3 M).DD (toGM Dp)) = toGM Dp := by
    change SingularAssociator.matMul (toGM Dp) (SingularAssociator.matMul (toGM M.2.2.2.2) (toGM Dp)) = toGM Dp
    rw [← toGM_sMul, ← toGM_sMul, hD2]
  have hC1' : SingularAssociator.matMul (SingularAssociator.schurC (toGB3 M) (toGM Dp))
      (SingularAssociator.matMul (toGM Cpp) (SingularAssociator.schurC (toGB3 M) (toGM Dp))) =
      SingularAssociator.schurC (toGB3 M) (toGM Dp) := by
    rw [← toGM_zSchurC, ← toGM_sMul, ← toGM_sMul, hC1]
  have hBB' : SingularAssociator.block2Mul (SingularAssociator.blockBB (toGB3 M))
      (SingularAssociator.block2Mul (toGB2 BBp) (SingularAssociator.blockBB (toGB3 M))) =
      SingularAssociator.blockBB (toGB3 M) := by
    have := congrArg toGB2 hBB; rw [toGB2_mul, toGB2_mul] at this; exact this
  have hL' : SingularAssociator.blockAB (toGB3 M) = SingularAssociator.rowBlock2Mul (toGR2 Y) (SingularAssociator.blockBB (toGB3 M)) := by
    have := congrArg toGR2 hL; rw [toGR2_mul] at this; exact this
  have hR' : SingularAssociator.blockBA (toGB3 M) = SingularAssociator.colBlock2Mul (SingularAssociator.blockBB (toGB3 M)) (toGC2 Z) := by
    have := congrArg toGC2 hR; rw [toGC2_mul] at this; exact this
  have hc := SingularAssociator.singular_schur_associator_closed_form
    (toGB3 M) (toGM Dp) (toGM Cpp) (toGB2 BBp) (toGR2 Y) (toGC2 Z) hD1' hD2' hC1' hBB' hL' hR'
  apply toGM_inj
  have hLHS : toGM (schurAssoc ziOps M Dp Cpp BBp) =
      SingularAssociator.schurAssociator (toGB3 M) (toGM Dp) (toGM Cpp) (toGB2 BBp) := by
    unfold schurAssoc SingularAssociator.schurAssociator SingularAssociator.nestedSchur SingularAssociator.jointSchur
    dsimp only; rw [toGM_sSub, toGM_sSub, toGM_sSub, toGM_sSub, toGM_rowColMul, toGR2_mul]
    simp only [toGM_sMul, toGM_sSub]; rfl
  have hRHS : toGM (closedAssoc ziOps M Dp Cpp Y Z) =
      let Yt := SingularAssociator.rowBlock2Mul (toGR2 Y) (SingularAssociator.triLInv (toGB3 M) (toGM Dp))
      let Zt := SingularAssociator.colBlock2Mul (SingularAssociator.triRInv (toGB3 M) (toGM Dp)) (toGC2 Z)
      let U := SingularAssociator.darkCrossU (toGB3 M) (toGM Dp)
      let V := SingularAssociator.darkCrossV (toGB3 M) (toGM Dp)
      let Cp := SingularAssociator.schurC (toGB3 M) (toGM Dp)
      let QC := SingularAssociator.matSub (SingularAssociator.matId GaussInt c) (SingularAssociator.matMul Cp (toGM Cpp))
      let PC := SingularAssociator.matSub (SingularAssociator.matId GaussInt c) (SingularAssociator.matMul (toGM Cpp) Cp)
      SingularAssociator.matSub
        (SingularAssociator.matAdd (SingularAssociator.matMul Yt.L (SingularAssociator.matMul (SingularAssociator.matMul QC U) Zt.B))
                (SingularAssociator.matMul Yt.R (SingularAssociator.matMul (SingularAssociator.matMul V PC) Zt.T)))
        (SingularAssociator.matMul Yt.R (SingularAssociator.matMul (SingularAssociator.matMul V (SingularAssociator.matMul (toGM Cpp) U)) Zt.B)) := by
    unfold closedAssoc; dsimp only
    have hYt : toGR2 (rowB2Mul ziOps Y ((matId ziOps c, matMul ziOps M.2.1.2.2 Dp), (matZero ziOps d c, matId ziOps d))) =
        SingularAssociator.rowBlock2Mul (toGR2 Y) (SingularAssociator.triLInv (toGB3 M) (toGM Dp)) := by
      rw [toGR2_mul]; unfold toGB2 SingularAssociator.triLInv toGB3; dsimp only
      simp only [toGM_sId, toGM_sZero, toGM_sMul]
    have hZt : toGC2 (colB2Mul ziOps ((matId ziOps c, matZero ziOps c d), (matMul ziOps Dp M.2.2.2.1, matId ziOps d)) Z) =
        SingularAssociator.colBlock2Mul (SingularAssociator.triRInv (toGB3 M) (toGM Dp)) (toGC2 Z) := by
      rw [toGC2_mul]; unfold toGB2 SingularAssociator.triRInv toGB3; dsimp only
      simp only [toGM_sId, toGM_sZero, toGM_sMul]
    have hYt1 : toGM (rowB2Mul ziOps Y ((matId ziOps c, matMul ziOps M.2.1.2.2 Dp), (matZero ziOps d c, matId ziOps d))).1 =
        (SingularAssociator.rowBlock2Mul (toGR2 Y) (SingularAssociator.triLInv (toGB3 M) (toGM Dp))).L := congrArg (·.L) hYt
    have hYt2 : toGM (rowB2Mul ziOps Y ((matId ziOps c, matMul ziOps M.2.1.2.2 Dp), (matZero ziOps d c, matId ziOps d))).2 =
        (SingularAssociator.rowBlock2Mul (toGR2 Y) (SingularAssociator.triLInv (toGB3 M) (toGM Dp))).R := congrArg (·.R) hYt
    have hZt1 : toGM (colB2Mul ziOps ((matId ziOps c, matZero ziOps c d), (matMul ziOps Dp M.2.2.2.1, matId ziOps d)) Z).1 =
        (SingularAssociator.colBlock2Mul (SingularAssociator.triRInv (toGB3 M) (toGM Dp)) (toGC2 Z)).T := congrArg (·.T) hZt
    have hZt2 : toGM (colB2Mul ziOps ((matId ziOps c, matZero ziOps c d), (matMul ziOps Dp M.2.2.2.1, matId ziOps d)) Z).2 =
        (SingularAssociator.colBlock2Mul (SingularAssociator.triRInv (toGB3 M) (toGM Dp)) (toGC2 Z)).B := congrArg (·.B) hZt
    simp only [toGM_sSub, toGM_sAdd, toGM_sMul, toGM_sId, toGM_zSchurC, toGM_zU, toGM_zV, hYt1, hYt2, hZt1, hZt2]
  rw [hLHS, hRHS]; exact hc

/-! #### Exact Homomorphism `QI (0 < d) → RatQI` -/

private abbrev RatQI := SingularAssociator.RatQI

private def toQ (x : QI) (hx : 0 < x.2) : RatQI :=
  Quotient.mk SingularAssociator.ratQISetoid ⟨toG x.1, x.2, hx⟩

private theorem toQ_eq_iff {x y : QI} (hx : 0 < x.2) (hy : 0 < y.2) :
    toQ x hx = toQ y hy ↔ qiEq x y := by
  constructor
  · intro h
    have heq : SingularAssociator.ratQIEquiv ⟨toG x.1, x.2, hx⟩ ⟨toG y.1, y.2, hy⟩ := Quotient.exact h
    unfold SingularAssociator.ratQIEquiv at heq
    exact ⟨congrArg GaussInt.re heq, congrArg GaussInt.im heq⟩
  · rintro ⟨h1, h2⟩
    apply Quotient.sound
    show SingularAssociator.ratQIEquiv ⟨toG x.1, x.2, hx⟩ ⟨toG y.1, y.2, hy⟩
    unfold SingularAssociator.ratQIEquiv
    exact GaussInt.ext h1 h2

private theorem toQ_zero : toQ qiOps.1 Int.zero_lt_one = SingularAssociator.RatQI.zero :=
  Quotient.sound (by show SingularAssociator.ratQIEquiv _ _; rfl)
private theorem toQ_one : toQ qiOps.2.1 Int.zero_lt_one = SingularAssociator.RatQI.one :=
  Quotient.sound (by show SingularAssociator.ratQIEquiv _ _; rfl)
private theorem qiAdd_pos {x y : QI} (hx : 0 < x.2) (hy : 0 < y.2) : 0 < (qiAdd x y).2 := Int.mul_pos hx hy
private theorem qiSub_pos {x y : QI} (hx : 0 < x.2) (hy : 0 < y.2) : 0 < (qiSub x y).2 := Int.mul_pos hx hy
private theorem qiMul_pos {x y : QI} (hx : 0 < x.2) (hy : 0 < y.2) : 0 < (qiMul x y).2 := Int.mul_pos hx hy

private theorem toQ_add {x y : QI} (hx : 0 < x.2) (hy : 0 < y.2) :
    toQ (qiAdd x y) (qiAdd_pos hx hy) = SingularAssociator.RatQI.add (toQ x hx) (toQ y hy) :=
  Quotient.sound (by show SingularAssociator.ratQIEquiv _ _; rfl)
private theorem toQ_sub {x y : QI} (hx : 0 < x.2) (hy : 0 < y.2) :
    toQ (qiSub x y) (qiSub_pos hx hy) = SingularAssociator.RatQI.sub (toQ x hx) (toQ y hy) := by
  apply Quotient.sound
  show SingularAssociator.ratQIEquiv ⟨toG (qiSub x y).1, (qiSub x y).2, qiSub_pos hx hy⟩
    (SingularAssociator.RatQI.rawAdd ⟨toG x.1, x.2, hx⟩ (SingularAssociator.RatQI.rawNeg ⟨toG y.1, y.2, hy⟩))
  unfold SingularAssociator.ratQIEquiv SingularAssociator.RatQI.rawAdd SingularAssociator.RatQI.rawNeg
  apply GaussInt.ext <;>
    simp only [qiSub, ziSub, ziScale, toG, GaussInt.smulInt_re, GaussInt.smulInt_im,
      GaussInt.add_re, GaussInt.add_im, GaussInt.neg_re, GaussInt.neg_im,
      Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg] <;> omega
private theorem toQ_mul {x y : QI} (hx : 0 < x.2) (hy : 0 < y.2) :
    toQ (qiMul x y) (qiMul_pos hx hy) = SingularAssociator.RatQI.mul (toQ x hx) (toQ y hy) :=
  Quotient.sound (by show SingularAssociator.ratQIEquiv _ _; rfl)

private theorem finSum_qi_pos : (n : Nat) → (f : Fin n → QI) → (∀ i, 0 < (f i).2) → 0 < (finSum qiOps.1 qiAdd n f).2
  | 0, _, _ => Int.zero_lt_one
  | n + 1, _, hf => qiAdd_pos (finSum_qi_pos n _ (fun _ => hf _)) (hf _)

private theorem toQ_finSum : (n : Nat) → (f : Fin n → QI) → (hf : ∀ i, 0 < (f i).2) →
    toQ (finSum qiOps.1 qiAdd n f) (finSum_qi_pos n f hf) =
      SingularAssociator.finSumF (F := RatQI) (fun i => toQ (f i) (hf i))
  | 0, _, _ => toQ_zero
  | n + 1, f, hf => by
    simp only [finSum, SingularAssociator.finSumF]
    rw [toQ_add (finSum_qi_pos n _ (fun i => hf _)) (hf _), toQ_finSum n]
    rfl

private def toQM {m n : Nat} (A : QMat m n) (hA : qMatPos A) : SingularAssociator.Mat RatQI m n :=
  fun i j => toQ (A i j) (hA i j)

private theorem toQM_eq_iff {m n : Nat} {A B : QMat m n} (hA : qMatPos A) (hB : qMatPos B) :
    toQM A hA = toQM B hB ↔ qMatEq A B := by
  constructor
  · intro h i j; exact (toQ_eq_iff (hA i j) (hB i j)).mp (congrFun (congrFun h i) j)
  · intro h; funext i j; exact (toQ_eq_iff (hA i j) (hB i j)).mpr (h i j)

private theorem qMatZero_pos (m n : Nat) : qMatPos (matZero qiOps m n) := fun _ _ => Int.zero_lt_one
private theorem qMatId_pos (n : Nat) : qMatPos (matId qiOps n) := fun i j => by unfold matId; split <;> exact Int.zero_lt_one
private theorem qMatAdd_pos {m n : Nat} {A B : QMat m n} (hA : qMatPos A) (hB : qMatPos B) : qMatPos (matAdd qiOps A B) :=
  fun i j => qiAdd_pos (hA i j) (hB i j)
private theorem qMatSub_pos {m n : Nat} {A B : QMat m n} (hA : qMatPos A) (hB : qMatPos B) : qMatPos (matSub qiOps A B) :=
  fun i j => qiSub_pos (hA i j) (hB i j)
private theorem qMatMul_pos {m k n : Nat} {A : QMat m k} {B : QMat k n} (hA : qMatPos A) (hB : qMatPos B) : qMatPos (matMul qiOps A B) :=
  fun i j => finSum_qi_pos k _ (fun t => qiMul_pos (hA i t) (hB t j))
private theorem qB2Mul_pos {c d : Nat} {X Y : Block2 QI c d} (hX : qB2Pos X) (hY : qB2Pos Y) : qB2Pos (b2Mul qiOps X Y) :=
  ⟨qMatAdd_pos (qMatMul_pos hX.1 hY.1) (qMatMul_pos hX.2.1 hY.2.2.1),
   qMatAdd_pos (qMatMul_pos hX.1 hY.2.1) (qMatMul_pos hX.2.1 hY.2.2.2),
   qMatAdd_pos (qMatMul_pos hX.2.2.1 hY.1) (qMatMul_pos hX.2.2.2 hY.2.2.1),
   qMatAdd_pos (qMatMul_pos hX.2.2.1 hY.2.1) (qMatMul_pos hX.2.2.2 hY.2.2.2)⟩
private theorem qRowB2Mul_pos {a c d : Nat} {Y : Row2 QI a c d} {X : Block2 QI c d}
    (hY : qMatPos Y.1 ∧ qMatPos Y.2) (hX : qB2Pos X) : qMatPos (rowB2Mul qiOps Y X).1 ∧ qMatPos (rowB2Mul qiOps Y X).2 :=
  ⟨qMatAdd_pos (qMatMul_pos hY.1 hX.1) (qMatMul_pos hY.2 hX.2.2.1),
   qMatAdd_pos (qMatMul_pos hY.1 hX.2.1) (qMatMul_pos hY.2 hX.2.2.2)⟩
private theorem qColB2Mul_pos {c d a : Nat} {X : Block2 QI c d} {Z : Col2 QI c d a}
    (hX : qB2Pos X) (hZ : qMatPos Z.1 ∧ qMatPos Z.2) : qMatPos (colB2Mul qiOps X Z).1 ∧ qMatPos (colB2Mul qiOps X Z).2 :=
  ⟨qMatAdd_pos (qMatMul_pos hX.1 hZ.1) (qMatMul_pos hX.2.1 hZ.2),
   qMatAdd_pos (qMatMul_pos hX.2.2.1 hZ.1) (qMatMul_pos hX.2.2.2 hZ.2)⟩
private theorem qRowColMul_pos {a c d : Nat} {Y : Row2 QI a c d} {Z : Col2 QI c d a}
    (hY : qMatPos Y.1 ∧ qMatPos Y.2) (hZ : qMatPos Z.1 ∧ qMatPos Z.2) : qMatPos (rowColMul qiOps Y Z) :=
  qMatAdd_pos (qMatMul_pos hY.1 hZ.1) (qMatMul_pos hY.2 hZ.2)
private theorem qSchurC_pos {a c d : Nat} {M : Block3 QI a c d} {Dp : QMat d d} (hM : qB3Pos M) (hDp : qMatPos Dp) :
    qMatPos (schurC qiOps M Dp) :=
  qMatSub_pos hM.2.2.2.2.1 (qMatMul_pos hM.2.2.2.2.2.1 (qMatMul_pos hDp hM.2.2.2.2.2.2.2.1))
private theorem qDarkCrossU_pos {a c d : Nat} {M : Block3 QI a c d} {Dp : QMat d d} (hM : qB3Pos M) (hDp : qMatPos Dp) :
    qMatPos (darkCrossU qiOps M Dp) :=
  qMatMul_pos hM.2.2.2.2.2.1 (qMatSub_pos (qMatId_pos d) (qMatMul_pos hDp hM.2.2.2.2.2.2.2.2))
private theorem qDarkCrossV_pos {a c d : Nat} {M : Block3 QI a c d} {Dp : QMat d d} (hM : qB3Pos M) (hDp : qMatPos Dp) :
    qMatPos (darkCrossV qiOps M Dp) :=
  qMatMul_pos (qMatSub_pos (qMatId_pos d) (qMatMul_pos hM.2.2.2.2.2.2.2.2 hDp)) hM.2.2.2.2.2.2.2.1
private theorem qSchurAssoc_pos {a c d : Nat} {M : Block3 QI a c d} {Dp : QMat d d} {Cpp : QMat c c} {BBp : Block2 QI c d}
    (hM : qB3Pos M) (hDp : qMatPos Dp) (hCp : qMatPos Cpp) (hBp : qB2Pos BBp) : qMatPos (schurAssoc qiOps M Dp Cpp BBp) := by
  unfold schurAssoc
  refine qMatSub_pos (qMatSub_pos (qMatSub_pos hM.1 (qMatMul_pos hM.2.2.1 (qMatMul_pos hDp hM.2.2.2.2.2.2.1)))
    (qMatMul_pos (qMatSub_pos hM.2.1 (qMatMul_pos hM.2.2.1 (qMatMul_pos hDp hM.2.2.2.2.2.2.2.1)))
      (qMatMul_pos hCp (qMatSub_pos hM.2.2.2.1 (qMatMul_pos hM.2.2.2.2.2.1 (qMatMul_pos hDp hM.2.2.2.2.2.2.1))))))
    (qMatSub_pos hM.1 (qRowColMul_pos (qRowB2Mul_pos ⟨hM.2.1, hM.2.2.1⟩ hBp) ⟨hM.2.2.2.1, hM.2.2.2.2.2.2.1⟩))
private theorem qClosedAssoc_pos {a c d : Nat} {M : Block3 QI a c d} {Dp : QMat d d} {Cpp : QMat c c}
    {Y : Row2 QI a c d} {Z : Col2 QI c d a} (hM : qB3Pos M) (hDp : qMatPos Dp) (hCp : qMatPos Cpp)
    (hY : qMatPos Y.1 ∧ qMatPos Y.2) (hZ : qMatPos Z.1 ∧ qMatPos Z.2) : qMatPos (closedAssoc qiOps M Dp Cpp Y Z) := by
  unfold closedAssoc
  have hLpos : qB2Pos ((matId qiOps c, matMul qiOps M.2.1.2.2 Dp), (matZero qiOps d c, matId qiOps d)) :=
    ⟨qMatId_pos c, qMatMul_pos hM.2.2.2.2.2.1 hDp, qMatZero_pos d c, qMatId_pos d⟩
  have hRpos : qB2Pos ((matId qiOps c, matZero qiOps c d), (matMul qiOps Dp M.2.2.2.1, matId qiOps d)) :=
    ⟨qMatId_pos c, qMatZero_pos c d, qMatMul_pos hDp hM.2.2.2.2.2.2.2.1, qMatId_pos d⟩
  have hYt := qRowB2Mul_pos hY hLpos
  have hZt := qColB2Mul_pos hRpos hZ
  have hCp' := qSchurC_pos hM hDp
  have hU := qDarkCrossU_pos hM hDp
  have hV := qDarkCrossV_pos hM hDp
  have hQC := qMatSub_pos (qMatId_pos c) (qMatMul_pos hCp' hCp)
  have hPC := qMatSub_pos (qMatId_pos c) (qMatMul_pos hCp hCp')
  exact qMatSub_pos
    (qMatAdd_pos (qMatMul_pos hYt.1 (qMatMul_pos (qMatMul_pos hQC hU) hZt.2))
      (qMatMul_pos hYt.2 (qMatMul_pos (qMatMul_pos hV hPC) hZt.1)))
    (qMatMul_pos hYt.2 (qMatMul_pos (qMatMul_pos hV (qMatMul_pos hCp hU)) hZt.2))

private theorem toQM_zero (m n : Nat) : toQM (matZero qiOps m n) (qMatZero_pos m n) = SingularAssociator.matZero RatQI m n := by
  funext i j; exact toQ_zero
private theorem toQM_id (n : Nat) : toQM (matId qiOps n) (qMatId_pos n) = SingularAssociator.matId RatQI n := by
  funext i j; simp only [toQM, matId, SingularAssociator.matId]; split
  · exact toQ_one
  · exact toQ_zero
private theorem toQM_add {m n : Nat} {A B : QMat m n} (hA : qMatPos A) (hB : qMatPos B) :
    toQM (matAdd qiOps A B) (qMatAdd_pos hA hB) = SingularAssociator.matAdd (toQM A hA) (toQM B hB) := by
  funext i j; exact toQ_add (hA i j) (hB i j)
private theorem toQM_sub {m n : Nat} {A B : QMat m n} (hA : qMatPos A) (hB : qMatPos B) :
    toQM (matSub qiOps A B) (qMatSub_pos hA hB) = SingularAssociator.matSub (toQM A hA) (toQM B hB) := by
  funext i j; exact toQ_sub (hA i j) (hB i j)
private theorem toQM_mul {m k n : Nat} {A : QMat m k} {B : QMat k n} (hA : qMatPos A) (hB : qMatPos B) :
    toQM (matMul qiOps A B) (qMatMul_pos hA hB) = SingularAssociator.matMul (toQM A hA) (toQM B hB) := by
  funext i j
  refine (toQ_finSum k _ (fun t => qiMul_pos (hA i t) (hB t j))).trans ?_
  exact congrArg (SingularAssociator.finSumF (F := RatQI)) (funext fun t => toQ_mul (hA i t) (hB t j))

private def toQB2 {c d : Nat} (X : Block2 QI c d) (hX : qB2Pos X) : SingularAssociator.Block2Mat RatQI c d :=
  ⟨toQM X.1.1 hX.1, toQM X.1.2 hX.2.1, toQM X.2.1 hX.2.2.1, toQM X.2.2 hX.2.2.2⟩
private def toQR2 {a c d : Nat} (Y : Row2 QI a c d) (hY : qMatPos Y.1 ∧ qMatPos Y.2) : SingularAssociator.RowBlock2 RatQI a c d :=
  ⟨toQM Y.1 hY.1, toQM Y.2 hY.2⟩
private def toQC2 {c d a : Nat} (Z : Col2 QI c d a) (hZ : qMatPos Z.1 ∧ qMatPos Z.2) : SingularAssociator.ColBlock2 RatQI c d a :=
  ⟨toQM Z.1 hZ.1, toQM Z.2 hZ.2⟩
private def toQB3 {a c d : Nat} (M : Block3 QI a c d) (hM : qB3Pos M) : SingularAssociator.Block3Mat RatQI a c d :=
  ⟨toQM M.1.1 hM.1, toQM M.1.2.1 hM.2.1, toQM M.1.2.2 hM.2.2.1,
   toQM M.2.1.1 hM.2.2.2.1, toQM M.2.1.2.1 hM.2.2.2.2.1, toQM M.2.1.2.2 hM.2.2.2.2.2.1,
   toQM M.2.2.1 hM.2.2.2.2.2.2.1, toQM M.2.2.2.1 hM.2.2.2.2.2.2.2.1, toQM M.2.2.2.2 hM.2.2.2.2.2.2.2.2⟩

private theorem toQB2_mul {c d : Nat} {X Y : Block2 QI c d} (hX : qB2Pos X) (hY : qB2Pos Y) :
    toQB2 (b2Mul qiOps X Y) (qB2Mul_pos hX hY) = SingularAssociator.block2Mul (toQB2 X hX) (toQB2 Y hY) := by
  show SingularAssociator.Block2Mat.mk _ _ _ _ = SingularAssociator.Block2Mat.mk _ _ _ _
  congr 1
  · exact (toQM_add (qMatMul_pos hX.1 hY.1) (qMatMul_pos hX.2.1 hY.2.2.1)).trans
      (by rw [toQM_mul hX.1 hY.1, toQM_mul hX.2.1 hY.2.2.1]; rfl)
  · exact (toQM_add (qMatMul_pos hX.1 hY.2.1) (qMatMul_pos hX.2.1 hY.2.2.2)).trans
      (by rw [toQM_mul hX.1 hY.2.1, toQM_mul hX.2.1 hY.2.2.2]; rfl)
  · exact (toQM_add (qMatMul_pos hX.2.2.1 hY.1) (qMatMul_pos hX.2.2.2 hY.2.2.1)).trans
      (by rw [toQM_mul hX.2.2.1 hY.1, toQM_mul hX.2.2.2 hY.2.2.1]; rfl)
  · exact (toQM_add (qMatMul_pos hX.2.2.1 hY.2.1) (qMatMul_pos hX.2.2.2 hY.2.2.2)).trans
      (by rw [toQM_mul hX.2.2.1 hY.2.1, toQM_mul hX.2.2.2 hY.2.2.2]; rfl)
private theorem toQR2_mul {a c d : Nat} {Y : Row2 QI a c d} {X : Block2 QI c d}
    (hY : qMatPos Y.1 ∧ qMatPos Y.2) (hX : qB2Pos X) :
    toQR2 (rowB2Mul qiOps Y X) (qRowB2Mul_pos hY hX) = SingularAssociator.rowBlock2Mul (toQR2 Y hY) (toQB2 X hX) := by
  show SingularAssociator.RowBlock2.mk _ _ = SingularAssociator.RowBlock2.mk _ _
  congr 1
  · exact (toQM_add (qMatMul_pos hY.1 hX.1) (qMatMul_pos hY.2 hX.2.2.1)).trans
      (by rw [toQM_mul hY.1 hX.1, toQM_mul hY.2 hX.2.2.1]; rfl)
  · exact (toQM_add (qMatMul_pos hY.1 hX.2.1) (qMatMul_pos hY.2 hX.2.2.2)).trans
      (by rw [toQM_mul hY.1 hX.2.1, toQM_mul hY.2 hX.2.2.2]; rfl)
private theorem toQC2_mul {c d a : Nat} {X : Block2 QI c d} {Z : Col2 QI c d a}
    (hX : qB2Pos X) (hZ : qMatPos Z.1 ∧ qMatPos Z.2) :
    toQC2 (colB2Mul qiOps X Z) (qColB2Mul_pos hX hZ) = SingularAssociator.colBlock2Mul (toQB2 X hX) (toQC2 Z hZ) := by
  show SingularAssociator.ColBlock2.mk _ _ = SingularAssociator.ColBlock2.mk _ _
  congr 1
  · exact (toQM_add (qMatMul_pos hX.1 hZ.1) (qMatMul_pos hX.2.1 hZ.2)).trans
      (by rw [toQM_mul hX.1 hZ.1, toQM_mul hX.2.1 hZ.2]; rfl)
  · exact (toQM_add (qMatMul_pos hX.2.2.1 hZ.1) (qMatMul_pos hX.2.2.2 hZ.2)).trans
      (by rw [toQM_mul hX.2.2.1 hZ.1, toQM_mul hX.2.2.2 hZ.2]; rfl)
private theorem toQM_rowColMul {a c d : Nat} {Y : Row2 QI a c d} {Z : Col2 QI c d a}
    (hY : qMatPos Y.1 ∧ qMatPos Y.2) (hZ : qMatPos Z.1 ∧ qMatPos Z.2) :
    toQM (rowColMul qiOps Y Z) (qRowColMul_pos hY hZ) = SingularAssociator.rowColMul (toQR2 Y hY) (toQC2 Z hZ) :=
  (toQM_add (qMatMul_pos hY.1 hZ.1) (qMatMul_pos hY.2 hZ.2)).trans
    (by rw [toQM_mul hY.1 hZ.1, toQM_mul hY.2 hZ.2]; rfl)
private theorem toQM_qSchurC {a c d : Nat} {M : Block3 QI a c d} {Dp : QMat d d} (hM : qB3Pos M) (hDp : qMatPos Dp) :
    toQM (schurC qiOps M Dp) (qSchurC_pos hM hDp) = SingularAssociator.schurC (toQB3 M hM) (toQM Dp hDp) :=
  (toQM_sub hM.2.2.2.2.1 (qMatMul_pos hM.2.2.2.2.2.1 (qMatMul_pos hDp hM.2.2.2.2.2.2.2.1))).trans
    (by rw [toQM_mul hM.2.2.2.2.2.1 (qMatMul_pos hDp hM.2.2.2.2.2.2.2.1), toQM_mul hDp hM.2.2.2.2.2.2.2.1]; rfl)
private theorem toQM_qU {a c d : Nat} {M : Block3 QI a c d} {Dp : QMat d d} (hM : qB3Pos M) (hDp : qMatPos Dp) :
    toQM (darkCrossU qiOps M Dp) (qDarkCrossU_pos hM hDp) = SingularAssociator.darkCrossU (toQB3 M hM) (toQM Dp hDp) :=
  (toQM_mul hM.2.2.2.2.2.1 (qMatSub_pos (qMatId_pos d) (qMatMul_pos hDp hM.2.2.2.2.2.2.2.2))).trans
    (by rw [toQM_sub (qMatId_pos d) (qMatMul_pos hDp hM.2.2.2.2.2.2.2.2), toQM_id, toQM_mul hDp hM.2.2.2.2.2.2.2.2]; rfl)
private theorem toQM_qV {a c d : Nat} {M : Block3 QI a c d} {Dp : QMat d d} (hM : qB3Pos M) (hDp : qMatPos Dp) :
    toQM (darkCrossV qiOps M Dp) (qDarkCrossV_pos hM hDp) = SingularAssociator.darkCrossV (toQB3 M hM) (toQM Dp hDp) :=
  (toQM_mul (qMatSub_pos (qMatId_pos d) (qMatMul_pos hM.2.2.2.2.2.2.2.2 hDp)) hM.2.2.2.2.2.2.2.1).trans
    (by rw [toQM_sub (qMatId_pos d) (qMatMul_pos hM.2.2.2.2.2.2.2.2 hDp), toQM_id, toQM_mul hM.2.2.2.2.2.2.2.2 hDp]; rfl)

theorem qi_singular_schur_associator {a c d : Nat} (M : Block3 QI a c d) (Dp : QMat d d) (Cpp : QMat c c)
    (BBp : Block2 QI c d) (Y : Row2 QI a c d) (Z : Col2 QI c d a)
    (hMp : qB3Pos M) (hDp : qMatPos Dp) (hCp : qMatPos Cpp) (hBp : qB2Pos BBp) (hYp : qMatPos Y.1 ∧ qMatPos Y.2) (hZp : qMatPos Z.1 ∧ qMatPos Z.2)
    (hD1 : qMatEq (matMul qiOps M.2.2.2.2 (matMul qiOps Dp M.2.2.2.2)) M.2.2.2.2)
    (hD2 : qMatEq (matMul qiOps Dp (matMul qiOps M.2.2.2.2 Dp)) Dp)
    (hC1 : qMatEq (matMul qiOps (schurC qiOps M Dp) (matMul qiOps Cpp (schurC qiOps M Dp))) (schurC qiOps M Dp))
    (hBB : qB2Eq (b2Mul qiOps (blockBB M) (b2Mul qiOps BBp (blockBB M))) (blockBB M))
    (hL : qMatEq M.1.2.1 (rowB2Mul qiOps Y (blockBB M)).1 ∧ qMatEq M.1.2.2 (rowB2Mul qiOps Y (blockBB M)).2)
    (hR : qMatEq M.2.1.1 (colB2Mul qiOps (blockBB M) Z).1 ∧ qMatEq M.2.2.1 (colB2Mul qiOps (blockBB M) Z).2) :
    qMatEq (schurAssoc qiOps M Dp Cpp BBp) (closedAssoc qiOps M Dp Cpp Y Z) ∧
    (qMatEq (darkCrossU qiOps M Dp) (matZero qiOps c d) ∧ qMatEq (darkCrossV qiOps M Dp) (matZero qiOps d c) →
      qMatEq (schurAssoc qiOps M Dp Cpp BBp) (matZero qiOps a a)) := by
  have hBBp : qB2Pos (blockBB M) := ⟨hMp.2.2.2.2.1, hMp.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.1, hMp.2.2.2.2.2.2.2.2⟩
  have hD1' : SingularAssociator.matMul (toQB3 M hMp).DD (SingularAssociator.matMul (toQM Dp hDp) (toQB3 M hMp).DD) = (toQB3 M hMp).DD := by
    change SingularAssociator.matMul (toQM M.2.2.2.2 hMp.2.2.2.2.2.2.2.2)
      (SingularAssociator.matMul (toQM Dp hDp) (toQM M.2.2.2.2 hMp.2.2.2.2.2.2.2.2)) = toQM M.2.2.2.2 hMp.2.2.2.2.2.2.2.2
    rw [← toQM_mul, ← toQM_mul]; exact (toQM_eq_iff _ _).mpr hD1
  have hD2' : SingularAssociator.matMul (toQM Dp hDp) (SingularAssociator.matMul (toQB3 M hMp).DD (toQM Dp hDp)) = toQM Dp hDp := by
    change SingularAssociator.matMul (toQM Dp hDp)
      (SingularAssociator.matMul (toQM M.2.2.2.2 hMp.2.2.2.2.2.2.2.2) (toQM Dp hDp)) = toQM Dp hDp
    rw [← toQM_mul, ← toQM_mul]; exact (toQM_eq_iff _ _).mpr hD2
  have hC1' : SingularAssociator.matMul (SingularAssociator.schurC (toQB3 M hMp) (toQM Dp hDp))
      (SingularAssociator.matMul (toQM Cpp hCp) (SingularAssociator.schurC (toQB3 M hMp) (toQM Dp hDp))) =
      SingularAssociator.schurC (toQB3 M hMp) (toQM Dp hDp) := by
    rw [← toQM_qSchurC, ← toQM_mul, ← toQM_mul]; exact (toQM_eq_iff _ _).mpr hC1
  have hBB' : SingularAssociator.block2Mul (SingularAssociator.blockBB (toQB3 M hMp))
      (SingularAssociator.block2Mul (toQB2 BBp hBp) (SingularAssociator.blockBB (toQB3 M hMp))) =
      SingularAssociator.blockBB (toQB3 M hMp) := by
    have hbb0 : SingularAssociator.blockBB (toQB3 M hMp) = toQB2 (blockBB M) hBBp := rfl
    rw [hbb0, ← toQB2_mul, ← toQB2_mul]
    unfold toQB2; congr 1
    · exact (toQM_eq_iff _ _).mpr hBB.1
    · exact (toQM_eq_iff _ _).mpr hBB.2.1
    · exact (toQM_eq_iff _ _).mpr hBB.2.2.1
    · exact (toQM_eq_iff _ _).mpr hBB.2.2.2
  have hL' : SingularAssociator.blockAB (toQB3 M hMp) =
      SingularAssociator.rowBlock2Mul (toQR2 Y hYp) (SingularAssociator.blockBB (toQB3 M hMp)) := by
    have hbb0 : SingularAssociator.blockBB (toQB3 M hMp) = toQB2 (blockBB M) hBBp := rfl
    rw [hbb0, ← toQR2_mul]
    unfold SingularAssociator.blockAB toQB3 toQR2; dsimp only; congr 1
    · exact (toQM_eq_iff _ _).mpr hL.1
    · exact (toQM_eq_iff _ _).mpr hL.2
  have hR' : SingularAssociator.blockBA (toQB3 M hMp) =
      SingularAssociator.colBlock2Mul (SingularAssociator.blockBB (toQB3 M hMp)) (toQC2 Z hZp) := by
    have hbb0 : SingularAssociator.blockBB (toQB3 M hMp) = toQB2 (blockBB M) hBBp := rfl
    rw [hbb0, ← toQC2_mul]
    unfold SingularAssociator.blockBA toQB3 toQC2; dsimp only; congr 1
    · exact (toQM_eq_iff _ _).mpr hR.1
    · exact (toQM_eq_iff _ _).mpr hR.2
  have hLHS : toQM (schurAssoc qiOps M Dp Cpp BBp) (qSchurAssoc_pos hMp hDp hCp hBp) =
      SingularAssociator.schurAssociator (toQB3 M hMp) (toQM Dp hDp) (toQM Cpp hCp) (toQB2 BBp hBp) := by
    have hABp : qMatPos (M.1.2.1, M.1.2.2).1 ∧ qMatPos (M.1.2.1, M.1.2.2).2 := ⟨hMp.2.1, hMp.2.2.1⟩
    have hBAp : qMatPos (M.2.1.1, M.2.2.1).1 ∧ qMatPos (M.2.1.1, M.2.2.1).2 := ⟨hMp.2.2.2.1, hMp.2.2.2.2.2.2.1⟩
    have h1 := toQM_sub (qMatSub_pos (qMatSub_pos hMp.1 (qMatMul_pos hMp.2.2.1 (qMatMul_pos hDp hMp.2.2.2.2.2.2.1)))
        (qMatMul_pos (qMatSub_pos hMp.2.1 (qMatMul_pos hMp.2.2.1 (qMatMul_pos hDp hMp.2.2.2.2.2.2.2.1)))
          (qMatMul_pos hCp (qMatSub_pos hMp.2.2.2.1 (qMatMul_pos hMp.2.2.2.2.2.1 (qMatMul_pos hDp hMp.2.2.2.2.2.2.1))))))
      (qMatSub_pos hMp.1 (qRowColMul_pos (qRowB2Mul_pos hABp hBp) hBAp))
    refine h1.trans ?_
    rw [toQM_sub (qMatSub_pos hMp.1 (qMatMul_pos hMp.2.2.1 (qMatMul_pos hDp hMp.2.2.2.2.2.2.1)))
          (qMatMul_pos (qMatSub_pos hMp.2.1 (qMatMul_pos hMp.2.2.1 (qMatMul_pos hDp hMp.2.2.2.2.2.2.2.1)))
            (qMatMul_pos hCp (qMatSub_pos hMp.2.2.2.1 (qMatMul_pos hMp.2.2.2.2.2.1 (qMatMul_pos hDp hMp.2.2.2.2.2.2.1))))),
      toQM_sub hMp.1 (qMatMul_pos hMp.2.2.1 (qMatMul_pos hDp hMp.2.2.2.2.2.2.1)),
      toQM_sub hMp.1 (qRowColMul_pos (qRowB2Mul_pos hABp hBp) hBAp),
      toQM_rowColMul (qRowB2Mul_pos hABp hBp) hBAp, toQR2_mul hABp hBp,
      toQM_mul hMp.2.2.1 (qMatMul_pos hDp hMp.2.2.2.2.2.2.1), toQM_mul hDp hMp.2.2.2.2.2.2.1,
      toQM_mul (qMatSub_pos hMp.2.1 (qMatMul_pos hMp.2.2.1 (qMatMul_pos hDp hMp.2.2.2.2.2.2.2.1)))
        (qMatMul_pos hCp (qMatSub_pos hMp.2.2.2.1 (qMatMul_pos hMp.2.2.2.2.2.1 (qMatMul_pos hDp hMp.2.2.2.2.2.2.1)))),
      toQM_mul hCp (qMatSub_pos hMp.2.2.2.1 (qMatMul_pos hMp.2.2.2.2.2.1 (qMatMul_pos hDp hMp.2.2.2.2.2.2.1))),
      toQM_sub hMp.2.1 (qMatMul_pos hMp.2.2.1 (qMatMul_pos hDp hMp.2.2.2.2.2.2.2.1)),
      toQM_sub hMp.2.2.2.1 (qMatMul_pos hMp.2.2.2.2.2.1 (qMatMul_pos hDp hMp.2.2.2.2.2.2.1)),
      toQM_mul hMp.2.2.1 (qMatMul_pos hDp hMp.2.2.2.2.2.2.2.1), toQM_mul hDp hMp.2.2.2.2.2.2.2.1,
      toQM_mul hMp.2.2.2.2.2.1 (qMatMul_pos hDp hMp.2.2.2.2.2.2.1), toQM_mul hDp hMp.2.2.2.2.2.2.1]
    rfl
  constructor
  · have hc := SingularAssociator.ratqi_singular_schur_associator_closed_form
      (toQB3 M hMp) (toQM Dp hDp) (toQM Cpp hCp) (toQB2 BBp hBp) (toQR2 Y hYp) (toQC2 Z hZp)
      hD1' hD2' hC1' hBB' hL' hR'
    apply (toQM_eq_iff (qSchurAssoc_pos hMp hDp hCp hBp) (qClosedAssoc_pos hMp hDp hCp hYp hZp)).mp
    rw [hLHS, hc]
    have hLmatPos : qB2Pos ((matId qiOps c, matMul qiOps M.2.1.2.2 Dp), (matZero qiOps d c, matId qiOps d)) :=
      ⟨qMatId_pos c, qMatMul_pos hMp.2.2.2.2.2.1 hDp, qMatZero_pos d c, qMatId_pos d⟩
    have hRmatPos : qB2Pos ((matId qiOps c, matZero qiOps c d), (matMul qiOps Dp M.2.2.2.1, matId qiOps d)) :=
      ⟨qMatId_pos c, qMatZero_pos c d, qMatMul_pos hDp hMp.2.2.2.2.2.2.2.1, qMatId_pos d⟩
    have hLmat : toQB2 ((matId qiOps c, matMul qiOps M.2.1.2.2 Dp), (matZero qiOps d c, matId qiOps d)) hLmatPos =
        SingularAssociator.triLInv (toQB3 M hMp) (toQM Dp hDp) := by
      show SingularAssociator.Block2Mat.mk _ _ _ _ = SingularAssociator.Block2Mat.mk _ _ _ _
      congr 1
      · exact toQM_id c
      · exact toQM_mul hMp.2.2.2.2.2.1 hDp
      · exact toQM_id d
    have hRmat : toQB2 ((matId qiOps c, matZero qiOps c d), (matMul qiOps Dp M.2.2.2.1, matId qiOps d)) hRmatPos =
        SingularAssociator.triRInv (toQB3 M hMp) (toQM Dp hDp) := by
      show SingularAssociator.Block2Mat.mk _ _ _ _ = SingularAssociator.Block2Mat.mk _ _ _ _
      congr 1
      · exact toQM_id c
      · exact toQM_mul hDp hMp.2.2.2.2.2.2.2.1
      · exact toQM_id d
    have hYt : toQR2 (rowB2Mul qiOps Y ((matId qiOps c, matMul qiOps M.2.1.2.2 Dp), (matZero qiOps d c, matId qiOps d)))
        (qRowB2Mul_pos hYp hLmatPos) =
        SingularAssociator.rowBlock2Mul (toQR2 Y hYp) (SingularAssociator.triLInv (toQB3 M hMp) (toQM Dp hDp)) := by
      rw [toQR2_mul hYp hLmatPos, hLmat]
    have hZt : toQC2 (colB2Mul qiOps ((matId qiOps c, matZero qiOps c d), (matMul qiOps Dp M.2.2.2.1, matId qiOps d)) Z)
        (qColB2Mul_pos hRmatPos hZp) =
        SingularAssociator.colBlock2Mul (SingularAssociator.triRInv (toQB3 M hMp) (toQM Dp hDp)) (toQC2 Z hZp) := by
      rw [toQC2_mul hRmatPos hZp, hRmat]
    have hYtP := qRowB2Mul_pos hYp hLmatPos
    have hZtP := qColB2Mul_pos hRmatPos hZp
    have hYt1 : toQM (rowB2Mul qiOps Y ((matId qiOps c, matMul qiOps M.2.1.2.2 Dp), (matZero qiOps d c, matId qiOps d))).1 hYtP.1 =
        (SingularAssociator.rowBlock2Mul (toQR2 Y hYp) (SingularAssociator.triLInv (toQB3 M hMp) (toQM Dp hDp))).L := congrArg (·.L) hYt
    have hYt2 : toQM (rowB2Mul qiOps Y ((matId qiOps c, matMul qiOps M.2.1.2.2 Dp), (matZero qiOps d c, matId qiOps d))).2 hYtP.2 =
        (SingularAssociator.rowBlock2Mul (toQR2 Y hYp) (SingularAssociator.triLInv (toQB3 M hMp) (toQM Dp hDp))).R := congrArg (·.R) hYt
    have hZt1 : toQM (colB2Mul qiOps ((matId qiOps c, matZero qiOps c d), (matMul qiOps Dp M.2.2.2.1, matId qiOps d)) Z).1 hZtP.1 =
        (SingularAssociator.colBlock2Mul (SingularAssociator.triRInv (toQB3 M hMp) (toQM Dp hDp)) (toQC2 Z hZp)).T := congrArg (·.T) hZt
    have hZt2 : toQM (colB2Mul qiOps ((matId qiOps c, matZero qiOps c d), (matMul qiOps Dp M.2.2.2.1, matId qiOps d)) Z).2 hZtP.2 =
        (SingularAssociator.colBlock2Mul (SingularAssociator.triRInv (toQB3 M hMp) (toQM Dp hDp)) (toQC2 Z hZp)).B := congrArg (·.B) hZt
    have hCpP := qSchurC_pos hMp hDp
    have hUP := qDarkCrossU_pos hMp hDp
    have hVP := qDarkCrossV_pos hMp hDp
    have hQCP := qMatSub_pos (qMatId_pos c) (qMatMul_pos hCpP hCp)
    have hPCP := qMatSub_pos (qMatId_pos c) (qMatMul_pos hCp hCpP)
    symm
    refine (toQM_sub (qMatAdd_pos (qMatMul_pos hYtP.1 (qMatMul_pos (qMatMul_pos hQCP hUP) hZtP.2))
        (qMatMul_pos hYtP.2 (qMatMul_pos (qMatMul_pos hVP hPCP) hZtP.1)))
      (qMatMul_pos hYtP.2 (qMatMul_pos (qMatMul_pos hVP (qMatMul_pos hCp hUP)) hZtP.2))).trans ?_
    rw [toQM_add (qMatMul_pos hYtP.1 (qMatMul_pos (qMatMul_pos hQCP hUP) hZtP.2))
          (qMatMul_pos hYtP.2 (qMatMul_pos (qMatMul_pos hVP hPCP) hZtP.1)),
      toQM_mul hYtP.1 (qMatMul_pos (qMatMul_pos hQCP hUP) hZtP.2),
      toQM_mul (qMatMul_pos hQCP hUP) hZtP.2, toQM_mul hQCP hUP,
      toQM_mul hYtP.2 (qMatMul_pos (qMatMul_pos hVP hPCP) hZtP.1),
      toQM_mul (qMatMul_pos hVP hPCP) hZtP.1, toQM_mul hVP hPCP,
      toQM_mul hYtP.2 (qMatMul_pos (qMatMul_pos hVP (qMatMul_pos hCp hUP)) hZtP.2),
      toQM_mul (qMatMul_pos hVP (qMatMul_pos hCp hUP)) hZtP.2,
      toQM_mul hVP (qMatMul_pos hCp hUP), toQM_mul hCp hUP,
      toQM_sub (qMatId_pos c) (qMatMul_pos hCpP hCp),
      toQM_sub (qMatId_pos c) (qMatMul_pos hCp hCpP),
      toQM_id c, toQM_mul hCpP hCp, toQM_mul hCp hCpP,
      toQM_qSchurC hMp hDp, toQM_qU hMp hDp, toQM_qV hMp hDp,
      hYt1, hYt2, hZt1, hZt2]
  · rintro ⟨hU, hV⟩
    have hNoCross : SingularAssociator.DarkCrossZero (toQB3 M hMp) (toQM Dp hDp) := by
      constructor
      · rw [← toQM_qU, ← toQM_zero]; exact (toQM_eq_iff _ _).mpr hU
      · rw [← toQM_qV, ← toQM_zero]; exact (toQM_eq_iff _ _).mpr hV
    have hz := SingularAssociator.singular_schur_associator_zero_of_no_dark_cross
      (toQB3 M hMp) (toQM Dp hDp) (toQM Cpp hCp) (toQB2 BBp hBp) (toQR2 Y hYp) (toQC2 Z hZp)
      hD1' hD2' hC1' hBB' hL' hR' hNoCross
    apply (toQM_eq_iff (qSchurAssoc_pos hMp hDp hCp hBp) (qMatZero_pos a a)).mp
    rw [hLHS, hz, toQM_zero]

theorem singular_herm_schur_congruence {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D Dp : ZMat k k)
    (hD : zHerm D) (hDp : zHerm Dp) (hRange : matMul ziOps D (matMul ziOps Dp (zConjT B)) = zConjT B) (x : ZVec m) (y : ZVec k) :
    blockQuad A B D x y = ziAdd (zQuad (singSchur A B Dp) x) (zQuad D (zVecAdd y (zMatVec (matMul ziOps Dp (zConjT B)) x))) := by
  have hD' : IsHermitian (toGM D) := (zHerm_iff D).mp hD
  have hDp' : IsHermitian (toGM Dp) := (zHerm_iff Dp).mp hDp
  have hR' : gMatMul (toGM D) (gMatMul (toGM Dp) (gConjTrans (toGM B))) = gConjTrans (toGM B) := by
    rw [← toGM_conjT, ← toGM_mul, ← toGM_mul, hRange]
  have hc := SingularAssociator.singular_herm_schur_congruence ⟨toGM A, toGM B, toGM D⟩ (toGM Dp) hD' hDp' hR' (toGV x) (toGV y)
  apply toG_inj
  rw [toG_blockQuad, toG_add, toG_quad, toGM_singSchur, toG_quad, toGV_add, toGV_matVec, toGM_mul, toGM_conjT, gMatVecMul_mul]
  exact hc

theorem singular_herm_schur_psd_and_dark_correction {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D Dp : ZMat k k)
    (hA : zHerm A) (hDp : zHerm Dp) (hDpsd : zPSD D) (hDpRefl : matMul ziOps Dp (matMul ziOps D Dp) = Dp)
    (hRange : matMul ziOps D (matMul ziOps Dp (zConjT B)) = zConjT B) :
    (blockPSD A B D ↔ zPSD (singSchur A B Dp)) ∧ zPSD (darkCorr B Dp) := by
  have hDpsd' : IsHermIntPSD (toGM D) := (zPSD_iff D).mp hDpsd
  have hDp' : IsHermitian (toGM Dp) := (zHerm_iff Dp).mp hDp
  have hRefl' : gMatMul (toGM Dp) (gMatMul (toGM D) (toGM Dp)) = toGM Dp := by
    rw [← toGM_mul, ← toGM_mul, hDpRefl]
  have hR' : gMatMul (toGM D) (gMatMul (toGM Dp) (gConjTrans (toGM B))) = gConjTrans (toGM B) := by
    rw [← toGM_conjT, ← toGM_mul, ← toGM_mul, hRange]
  have hs := SingularAssociator.singular_herm_schur_psd_and_dark_correction ⟨toGM A, toGM B, toGM D⟩ (toGM Dp)
    ⟨(zHerm_iff A).mp hA, hDpsd'.1⟩ hDp' hDpsd' hRefl' hR'
  refine ⟨?_, (zPSD_iff _).mpr (by rw [toGM_darkCorr]; exact hs.2)⟩
  rw [blockPSD_iff, zPSD_iff, toGM_singSchur]; exact hs.1

theorem dark_mode_berry_leakage_witness_4x4 :
    ∃ (M : Block3 ZI 2 1 1) (Dp : ZMat 1 1) (Cpp : ZMat 1 1) (BBp : Block2 ZI 1 1) (Y : Row2 ZI 2 1 1) (Z : Col2 ZI 1 1 2),
      let MBB := blockBB M; let assoc := schurAssoc ziOps M Dp Cpp BBp
      zHerm M.1.1 ∧ zHerm M.2.1.2.1 ∧ zHerm M.2.2.2.2 ∧ M.2.1.1 = zConjT M.1.2.1 ∧ M.2.2.1 = zConjT M.1.2.2 ∧ M.2.2.2.1 = zConjT M.2.1.2.2 ∧
      matMul ziOps M.2.2.2.2 (matMul ziOps Dp M.2.2.2.2) = M.2.2.2.2 ∧ matMul ziOps Dp (matMul ziOps M.2.2.2.2 Dp) = Dp ∧
      matMul ziOps (schurC ziOps M Dp) (matMul ziOps Cpp (schurC ziOps M Dp)) = schurC ziOps M Dp ∧
      b2Mul ziOps MBB (b2Mul ziOps BBp MBB) = MBB ∧ (M.1.2.1, M.1.2.2) = rowB2Mul ziOps Y MBB ∧ (M.2.1.1, M.2.2.1) = colB2Mul ziOps MBB Z ∧
      darkCrossU ziOps M Dp 0 0 ≠ (0, 0) ∧ darkCrossV ziOps M Dp 0 0 ≠ (0, 0) ∧ assoc = closedAssoc ziOps M Dp Cpp Y Z ∧
      metricRe assoc 0 0 = 0 ∧ metricRe assoc 0 1 = 0 ∧ metricRe assoc 1 1 = 0 ∧ berryOmega assoc 0 1 = -2 := by
  let AA : ZMat 2 2 := fun i j => if i = j then (2, 0) else (0, 0)
  let AC : ZMat 2 1 := fun i _ => if i = 0 then (1, 0) else (0, 0)
  let AD : ZMat 2 1 := fun i _ => if i = 1 then (0, 1) else (0, 0)
  let CA : ZMat 1 2 := fun _ j => if j = 0 then (1, 0) else (0, 0)
  let CC : ZMat 1 1 := fun _ _ => (0, 0)
  let CD : ZMat 1 1 := fun _ _ => (1, 0)
  let DA : ZMat 1 2 := fun _ j => if j = 1 then (0, -1) else (0, 0)
  let DC : ZMat 1 1 := fun _ _ => (1, 0)
  let DD : ZMat 1 1 := fun _ _ => (0, 0)
  let M : Block3 ZI 2 1 1 := ((AA, AC, AD), (CA, CC, CD), (DA, DC, DD))
  let Dp : ZMat 1 1 := fun _ _ => (0, 0)
  let Cpp : ZMat 1 1 := fun _ _ => (0, 0)
  let BBp : Block2 ZI 1 1 := ((fun _ _ => (0, 0), fun _ _ => (1, 0)), (fun _ _ => (1, 0), fun _ _ => (0, 0)))
  let Y : Row2 ZI 2 1 1 := (AD, AC)
  let Z : Col2 ZI 1 1 2 := (DA, CA)
  refine ⟨M, Dp, Cpp, BBp, Y, Z, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
  · funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl
  · funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl
  · funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ => rfl
  · funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ => rfl
  · funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl
  · funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl
  · funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl
  · funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl
  · dsimp only [b2Mul, blockBB]
    congr 1 <;> congr 1 <;> (funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ => rfl)
  · dsimp only [rowB2Mul, blockBB]
    congr 1 <;> (funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ => rfl)
  · dsimp only [colB2Mul, blockBB]
    congr 1 <;> (funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ => rfl)
  · decide
  · decide
  · funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
  · decide
  · decide
  · decide
  · decide

/-! ### 4. Part B Proofs (Scaled LDLᵀ / LDL* + DD Soundness & Non-Vacuity / Sharpness) -/

private theorem rQuad_eq {n : Nat} (M : Mat Int n n) (x : Fin n → Int) :
    rQuad M x = CholeskyDD.quadFormInt M x := by
  unfold rQuad CholeskyDD.quadFormInt; rw [finSum_int_eq]; apply finSumInt_congr; intro i; exact finSum_int_eq n _
private theorem rLdlt_eq {n r : Nat} (L : Mat Int n r) (D : Fin r → Int) (i j : Fin n) :
    rLdlt L D i j = CholeskyDD.ldltMat L D i j := finSum_int_eq r _
private theorem rRes_eq {n r : Nat} (d : Int) (M : Mat Int n n) (L : Mat Int n r) (D : Fin r → Int) :
    rRes d M L D = CholeskyDD.choleskyResidual d M L D := by
  funext i j; unfold rRes CholeskyDD.choleskyResidual; rw [rLdlt_eq]
private theorem rOffAbs_eq {n : Nat} (R : Mat Int n n) (i : Fin n) :
    rOffAbs R i = CholeskyDD.offDiagAbsSum R i := finSum_int_eq n _
private theorem toGM_hLdlt {n r : Nat} (L : ZMat n r) (D : Fin r → Int) :
    toGM (hLdlt L D) = CholeskyDD.hermLdltMat (toGM L) D := by
  funext i j; exact finSum_zi_eq r _
private theorem toGM_hRes {n r : Nat} (d : Int) (M : ZMat n n) (L : ZMat n r) (D : Fin r → Int) :
    toGM (hRes d M L D) = CholeskyDD.hermCholeskyResidual d (toGM M) (toGM L) D := by
  unfold hRes CholeskyDD.hermCholeskyResidual; rw [toGM_sub, toGM_scale, toGM_hLdlt]
private theorem hOffL1_eq {n : Nat} (R : ZMat n n) (i : Fin n) :
    hOffL1 R i = CholeskyDD.hermOffDiagL1Sum (toGM R) i := finSum_int_eq n _
private theorem allFin_eq : (n : Nat) → (p : Fin n → Bool) → allFin n p = CholeskyDD.allFin n p
  | 0, _ => rfl
  | n + 1, p => by simp only [allFin, CholeskyDD.allFin]; rw [allFin_eq n]; rfl

theorem scaled_ldlt_dd_psd_sound {n r : Nat} (d : Int) (hd : 0 < d) (Z : Mat Int n n) (L : Mat Int n r) (D : Fin r → Int)
    (hSym : ∀ i j, Z i j = Z j i) (hDnn : ∀ k, 0 ≤ D k) (hDD : ∀ i, rOffAbs (rRes d Z L D) i ≤ rRes d Z L D i i) :
    ∀ x : Fin n → Int, 0 ≤ rQuad Z x := by
  intro x; rw [rQuad_eq]
  apply CholeskyDD.scaled_ldlt_dd_psd_sound d hd Z L D hSym hDnn
  intro i; have h := hDD i; rw [rOffAbs_eq, rRes_eq] at h; exact h

theorem cleared_ldlt_psd_sound {n r : Nat} (d : Int) (hd : 0 < d) (Z : Mat Int n n) (L : Mat Int n r) (D : Fin r → Int)
    (hDnn : ∀ k, 0 ≤ D k) (hEq : ∀ i j, d * Z i j = rLdlt L D i j) : ∀ x : Fin n → Int, 0 ≤ rQuad Z x := by
  have hSym : CholeskyDD.IsSymMat Z := by
    intro i j
    have h1 := hEq i j
    have h2 := hEq j i
    have hls : rLdlt L D i j = rLdlt L D j i := by
      unfold rLdlt; rw [finSum_int_eq, finSum_int_eq]
      apply finSumInt_congr; intro k; rw [Int.mul_comm (L i k) (L j k)]
    have heq : d * Z i j = d * Z j i := by omega
    exact Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hd) heq
  intro x; rw [rQuad_eq]
  apply CholeskyDD.cleared_ldlt_psd_sound d hd Z L D hSym hDnn
  intro i j; rw [← rLdlt_eq]; exact hEq i j

theorem cholesky_dd_psd_sound (n r : Nat) (d : Int) (Z : Mat Int n n) (L : Mat Int n r) (D : Fin r → Int)
    (hSym : ∀ i j, Z i j = Z j i) (hCheck : checkCholeskyDD n r d Z L D = true) : ∀ x : Fin n → Int, 0 ≤ rQuad Z x := by
  intro x; rw [rQuad_eq]
  apply CholeskyDD.cholesky_dd_psd_sound n r d Z L D hSym
  unfold checkCholeskyDD at hCheck
  unfold CholeskyDD.checkCholeskyDD
  rw [allFin_eq, allFin_eq] at hCheck
  have hr : (fun i => decide (rOffAbs (rRes d Z L D) i ≤ rRes d Z L D i i)) =
      (fun i => decide (CholeskyDD.offDiagAbsSum (CholeskyDD.choleskyResidual d Z L D) i ≤ CholeskyDD.choleskyResidual d Z L D i i)) := by
    funext i; rw [rOffAbs_eq, rRes_eq]
  rw [hr] at hCheck; exact hCheck

theorem herm_scaled_ldlt_dd_psd_sound {n r : Nat} (d : Int) (hd : 0 < d) (M : ZMat n n) (L : ZMat n r) (D : Fin r → Int)
    (hHerm : zHerm M) (hDnn : ∀ k, 0 ≤ D k) (hDD : ∀ i, hOffL1 (hRes d M L D) i ≤ (hRes d M L D i i).1) : zPSD M := by
  rw [zPSD_iff]
  apply CholeskyDD.herm_scaled_ldlt_dd_psd_sound d hd (toGM M) (toGM L) D ((zHerm_iff M).mp hHerm) hDnn
  intro i; have h := hDD i
  rw [hOffL1_eq, toGM_hRes] at h
  have hre : (hRes d M L D i i).1 = (CholeskyDD.hermCholeskyResidual d (toGM M) (toGM L) D i i).re :=
    congrArg GaussInt.re (congrFun (congrFun (toGM_hRes d M L D) i) i)
  rw [hre] at h; exact h

theorem herm_cholesky_dd_psd_sound (n r : Nat) (d : Int) (M : ZMat n n) (L : ZMat n r) (D : Fin r → Int)
    (hHerm : zHerm M) (hCheck : checkHermCholeskyDD n r d M L D = true) : zPSD M := by
  rw [zPSD_iff]
  apply CholeskyDD.herm_cholesky_dd_psd_sound n r d (toGM M) (toGM L) D ((zHerm_iff M).mp hHerm)
  unfold checkHermCholeskyDD at hCheck
  unfold CholeskyDD.checkHermCholeskyDD
  rw [allFin_eq, allFin_eq] at hCheck
  have hr : (fun i => decide (hOffL1 (hRes d M L D) i ≤ (hRes d M L D i i).1)) =
      (fun i => decide (CholeskyDD.hermOffDiagL1Sum (CholeskyDD.hermCholeskyResidual d (toGM M) (toGM L) D) i ≤
        (CholeskyDD.hermCholeskyResidual d (toGM M) (toGM L) D i i).re)) := by
    funext i; rw [hOffL1_eq, toGM_hRes]
    have hre : (hRes d M L D i i).1 = (CholeskyDD.hermCholeskyResidual d (toGM M) (toGM L) D i i).re :=
      congrArg GaussInt.re (congrFun (congrFun (toGM_hRes d M L D) i) i)
    rw [hre]
  rw [hr] at hCheck; exact hCheck

theorem cholesky_dd_nonvacuity_and_sharpness :
    (∃ Z L D, (∀ i j, Z i j = Z j i) ∧ Z 0 1 ≠ 0 ∧ L 1 0 ≠ 0 ∧ checkCholeskyDD 4 4 1 Z L D = true) ∧
    (∃ Z L D, (∀ i j, Z i j = Z j i) ∧ Z 0 1 ≠ 0 ∧ D 0 = 1 ∧ D 1 = 3 ∧ (∀ i j, rRes 2 Z L D i j = 0) ∧ checkCholeskyDD 2 2 2 Z L D = true) ∧
    (∃ M L D, zHerm M ∧ (M 0 1).2 ≠ 0 ∧ (L 1 0).2 ≠ 0 ∧ checkHermCholeskyDD 4 4 1 M L D = true) ∧
    (∃ Z L D x, (∀ i j, Z i j = Z j i) ∧ (∀ i, 0 < Z i i) ∧ checkCholeskyDD 4 4 1 Z L D = false ∧ rQuad Z x < 0) ∧
    (∃ M L D v, zHerm M ∧ (∀ i, 0 < (M i i).1) ∧ checkHermCholeskyDD 4 4 1 M L D = false ∧ (zQuad M v).1 < 0) := by
  let w4Z : Mat Int 4 4 := CholeskyDD.witnessReal4Z
  let w4L : Mat Int 4 4 := CholeskyDD.witnessReal4L
  let w2Z : Mat Int 2 2 := CholeskyDD.witnessReal2Z
  let w2L : Mat Int 2 2 := CholeskyDD.witnessReal2L
  let w2D : Fin 2 → Int := CholeskyDD.witnessReal2D
  let wH4M : ZMat 4 4 := fun i j => ofG (CholeskyDD.witnessHerm4M i j)
  let wH4L : ZMat 4 4 := fun i j => ofG (CholeskyDD.witnessHerm4L i j)
  let badZ : Mat Int 4 4 := fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 7 else w4Z i j
  let badX : Fin 4 → Int := fun i => if i = 0 then 1 else if i = 1 then -1 else 0
  let badM : ZMat 4 4 := fun i j => if i = 0 ∧ j = 1 then (2, 8) else if i = 1 ∧ j = 0 then (2, -8) else wH4M i j
  let badV : ZVec 4 := fun i => if i = 0 then (1, 0) else if i = 1 then (0, 1) else (0, 0)
  refine ⟨⟨w4Z, w4L, fun _ => 1, ?_, by decide, by decide, by decide⟩,
          ⟨w2Z, w2L, w2D, ?_, by decide, by decide, by decide, ?_, by decide⟩,
          ⟨wH4M, wH4L, fun _ => 1, ?_, by decide, by decide, by decide⟩,
          ⟨badZ, w4L, fun _ => 1, badX, ?_, ?_, by decide, by decide⟩,
          ⟨badM, wH4L, fun _ => 1, badV, ?_, ?_, by decide, by decide⟩⟩
  · intro i j; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  · intro i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
  · intro i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
  · funext i j; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  · intro i j; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  · decide
  · funext i j; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => match j with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  · decide

/-! ### 5. Part C Proofs (Exact `ℤ[i]` PT-Symmetric & Krein-Space Invariants) -/

private theorem toG_kreinInner {n : Nat} (eta : ZMat n n) (u v : ZVec n) :
    toG (kreinInner eta u v) = PTKrein.kreinInner (toGM eta) (toGV u) (toGV v) := by
  unfold kreinInner PTKrein.kreinInner; rw [toG_inner, toGV_matVec]
private theorem pseudoHerm_iff {n : Nat} (eta H : ZMat n n) :
    pseudoHerm eta H ↔ PTKrein.IsPseudoHermitian (toGM eta) (toGM H) := by
  constructor
  · intro h; unfold PTKrein.IsPseudoHermitian; rw [← toGM_mul, ← toGM_conjT, ← toGM_mul, h]
  · intro h; apply toGM_inj; rw [toGM_mul, toGM_mul, toGM_conjT]; exact h
private theorem toGM_parityEta2 : toGM parityEta2 = PTKrein.parityEta2 := by
  funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
private theorem toGM_ptHam2 (gamma kappa : Int) : toGM (ptHam2 gamma kappa) = PTKrein.ptHam2 gamma kappa := by
  funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
private theorem toGM_ptMetric2 (gamma kappa : Int) : toGM (ptMetric2 gamma kappa) = PTKrein.ptMetric2 gamma kappa := by
  funext i j; match i, j with | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl

theorem krein_spectral_laws {n : Nat} (eta H : ZMat n n) (hInter : pseudoHerm eta H) :
    (∀ u v : ZVec n, kreinInner eta (zMatVec H u) v = kreinInner eta u (zMatVec H v)) ∧
    (∀ (lam : ZI) (v : ZVec n), lam.2 ≠ 0 → zMatVec H v = zVecScale lam v → kreinInner eta v v = (0, 0)) ∧
    (∀ (lam mu : ZI) (u v : ZVec n), ziConj lam ≠ mu →
      zMatVec H u = zVecScale lam u → zMatVec H v = zVecScale mu v → kreinInner eta u v = (0, 0)) := by
  have hI := (pseudoHerm_iff eta H).mp hInter
  refine ⟨fun u v => ?_, fun lam v hne hv => ?_, fun lam mu u v hne hu hv => ?_⟩
  · apply toG_inj; rw [toG_kreinInner, toG_kreinInner, toGV_matVec, toGV_matVec]
    exact PTKrein.krein_inner_conserved (toGM eta) (toGM H) hI (toGV u) (toGV v)
  · apply toG_inj; rw [toG_kreinInner, toG_zero]
    have hv' : gMatVecMul (toGM H) (toGV v) = gVecSmul (toG lam) (toGV v) := by
      rw [← toGV_matVec, hv, toGV_scale]
    exact PTKrein.krein_broken_pt_null_norm (toGM eta) (toGM H) hI (toG lam) (toGV v) hne hv'
  · apply toG_inj; rw [toG_kreinInner, toG_zero]
    have hu' : gMatVecMul (toGM H) (toGV u) = gVecSmul (toG lam) (toGV u) := by
      rw [← toGV_matVec, hu, toGV_scale]
    have hv' : gMatVecMul (toGM H) (toGV v) = gVecSmul (toG mu) (toGV v) := by
      rw [← toGV_matVec, hv, toGV_scale]
    have hp := PTKrein.krein_eigen_pairing_zero (toGM eta) (toGM H) hI (toG lam) (toG mu) (toGV u) (toGV v) hu' hv'
    cases GaussInt.mul_eq_zero hp with
    | inl hsub =>
      exfalso; apply hne; apply toG_inj; rw [toG_conj]
      have hre : (GaussInt.conj (toG lam)).re - (toG mu).re = 0 := congrArg GaussInt.re hsub
      have him : (GaussInt.conj (toG lam)).im - (toG mu).im = 0 := congrArg GaussInt.im hsub
      exact GaussInt.ext (by omega) (by omega)
    | inr hz => exact hz

theorem ep2_jordan_obstruction_2d (eta N : ZMat 2 2) (hInv : matMul ziOps eta eta = matId ziOps 2) (hHerm : zHerm eta)
    (hN2 : matMul ziOps N N = matZero ziOps 2 2) (hInter : pseudoHerm eta N) (v w : ZVec 2)
    (hv : v ≠ fun _ => (0, 0)) (hJ : zMatVec N w = v) :
    kreinInner eta v v = (0, 0) ∧ kreinInner eta v w ≠ (0, 0) := by
  have hInv' : PTKrein.IsInvolutive (toGM eta) := by rw [PTKrein.IsInvolutive, ← toGM_mul, hInv, toGM_id]
  have hN2' : gMatMul (toGM N) (toGM N) = gMatZero 2 2 := by rw [← toGM_mul, hN2, toGM_zero]
  have hv' : toGV v ≠ fun _ => 0 := fun h => hv (toGV_inj h)
  have hJ' : gMatVecMul (toGM N) (toGV w) = toGV v := by rw [← toGV_matVec, hJ]
  have ho := PTKrein.ep2_jordan_obstruction_2d (toGM eta) (toGM N) hInv' ((zHerm_iff eta).mp hHerm)
    hN2' ((pseudoHerm_iff eta N).mp hInter) (toGV v) (toGV w) hv' hJ'
  exact ⟨toG_inj (by rw [toG_kreinInner, toG_zero]; exact ho.1),
         fun h => ho.2 (by rw [← toG_kreinInner, h, toG_zero])⟩

theorem krein_dark_mode_separates_ep2 {n : Nat} (eta : ZMat n n) (v : ZVec n) (hNonNull : kreinInner eta v v ≠ (0, 0)) :
    (∀ N : ZMat n n, matMul ziOps N N = matZero ziOps n n → pseudoHerm eta N → ∀ w : ZVec n, zMatVec N w ≠ v) ∧
    (∀ H : ZMat n n, pseudoHerm eta H → ∀ lam : ZI, zMatVec H v = zVecScale lam v → lam.2 = 0) := by
  have hnn : PTKrein.kreinInner (toGM eta) (toGV v) (toGV v) ≠ 0 := fun h => hNonNull (toG_inj (by rw [toG_kreinInner, h]; rfl))
  have hs := PTKrein.krein_dark_mode_separates_ep2 (toGM eta) (toGV v) hnn
  refine ⟨fun N hN2 hI w hNw => ?_, fun H hI lam hv => ?_⟩
  · have hN2' : gMatMul (toGM N) (toGM N) = gMatZero n n := by rw [← toGM_mul, hN2, toGM_zero]
    have hNw' : gMatVecMul (toGM N) (toGV w) = toGV v := by rw [← toGV_matVec, hNw]
    exact hs.1 (toGM N) hN2' ((pseudoHerm_iff eta N).mp hI) (toGV w) hNw'
  · have hv' : gMatVecMul (toGM H) (toGV v) = gVecSmul (toG lam) (toGV v) := by rw [← toGV_matVec, hv, toGV_scale]
    exact hs.2 (toGM H) ((pseudoHerm_iff eta H).mp hI) (toG lam) hv'

theorem ptkrein_schur_preserves_intertwining {m k : Nat} (etaA : ZMat m m) (etaD : ZMat k k) (HAA : ZMat m m)
    (HAD : ZMat m k) (HDA : ZMat k m) (HDD Dadj : ZMat k k) (d : Int) (hd : d ≠ 0)
    (hAA : pseudoHerm etaA HAA) (hAB : matMul ziOps etaA HAD = matMul ziOps (zConjT HDA) etaD)
    (hDC : matMul ziOps etaD HDA = matMul ziOps (zConjT HAD) etaA) (hDD : pseudoHerm etaD HDD)
    (hInvR : matMul ziOps HDD Dadj = zMatScale d (matId ziOps k)) :
    pseudoHerm etaA (matSub ziOps (zMatScale d HAA) (matMul ziOps HAD (matMul ziOps Dadj HDA))) := by
  have hInter : PTKrein.BlockPTKreinIntertwines ⟨toGM etaA, toGM etaD⟩ ⟨toGM HAA, toGM HAD, toGM HDA, toGM HDD⟩ :=
    ⟨(pseudoHerm_iff _ _).mp hAA,
     by rw [← toGM_mul, ← toGM_conjT, ← toGM_mul, hAB],
     by rw [← toGM_mul, ← toGM_conjT, ← toGM_mul, hDC],
     (pseudoHerm_iff _ _).mp hDD⟩
  have hR' : gMatMul (toGM HDD) (toGM Dadj) = gMatSmulInt d (gMatId k) := by
    rw [← toGM_mul, hInvR, toGM_scale, toGM_id]
  have hp := PTKrein.ptkrein_schur_preserves_intertwining ⟨toGM etaA, toGM etaD⟩
    ⟨toGM HAA, toGM HAD, toGM HDA, toGM HDD⟩ d hd (toGM Dadj) hInter hR'
  rw [pseudoHerm_iff]; unfold PTKrein.blockOpSchurCleared at hp
  rw [toGM_sub, toGM_scale, toGM_mul, toGM_mul]; exact hp

private theorem fin2_one_ne_zero : ((1 : Fin 2) = 0) = False := by decide

private theorem ptMetric2_eval_e0 (gamma kappa : Int) :
    (zQuad (ptMetric2 gamma kappa) (fun i => if i = 0 then (1, 0) else (0, 0))).1 = kappa := by
  have h := toG_quad_re (ptMetric2 gamma kappa) (fun i => if i = 0 then (1, 0) else (0, 0))
  rw [h, toGM_ptMetric2, KahlerSchur.gQuadForm_2x2_expand _ (PTKrein.ptHam2_intertwines_both gamma kappa).2.2]
  simp only [toGV, PTKrein.ptMetric2, toG, fin2_one_ne_zero, ite_true, ite_false,
    GaussInt.normSq, GaussInt.mul_re, GaussInt.mul_im, GaussInt.conj_re, GaussInt.conj_im]; omega

private theorem ptMetric2_eval_pi (gamma kappa : Int) :
    (zQuad (ptMetric2 gamma kappa) (fun i => if i = 0 then (1, 0) else (0, 1))).1 = 2 * (kappa + gamma) := by
  have h := toG_quad_re (ptMetric2 gamma kappa) (fun i => if i = 0 then (1, 0) else (0, 1))
  rw [h, toGM_ptMetric2, KahlerSchur.gQuadForm_2x2_expand _ (PTKrein.ptHam2_intertwines_both gamma kappa).2.2]
  simp only [toGV, PTKrein.ptMetric2, toG, fin2_one_ne_zero, ite_true, ite_false,
    GaussInt.normSq, GaussInt.mul_re, GaussInt.mul_im, GaussInt.conj_re, GaussInt.conj_im]; omega

private theorem ptMetric2_eval_mi (gamma kappa : Int) :
    (zQuad (ptMetric2 gamma kappa) (fun i => if i = 0 then (1, 0) else (0, -1))).1 = 2 * (kappa - gamma) := by
  have h := toG_quad_re (ptMetric2 gamma kappa) (fun i => if i = 0 then (1, 0) else (0, -1))
  rw [h, toGM_ptMetric2, KahlerSchur.gQuadForm_2x2_expand _ (PTKrein.ptHam2_intertwines_both gamma kappa).2.2]
  simp only [toGV, PTKrein.ptMetric2, toG, fin2_one_ne_zero, ite_true, ite_false,
    GaussInt.normSq, GaussInt.mul_re, GaussInt.mul_im, GaussInt.conj_re, GaussInt.conj_im]; omega

private theorem ptMetric2_kappa_mul_quad (gamma kappa : Int) (v : ZVec 2) :
    kappa * (zQuad (ptMetric2 gamma kappa) v).1 =
      GaussInt.normSq (GaussInt.smulInt kappa (toG (v 0)) + ⟨0, -gamma⟩ * toG (v 1)) +
      (kappa * kappa - gamma * gamma) * GaussInt.normSq (toG (v 1)) := by
  rw [toG_quad_re, toGM_ptMetric2, KahlerSchur.gQuadForm_2x2_expand _ (PTKrein.ptHam2_intertwines_both gamma kappa).2.2]
  have h2 : 2 * (GaussInt.conj (toGV v 0) * PTKrein.ptMetric2 gamma kappa 0 1 * toGV v 1).re =
      (GaussInt.conj (toGV v 0) * PTKrein.ptMetric2 gamma kappa 0 1 * toGV v 1).re +
      (GaussInt.conj (toGV v 0) * PTKrein.ptMetric2 gamma kappa 0 1 * toGV v 1).re := by omega
  rw [h2]
  simp only [toGV, PTKrein.ptMetric2, toG, GaussInt.normSq, GaussInt.add_re, GaussInt.add_im,
    GaussInt.smulInt_re, GaussInt.smulInt_im, GaussInt.mul_re, GaussInt.mul_im,
    GaussInt.conj_re, GaussInt.conj_im, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg, Int.zero_mul, Int.add_zero, Int.zero_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem pt2_unbroken_metric_posdef_iff (gamma kappa : Int) :
    (zHerm (ptMetric2 gamma kappa) ∧ pseudoHerm parityEta2 (ptHam2 gamma kappa) ∧
      pseudoHerm (ptMetric2 gamma kappa) (ptHam2 gamma kappa)) ∧
    ((∀ v : ZVec 2, v ≠ (fun _ => (0, 0)) → 0 < (zQuad (ptMetric2 gamma kappa) v).1) ↔
      0 < kappa ∧ gamma * gamma < kappa * kappa) := by
  have hi := PTKrein.ptHam2_intertwines_both gamma kappa
  refine ⟨⟨(zHerm_iff _).mpr (by rw [toGM_ptMetric2]; exact hi.2.2),
           (pseudoHerm_iff _ _).mpr (by rw [toGM_parityEta2, toGM_ptHam2]; exact hi.1),
           (pseudoHerm_iff _ _).mpr (by rw [toGM_ptMetric2, toGM_ptHam2]; exact hi.2.1)⟩, ?_⟩
  constructor
  · intro hpd
    have hk : 0 < kappa := by
      have h := hpd (fun i => if i = 0 then (1, 0) else (0, 0)) (fun h => by have := congrFun h 0; cases this)
      rw [ptMetric2_eval_e0] at h; exact h
    have hp : 0 < 2 * (kappa + gamma) := by
      have h := hpd (fun i => if i = 0 then (1, 0) else (0, 1)) (fun h => by have := congrFun h 0; cases this)
      rw [ptMetric2_eval_pi] at h; exact h
    have hm : 0 < 2 * (kappa - gamma) := by
      have h := hpd (fun i => if i = 0 then (1, 0) else (0, -1)) (fun h => by have := congrFun h 0; cases this)
      rw [ptMetric2_eval_mi] at h; exact h
    have hmul : 0 < (kappa + gamma) * (kappa - gamma) := Int.mul_pos (by omega) (by omega)
    have hdiff : (kappa + gamma) * (kappa - gamma) = kappa * kappa - gamma * gamma := by
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_comm]; omega
    exact ⟨hk, by omega⟩
  · rintro ⟨hk, hlt⟩ v hv
    rw [toG_quad_re, toGM_ptMetric2]
    exact PTKrein.pt2_unbroken_metric_posdef gamma kappa hk hlt (toGV v) (fun h => hv (toGV_inj h))

theorem pt2_broken_metric_indefinite_iff (gamma kappa : Int) :
    ((∃ v : ZVec 2, 0 < (zQuad (ptMetric2 gamma kappa) v).1) ∧ (∃ v : ZVec 2, (zQuad (ptMetric2 gamma kappa) v).1 < 0)) ↔
      kappa * kappa < gamma * gamma := by
  constructor
  · rintro ⟨⟨vp, hvp⟩, ⟨vn, hvn⟩⟩
    by_cases hlt : kappa * kappa < gamma * gamma
    · exact hlt
    · exfalso
      have hge : gamma * gamma ≤ kappa * kappa := by omega
      cases Int.lt_trichotomy kappa 0 with
      | inl hkNeg =>
        have hid := ptMetric2_kappa_mul_quad gamma kappa vp
        have hrhs : 0 ≤ kappa * (zQuad (ptMetric2 gamma kappa) vp).1 := by
          rw [hid]; exact Int.add_nonneg (GaussInt.normSq_nonneg _) (Int.mul_nonneg (by omega) (GaussInt.normSq_nonneg _))
        have hneg : kappa * (zQuad (ptMetric2 gamma kappa) vp).1 < 0 := by
          have := Int.mul_pos (show 0 < -kappa by omega) hvp
          rw [Int.neg_mul] at this; omega
        omega
      | inr hkz =>
        cases hkz with
        | inl hk0 =>
          rw [hk0] at hge
          have hgsq : 0 ≤ gamma * gamma := GaussInt.int_sq_nonneg gamma
          have hg0 : gamma = 0 := by
            have : gamma * gamma = 0 := by omega
            cases Int.mul_eq_zero.mp this with | inl h => exact h | inr h => exact h
          rw [hk0, hg0] at hvp
          have hz : (zQuad (ptMetric2 0 0) vp).1 = 0 := by
            rw [toG_quad_re, toGM_ptMetric2, KahlerSchur.gQuadForm_2x2_expand _ (PTKrein.ptHam2_intertwines_both 0 0).2.2]
            simp only [PTKrein.ptMetric2, GaussInt.mul_re, GaussInt.mul_im, Int.zero_mul, Int.mul_zero, Int.neg_zero]; omega
          omega
        | inr hkPos =>
          have hid := ptMetric2_kappa_mul_quad gamma kappa vn
          have hrhs : 0 ≤ kappa * (zQuad (ptMetric2 gamma kappa) vn).1 := by
            rw [hid]; exact Int.add_nonneg (GaussInt.normSq_nonneg _) (Int.mul_nonneg (by omega) (GaussInt.normSq_nonneg _))
          have hneg : kappa * (zQuad (ptMetric2 gamma kappa) vn).1 < 0 := by
            have := Int.mul_pos hkPos (show 0 < -(zQuad (ptMetric2 gamma kappa) vn).1 by omega)
            rw [Int.mul_neg] at this; omega
          omega
  · intro hlt
    have hdiff : (gamma - kappa) * (gamma + kappa) = gamma * gamma - kappa * kappa := by
      simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_comm]; omega
    have hprod : 0 < (gamma - kappa) * (gamma + kappa) := by omega
    by_cases hgp : 0 < gamma + kappa
    · have hgm : 0 < gamma - kappa := int_pos_of_pos_mul_pos hgp (by rw [Int.mul_comm]; exact hprod)
      exact ⟨⟨fun i => if i = 0 then (1, 0) else (0, 1), by rw [ptMetric2_eval_pi]; omega⟩,
             ⟨fun i => if i = 0 then (1, 0) else (0, -1), by rw [ptMetric2_eval_mi]; omega⟩⟩
    · have hgpNeg : gamma + kappa < 0 := by
        cases Int.lt_or_eq_of_le (show gamma + kappa ≤ 0 by omega) with
        | inl h => exact h
        | inr h => rw [h, Int.mul_zero] at hprod; omega
      have hgmNeg : gamma - kappa < 0 := by
        have hpos : 0 < -(gamma + kappa) := by omega
        have hm' : 0 < (-(gamma + kappa)) * (-(gamma - kappa)) := by
          rw [Int.neg_mul_neg, Int.mul_comm]; exact hprod
        have := int_pos_of_pos_mul_pos hpos hm'; omega
      exact ⟨⟨fun i => if i = 0 then (1, 0) else (0, -1), by rw [ptMetric2_eval_mi]; omega⟩,
             ⟨fun i => if i = 0 then (1, 0) else (0, 1), by rw [ptMetric2_eval_pi]; omega⟩⟩

theorem ep2_dark_mode_and_defective_iff (gamma kappa : Int) :
    ((matMul ziOps (ptHam2 gamma kappa) (ptHam2 gamma kappa) = matZero ziOps 2 2 ∧ ptHam2 gamma kappa ≠ matZero ziOps 2 2) ↔
      (gamma = kappa ∨ gamma = -kappa) ∧ kappa ≠ 0) ∧
    (∃ v : ZVec 2, v ≠ (fun _ => (0, 0)) ∧ zMatVec (ptMetric2 kappa kappa) v = (fun _ => (0, 0)) ∧
      zMatVec (ptHam2 kappa kappa) v = (fun _ => (0, 0)) ∧
      kreinInner parityEta2 v v = (0, 0) ∧ kreinInner parityEta2 v (fun i => if i = 0 then (1, 0) else (0, 0)) = (1, 0)) := by
  constructor
  · constructor
    · rintro ⟨hsq, hne⟩
      have h00 := congrArg Prod.fst (congrFun (congrFun hsq 0) 0)
      have hcalc : (matMul ziOps (ptHam2 gamma kappa) (ptHam2 gamma kappa) 0 0).1 = kappa * kappa - gamma * gamma := by
        simp only [matMul, ziOps, finSum, ptHam2, ziAdd, ziMul]
        have h00 : ((⟨0, by decide⟩ : Fin 2) = 0) = True := eq_true rfl
        have h10 : ((⟨1, by decide⟩ : Fin 2) = 0) = False := by decide
        simp only [h00, h10, ite_true, ite_false]; omega
      rw [hcalc] at h00
      have hfac : (gamma - kappa) * (gamma + kappa) = 0 := by
        simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_comm]
        have : kappa * kappa - gamma * gamma = 0 := h00; omega
      have hpm : gamma = kappa ∨ gamma = -kappa := by
        cases Int.mul_eq_zero.mp hfac with
        | inl h => exact Or.inl (by omega)
        | inr h => exact Or.inr (by omega)
      have hk : kappa ≠ 0 := by
        intro hk0; apply hne
        have hg0 : gamma = 0 := by cases hpm with | inl h => omega | inr h => omega
        rw [hk0, hg0]; funext i j
        match i, j with | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => rfl
      exact ⟨hpm, hk⟩
    · rintro ⟨hpm, hk⟩
      constructor
      · funext i j
        have h00 : ((⟨0, by decide⟩ : Fin 2) = 0) = True := eq_true rfl
        have h10 : ((⟨1, by decide⟩ : Fin 2) = 0) = False := by decide
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ =>
          simp only [matMul, matZero, ziOps, finSum, ptHam2, ziAdd, ziMul, h00, h10, ite_true, ite_false]
          apply Prod.ext <;> (
            cases hpm with
            | inl h => subst h; simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]; omega
            | inr h => subst h; simp only [Int.mul_neg, Int.neg_mul, Int.neg_neg]; omega)
      · intro h
        have h01 := congrArg Prod.fst (congrFun (congrFun h 0) 1)
        exact hk h01
  · rcases PTKrein.ep2_metric_dark_mode_noncongruence kappa with ⟨v, hvne, hMv, hHv, hvv, hve0⟩
    refine ⟨ofGV v, fun h => hvne (by rw [← toGV_ofGV v, h]; rfl), ?_, ?_, ?_, ?_⟩
    · apply toGV_inj; rw [toGV_matVec, toGM_ptMetric2, toGV_ofGV]; exact hMv
    · apply toGV_inj; rw [toGV_matVec, toGM_ptHam2, toGV_ofGV]; exact hHv
    · apply toG_inj; rw [toG_kreinInner, toGM_parityEta2, toGV_ofGV, toG_zero]; exact hvv
    · apply toG_inj; rw [toG_kreinInner, toGM_parityEta2, toGV_ofGV, toG_one]
      have he0 : toGV (fun i : Fin 2 => if i = 0 then (1, 0) else (0, 0)) = (fun i : Fin 2 => if i = 0 then 1 else 0) := by
        funext i; match i with | ⟨0, _⟩ | ⟨1, _⟩ => rfl
      rw [he0]; exact hve0

end KahlerSchurPTKrein.Bridge

end
