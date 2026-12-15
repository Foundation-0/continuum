/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import KahlerSchurPTKrein.Defs
import KahlerSchurPTKrein.Bridge

public section

namespace KahlerSchurPTKrein

-- Part A1: Exact ℤ[i] Kähler–Schur–Plücker & Hermitian Schur complement
theorem kahler_split_sym_skew {n : Nat} (G : ZMat n n) (hG : zHerm G) :
    (∀ i j, metricRe G i j = metricRe G j i) ∧ (∀ i j, berryOmega G i j = -berryOmega G j i) ∧
    (∀ i, berryOmega G i i = 0) ∧ (∀ v : ZVec n, (zQuad G v).2 = 0) :=
  Bridge.kahler_split_sym_skew G hG

theorem kahler_uncertainty_2x2_psd_iff (G : ZMat 2 2) (hG : zHerm G) :
    zPSD G ↔ 0 ≤ metricRe G 0 0 ∧ 0 ≤ metricRe G 1 1 ∧
      berryOmega G 0 1 * berryOmega G 0 1 ≤ 4 * (metricRe G 0 0 * metricRe G 1 1 - metricRe G 0 1 * metricRe G 0 1) :=
  Bridge.kahler_uncertainty_2x2_psd_iff G hG

theorem kahler_schur_lagrange_sos {d : Nat} (u v : ZVec d) :
    4 * (vecNormSq u * vecNormSq v - (zInner u v).1 * (zInner u v).1) -
      (2 * (zInner u v).2) * (2 * (zInner u v).2) = 4 * pluckerSum u v ∧ 0 ≤ pluckerSum u v :=
  Bridge.kahler_schur_lagrange_sos u v

theorem kahler_saturation_iff_plucker_zero {d : Nat} (u v : ZVec d) :
    4 * (vecNormSq u * vecNormSq v - (zInner u v).1 * (zInner u v).1) = (2 * (zInner u v).2) * (2 * (zInner u v).2) ↔
      ∀ p q : Fin d, p.1 < q.1 → ziSub (ziMul (u p) (v q)) (ziMul (u q) (v p)) = (0, 0) :=
  Bridge.kahler_saturation_iff_plucker_zero u v

theorem herm_schur_congruence_cleared {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D Dadj : ZMat k k) (d : Int)
    (hD : zHerm D) (hDadj : zHerm Dadj) (hInvR : matMul ziOps D Dadj = zMatScale d (matId ziOps k)) (x : ZVec m) (y : ZVec k) :
    ziScale (d * d) (blockQuad A B D x y) = ziAdd (ziScale d (zQuad (clearedSchur A B d Dadj) x))
      (zQuad D (zVecAdd (zVecScale (d, 0) y) (zMatVec (matMul ziOps Dadj (zConjT B)) x))) :=
  Bridge.herm_schur_congruence_cleared A B D Dadj d hD hDadj hInvR x y

theorem herm_schur_psd_iff {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D Dadj : ZMat k k) (d : Int) (hd : 0 < d)
    (hA : zHerm A) (hDadj : zHerm Dadj) (hDpsd : zPSD D) (hInvR : matMul ziOps D Dadj = zMatScale d (matId ziOps k)) :
    blockPSD A B D ↔ zPSD (clearedSchur A B d Dadj) :=
  Bridge.herm_schur_psd_iff A B D Dadj d hd hA hDadj hDpsd hInvR

theorem dark_mode_correction_psd {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D Dadj : ZMat k k) (d : Int) (hd : 0 < d)
    (hDadj : zHerm Dadj) (hDpsd : zPSD D) (hInvR : matMul ziOps D Dadj = zMatScale d (matId ziOps k)) :
    zPSD (darkCorr B Dadj) ∧
    (∀ i j, d * metricRe A i j = metricRe (clearedSchur A B d Dadj) i j + metricRe (darkCorr B Dadj) i j) ∧
    (∀ i j, d * berryOmega A i j = berryOmega (clearedSchur A B d Dadj) i j + berryOmega (darkCorr B Dadj) i j) :=
  Bridge.dark_mode_correction_psd A B D Dadj d hd hDadj hDpsd hInvR

/-- Split 2D Kähler–Berry inequality (incomparable to standard `(d·Ω_A)² ≤ 4 d² det g_A`). -/
theorem kahler_dark_mode_split_bound {k : Nat} (A : ZMat 2 2) (B : ZMat 2 k) (D Dadj : ZMat k k) (d : Int) (hd : 0 < d)
    (hDadj : zHerm Dadj) (hInvR : matMul ziOps D Dadj = zMatScale d (matId ziOps k)) (hBlock : blockPSD A B D) :
    let Sd := clearedSchur A B d Dadj; let Ld := darkCorr B Dadj
    berryOmega Sd 0 1 * berryOmega Sd 0 1 + berryOmega Ld 0 1 * berryOmega Ld 0 1 ≤
      4 * (d * d) * (metricRe A 0 0 * metricRe A 1 1 - metricRe A 0 1 * metricRe A 0 1) :=
  Bridge.kahler_dark_mode_split_bound A B D Dadj d hd hDadj hInvR hBlock

/-- Finite ℤ[i] product of the 8 octahedral Bargmann triangles (not a continuous Chern-number integral). -/
theorem octahedron_bargmann_product :
    let sN : ZVec 2 := fun i => if i = 0 then (1, 0) else (0, 0)
    let sS : ZVec 2 := fun i => if i = 0 then (0, 0) else (1, 0)
    let pX : ZVec 2 := fun _ => (1, 0); let pY : ZVec 2 := fun i => if i = 0 then (1, 0) else (0, 1)
    let mX : ZVec 2 := fun i => if i = 0 then (1, 0) else (-1, 0); let mY : ZVec 2 := fun i => if i = 0 then (1, 0) else (0, -1)
    let bs := [bargmannTri sN pX pY, bargmannTri sN pY mX, bargmannTri sN mX mY, bargmannTri sN mY pX,
               bargmannTri sS pY pX, bargmannTri sS mX pY, bargmannTri sS mY mX, bargmannTri sS pX mY]
    (∀ b ∈ bs, b = (1, 1)) ∧ (bs.take 4).foldl ziMul (1, 0) = (-4, 0) ∧ bs.foldl ziMul (1, 0) = (16, 0) :=
  Bridge.octahedron_bargmann_product

-- Part A2: Exact ℤ[i] and ℚ(i) singular 3-block Schur associator & Berry-leakage witness
theorem qi_field_inverse (x : QI) (hx : 0 < x.2) (hne : x.1 ≠ (0, 0)) :
    ∃ y : QI, 0 < y.2 ∧ qiEq (qiMul x y) ((1, 0), 1) ∧ qiEq (qiMul y x) ((1, 0), 1) :=
  Bridge.qi_field_inverse x hx hne

theorem zi_singular_schur_associator_closed_form {a c d : Nat} (M : Block3 ZI a c d) (Dp : ZMat d d) (Cpp : ZMat c c)
    (BBp : Block2 ZI c d) (Y : Row2 ZI a c d) (Z : Col2 ZI c d a)
    (hD1 : matMul ziOps M.2.2.2.2 (matMul ziOps Dp M.2.2.2.2) = M.2.2.2.2)
    (hD2 : matMul ziOps Dp (matMul ziOps M.2.2.2.2 Dp) = Dp)
    (hC1 : matMul ziOps (schurC ziOps M Dp) (matMul ziOps Cpp (schurC ziOps M Dp)) = schurC ziOps M Dp)
    (hBB : b2Mul ziOps (blockBB M) (b2Mul ziOps BBp (blockBB M)) = blockBB M)
    (hL : (M.1.2.1, M.1.2.2) = rowB2Mul ziOps Y (blockBB M)) (hR : (M.2.1.1, M.2.2.1) = colB2Mul ziOps (blockBB M) Z) :
    schurAssoc ziOps M Dp Cpp BBp = closedAssoc ziOps M Dp Cpp Y Z :=
  Bridge.zi_singular_schur_associator_closed_form M Dp Cpp BBp Y Z hD1 hD2 hC1 hBB hL hR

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
      qMatEq (schurAssoc qiOps M Dp Cpp BBp) (matZero qiOps a a)) :=
  Bridge.qi_singular_schur_associator M Dp Cpp BBp Y Z hMp hDp hCp hBp hYp hZp hD1 hD2 hC1 hBB hL hR

theorem singular_herm_schur_congruence {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D Dp : ZMat k k)
    (hD : zHerm D) (hDp : zHerm Dp) (hRange : matMul ziOps D (matMul ziOps Dp (zConjT B)) = zConjT B) (x : ZVec m) (y : ZVec k) :
    blockQuad A B D x y = ziAdd (zQuad (singSchur A B Dp) x) (zQuad D (zVecAdd y (zMatVec (matMul ziOps Dp (zConjT B)) x))) :=
  Bridge.singular_herm_schur_congruence A B D Dp hD hDp hRange x y

theorem singular_herm_schur_psd_and_dark_correction {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D Dp : ZMat k k)
    (hA : zHerm A) (hDp : zHerm Dp) (hDpsd : zPSD D) (hDpRefl : matMul ziOps Dp (matMul ziOps D Dp) = Dp)
    (hRange : matMul ziOps D (matMul ziOps Dp (zConjT B)) = zConjT B) :
    (blockPSD A B D ↔ zPSD (singSchur A B Dp)) ∧ zPSD (darkCorr B Dp) :=
  Bridge.singular_herm_schur_psd_and_dark_correction A B D Dp hA hDp hDpsd hDpRefl hRange

/-- Explicit 4×4 Hermitian witness exercising all 6 closed-form hypotheses with `U ≠ 0, V ≠ 0`, `Δg = 0`, `ΔΩ₀₁ = -2`. -/
theorem dark_mode_berry_leakage_witness_4x4 :
    ∃ (M : Block3 ZI 2 1 1) (Dp : ZMat 1 1) (Cpp : ZMat 1 1) (BBp : Block2 ZI 1 1) (Y : Row2 ZI 2 1 1) (Z : Col2 ZI 1 1 2),
      let MBB := blockBB M; let assoc := schurAssoc ziOps M Dp Cpp BBp
      zHerm M.1.1 ∧ zHerm M.2.1.2.1 ∧ zHerm M.2.2.2.2 ∧ M.2.1.1 = zConjT M.1.2.1 ∧ M.2.2.1 = zConjT M.1.2.2 ∧ M.2.2.2.1 = zConjT M.2.1.2.2 ∧
      matMul ziOps M.2.2.2.2 (matMul ziOps Dp M.2.2.2.2) = M.2.2.2.2 ∧ matMul ziOps Dp (matMul ziOps M.2.2.2.2 Dp) = Dp ∧
      matMul ziOps (schurC ziOps M Dp) (matMul ziOps Cpp (schurC ziOps M Dp)) = schurC ziOps M Dp ∧
      b2Mul ziOps MBB (b2Mul ziOps BBp MBB) = MBB ∧ (M.1.2.1, M.1.2.2) = rowB2Mul ziOps Y MBB ∧ (M.2.1.1, M.2.2.1) = colB2Mul ziOps MBB Z ∧
      darkCrossU ziOps M Dp 0 0 ≠ (0, 0) ∧ darkCrossV ziOps M Dp 0 0 ≠ (0, 0) ∧ assoc = closedAssoc ziOps M Dp Cpp Y Z ∧
      metricRe assoc 0 0 = 0 ∧ metricRe assoc 0 1 = 0 ∧ metricRe assoc 1 1 = 0 ∧ berryOmega assoc 0 1 = -2 :=
  Bridge.dark_mode_berry_leakage_witness_4x4

-- Part B: Exact integer scaled LDLᵀ / LDL* + diagonal-dominance PSD verifiers (certificate checking only; no Bareiss solver)
theorem scaled_ldlt_dd_psd_sound {n r : Nat} (d : Int) (hd : 0 < d) (Z : Mat Int n n) (L : Mat Int n r) (D : Fin r → Int)
    (hSym : ∀ i j, Z i j = Z j i) (hDnn : ∀ k, 0 ≤ D k) (hDD : ∀ i, rOffAbs (rRes d Z L D) i ≤ rRes d Z L D i i) :
    ∀ x : Fin n → Int, 0 ≤ rQuad Z x :=
  Bridge.scaled_ldlt_dd_psd_sound d hd Z L D hSym hDnn hDD

theorem cleared_ldlt_psd_sound {n r : Nat} (d : Int) (hd : 0 < d) (Z : Mat Int n n) (L : Mat Int n r) (D : Fin r → Int)
    (hDnn : ∀ k, 0 ≤ D k) (hEq : ∀ i j, d * Z i j = rLdlt L D i j) : ∀ x : Fin n → Int, 0 ≤ rQuad Z x :=
  Bridge.cleared_ldlt_psd_sound d hd Z L D hDnn hEq

theorem cholesky_dd_psd_sound (n r : Nat) (d : Int) (Z : Mat Int n n) (L : Mat Int n r) (D : Fin r → Int)
    (hSym : ∀ i j, Z i j = Z j i) (hCheck : checkCholeskyDD n r d Z L D = true) : ∀ x : Fin n → Int, 0 ≤ rQuad Z x :=
  Bridge.cholesky_dd_psd_sound n r d Z L D hSym hCheck

theorem herm_scaled_ldlt_dd_psd_sound {n r : Nat} (d : Int) (hd : 0 < d) (M : ZMat n n) (L : ZMat n r) (D : Fin r → Int)
    (hHerm : zHerm M) (hDnn : ∀ k, 0 ≤ D k) (hDD : ∀ i, hOffL1 (hRes d M L D) i ≤ (hRes d M L D i i).1) : zPSD M :=
  Bridge.herm_scaled_ldlt_dd_psd_sound d hd M L D hHerm hDnn hDD

theorem herm_cholesky_dd_psd_sound (n r : Nat) (d : Int) (M : ZMat n n) (L : ZMat n r) (D : Fin r → Int)
    (hHerm : zHerm M) (hCheck : checkHermCholeskyDD n r d M L D = true) : zPSD M :=
  Bridge.herm_cholesky_dd_psd_sound n r d M L D hHerm hCheck

theorem cholesky_dd_nonvacuity_and_sharpness :
    (∃ Z L D, (∀ i j, Z i j = Z j i) ∧ Z 0 1 ≠ 0 ∧ L 1 0 ≠ 0 ∧ checkCholeskyDD 4 4 1 Z L D = true) ∧
    (∃ Z L D, (∀ i j, Z i j = Z j i) ∧ Z 0 1 ≠ 0 ∧ D 0 = 1 ∧ D 1 = 3 ∧ (∀ i j, rRes 2 Z L D i j = 0) ∧ checkCholeskyDD 2 2 2 Z L D = true) ∧
    (∃ M L D, zHerm M ∧ (M 0 1).2 ≠ 0 ∧ (L 1 0).2 ≠ 0 ∧ checkHermCholeskyDD 4 4 1 M L D = true) ∧
    (∃ Z L D x, (∀ i j, Z i j = Z j i) ∧ (∀ i, 0 < Z i i) ∧ checkCholeskyDD 4 4 1 Z L D = false ∧ rQuad Z x < 0) ∧
    (∃ M L D v, zHerm M ∧ (∀ i, 0 < (M i i).1) ∧ checkHermCholeskyDD 4 4 1 M L D = false ∧ (zQuad M v).1 < 0) :=
  Bridge.cholesky_dd_nonvacuity_and_sharpness

-- Part C: Exact ℤ[i] PT-symmetric and Krein-space invariants
theorem krein_spectral_laws {n : Nat} (eta H : ZMat n n) (hInter : pseudoHerm eta H) :
    (∀ u v : ZVec n, kreinInner eta (zMatVec H u) v = kreinInner eta u (zMatVec H v)) ∧
    (∀ (lam : ZI) (v : ZVec n), lam.2 ≠ 0 → zMatVec H v = zVecScale lam v → kreinInner eta v v = (0, 0)) ∧
    (∀ (lam mu : ZI) (u v : ZVec n), ziConj lam ≠ mu →
      zMatVec H u = zVecScale lam u → zMatVec H v = zVecScale mu v → kreinInner eta u v = (0, 0)) :=
  Bridge.krein_spectral_laws eta H hInter

theorem ep2_jordan_obstruction_2d (eta N : ZMat 2 2) (hInv : matMul ziOps eta eta = matId ziOps 2) (hHerm : zHerm eta)
    (hN2 : matMul ziOps N N = matZero ziOps 2 2) (hInter : pseudoHerm eta N) (v w : ZVec 2)
    (hv : v ≠ fun _ => (0, 0)) (hJ : zMatVec N w = v) :
    kreinInner eta v v = (0, 0) ∧ kreinInner eta v w ≠ (0, 0) :=
  Bridge.ep2_jordan_obstruction_2d eta N hInv hHerm hN2 hInter v w hv hJ

theorem krein_dark_mode_separates_ep2 {n : Nat} (eta : ZMat n n) (v : ZVec n) (hNonNull : kreinInner eta v v ≠ (0, 0)) :
    (∀ N : ZMat n n, matMul ziOps N N = matZero ziOps n n → pseudoHerm eta N → ∀ w : ZVec n, zMatVec N w ≠ v) ∧
    (∀ H : ZMat n n, pseudoHerm eta H → ∀ lam : ZI, zMatVec H v = zVecScale lam v → lam.2 = 0) :=
  Bridge.krein_dark_mode_separates_ep2 eta v hNonNull

/-- Single-step Schur intertwining identity over ℤ[i] (no categorical functor laws claimed). -/
theorem ptkrein_schur_preserves_intertwining {m k : Nat} (etaA : ZMat m m) (etaD : ZMat k k) (HAA : ZMat m m)
    (HAD : ZMat m k) (HDA : ZMat k m) (HDD Dadj : ZMat k k) (d : Int) (hd : d ≠ 0)
    (hAA : pseudoHerm etaA HAA) (hAB : matMul ziOps etaA HAD = matMul ziOps (zConjT HDA) etaD)
    (hDC : matMul ziOps etaD HDA = matMul ziOps (zConjT HAD) etaA) (hDD : pseudoHerm etaD HDD)
    (hInvR : matMul ziOps HDD Dadj = zMatScale d (matId ziOps k)) :
    pseudoHerm etaA (matSub ziOps (zMatScale d HAA) (matMul ziOps HAD (matMul ziOps Dadj HDA))) :=
  Bridge.ptkrein_schur_preserves_intertwining etaA etaD HAA HAD HDA HDD Dadj d hd hAA hAB hDC hDD hInvR

theorem pt2_unbroken_metric_posdef_iff (gamma kappa : Int) :
    (zHerm (ptMetric2 gamma kappa) ∧ pseudoHerm parityEta2 (ptHam2 gamma kappa) ∧
      pseudoHerm (ptMetric2 gamma kappa) (ptHam2 gamma kappa)) ∧
    ((∀ v : ZVec 2, v ≠ (fun _ => (0, 0)) → 0 < (zQuad (ptMetric2 gamma kappa) v).1) ↔
      0 < kappa ∧ gamma * gamma < kappa * kappa) :=
  Bridge.pt2_unbroken_metric_posdef_iff gamma kappa

theorem pt2_broken_metric_indefinite_iff (gamma kappa : Int) :
    ((∃ v : ZVec 2, 0 < (zQuad (ptMetric2 gamma kappa) v).1) ∧ (∃ v : ZVec 2, (zQuad (ptMetric2 gamma kappa) v).1 < 0)) ↔
      kappa * kappa < gamma * gamma :=
  Bridge.pt2_broken_metric_indefinite_iff gamma kappa

theorem ep2_dark_mode_and_defective_iff (gamma kappa : Int) :
    ((matMul ziOps (ptHam2 gamma kappa) (ptHam2 gamma kappa) = matZero ziOps 2 2 ∧ ptHam2 gamma kappa ≠ matZero ziOps 2 2) ↔
      (gamma = kappa ∨ gamma = -kappa) ∧ kappa ≠ 0) ∧
    (∃ v : ZVec 2, v ≠ (fun _ => (0, 0)) ∧ zMatVec (ptMetric2 kappa kappa) v = (fun _ => (0, 0)) ∧
      zMatVec (ptHam2 kappa kappa) v = (fun _ => (0, 0)) ∧
      kreinInner parityEta2 v v = (0, 0) ∧ kreinInner parityEta2 v (fun i => if i = 0 then (1, 0) else (0, 0)) = (1, 0)) :=
  Bridge.ep2_dark_mode_and_defective_iff gamma kappa

end KahlerSchurPTKrein

end
