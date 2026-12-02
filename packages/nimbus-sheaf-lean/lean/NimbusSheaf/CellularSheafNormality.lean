/-
SPDX-License-Identifier: Apache-2.0
NimbusSheaf/CellularSheafNormality.lean

Clean-room Pure-Init Lean 4.36.0 formalization of:
  1. Cellular sheaf coboundary operators `B` (orthogonal and general restrictions),
     symmetric sheaf Laplacians `Delta = B^T B`, PSD quadratic form `<x, Delta x> = ||Bx||^2 >= 0`,
     exact zero commutator `[Delta^T, Delta] = 0` (zero Henrici non-normality defect),
     and zero skew-symmetric curl part `Delta - Delta^T = 0`.
  2. Directed non-normal transport obstructions: nilpotent Jordan shear blocks `J(alpha)`
     and 3-node directed chains with strictly positive commutator defect `||[T^T, T]||_F^2 > 0`,
     zero eigenvalues (spectral radius 0), transient norm amplification `||T x||^2 > 0`
     (and `||T^2 e_2||^2 = 16 > ||T e_2||^2 = 4 > ||e_2||^2 = 1` before collapse), proving
     that no symmetric undirected sheaf Laplacian can realize a non-normal operator.
  3. Exact rational `SO(2)` (Cayley parameterization) and circulant orthogonal preservation,
     gauge conjugacy and flatness invariance of cycle holonomy on `C_3` and `C_4`, and
     exact flat vs. non-flat cycle holonomy witnesses with harmonic-section obstruction.

Zero Mathlib, zero Float, zero Classical.choice, zero sorryAx, zero native_decide.
-/

import NimbusSheaf.RatQ

namespace NimbusSheaf

-- ============================================================================
-- 1. Cellular Sheaves, Coboundary Operator, and Symmetric Sheaf Laplacian
-- ============================================================================

structure CellularSheaf (nV nE d : Nat) where
  src : Fin nE → Fin nV
  dst : Fin nE → Fin nV
  resSrc : Fin nE → Mat d d
  resDst : Fin nE → Mat d d

def IsOrthogonalMat {d : Nat} (Q : Mat d d) : Prop :=
  matMul (matTranspose Q) Q = matId d ∧ matMul Q (matTranspose Q) = matId d

def IsOrthogonalSheaf {nV nE d : Nat} (S : CellularSheaf nV nE d) : Prop :=
  ∀ e : Fin nE, IsOrthogonalMat (S.resSrc e) ∧ IsOrthogonalMat (S.resDst e)

def sheafCoboundaryMat {nV nE d : Nat} (S : CellularSheaf nV nE d) : Mat (nE * d) (nV * d) :=
  fun i j =>
    if hd : 0 < d then
      let e : Fin nE := ⟨i.val / d, nat_div_lt_of_lt_mul i.isLt⟩
      let a : Fin d := ⟨i.val % d, Nat.mod_lt i.val hd⟩
      let v : Fin nV := ⟨j.val / d, nat_div_lt_of_lt_mul j.isLt⟩
      let b : Fin d := ⟨j.val % d, Nat.mod_lt j.val hd⟩
      (if v = S.dst e then S.resDst e a b else 0)
        - (if v = S.src e then S.resSrc e a b else 0)
    else 0

def sheafLaplacian {m n : Nat} (B : Mat m n) : Mat n n :=
  matMul (matTranspose B) B

def cellularSheafLaplacian {nV nE d : Nat} (S : CellularSheaf nV nE d) : Mat (nV * d) (nV * d) :=
  sheafLaplacian (sheafCoboundaryMat S)

def henriciDefectSq {n : Nat} (A : Mat n n) : RatQ :=
  matFrobSq (matNormalDefect A)

def skewPartNormSq {n : Nat} (A : Mat n n) : RatQ :=
  matFrobSq (matSkewPart A)

-- ============================================================================
-- 2. PSD, Symmetry, Exact Normality, and Harmonic Kernel Theorems
-- ============================================================================

theorem sheafLaplacian_symm {m n : Nat} (B : Mat m n) :
    matTranspose (sheafLaplacian B) = sheafLaplacian B := by
  unfold sheafLaplacian
  rw [matTranspose_mul, matTranspose_transpose]

theorem sheafLaplacian_quadForm_eq_normSq {m n : Nat} (B : Mat m n) (x : Vec n) :
    vecDot n x (matVecMul (sheafLaplacian B) x) = vecNormSq m (matVecMul B x) := by
  unfold sheafLaplacian vecNormSq
  rw [matMul_vecMul, ← vecDot_matVecMul_left]

theorem sheafLaplacian_psd {m n : Nat} (B : Mat m n) (x : Vec n) :
    (0 : RatQ) ≤ vecDot n x (matVecMul (sheafLaplacian B) x) := by
  rw [sheafLaplacian_quadForm_eq_normSq]
  exact vecNormSq_nonneg m (matVecMul B x)

theorem sheafLaplacian_kernel_iff {m n : Nat} (B : Mat m n) (x : Vec n) :
    vecDot n x (matVecMul (sheafLaplacian B) x) = 0 ↔ matVecMul B x = vecZero m := by
  rw [sheafLaplacian_quadForm_eq_normSq, vecNormSq_eq_zero_iff]

theorem symm_mat_normal_defect_zero {n : Nat} (A : Mat n n) (h : matTranspose A = A) :
    matNormalDefect A = matZero n n := by
  funext i j
  unfold matNormalDefect matComm matSub matZero
  rw [h, RatQ.sub_self]

theorem symm_mat_henrici_defect_zero {n : Nat} (A : Mat n n) (h : matTranspose A = A) :
    henriciDefectSq A = 0 := by
  unfold henriciDefectSq
  rw [symm_mat_normal_defect_zero A h, matFrobSq_zero]

theorem symm_mat_skew_part_zero {n : Nat} (A : Mat n n) (h : matTranspose A = A) :
    matSkewPart A = matZero n n ∧ skewPartNormSq A = 0 := by
  have hsk : matSkewPart A = matZero n n := by
    funext i j
    unfold matSkewPart matSub matZero
    rw [h, RatQ.sub_self]
  refine ⟨hsk, ?_⟩
  unfold skewPartNormSq
  rw [hsk, matFrobSq_zero]

theorem sheafLaplacian_commutator_zero {m n : Nat} (B : Mat m n) :
    matNormalDefect (sheafLaplacian B) = matZero n n :=
  symm_mat_normal_defect_zero (sheafLaplacian B) (sheafLaplacian_symm B)

theorem sheafLaplacian_henrici_zero {m n : Nat} (B : Mat m n) :
    henriciDefectSq (sheafLaplacian B) = 0 :=
  symm_mat_henrici_defect_zero (sheafLaplacian B) (sheafLaplacian_symm B)

/-- Master PSD and Exact Normality Theorem for Symmetric Cellular Sheaf Laplacians:
for EVERY finite cellular sheaf `S`, its Laplacian `Delta_S = B_S^T B_S` is symmetric,
positive semidefinite (`<x, Delta_S x> = ||B_S x||^2 >= 0`), has zero commutator
`[Delta_S^T, Delta_S] = 0`, zero Henrici non-normality defect `||[Delta_S^T, Delta_S]||_F^2 = 0`,
and zero antisymmetric curl part `Delta_S - Delta_S^T = 0`. -/
theorem cellularSheafLaplacian_psd_and_normal {nV nE d : Nat} (S : CellularSheaf nV nE d) :
    matTranspose (cellularSheafLaplacian S) = cellularSheafLaplacian S
    ∧ (∀ x : Vec (nV * d),
        vecDot (nV * d) x (matVecMul (cellularSheafLaplacian S) x)
          = vecNormSq (nE * d) (matVecMul (sheafCoboundaryMat S) x)
        ∧ (0 : RatQ) ≤ vecDot (nV * d) x (matVecMul (cellularSheafLaplacian S) x))
    ∧ matNormalDefect (cellularSheafLaplacian S) = matZero (nV * d) (nV * d)
    ∧ henriciDefectSq (cellularSheafLaplacian S) = 0
    ∧ skewPartNormSq (cellularSheafLaplacian S) = 0 := by
  unfold cellularSheafLaplacian
  refine ⟨sheafLaplacian_symm _,
          fun x => ⟨sheafLaplacian_quadForm_eq_normSq _ x, sheafLaplacian_psd _ x⟩,
          sheafLaplacian_commutator_zero _,
          sheafLaplacian_henrici_zero _,
          (symm_mat_skew_part_zero _ (sheafLaplacian_symm _)).2⟩

theorem orthogonal_preserves_dot {d : Nat} (Q : Mat d d) (hQ : IsOrthogonalMat Q) (u v : Vec d) :
    vecDot d (matVecMul Q u) (matVecMul Q v) = vecDot d u v := by
  rw [vecDot_matVecMul_left, ← matMul_vecMul, hQ.1]
  have hid : matVecMul (matId d) v = v := by
    funext i
    unfold matVecMul matId
    have h : finSum d (fun j => (if i = j then (1 : RatQ) else 0) * v j)
        = finSum d (fun j => if i = j then v j else 0) := by
      apply finSum_congr d
      intro j
      by_cases hij : i = j
      · rw [ite_eq_left hij, ite_eq_left hij, RatQ.one_mul]
      · rw [ite_eq_right hij, ite_eq_right hij, RatQ.zero_mul]
    rw [h, finSum_ite_eq' d i v]
  rw [hid]

theorem orthogonal_preserves_normSq {d : Nat} (Q : Mat d d) (hQ : IsOrthogonalMat Q) (v : Vec d) :
    vecNormSq d (matVecMul Q v) = vecNormSq d v :=
  orthogonal_preserves_dot Q hQ v v

/-- Non-Normal Obstruction Theorem: any operator `T` with strictly positive commutator
defect `||T^T T - T T^T||_F^2 > 0` cannot be realized as an undirected symmetric sheaf
Laplacian `B^T B` for any coboundary matrix `B`. -/
theorem nonnormal_not_sheafLaplacian {n : Nat} (T : Mat n n) (hpos : (0 : RatQ) < henriciDefectSq T) :
    ¬ ∃ (m : Nat) (B : Mat m n), sheafLaplacian B = T := by
  rintro ⟨m, B, hBT⟩
  have hz : henriciDefectSq T = 0 := by
    rw [← hBT]
    exact sheafLaplacian_henrici_zero B
  rw [hz] at hpos
  exact RatQ.lt_irrefl 0 hpos

-- ============================================================================
-- 3. Directed Non-Normal Transport Operators & Transient Norm Amplification
-- ============================================================================

def jordanShear (α : RatQ) : Mat 2 2 := fun i j =>
  match i.val, j.val with
  | 0, 1 => α
  | _, _ => 0

theorem jordanShear_sq_zero (α : RatQ) :
    matMul (jordanShear α) (jordanShear α) = matZero 2 2 := by
  funext i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  unfold matMul matZero
  change ((0 : RatQ) + jordanShear α ⟨iv, hiv⟩ ⟨0, by omega⟩ * jordanShear α ⟨0, by omega⟩ ⟨jv, hjv⟩)
      + jordanShear α ⟨iv, hiv⟩ ⟨1, by omega⟩ * jordanShear α ⟨1, by omega⟩ ⟨jv, hjv⟩ = 0
  match iv, jv with
  | 0, 0 => change ((0 : RatQ) + 0 * 0) + α * 0 = 0; rw [RatQ.zero_mul, RatQ.mul_zero, RatQ.add_zero, RatQ.add_zero]
  | 0, 1 => change ((0 : RatQ) + 0 * α) + α * 0 = 0; rw [RatQ.zero_mul, RatQ.mul_zero, RatQ.add_zero, RatQ.add_zero]
  | 1, 0 => change ((0 : RatQ) + 0 * 0) + 0 * 0 = 0; rw [RatQ.zero_mul, RatQ.add_zero, RatQ.add_zero]
  | 1, 1 => change ((0 : RatQ) + 0 * α) + 0 * 0 = 0; rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.add_zero, RatQ.add_zero]
  | _ + 2, _ => omega
  | _, _ + 2 => omega

private theorem mat2_ext {A B : Mat 2 2}
    (h00 : A ⟨0, by omega⟩ ⟨0, by omega⟩ = B ⟨0, by omega⟩ ⟨0, by omega⟩)
    (h01 : A ⟨0, by omega⟩ ⟨1, by omega⟩ = B ⟨0, by omega⟩ ⟨1, by omega⟩)
    (h10 : A ⟨1, by omega⟩ ⟨0, by omega⟩ = B ⟨1, by omega⟩ ⟨0, by omega⟩)
    (h11 : A ⟨1, by omega⟩ ⟨1, by omega⟩ = B ⟨1, by omega⟩ ⟨1, by omega⟩) : A = B := by
  funext i j
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => exact h00
  | 0, 1 => exact h01
  | 1, 0 => exact h10
  | 1, 1 => exact h11
  | _ + 2, _ => omega
  | _, _ + 2 => omega

private theorem mat3_ext {A B : Mat 3 3}
    (h00 : A ⟨0, by omega⟩ ⟨0, by omega⟩ = B ⟨0, by omega⟩ ⟨0, by omega⟩)
    (h01 : A ⟨0, by omega⟩ ⟨1, by omega⟩ = B ⟨0, by omega⟩ ⟨1, by omega⟩)
    (h02 : A ⟨0, by omega⟩ ⟨2, by omega⟩ = B ⟨0, by omega⟩ ⟨2, by omega⟩)
    (h10 : A ⟨1, by omega⟩ ⟨0, by omega⟩ = B ⟨1, by omega⟩ ⟨0, by omega⟩)
    (h11 : A ⟨1, by omega⟩ ⟨1, by omega⟩ = B ⟨1, by omega⟩ ⟨1, by omega⟩)
    (h12 : A ⟨1, by omega⟩ ⟨2, by omega⟩ = B ⟨1, by omega⟩ ⟨2, by omega⟩)
    (h20 : A ⟨2, by omega⟩ ⟨0, by omega⟩ = B ⟨2, by omega⟩ ⟨0, by omega⟩)
    (h21 : A ⟨2, by omega⟩ ⟨1, by omega⟩ = B ⟨2, by omega⟩ ⟨1, by omega⟩)
    (h22 : A ⟨2, by omega⟩ ⟨2, by omega⟩ = B ⟨2, by omega⟩ ⟨2, by omega⟩) : A = B := by
  funext i j
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  match iv, jv with
  | 0, 0 => exact h00 | 0, 1 => exact h01 | 0, 2 => exact h02
  | 1, 0 => exact h10 | 1, 1 => exact h11 | 1, 2 => exact h12
  | 2, 0 => exact h20 | 2, 1 => exact h21 | 2, 2 => exact h22
  | _ + 3, _ => omega | _, _ + 3 => omega

private theorem vec2_ext {u v : Vec 2}
    (h0 : u ⟨0, by omega⟩ = v ⟨0, by omega⟩)
    (h1 : u ⟨1, by omega⟩ = v ⟨1, by omega⟩) : u = v := by
  funext i
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => exact h0
  | 1 => exact h1
  | _ + 2 => omega

/-- Every rational eigenvalue of `jordanShear α` is identically `0` (spectral radius `rho = 0`). -/
theorem jordanShear_eigenvalue_zero (α lam : RatQ) (v : Vec 2)
    (hv : v ≠ vecZero 2) (heig : matVecMul (jordanShear α) v = vecScale lam v) : lam = 0 := by
  have hsq : matVecMul (matMul (jordanShear α) (jordanShear α)) v = vecScale (lam * lam) v := by
    rw [matMul_vecMul, heig, matVecMul_scale, heig]
    funext i
    unfold vecScale
    exact (RatQ.mul_assoc lam lam (v i)).symm
  rw [jordanShear_sq_zero α] at hsq
  have hz : matVecMul (matZero 2 2) v = vecZero 2 := by
    funext i
    unfold matVecMul matZero vecZero
    rw [finSum_congr 2 (fun _ => RatQ.zero_mul _), finSum_const_zero]
  rw [hz] at hsq
  by_cases hl : lam = 0
  · exact hl
  · exfalso
    apply hv
    funext i
    have hi := congrFun hsq i
    unfold vecZero vecScale at hi
    have hll : lam * lam ≠ 0 := RatQ.mul_ne_zero hl hl
    rcases RatQ.mul_eq_zero.mp hi.symm with h0 | hvi
    · exact absurd h0 hll
    · exact hvi

theorem jordanShear_henrici_defect_exact (α : RatQ) :
    henriciDefectSq (jordanShear α) = (2 : RatQ) * (α * α * (α * α)) := by
  have hdef : ∀ (i j : Fin 2), matNormalDefect (jordanShear α) i j =
      match i.val, j.val with
      | 0, 0 => -(α * α)
      | 1, 1 => α * α
      | _, _ => 0 := by
    intro i j
    rcases i with ⟨iv, hiv⟩
    rcases j with ⟨jv, hjv⟩
    unfold matNormalDefect matComm matSub matMul matTranspose
    change (((0 : RatQ) + jordanShear α ⟨0, by omega⟩ ⟨iv, hiv⟩ * jordanShear α ⟨0, by omega⟩ ⟨jv, hjv⟩)
        + jordanShear α ⟨1, by omega⟩ ⟨iv, hiv⟩ * jordanShear α ⟨1, by omega⟩ ⟨jv, hjv⟩)
      - (((0 : RatQ) + jordanShear α ⟨iv, hiv⟩ ⟨0, by omega⟩ * jordanShear α ⟨jv, hjv⟩ ⟨0, by omega⟩)
        + jordanShear α ⟨iv, hiv⟩ ⟨1, by omega⟩ * jordanShear α ⟨jv, hjv⟩ ⟨1, by omega⟩) = _
    match iv, jv with
    | 0, 0 =>
        change (((0 : RatQ) + 0 * 0) + 0 * 0) - (((0 : RatQ) + 0 * 0) + α * α) = -(α * α)
        rw [RatQ.zero_mul, RatQ.add_zero, RatQ.zero_add, RatQ.zero_sub, RatQ.zero_add]
    | 0, 1 =>
        change (((0 : RatQ) + 0 * α) + 0 * 0) - (((0 : RatQ) + 0 * 0) + α * 0) = 0
        rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.mul_zero, RatQ.add_zero, RatQ.sub_self]
    | 1, 0 =>
        change (((0 : RatQ) + α * 0) + 0 * 0) - (((0 : RatQ) + 0 * 0) + 0 * α) = 0
        rw [RatQ.mul_zero, RatQ.zero_mul, RatQ.zero_mul, RatQ.add_zero, RatQ.sub_self]
    | 1, 1 =>
        change (((0 : RatQ) + α * α) + 0 * 0) - (((0 : RatQ) + 0 * 0) + 0 * 0) = α * α
        rw [RatQ.zero_mul, RatQ.zero_add, RatQ.add_zero, RatQ.add_zero, RatQ.add_zero, RatQ.sub_zero]
    | _ + 2, _ => omega
    | _, _ + 2 => omega
  unfold henriciDefectSq matFrobSq
  change ((0 : RatQ)
      + (((0 : RatQ)
          + matNormalDefect (jordanShear α) ⟨0, by omega⟩ ⟨0, by omega⟩ * matNormalDefect (jordanShear α) ⟨0, by omega⟩ ⟨0, by omega⟩)
        + matNormalDefect (jordanShear α) ⟨0, by omega⟩ ⟨1, by omega⟩ * matNormalDefect (jordanShear α) ⟨0, by omega⟩ ⟨1, by omega⟩))
      + (((0 : RatQ)
          + matNormalDefect (jordanShear α) ⟨1, by omega⟩ ⟨0, by omega⟩ * matNormalDefect (jordanShear α) ⟨1, by omega⟩ ⟨0, by omega⟩)
        + matNormalDefect (jordanShear α) ⟨1, by omega⟩ ⟨1, by omega⟩ * matNormalDefect (jordanShear α) ⟨1, by omega⟩ ⟨1, by omega⟩)
      = (2 : RatQ) * (α * α * (α * α))
  rw [hdef ⟨0, by omega⟩ ⟨0, by omega⟩, hdef ⟨0, by omega⟩ ⟨1, by omega⟩,
      hdef ⟨1, by omega⟩ ⟨0, by omega⟩, hdef ⟨1, by omega⟩ ⟨1, by omega⟩]
  change ((0 : RatQ) + (((0 : RatQ) + (-(α * α)) * (-(α * α))) + 0 * 0))
      + (((0 : RatQ) + 0 * 0) + (α * α) * (α * α)) = (2 : RatQ) * (α * α * (α * α))
  rw [RatQ.neg_mul_neg, RatQ.zero_mul, RatQ.zero_add, RatQ.zero_add, RatQ.zero_add,
      RatQ.add_zero, RatQ.zero_add]
  have h2 : (2 : RatQ) = (1 : RatQ) + (1 : RatQ) := by decide
  rw [h2, RatQ.right_distrib, RatQ.one_mul]

theorem jordanShear_henrici_defect_pos {α : RatQ} (hα : α ≠ 0) :
    (0 : RatQ) < henriciDefectSq (jordanShear α) := by
  rw [jordanShear_henrici_defect_exact]
  have h2 : (0 : RatQ) < 2 := by decide
  have ha2 : (0 : RatQ) < α * α := RatQ.sq_pos_of_ne_zero hα
  exact RatQ.mul_pos h2 (RatQ.mul_pos ha2 ha2)

/-- Transient norm amplification of a nilpotent Jordan shear block:
despite spectral radius `0`, `||J(alpha) e_1||^2 = alpha^2 > 0`, and for `alpha = 2`,
`||J(2) e_1||^2 = 4 > 1 = ||e_1||^2` while `||J(2)^2 e_1||^2 = 0`. -/
theorem jordanShear_transient_amplification (α : RatQ) :
    vecNormSq 2 (vecBasis 2 ⟨1, by omega⟩) = 1
    ∧ vecNormSq 2 (matVecMul (jordanShear α) (vecBasis 2 ⟨1, by omega⟩)) = α * α
    ∧ vecNormSq 2 (matVecMul (matMul (jordanShear α) (jordanShear α)) (vecBasis 2 ⟨1, by omega⟩)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · unfold vecNormSq vecDot matVecMul vecBasis
    change ((0 : RatQ)
        + (((0 : RatQ) + jordanShear α ⟨0, by omega⟩ ⟨0, by omega⟩ * (0 : RatQ))
            + jordanShear α ⟨0, by omega⟩ ⟨1, by omega⟩ * (1 : RatQ))
          * (((0 : RatQ) + jordanShear α ⟨0, by omega⟩ ⟨0, by omega⟩ * (0 : RatQ))
            + jordanShear α ⟨0, by omega⟩ ⟨1, by omega⟩ * (1 : RatQ)))
        + (((0 : RatQ) + jordanShear α ⟨1, by omega⟩ ⟨0, by omega⟩ * (0 : RatQ))
            + jordanShear α ⟨1, by omega⟩ ⟨1, by omega⟩ * (1 : RatQ))
          * (((0 : RatQ) + jordanShear α ⟨1, by omega⟩ ⟨0, by omega⟩ * (0 : RatQ))
            + jordanShear α ⟨1, by omega⟩ ⟨1, by omega⟩ * (1 : RatQ))
        = α * α
    change ((0 : RatQ) + (((0 : RatQ) + 0 * 0) + α * 1) * (((0 : RatQ) + 0 * 0) + α * 1))
        + (((0 : RatQ) + 0 * 0) + 0 * 1) * (((0 : RatQ) + 0 * 0) + 0 * 1) = α * α
    rw [RatQ.zero_mul, RatQ.zero_mul, RatQ.mul_one, RatQ.add_zero, RatQ.zero_add,
        RatQ.zero_add, RatQ.add_zero, RatQ.zero_mul, RatQ.add_zero]
  · rw [jordanShear_sq_zero α]
    have hz : matVecMul (matZero 2 2) (vecBasis 2 ⟨1, by omega⟩) = vecZero 2 := by
      funext i
      unfold matVecMul matZero vecZero
      rw [finSum_congr 2 (fun _ => RatQ.zero_mul _), finSum_const_zero]
    rw [hz]
    exact (vecNormSq_eq_zero_iff 2 (vecZero 2)).mpr rfl

theorem jordanShear_not_sheafLaplacian {α : RatQ} (hα : α ≠ 0) :
    ¬ ∃ (m : Nat) (B : Mat m 2), sheafLaplacian B = jordanShear α :=
  nonnormal_not_sheafLaplacian (jordanShear α) (jordanShear_henrici_defect_pos hα)

/-- Explicit 3-node directed chain transport operator (`2 -> 1 -> 0` with edge gain `2`). -/
def directedChain3 : Mat 3 3 := fun i j =>
  match i.val, j.val with
  | 0, 1 => 2
  | 1, 2 => 2
  | _, _ => 0

/-- Multi-step transient norm amplification & non-normal obstruction witness on a 3-node
directed chain: `T^3 = 0` (nilpotent), `||[T^T, T]||_F^2 = 32 > 0`, and
`||e_2||^2 = 1 < ||T e_2||^2 = 4 < ||T^2 e_2||^2 = 16`, then `||T^3 e_2||^2 = 0`. -/
theorem directedChain3_witness :
    matMul (matMul directedChain3 directedChain3) directedChain3 = matZero 3 3
    ∧ henriciDefectSq directedChain3 = (32 : RatQ)
    ∧ (0 : RatQ) < henriciDefectSq directedChain3
    ∧ vecNormSq 3 (vecBasis 3 ⟨2, by omega⟩) = 1
    ∧ vecNormSq 3 (matVecMul directedChain3 (vecBasis 3 ⟨2, by omega⟩)) = 4
    ∧ vecNormSq 3 (matVecMul (matMul directedChain3 directedChain3) (vecBasis 3 ⟨2, by omega⟩)) = 16
    ∧ (¬ ∃ (m : Nat) (B : Mat m 3), sheafLaplacian B = directedChain3) := by
  have hdef : henriciDefectSq directedChain3 = (32 : RatQ) := by decide
  have hpos : (0 : RatQ) < henriciDefectSq directedChain3 := by rw [hdef]; decide
  refine ⟨?_, hdef, hpos, ?_, ?_, ?_, nonnormal_not_sheafLaplacian directedChain3 hpos⟩
  · exact mat3_ext (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · decide
  · decide
  · decide

-- ============================================================================
-- 4. Rational SO(2), Circulant Orthogonal Transport, & C_3 / C_4 Cycle Holonomy
-- ============================================================================

def so2Mat (c s : RatQ) : Mat 2 2 := fun i j =>
  match i.val, j.val with
  | 0, 0 => c
  | 0, 1 => -s
  | 1, 0 => s
  | 1, 1 => c
  | _, _ => 0

def det2Mat (A : Mat 2 2) : RatQ :=
  A ⟨0, by omega⟩ ⟨0, by omega⟩ * A ⟨1, by omega⟩ ⟨1, by omega⟩
  - A ⟨0, by omega⟩ ⟨1, by omega⟩ * A ⟨1, by omega⟩ ⟨0, by omega⟩

theorem so2Mat_transpose (c s : RatQ) :
    matTranspose (so2Mat c s) = so2Mat c (-s) := by
  funext i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  unfold matTranspose
  match iv, jv with
  | 0, 0 => rfl
  | 0, 1 => change s = -(-s); exact (RatQ.neg_neg s).symm
  | 1, 0 => rfl
  | 1, 1 => rfl
  | _ + 2, _ => omega
  | _, _ + 2 => omega

theorem so2Mat_mul (c1 s1 c2 s2 : RatQ) :
    matMul (so2Mat c1 s1) (so2Mat c2 s2) = so2Mat (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) := by
  funext i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  unfold matMul
  change ((0 : RatQ) + so2Mat c1 s1 ⟨iv, hiv⟩ ⟨0, by omega⟩ * so2Mat c2 s2 ⟨0, by omega⟩ ⟨jv, hjv⟩)
      + so2Mat c1 s1 ⟨iv, hiv⟩ ⟨1, by omega⟩ * so2Mat c2 s2 ⟨1, by omega⟩ ⟨jv, hjv⟩ = _
  match iv, jv with
  | 0, 0 =>
      change ((0 : RatQ) + c1 * c2) + (-s1) * s2 = c1 * c2 - s1 * s2
      rw [RatQ.zero_add, RatQ.neg_mul, RatQ.sub_eq_add_neg]
  | 0, 1 =>
      change ((0 : RatQ) + c1 * (-s2)) + (-s1) * c2 = -(s1 * c2 + c1 * s2)
      rw [RatQ.zero_add, RatQ.mul_neg, RatQ.neg_mul, RatQ.neg_add, RatQ.add_comm]
  | 1, 0 =>
      change ((0 : RatQ) + s1 * c2) + c1 * s2 = s1 * c2 + c1 * s2
      rw [RatQ.zero_add]
  | 1, 1 =>
      change ((0 : RatQ) + s1 * (-s2)) + c1 * c2 = c1 * c2 - s1 * s2
      rw [RatQ.zero_add, RatQ.mul_neg, RatQ.add_comm, RatQ.sub_eq_add_neg]
  | _ + 2, _ => omega
  | _, _ + 2 => omega

theorem so2Mat_comm (c1 s1 c2 s2 : RatQ) :
    matMul (so2Mat c1 s1) (so2Mat c2 s2) = matMul (so2Mat c2 s2) (so2Mat c1 s1) := by
  rw [so2Mat_mul, so2Mat_mul, RatQ.mul_comm c1 c2, RatQ.mul_comm s1 s2,
      RatQ.mul_comm s1 c2, RatQ.mul_comm c1 s2, RatQ.add_comm]

theorem so2Mat_id : so2Mat 1 0 = matId 2 := by
  funext i j
  rcases i with ⟨iv, hiv⟩
  rcases j with ⟨jv, hjv⟩
  unfold matId
  match iv, jv with
  | 0, 0 => rfl
  | 0, 1 => change -(0 : RatQ) = 0; exact RatQ.neg_zero
  | 1, 0 => rfl
  | 1, 1 => rfl
  | _ + 2, _ => omega
  | _, _ + 2 => omega

theorem so2Mat_orthogonal {c s : RatQ} (hunit : c * c + s * s = 1) :
    IsOrthogonalMat (so2Mat c s) ∧ det2Mat (so2Mat c s) = 1 := by
  have h1 : matMul (matTranspose (so2Mat c s)) (so2Mat c s) = matId 2 := by
    rw [so2Mat_transpose, so2Mat_mul, RatQ.neg_mul, RatQ.sub_eq_add_neg, RatQ.neg_neg,
        hunit, RatQ.neg_mul, RatQ.mul_comm c s, RatQ.neg_add_cancel, so2Mat_id]
  have h2 : matMul (so2Mat c s) (matTranspose (so2Mat c s)) = matId 2 := by
    rw [so2Mat_transpose, so2Mat_comm, ← so2Mat_transpose, h1]
  have hdet : det2Mat (so2Mat c s) = 1 := by
    unfold det2Mat
    change c * c - (-s) * s = 1
    rw [RatQ.neg_mul, RatQ.sub_eq_add_neg, RatQ.neg_neg, hunit]
  exact ⟨⟨h1, h2⟩, hdet⟩

/-- Exact rational Cayley parameterization of `SO(2)`:
`R(t) = ((1 - t^2)/(1 + t^2), 2t/(1 + t^2))`. -/
def cayleySO2 (t : RatQ) : Mat 2 2 :=
  so2Mat (((1 : RatQ) - t * t) / ((1 : RatQ) + t * t))
         (((2 : RatQ) * t) / ((1 : RatQ) + t * t))

theorem one_add_sq_pos (t : RatQ) : (0 : RatQ) < (1 : RatQ) + t * t :=
  RatQ.add_pos_of_pos_of_nonneg RatQ.zero_lt_one (RatQ.sq_nonneg t)

theorem cayleySO2_unit_circle (t : RatQ) :
    let d := (1 : RatQ) + t * t
    let c := ((1 : RatQ) - t * t) / d
    let s := ((2 : RatQ) * t) / d
    c * c + s * s = 1 := by
  intro d c s
  have hd_pos : (0 : RatQ) < d := one_add_sq_pos t
  have hd_ne : d ≠ 0 := RatQ.ne_of_gt hd_pos
  have h4t : ((2 : RatQ) * t) * ((2 : RatQ) * t) = (4 : RatQ) * (t * t) := by
    have h22 : (2 : RatQ) * (2 : RatQ) = (4 : RatQ) := by decide
    calc ((2 : RatQ) * t) * ((2 : RatQ) * t)
        = (2 : RatQ) * (t * ((2 : RatQ) * t)) := RatQ.mul_assoc _ _ _
      _ = (2 : RatQ) * ((2 : RatQ) * (t * t)) := by rw [RatQ.mul_left_comm t (2 : RatQ) t]
      _ = ((2 : RatQ) * (2 : RatQ)) * (t * t) := (RatQ.mul_assoc _ _ _).symm
      _ = (4 : RatQ) * (t * t) := by rw [h22]
  have hnum : ((1 : RatQ) - t * t) * ((1 : RatQ) - t * t) + ((2 : RatQ) * t) * ((2 : RatQ) * t)
      = d * d := by
    change ((1 : RatQ) - t * t) * ((1 : RatQ) - t * t) + ((2 : RatQ) * t) * ((2 : RatQ) * t)
        = ((1 : RatQ) + t * t) * ((1 : RatQ) + t * t)
    rw [h4t]
    generalize t * t = u
    have h4 : (4 : RatQ) * u = u + u + u + u := by
      have h41 : (4 : RatQ) = (((1 : RatQ) + 1) + 1) + 1 := by decide
      rw [h41, RatQ.right_distrib, RatQ.right_distrib, RatQ.right_distrib, RatQ.one_mul]
    rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.one_mul, RatQ.mul_one]
    rw [RatQ.right_distrib (1 : RatQ) u (1 + u), RatQ.left_distrib (1 : RatQ) 1 u,
        RatQ.left_distrib u 1 u, RatQ.one_mul, RatQ.mul_one, RatQ.mul_one]
    rw [h4, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg]
    calc ((1 + -u) + (-u + u * u)) + (u + u + u + u)
        = ((1 + (-u + -u)) + u * u) + ((u + u) + (u + u)) := by
            rw [← RatQ.add_assoc (1 + -u) (-u) (u * u), RatQ.add_assoc 1 (-u) (-u),
                RatQ.add_assoc (u + u) u u]
      _ = ((1 + (-u + -u)) + (u + u)) + (u * u + (u + u)) := by
            rw [RatQ.add_assoc (1 + (-u + -u)) (u * u),
                RatQ.add_left_comm (u * u) (u + u) (u + u),
                ← RatQ.add_assoc (1 + (-u + -u)) (u + u)]
      _ = (1 + (u + u)) + u * u := by
            have hcancel : (-u + -u) + (u + u) = 0 := by
              rw [RatQ.add_assoc (-u) (-u) (u + u),
                  ← RatQ.add_assoc (-u) u u, RatQ.neg_add_cancel, RatQ.zero_add,
                  RatQ.neg_add_cancel]
            rw [RatQ.add_assoc 1 (-u + -u) (u + u), hcancel, RatQ.add_zero,
                RatQ.add_comm (u * u) (u + u), ← RatQ.add_assoc 1 (u + u) (u * u)]
      _ = (1 + u) + (u + u * u) := by
            rw [← RatQ.add_assoc 1 u u, RatQ.add_assoc (1 + u) u (u * u)]
  have hprod : (c * c + s * s) * (d * d) = 1 * (d * d) := by
    rw [RatQ.right_distrib, RatQ.one_mul]
    have hc : (c * c) * (d * d) = ((1 : RatQ) - t * t) * ((1 : RatQ) - t * t) := by
      calc (c * c) * (d * d)
          = (c * d) * (c * d) := by
              rw [RatQ.mul_assoc c c (d * d), RatQ.mul_left_comm c d d,
                  ← RatQ.mul_assoc c d (c * d)]
        _ = ((1 : RatQ) - t * t) * ((1 : RatQ) - t * t) := by
              rw [RatQ.div_mul_cancel _ hd_ne]
    have hs : (s * s) * (d * d) = ((2 : RatQ) * t) * ((2 : RatQ) * t) := by
      calc (s * s) * (d * d)
          = (s * d) * (s * d) := by
              rw [RatQ.mul_assoc s s (d * d), RatQ.mul_left_comm s d d,
                  ← RatQ.mul_assoc s d (s * d)]
        _ = ((2 : RatQ) * t) * ((2 : RatQ) * t) := by
              rw [RatQ.div_mul_cancel _ hd_ne]
    rw [hc, hs, hnum]
  have hd2_ne : d * d ≠ 0 := RatQ.mul_ne_zero hd_ne hd_ne
  calc c * c + s * s
      = ((c * c + s * s) * (d * d)) / (d * d) := (RatQ.mul_div_cancel _ hd2_ne).symm
    _ = (1 * (d * d)) / (d * d) := by rw [hprod]
    _ = 1 := RatQ.mul_div_cancel 1 hd2_ne

theorem cayleySO2_orthogonal_and_det_one (t : RatQ) :
    IsOrthogonalMat (cayleySO2 t) ∧ det2Mat (cayleySO2 t) = 1 :=
  so2Mat_orthogonal (cayleySO2_unit_circle t)

theorem cayleySO2_preserves_normSq (t : RatQ) (v : Vec 2) :
    vecNormSq 2 (matVecMul (cayleySO2 t) v) = vecNormSq 2 v :=
  orthogonal_preserves_normSq (cayleySO2 t) (cayleySO2_orthogonal_and_det_one t).1 v

/-- 3x3 Circulant cyclic shift matrix `C_3` (commutes with cyclic shifts, orthogonal, `C_3^3 = I_3`). -/
def circulantShift3 : Mat 3 3 := fun i j =>
  if (i.val + 1) % 3 = j.val then 1 else 0

theorem circulantShift3_orthogonal_and_order3 :
    IsOrthogonalMat circulantShift3
    ∧ matMul (matMul circulantShift3 circulantShift3) circulantShift3 = matId 3 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact mat3_ext (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact mat3_ext (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · exact mat3_ext (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

-- Cycle Holonomy on C_3 and C_4

def holonomyC3 {d : Nat} (P01 P12 P20 : Mat d d) : Mat d d :=
  matMul P20 (matMul P12 P01)

def holonomyC4 {d : Nat} (P01 P12 P23 P30 : Mat d d) : Mat d d :=
  matMul P30 (matMul P23 (matMul P12 P01))

/-- Gauge conjugacy of `C_3` cycle holonomy under orthogonal vertex gauge transformations
`P'_{uv} = G_v P_{uv} G_u^T`: `Omega'_{C_3} = G_0 Omega_{C_3} G_0^T`. -/
theorem holonomyC3_gauge_conjugate {d : Nat} (P01 P12 P20 G0 G1 G2 : Mat d d)
    (hG1 : IsOrthogonalMat G1) (hG2 : IsOrthogonalMat G2) :
    holonomyC3 (matMul (matMul G1 P01) (matTranspose G0))
               (matMul (matMul G2 P12) (matTranspose G1))
               (matMul (matMul G0 P20) (matTranspose G2))
      = matMul (matMul G0 (holonomyC3 P01 P12 P20)) (matTranspose G0) := by
  unfold holonomyC3
  calc matMul (matMul (matMul G0 P20) (matTranspose G2))
        (matMul (matMul (matMul G2 P12) (matTranspose G1)) (matMul (matMul G1 P01) (matTranspose G0)))
      = matMul (matMul G0 P20)
          (matMul (matTranspose G2)
            (matMul (matMul G2 P12)
              (matMul (matTranspose G1) (matMul (matMul G1 P01) (matTranspose G0))))) := by
          rw [matMul_assoc (matMul G0 P20) (matTranspose G2),
              matMul_assoc (matMul G2 P12) (matTranspose G1)]
    _ = matMul (matMul G0 P20)
          (matMul (matMul (matTranspose G2) G2)
            (matMul P12
              (matMul (matMul (matTranspose G1) G1) (matMul P01 (matTranspose G0))))) := by
          rw [matMul_assoc G1 P01 (matTranspose G0),
              ← matMul_assoc (matTranspose G1) G1 (matMul P01 (matTranspose G0)),
              matMul_assoc G2 P12,
              ← matMul_assoc (matTranspose G2) G2]
    _ = matMul (matMul G0 P20) (matMul P12 (matMul P01 (matTranspose G0))) := by
          rw [hG1.1, hG2.1, matId_mul, matId_mul]
    _ = matMul (matMul G0 (matMul P20 (matMul P12 P01))) (matTranspose G0) := by
          rw [← matMul_assoc P12 P01 (matTranspose G0),
              ← matMul_assoc (matMul G0 P20) (matMul P12 P01) (matTranspose G0),
              matMul_assoc G0 P20 (matMul P12 P01)]

/-- Flatness (`Omega_{C_3} = I_d`) is invariant under orthogonal vertex gauge transformations. -/
theorem holonomyC3_flat_gauge_invariant {d : Nat} (P01 P12 P20 G0 G1 G2 : Mat d d)
    (hG0 : IsOrthogonalMat G0) (hG1 : IsOrthogonalMat G1) (hG2 : IsOrthogonalMat G2) :
    holonomyC3 (matMul (matMul G1 P01) (matTranspose G0))
               (matMul (matMul G2 P12) (matTranspose G1))
               (matMul (matMul G0 P20) (matTranspose G2)) = matId d
    ↔ holonomyC3 P01 P12 P20 = matId d := by
  rw [holonomyC3_gauge_conjugate P01 P12 P20 G0 G1 G2 hG1 hG2]
  constructor
  · intro h
    calc holonomyC3 P01 P12 P20
        = matMul (matId d) (matMul (holonomyC3 P01 P12 P20) (matId d)) := by rw [matId_mul, matMul_id]
      _ = matMul (matMul (matTranspose G0) G0)
            (matMul (holonomyC3 P01 P12 P20) (matMul (matTranspose G0) G0)) := by rw [hG0.1]
      _ = matMul (matTranspose G0)
            (matMul (matMul (matMul G0 (holonomyC3 P01 P12 P20)) (matTranspose G0)) G0) := by
          rw [matMul_assoc (matTranspose G0) G0,
              ← matMul_assoc G0 (holonomyC3 P01 P12 P20) (matMul (matTranspose G0) G0),
              ← matMul_assoc (matMul G0 (holonomyC3 P01 P12 P20)) (matTranspose G0) G0]
      _ = matMul (matTranspose G0) (matMul (matId d) G0) := by rw [h]
      _ = matId d := by rw [matId_mul, hG0.1]
  · intro h
    rw [h, matMul_id, hG0.2]

/-- Gauge conjugacy of `C_4` cycle holonomy under orthogonal vertex gauge transformations. -/
theorem holonomyC4_gauge_conjugate {d : Nat} (P01 P12 P23 P30 G0 G1 G2 G3 : Mat d d)
    (hG1 : IsOrthogonalMat G1) (hG2 : IsOrthogonalMat G2) (hG3 : IsOrthogonalMat G3) :
    holonomyC4 (matMul (matMul G1 P01) (matTranspose G0))
               (matMul (matMul G2 P12) (matTranspose G1))
               (matMul (matMul G3 P23) (matTranspose G2))
               (matMul (matMul G0 P30) (matTranspose G3))
      = matMul (matMul G0 (holonomyC4 P01 P12 P23 P30)) (matTranspose G0) := by
  unfold holonomyC4
  have h12 : matMul (matMul (matMul G2 P12) (matTranspose G1)) (matMul (matMul G1 P01) (matTranspose G0))
      = matMul (matMul G2 (matMul P12 P01)) (matTranspose G0) := by
    rw [matMul_assoc (matMul G2 P12) (matTranspose G1),
        matMul_assoc G1 P01 (matTranspose G0),
        ← matMul_assoc (matTranspose G1) G1 (matMul P01 (matTranspose G0)),
        hG1.1, matId_mul,
        matMul_assoc G2 P12 (matMul P01 (matTranspose G0)),
        ← matMul_assoc P12 P01 (matTranspose G0),
        ← matMul_assoc G2 (matMul P12 P01) (matTranspose G0)]
  rw [h12]
  have h23 : matMul (matMul (matMul G3 P23) (matTranspose G2)) (matMul (matMul G2 (matMul P12 P01)) (matTranspose G0))
      = matMul (matMul G3 (matMul P23 (matMul P12 P01))) (matTranspose G0) := by
    rw [matMul_assoc (matMul G3 P23) (matTranspose G2),
        matMul_assoc G2 (matMul P12 P01) (matTranspose G0),
        ← matMul_assoc (matTranspose G2) G2 (matMul (matMul P12 P01) (matTranspose G0)),
        hG2.1, matId_mul,
        matMul_assoc G3 P23 (matMul (matMul P12 P01) (matTranspose G0)),
        ← matMul_assoc P23 (matMul P12 P01) (matTranspose G0),
        ← matMul_assoc G3 (matMul P23 (matMul P12 P01)) (matTranspose G0)]
  rw [h23]
  rw [matMul_assoc (matMul G0 P30) (matTranspose G3),
      matMul_assoc G3 (matMul P23 (matMul P12 P01)) (matTranspose G0),
      ← matMul_assoc (matTranspose G3) G3 (matMul (matMul P23 (matMul P12 P01)) (matTranspose G0)),
      hG3.1, matId_mul,
      matMul_assoc G0 P30 (matMul (matMul P23 (matMul P12 P01)) (matTranspose G0)),
      ← matMul_assoc P30 (matMul P23 (matMul P12 P01)) (matTranspose G0),
      ← matMul_assoc G0 (matMul P30 (matMul P23 (matMul P12 P01))) (matTranspose G0)]

theorem cycle3_harmonic_fixed_point {d : Nat} (P01 P12 P20 : Mat d d) (x0 x1 x2 : Vec d)
    (h01 : matVecMul P01 x0 = x1) (h12 : matVecMul P12 x1 = x2) (h20 : matVecMul P20 x2 = x0) :
    matVecMul (holonomyC3 P01 P12 P20) x0 = x0 := by
  unfold holonomyC3
  rw [matMul_vecMul, matMul_vecMul, h01, h12, h20]

theorem cycle4_harmonic_fixed_point {d : Nat} (P01 P12 P23 P30 : Mat d d) (x0 x1 x2 x3 : Vec d)
    (h01 : matVecMul P01 x0 = x1) (h12 : matVecMul P12 x1 = x2)
    (h23 : matVecMul P23 x2 = x3) (h30 : matVecMul P30 x3 = x0) :
    matVecMul (holonomyC4 P01 P12 P23 P30) x0 = x0 := by
  unfold holonomyC4
  rw [matMul_vecMul, matMul_vecMul, matMul_vecMul, h01, h12, h23, h30]

/-- Non-trivial `SO(2)` rotation has NO nonzero fixed vector: if `c^2 + s^2 = 1` and `c ≠ 1`,
then `so2Mat c s * v = v -> v = 0`. -/
theorem so2_no_nonzero_fixed_point {c s : RatQ} (hunit : c * c + s * s = 1) (hne : c ≠ 1)
    (v : Vec 2) (hfix : matVecMul (so2Mat c s) v = v) : v = vecZero 2 := by
  have h0 := congrFun hfix ⟨0, by omega⟩
  have h1 := congrFun hfix ⟨1, by omega⟩
  unfold matVecMul at h0 h1
  change ((0 : RatQ) + c * v ⟨0, by omega⟩) + (-s) * v ⟨1, by omega⟩ = v ⟨0, by omega⟩ at h0
  change ((0 : RatQ) + s * v ⟨0, by omega⟩) + c * v ⟨1, by omega⟩ = v ⟨1, by omega⟩ at h1
  rw [RatQ.zero_add, RatQ.neg_mul] at h0
  rw [RatQ.zero_add] at h1
  let v0 := v ⟨0, by omega⟩
  let v1 := v ⟨1, by omega⟩
  change c * v0 + -(s * v1) = v0 at h0
  change s * v0 + c * v1 = v1 at h1
  -- From h0: (1 - c) v0 = -s v1; from h1: (1 - c) v1 = s v0
  have e0 : (1 - c) * v0 = -(s * v1) := by
    rw [RatQ.sub_mul, RatQ.one_mul]
    calc v0 - c * v0
        = (c * v0 + -(s * v1)) - c * v0 := by rw [h0]
      _ = (-(s * v1) + c * v0) - c * v0 := by rw [RatQ.add_comm]
      _ = -(s * v1) := RatQ.add_sub_cancel _ _
  have e1 : (1 - c) * v1 = s * v0 := by
    rw [RatQ.sub_mul, RatQ.one_mul]
    calc v1 - c * v1
        = (s * v0 + c * v1) - c * v1 := by rw [h1]
      _ = s * v0 := RatQ.add_sub_cancel _ _
  -- Multiply by (1 - c): ((1 - c)^2 + s^2) * v0 = 0
  have hdet_eq : (1 - c) * (1 - c) + s * s = (2 : RatQ) * (1 - c) := by
    rw [RatQ.sub_mul, RatQ.mul_sub, RatQ.mul_sub, RatQ.one_mul, RatQ.mul_one]
    have hs2 : s * s = 1 - c * c := by
      calc s * s = (s * s + c * c) - c * c := (RatQ.add_sub_cancel _ _).symm
        _ = (c * c + s * s) - c * c := by rw [RatQ.add_comm]
        _ = 1 - c * c := by rw [hunit]
    rw [hs2]
    have h2 : (2 : RatQ) = (1 : RatQ) + (1 : RatQ) := by decide
    rw [h2, RatQ.right_distrib, RatQ.one_mul]
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg,
        RatQ.neg_add, RatQ.neg_neg]
    calc ((1 + -c) + (-c + c * c)) + (1 + -(c * c))
        = ((1 + -c) + (-c + 1)) + (c * c + -(c * c)) := by
            rw [← RatQ.add_assoc (1 + -c) (-c) (c * c),
                RatQ.add_assoc ((1 + -c) + -c) (c * c) (1 + -(c * c)),
                RatQ.add_left_comm (c * c) 1 (-(c * c)),
                ← RatQ.add_assoc ((1 + -c) + -c) 1,
                RatQ.add_assoc (1 + -c) (-c) 1]
      _ = (1 + -c) + (1 + -c) := by
            rw [RatQ.add_neg_cancel, RatQ.add_zero, RatQ.add_comm (-c) 1]
      _ = 1 * (1 + -c) + 1 * (1 + -c) := by rw [RatQ.one_mul]
  have hdet_ne : (1 - c) * (1 - c) + s * s ≠ 0 := by
    rw [hdet_eq]
    have h2ne : (2 : RatQ) ≠ 0 := by decide
    have h1c_ne : 1 - c ≠ 0 := fun hz => hne ((RatQ.sub_eq_zero_iff 1 c).mp hz).symm
    exact RatQ.mul_ne_zero h2ne h1c_ne
  have hv0_eq : ((1 - c) * (1 - c) + s * s) * v0 = 0 := by
    rw [RatQ.right_distrib, RatQ.mul_assoc (1 - c) (1 - c) v0, e0, RatQ.mul_neg]
    rw [RatQ.mul_left_comm (1 - c) s v1, e1, RatQ.mul_assoc s s v0]
    exact RatQ.neg_add_cancel (s * (s * v0))
  have hv1_eq : ((1 - c) * (1 - c) + s * s) * v1 = 0 := by
    rw [RatQ.right_distrib, RatQ.mul_assoc (1 - c) (1 - c) v1, e1]
    rw [RatQ.mul_left_comm (1 - c) s v0, e0, RatQ.mul_neg, RatQ.mul_assoc s s v1]
    exact RatQ.neg_add_cancel (s * (s * v1))
  have hv0 : v0 = 0 := by
    rcases RatQ.mul_eq_zero.mp hv0_eq with hd0 | hv0z
    · exact absurd hd0 hdet_ne
    · exact hv0z
  have hv1 : v1 = 0 := by
    rcases RatQ.mul_eq_zero.mp hv1_eq with hd0 | hv1z
    · exact absurd hd0 hdet_ne
    · exact hv1z
  funext i
  rcases i with ⟨iv, hiv⟩
  match iv with
  | 0 => exact hv0
  | 1 => exact hv1
  | _ + 2 => omega

-- Explicit Rational SO(2) Operators and C_3 / C_4 Flat vs. Non-Flat Witnesses

def rot345 : Mat 2 2 := so2Mat (RatQ.mkFrac 3 5 (by omega)) (RatQ.mkFrac 4 5 (by omega))
def rot90 : Mat 2 2 := so2Mat 0 1

theorem rot345_eq_cayley_half : rot345 = cayleySO2 RatQ.half :=
  mat2_ext (by decide) (by decide) (by decide) (by decide)

theorem rot90_eq_cayley_one : rot90 = cayleySO2 1 :=
  mat2_ext (by decide) (by decide) (by decide) (by decide)

/-- Flat `C_3` witness: `P01 = rot345`, `P12 = rot345`, `P20 = (rot345^T)^2` gives exact flat
holonomy `Omega_{C_3} = I_2` and admits a nonzero harmonic section around the cycle. -/
theorem c3_flat_holonomy_witness :
    let P01 := rot345
    let P12 := rot345
    let P20 := matMul (matTranspose rot345) (matTranspose rot345)
    holonomyC3 P01 P12 P20 = matId 2
    ∧ ∃ (x0 x1 x2 : Vec 2), x0 ≠ vecZero 2
        ∧ matVecMul P01 x0 = x1 ∧ matVecMul P12 x1 = x2 ∧ matVecMul P20 x2 = x0 := by
  intro P01 P12 P20
  have hflat : holonomyC3 P01 P12 P20 = matId 2 := by
    have horth : IsOrthogonalMat rot345 := by
      rw [rot345_eq_cayley_half]
      exact (cayleySO2_orthogonal_and_det_one RatQ.half).1
    unfold holonomyC3
    change matMul (matMul (matTranspose rot345) (matTranspose rot345)) (matMul rot345 rot345) = matId 2
    rw [matMul_assoc (matTranspose rot345) (matTranspose rot345),
        ← matMul_assoc (matTranspose rot345) rot345 rot345,
        horth.1, matId_mul, horth.1]
  refine ⟨hflat, vecBasis 2 ⟨0, by omega⟩, matVecMul P01 (vecBasis 2 ⟨0, by omega⟩),
          matVecMul P12 (matVecMul P01 (vecBasis 2 ⟨0, by omega⟩)), ?_, rfl, rfl, ?_⟩
  · intro hz
    have h0 := congrFun hz ⟨0, by omega⟩
    have hne : (1 : RatQ) ≠ 0 := RatQ.one_ne_zero
    exact hne h0
  · rw [← matMul_vecMul, ← matMul_vecMul, matMul_assoc]
    change matVecMul (holonomyC3 P01 P12 P20) (vecBasis 2 ⟨0, by omega⟩) = vecBasis 2 ⟨0, by omega⟩
    rw [hflat]
    exact vec2_ext (by decide) (by decide)

/-- Non-flat (frustrated) `C_3` witness: constant edge rotation `rot345` around `C_3` produces
non-trivial holonomy `Omega_{C_3} = so2Mat (-117/125) (44/125) ≠ I_2`, curvature Frobenius norm
`||Omega_{C_3} - I_2||_F^2 = 968/125 > 0`, and ZERO nonzero harmonic sections. -/
theorem c3_nonflat_holonomy_witness :
    holonomyC3 rot345 rot345 rot345
      = so2Mat (RatQ.mkFrac (-117) 125 (by omega)) (RatQ.mkFrac 44 125 (by omega))
    ∧ holonomyC3 rot345 rot345 rot345 ≠ matId 2
    ∧ matFrobSq (matSub (holonomyC3 rot345 rot345 rot345) (matId 2))
        = RatQ.mkFrac 968 125 (by omega)
    ∧ (∀ x0 x1 x2 : Vec 2,
        matVecMul rot345 x0 = x1 → matVecMul rot345 x1 = x2 → matVecMul rot345 x2 = x0 →
        x0 = vecZero 2) := by
  have hhol : holonomyC3 rot345 rot345 rot345
      = so2Mat (RatQ.mkFrac (-117) 125 (by omega)) (RatQ.mkFrac 44 125 (by omega)) := by
    unfold holonomyC3 rot345
    rw [so2Mat_mul, so2Mat_mul]
    have hc : RatQ.mkFrac 3 5 (by omega) * (RatQ.mkFrac 3 5 (by omega) * RatQ.mkFrac 3 5 (by omega)
        - RatQ.mkFrac 4 5 (by omega) * RatQ.mkFrac 4 5 (by omega))
        - RatQ.mkFrac 4 5 (by omega) * (RatQ.mkFrac 4 5 (by omega) * RatQ.mkFrac 3 5 (by omega)
        + RatQ.mkFrac 3 5 (by omega) * RatQ.mkFrac 4 5 (by omega))
        = RatQ.mkFrac (-117) 125 (by omega) := by decide
    have hs : RatQ.mkFrac 4 5 (by omega) * (RatQ.mkFrac 3 5 (by omega) * RatQ.mkFrac 3 5 (by omega)
        - RatQ.mkFrac 4 5 (by omega) * RatQ.mkFrac 4 5 (by omega))
        + RatQ.mkFrac 3 5 (by omega) * (RatQ.mkFrac 4 5 (by omega) * RatQ.mkFrac 3 5 (by omega)
        + RatQ.mkFrac 3 5 (by omega) * RatQ.mkFrac 4 5 (by omega))
        = RatQ.mkFrac 44 125 (by omega) := by decide
    rw [hc, hs]
  have hne_id : holonomyC3 rot345 rot345 rot345 ≠ matId 2 := by
    intro heq
    rw [hhol] at heq
    have h00 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨0, by omega⟩
    have hbad : RatQ.mkFrac (-117) 125 (by omega) ≠ (1 : RatQ) := by decide
    exact hbad h00
  have hfrob : matFrobSq (matSub (holonomyC3 rot345 rot345 rot345) (matId 2))
      = RatQ.mkFrac 968 125 (by omega) := by
    rw [hhol]
    decide
  refine ⟨hhol, hne_id, hfrob, ?_⟩
  intro x0 x1 x2 h01 h12 h20
  have hfix := cycle3_harmonic_fixed_point rot345 rot345 rot345 x0 x1 x2 h01 h12 h20
  rw [hhol] at hfix
  have hunit : RatQ.mkFrac (-117) 125 (by omega) * RatQ.mkFrac (-117) 125 (by omega)
      + RatQ.mkFrac 44 125 (by omega) * RatQ.mkFrac 44 125 (by omega) = 1 := by decide
  have hnc : RatQ.mkFrac (-117) 125 (by omega) ≠ 1 := by decide
  exact so2_no_nonzero_fixed_point hunit hnc x0 hfix

/-- Flat `C_4` witness with non-trivial `90`-degree edge rotations (`rot90^4 = I_2`):
admits an explicit nonzero harmonic section around `C_4`. -/
theorem c4_flat_holonomy_witness :
    holonomyC4 rot90 rot90 rot90 rot90 = matId 2
    ∧ ∃ (x0 x1 x2 x3 : Vec 2), x0 ≠ vecZero 2
        ∧ matVecMul rot90 x0 = x1 ∧ matVecMul rot90 x1 = x2
        ∧ matVecMul rot90 x2 = x3 ∧ matVecMul rot90 x3 = x0 := by
  have hflat : holonomyC4 rot90 rot90 rot90 rot90 = matId 2 :=
    mat2_ext (by decide) (by decide) (by decide) (by decide)
  refine ⟨hflat, vecBasis 2 ⟨0, by omega⟩,
          matVecMul rot90 (vecBasis 2 ⟨0, by omega⟩),
          matVecMul rot90 (matVecMul rot90 (vecBasis 2 ⟨0, by omega⟩)),
          matVecMul rot90 (matVecMul rot90 (matVecMul rot90 (vecBasis 2 ⟨0, by omega⟩))),
          ?_, rfl, rfl, rfl, ?_⟩
  · intro hz
    have h0 := congrFun hz ⟨0, by omega⟩
    exact RatQ.one_ne_zero h0
  · rw [← matMul_vecMul, ← matMul_vecMul, ← matMul_vecMul, matMul_assoc, matMul_assoc]
    change matVecMul (holonomyC4 rot90 rot90 rot90 rot90) (vecBasis 2 ⟨0, by omega⟩) = vecBasis 2 ⟨0, by omega⟩
    rw [hflat]
    exact vec2_ext (by decide) (by decide)

/-- Non-flat `C_4` antipodal/Mobius witness: two `rot90` edges and two `I_2` edges yield
holonomy `Omega_{C_4} = -I_2 ≠ I_2`, curvature defect `||Omega_{C_4} - I_2||_F^2 = 8 > 0`,
and ZERO nonzero harmonic sections around `C_4`. -/
theorem c4_nonflat_mobius_witness :
    holonomyC4 rot90 rot90 (matId 2) (matId 2) = so2Mat (-1) 0
    ∧ holonomyC4 rot90 rot90 (matId 2) (matId 2) ≠ matId 2
    ∧ matFrobSq (matSub (holonomyC4 rot90 rot90 (matId 2) (matId 2)) (matId 2)) = (8 : RatQ)
    ∧ (∀ x0 x1 x2 x3 : Vec 2,
        matVecMul rot90 x0 = x1 → matVecMul rot90 x1 = x2 →
        matVecMul (matId 2) x2 = x3 → matVecMul (matId 2) x3 = x0 →
        x0 = vecZero 2) := by
  have hhol : holonomyC4 rot90 rot90 (matId 2) (matId 2) = so2Mat (-1) 0 :=
    mat2_ext (by decide) (by decide) (by decide) (by decide)
  have hne : holonomyC4 rot90 rot90 (matId 2) (matId 2) ≠ matId 2 := by
    intro heq
    rw [hhol] at heq
    have h00 := congrFun (congrFun heq ⟨0, by omega⟩) ⟨0, by omega⟩
    have hbad : (-1 : RatQ) ≠ (1 : RatQ) := by decide
    exact hbad h00
  have hfrob : matFrobSq (matSub (holonomyC4 rot90 rot90 (matId 2) (matId 2)) (matId 2)) = (8 : RatQ) := by
    rw [hhol]
    decide
  refine ⟨hhol, hne, hfrob, ?_⟩
  intro x0 x1 x2 x3 h01 h12 h23 h30
  have hfix := cycle4_harmonic_fixed_point rot90 rot90 (matId 2) (matId 2) x0 x1 x2 x3 h01 h12 h23 h30
  rw [hhol] at hfix
  have hunit : (-1 : RatQ) * (-1 : RatQ) + (0 : RatQ) * (0 : RatQ) = 1 := by decide
  have hnc : (-1 : RatQ) ≠ 1 := by decide
  exact so2_no_nonzero_fixed_point hunit hnc x0 hfix

end NimbusSheaf

