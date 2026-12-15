/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.

KahlerSchurPTKrein.CholeskyDD
Part B: Scaled LDLᵀ / Diagonal-Dominance Cholesky Certificate
(Real Symmetric Z and Hermitian Z[i]), all n and all r.
Scope: this module proves SOUNDNESS of a supplied certificate (d, L, D) with
R = d*M - L*diag(D)*Lᵀ diagonally dominant. No elimination algorithm (Bareiss or
otherwise) is formalized; certificates are produced outside Lean and only checked here.
"PSD" means non-negativity of the quadratic form on integer (Zⁿ / Z[i]ⁿ) test vectors.
Pure-Init Lean 4.36.0 ([propext, Quot.sound] only).
-/
module

public import KahlerSchurPTKrein.GaussInt
public import KahlerSchurPTKrein.KahlerSchur

@[expose] public section

namespace KahlerSchurPTKrein.CholeskyDD

open KahlerSchurPTKrein
open KahlerSchurPTKrein.KahlerSchur

/-! ### Part B.1: Universal Arbitrary-n Real Symmetric Integer CholeskyDD -/

def IsSymMat {n : Nat} (Z : Fin n → Fin n → Int) : Prop :=
  ∀ i j : Fin n, Z i j = Z j i

/-- Real integer quadratic form x^T Z x = sum_i sum_j Z_{ij} x_i x_j. -/
def quadFormInt {n : Nat} (Z : Fin n → Fin n → Int) (x : Fin n → Int) : Int :=
  finSumInt (fun i => finSumInt (fun j => Z i j * x i * x j))

/-- Off-diagonal L1 row sum: sum_{j != i} |R_{ij}|. -/
def offDiagAbsSum {n : Nat} (R : Fin n → Fin n → Int) (i : Fin n) : Int :=
  finSumInt (fun j => if j = i then 0 else Int.ofNat (Int.natAbs (R i j)))

/-- Pairwise SOS term for real off-diagonal entry m_ij. -/
def pairSosReal (m xi xj : Int) : Int :=
  if 0 ≤ m then m * ((xi + xj) * (xi + xj))
  else (-m) * ((xi - xj) * (xi - xj))

theorem pairSosReal_nonneg (m xi xj : Int) : 0 ≤ pairSosReal m xi xj := by
  unfold pairSosReal
  split
  · next h => exact Int.mul_nonneg h (GaussInt.int_sq_nonneg _)
  · next h => exact Int.mul_nonneg (by omega) (GaussInt.int_sq_nonneg _)

theorem pairSosReal_expand (m xi xj : Int) :
    pairSosReal m xi xj =
      Int.ofNat (Int.natAbs m) * (xi * xi) +
      Int.ofNat (Int.natAbs m) * (xj * xj) +
      m * xi * xj + m * xi * xj := by
  unfold pairSosReal
  split
  · next h =>
    have habs : Int.ofNat (Int.natAbs m) = m := Int.natAbs_of_nonneg h
    rw [habs]
    simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm]
    omega
  · next h =>
    have habs : Int.ofNat (Int.natAbs m) = -m := by
      cases m with
      | ofNat k => exact absurd (Int.natCast_nonneg k) h
      | negSucc k => rfl
    rw [habs]
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
      Int.neg_neg, Int.mul_comm, Int.mul_left_comm]
    omega

/-- Exact pairwise SOS decomposition & non-negativity of any n x n symmetric
    diagonally-dominant integer matrix. -/
theorem quadFormInt_diagDom_nonneg {n : Nat} (R : Fin n → Fin n → Int)
    (hSym : IsSymMat R)
    (hDD : ∀ i : Fin n, offDiagAbsSum R i ≤ R i i)
    (x : Fin n → Int) :
    0 ≤ quadFormInt R x := by
  let diagExcess : Int :=
    finSumInt (fun i => (R i i - offDiagAbsSum R i) * (x i * x i))
  let pairSum : Int :=
    finSumInt (fun i => finSumInt (fun j =>
      if i.val < j.val then pairSosReal (R i j) (x i) (x j) else 0))
  have h1_nn : 0 ≤ diagExcess := by
    apply finSumInt_nonneg; intro i
    have hdi := hDD i
    exact Int.mul_nonneg (by omega) (GaussInt.int_sq_nonneg (x i))
  have h2_nn : 0 ≤ pairSum := by
    apply finSumInt_nonneg; intro i
    apply finSumInt_nonneg; intro j
    split
    · exact pairSosReal_nonneg _ _ _
    · exact Int.le_refl 0
  -- Show 2 * quadFormInt R x = 2 * diagExcess + 2 * pairSum
  let f : Fin n → Fin n → Int := fun i j =>
    if i = j then 0 else pairSosReal (R i j) (x i) (x j)
  have hfsym : ∀ i j, f i j = f j i := by
    intro i j
    show (if i = j then 0 else pairSosReal (R i j) (x i) (x j)) =
         (if j = i then 0 else pairSosReal (R j i) (x j) (x i))
    by_cases h : i = j
    · subst h; simp only [ite_true]
    · have h' : j ≠ i := fun heq => h heq.symm
      simp only [h, h', ite_false, hSym i j]
      unfold pairSosReal
      split
      · simp only [Int.add_comm]
      · have hsq : (x i - x j) * (x i - x j) = (x j - x i) * (x j - x i) := by
          simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_neg, Int.mul_comm]
          omega
        rw [hsq]
  have hfdiag : ∀ i, f i i = 0 := fun i => by simp only [f, ite_true]
  have hdouble := finSumInt_double_sym_zero_diag f hfsym hfdiag
  have hpairs_eq : finSumInt (fun i => finSumInt (fun j => if i.val < j.val then f i j else 0)) =
      pairSum := by
    apply finSumInt_congr; intro i
    apply finSumInt_congr; intro j
    by_cases hlt : i.val < j.val
    · have hne : i ≠ j := fun heq => by subst heq; omega
      simp only [hlt, ite_true, f, hne, ite_false]
    · simp only [hlt, ite_false]
  rw [hpairs_eq] at hdouble
  -- Evaluate double sum of f directly using pairSosReal_expand
  have hfeval : finSumInt (fun i => finSumInt (fun j => f i j)) =
      2 * finSumInt (fun i => offDiagAbsSum R i * (x i * x i)) +
      2 * finSumInt (fun i => finSumInt (fun j => if i = j then 0 else R i j * x i * x j)) := by
    have hstep : ∀ i j : Fin n,
        f i j =
          (if i = j then 0 else Int.ofNat (Int.natAbs (R i j)) * (x i * x i)) +
          (if i = j then 0 else Int.ofNat (Int.natAbs (R i j)) * (x j * x j)) +
          2 * (if i = j then 0 else R i j * x i * x j) := by
      intro i j
      show (if i = j then 0 else pairSosReal (R i j) (x i) (x j)) = _
      by_cases h : i = j
      · simp only [h, ite_true]; omega
      · simp only [h, ite_false, pairSosReal_expand]; omega
    have hs1 : finSumInt (fun i => finSumInt (fun j => f i j)) =
        finSumInt (fun i => finSumInt (fun j =>
          (if i = j then 0 else Int.ofNat (Int.natAbs (R i j)) * (x i * x i)) +
          (if i = j then 0 else Int.ofNat (Int.natAbs (R i j)) * (x j * x j)) +
          2 * (if i = j then 0 else R i j * x i * x j))) :=
      finSumInt_congr _ _ (fun i => finSumInt_congr _ _ (fun j => hstep i j))
    have hs2 : finSumInt (fun i => finSumInt (fun j =>
          (if i = j then 0 else Int.ofNat (Int.natAbs (R i j)) * (x i * x i)) +
          (if i = j then 0 else Int.ofNat (Int.natAbs (R i j)) * (x j * x j)) +
          2 * (if i = j then 0 else R i j * x i * x j))) =
        finSumInt (fun i => finSumInt (fun j =>
          if i = j then 0 else Int.ofNat (Int.natAbs (R i j)) * (x i * x i))) +
        finSumInt (fun i => finSumInt (fun j =>
          if i = j then 0 else Int.ofNat (Int.natAbs (R i j)) * (x j * x j))) +
        finSumInt (fun i => finSumInt (fun j =>
          2 * (if i = j then 0 else R i j * x i * x j))) := by
      rw [← finSumInt_add, ← finSumInt_add]
      exact finSumInt_congr _ _ (fun i => by rw [finSumInt_add, finSumInt_add])
    have s1 : finSumInt (fun i => finSumInt (fun j =>
        if i = j then 0 else Int.ofNat (Int.natAbs (R i j)) * (x i * x i))) =
        finSumInt (fun i => offDiagAbsSum R i * (x i * x i)) := by
      apply finSumInt_congr; intro i
      unfold offDiagAbsSum
      rw [← finSumInt_mul_right]
      apply finSumInt_congr; intro j
      by_cases h : j = i
      · subst h; simp only [ite_true, Int.zero_mul]
      · have h' : i ≠ j := fun heq => h heq.symm
        simp only [h', h, ite_false]
    have s2 : finSumInt (fun i => finSumInt (fun j =>
        if i = j then 0 else Int.ofNat (Int.natAbs (R i j)) * (x j * x j))) =
        finSumInt (fun i => offDiagAbsSum R i * (x i * x i)) := by
      rw [finSumInt_comm]
      apply finSumInt_congr; intro j
      unfold offDiagAbsSum
      rw [← finSumInt_mul_right]
      apply finSumInt_congr; intro i
      by_cases h : i = j
      · subst h; simp only [ite_true, Int.zero_mul]
      · simp only [h, ite_false, hSym i j]
    have s3 : finSumInt (fun i => finSumInt (fun j =>
        2 * (if i = j then 0 else R i j * x i * x j))) =
        2 * finSumInt (fun i => finSumInt (fun j =>
          if i = j then 0 else R i j * x i * x j)) :=
      Eq.trans
        (finSumInt_congr _ _ (fun i => finSumInt_mul_left _ _))
        (finSumInt_mul_left _ _)
    rw [hs1, hs2, s1, s2, s3]; omega
  -- Split quadFormInt R x into diagonal + off-diagonal
  have hqsplit : quadFormInt R x =
      finSumInt (fun i => R i i * (x i * x i)) +
      finSumInt (fun i => finSumInt (fun j => if i = j then 0 else R i j * x i * x j)) := by
    unfold quadFormInt
    have hq1 : finSumInt (fun i => finSumInt (fun j => R i j * x i * x j)) =
        finSumInt (fun i => finSumInt (fun j =>
          (if j = i then R i i * (x i * x i) else 0) +
          (if i = j then 0 else R i j * x i * x j))) := by
      apply finSumInt_congr; intro i
      apply finSumInt_congr; intro j
      by_cases h : j = i
      · subst h; simp only [ite_true, Int.add_zero, Int.mul_assoc]
      · have h' : i ≠ j := fun heq => h heq.symm
        simp only [h, h', ite_false, Int.zero_add]
    have hq2 : finSumInt (fun i => finSumInt (fun j =>
          (if j = i then R i i * (x i * x i) else 0) +
          (if i = j then 0 else R i j * x i * x j))) =
        finSumInt (fun i => finSumInt (fun j => if j = i then R i i * (x i * x i) else 0)) +
        finSumInt (fun i => finSumInt (fun j => if i = j then 0 else R i j * x i * x j)) := by
      rw [← finSumInt_add]
      exact finSumInt_congr _ _ (fun i => finSumInt_add _ _)
    rw [hq1, hq2]
    congr 1
    apply finSumInt_congr; intro i
    exact finSumInt_single i (R i i * (x i * x i))
  have hexcess_eval : diagExcess =
      finSumInt (fun i => R i i * (x i * x i)) -
      finSumInt (fun i => offDiagAbsSum R i * (x i * x i)) := by
    unfold diagExcess
    rw [← finSumInt_sub]
    apply finSumInt_congr; intro i
    exact Int.sub_mul _ _ _
  have hident : quadFormInt R x = diagExcess + pairSum := by omega
  rw [hident]
  exact Int.add_nonneg h1_nn h2_nn

/-- Scaled integer L * diag(D) * L^T matrix. -/
def ldltMat {n r : Nat} (L : Fin n → Fin r → Int) (D : Fin r → Int) :
    Fin n → Fin n → Int :=
  fun i j => finSumInt (fun k => D k * (L i k * L j k))

theorem ldltMat_sym {n r : Nat} (L : Fin n → Fin r → Int) (D : Fin r → Int) :
    IsSymMat (ldltMat L D) := by
  intro i j; unfold ldltMat
  apply finSumInt_congr; intro k
  rw [Int.mul_comm (L i k) (L j k)]

theorem quadFormInt_ldlt_eq_sos {n r : Nat} (L : Fin n → Fin r → Int) (D : Fin r → Int)
    (x : Fin n → Int) :
    quadFormInt (ldltMat L D) x =
      finSumInt (fun k => D k * (finSumInt (fun i => L i k * x i) *
                                 finSumInt (fun j => L j k * x j))) := by
  unfold quadFormInt ldltMat
  calc finSumInt (fun i => finSumInt (fun j => finSumInt (fun k => D k * (L i k * L j k)) * x i * x j))
      = finSumInt (fun i => finSumInt (fun j =>
          finSumInt (fun k => D k * ((L i k * x i) * (L j k * x j))))) := by
          apply finSumInt_congr; intro i
          apply finSumInt_congr; intro j
          rw [← finSumInt_mul_right, ← finSumInt_mul_right]
          apply finSumInt_congr; intro k
          simp only [Int.mul_comm, Int.mul_left_comm]
    _ = finSumInt (fun i => finSumInt (fun k =>
          finSumInt (fun j => D k * ((L i k * x i) * (L j k * x j))))) :=
          finSumInt_congr _ _ (fun i => finSumInt_comm _)
    _ = finSumInt (fun k => finSumInt (fun i =>
          finSumInt (fun j => D k * ((L i k * x i) * (L j k * x j))))) := finSumInt_comm _
    _ = finSumInt (fun k => D k * (finSumInt (fun i => L i k * x i) *
                                   finSumInt (fun j => L j k * x j))) := by
          apply finSumInt_congr; intro k
          have hinner : finSumInt (fun i => finSumInt (fun j => D k * ((L i k * x i) * (L j k * x j)))) =
              finSumInt (fun i => D k * ((L i k * x i) * finSumInt (fun j => L j k * x j))) := by
            apply finSumInt_congr; intro i
            rw [← finSumInt_mul_left, ← finSumInt_mul_left]
          rw [hinner, finSumInt_mul_left, finSumInt_mul_right]

/-- Residual matrix R = d * M - L * diag(D) * L^T. -/
def choleskyResidual {n r : Nat} (d : Int) (M : Fin n → Fin n → Int)
    (L : Fin n → Fin r → Int) (D : Fin r → Int) : Fin n → Fin n → Int :=
  fun i j => d * M i j - ldltMat L D i j

/-- Universal arbitrary-n, arbitrary-r scaled LDL^T + Diagonally-Dominant PSD soundness. -/
theorem scaled_ldlt_dd_psd_sound {n r : Nat} (d : Int) (hd : 0 < d)
    (M : Fin n → Fin n → Int) (L : Fin n → Fin r → Int) (D : Fin r → Int)
    (hSym : IsSymMat M)
    (hDnn : ∀ k : Fin r, 0 ≤ D k)
    (hDD : ∀ i : Fin n, offDiagAbsSum (choleskyResidual d M L D) i ≤ choleskyResidual d M L D i i) :
    ∀ x : Fin n → Int, 0 ≤ quadFormInt M x := by
  intro x
  let R := choleskyResidual d M L D
  have hRsym : IsSymMat R := by
    intro i j; unfold R choleskyResidual
    rw [hSym i j, ldltMat_sym L D i j]
  have hQdecomp : d * quadFormInt M x = quadFormInt (ldltMat L D) x + quadFormInt R x := by
    unfold quadFormInt
    rw [← finSumInt_mul_left]
    calc finSumInt (fun i => d * finSumInt (fun j => M i j * x i * x j))
        = finSumInt (fun i => finSumInt (fun j => d * (M i j * x i * x j))) :=
            finSumInt_congr _ _ (fun i => (finSumInt_mul_left _ _).symm)
      _ = finSumInt (fun i => finSumInt (fun j => ldltMat L D i j * x i * x j)) +
          finSumInt (fun i => finSumInt (fun j => R i j * x i * x j)) := by
            rw [← finSumInt_add]
            apply finSumInt_congr; intro i
            rw [← finSumInt_add]
            apply finSumInt_congr; intro j
            unfold R choleskyResidual
            simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
              Int.mul_comm, Int.mul_left_comm]
            omega
  have h1 : 0 ≤ quadFormInt (ldltMat L D) x := by
    rw [quadFormInt_ldlt_eq_sos]
    apply finSumInt_nonneg; intro k
    exact Int.mul_nonneg (hDnn k) (GaussInt.int_sq_nonneg _)
  have h2 : 0 ≤ quadFormInt R x := quadFormInt_diagDom_nonneg R hRsym hDD x
  have hsum : 0 ≤ d * quadFormInt M x := by rw [hQdecomp]; exact Int.add_nonneg h1 h2
  exact int_nonneg_of_pos_mul_nonneg hd hsum

/-- Zero-residual special case of a cleared-denominator LDLᵀ certificate:
    d * M = L * diag(D) * Lᵀ with d > 0 and D ≥ 0 implies M is PSD on integer test vectors. -/
theorem cleared_ldlt_psd_sound {n r : Nat} (d : Int) (hd : 0 < d)
    (M : Fin n → Fin n → Int) (L : Fin n → Fin r → Int) (D : Fin r → Int)
    (hSym : IsSymMat M) (hDnn : ∀ k : Fin r, 0 ≤ D k)
    (hExact : ∀ i j : Fin n, d * M i j = ldltMat L D i j) :
    ∀ x : Fin n → Int, 0 ≤ quadFormInt M x := by
  apply scaled_ldlt_dd_psd_sound d hd M L D hSym hDnn
  intro i
  have hR0 : ∀ a b, choleskyResidual d M L D a b = 0 := by
    intro a b; unfold choleskyResidual; rw [hExact a b]; omega
  rw [hR0 i i]
  unfold offDiagAbsSum
  have hz : finSumInt (fun j : Fin n =>
      if j = i then 0 else Int.ofNat (Int.natAbs (choleskyResidual d M L D i j))) = 0 := by
    refine Eq.trans (finSumInt_congr _ (fun _ => 0) ?_) finSumInt_zero
    intro j
    by_cases hji : j = i
    · simp only [hji, ite_true]
    · simp only [hji, ite_false, hR0 i j]; rfl
  rw [hz]; exact Int.le_refl 0

/-! ### Computable Boolean Certificate Checker (`checkCholeskyDD`) -/

def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allFin n (fun i => p i.castSucc) && p ⟨n, Nat.lt_succ_self n⟩

theorem allFin_eq_true_iff {n : Nat} {p : Fin n → Bool} :
    allFin n p = true ↔ ∀ i : Fin n, p i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ k ih =>
    simp only [allFin, Bool.and_eq_true]
    constructor
    · intro ⟨h1, h2⟩ i
      by_cases hik : i.val < k
      · have heq : i = (⟨i.val, hik⟩ : Fin k).castSucc := Fin.ext rfl
        rw [heq]; exact ih.mp h1 ⟨i.val, hik⟩
      · have hilt := i.isLt
        have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show i.val = k by omega)
        rw [heq]; exact h2
    · intro hall
      exact ⟨ih.mpr (fun i => hall i.castSucc), hall ⟨k, Nat.lt_succ_self k⟩⟩

/-- Computable n x n scaled LDLᵀ + diagonal-dominance Boolean certificate checker:
    accepts iff d > 0, every D k ≥ 0, and R = d*Z - L*diag(D)*Lᵀ is diagonally dominant.
    Arbitrary non-negative diagonal D, matching `scaled_ldlt_dd_psd_sound`. -/
def checkCholeskyDD (n r : Nat) (d : Int)
    (Z : Fin n → Fin n → Int) (L : Fin n → Fin r → Int) (D : Fin r → Int) : Bool :=
  let R := choleskyResidual d Z L D
  decide (0 < d) &&
    allFin r (fun k => decide (0 ≤ D k)) &&
    allFin n (fun i => decide (offDiagAbsSum R i ≤ R i i))

/-- Soundness of the computable n x n `checkCholeskyDD` certificate checker. -/
theorem cholesky_dd_psd_sound (n r : Nat) (d : Int)
    (Z : Fin n → Fin n → Int) (L : Fin n → Fin r → Int) (D : Fin r → Int)
    (hSym : IsSymMat Z) (hCheck : checkCholeskyDD n r d Z L D = true) :
    ∀ x : Fin n → Int, 0 ≤ quadFormInt Z x := by
  unfold checkCholeskyDD at hCheck
  simp only [Bool.and_eq_true] at hCheck
  have hd : 0 < d := of_decide_eq_true hCheck.1.1
  have hDnn : ∀ k : Fin r, 0 ≤ D k := fun k =>
    of_decide_eq_true (allFin_eq_true_iff.mp hCheck.1.2 k)
  have hDD : ∀ i : Fin n,
      offDiagAbsSum (choleskyResidual d Z L D) i ≤ choleskyResidual d Z L D i i := fun i =>
    of_decide_eq_true (allFin_eq_true_iff.mp hCheck.2 i)
  exact scaled_ldlt_dd_psd_sound d hd Z L D hSym hDnn hDD

/-! ### Part B.2: Universal Arbitrary-n Hermitian Z[i] CholeskyDD (Zero-Sqrt L1 DiagDom) -/

/-- Off-diagonal L1 Manhattan row sum for a Z[i] matrix: sum_{j != i} (|Re R_ij| + |Im R_ij|). -/
def hermOffDiagL1Sum {n : Nat} (R : GMat n n) (i : Fin n) : Int :=
  finSumInt (fun j => if j = i then 0 else GaussInt.l1Norm (R i j))

/-- Exact zero-sqrt Gaussian-integer pairwise SOS term for off-diagonal entry m = a + b*i. -/
def pairSosHerm (m xi xj : GaussInt) : Int :=
  (if 0 ≤ m.re then m.re * GaussInt.normSq (xi + xj)
   else (-m.re) * GaussInt.normSq (xi - xj)) +
  (if 0 ≤ m.im then m.im * GaussInt.normSq (xi + GaussInt.imagI * xj)
   else (-m.im) * GaussInt.normSq (xi - GaussInt.imagI * xj))

theorem pairSosHerm_nonneg (m xi xj : GaussInt) : 0 ≤ pairSosHerm m xi xj := by
  unfold pairSosHerm
  apply Int.add_nonneg
  · split
    · next h => exact Int.mul_nonneg h (GaussInt.normSq_nonneg _)
    · next h => exact Int.mul_nonneg (by omega) (GaussInt.normSq_nonneg _)
  · split
    · next h => exact Int.mul_nonneg h (GaussInt.normSq_nonneg _)
    · next h => exact Int.mul_nonneg (by omega) (GaussInt.normSq_nonneg _)

theorem pairSosHerm_expand (m xi xj : GaussInt) :
    pairSosHerm m xi xj =
      GaussInt.l1Norm m * GaussInt.normSq xi +
      GaussInt.l1Norm m * GaussInt.normSq xj +
      2 * (GaussInt.conj xi * m * xj).re := by
  have habs_re : ∀ a : Int,
      (if 0 ≤ a then a * GaussInt.normSq (xi + xj) else (-a) * GaussInt.normSq (xi - xj)) =
      Int.ofNat (Int.natAbs a) * (GaussInt.normSq xi + GaussInt.normSq xj) +
      2 * (a * (xi.re * xj.re + xi.im * xj.im)) := by
    intro a
    split
    · next h =>
      have ha : Int.ofNat (Int.natAbs a) = a := Int.natAbs_of_nonneg h
      rw [ha]
      simp only [GaussInt.normSq, GaussInt.add_re, GaussInt.add_im, Int.mul_add, Int.mul_comm]
      omega
    · next h =>
      have ha : Int.ofNat (Int.natAbs a) = -a := by
        cases a with
        | ofNat k => exact absurd (Int.natCast_nonneg k) h
        | negSucc k => rfl
      rw [ha]
      simp only [GaussInt.normSq, GaussInt.sub_re, GaussInt.sub_im,
        Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_comm]
      omega
  have habs_im : ∀ b : Int,
      (if 0 ≤ b then b * GaussInt.normSq (xi + GaussInt.imagI * xj)
       else (-b) * GaussInt.normSq (xi - GaussInt.imagI * xj)) =
      Int.ofNat (Int.natAbs b) * (GaussInt.normSq xi + GaussInt.normSq xj) -
      2 * (b * (xi.re * xj.im - xi.im * xj.re)) := by
    intro b
    split
    · next h =>
      have hb : Int.ofNat (Int.natAbs b) = b := Int.natAbs_of_nonneg h
      rw [hb]
      simp only [GaussInt.normSq, GaussInt.add_re, GaussInt.add_im, GaussInt.mul_re,
        GaussInt.mul_im, GaussInt.imagI, Int.zero_mul, Int.mul_one,
        Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
        Int.neg_neg, Int.mul_comm, Int.mul_left_comm]
      omega
    · next h =>
      have hb : Int.ofNat (Int.natAbs b) = -b := by
        cases b with
        | ofNat k => exact absurd (Int.natCast_nonneg k) h
        | negSucc k => rfl
      rw [hb]
      simp only [GaussInt.normSq, GaussInt.sub_re, GaussInt.sub_im, GaussInt.mul_re,
        GaussInt.mul_im, GaussInt.imagI, Int.zero_mul, Int.mul_one,
        Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
        Int.neg_add, Int.neg_neg, Int.mul_comm, Int.mul_left_comm]
      omega
  unfold pairSosHerm GaussInt.l1Norm
  rw [habs_re m.re, habs_im m.im]
  have hre_id : (GaussInt.conj xi * m * xj).re =
      m.re * (xi.re * xj.re + xi.im * xj.im) - m.im * (xi.re * xj.im - xi.im * xj.re) := by
    simp only [GaussInt.mul_re, GaussInt.mul_im, GaussInt.conj_re, GaussInt.conj_im,
      Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
      Int.neg_add, Int.neg_neg, Int.mul_comm, Int.mul_left_comm]
    omega
  rw [hre_id]
  simp only [Int.mul_add, Int.add_mul]
  omega

theorem l1Norm_conj (a : GaussInt) : GaussInt.l1Norm (GaussInt.conj a) = GaussInt.l1Norm a := by
  unfold GaussInt.l1Norm GaussInt.conj
  simp only [Int.natAbs_neg]

theorem pairSosHerm_conj_swap (m xi xj : GaussInt) :
    pairSosHerm (GaussInt.conj m) xj xi = pairSosHerm m xi xj := by
  rw [pairSosHerm_expand, pairSosHerm_expand, l1Norm_conj]
  have hre : (GaussInt.conj xj * GaussInt.conj m * xi).re = (GaussInt.conj xi * m * xj).re := by
    simp only [GaussInt.mul_re, GaussInt.mul_im, GaussInt.conj_re, GaussInt.conj_im,
      Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
      Int.neg_add, Int.neg_neg, Int.mul_comm, Int.mul_left_comm]
    omega
  rw [hre]; omega

/-- Universal arbitrary-n Hermitian L1-diagonally-dominant PSD theorem over Z[i]. -/
theorem hermQuadForm_l1DiagDom_nonneg {n : Nat} (R : GMat n n)
    (hHerm : IsHermitian R)
    (hDD : ∀ i : Fin n, hermOffDiagL1Sum R i ≤ (R i i).re)
    (x : GVec n) :
    0 ≤ gQuadFormRe R x := by
  have hentry : ∀ i j, R j i = GaussInt.conj (R i j) := fun i j =>
    (congrFun (congrFun hHerm j) i).symm
  have hdiag_im : ∀ i, (R i i).im = 0 := fun i =>
    GaussInt.im_eq_zero_of_conj_eq (congrFun (congrFun hHerm i) i)
  let diagExcess : Int :=
    finSumInt (fun i => ((R i i).re - hermOffDiagL1Sum R i) * GaussInt.normSq (x i))
  let pairSum : Int :=
    finSumInt (fun i => finSumInt (fun j =>
      if i.val < j.val then pairSosHerm (R i j) (x i) (x j) else 0))
  have h1_nn : 0 ≤ diagExcess := by
    apply finSumInt_nonneg; intro i
    have hdi := hDD i
    exact Int.mul_nonneg (by omega) (GaussInt.normSq_nonneg (x i))
  have h2_nn : 0 ≤ pairSum := by
    apply finSumInt_nonneg; intro i
    apply finSumInt_nonneg; intro j
    split
    · exact pairSosHerm_nonneg _ _ _
    · exact Int.le_refl 0
  let f : Fin n → Fin n → Int := fun i j =>
    if i = j then 0 else pairSosHerm (R i j) (x i) (x j)
  have hfsym : ∀ i j, f i j = f j i := by
    intro i j
    show (if i = j then 0 else pairSosHerm (R i j) (x i) (x j)) =
         (if j = i then 0 else pairSosHerm (R j i) (x j) (x i))
    by_cases h : i = j
    · subst h; simp only [ite_true]
    · have h' : j ≠ i := fun heq => h heq.symm
      simp only [h, h', ite_false, hentry i j, pairSosHerm_conj_swap]
  have hfdiag : ∀ i, f i i = 0 := fun i => by simp only [f, ite_true]
  have hdouble := finSumInt_double_sym_zero_diag f hfsym hfdiag
  have hpairs_eq : finSumInt (fun i => finSumInt (fun j => if i.val < j.val then f i j else 0)) =
      pairSum := by
    apply finSumInt_congr; intro i
    apply finSumInt_congr; intro j
    by_cases hlt : i.val < j.val
    · have hne : i ≠ j := fun heq => by subst heq; omega
      simp only [hlt, ite_true, f, hne, ite_false]
    · simp only [hlt, ite_false]
  rw [hpairs_eq] at hdouble
  have hfeval : finSumInt (fun i => finSumInt (fun j => f i j)) =
      2 * finSumInt (fun i => hermOffDiagL1Sum R i * GaussInt.normSq (x i)) +
      2 * finSumInt (fun i => finSumInt (fun j =>
        if i = j then 0 else (GaussInt.conj (x i) * R i j * x j).re)) := by
    have hstep : ∀ i j : Fin n,
        f i j =
          (if i = j then 0 else GaussInt.l1Norm (R i j) * GaussInt.normSq (x i)) +
          (if i = j then 0 else GaussInt.l1Norm (R i j) * GaussInt.normSq (x j)) +
          2 * (if i = j then 0 else (GaussInt.conj (x i) * R i j * x j).re) := by
      intro i j
      show (if i = j then 0 else pairSosHerm (R i j) (x i) (x j)) = _
      by_cases h : i = j
      · simp only [h, ite_true]; omega
      · simp only [h, ite_false, pairSosHerm_expand]
    have hs1 : finSumInt (fun i => finSumInt (fun j => f i j)) =
        finSumInt (fun i => finSumInt (fun j =>
          (if i = j then 0 else GaussInt.l1Norm (R i j) * GaussInt.normSq (x i)) +
          (if i = j then 0 else GaussInt.l1Norm (R i j) * GaussInt.normSq (x j)) +
          2 * (if i = j then 0 else (GaussInt.conj (x i) * R i j * x j).re))) :=
      finSumInt_congr _ _ (fun i => finSumInt_congr _ _ (fun j => hstep i j))
    have hs2 : finSumInt (fun i => finSumInt (fun j =>
          (if i = j then 0 else GaussInt.l1Norm (R i j) * GaussInt.normSq (x i)) +
          (if i = j then 0 else GaussInt.l1Norm (R i j) * GaussInt.normSq (x j)) +
          2 * (if i = j then 0 else (GaussInt.conj (x i) * R i j * x j).re))) =
        finSumInt (fun i => finSumInt (fun j =>
          if i = j then 0 else GaussInt.l1Norm (R i j) * GaussInt.normSq (x i))) +
        finSumInt (fun i => finSumInt (fun j =>
          if i = j then 0 else GaussInt.l1Norm (R i j) * GaussInt.normSq (x j))) +
        finSumInt (fun i => finSumInt (fun j =>
          2 * (if i = j then 0 else (GaussInt.conj (x i) * R i j * x j).re))) := by
      rw [← finSumInt_add, ← finSumInt_add]
      exact finSumInt_congr _ _ (fun i => by rw [finSumInt_add, finSumInt_add])
    have s1 : finSumInt (fun i => finSumInt (fun j =>
        if i = j then 0 else GaussInt.l1Norm (R i j) * GaussInt.normSq (x i))) =
        finSumInt (fun i => hermOffDiagL1Sum R i * GaussInt.normSq (x i)) := by
      apply finSumInt_congr; intro i
      unfold hermOffDiagL1Sum
      rw [← finSumInt_mul_right]
      apply finSumInt_congr; intro j
      by_cases h : j = i
      · subst h; simp only [ite_true, Int.zero_mul]
      · have h' : i ≠ j := fun heq => h heq.symm
        simp only [h', h, ite_false]
    have s2 : finSumInt (fun i => finSumInt (fun j =>
        if i = j then 0 else GaussInt.l1Norm (R i j) * GaussInt.normSq (x j))) =
        finSumInt (fun i => hermOffDiagL1Sum R i * GaussInt.normSq (x i)) := by
      rw [finSumInt_comm]
      apply finSumInt_congr; intro j
      unfold hermOffDiagL1Sum
      rw [← finSumInt_mul_right]
      apply finSumInt_congr; intro i
      by_cases h : i = j
      · subst h; simp only [ite_true, Int.zero_mul]
      · simp only [h, ite_false, hentry j i, l1Norm_conj]
    have s3 : finSumInt (fun i => finSumInt (fun j =>
        2 * (if i = j then 0 else (GaussInt.conj (x i) * R i j * x j).re))) =
        2 * finSumInt (fun i => finSumInt (fun j =>
          if i = j then 0 else (GaussInt.conj (x i) * R i j * x j).re)) :=
      Eq.trans
        (finSumInt_congr _ _ (fun i => finSumInt_mul_left _ _))
        (finSumInt_mul_left _ _)
    rw [hs1, hs2, s1, s2, s3]; omega
  -- Split gQuadFormRe R x into diagonal + off-diagonal
  have hqsplit : gQuadFormRe R x =
      finSumInt (fun i => (R i i).re * GaussInt.normSq (x i)) +
      finSumInt (fun i => finSumInt (fun j =>
        if i = j then 0 else (GaussInt.conj (x i) * R i j * x j).re)) := by
    unfold gQuadFormRe gQuadForm gInner gMatVecMul
    rw [finSumG_re]
    have hq0 : finSumInt (fun i => (GaussInt.conj (x i) * finSumG (fun j => R i j * x j)).re) =
        finSumInt (fun i => finSumInt (fun j => (GaussInt.conj (x i) * R i j * x j).re)) := by
      apply finSumInt_congr; intro i
      rw [← finSumG_mul_left, finSumG_re]
      apply finSumInt_congr; intro j
      rw [GaussInt.mul_assoc]
    have hq1 : finSumInt (fun i => finSumInt (fun j => (GaussInt.conj (x i) * R i j * x j).re)) =
        finSumInt (fun i => finSumInt (fun j =>
          (if j = i then (R i i).re * GaussInt.normSq (x i) else 0) +
          (if i = j then 0 else (GaussInt.conj (x i) * R i j * x j).re))) := by
      apply finSumInt_congr; intro i
      apply finSumInt_congr; intro j
      by_cases h : j = i
      · subst h
        simp only [ite_true, Int.add_zero]
        have him := hdiag_im j
        simp only [GaussInt.normSq, GaussInt.mul_re, GaussInt.mul_im,
          GaussInt.conj_re, GaussInt.conj_im, him,
          Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_mul,
          Int.neg_add, Int.neg_neg, Int.mul_comm, Int.mul_left_comm]
        omega
      · have h' : i ≠ j := fun heq => h heq.symm
        simp only [h, h', ite_false, Int.zero_add]
    have hq2 : finSumInt (fun i => finSumInt (fun j =>
          (if j = i then (R i i).re * GaussInt.normSq (x i) else 0) +
          (if i = j then 0 else (GaussInt.conj (x i) * R i j * x j).re))) =
        finSumInt (fun i => finSumInt (fun j => if j = i then (R i i).re * GaussInt.normSq (x i) else 0)) +
        finSumInt (fun i => finSumInt (fun j => if i = j then 0 else (GaussInt.conj (x i) * R i j * x j).re)) := by
      rw [← finSumInt_add]
      exact finSumInt_congr _ _ (fun i => finSumInt_add _ _)
    rw [hq0, hq1, hq2]
    congr 1
    apply finSumInt_congr; intro i
    exact finSumInt_single i ((R i i).re * GaussInt.normSq (x i))
  have hexcess_eval : diagExcess =
      finSumInt (fun i => (R i i).re * GaussInt.normSq (x i)) -
      finSumInt (fun i => hermOffDiagL1Sum R i * GaussInt.normSq (x i)) := by
    unfold diagExcess
    rw [← finSumInt_sub]
    apply finSumInt_congr; intro i
    exact Int.sub_mul _ _ _
  have hident : gQuadFormRe R x = diagExcess + pairSum := by omega
  rw [hident]
  exact Int.add_nonneg h1_nn h2_nn

/-- Hermitian L * diag(D) * L* matrix over Z[i]. -/
def hermLdltMat {n r : Nat} (L : GMat n r) (D : Fin r → Int) : GMat n n :=
  fun i j => finSumG (fun k => GaussInt.smulInt (D k) (L i k * GaussInt.conj (L j k)))

theorem hermLdltMat_hermitian {n r : Nat} (L : GMat n r) (D : Fin r → Int) :
    IsHermitian (hermLdltMat L D) := by
  funext i j
  simp only [gConjTrans, hermLdltMat]
  rw [finSumG_conj]
  apply finSumG_congr; intro k
  rw [GaussInt.conj_smulInt, GaussInt.conj_mul, GaussInt.conj_conj, GaussInt.mul_comm]

theorem gQuadForm_hermLdlt_eq_sos {n r : Nat} (L : GMat n r) (D : Fin r → Int) (x : GVec n) :
    gQuadFormRe (hermLdltMat L D) x =
      finSumInt (fun k => D k * GaussInt.normSq (finSumG (fun i => GaussInt.conj (L i k) * x i))) := by
  unfold gQuadFormRe gQuadForm gInner gMatVecMul hermLdltMat
  have hsum : finSumG (fun i => GaussInt.conj (x i) *
      finSumG (fun j => finSumG (fun k =>
        GaussInt.smulInt (D k) (L i k * GaussInt.conj (L j k))) * x j)) =
      finSumG (fun k => GaussInt.smulInt (D k)
        (GaussInt.conj (finSumG (fun i => GaussInt.conj (L i k) * x i)) *
         finSumG (fun j => GaussInt.conj (L j k) * x j))) := by
    calc finSumG (fun i => GaussInt.conj (x i) *
          finSumG (fun j => finSumG (fun k =>
            GaussInt.smulInt (D k) (L i k * GaussInt.conj (L j k))) * x j))
        = finSumG (fun i => finSumG (fun j => finSumG (fun k =>
            GaussInt.smulInt (D k)
              (GaussInt.conj (GaussInt.conj (L i k) * x i) * (GaussInt.conj (L j k) * x j))))) := by
            apply finSumG_congr; intro i
            rw [← finSumG_mul_left]
            apply finSumG_congr; intro j
            rw [← finSumG_mul_right, ← finSumG_mul_left]
            apply finSumG_congr; intro k
            rw [← GaussInt.smulInt_mul_left, ← GaussInt.smulInt_mul_right,
              GaussInt.conj_mul, GaussInt.conj_conj]
            have hcomm : GaussInt.conj (x i) * (L i k * GaussInt.conj (L j k) * x j) =
                L i k * GaussInt.conj (x i) * (GaussInt.conj (L j k) * x j) := by
              rw [← GaussInt.mul_assoc, ← GaussInt.mul_assoc,
                GaussInt.mul_comm (GaussInt.conj (x i)) (L i k),
                GaussInt.mul_assoc, GaussInt.mul_assoc]
            exact congrArg (GaussInt.smulInt (D k)) hcomm
      _ = finSumG (fun i => finSumG (fun k => finSumG (fun j =>
            GaussInt.smulInt (D k)
              (GaussInt.conj (GaussInt.conj (L i k) * x i) * (GaussInt.conj (L j k) * x j))))) :=
            finSumG_congr _ _ (fun i => finSumG_comm _)
      _ = finSumG (fun k => finSumG (fun i => finSumG (fun j =>
            GaussInt.smulInt (D k)
              (GaussInt.conj (GaussInt.conj (L i k) * x i) * (GaussInt.conj (L j k) * x j))))) :=
            finSumG_comm _
      _ = finSumG (fun k => GaussInt.smulInt (D k)
            (GaussInt.conj (finSumG (fun i => GaussInt.conj (L i k) * x i)) *
             finSumG (fun j => GaussInt.conj (L j k) * x j))) := by
            apply finSumG_congr; intro k
            rw [finSumG_conj, ← finSumG_mul_right, ← finSumG_smulInt]
            apply finSumG_congr; intro i
            rw [← finSumG_mul_left, ← finSumG_smulInt]
  rw [hsum, finSumG_re]
  apply finSumInt_congr; intro k
  rw [GaussInt.conj_mul_self]; rfl

def hermCholeskyResidual {n r : Nat} (d : Int) (M : GMat n n)
    (L : GMat n r) (D : Fin r → Int) : GMat n n :=
  gMatSub (gMatSmulInt d M) (hermLdltMat L D)

/-- Universal arbitrary-n, arbitrary-r Hermitian Z[i] scaled LDL* + L1-DiagDom PSD soundness. -/
theorem herm_scaled_ldlt_dd_psd_sound {n r : Nat} (d : Int) (hd : 0 < d)
    (M : GMat n n) (L : GMat n r) (D : Fin r → Int)
    (hHerm : IsHermitian M)
    (hDnn : ∀ k : Fin r, 0 ≤ D k)
    (hDD : ∀ i : Fin n,
      hermOffDiagL1Sum (hermCholeskyResidual d M L D) i ≤
        (hermCholeskyResidual d M L D i i).re) :
    IsHermIntPSD M := by
  refine ⟨hHerm, ?_⟩
  intro x
  let R := hermCholeskyResidual d M L D
  have hRherm : IsHermitian R := by
    unfold R hermCholeskyResidual IsHermitian
    rw [gConjTrans_sub, gConjTrans_smulInt, hHerm, hermLdltMat_hermitian L D]
  have hQdecomp : d * gQuadFormRe M x = gQuadFormRe (hermLdltMat L D) x + gQuadFormRe R x := by
    have hg : GaussInt.smulInt d (gQuadForm M x) =
        gQuadForm (hermLdltMat L D) x + gQuadForm R x := by
      unfold R hermCholeskyResidual gQuadForm
      rw [gMatVecMul_matSub, gInner_sub_right, gMatVecMul_matSmulInt, gInner_smulInt_right]
      apply GaussInt.ext <;>
        simp only [GaussInt.add_re, GaussInt.add_im, GaussInt.sub_re, GaussInt.sub_im] <;> omega
    have hre := congrArg GaussInt.re hg
    exact hre
  have h1 : 0 ≤ gQuadFormRe (hermLdltMat L D) x := by
    rw [gQuadForm_hermLdlt_eq_sos]
    apply finSumInt_nonneg; intro k
    exact Int.mul_nonneg (hDnn k) (GaussInt.normSq_nonneg _)
  have h2 : 0 ≤ gQuadFormRe R x := hermQuadForm_l1DiagDom_nonneg R hRherm hDD x
  have hsum : 0 ≤ d * gQuadFormRe M x := by rw [hQdecomp]; exact Int.add_nonneg h1 h2
  exact int_nonneg_of_pos_mul_nonneg hd hsum

/-- Computable universal n x n Hermitian Z[i] Cholesky+L1-DiagDom certificate checker. -/
def checkHermCholeskyDD (n r : Nat) (d : Int) (M : GMat n n)
    (L : GMat n r) (D : Fin r → Int) : Bool :=
  let R := hermCholeskyResidual d M L D
  decide (0 < d) &&
    allFin r (fun k => decide (0 ≤ D k)) &&
    allFin n (fun i => decide (hermOffDiagL1Sum R i ≤ (R i i).re))

theorem herm_cholesky_dd_psd_sound (n r : Nat) (d : Int) (M : GMat n n)
    (L : GMat n r) (D : Fin r → Int)
    (hHerm : IsHermitian M) (hCheck : checkHermCholeskyDD n r d M L D = true) :
    IsHermIntPSD M := by
  unfold checkHermCholeskyDD at hCheck
  simp only [Bool.and_eq_true] at hCheck
  have hd : 0 < d := of_decide_eq_true hCheck.1.1
  have hDnn : ∀ k : Fin r, 0 ≤ D k := fun k =>
    of_decide_eq_true (allFin_eq_true_iff.mp hCheck.1.2 k)
  have hDD : ∀ i : Fin n,
      hermOffDiagL1Sum (hermCholeskyResidual d M L D) i ≤
        (hermCholeskyResidual d M L D i i).re := fun i =>
    of_decide_eq_true (allFin_eq_true_iff.mp hCheck.2 i)
  exact herm_scaled_ldlt_dd_psd_sound d hd M L D hHerm hDnn hDD

/-! ### Non-Vacuity Witnesses (4x4 Real & 4x4 Complex Hermitian PSD beyond 3x3 ceiling) -/

def witnessReal4Z : Fin 4 → Fin 4 → Int
  | 0, 0 => 6 | 0, 1 => 2 | 0, 2 => 1 | 0, 3 => 0
  | 1, 0 => 2 | 1, 1 => 6 | 1, 2 => 2 | 1, 3 => 1
  | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 6 | 2, 3 => 2
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 6

def witnessReal4L : Fin 4 → Fin 4 → Int
  | 0, 0 => 2 | 1, 0 => 1 | 1, 1 => 2 | 2, 1 => 1
  | 2, 2 => 2 | 3, 2 => 1 | 3, 3 => 2 | _, _ => 0

theorem nonvacuity_cholesky_dd_4x4 :
    checkCholeskyDD 4 4 1 witnessReal4Z witnessReal4L (fun _ => 1) = true := by
  decide

/-- 2x2 witness with a non-unit scale and non-unit diagonal: 2 * [[2,1],[1,2]] =
    L * diag(1, 3) * Lᵀ with L = [[2,0],[1,1]] (zero residual). -/
def witnessReal2Z : Fin 2 → Fin 2 → Int
  | 0, 0 => 2 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 2

def witnessReal2L : Fin 2 → Fin 2 → Int
  | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => 1

def witnessReal2D : Fin 2 → Int
  | 0 => 1 | 1 => 3

theorem nonvacuity_scaled_ldlt_2x2 :
    checkCholeskyDD 2 2 2 witnessReal2Z witnessReal2L witnessReal2D = true := by
  decide

/-- 4x4 Hermitian Z[i] witness with nontrivial imaginary Berry-like off-diagonals. -/
def witnessHerm4M : GMat 4 4
  | 0, 0 => ⟨7, 0⟩  | 0, 1 => ⟨2, 2⟩  | 0, 2 => ⟨1, 0⟩  | 0, 3 => ⟨0, 0⟩
  | 1, 0 => ⟨2, -2⟩ | 1, 1 => ⟨7, 0⟩  | 1, 2 => ⟨2, 2⟩  | 1, 3 => ⟨1, 0⟩
  | 2, 0 => ⟨1, 0⟩  | 2, 1 => ⟨2, -2⟩ | 2, 2 => ⟨7, 0⟩  | 2, 3 => ⟨2, 2⟩
  | 3, 0 => ⟨0, 0⟩  | 3, 1 => ⟨1, 0⟩  | 3, 2 => ⟨2, -2⟩ | 3, 3 => ⟨7, 0⟩

def witnessHerm4L : GMat 4 4
  | 0, 0 => ⟨2, 0⟩ | 1, 0 => ⟨1, -1⟩ | 1, 1 => ⟨2, 0⟩ | 2, 1 => ⟨1, -1⟩
  | 2, 2 => ⟨2, 0⟩ | 3, 2 => ⟨1, -1⟩ | 3, 3 => ⟨2, 0⟩ | _, _ => 0

theorem nonvacuity_herm_cholesky_dd_4x4 :
    checkHermCholeskyDD 4 4 1 witnessHerm4M witnessHerm4L (fun _ => 1) = true := by
  decide

end KahlerSchurPTKrein.CholeskyDD

end
