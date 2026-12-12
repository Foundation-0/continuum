/-
Theorem 2: Exact Gershgorin / Diagonally-Dominant Quadratic Form
Sum-of-Squares Decomposition and Non-Negativity over Int (pure Init).
-/

namespace ExactPsd.DiagDom

/-- Finite sum over indices 0 .. n-1. -/
def sumTo : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

/-- Quadratic form sum_{i<n} sum_{j<n} M i j * x i * x j. -/
def quadFormN (n : Nat) (M : Nat → Nat → Int) (x : Nat → Int) : Int :=
  sumTo n (fun i => sumTo n (fun j => M i j * x i * x j))

/-- Off-diagonal L1 row sum: sum_{j<n, j≠i} |M i j|. -/
def offDiagAbsSum (n : Nat) (M : Nat → Nat → Int) (i : Nat) : Int :=
  sumTo n (fun j => if j = i then 0 else Int.ofNat (Int.natAbs (M i j)))

/-- Pairwise SOS term for off-diagonal entry (i, j) with j < i. -/
def pairSos (m_ij xi xj : Int) : Int :=
  if 0 ≤ m_ij then m_ij * ((xi + xj) * (xi + xj))
  else (-m_ij) * ((xi - xj) * (xi - xj))

/-- Diagonal-excess SOS term: sum_{i<n} (M i i - offDiagAbsSum n M i) * x_i^2. -/
def diagExcessSos (n : Nat) (M : Nat → Nat → Int) (x : Nat → Int) : Int :=
  sumTo n (fun i => (M i i - offDiagAbsSum n M i) * (x i * x i))

/-- Off-diagonal pairwise SOS sum: sum_{i<n} sum_{j<i} pairSos (M i j) (x i) (x j). -/
def offDiagPairSos (n : Nat) (M : Nat → Nat → Int) (x : Nat → Int) : Int :=
  sumTo n (fun i => sumTo i (fun j => pairSos (M i j) (x i) (x j)))

/-- Square of an integer is non-negative. -/
theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.lt_trichotomy x 0 with
  | inl hlt => exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg hlt hlt)
  | inr hge =>
    cases hge with
    | inl heq => rw [heq]; exact Int.le_refl 0
    | inr hgt => exact Int.le_of_lt (Int.mul_pos hgt hgt)

/-- Every pairwise SOS term is non-negative. -/
theorem pairSos_nonneg (m_ij xi xj : Int) : 0 ≤ pairSos m_ij xi xj := by
  unfold pairSos
  split
  · next h => exact Int.mul_nonneg h (sq_nonneg (xi + xj))
  · next h =>
    have hneg : 0 ≤ -m_ij := by omega
    exact Int.mul_nonneg hneg (sq_nonneg (xi - xj))

/-- Pairwise SOS term equals |m|*(xi^2 + xj^2) + m*xi*xj + m*xi*xj. -/
theorem pairSos_expand (m xi xj : Int) :
    pairSos m xi xj =
      Int.ofNat (Int.natAbs m) * (xi * xi) +
      Int.ofNat (Int.natAbs m) * (xj * xj) +
      m * xi * xj + m * xi * xj := by
  unfold pairSos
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
      Int.mul_comm, Int.mul_left_comm]
    omega

/-- sumTo congruence on 0 .. n-1. -/
theorem sumTo_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i = g i) : sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-- sumTo distributes over addition. -/
theorem sumTo_add (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i + g i) = sumTo n f + sumTo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo]
    rw [ih]
    omega

/-- sumTo distributes over subtraction. -/
theorem sumTo_sub (n : Nat) (f g : Nat → Int) :
    sumTo n (fun i => f i - g i) = sumTo n f - sumTo n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo]
    rw [ih]
    omega

/-- sumTo factors out a right multiplier. -/
theorem sumTo_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumTo n (fun i => f i * c) = sumTo n f * c := by
  induction n with
  | zero => simp only [sumTo, Int.zero_mul]
  | succ k ih =>
    simp only [sumTo, Int.add_mul]
    rw [ih]

/-- sumTo of non-negative terms is non-negative. -/
theorem sumTo_nonneg (n : Nat) (f : Nat → Int)
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumTo n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumTo]
    exact Int.add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

/-- Helper: sumTo n (fun j => if j = n then 0 else g j) = sumTo n g. -/
theorem sumTo_skip_self_eq (n : Nat) (g : Nat → Int) :
    sumTo n (fun j => if j = n then 0 else g j) = sumTo n g := by
  apply sumTo_congr
  intro j hj
  have hne : j ≠ n := Nat.ne_of_lt hj
  simp [hne]

/-- Exact SOS decomposition for any symmetric matrix M on Fin n:
    quadFormN n M x = diagExcessSos n M x + offDiagPairSos n M x. -/
theorem diagDom_sos_identity (n : Nat) (M : Nat → Nat → Int) (x : Nat → Int)
    (hsym : ∀ i j, i < n → j < n → M i j = M j i) :
    quadFormN n M x = diagExcessSos n M x + offDiagPairSos n M x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hsym_k : ∀ i j, i < k → j < k → M i j = M j i :=
      fun i j hi hj => hsym i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)
    have ih_eq := ih hsym_k
    unfold quadFormN diagExcessSos offDiagPairSos
    simp only [sumTo]
    have hquad_split :
        sumTo k (fun i => sumTo k (fun j => M i j * x i * x j) + M i k * x i * x k) =
        quadFormN k M x + sumTo k (fun i => M k i * x k * x i) := by
      rw [sumTo_add]
      congr 1
      apply sumTo_congr
      intro i hi
      have hs := hsym i k (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self k)
      rw [hs]
      simp only [Int.mul_comm, Int.mul_left_comm]
    have hdiag_split :
        sumTo k (fun i => (M i i - offDiagAbsSum (k + 1) M i) * (x i * x i)) =
        diagExcessSos k M x -
          sumTo k (fun i => Int.ofNat (Int.natAbs (M k i)) * (x i * x i)) := by
      have hinner : ∀ i, i < k →
          (M i i - offDiagAbsSum (k + 1) M i) * (x i * x i) =
          (M i i - offDiagAbsSum k M i) * (x i * x i) -
            Int.ofNat (Int.natAbs (M k i)) * (x i * x i) := by
        intro i hi
        have hne : k ≠ i := Nat.ne_of_gt hi
        have hs := hsym i k (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self k)
        unfold offDiagAbsSum
        simp only [sumTo, hne, ↓reduceIte, hs]
        simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
        omega
      rw [sumTo_congr k _ _ hinner, sumTo_sub]
      rfl
    have hpair_k :
        sumTo k (fun j => pairSos (M k j) (x k) (x j)) =
        sumTo k (fun j => Int.ofNat (Int.natAbs (M k j)) * (x k * x k)) +
        sumTo k (fun j => Int.ofNat (Int.natAbs (M k j)) * (x j * x j)) +
        sumTo k (fun j => M k j * x k * x j) +
        sumTo k (fun j => M k j * x k * x j) := by
      have hexp : ∀ j, j < k →
          pairSos (M k j) (x k) (x j) =
          (Int.ofNat (Int.natAbs (M k j)) * (x k * x k) +
           Int.ofNat (Int.natAbs (M k j)) * (x j * x j)) +
          (M k j * x k * x j + M k j * x k * x j) := by
        intro j _
        rw [pairSos_expand]
        omega
      rw [sumTo_congr k _ _ hexp, sumTo_add, sumTo_add, sumTo_add]
      omega
    have hoff_k : offDiagAbsSum (k + 1) M k =
        sumTo k (fun j => Int.ofNat (Int.natAbs (M k j))) := by
      unfold offDiagAbsSum
      simp only [sumTo, ↓reduceIte]
      rw [sumTo_skip_self_eq]
      omega
    have hxk_factor :
        sumTo k (fun j => Int.ofNat (Int.natAbs (M k j)) * (x k * x k)) =
        sumTo k (fun j => Int.ofNat (Int.natAbs (M k j))) * (x k * x k) :=
      sumTo_mul_right k (fun j => Int.ofNat (Int.natAbs (M k j))) (x k * x k)
    rw [hquad_split, hdiag_split, hpair_k, hoff_k, hxk_factor]
    have hdiag_k_expand :
        (M k k - sumTo k (fun j => Int.ofNat (Int.natAbs (M k j)))) * (x k * x k) =
        M k k * x k * x k - sumTo k (fun j => Int.ofNat (Int.natAbs (M k j))) * (x k * x k) := by
      simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul, Int.mul_assoc]
    rw [hdiag_k_expand]
    have hih : quadFormN k M x = diagExcessSos k M x + offDiagPairSos k M x := ih_eq
    unfold offDiagPairSos at hih
    omega

/-- Theorem 2: Exact Gershgorin / Diagonally-Dominant PSD soundness over Int. -/
theorem theorem2_diagDom_psd (n : Nat) (M : Nat → Nat → Int) (x : Nat → Int)
    (hsym : ∀ i j, i < n → j < n → M i j = M j i)
    (hdd : ∀ i, i < n → offDiagAbsSum n M i ≤ M i i) :
    0 ≤ quadFormN n M x := by
  rw [diagDom_sos_identity n M x hsym]
  have h1 : 0 ≤ diagExcessSos n M x := by
    apply sumTo_nonneg
    intro i hi
    have hge : 0 ≤ M i i - offDiagAbsSum n M i := Int.sub_nonneg_of_le (hdd i hi)
    exact Int.mul_nonneg hge (sq_nonneg (x i))
  have h2 : 0 ≤ offDiagPairSos n M x := by
    apply sumTo_nonneg
    intro i _
    apply sumTo_nonneg
    intro j _
    exact pairSos_nonneg (M i j) (x i) (x j)
  exact Int.add_nonneg h1 h2

def brokenDdMat (i j : Nat) : Int := if i = j then 1 else 2
def brokenDdVec (i : Nat) : Int := if i = 0 then 1 else -1

/-- Concrete broken-DD obstruction: symmetric 2x2 matrix [[1, 2], [2, 1]] violates DD
    and has x = (1, -1) with quadFormN = -2 < 0. -/
theorem theorem2_broken_dd_obstruction :
    (∀ i j, i < 2 → j < 2 → brokenDdMat i j = brokenDdMat j i) ∧
    (brokenDdMat 0 0 < offDiagAbsSum 2 brokenDdMat 0) ∧
    (quadFormN 2 brokenDdMat brokenDdVec < 0) := by
  refine ⟨?_, by decide, by decide⟩
  intro i j _ _
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := fun h => hij h.symm
    simp [brokenDdMat, hij, hji]

def witnessDdMat (i j : Nat) : Int :=
  if i = j then 5 else if (i + j) % 2 = 0 then 1 else -2
def witnessDdVec (i : Nat) : Int :=
  if i = 0 then 2 else if i = 1 then -1 else 3

/-- Non-vacuity witness for Theorem 2 on a 3x3 diagonally-dominant matrix. -/
theorem nonvacuity_theorem2_diagDom :
    (∀ i j, i < 3 → j < 3 → witnessDdMat i j = witnessDdMat j i) ∧
    (∀ i, i < 3 → offDiagAbsSum 3 witnessDdMat i ≤ witnessDdMat i i) ∧
    0 ≤ quadFormN 3 witnessDdMat witnessDdVec := by
  refine ⟨?_, ?_, by decide⟩
  · intro i j _ _
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := fun h => hij h.symm
      simp [witnessDdMat, hij, hji, Nat.add_comm]
  · intro i hi
    match i with
    | 0 => decide
    | 1 => decide
    | 2 => decide

end ExactPsd.DiagDom
