/-!
Pure-Init Lean 4.36.0 exact algebraic certificates for:
1. Arbitrary-dimension matrix congruence positivity invariance (PSD & PD) and
   graded diagonal congruence invariance (justifying orthogonal-polynomial basis
   preconditioning and graded-diagonal Bareiss).
2. Exact 2D x^2 y^2 Yang-Mills Virial, Schwinger-Dyson, flat-valley diagonal
   facial reduction, and dual SDP lower-bound soundness identities.
3. Exact 2x2 and 3x3 Hankel-Sylvester determinant non-negativity and explicit
   infeasibility witness identities.

Zero external packages, zero sorry/admit/axiom/native_decide, axioms <= {propext}.
-/

namespace YangMillsOrthoCerts

-- ============================================================================
-- Section 0: Pure-Init Arithmetic Helpers (Zero omega / Zero Classical / Zero Quot)
-- ============================================================================

private theorem two_mul_int (x : Int) : 2 * x = x + x := by
  have h2 : (2 : Int) = 1 + 1 := rfl
  rw [h2, Int.add_mul, Int.one_mul]

private theorem three_mul_int (x : Int) : 3 * x = 2 * x + x := by
  have h3 : (3 : Int) = 2 + 1 := rfl
  rw [h3, Int.add_mul, Int.one_mul]

private theorem four_mul_int (x : Int) : 4 * x = 2 * x + 2 * x := by
  have h4 : (4 : Int) = 2 + 2 := rfl
  rw [h4, Int.add_mul]

private theorem int_neg_nonneg {x : Int} (h : x ≤ 0) : 0 ≤ -x := by
  have h1 := Int.add_le_add_right h (-x)
  rw [Int.add_right_neg, Int.zero_add] at h1
  exact h1

private theorem int_neg_pos {x : Int} (h : x < 0) : 0 < -x := by
  have h1 := Int.add_lt_add_right h (-x)
  rw [Int.add_right_neg, Int.zero_add] at h1
  exact h1

private theorem int_lt_zero_of_neg_pos {x : Int} (h : 0 < -x) : x < 0 := by
  have h1 := Int.add_lt_add_right h x
  rw [Int.zero_add, Int.add_left_neg] at h1
  exact h1

private theorem int_ne_zero_of_pos {a : Int} (h : 0 < a) : a ≠ 0 := by
  intro hz
  rw [hz] at h
  exact Int.lt_irrefl 0 h

private theorem int_eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  have h1 : a - b + b = 0 + b := congrArg (· + b) h
  rw [Int.sub_add_cancel, Int.zero_add] at h1
  exact h1

private theorem int_eq_zero_of_add_nonneg_left {a b : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) : a = 0 := by
  have hle : a ≤ 0 := by
    have h1 := Int.add_le_add_left hb a
    rw [Int.add_zero, h] at h1
    exact h1
  exact Int.le_antisymm hle ha

private theorem int_eq_zero_of_add_nonneg_right {a b : Int}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) : b = 0 := by
  rw [Int.add_comm] at h
  exact int_eq_zero_of_add_nonneg_left hb ha h

private theorem int_le_total_zero (x : Int) : 0 ≤ x ∨ x ≤ 0 := by
  cases x with
  | ofNat n => exact Or.inl (Int.natCast_nonneg n)
  | negSucc n => exact Or.inr (Int.le_of_lt (Int.negSucc_lt_zero n))

private theorem int_sq_nonneg_aux (x : Int) : 0 ≤ x * x := by
  cases int_le_total_zero x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := int_neg_nonneg h
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem int_nonneg_of_pos_mul_nonneg {a b : Int} (ha : 0 < a) (hab : 0 ≤ a * b) :
    0 ≤ b := by
  cases b with
  | ofNat n => exact Int.natCast_nonneg n
  | negSucc n =>
    have hpos : 0 < a * (-(Int.negSucc n)) := Int.mul_pos ha (int_neg_pos (Int.negSucc_lt_zero n))
    rw [Int.mul_neg] at hpos
    have hlt : a * Int.negSucc n < 0 := int_lt_zero_of_neg_pos hpos
    exact False.elim (Int.lt_irrefl 0 (Int.lt_of_le_of_lt hab hlt))

private theorem int_pos_of_pos_mul_pos {a b : Int} (ha : 0 < a) (hab : 0 < a * b) :
    0 < b := by
  cases b with
  | ofNat n =>
    cases n with
    | zero =>
      have hz : (Int.ofNat 0 : Int) = 0 := rfl
      rw [hz, Int.mul_zero] at hab
      exact False.elim (Int.lt_irrefl 0 hab)
    | succ k =>
      exact Int.ofNat_lt.mpr (Nat.succ_pos k)
  | negSucc n =>
    have hnn : 0 ≤ a * (-(Int.negSucc n)) :=
      Int.mul_nonneg (Int.le_of_lt ha) (int_neg_nonneg (Int.le_of_lt (Int.negSucc_lt_zero n)))
    rw [Int.mul_neg] at hnn
    have h1 := Int.add_le_add_right hnn (a * Int.negSucc n)
    rw [Int.zero_add, Int.add_left_neg] at h1
    exact False.elim (Int.lt_irrefl 0 (Int.lt_of_lt_of_le hab h1))

-- ============================================================================
-- Section 1: Finite Sums and Arbitrary-Dimension Matrix Congruence (Int)
-- ============================================================================

def sumFin : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

def prodFin : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, f => prodFin n f * f n

def matVec (n : Nat) (A : Nat → Nat → Int) (v : Nat → Int) (i : Nat) : Int :=
  sumFin n (fun j => A i j * v j)

def matMul (n : Nat) (A B : Nat → Nat → Int) (i j : Nat) : Int :=
  sumFin n (fun k => A i k * B k j)

def matT (A : Nat → Nat → Int) (i j : Nat) : Int :=
  A j i

def idMat (i j : Nat) : Int :=
  if i = j then 1 else 0

def quadForm (n : Nat) (H : Nat → Nat → Int) (v : Nat → Int) : Int :=
  sumFin n (fun i => sumFin n (fun j => v i * H i j * v j))

def matCongruence (n : Nat) (C H : Nat → Nat → Int) : Nat → Nat → Int :=
  matMul n (matMul n C H) (matT C)

def diagCong (d : Nat → Int) (M : Nat → Nat → Int) (i j : Nat) : Int :=
  d i * M i j * d j

def IsPSD (n : Nat) (H : Nat → Nat → Int) : Prop :=
  ∀ v : Nat → Int, 0 ≤ quadForm n H v

def IsPD (n : Nat) (H : Nat → Nat → Int) : Prop :=
  ∀ v : Nat → Int, (∃ i, i < n ∧ v i ≠ 0) → 0 < quadForm n H v

private theorem sumFin_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i = g i) : sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih, Int.add_zero]

private theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, ih]
    ac_rfl

private theorem sumFin_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    c * sumFin n f = sumFin n (fun i => c * f i) := by
  induction n with
  | zero => simp only [sumFin, Int.mul_zero]
  | succ k ih => simp only [sumFin, Int.mul_add, ih]

private theorem sumFin_mul_right (n : Nat) (f : Nat → Int) (c : Int) :
    sumFin n f * c = sumFin n (fun i => f i * c) := by
  induction n with
  | zero => simp only [sumFin, Int.zero_mul]
  | succ k ih => simp only [sumFin, Int.add_mul, ih]

private theorem sumFin_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | succ k ih =>
    simp only [sumFin, ih]
    rw [← sumFin_add]

private theorem sumFin_nonneg (n : Nat) (f : Nat → Int)
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumFin n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    exact Int.add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

private theorem sumFin_single (n k : Nat) (hk : k < n) (c : Int) :
    sumFin n (fun j => (if k = j then (1 : Int) else 0) * c) = c := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    simp only [sumFin]
    cases Decidable.em (k = m) with
    | inl hkm =>
      subst hkm
      have hzero : sumFin k (fun j => (if k = j then (1 : Int) else 0) * c) = 0 := by
        have hc : sumFin k (fun j => (if k = j then (1 : Int) else 0) * c) =
            sumFin k (fun _ => 0) := by
          apply sumFin_congr
          intro j hj
          have hne : k ≠ j := Nat.ne_of_gt hj
          simp [hne]
        rw [hc, sumFin_zero]
      simp [hzero]
    | inr hkm =>
      have hlt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm
      rw [ih hlt]
      simp [hkm]

private theorem quadForm_congr_vec (n : Nat) (H : Nat → Nat → Int) (u v : Nat → Int)
    (h : ∀ i, i < n → u i = v i) : quadForm n H u = quadForm n H v := by
  unfold quadForm
  apply sumFin_congr; intro i hi
  apply sumFin_congr; intro j hj
  rw [h i hi, h j hj]

private theorem matVec_id (n : Nat) (v : Nat → Int) (i : Nat) (hi : i < n) :
    matVec n idMat v i = v i := by
  unfold matVec idMat
  have h : sumFin n (fun j => (if i = j then (1 : Int) else 0) * v j) =
      sumFin n (fun j => (if i = j then (1 : Int) else 0) * v i) := by
    apply sumFin_congr
    intro j _
    cases Decidable.em (i = j) with
    | inl hij => subst hij; simp
    | inr hij => simp [hij]
  rw [h]
  exact sumFin_single n i hi (v i)

private theorem matVec_matMul (n : Nat) (A B : Nat → Nat → Int) (v : Nat → Int) (i : Nat) :
    matVec n (matMul n A B) v i = matVec n A (matVec n B v) i := by
  unfold matVec matMul
  have h1 : sumFin n (fun j => sumFin n (fun k => A i k * B k j) * v j) =
      sumFin n (fun j => sumFin n (fun k => A i k * B k j * v j)) := by
    apply sumFin_congr
    intro j _
    exact sumFin_mul_right n (fun k => A i k * B k j) (v j)
  rw [h1, sumFin_swap]
  apply sumFin_congr
  intro k _
  rw [sumFin_mul_left]
  apply sumFin_congr
  intro j _
  exact Int.mul_assoc (A i k) (B k j) (v j)

private theorem matT_matMul (n : Nat) (A B : Nat → Nat → Int) (i j : Nat) :
    matT (matMul n A B) i j = matMul n (matT B) (matT A) i j := by
  unfold matT matMul
  apply sumFin_congr
  intro k _
  exact Int.mul_comm (A j k) (B k i)

private theorem idMat_symm (i j : Nat) : idMat j i = idMat i j := by
  unfold idMat
  cases Decidable.em (i = j) with
  | inl h => subst h; simp
  | inr h =>
    have h2 : j ≠ i := fun heq => h heq.symm
    simp [h, h2]

private theorem prodFin_pos (n : Nat) (d : Nat → Int) (hd : ∀ i, i < n → 0 < d i) :
    0 < prodFin n d := by
  induction n with
  | zero => simp only [prodFin]; decide
  | succ k ih =>
    simp only [prodFin]
    exact Int.mul_pos (ih (fun i hi => hd i (Nat.lt_succ_of_lt hi))) (hd k (Nat.lt_succ_self k))

private def prodFinSkip : Nat → Nat → (Nat → Int) → Int
  | 0, _, _ => 1
  | m + 1, k, d => if k = m then prodFin m d else prodFinSkip m k d * d m

private theorem mul_prodFinSkip (n k : Nat) (d : Nat → Int) (hk : k < n) :
    d k * prodFinSkip n k d = prodFin n d := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    simp only [prodFinSkip, prodFin]
    cases Decidable.em (k = m) with
    | inl hkm =>
      subst hkm
      simp only [ite_true]
      exact Int.mul_comm (d k) (prodFin k d)
    | inr hkm =>
      simp only [hkm, ite_false]
      have hlt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm
      rw [← Int.mul_assoc, ih hlt]

private theorem quadForm_scale (n : Nat) (H : Nat → Nat → Int) (c : Int) (v : Nat → Int) :
    quadForm n H (fun i => c * v i) = (c * c) * quadForm n H v := by
  unfold quadForm
  rw [sumFin_mul_left]
  apply sumFin_congr; intro i _
  rw [sumFin_mul_left]
  apply sumFin_congr; intro j _
  dsimp only
  ac_rfl

/-- Theorem 1: Arbitrary-dimension exact quadratic-form congruence identity:
    v^T (C H C^T) v = (C^T v)^T H (C^T v) for every n, C, H, v. -/
theorem congruence_quadForm_eq (n : Nat) (C H : Nat → Nat → Int) (v : Nat → Int) :
    quadForm n (matCongruence n C H) v = quadForm n H (matVec n (matT C) v) := by
  unfold quadForm matCongruence matMul matVec matT
  have hL :
      sumFin n (fun i => sumFin n (fun j =>
        v i * sumFin n (fun q => sumFin n (fun p => C i p * H p q) * C j q) * v j)) =
      sumFin n (fun p => sumFin n (fun q =>
        sumFin n (fun i => v i * C i p) * H p q * sumFin n (fun j => v j * C j q))) := by
    have step1 :
        sumFin n (fun i => sumFin n (fun j =>
          v i * sumFin n (fun q => sumFin n (fun p => C i p * H p q) * C j q) * v j)) =
        sumFin n (fun i => sumFin n (fun j =>
          sumFin n (fun q => sumFin n (fun p => (v i * C i p) * H p q * (v j * C j q))))) := by
      apply sumFin_congr; intro i _
      apply sumFin_congr; intro j _
      rw [sumFin_mul_left, sumFin_mul_right]
      apply sumFin_congr; intro q _
      rw [sumFin_mul_right, sumFin_mul_left, sumFin_mul_right]
      apply sumFin_congr; intro p _
      ac_rfl
    rw [step1]
    have step2 :
        sumFin n (fun i => sumFin n (fun j =>
          sumFin n (fun q => sumFin n (fun p => (v i * C i p) * H p q * (v j * C j q))))) =
        sumFin n (fun i => sumFin n (fun q =>
          sumFin n (fun j => sumFin n (fun p => (v i * C i p) * H p q * (v j * C j q))))) := by
      apply sumFin_congr; intro i _
      exact sumFin_swap n n _
    rw [step2]
    have step3 :
        sumFin n (fun i => sumFin n (fun q =>
          sumFin n (fun j => sumFin n (fun p => (v i * C i p) * H p q * (v j * C j q))))) =
        sumFin n (fun i => sumFin n (fun q =>
          sumFin n (fun p => sumFin n (fun j => (v i * C i p) * H p q * (v j * C j q))))) := by
      apply sumFin_congr; intro i _
      apply sumFin_congr; intro q _
      exact sumFin_swap n n _
    rw [step3]
    have step4 :
        sumFin n (fun i => sumFin n (fun q =>
          sumFin n (fun p => sumFin n (fun j => (v i * C i p) * H p q * (v j * C j q))))) =
        sumFin n (fun q => sumFin n (fun i =>
          sumFin n (fun p => sumFin n (fun j => (v i * C i p) * H p q * (v j * C j q))))) :=
      sumFin_swap n n _
    rw [step4]
    have step5 :
        sumFin n (fun q => sumFin n (fun i =>
          sumFin n (fun p => sumFin n (fun j => (v i * C i p) * H p q * (v j * C j q))))) =
        sumFin n (fun q => sumFin n (fun p =>
          sumFin n (fun i => sumFin n (fun j => (v i * C i p) * H p q * (v j * C j q))))) := by
      apply sumFin_congr; intro q _
      exact sumFin_swap n n _
    rw [step5]
    rw [sumFin_swap n n]
    apply sumFin_congr; intro p _
    apply sumFin_congr; intro q _
    have hfactor :
        sumFin n (fun i => sumFin n (fun j => (v i * C i p) * H p q * (v j * C j q))) =
        sumFin n (fun i => (v i * C i p) * H p q * sumFin n (fun j => v j * C j q)) := by
      apply sumFin_congr; intro i _
      exact (sumFin_mul_left n ((v i * C i p) * H p q) (fun j => v j * C j q)).symm
    rw [hfactor]
    rw [← sumFin_mul_right n (fun i => (v i * C i p) * H p q) (sumFin n (fun j => v j * C j q))]
    rw [← sumFin_mul_right n (fun i => v i * C i p) (H p q)]
  rw [hL]
  apply sumFin_congr; intro p _
  apply sumFin_congr; intro q _
  have h1 : sumFin n (fun i => v i * C i p) = sumFin n (fun i => C i p * v i) := by
    apply sumFin_congr; intro i _; exact Int.mul_comm (v i) (C i p)
  have h2 : sumFin n (fun j => v j * C j q) = sumFin n (fun j => C j q * v j) := by
    apply sumFin_congr; intro j _; exact Int.mul_comm (v j) (C j q)
  rw [h1, h2]

/-- Theorem 2: Congruence preserves positive semidefiniteness for any C (not even invertible). -/
theorem congruence_psd_preserve (n : Nat) (C H : Nat → Nat → Int) :
    IsPSD n H → IsPSD n (matCongruence n C H) := by
  intro hH v
  rw [congruence_quadForm_eq]
  exact hH (matVec n (matT C) v)

/-- Theorem 3: Invertible congruence preserves positive semidefiniteness identically:
    if C_inv * C = I_n, then (C H C^T >= 0) <-> (H >= 0). -/
theorem invertible_congruence_psd_iff (n : Nat) (C C_inv H : Nat → Nat → Int)
    (hLeft : ∀ i j, i < n → j < n → matMul n C_inv C i j = idMat i j) :
    IsPSD n (matCongruence n C H) ↔ IsPSD n H := by
  constructor
  · intro hC v
    let u := matVec n (matT C_inv) v
    have hu : 0 ≤ quadForm n (matCongruence n C H) u := hC u
    rw [congruence_quadForm_eq] at hu
    have hrec : ∀ i, i < n → matVec n (matT C) u i = v i := by
      intro i hi
      dsimp [u]
      rw [← matVec_matMul]
      have hmul : matVec n (matMul n (matT C) (matT C_inv)) v i = matVec n idMat v i := by
        unfold matVec
        apply sumFin_congr; intro j hj
        rw [← matT_matMul n C_inv C i j]
        unfold matT
        rw [hLeft j i hj hi, idMat_symm]
      rw [hmul, matVec_id n v i hi]
    rw [quadForm_congr_vec n H _ v hrec] at hu
    exact hu
  · exact congruence_psd_preserve n C H

/-- Theorem 4: Invertible congruence preserves strict positive definiteness identically:
    if C_inv * C = I_n and C * C_inv = I_n, then (C H C^T > 0) <-> (H > 0). -/
theorem invertible_congruence_pd_iff (n : Nat) (C C_inv H : Nat → Nat → Int)
    (hLeft : ∀ i j, i < n → j < n → matMul n C_inv C i j = idMat i j)
    (hRight : ∀ i j, i < n → j < n → matMul n C C_inv i j = idMat i j) :
    IsPD n (matCongruence n C H) ↔ IsPD n H := by
  constructor
  · intro hC v hv
    let u := matVec n (matT C_inv) v
    have hu_nz : ∃ j, j < n ∧ u j ≠ 0 := by
      rcases hv with ⟨i, hi, hvi⟩
      have hrec_i : matVec n (matT C) u i = v i := by
        dsimp [u]
        rw [← matVec_matMul]
        have hmul : matVec n (matMul n (matT C) (matT C_inv)) v i = matVec n idMat v i := by
          unfold matVec
          apply sumFin_congr; intro j hj
          rw [← matT_matMul n C_inv C i j]
          unfold matT
          rw [hLeft j i hj hi, idMat_symm]
        rw [hmul, matVec_id n v i hi]
      suffices hfind : ∀ m, (∃ k, k < m ∧ u k ≠ 0) ∨ sumFin m (fun k => matT C i k * u k) = 0 by
        rcases hfind n with hex | hzero
        · exact hex
        · exfalso
          unfold matVec at hrec_i
          rw [hzero] at hrec_i
          exact hvi hrec_i.symm
      intro m
      induction m with
      | zero => right; rfl
      | succ k ih =>
        cases Decidable.em (u k = 0) with
        | inl huk =>
          rcases ih with ⟨j, hj, huj⟩ | hz
          · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, huj⟩
          · right; simp only [sumFin, hz, huk, Int.mul_zero, Int.add_zero]
        | inr huk => exact Or.inl ⟨k, Nat.lt_succ_self k, huk⟩
    have hu : 0 < quadForm n (matCongruence n C H) u := hC u hu_nz
    rw [congruence_quadForm_eq] at hu
    have hrec : ∀ i, i < n → matVec n (matT C) u i = v i := by
      intro i hi
      dsimp [u]
      rw [← matVec_matMul]
      have hmul : matVec n (matMul n (matT C) (matT C_inv)) v i = matVec n idMat v i := by
        unfold matVec
        apply sumFin_congr; intro j hj
        rw [← matT_matMul n C_inv C i j]
        unfold matT
        rw [hLeft j i hj hi, idMat_symm]
      rw [hmul, matVec_id n v i hi]
    rw [quadForm_congr_vec n H _ v hrec] at hu
    exact hu
  · intro hH v hv
    rw [congruence_quadForm_eq]
    let w := matVec n (matT C) v
    have hw_nz : ∃ j, j < n ∧ w j ≠ 0 := by
      rcases hv with ⟨i, hi, hvi⟩
      have hrec_i : matVec n (matT C_inv) w i = v i := by
        dsimp [w]
        rw [← matVec_matMul]
        have hmul : matVec n (matMul n (matT C_inv) (matT C)) v i = matVec n idMat v i := by
          unfold matVec
          apply sumFin_congr; intro j hj
          rw [← matT_matMul n C C_inv i j]
          unfold matT
          rw [hRight j i hj hi, idMat_symm]
        rw [hmul, matVec_id n v i hi]
      suffices hfind : ∀ m, (∃ k, k < m ∧ w k ≠ 0) ∨ sumFin m (fun k => matT C_inv i k * w k) = 0 by
        rcases hfind n with hex | hzero
        · exact hex
        · exfalso
          unfold matVec at hrec_i
          rw [hzero] at hrec_i
          exact hvi hrec_i.symm
      intro m
      induction m with
      | zero => right; rfl
      | succ k ih =>
        cases Decidable.em (w k = 0) with
        | inl hwk =>
          rcases ih with ⟨j, hj, hwj⟩ | hz
          · exact Or.inl ⟨j, Nat.lt_succ_of_lt hj, hwj⟩
          · right; simp only [sumFin, hz, hwk, Int.mul_zero, Int.add_zero]
        | inr hwk => exact Or.inl ⟨k, Nat.lt_succ_self k, hwk⟩
    exact hH w hw_nz

/-- Theorem 5: Graded diagonal congruence quadratic-form identity:
    v^T (D M D) v = (d * v)^T M (d * v). -/
theorem diag_congruence_quadForm_eq (n : Nat) (d : Nat → Int) (M : Nat → Nat → Int) (v : Nat → Int) :
    quadForm n (diagCong d M) v = quadForm n M (fun i => d i * v i) := by
  unfold quadForm diagCong
  apply sumFin_congr; intro i _
  apply sumFin_congr; intro j _
  dsimp only
  ac_rfl

/-- Theorem 6: Graded diagonal congruence preserves PSD identically (full iff)
    for any strictly positive integer diagonal d_i > 0, justifying Graded
    Diagonal Bareiss denominator clearing without fractions. -/
theorem diag_congruence_psd_iff (n : Nat) (d : Nat → Int) (M : Nat → Nat → Int)
    (hd : ∀ i, i < n → 0 < d i) :
    IsPSD n (diagCong d M) ↔ IsPSD n M := by
  constructor
  · intro hD v
    let P := prodFin n d
    have hPpos : 0 < P := prodFin_pos n d hd
    have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
    let u : Nat → Int := fun i => prodFinSkip n i d * v i
    have hu : 0 ≤ quadForm n (diagCong d M) u := hD u
    rw [diag_congruence_quadForm_eq] at hu
    have hdu : ∀ i, i < n → d i * u i = P * v i := by
      intro i hi
      dsimp [u, P]
      rw [← Int.mul_assoc, mul_prodFinSkip n i d hi]
    rw [quadForm_congr_vec n M _ (fun i => P * v i) hdu] at hu
    rw [quadForm_scale] at hu
    exact int_nonneg_of_pos_mul_nonneg hP2pos hu
  · intro hM v
    rw [diag_congruence_quadForm_eq]
    exact hM (fun i => d i * v i)

/-- Theorem 7: Graded diagonal congruence preserves strict PD identically (full iff)
    for any strictly positive integer diagonal d_i > 0. -/
theorem diag_congruence_pd_iff (n : Nat) (d : Nat → Int) (M : Nat → Nat → Int)
    (hd : ∀ i, i < n → 0 < d i) :
    IsPD n (diagCong d M) ↔ IsPD n M := by
  constructor
  · intro hD v hv
    let P := prodFin n d
    have hPpos : 0 < P := prodFin_pos n d hd
    have hP2pos : 0 < P * P := Int.mul_pos hPpos hPpos
    let u : Nat → Int := fun i => prodFinSkip n i d * v i
    have hu_nz : ∃ i, i < n ∧ u i ≠ 0 := by
      rcases hv with ⟨i, hi, hvi⟩
      refine ⟨i, hi, ?_⟩
      intro hui
      have hmul : d i * u i = P * v i := by
        dsimp [u, P]
        rw [← Int.mul_assoc, mul_prodFinSkip n i d hi]
      rw [hui, Int.mul_zero] at hmul
      rcases Int.mul_eq_zero.mp hmul.symm with hPz | hvz
      · exact int_ne_zero_of_pos hPpos hPz
      · exact hvi hvz
    have hu : 0 < quadForm n (diagCong d M) u := hD u hu_nz
    rw [diag_congruence_quadForm_eq] at hu
    have hdu : ∀ i, i < n → d i * u i = P * v i := by
      intro i hi
      dsimp [u, P]
      rw [← Int.mul_assoc, mul_prodFinSkip n i d hi]
    rw [quadForm_congr_vec n M _ (fun i => P * v i) hdu] at hu
    rw [quadForm_scale] at hu
    exact int_pos_of_pos_mul_pos hP2pos hu
  · intro hM v hv
    rw [diag_congruence_quadForm_eq]
    rcases hv with ⟨i, hi, hvi⟩
    have hdi : 0 < d i := hd i hi
    have hnz : d i * v i ≠ 0 := by
      intro h0
      rcases Int.mul_eq_zero.mp h0 with hdz | hvz
      · exact int_ne_zero_of_pos hdi hdz
      · exact hvi hvz
    exact hM (fun k => d k * v k) ⟨i, hi, hnz⟩

-- ============================================================================
-- Section 2: 2D Yang-Mills Virial, Schwinger-Dyson, Facial Reduction & Dual SDP
-- ============================================================================

/-- Theorem 8: Exact 2D Yang-Mills dilation Virial theorem:
    from 2*K_kin - 2*m^2*(m20 + m02) - 4*g*m22 = 0, deduce K_kin = m^2*(m20 + m02) + 2*g*m22. -/
theorem ym_2d_virial_from_dilation (K_kin m2 g m20 m02 m22 : Int)
    (hvir : 2 * K_kin - 2 * m2 * (m20 + m02) - 4 * g * m22 = 0) :
    K_kin = m2 * (m20 + m02) + 2 * g * m22 := by
  have h1 : 2 * K_kin - 2 * m2 * (m20 + m02) = 4 * g * m22 := int_eq_of_sub_eq_zero hvir
  have h2 : 2 * K_kin = 2 * m2 * (m20 + m02) + 4 * g * m22 := by
    have hstep : 2 * K_kin - 2 * m2 * (m20 + m02) + 2 * m2 * (m20 + m02) =
        4 * g * m22 + 2 * m2 * (m20 + m02) := congrArg (· + 2 * m2 * (m20 + m02)) h1
    rw [Int.sub_add_cancel, Int.add_comm] at hstep
    exact hstep
  have h3 : 2 * (m2 * (m20 + m02) + 2 * g * m22) = 2 * m2 * (m20 + m02) + 4 * g * m22 := by
    rw [Int.mul_add, ← Int.mul_assoc 2 m2 (m20 + m02), ← Int.mul_assoc 2 (2 * g) m22, ← Int.mul_assoc 2 2 g]
    have h4 : (2 : Int) * 2 = 4 := rfl
    rw [h4]
  have h4 : 2 * K_kin = 2 * (m2 * (m20 + m02) + 2 * g * m22) := h2.trans h3.symm
  exact Int.eq_of_mul_eq_mul_left (by decide : (2 : Int) ≠ 0) h4

/-- Theorem 9: Exact 2D Yang-Mills energy-Virial elimination identity:
    E = K_kin + m^2*(m20 + m02) + g*m22 combined with dilation Virial gives
    E = 2*m^2*(m20 + m02) + 3*g*m22. -/
theorem ym_2d_energy_virial_elim (E K_kin m2 g m20 m02 m22 : Int)
    (hE : E = K_kin + m2 * (m20 + m02) + g * m22)
    (hvir : 2 * K_kin - 2 * m2 * (m20 + m02) - 4 * g * m22 = 0) :
    E = 2 * m2 * (m20 + m02) + 3 * g * m22 := by
  have hK := ym_2d_virial_from_dilation K_kin m2 g m20 m02 m22 hvir
  rw [hK] at hE
  have h2m : m2 * (m20 + m02) + m2 * (m20 + m02) = 2 * m2 * (m20 + m02) := by
    rw [Int.mul_assoc, two_mul_int]
  have h3g : 2 * g * m22 + g * m22 = 3 * g * m22 := by
    rw [Int.mul_assoc 2, Int.mul_assoc 3, three_mul_int]
  rw [hE]
  calc
    m2 * (m20 + m02) + 2 * g * m22 + m2 * (m20 + m02) + g * m22
        = (m2 * (m20 + m02) + m2 * (m20 + m02)) + (2 * g * m22 + g * m22) := by ac_rfl
    _ = 2 * m2 * (m20 + m02) + 3 * g * m22 := by rw [h2m, h3g]

/-- Theorem 10: Pure massless 2D Yang-Mills (m^2 = 0, H = p_x^2 + p_y^2 + g x^2 y^2)
    satisfies the exact Virial energy law E = 3 * g * m22. -/
theorem pure_ym_2d_virial_exact (E K_kin g m20 m02 m22 : Int)
    (hE : E = K_kin + 0 * (m20 + m02) + g * m22)
    (hvir : 2 * K_kin - 2 * 0 * (m20 + m02) - 4 * g * m22 = 0) :
    E = 3 * g * m22 := by
  have h := ym_2d_energy_virial_elim E K_kin 0 g m20 m02 m22 hE hvir
  simp only [Int.mul_zero, Int.zero_mul, Int.zero_add] at h
  exact h

/-- Theorem 11: Exact positivity of pure massless 2D Yang-Mills energy when g > 0 and m22 > 0. -/
theorem pure_ym_2d_energy_positive (E g m22 : Int)
    (hE : E = 3 * g * m22) (hg : 0 < g) (hm : 0 < m22) :
    0 < E := by
  rw [hE]
  have h3g : 0 < 3 * g := Int.mul_pos (by decide : (0 : Int) < 3) hg
  exact Int.mul_pos h3g hm

/-- Theorem 12: Exact D4-symmetric Virial specialization (m20 = m02):
    E = 4 * m^2 * m20 + 3 * g * m22. -/
theorem ym_2d_d4_virial_exact (E K_kin m2 g m20 m22 : Int)
    (hE : E = K_kin + m2 * (m20 + m20) + g * m22)
    (hvir : 2 * K_kin - 2 * m2 * (m20 + m20) - 4 * g * m22 = 0) :
    E = 4 * m2 * m20 + 3 * g * m22 := by
  have h := ym_2d_energy_virial_elim E K_kin m2 g m20 m20 m22 hE hvir
  have h4 : 2 * m2 * (m20 + m20) = 4 * m2 * m20 := by
    rw [Int.mul_add, Int.mul_assoc 2, Int.mul_assoc 4, four_mul_int]
  rw [h4] at h
  exact h

/-- Theorem 13: Exact Borwein-Wolkowicz diagonal facial reduction soundness
    (flat-valley recession-ray theorem): if sum_{i < n} d_i * y_i = 0 with
    d_i >= 0 and y_i >= 0 for all i < n, then d_k > 0 implies y_k = 0. -/
theorem exact_diagonal_facial_reduction_soundness (n : Nat) (d y : Nat → Int)
    (hd : ∀ i, i < n → 0 ≤ d i)
    (hy : ∀ i, i < n → 0 ≤ y i)
    (hsum : sumFin n (fun i => d i * y i) = 0) :
    ∀ k, k < n → 0 < d k → y k = 0 := by
  induction n with
  | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    simp only [sumFin] at hsum
    have hrest_nn : 0 ≤ sumFin m (fun i => d i * y i) :=
      sumFin_nonneg m (fun i => d i * y i) (fun i hi =>
        Int.mul_nonneg (hd i (Nat.lt_succ_of_lt hi)) (hy i (Nat.lt_succ_of_lt hi)))
    have hlast_nn : 0 ≤ d m * y m :=
      Int.mul_nonneg (hd m (Nat.lt_succ_self m)) (hy m (Nat.lt_succ_self m))
    have hrest_z : sumFin m (fun i => d i * y i) = 0 :=
      int_eq_zero_of_add_nonneg_left hrest_nn hlast_nn hsum
    have hlast_z : d m * y m = 0 :=
      int_eq_zero_of_add_nonneg_right hrest_nn hlast_nn hsum
    intro k hk hdk
    cases Decidable.em (k = m) with
    | inl hkm =>
      subst hkm
      rcases Int.mul_eq_zero.mp hlast_z with hdz | hyz
      · exact False.elim (int_ne_zero_of_pos hdk hdz)
      · exact hyz
    | inr hkm =>
      have hlt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm
      exact ih
        (fun i hi => hd i (Nat.lt_succ_of_lt hi))
        (fun i hi => hy i (Nat.lt_succ_of_lt hi))
        hrest_z k hlt hdk

/-- Theorem 14: Exact dual SDP weighted sum-of-squares lower-bound soundness:
    if E - E_lo = sum_{i < n} w_i * q_i with w_i >= 0 and q_i >= 0, then E_lo <= E. -/
theorem dual_sdp_lower_bound_soundness (n : Nat) (E E_lo : Int) (w q : Nat → Int)
    (hw : ∀ i, i < n → 0 ≤ w i)
    (hq : ∀ i, i < n → 0 ≤ q i)
    (hid : E - E_lo = sumFin n (fun i => w i * q i)) :
    E_lo ≤ E := by
  have hnn : 0 ≤ sumFin n (fun i => w i * q i) :=
    sumFin_nonneg n (fun i => w i * q i) (fun i hi => Int.mul_nonneg (hw i hi) (hq i hi))
  rw [← hid] at hnn
  exact Int.le_of_sub_nonneg hnn

-- ============================================================================
-- Section 3: Exact 2x2 and 3x3 Hankel-Sylvester Determinant & Witness Theorems
-- ============================================================================

def hankel2Q (m0 m1 m2 x y : Int) : Int :=
  m0 * x * x + 2 * m1 * x * y + m2 * y * y

def hankel3Det (m0 m1 m2 m3 m4 : Int) : Int :=
  m0 * m2 * m4 - m0 * m3 * m3 - m1 * m1 * m4 + 2 * m1 * m2 * m3 - m2 * m2 * m2

def hankel3Q (m0 m1 m2 m3 m4 x y z : Int) : Int :=
  m0 * x * x + 2 * m1 * x * y + 2 * m2 * x * z + m2 * y * y + 2 * m3 * y * z + m4 * z * z

private theorem int_add_sub_cancel_pair (a b c : Int) : (a + b) + (c - b) = a + c := by
  rw [Int.sub_eq_add_neg]
  calc
    a + b + (c + -b) = (a + c) + (b + -b) := by ac_rfl
    _ = a + c + 0 := by rw [Int.add_right_neg]
    _ = a + c := Int.add_zero _

/-- Theorem 15: Exact 2x2 Hankel-Sylvester non-negativity certificate:
    m0 > 0 and m0*m2 - m1^2 >= 0 imply m0*x^2 + 2*m1*x*y + m2*y^2 >= 0 for all x, y. -/
theorem hankel_2x2_sylvester_nonneg (m0 m1 m2 x y : Int)
    (hm0 : 0 < m0) (hdet : 0 ≤ m0 * m2 - m1 * m1) :
    0 ≤ hankel2Q m0 m1 m2 x y := by
  have hid : m0 * hankel2Q m0 m1 m2 x y =
      (m0 * x + m1 * y) * (m0 * x + m1 * y) + (m0 * m2 - m1 * m1) * (y * y) := by
    unfold hankel2Q
    have h1 : (m0 * x + m1 * y) * (m0 * x + m1 * y) =
        m0 * m0 * x * x + 2 * m0 * m1 * x * y + m1 * m1 * y * y := by
      simp only [Int.add_mul, Int.mul_add]
      have ha : m0 * x * (m0 * x) = m0 * m0 * x * x := by ac_rfl
      have hb : m0 * x * (m1 * y) = m0 * m1 * x * y := by ac_rfl
      have hc : m1 * y * (m0 * x) = m0 * m1 * x * y := by ac_rfl
      have hd : m1 * y * (m1 * y) = m1 * m1 * y * y := by ac_rfl
      have h2 : 2 * m0 * m1 * x * y = m0 * m1 * x * y + m0 * m1 * x * y := by
        rw [Int.mul_assoc 2, Int.mul_assoc 2, Int.mul_assoc 2, two_mul_int]
      rw [ha, hb, hc, hd, h2]
      ac_rfl
    have h2 : (m0 * m2 - m1 * m1) * (y * y) = m0 * m2 * y * y - m1 * m1 * y * y := by
      rw [Int.sub_mul, ← Int.mul_assoc, ← Int.mul_assoc]
    have h3 : m0 * (m0 * x * x + 2 * m1 * x * y + m2 * y * y) =
        m0 * m0 * x * x + 2 * m0 * m1 * x * y + m0 * m2 * y * y := by
      simp only [Int.mul_add]
      have p1 : m0 * (m0 * x * x) = m0 * m0 * x * x := by ac_rfl
      have p2 : m0 * (2 * m1 * x * y) = 2 * m0 * m1 * x * y := by ac_rfl
      have p3 : m0 * (m2 * y * y) = m0 * m2 * y * y := by ac_rfl
      rw [p1, p2, p3]
    rw [h1, h2, h3]
    exact (int_add_sub_cancel_pair (m0 * m0 * x * x + 2 * m0 * m1 * x * y) (m1 * m1 * y * y) (m0 * m2 * y * y)).symm
  have hsq1 : 0 ≤ (m0 * x + m1 * y) * (m0 * x + m1 * y) := int_sq_nonneg_aux _
  have hsq2 : 0 ≤ (m0 * m2 - m1 * m1) * (y * y) := Int.mul_nonneg hdet (int_sq_nonneg_aux y)
  have hnn : 0 ≤ m0 * hankel2Q m0 m1 m2 x y := by rw [hid]; exact Int.add_nonneg hsq1 hsq2
  exact int_nonneg_of_pos_mul_nonneg hm0 hnn

/-- Theorem 16: Exact 2x2 Hankel-Sylvester infeasibility witness:
    m0 > 0 and m0*m2 - m1^2 < 0 imply (-m1, m0)^T H_2 (-m1, m0) < 0. -/
theorem hankel_2x2_negative_witness (m0 m1 m2 : Int)
    (hm0 : 0 < m0) (hdet : m0 * m2 - m1 * m1 < 0) :
    hankel2Q m0 m1 m2 (-m1) m0 < 0 := by
  have heq : hankel2Q m0 m1 m2 (-m1) m0 = m0 * (m0 * m2 - m1 * m1) := by
    unfold hankel2Q
    have t1 : m0 * (-m1) * (-m1) = m0 * (m1 * m1) := by
      rw [Int.mul_assoc, Int.neg_mul_neg]
    have t2 : 2 * m1 * (-m1) * m0 = -(m0 * (m1 * m1)) + -(m0 * (m1 * m1)) := by
      rw [Int.mul_neg, Int.neg_mul]
      have s : 2 * m1 * m1 * m0 = m0 * (m1 * m1) + m0 * (m1 * m1) := by
        calc
          2 * m1 * m1 * m0 = 2 * (m0 * (m1 * m1)) := by ac_rfl
          _ = m0 * (m1 * m1) + m0 * (m1 * m1) := two_mul_int _
      rw [s, Int.neg_add]
    have t3 : m2 * m0 * m0 = m0 * (m0 * m2) := by ac_rfl
    have t4 : m0 * (m0 * m2 - m1 * m1) = m0 * (m0 * m2) + -(m0 * (m1 * m1)) := by
      rw [Int.mul_sub, Int.sub_eq_add_neg]
    rw [t1, t2, t3, t4]
    calc
      m0 * (m1 * m1) + (-(m0 * (m1 * m1)) + -(m0 * (m1 * m1))) + m0 * (m0 * m2)
          = (m0 * (m1 * m1) + -(m0 * (m1 * m1))) + (m0 * (m0 * m2) + -(m0 * (m1 * m1))) := by ac_rfl
      _ = 0 + (m0 * (m0 * m2) + -(m0 * (m1 * m1))) := by rw [Int.add_right_neg]
      _ = m0 * (m0 * m2) + -(m0 * (m1 * m1)) := Int.zero_add _
  rw [heq]
  have hpos : 0 < m0 * (-(m0 * m2 - m1 * m1)) := Int.mul_pos hm0 (int_neg_pos hdet)
  rw [Int.mul_neg] at hpos
  exact int_lt_zero_of_neg_pos hpos

/-- Theorem 17: Exact 3x3 Hankel-Sylvester Lagrange completion identity:
    m0 * d2 * Q_3(x,y,z) = d2*(m0*x + m1*y + m2*z)^2 + (d2*y + (m0*m3 - m1*m2)*z)^2 + m0*d3*z^2,
    where d2 = m0*m2 - m1^2 and d3 = det(H_3). -/
theorem hankel_3x3_sylvester_identity (m0 m1 m2 m3 m4 x y z : Int) :
    let d2 := m0 * m2 - m1 * m1
    let d3 := hankel3Det m0 m1 m2 m3 m4
    let A := m0 * x + m1 * y + m2 * z
    let B := d2 * y + (m0 * m3 - m1 * m2) * z
    m0 * d2 * hankel3Q m0 m1 m2 m3 m4 x y z = d2 * (A * A) + B * B + m0 * d3 * (z * z) := by
  dsimp only [hankel3Q, hankel3Det]
  have step1 : m0 * (m0 * x * x + 2 * m1 * x * y + 2 * m2 * x * z + m2 * y * y + 2 * m3 * y * z + m4 * z * z) =
      (m0 * x + m1 * y + m2 * z) * (m0 * x + m1 * y + m2 * z) +
      (m0 * m2 - m1 * m1) * (y * y) +
      2 * (m0 * m3 - m1 * m2) * (y * z) +
      (m0 * m4 - m2 * m2) * (z * z) := by
    let u := m0 * x
    let v := m1 * y + m2 * z
    have huv : (u + v) * (u + v) = u * u + 2 * u * v + v * v := by
      simp only [Int.add_mul, Int.mul_add]
      have hcomm : v * u = u * v := Int.mul_comm v u
      have h2 : 2 * u * v = u * v + u * v := by rw [Int.mul_assoc, two_mul_int]
      rw [hcomm, h2]
      ac_rfl
    have hv2 : v * v = m1 * m1 * (y * y) + 2 * (m1 * m2) * (y * z) + m2 * m2 * (z * z) := by
      dsimp only [v]
      simp only [Int.add_mul, Int.mul_add]
      have e1 : m1 * y * (m1 * y) = m1 * m1 * (y * y) := by ac_rfl
      have e2 : m1 * y * (m2 * z) = (m1 * m2) * (y * z) := by ac_rfl
      have e3 : m2 * z * (m1 * y) = (m1 * m2) * (y * z) := by ac_rfl
      have e4 : m2 * z * (m2 * z) = m2 * m2 * (z * z) := by ac_rfl
      have h2 : 2 * (m1 * m2) * (y * z) = (m1 * m2) * (y * z) + (m1 * m2) * (y * z) := by
        rw [Int.mul_assoc 2, two_mul_int]
      rw [e1, e2, e3, e4, h2]
      ac_rfl
    have hu2 : u * u = m0 * (m0 * x * x) := by dsimp only [u]; ac_rfl
    have h2uv : 2 * u * v = m0 * (2 * m1 * x * y) + m0 * (2 * m2 * x * z) := by
      dsimp only [u, v]
      rw [Int.mul_add]
      have p1 : 2 * (m0 * x) * (m1 * y) = m0 * (2 * m1 * x * y) := by ac_rfl
      have p2 : 2 * (m0 * x) * (m2 * z) = m0 * (2 * m2 * x * z) := by ac_rfl
      rw [p1, p2]
    have hL : m0 * (m0 * x * x + 2 * m1 * x * y + 2 * m2 * x * z + m2 * y * y + 2 * m3 * y * z + m4 * z * z) =
        m0 * (m0 * x * x) + m0 * (2 * m1 * x * y) + m0 * (2 * m2 * x * z) +
        (m0 * m2) * (y * y) + 2 * (m0 * m3) * (y * z) + (m0 * m4) * (z * z) := by
      simp only [Int.mul_add]
      have q1 : m0 * (m2 * y * y) = m0 * m2 * (y * y) := by ac_rfl
      have q2 : m0 * (2 * m3 * y * z) = 2 * (m0 * m3) * (y * z) := by ac_rfl
      have q3 : m0 * (m4 * z * z) = m0 * m4 * (z * z) := by ac_rfl
      rw [q1, q2, q3]
    have hsub1 : (m0 * m2 - m1 * m1) * (y * y) = m0 * m2 * (y * y) + -(m1 * m1 * (y * y)) := by
      rw [Int.sub_mul, Int.sub_eq_add_neg]
    have hsub2 : 2 * (m0 * m3 - m1 * m2) * (y * z) = 2 * (m0 * m3) * (y * z) + -(2 * (m1 * m2) * (y * z)) := by
      rw [Int.mul_sub, Int.sub_mul, Int.sub_eq_add_neg]
    have hsub3 : (m0 * m4 - m2 * m2) * (z * z) = m0 * m4 * (z * z) + -(m2 * m2 * (z * z)) := by
      rw [Int.sub_mul, Int.sub_eq_add_neg]
    have hassoc : m0 * x + m1 * y + m2 * z = u + v := by dsimp only [u, v]; ac_rfl
    rw [hassoc, huv, hu2, h2uv, hv2, hL, hsub1, hsub2, hsub3]
    let t1 := m1 * m1 * (y * y)
    let t2 := 2 * (m1 * m2) * (y * z)
    let t3 := m2 * m2 * (z * z)
    let base := m0 * (m0 * x * x) + m0 * (2 * m1 * x * y) + m0 * (2 * m2 * x * z) +
        m0 * m2 * (y * y) + 2 * (m0 * m3) * (y * z) + m0 * m4 * (z * z)
    have hR : m0 * (m0 * x * x) + (m0 * (2 * m1 * x * y) + m0 * (2 * m2 * x * z)) +
        (t1 + t2 + t3) + (m0 * m2 * (y * y) + -t1) + (2 * (m0 * m3) * (y * z) + -t2) +
        (m0 * m4 * (z * z) + -t3) = base + ((t1 + -t1) + (t2 + -t2) + (t3 + -t3)) := by
      dsimp only [base]; ac_rfl
    rw [hR, Int.add_right_neg, Int.add_right_neg, Int.add_right_neg, Int.add_zero, Int.add_zero, Int.add_zero]
  let d2 := m0 * m2 - m1 * m1
  let c := m0 * m3 - m1 * m2
  let A := m0 * x + m1 * y + m2 * z
  have step2 : d2 * (d2 * (y * y) + 2 * c * (y * z) + (m0 * m4 - m2 * m2) * (z * z)) =
      (d2 * y + c * z) * (d2 * y + c * z) + (d2 * (m0 * m4 - m2 * m2) - c * c) * (z * z) := by
    have hB : (d2 * y + c * z) * (d2 * y + c * z) =
        d2 * d2 * (y * y) + 2 * (d2 * c) * (y * z) + c * c * (z * z) := by
      simp only [Int.add_mul, Int.mul_add]
      have e1 : d2 * y * (d2 * y) = d2 * d2 * (y * y) := by ac_rfl
      have e2 : d2 * y * (c * z) = (d2 * c) * (y * z) := by ac_rfl
      have e3 : c * z * (d2 * y) = (d2 * c) * (y * z) := by ac_rfl
      have e4 : c * z * (c * z) = c * c * (z * z) := by ac_rfl
      have h2 : 2 * (d2 * c) * (y * z) = (d2 * c) * (y * z) + (d2 * c) * (y * z) := by
        rw [Int.mul_assoc 2, two_mul_int]
      rw [e1, e2, e3, e4, h2]
      ac_rfl
    have hL2 : d2 * (d2 * (y * y) + 2 * c * (y * z) + (m0 * m4 - m2 * m2) * (z * z)) =
        d2 * d2 * (y * y) + 2 * (d2 * c) * (y * z) + d2 * (m0 * m4 - m2 * m2) * (z * z) := by
      simp only [Int.mul_add]
      have p1 : d2 * (d2 * (y * y)) = d2 * d2 * (y * y) := by ac_rfl
      have p2 : d2 * (2 * c * (y * z)) = 2 * (d2 * c) * (y * z) := by ac_rfl
      have p3 : d2 * ((m0 * m4 - m2 * m2) * (z * z)) = d2 * (m0 * m4 - m2 * m2) * (z * z) := by ac_rfl
      rw [p1, p2, p3]
    have hs : (d2 * (m0 * m4 - m2 * m2) - c * c) * (z * z) =
        d2 * (m0 * m4 - m2 * m2) * (z * z) - c * c * (z * z) := Int.sub_mul _ _ _
    rw [hB, hL2, hs]
    exact (int_add_sub_cancel_pair (d2 * d2 * (y * y) + 2 * (d2 * c) * (y * z)) (c * c * (z * z)) (d2 * (m0 * m4 - m2 * m2) * (z * z))).symm
  have hjacobi : d2 * (m0 * m4 - m2 * m2) - c * c =
      m0 * (m0 * m2 * m4 - m0 * m3 * m3 - m1 * m1 * m4 + 2 * m1 * m2 * m3 - m2 * m2 * m2) := by
    dsimp only [d2, c]
    have hA : (m0 * m2 - m1 * m1) * (m0 * m4 - m2 * m2) =
        m0 * (m0 * m2 * m4) + -(m0 * (m2 * m2 * m2)) + -(m0 * (m1 * m1 * m4)) + (m1 * m1) * (m2 * m2) := by
      simp only [Int.sub_mul, Int.mul_sub]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      have p1 : m0 * m2 * (m0 * m4) = m0 * (m0 * m2 * m4) := by ac_rfl
      have p2 : m0 * m2 * (m2 * m2) = m0 * (m2 * m2 * m2) := by ac_rfl
      have p3 : m1 * m1 * (m0 * m4) = m0 * (m1 * m1 * m4) := by ac_rfl
      rw [p1, p2, p3]
      ac_rfl
    have hC : (m0 * m3 - m1 * m2) * (m0 * m3 - m1 * m2) =
        m0 * (m0 * m3 * m3) + -(m0 * (2 * m1 * m2 * m3)) + (m1 * m1) * (m2 * m2) := by
      simp only [Int.sub_mul, Int.mul_sub]
      simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
      have q1 : m0 * m3 * (m0 * m3) = m0 * (m0 * m3 * m3) := by ac_rfl
      have q2 : m0 * m3 * (m1 * m2) = m0 * (m1 * m2 * m3) := by ac_rfl
      have q3 : m1 * m2 * (m0 * m3) = m0 * (m1 * m2 * m3) := by ac_rfl
      have q4 : m1 * m2 * (m1 * m2) = (m1 * m1) * (m2 * m2) := by ac_rfl
      have q5 : m0 * (2 * m1 * m2 * m3) = m0 * (m1 * m2 * m3) + m0 * (m1 * m2 * m3) := by
        have r : 2 * m1 * m2 * m3 = m1 * m2 * m3 + m1 * m2 * m3 := by
          rw [Int.mul_assoc 2, Int.mul_assoc 2, two_mul_int]
        rw [r, Int.mul_add]
      rw [q1, q2, q3, q4, q5, Int.neg_add]
      ac_rfl
    have hR : m0 * (m0 * m2 * m4 - m0 * m3 * m3 - m1 * m1 * m4 + 2 * m1 * m2 * m3 - m2 * m2 * m2) =
        m0 * (m0 * m2 * m4) + -(m0 * (m0 * m3 * m3)) + -(m0 * (m1 * m1 * m4)) +
        m0 * (2 * m1 * m2 * m3) + -(m0 * (m2 * m2 * m2)) := by
      simp only [Int.mul_sub, Int.mul_add]
      simp only [Int.sub_eq_add_neg]
    rw [Int.sub_eq_add_neg, hA, hC, hR]
    simp only [Int.neg_add, Int.neg_neg]
    let s := (m1 * m1) * (m2 * m2)
    have hcancel :
        m0 * (m0 * m2 * m4) + -(m0 * (m2 * m2 * m2)) + -(m0 * (m1 * m1 * m4)) + s +
        (-(m0 * (m0 * m3 * m3)) + m0 * (2 * m1 * m2 * m3) + -s) =
        (m0 * (m0 * m2 * m4) + -(m0 * (m0 * m3 * m3)) + -(m0 * (m1 * m1 * m4)) +
        m0 * (2 * m1 * m2 * m3) + -(m0 * (m2 * m2 * m2))) + (s + -s) := by ac_rfl
    rw [hcancel, Int.add_right_neg, Int.add_zero]
  calc
    m0 * d2 * (m0 * x * x + 2 * m1 * x * y + 2 * m2 * x * z + m2 * y * y + 2 * m3 * y * z + m4 * z * z)
        = d2 * (m0 * (m0 * x * x + 2 * m1 * x * y + 2 * m2 * x * z + m2 * y * y + 2 * m3 * y * z + m4 * z * z)) := by
            rw [Int.mul_comm m0 d2, Int.mul_assoc]
    _ = d2 * (A * A + (d2 * (y * y) + 2 * c * (y * z) + (m0 * m4 - m2 * m2) * (z * z))) := by
            rw [step1]; dsimp only [A, d2, c]; congr 1; ac_rfl
    _ = d2 * (A * A) + d2 * (d2 * (y * y) + 2 * c * (y * z) + (m0 * m4 - m2 * m2) * (z * z)) := Int.mul_add _ _ _
    _ = d2 * (A * A) + ((d2 * y + c * z) * (d2 * y + c * z) + (d2 * (m0 * m4 - m2 * m2) - c * c) * (z * z)) := by
            rw [step2]
    _ = d2 * (A * A) + (d2 * y + c * z) * (d2 * y + c * z) +
        m0 * (m0 * m2 * m4 - m0 * m3 * m3 - m1 * m1 * m4 + 2 * m1 * m2 * m3 - m2 * m2 * m2) * (z * z) := by
            rw [hjacobi, ← Int.add_assoc]

/-- Theorem 18: Exact 3x3 Hankel-Sylvester non-negativity & infeasibility witness:
    (a) m0 > 0, d2 > 0, d3 >= 0 imply Q_3(x,y,z) >= 0 for all x, y, z;
    (b) m0 > 0, d2 > 0, d3 < 0 imply explicit witness (m1*m3 - m2^2, m1*m2 - m0*m3, d2)
        yields Q_3 < 0. -/
theorem hankel_3x3_sylvester_nonneg_and_witness (m0 m1 m2 m3 m4 : Int)
    (hm0 : 0 < m0) (hd2 : 0 < m0 * m2 - m1 * m1) :
    ((0 ≤ hankel3Det m0 m1 m2 m3 m4 → ∀ x y z, 0 ≤ hankel3Q m0 m1 m2 m3 m4 x y z) ∧
     (hankel3Det m0 m1 m2 m3 m4 < 0 →
       hankel3Q m0 m1 m2 m3 m4 (m1 * m3 - m2 * m2) (m1 * m2 - m0 * m3) (m0 * m2 - m1 * m1) < 0)) := by
  have hm0d2 : 0 < m0 * (m0 * m2 - m1 * m1) := Int.mul_pos hm0 hd2
  constructor
  · intro hd3 x y z
    have hid := hankel_3x3_sylvester_identity m0 m1 m2 m3 m4 x y z
    dsimp only at hid
    have h1 : 0 ≤ (m0 * m2 - m1 * m1) * ((m0 * x + m1 * y + m2 * z) * (m0 * x + m1 * y + m2 * z)) :=
      Int.mul_nonneg (Int.le_of_lt hd2) (int_sq_nonneg_aux _)
    have h2 : 0 ≤ ((m0 * m2 - m1 * m1) * y + (m0 * m3 - m1 * m2) * z) *
        ((m0 * m2 - m1 * m1) * y + (m0 * m3 - m1 * m2) * z) := int_sq_nonneg_aux _
    have h3 : 0 ≤ m0 * hankel3Det m0 m1 m2 m3 m4 * (z * z) :=
      Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hm0) hd3) (int_sq_nonneg_aux z)
    have hnn : 0 ≤ m0 * (m0 * m2 - m1 * m1) * hankel3Q m0 m1 m2 m3 m4 x y z := by
      rw [hid]; exact Int.add_nonneg (Int.add_nonneg h1 h2) h3
    exact int_nonneg_of_pos_mul_nonneg hm0d2 hnn
  · intro hd3
    let x := m1 * m3 - m2 * m2
    let y := m1 * m2 - m0 * m3
    let z := m0 * m2 - m1 * m1
    have hid := hankel_3x3_sylvester_identity m0 m1 m2 m3 m4 x y z
    dsimp only at hid
    have hA0 : m0 * x + m1 * y + m2 * z = 0 := by
      dsimp only [x, y, z]
      simp only [Int.mul_sub]
      simp only [Int.sub_eq_add_neg]
      have e1 : m0 * (m1 * m3) = m1 * (m0 * m3) := by ac_rfl
      have e2 : m0 * (m2 * m2) = m2 * (m0 * m2) := by ac_rfl
      have e3 : m1 * (m1 * m2) = m2 * (m1 * m1) := by ac_rfl
      rw [e1, e2, e3]
      let a := m1 * (m0 * m3)
      let b := m2 * (m0 * m2)
      let c := m2 * (m1 * m1)
      calc
        a + -b + (c + -a) + (b + -c) = (a + -a) + (b + -b) + (c + -c) := by ac_rfl
        _ = 0 + 0 + 0 := by rw [Int.add_right_neg, Int.add_right_neg, Int.add_right_neg]
        _ = 0 := by rfl
    have hB0 : (m0 * m2 - m1 * m1) * y + (m0 * m3 - m1 * m2) * z = 0 := by
      dsimp only [y, z]
      have hcomm : (m0 * m3 - m1 * m2) * (m0 * m2 - m1 * m1) =
          (m0 * m2 - m1 * m1) * (m0 * m3 - m1 * m2) := Int.mul_comm _ _
      rw [hcomm, ← Int.mul_add]
      have h0 : m1 * m2 - m0 * m3 + (m0 * m3 - m1 * m2) = 0 := by
        rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
        calc
          m1 * m2 + -(m0 * m3) + (m0 * m3 + -(m1 * m2))
              = (m1 * m2 + -(m1 * m2)) + (m0 * m3 + -(m0 * m3)) := by ac_rfl
          _ = 0 + 0 := by rw [Int.add_right_neg, Int.add_right_neg]
          _ = 0 := rfl
      rw [h0, Int.mul_zero]
    rw [hA0, hB0] at hid
    simp only [Int.mul_zero, Int.zero_add] at hid
    have hneg_rhs : 0 < -(m0 * hankel3Det m0 m1 m2 m3 m4 * (z * z)) := by
      have hz2 : 0 < z * z := Int.mul_pos hd2 hd2
      have hp : 0 < m0 * (-hankel3Det m0 m1 m2 m3 m4) * (z * z) :=
        Int.mul_pos (Int.mul_pos hm0 (int_neg_pos hd3)) hz2
      rw [Int.mul_neg, Int.neg_mul] at hp
      exact hp
    have hpos_neg : 0 < m0 * (m0 * m2 - m1 * m1) * (-hankel3Q m0 m1 m2 m3 m4 x y z) := by
      rw [Int.mul_neg, hid]
      exact hneg_rhs
    have hq_neg : 0 < -hankel3Q m0 m1 m2 m3 m4 x y z := int_pos_of_pos_mul_pos hm0d2 hpos_neg
    exact int_lt_zero_of_neg_pos hq_neg

end YangMillsOrthoCerts
