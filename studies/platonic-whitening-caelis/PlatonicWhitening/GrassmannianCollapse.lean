import PlatonicWhitening.MatrixAlgebra

namespace PlatonicWhitening
open D2
variable {m : Nat}

def den (X : Mat m 2) := det (rightGram X)
def leftNumer (X : Mat m 2) := adj (rightGram X) * transpose X
def projector (X : Mat m 2) := X * leftNumer X

def SameProjector (X Y : Mat m 2) :=
  smul (den Y) (projector X) = smul (den X) (projector Y)

def whiteningDistanceSq (X Y : Mat m 2) :=
  frobSq (sub (smul (den Y) (projector X)) (smul (den X) (projector Y)))

theorem left_inverse (X : Mat m 2) : leftNumer X * X = smul (den X) (id 2) := by
  unfold leftNumer
  rw [assoc]
  exact adj_mul _

theorem projector_fixes (X : Mat m 2) : projector X * X = smul (den X) X := by
  unfold projector
  rw [assoc, left_inverse, mulScale, mulId]

theorem projector_idempotent (X : Mat m 2) :
    projector X * projector X = smul (den X) (projector X) := by
  change projector X * (X * leftNumer X) = _
  rw [← assoc, projector_fixes, scaleMul]
  rfl

theorem projector_symm (X : Mat m 2) : transpose (projector X) = projector X := by
  unfold projector leftNumer rightGram
  rw [transpose_mul, transpose_mul, trTr, adj_transpose, transpose_mul, trTr, assoc]

theorem den_mul (X : Mat m 2) (A : Mat 2 2) :
    den (X * A) = det A * det A * den X := by
  unfold den rightGram
  rw [transpose_mul, assoc, ← assoc (transpose X), det_mul, det_mul, det_transpose,
    mc (det (transpose X * X)), mm]

theorem projector_mul (X : Mat m 2) (A : Mat 2 2) :
    projector (X * A) = smul (det A * det A) (projector X) := by
  unfold projector leftNumer rightGram
  rw [transpose_mul, assoc (transpose A), ← assoc (transpose X), adj_mul_reverse,
    adj_mul_reverse, assoc _ (adj (transpose A)), ← assoc (adj (transpose A)),
    adj_mul, det_transpose, scaleMul, idMul, mulScale, mulScale, ← assoc, ← assoc,
    assoc X A (adj A), mul_adj_eq_det_smul_id, mulScale, mulId, scaleMul, scaleMul, scaleScale, assoc]

theorem projector_gl2_invariant (X : Mat m 2) (A : Mat 2 2) :
    projector (X * A) = smul (det A * det A) (projector X) ∧
    den (X * A) = det A * det A * den X ∧ SameProjector X (X * A) := by
  refine ⟨projector_mul X A, den_mul X A, ?_⟩
  unfold SameProjector
  rw [projector_mul, den_mul, scaleScale, mc (den X)]

theorem whitening_blind (X : Mat m 2) (A : Mat 2 2) (hx : den X ≠ 0) (ha : det A ≠ 0) :
    den (X * A) ≠ 0 ∧ whiteningDistanceSq X (X * A) = 0 := by
  constructor
  · rw [den_mul]
    exact nzMul (nzMul ha ha) hx
  · unfold whiteningDistanceSq
    rw [(projector_gl2_invariant X A).2.2, frob_zero]

def shear (k : Int) := mat2 1 k 0 1
def diagonal (a b : Int) := mat2 a 0 0 b

theorem det_shear (k : Int) : det (shear k) = 1 := by
  unfold shear
  apply proveEq
  simp only [det]
  dsimp only [entry, get, mat2, Fin.val_ofNat, Nat.reduceMod]
  unfold Same
  try rfl
  all_goals
    apply start
    conv =>
      lhs
      try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
        Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
      simp only [↓pushNeg, pushPos]
      try simp only [Int.add_zero, az, aa, ac, alc]
    first | exact (finish _ _).trans (cancel _) | rfl

theorem det_diagonal (a b : Int) : det (diagonal a b) = a*b := by
  unfold diagonal
  apply proveEq
  simp only [det]
  dsimp only [entry, get, mat2, Fin.val_ofNat, Nat.reduceMod]
  unfold Same
  try rfl
  all_goals
    apply start
    conv =>
      lhs
      try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
        Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
      simp only [↓pushNeg, pushPos]
      try simp only [Int.add_zero, az, aa, ac, alc]
    first | exact (finish _ _).trans (cancel _) | rfl

theorem shear_blind (X : Mat m 2) (hx : den X ≠ 0) (k : Int) :
    whiteningDistanceSq X (X * shear k) = 0 :=
  (whitening_blind X _ hx (by rw [det_shear]; exact fun h => by cases h)).2

theorem diagonal_blind (X : Mat m 2) (hx : den X ≠ 0) (a b : Int) (h : a*b ≠ 0) :
    whiteningDistanceSq X (X * diagonal a b) = 0 :=
  (whitening_blind X _ hx (by rw [det_diagonal]; exact h)).2

theorem gram_action (X : Mat m n) (A : Mat n k) :
    gram (X * A) = (X * gram A) * transpose X := by
  unfold gram
  rw [transpose_mul, ← assoc, assoc X A]

theorem trScale (s : Int) (X : Mat m n) : transpose (smul s X) = smul s (transpose X) := by
  apply ext
  intro i j
  rw [atTr, atScale, atScale, atTr]

theorem gram_scale (s : Int) (X : Mat m n) : gram (smul s X) = smul (s*s) (gram X) := by
  unfold gram
  rw [trScale, scaleMul, mulScale, scaleScale]

theorem gram_distortion (X : Mat m 2) (hx : den X ≠ 0) (A : Mat 2 2)
    (ha : ¬ isOrthogonal A) : 0 < frobSq (sub (gram (X * A)) (gram X)) := by
  apply frob_pos
  intro h
  have e := congrArg (fun G => (leftNumer X * G) * transpose (leftNumer X)) h
  have pull (Y : Mat m 2) :
      (leftNumer X * gram Y) * transpose (leftNumer X) = gram (leftNumer X * Y) := by
    unfold gram
    rw [transpose_mul, ← assoc, ← assoc]
  rw [pull, pull, ← assoc, left_inverse, scaleMul, idMul, gram_scale, gram_scale] at e
  apply ha
  have t := scaleInj (nzMul hx hx) e
  rw [gram, gram, idMul, id2] at t
  exact t

/-- The rational change of basis is B/s. -/
def Related (X Y : Mat m 2) :=
  ∃ (B : Mat 2 2) (s : Int), det B ≠ 0 ∧ s ≠ 0 ∧ X * B = smul s Y

theorem scalar_action (X : Mat m 2) (s : Int) :
    X * diagonal s s = smul s X := by
  have h : diagonal s s = smul s (id 2) := by
    unfold diagonal
    apply ext
    apply split2 <;> apply split2
    all_goals
      apply proveEq
      simp only [id2, atScale]
      dsimp only [entry, get, mat2, Fin.val_ofNat, Nat.reduceMod]
      unfold Same
      try rfl
      all_goals
        apply start
        conv =>
          lhs
          try simp only [two, Int.sub_eq_add_neg, am, ma, nm, mn, negAdd, Int.neg_neg,
            Int.neg_zero, Int.mul_zero, mz, om, mo, aa, mm, mc, mlc]
          simp only [↓pushNeg, pushPos]
          try simp only [Int.add_zero, az, aa, ac, alc]
        first | exact (finish _ _).trans (cancel _) | rfl
  rw [h, mulScale, mulId]

theorem projector_maximal (X Y : Mat m 2) (hx : den X ≠ 0) (hy : den Y ≠ 0) :
    SameProjector X Y ↔ Related X Y := by
  constructor
  · intro e
    have action : X * (leftNumer X * Y) = smul (den X) Y := by
      rw [← assoc]
      apply scaleInj hy
      change smul (den Y) (projector X * Y) = _
      rw [← scaleMul, e, scaleMul, projector_fixes, scaleScale, scaleScale, mc]
    refine ⟨leftNumer X * Y, den X, ?_, hx, action⟩
    have d := congrArg den action
    rw [den_mul, ← scalar_action, den_mul, det_diagonal] at d
    intro h
    rw [h, mz, mz] at d
    exact nzMul (nzMul (nzMul hx hx) (nzMul hx hx)) hy d.symm
  · rintro ⟨B,s,hb,hs,h⟩
    rw [← scalar_action] at h
    have h₁ := (projector_gl2_invariant X B).2.2
    have h₂ := (projector_gl2_invariant Y (diagonal s s)).2.2
    unfold SameProjector at *
    rw [← h] at h₂
    apply scaleInj (show den (X * B) ≠ 0 from (whitening_blind X B hx hb).1)
    rw [scaleScale, mc, ← scaleScale, h₁, scaleScale, scaleScale, mc (den (X * B)),
      ← scaleScale (den X) (den (X * B)), h₂, scaleScale, mc (den Y)]

end PlatonicWhitening
