import CausalEndocrine.Arithmetic

namespace CausalEndocrine

structure Polynomial where
  q : Nat
  t : Nat
  d : Nat
  hq : 0 < q

/-- q z² - t z + d. The trace and determinant are nonnegative here. -/
def jury (p : Polynomial) :=
  p.t < p.q+p.d ∧ 0 < p.q+p.d+p.t ∧ p.d < p.q

def advance (p : Polynomial) (x y : Z) := sub (scale p.t x) (scale p.d y)

def energy (p : Polynomial) (x y : Z) :=
  sub (scale (p.q+p.d) (add (sq x) (sq y))) (scale p.t (add (mul x y) (mul x y)))

def loss (p : Polynomial) (x y : Z) :=
  sub (scale (p.q*p.q) (energy p x y)) (energy p (advance p x y) (scale p.q x))

def residual (p : Polynomial) (x y : Z) := sub (scale p.t x) (scale (p.q+p.d) y)

def insertIndex (n : Nat) : List Nat → List Nat
  | [] => [n]
  | a::l => if n ≤ a then n::a::l else a::insertIndex n l

def sorted : List Nat → List Nat
  | [] => []
  | a::l => insertIndex a (sorted l)

def total (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a::l => f a + total f l

theorem insertTotal (f : Nat → Nat) (n : Nat) (l : List Nat) :
    total f (insertIndex n l) = f n + total f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [insertIndex]
    split
    · rfl
    · change f a + total f (insertIndex n l) = f n + (f a + total f l)
      rw [ih, swapTerms]

theorem sortedTotal (f : Nat → Nat) (l : List Nat) : total f (sorted l) = total f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change total f (insertIndex a (sorted l)) = f a + total f l
    rw [insertTotal, ih]

/- Permutation of the 76 positive and negative terms after distributing the
    energy identity. Equal indices denote the same degree-five monomial. -/
set_option maxHeartbeats 1200000 in
theorem rearrange (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 m18 m19 m20 m21 m22 m23 m24 m25 m26 m27 m28 m29 m30 m31 m32 m33 m34 m35 : Nat) :
    m0 + (m1 + (m2 + (m3 + (m4 + (m5 + (m6 + (m7 + (m8 + (m9 + (m8 + (m9 + (m10 + (m11 + (m12 + (m13 + (m14 + (m15 + (m16 + (m17 + (m10 + (m11 + (m14 + (m15 + (m12 + (m13 + (m16 + (m17 + (m18 + (m19 + (m18 + (m19 + (m20 + (m21 + (m22 + (m23 + (m20 + (m21 + (m22 + (m23 + (m10 + (m24 + (m12 + (m25 + (m26 + (m27 + (m14 + (m27 + (m16 + (m10 + (m25 + (m14 + (m24 + (m26 + (m27 + (m12 + (m27 + (m16 + (m28 + (m21 + (m29 + (m21 + (m7 + (m30 + (m29 + (m30 + (m31 + (m32 + (m23 + (m33 + (m23 + (m5 + (m34 + (m33 + (m34 + (m35))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) =
    m20 + (m8 + (m21 + (m8 + (m6 + (m7 + (m21 + (m7 + (m30 + (m22 + (m9 + (m23 + (m9 + (m4 + (m5 + (m23 + (m5 + (m34 + (m11 + (m12 + (m13 + (m14 + (m27 + (m16 + (m15 + (m16 + (m17 + (m11 + (m14 + (m15 + (m12 + (m27 + (m16 + (m13 + (m16 + (m17 + (m18 + (m19 + (m18 + (m19 + (m26 + (m27 + (m26 + (m27 + (m25 + (m24 + (m25 + (m24 + (m20 + (m28 + (m21 + (m29 + (m21 + (m29 + (m30 + (m31 + (m22 + (m32 + (m23 + (m33 + (m23 + (m33 + (m34 + (m35 + (m0 + (m1 + (m2 + (m3 + (m10 + (m12 + (m10 + (m14 + (m10 + (m12 + (m10 + (m14))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) := by
  let f : Nat → Nat
    | 0 => m0
    | 1 => m1
    | 2 => m2
    | 3 => m3
    | 4 => m4
    | 5 => m5
    | 6 => m6
    | 7 => m7
    | 8 => m8
    | 9 => m9
    | 10 => m10
    | 11 => m11
    | 12 => m12
    | 13 => m13
    | 14 => m14
    | 15 => m15
    | 16 => m16
    | 17 => m17
    | 18 => m18
    | 19 => m19
    | 20 => m20
    | 21 => m21
    | 22 => m22
    | 23 => m23
    | 24 => m24
    | 25 => m25
    | 26 => m26
    | 27 => m27
    | 28 => m28
    | 29 => m29
    | 30 => m30
    | 31 => m31
    | 32 => m32
    | 33 => m33
    | 34 => m34
    | 35 => m35
    | _ => 0
  let l := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 10, 11, 14, 15, 12, 13, 16, 17, 18, 19, 18, 19, 20, 21, 22, 23, 20, 21, 22, 23, 10, 24, 12, 25, 26, 27, 14, 27, 16, 10, 25, 14, 24, 26, 27, 12, 27, 16, 28, 21, 29, 21, 7, 30, 29, 30, 31, 32, 23, 33, 23, 5, 34, 33, 34, 35]
  let r := [20, 8, 21, 8, 6, 7, 21, 7, 30, 22, 9, 23, 9, 4, 5, 23, 5, 34, 11, 12, 13, 14, 27, 16, 15, 16, 17, 11, 14, 15, 12, 27, 16, 13, 16, 17, 18, 19, 18, 19, 26, 27, 26, 27, 25, 24, 25, 24, 20, 28, 21, 29, 21, 29, 30, 31, 22, 32, 23, 33, 23, 33, 34, 35, 0, 1, 2, 3, 10, 12, 10, 14, 10, 12, 10, 14]
  have h : sorted l = sorted r := rfl
  exact (sortedTotal f l).symm.trans ((congrArg (total f) h).trans (sortedTotal f r))

set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
theorem energyIdentity (p : Polynomial) (x y : Z) :
    same (loss p x y)
      (sub (scale p.q (sq (residual p x y))) (scale p.d (sq (residual p x y)))) := by
  cases p; cases x; cases y
  unfold same
  conv => lhs; simp only [loss, energy, advance, residual, sq, sub, scale, mul, add,
    distribute, Nat.mul_add]; simp only [productAssoc, Nat.mul_comm, swapFactors]
  conv => rhs; simp only [loss, energy, advance, residual, sq, sub, scale, mul, add,
    distribute, Nat.mul_add]; simp only [productAssoc, Nat.mul_comm, swapFactors]

  conv => lhs; simp only [Nat.add_assoc]
  conv => rhs; simp only [Nat.add_assoc]
  apply rearrange

def away (x y : Z) := x.pos ≠ x.neg ∨ y.pos ≠ y.neg

theorem young (x y : Z) :
    below (add (mul x y) (mul x y)) (add (sq x) (sq y)) := by
  have h := squareNonneg (sub x y)
  unfold nonneg at h
  unfold below
  have eq : sq (sub x y) = sub (add (sq x) (sq y)) (add (mul x y) (mul x y)) := by
    cases x; cases y
    unfold sq sub mul add
    apply congr (congrArg Z.mk _) _
    all_goals
      conv => lhs; simp only [distribute, Nat.mul_add, Nat.mul_comm, Nat.add_assoc,
        Nat.add_comm, swapTerms]
      conv => rhs; simp only [Nat.mul_comm, Nat.add_assoc, Nat.add_comm, swapTerms]
  rw [eq] at h
  rw [Nat.add_comm]
  exact h

theorem normPositive (p : Polynomial) (j : jury p) (x y : Z) (h : away x y) :
    positive (energy p x y) := by
  let s := add (sq x) (sq y)
  let c := add (mul x y) (mul x y)
  have hs : positive s := by
    cases h with
    | inl i => exact positiveSum (squarePositive i) (squareNonneg y)
    | inr i => exact Nat.add_lt_add_of_le_of_lt (squareNonneg x) (squarePositive i)
  have a := differencePositive j.1 hs
  have b := scaleOrder p.t (young x y)
  let u := scale (p.q+p.d) s
  let v := scale p.t s
  let w := scale p.t c
  change u.neg + w.pos < u.pos + w.neg
  change u.neg + v.pos < u.pos + v.neg at a
  change w.pos + v.neg ≤ v.pos + w.neg at b
  have r := Nat.add_lt_add_of_lt_of_le a b
  rw [shuffle, Nat.add_comm v.pos w.neg, shuffle u.pos, Nat.add_comm v.neg] at r
  exact Nat.lt_of_add_lt_add_right r

theorem lossPositive (p : Polynomial) (j : jury p) (x y : Z)
    (h : (residual p x y).pos ≠ (residual p x y).neg) : positive (loss p x y) :=
  transferPositive (energyIdentity p x y) (differencePositive j.2.2 (squarePositive h))

theorem lossNonnegative (p : Polynomial) (j : jury p) (x y : Z) : nonneg (loss p x y) := by
  have h := energyIdentity p x y
  let z := sq (residual p x y)
  have i := squareNonneg (residual p x y)
  obtain ⟨k, hk⟩ := gap (Nat.le_of_lt j.2.2)
  have b : nonneg (sub (scale p.q z) (scale p.d z)) := by
    change p.q*z.neg + p.d*z.pos ≤ p.q*z.pos + p.d*z.neg
    rw [hk, distribute, distribute, Nat.add_assoc, Nat.add_comm (k*z.neg),
        ← Nat.add_assoc, Nat.add_assoc (p.d*z.pos), Nat.add_comm (k*z.pos),
        ← Nat.add_assoc, Nat.add_comm (p.d*z.pos)]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left k i)
  have t := Nat.add_le_add b (Nat.le_refl (loss p x y).neg)
  rw [← h, Nat.add_comm] at t
  exact Nat.le_of_not_gt fun g => Nat.not_lt_of_ge t (Nat.add_lt_add_right g _)

def contracts (p : Polynomial) :=
  (∀ x y, away x y → positive (energy p x y)) ∧
  (∀ x y, nonneg (loss p x y)) ∧
  (∀ x y, (residual p x y).pos ≠ (residual p x y).neg → positive (loss p x y))

theorem stabilityTriangle (p : Polynomial) : jury p ↔ contracts p := by
  constructor
  · intro h
    exact ⟨normPositive p h, lossNonnegative p h, lossPositive p h⟩
  · intro h
    have hp := Nat.add_pos_left p.hq p.d
    have e := h.1 ⟨1,0⟩ ⟨1,0⟩ (.inl ((Nat.ne_of_lt (Nat.zero_lt_succ 0)).symm))
    have t : p.t < p.q+p.d := by
      change 0 + p.t * 2 < (p.q+p.d)*2 at e
      rw [Nat.zero_add] at e
      exact Nat.lt_of_not_ge fun i => Nat.not_lt_of_ge (Nat.mul_le_mul_right 2 i) e
    have a := h.2.2 ⟨0,0⟩ ⟨1,0⟩
    have i : (residual p ⟨0,0⟩ ⟨1,0⟩).pos ≠ (residual p ⟨0,0⟩ ⟨1,0⟩).neg := by
      change 0 ≠ 0 + (p.q+p.d)*1
      rw [Nat.zero_add, Nat.mul_one]
      exact Nat.ne_of_lt hp
    have z := transferPositive (x := sub (scale p.q (sq (residual p ⟨0,0⟩ ⟨1,0⟩))) (scale p.d (sq (residual p ⟨0,0⟩ ⟨1,0⟩)))) (Eq.symm (energyIdentity p ⟨0,0⟩ ⟨1,0⟩)) (a i)
    refine ⟨t, Nat.add_pos_left hp _, Nat.lt_of_not_ge ?_⟩
    intro n
    simp only [positive, sub, scale, sq, residual, mul, Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at z
    exact Nat.not_lt_of_ge (Nat.mul_le_mul_right _ n) z

theorem flatDirection (p : Polynomial) (x y : Z)
    (h : (residual p x y).pos = (residual p x y).neg) :
    same (scale p.t x) (scale (p.q+p.d) y) := by
  change p.t*x.pos+(p.q+p.d)*y.neg = p.t*x.neg+(p.q+p.d)*y.pos at h
  rw [Nat.add_comm (p.t*x.neg)] at h
  exact h

theorem swapScales (a b : Nat) (x : Z) :
    scale a (scale b x) = scale b (scale a x) := by
  rw [scaleScale, Nat.mul_comm, scaleScale]

theorem flatTwice {a b : Nat} (h : a < b) {x y : Z}
    (e : same (scale a x) (scale b y)) (f : same (scale a y) (scale b x)) :
    x.pos = x.neg := by
  have i := scaleSame a e
  rw [swapScales a b] at i
  have k := chain i (scaleSame b f)
  rw [scaleScale, scaleScale] at k
  exact equalScales (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt h))
    (Nat.mul_lt_mul_of_pos_right h (Nat.lt_of_le_of_lt (Nat.zero_le _) h))) k

/-- The two consecutive losses cannot both vanish away from the origin. -/
theorem strictTwoSteps (p : Polynomial) (j : jury p) (x y : Z) (h : away x y) :
    positive (loss p x y) ∨ positive (loss p (advance p x y) (scale p.q x)) := by
  let z := advance p x y
  let w := scale p.q x
  cases Nat.decEq (residual p x y).pos (residual p x y).neg with
  | isFalse i => exact .inl (lossPositive p j x y i)
  | isTrue i =>
    cases Nat.decEq (residual p z w).pos (residual p z w).neg with
    | isFalse k => exact .inr (lossPositive p j z w k)
    | isTrue k =>
      have e := flatDirection p x y i
      have f := flatDirection p z w k
      have u : same (scale p.q y) z := by
        rw [scaleSum] at e
        change p.t*x.pos+(p.q*y.neg+p.d*y.neg) = p.q*y.pos+p.d*y.pos+p.t*x.neg at e
        change p.q*y.pos+(p.t*x.neg+p.d*y.pos) = p.t*x.pos+p.d*y.neg+p.q*y.neg
        rw [Nat.add_comm (p.t*x.neg), ← Nat.add_assoc, Nat.add_assoc (p.t*x.pos),
            Nat.add_comm (p.d*y.neg), e]
      have v := chain (scaleSame p.t u) f
      unfold w at v
      rw [swapScales p.t p.q, swapScales (p.q+p.d) p.q] at v
      have r := scaleInjective p.hq v
      cases h with
      | inl a => exact False.elim (a (flatTwice j.1 e r))
      | inr a => exact False.elim (a (flatTwice j.1 r e))

end CausalEndocrine
