namespace CausalEndocrine

/-- A signed integer represents pos minus neg. Equality of values is cross addition. -/
structure Z where
  pos : Nat
  neg : Nat

def embed : Int → Z
  | .ofNat n => ⟨n, 0⟩
  | .negSucc n => ⟨0, n+1⟩

structure RatPair where
  num : Z
  den : Nat
  positive : 0 < den

def add (x y : Z) : Z := ⟨x.pos+y.pos, x.neg+y.neg⟩
def sub (x y : Z) : Z := ⟨x.pos+y.neg, x.neg+y.pos⟩
def mul (x y : Z) : Z :=
  ⟨x.pos*y.pos + x.neg*y.neg, x.pos*y.neg + x.neg*y.pos⟩
def scale (k : Nat) (x : Z) : Z := ⟨k*x.pos, k*x.neg⟩
def sq (x : Z) := mul x x
def same (x y : Z) := x.pos + y.neg = y.pos + x.neg
def below (x y : Z) := x.pos + y.neg ≤ y.pos + x.neg
def positive (x : Z) := x.neg < x.pos
def nonneg (x : Z) := x.neg ≤ x.pos

theorem productAssoc : ∀ (a b c : Nat), a * b * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [productAssoc a b c, Nat.mul_add]
theorem distribute (a b c : Nat) : (a+b)*c=a*c+b*c := by
 rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]
theorem swapFactors (a b c : Nat) : a*(b*c)=b*(a*c) := by rw [← productAssoc,Nat.mul_comm a, productAssoc]
theorem swapTerms (a b c : Nat) : a+(b+c)=b+(a+c) := by rw [← Nat.add_assoc,Nat.add_comm a, Nat.add_assoc]

theorem scaleSum (a b : Nat) (x : Z) :
    scale (a+b) x = add (scale a x) (scale b x) := by
  unfold scale add
  rw [distribute, distribute]

theorem scaleScale (a b : Nat) (x : Z) :
    scale a (scale b x) = scale (a*b) x := by
  unfold scale
  rw [productAssoc, productAssoc]

theorem scaleOrder (a : Nat) {x y : Z} (h : below x y) :
    below (scale a x) (scale a y) := by
  have r := Nat.mul_le_mul_left a h
  rw [Nat.mul_add, Nat.mul_add] at r
  exact r

theorem cancelScale {a : Nat} (ha : 0 < a) {x y : Z}
    (h : below (scale a x) (scale a y)) : below x y := by
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [Nat.mul_add, Nat.mul_add]
  exact h

theorem shuffle (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
  rw [Nat.add_assoc, swapTerms b c, Nat.add_assoc]

theorem addOrder {x y u v : Z} (h : below x y) (i : below u v) :
    below (add x u) (add y v) := by
  have r := Nat.add_le_add h i
  rw [shuffle, shuffle y.pos] at r
  exact r

theorem positiveSum {x y : Z} (h : positive x) (i : nonneg y) :
    positive (add x y) := Nat.add_lt_add_of_lt_of_le h i

theorem positiveScale {x : Z} {n : Nat} (h : positive x) (i : 0 < n) :
    positive (scale n x) := Nat.mul_lt_mul_of_pos_left h i

theorem gap {a b : Nat} (h : a ≤ b) : ∃ k, b = a+k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨k, rfl⟩ := ih
    exact ⟨k+1, rfl⟩

theorem squareNonneg (x : Z) : nonneg (sq x) := by
  change x.pos*x.neg + x.neg*x.pos ≤ x.pos*x.pos + x.neg*x.neg
  have aux (a b : Nat) (h : a ≤ b) : a*b+b*a ≤ a*a+b*b := by
    obtain ⟨k, rfl⟩ := gap h
    rw [distribute, distribute, Nat.mul_add k, Nat.mul_add a,
      shuffle, ← Nat.add_assoc (a*a) (a*a+a*k), ← Nat.add_assoc (a*a),
      Nat.add_assoc (a*a+a*a) (a*k) (k*a+k*k), ← Nat.add_assoc (a*k)]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.le_add_right _ _)
  cases Nat.le_total x.pos x.neg with
  | inl h => exact aux _ _ h
  | inr h =>
    rw [Nat.add_comm, Nat.add_comm (x.pos*x.pos)]
    exact aux _ _ h

theorem transferPositive {x y : Z} (h : same x y) (i : positive y) : positive x := by
  have p := Nat.add_lt_add_right i x.neg
  rw [← h, Nat.add_comm y.neg] at p
  exact Nat.lt_of_add_lt_add_right p

theorem squarePositive {x : Z} (h : x.pos ≠ x.neg) : positive (sq x) := by
  have aux (a b : Nat) (i : a < b) : a*b+b*a < a*a+b*b := by
    obtain ⟨k, rfl⟩ := gap (Nat.le_of_lt i)
    have hk : 0 < k := by
      exact Nat.lt_of_add_lt_add_left (show a+0 < a+k from i)
    rw [distribute, distribute, Nat.mul_add k, Nat.mul_add a,
      shuffle, ← Nat.add_assoc (a*a) (a*a+a*k), ← Nat.add_assoc (a*a),
      Nat.add_assoc (a*a+a*a) (a*k) (k*a+k*k), ← Nat.add_assoc (a*k)]
    exact Nat.add_lt_add_left (Nat.add_lt_add_left (Nat.mul_pos hk hk) _) _
  change x.pos*x.neg + x.neg*x.pos < x.pos*x.pos + x.neg*x.neg
  cases Nat.lt_trichotomy x.pos x.neg with
  | inl i => exact aux _ _ i
  | inr i =>
    cases i with
    | inl e => exact False.elim (h e)
    | inr j =>
      rw [Nat.add_comm, Nat.add_comm (x.pos*x.pos)]
      exact aux _ _ j

theorem differencePositive {a b : Nat} {x : Z} (h : b < a) (i : positive x) :
    positive (sub (scale a x) (scale b x)) := by
  obtain ⟨k, rfl⟩ := gap (Nat.le_of_lt h)
  have hk : 0 < k := Nat.lt_of_add_lt_add_left (show b+0 < b+k from h)
  change (b+k)*x.neg+b*x.pos < (b+k)*x.pos+b*x.neg
  rw [distribute, distribute, Nat.add_assoc, Nat.add_comm (k*x.neg),
      ← Nat.add_assoc, Nat.add_assoc (b*x.pos), Nat.add_comm (k*x.pos),
      ← Nat.add_assoc, Nat.add_comm (b*x.pos)]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left i hk) _

theorem cancelSum (k : Nat) {a b : Nat} (h : a+k = b+k) : a = b := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ih (Nat.succ.inj h)

theorem chain {x y z : Z} (h : same x y) (i : same y z) : same x z := by
  have e : x.pos+y.neg+(y.pos+z.neg) = y.pos+x.neg+(z.pos+y.neg) :=
    congr (congrArg (fun a b : Nat => a+b) h) i
  rw [Nat.add_comm y.pos z.neg, shuffle, Nat.add_comm y.pos x.neg,
      shuffle x.neg, Nat.add_comm x.neg, Nat.add_comm y.neg] at e
  exact cancelSum _ e

theorem scaleSame (a : Nat) {x y : Z} (h : same x y) :
    same (scale a x) (scale a y) := by
  have e := congrArg (Nat.mul a) h
  change a*(x.pos+y.neg) = a*(y.pos+x.neg) at e
  rw [Nat.mul_add, Nat.mul_add] at e
  exact e

theorem scaleInjective {a : Nat} (ha : 0 < a) {x y : Z}
    (h : same (scale a x) (scale a y)) : same x y := by
  exact Nat.le_antisymm (cancelScale ha (Nat.le_of_eq h))
    (cancelScale ha (Nat.le_of_eq (Eq.symm h)))

theorem equalScales {a b : Nat} (i : a < b) {x : Z}
    (h : same (scale a x) (scale b x)) : x.pos = x.neg := by
  change a*x.pos+b*x.neg = b*x.pos+a*x.neg at h
  cases Nat.lt_trichotomy x.pos x.neg with
  | inl j =>
    have e := differencePositive i (x := ⟨x.neg,x.pos⟩) j
    change b*x.pos+a*x.neg < b*x.neg+a*x.pos at e
    rw [Nat.add_comm (b*x.neg), h] at e
    exact False.elim (Nat.lt_irrefl _ e)
  | inr j =>
    cases j with
    | inl k => exact k
    | inr k =>
      have e := differencePositive i (x := x) k
      change b*x.neg+a*x.pos < b*x.pos+a*x.neg at e
      rw [Nat.add_comm (b*x.neg), h] at e
      exact False.elim (Nat.lt_irrefl _ e)

end CausalEndocrine
