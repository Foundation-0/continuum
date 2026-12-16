import CausalEndocrine.Arithmetic

namespace CausalEndocrine

/-- D = b + a, so b is exactly the retained weight D - a. -/
structure Rate where
  b : Nat
  a : Nat
  active : 0 < a

def Rate.D (r : Rate) := r.b + r.a

theorem denominatorPositive (r : Rate) : 0 < r.D :=
  Nat.lt_of_lt_of_le r.active (Nat.le_add_left _ _)

def mix (r : Rate) (x u : Z) := add (scale r.b x) (scale r.a u)

theorem mixMono (r : Rate) {x y u v : Z} (h : below x y) (i : below u v) :
    below (mix r x u) (mix r y v) := addOrder (scaleOrder _ h) (scaleOrder _ i)

theorem mixConstant (r : Rate) (x : Z) : mix r x x = scale r.D x :=
  (scaleSum _ _ _).symm

/-- Inputs are expressed in the initial unit. Denominators grow by D at each step. -/
def ema (r : Rate) (x : Z) (u : Nat → Z) : Nat → RatPair
  | 0 => ⟨x, 1, Nat.zero_lt_succ _⟩
  | t+1 =>
    let g := ema r x u t
    ⟨mix r g.num (scale g.den (u t)), r.D*g.den,
      Nat.mul_pos (denominatorPositive r) g.positive⟩

theorem emaMonotone (r : Rate) {x y : Z} {u v : Nat → Z}
    (h : below x y) (i : ∀ t, below (u t) (v t)) (t : Nat) :
    (ema r x u t).den = (ema r y v t).den ∧
    below (ema r x u t).num (ema r y v t).num := by
  induction t with
  | zero => exact ⟨rfl, h⟩
  | succ t ih =>
    refine ⟨congrArg (Nat.mul r.D) ih.1, mixMono r ih.2 ?_⟩
    change below (scale (ema r x u t).den (u t)) (scale (ema r y v t).den (v t))
    rw [ih.1]
    exact scaleOrder _ (i t)

def bounded (l x h : Z) := below l x ∧ below x h

theorem boxInvariant (r : Rate) {l x h : Z} {u : Nat → Z}
    (hx : bounded l x h) (hu : ∀ t, bounded l (u t) h) (t : Nat) :
    bounded (scale (ema r x u t).den l) (ema r x u t).num
      (scale (ema r x u t).den h) := by
  induction t with
  | zero =>
    have one (z : Z) : scale 1 z = z := by
      unfold scale
      rw [Nat.one_mul, Nat.one_mul]
    change bounded (scale 1 l) x (scale 1 h)
    rw [one, one]
    exact hx
  | succ t ih =>
    let g := ema r x u t
    change bounded (scale (r.D*g.den) l) (mix r g.num (scale g.den (u t)))
      (scale (r.D*g.den) h)
    rw [← scaleScale, ← scaleScale, ← mixConstant, ← mixConstant]
    exact ⟨mixMono r ih.1 (scaleOrder _ (hu t).1), mixMono r ih.2 (scaleOrder _ (hu t).2)⟩

def origin : Z := ⟨0,0⟩

theorem signPreserved (r : Rate) {x : Z} {u : Nat → Z}
    (h : nonneg x) (i : ∀ t, nonneg (u t)) (t : Nat) : nonneg (ema r x u t).num := by
  induction t with
  | zero => exact h
  | succ t ih =>
    exact Nat.add_le_add (Nat.mul_le_mul_left r.b ih)
      (Nat.mul_le_mul_left r.a (Nat.mul_le_mul_left (ema r x u t).den (i t)))

theorem overshoot :
    same (scale 4 ⟨0,1⟩) (sub (scale 5 origin) (scale 1 ⟨4,0⟩)) ∧
    ¬ bounded origin ⟨0,1⟩ ⟨4,0⟩ :=
  ⟨rfl, fun h => Nat.lt_irrefl 0 h.1⟩

/-- After the first impulse the numerator is a*u, in units of 1/D.
    The remaining trajectory has zero input. -/
def tailState (r : Rate) (u : Z) (t : Nat) := ema r (scale r.a u) (fun _ => origin) t

def magnitudeBound (x : Z) (m : Nat) := bounded ⟨0,m⟩ x ⟨m,0⟩

theorem glitchBound (r : Rate) {u : Z} {M : Nat} (h : magnitudeBound u M) (t : Nat) :
    magnitudeBound (tailState r u t).num ((tailState r u t).den * (r.a*M)) := by
  have z : bounded ⟨0,M⟩ origin ⟨M,0⟩ := ⟨Nat.zero_le _, Nat.zero_le _⟩
  have s (x : Z) (i : magnitudeBound x M) :
      bounded (scale r.a ⟨0,M⟩) (scale r.a x) (scale r.a ⟨M,0⟩) :=
    ⟨scaleOrder _ i.1, scaleOrder _ i.2⟩
  exact boxInvariant r (u := fun _ => origin) (s u h) (fun _ => s origin z) t

theorem noCrossing (r : Rate) {u : Z} {M θ : Nat} (h : magnitudeBound u M)
    (i : r.a*M < r.D*θ) (t : Nat) :
    let g := tailState r u t
    g.num.pos < g.den*(r.D*θ) + g.num.neg ∧ g.num.neg < g.den*(r.D*θ) + g.num.pos := by
  let g := tailState r u t
  have p := Nat.mul_lt_mul_of_pos_left i g.positive
  have b := glitchBound r h t
  have lo : g.num.neg ≤ g.num.pos + g.den*(r.a*M) := by
    have l := b.1
    change 0 + g.num.neg ≤ _ at l
    rw [Nat.zero_add] at l
    exact l
  rw [Nat.add_comm] at lo
  exact ⟨Nat.lt_of_le_of_lt b.2 (Nat.add_lt_add_right p _),
         Nat.lt_of_le_of_lt lo (Nat.add_lt_add_right p _)⟩

end CausalEndocrine
