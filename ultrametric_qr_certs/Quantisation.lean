prelude
import Init.Data.Nat.Basic
import Init.Data.List.Basic
import Init.Tactics

/-!
Exact finite rational certificates. Clear a common positive denominator within
each of distances, payoffs and masses. A common translation makes all payoffs
nonnegative and cancels from every difference. A list of weighted atoms
represents the measure obtained by summing weights at equal locations.
-/

namespace Quantisation

variable {X : Type}

structure Ultra (X : Type) where
  d : X → X → Nat
  diag : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  strong : ∀ x y z, d x z ≤ max (d x y) (d y z)

/- Read digits from index D-1 down to zero. A split after k matching
digits leaves D-k levels, giving p^(D-k) in units of p^(-D). -/
def treeDistance (p : Nat) (digit : X → Nat → Nat) : Nat → X → X → Nat
  | 0, _, _ => 0
  | n+1, x, y =>
    if digit x n = digit y n then treeDistance p digit n x y else p^(n+1)

theorem treeBound {p : Nat} (hp : 1 ≤ p) (digit : X → Nat → Nat) (n : Nat) (x y : X) :
    treeDistance p digit n x y ≤ p^n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [treeDistance]
    cases Decidable.em (digit x n = digit y n) with
    | inr h => rw [ite_eq_right h]; exact Nat.le_refl _
    | inl h =>
      have step := Nat.mul_le_mul_left (p^n) hp
      rw [Nat.mul_one] at step
      rw [ite_eq_left h, Nat.pow_succ]
      exact Nat.le_trans ih step

theorem maxBounds (a b : Nat) : a ≤ max a b ∧ b ≤ max a b := by
  rw [Nat.max_def]
  cases Nat.lt_or_ge b a with
  | inl h => rw [ite_eq_right (Nat.not_le_of_gt h)]; exact ⟨Nat.le_refl _, Nat.le_of_lt h⟩
  | inr h => rw [ite_eq_left h]; exact ⟨h, Nat.le_refl _⟩

/-- A split on either leg bounds the opposite distance by the whole
subtree diameter. If both legs stay together, descend one level. -/
theorem treeStrong {p : Nat} (hp : 1 ≤ p) (digit : X → Nat → Nat) (n : Nat) (x y z : X) :
    treeDistance p digit n x z ≤
      max (treeDistance p digit n x y) (treeDistance p digit n y z) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have bound := treeBound hp digit (n+1) x z
    rw [treeDistance] at bound
    rw [treeDistance, treeDistance, treeDistance]
    cases Decidable.em (digit x n = digit y n) with
    | inr xy =>
      rw [ite_eq_right xy]
      exact Nat.le_trans bound (maxBounds _ _).left
    | inl xy =>
      cases Decidable.em (digit y n = digit z n) with
      | inr yz =>
        rw [ite_eq_right yz]
        exact Nat.le_trans bound (maxBounds _ _).right
      | inl yz =>
        rw [ite_eq_left xy, ite_eq_left yz, ite_eq_left (xy.trans yz)]
        exact ih

def prefixTree {p : Nat} (hp : 1 ≤ p) (digit : X → Nat → Nat) (depth : Nat) : Ultra X where
  d := treeDistance p digit depth
  diag := by
    intro x
    induction depth with
    | zero => rfl
    | succ n ih => rw [treeDistance, ite_eq_left rfl, ih]
  symm := by
    intro x y
    induction depth with
    | zero => rfl
    | succ n ih =>
      rw [treeDistance, treeDistance]
      cases Decidable.em (digit x n = digit y n) with
      | inl h => rw [ite_eq_left h, ite_eq_left h.symm, ih]
      | inr h => rw [ite_eq_right h, ite_eq_right (fun k => h k.symm)]
  strong := treeStrong hp digit depth

def rootedTree (p depth : Nat) (hp : 1 ≤ p) : Ultra (Fin (p^depth)) :=
  prefixTree hp (fun i j => i.val / p^j % p) depth

theorem rootedStrong (p depth : Nat) (hp : 1 ≤ p) (x y z : Fin (p^depth)) :
    let d := (rootedTree p depth hp).d
    d x z ≤ max (d x y) (d y z) :=
  (rootedTree p depth hp).strong x y z

variable {u : Ultra X} {r s : Nat}

/-- Open balls, with strict membership even at a level of the tree. -/
def Ball (u : Ultra X) (r : Nat) (x y : X) := u.d x y < r

theorem ballEquivalence (u : Ultra X) (hr : 0 < r) : Equivalence (Ball u r) := by
  constructor
  case refl =>
    intro x
    unfold Ball
    rw [u.diag]
    exact hr
  case symm =>
    intro x y h
    unfold Ball at *
    rw [u.symm]
    exact h
  case trans =>
    intro x y z hxy hyz
    apply Nat.lt_of_le_of_lt (u.strong x y z)
    rw [Nat.max_def]
    cases Nat.lt_or_ge (u.d y z) (u.d x y) with
    | inl h => rw [ite_eq_right (Nat.not_le_of_gt h)]; exact hxy
    | inr h => rw [ite_eq_left h]; exact hyz

/-- Two balls that meet agree pointwise, so distinct cells are disjoint. -/
theorem meet (hr : 0 < r) {x y z : X} (hx : Ball u r x z) (hy : Ball u r y z) :
    ∀ w, Ball u r x w ↔ Ball u r y w := by
  have e := ballEquivalence u hr
  have h := e.trans hx (e.symm hy)
  exact fun _ => ⟨fun hw => e.trans (e.symm h) hw, fun hw => e.trans h hw⟩

/-- The r-neighbourhood of each point stays on its side of the boundary. -/
theorem clopen (hr : 0 < r) (x y : X) :
    (Ball u r x y → ∀ z, Ball u r y z → Ball u r x z) ∧
    (¬ Ball u r x y → ∀ z, Ball u r y z → ¬ Ball u r x z) := by
  have e := ballEquivalence u hr
  exact ⟨fun h _ k => e.trans h k, fun h _ k j => h (e.trans j (e.symm k))⟩

structure Representatives (u : Ultra X) (r : Nat) where
  q : X → X
  near : ∀ x, Ball u r x (q x)
  same : ∀ x y, Ball u r x y → q x = q y

abbrev Atoms (X : Type) := List (X × Nat)

def integral (v : X → Nat) : Atoms X → Nat
  | [] => 0
  | (x,w) :: xs => w * v x + integral v xs

def Q (a : Representatives u r) : Atoms X → Atoms X
  | [] => []
  | (x,w) :: xs => (a.q x,w) :: Q a xs

theorem nesting (a : Representatives u r) (b : Representatives u s) (hrs : r ≤ s)
    (μ : Atoms X) : Q b (Q a μ) = Q b μ := by
  induction μ with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk x w =>
      have h := b.same x (a.q x) (Nat.lt_of_lt_of_le (a.near x) hrs)
      rw [Q, Q, Q, ih, ← h]

theorem idempotence (a : Representatives u r) (μ : Atoms X) :
    Q a (Q a μ) = Q a μ := nesting a a (Nat.le_refl r) μ

theorem pushIntegral (a : Representatives u r) (μ : Atoms X) (v : X → Nat) :
    integral v (Q a μ) = integral (fun x => v (a.q x)) μ := by
  induction μ with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | mk x w => rw [Q, integral, integral, ih]

def total (μ : Atoms X) := integral (fun _ => 1) μ

theorem massConservation (a : Representatives u r) (μ : Atoms X) :
    total (Q a μ) = total μ := pushIntegral a μ (fun _ => 1)

def ballMass (u : Ultra X) (r : Nat) (x : X) (μ : Atoms X) :=
  integral (fun y => if u.d x y < r then 1 else 0) μ

/-- Agreement at every open radius s ≥ r implies the infimum is at most r. -/
theorem contraction (a : Representatives u r) (hr : 0 < r) (hrs : r ≤ s)
    (x : X) (μ : Atoms X) : ballMass u s x (Q a μ) = ballMass u s x μ := by
  have e := ballEquivalence u (Nat.lt_of_lt_of_le hr hrs)
  induction μ with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | mk y w =>
      have h : Ball u s y (a.q y) := Nat.lt_of_lt_of_le (a.near y) hrs
      unfold ballMass at *
      rw [Q, integral, integral, ih]
      cases Nat.lt_or_ge (u.d x y) s with
      | inl k =>
        have m : u.d x (a.q y) < s := e.trans k h
        rw [ite_eq_left k, ite_eq_left m]
      | inr k =>
        have l := Nat.not_lt_of_ge k
        have m : ¬ u.d x (a.q y) < s := fun p => l (e.trans p (e.symm h))
        rw [ite_eq_right l, ite_eq_right m]

-- v fixes all opponents at the restricted equilibrium. The payoff base
-- is the value there. The oscillation hypothesis ranges over ordered pairs.
theorem liftPure (a : Representatives u r) (v : X → Nat) (base γ : Nat)
    (eqm : ∀ x, v (a.q x) ≤ base)
    (osc : ∀ x y, Ball u r x y → v x ≤ v y + γ) (x : X) :
    v x ≤ base + γ :=
  Nat.le_trans (osc x (a.q x) (a.near x)) (Nat.add_le_add_right (eqm x) γ)

theorem distribute (a b c : Nat) : (a+b)*c = a*c + b*c := by
  induction b with
  | zero => rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero]
  | succ b ih => rw [Nat.add_succ, Nat.succ_mul, ih, Nat.succ_mul, Nat.add_assoc]

/-- After division by total mass and payoff scale, the gain of any mixed
deviation is at most γ in payoff units. Only the deviator moves. -/
theorem liftMixed (a : Representatives u r) (v : X → Nat) (base γ : Nat)
    (eqm : ∀ x, v (a.q x) ≤ base)
    (osc : ∀ x y, Ball u r x y → v x ≤ v y + γ) (μ : Atoms X) :
    integral v μ ≤ total μ * (base + γ) := by
  induction μ with
  | nil =>
    change 0 ≤ 0 * _
    exact Nat.zero_le _
  | cons x xs ih =>
    cases x with
    | mk x w =>
      unfold total at *
      rw [integral, integral, Nat.mul_one, distribute]
      exact Nat.add_le_add (Nat.mul_le_mul_left w (liftPure a v base γ eqm osc x)) ih

/- Two occupied sibling pairs, at leaves (0,1) and (16,17). Use units of
2⁻⁵⁵. In [1/4,1/2) the binary64 spacing is 2 units and in [1/2,1) it is 4.
roundAt is round-to-nearest with ties going to the even significand. -/
def roundAt (step n : Nat) : Nat :=
  let k := n / step
  let t := (n % step) * 2
  if t < step then k * step
  else if step < t then (k+1) * step
  else if k % 2 = 0 then k * step else (k+1) * step

def half := 2^54

-- Inputs here are below one. Up to 2^53 every integer is representable.
def roundMass (n : Nat) :=
  if n ≤ 2^53 then n else roundAt (if n < half then 2 else 4) n

theorem binary64Mass :
    ((half-2)+1) + 2 = half+1 ∧
    ((half-2)+1) + (half+1) = 2^55 ∧
    roundMass ((half-2)+1) = half ∧ roundMass (half+1) = half ∧
    roundMass (half-2) ≠ roundMass half := by decide

theorem binary64Boundary :
    half < half+1 ∧ ¬ (roundMass half < roundMass (half+1)) := by decide

/- Restrict the tree to the occupied leaves. Their open-ball cuts at the five
levels agree with the nonempty intersections of the full cuts with the support.
Distances below are in sixteenths. -/
inductive Leaf where
  | a | b | c | d

open Leaf

def siblingDistance : Leaf → Leaf → Nat
  | a,a | b,b | c,c | d,d => 0
  | a,b | b,a | c,d | d,c => 1
  | _,_ => 16

def siblings : Ultra Leaf where
  d := siblingDistance
  diag := by intro x; cases x <;> rfl
  symm := by intro x y; cases x <;> cases y <;> rfl
  strong := by intro x y z; cases x <;> cases y <;> cases z <;> decide

def leafIndex : Leaf → Fin (2^5)
  | a => ⟨0, by decide⟩
  | b => ⟨1, by decide⟩
  | c => ⟨16, by decide⟩
  | d => ⟨17, by decide⟩

theorem siblingScale (x y : Leaf) :
    (rootedTree 2 5 (by decide)).d (leafIndex x) (leafIndex y) = 2 * siblings.d x y := by
  cases x <;> cases y <;> decide

def weights (x y : Nat) : Atoms Leaf := [(a,x), (b,1), (c,y), (d,1)]

def disagree (round : Nat → Nat) (cut : Nat) (x : Leaf) : Bool :=
  let mass := fun μ => round (ballMass siblings cut x μ)
  mass (weights (half-2) half) != mass (weights half (half-2))

def largestMismatch (round : Nat → Nat) : List Nat → Nat
  | [] => 0
  | cut :: cuts =>
    if [a,b,c,d].any (disagree round cut) then cut else largestMismatch round cuts

theorem binary64Distance :
    largestMismatch (fun n => n) [16,8,4,2,1] = 16 ∧
    largestMismatch roundMass [16,8,4,2,1] = 1 := by decide

/-- Guessing the first subtree against these weights loses two units to a
switch. Both guesses tie after rounding and the other player is indifferent. -/
theorem falseEquilibrium :
    let guess := ballMass siblings 16 a (weights (half-2) half)
    let switch := ballMass siblings 16 c (weights (half-2) half)
    guess + 2 = switch ∧ roundMass guess = roundMass switch := by decide

/- The obstruction. With denominator 2h, write (p,p') and (q,q') for
weights on the two actions. Shifting each negative branch of the payoff
by one leaves the best replies and gains unchanged. -/
def gain₁ (h p p' q : Nat) := if q < h then p' else p
def gain₂ (h p q q' : Nat) := if p < h then q else q'

theorem gainsExact {h p p' q q' : Nat} (hp : p+p' = h+h) (hq : q+q' = h+h) :
    (if q < h then p else p') + gain₁ h p p' q = h+h ∧
    (if p < h then q' else q) + gain₂ h p q q' = h+h := by
  unfold gain₁ gain₂
  constructor
  case left =>
    cases Nat.lt_or_ge q h with
    | inl lt => rw [ite_eq_left lt, ite_eq_left lt, hp]
    | inr ge =>
      rw [ite_eq_right (Nat.not_lt_of_ge ge), ite_eq_right (Nat.not_lt_of_ge ge),
          Nat.add_comm p' p, hp]
  case right =>
    cases Nat.lt_or_ge p h with
    | inl lt => rw [ite_eq_left lt, ite_eq_left lt, Nat.add_comm q' q, hq]
    | inr ge =>
      rw [ite_eq_right (Nat.not_lt_of_ge ge), ite_eq_right (Nat.not_lt_of_ge ge), hq]

theorem complement {p b h : Nat} (hp : p+b = h+h) (lt : p < h) : h ≤ b :=
  Nat.le_of_not_lt (fun k => Nat.not_lt_of_ge (Nat.le_of_eq hp.symm) (Nat.add_lt_add lt k))

theorem obstruction {h p p' q q' : Nat} (hp : p+p' = h+h) (hq : q+q' = h+h) :
    h ≤ gain₁ h p p' q ∨ h ≤ gain₂ h p q q' := by
  unfold gain₁ gain₂
  cases Nat.lt_or_ge p h with
  | inl pl =>
    cases Nat.lt_or_ge q h with
    | inl ql => rw [ite_eq_left ql]; exact Or.inl (complement hp pl)
    | inr qg => rw [ite_eq_left pl]; exact Or.inr qg
  | inr pg =>
    cases Nat.lt_or_ge q h with
    | inl ql => rw [ite_eq_right (Nat.not_lt_of_ge pg)]; exact Or.inr (complement hq ql)
    | inr qg => rw [ite_eq_right (Nat.not_lt_of_ge qg)]; exact Or.inl pg

theorem attained (h : Nat) : gain₁ h h h h = h ∧ gain₂ h h h h = h := by
  unfold gain₁ gain₂
  rw [ite_eq_right (Nat.lt_irrefl h)]
  exact ⟨rfl,rfl⟩

theorem noEquilibrium {h p p' q q' : Nat} (pos : 0 < h)
    (hp : p+p' = h+h) (hq : q+q' = h+h) :
    ¬ (gain₁ h p p' q = 0 ∧ gain₂ h p q q' = 0) := by
  intro heq
  have g := obstruction hp hq
  rw [heq.left, heq.right] at g
  exact Or.elim g (Nat.not_le_of_gt pos) (Nat.not_le_of_gt pos)

/- For the two-point space, agreement holds exactly above the point
distance, for every rational radius after rescaling. -/
def pair (a b : Nat) : Atoms Bool := [(false,a), (true,b)]

theorem equilateral (d : Ultra Bool) (hr : 0 < r) {a b c e : Nat}
    (mass : a+b = c+e) (distinct : a ≠ c) :
    (∀ x, ballMass d r x (pair a b) = ballMass d r x (pair c e)) ↔
      d.d false true < r := by
  constructor
  case mp =>
    intro same
    cases Nat.lt_or_ge (d.d false true) r with
    | inl h => exact h
    | inr ge =>
      have h := same false
      unfold ballMass pair at h
      rw [integral, integral, integral, integral, integral, d.diag, ite_eq_left hr,
        ite_eq_right (Nat.not_lt_of_ge ge), Nat.mul_zero, Nat.mul_zero,
        Nat.mul_one, Nat.mul_one] at h
      exact False.elim (distinct h)
  case mpr =>
    intro lt x
    have all : ∀ y, d.d x y < r := by
      intro y
      cases x with
      | false =>
        cases y with
        | false => rw [d.diag]; exact hr
        | true => exact lt
      | true =>
        cases y with
        | false => rw [d.symm]; exact lt
        | true => rw [d.diag]; exact hr
    unfold ballMass pair
    rw [integral, integral, integral, integral, integral, ite_eq_left (all false),
      ite_eq_left (all true), Nat.mul_one, Nat.mul_one, Nat.mul_one, Nat.mul_one]
    exact mass

def two : Ultra Bool where
  d := fun x y => if x = y then 0 else 1
  diag := by intro x; rw [ite_eq_left rfl]
  symm := by intro x y; cases x <;> cases y <;> decide
  strong := by intro x y z; cases x <;> cases y <;> cases z <;> decide

theorem unitSeparation (hr : 0 < r) {a b c e : Nat} (mass : a+b = c+e)
    (distinct : a ≠ c) :
    (∀ x, ballMass two r x (pair a b) = ballMass two r x (pair c e)) ↔ 1 < r :=
  equilateral two hr mass distinct

/- The homogeneous form of finite affinity. On positive-mass rational measures
the functional is the affine value at the normalised measure multiplied by
its total weight. Adding one weighted atom is a binary convex split. -/
structure Affine (F : Atoms X → Nat) : Prop where
  zero : F [] = 0
  split : ∀ x w μ, F ((x,w) :: μ) = w * F [(x,1)] + F μ

theorem expandDirac {F : Atoms X → Nat} (h : Affine F) (μ : Atoms X) :
    F μ = integral (fun x => F [(x,1)]) μ := by
  induction μ with
  | nil => exact h.zero
  | cons x xs ih =>
    cases x with
    | mk x w => rw [h.split, integral, ih]

theorem diracTuple {Y : Type} (F : Atoms X → Atoms Y → Nat)
    (left : ∀ ν, Affine (fun μ => F μ ν)) (right : ∀ μ, Affine (F μ))
    (μ : Atoms X) (ν : Atoms Y) :
    F μ ν = integral (fun x => integral (fun y => F [(x,1)] [(y,1)]) ν) μ := by
  induction μ with
  | nil => exact (left ν).zero
  | cons x xs ih =>
    cases x with
    | mk x w =>
      have h := (left ν).split x w xs
      rw [h, integral, ih, expandDirac (right [(x,1)])]

end Quantisation

#print axioms Quantisation.treeBound
#print axioms Quantisation.maxBounds
#print axioms Quantisation.treeStrong
#print axioms Quantisation.rootedStrong
#print axioms Quantisation.ballEquivalence
#print axioms Quantisation.meet
#print axioms Quantisation.clopen
#print axioms Quantisation.nesting
#print axioms Quantisation.idempotence
#print axioms Quantisation.pushIntegral
#print axioms Quantisation.massConservation
#print axioms Quantisation.contraction
#print axioms Quantisation.liftPure
#print axioms Quantisation.distribute
#print axioms Quantisation.liftMixed
#print axioms Quantisation.binary64Mass
#print axioms Quantisation.binary64Boundary
#print axioms Quantisation.siblingScale
#print axioms Quantisation.binary64Distance
#print axioms Quantisation.falseEquilibrium
#print axioms Quantisation.gainsExact
#print axioms Quantisation.complement
#print axioms Quantisation.obstruction
#print axioms Quantisation.attained
#print axioms Quantisation.noEquilibrium
#print axioms Quantisation.equilateral
#print axioms Quantisation.unitSeparation
#print axioms Quantisation.expandDirac
#print axioms Quantisation.diracTuple
