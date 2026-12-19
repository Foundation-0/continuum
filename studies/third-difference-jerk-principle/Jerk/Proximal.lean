import Jerk.Variation

namespace Jerk

def basis (i : Int) : Signal := fun t => if t = i then 1 else 0

/-- Column i of D₃ is D₃ applied to the coordinate vector. -/
def normal (n : Nat) (weight : Int) (x : Signal) (i : Int) :=
  x i + weight * dot (d3 x) (d3 (basis i)) n

theorem fixedPoint (n : Nat) (weight : Int) (q : Signal) (hq : ∀ t, d3 q t = 0) (i : Int) :
    normal n weight q i = q i := by
  unfold normal
  rw [dotZero _ _ _ (fun j _ => hq _), mulZero, Int.add_zero]

theorem fixedQuadratic (n : Nat) (weight a b c i : Int) :
    normal n weight (fun t => a*t^2+b*t+c) i = a*i^2+b*i+c :=
  fixedPoint n weight _ (quadraticKernel a b c) i

def residual (x y : Signal) : Signal := fun t => x t - y t

def loss (n : Nat) (weight : Int) (y x : Signal) :=
  dot (residual x y) (residual x y) (n+3) + weight * energy n x

def Minimizes (n : Nat) (weight : Int) (y x : Signal) : Prop :=
  ∀ z, loss n weight y x ≤ loss n weight y z

theorem normCongr {x y : Signal} (h : ∀ t, x t = y t) (n : Nat) :
    dot x x n = dot y y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dot, dot, ih, h]

theorem shiftLoss (n : Nat) (weight : Int) (q p x z : Signal)
    (hq : ∀ t, d3 q t = 0) (hz : ∀ t, z t = plus q x t) :
    loss n weight (plus q p) z = loss n weight p x := by
  have hr : ∀ t, residual z (plus q p) t = residual x p t := by
    intro t
    unfold residual
    rw [hz, plus, plus, subAdd, subSelf, zeroAdd]
  have hd : ∀ t, d3 z t = d3 x t := by
    intro t
    rw [show d3 z t = d3 (plus q x) t from dCongr (dCongr (dCongr hz)) t,
        d3Add, hq, zeroAdd]
  unfold loss energy
  rw [normCongr hr, normCongr hd]

/-- Equality of translated minimizer sets, including ties on the integer lattice. -/
theorem translateProx (n : Nat) (weight : Int) (q p x : Signal) (hq : ∀ t, d3 q t = 0) :
    Minimizes n weight (plus q p) (plus q x) ↔ Minimizes n weight p x := by
  have e := shiftLoss n weight q p x (plus q x) hq (fun _ => rfl)
  constructor
  · intro h z
    rw [← e, ← shiftLoss n weight q p z (plus q z) hq (fun _ => rfl)]
    exact h _
  · intro h z
    have hz : ∀ t, z t = plus q (residual z q) t := by
      intro t
      unfold plus residual
      rw [addC, restore]
    rw [e, shiftLoss n weight q p _ z hq hz]
    exact h _

theorem quadraticProx (n : Nat) (weight a b c : Int) (p x : Signal) :
    let q := fun t => a*t^2+b*t+c
    Minimizes n weight (plus q p) (plus q x) ↔ Minimizes n weight p x :=
  translateProx n weight _ p x (quadraticKernel a b c)

def fourLoss (op : Signal → Signal) (rows : Nat) (y x : Signal) :=
  dot (residual x y) (residual x y) 4 + dot (op x) (op x) rows

/-- Lowering the final sample of (0,1,4,9) by one improves both lower-order objectives. -/
theorem lowerOrderBias :
    let q := fun t : Int => t^2
    let z := residual q (basis 3)
    fourLoss d 3 q z < fourLoss d 3 q q ∧ fourLoss d2 2 q z < fourLoss d2 2 q q := by
  decide

end Jerk
