import Jerk.Difference

namespace Jerk

/-- Sum over rows 0 through n-1. -/
def dot (x y : Signal) : Nat → Int
  | 0 => 0
  | n+1 => dot x y n + x (.ofNat n) * y (.ofNat n)

def energy (n : Nat) (x : Signal) := dot (d3 x) (d3 x) n

theorem dotZero (x y : Signal) (n : Nat)
    (h : ∀ i : Nat, i < n → x (.ofNat i) = 0) : dot x y n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n),
        zeroMul, Int.add_zero]

theorem dotNonneg (x : Signal) (n : Nat) : Int.NonNeg (dot x x n) := by
  induction n with
  | zero => exact .mk 0
  | succ n ih => exact nonnegSum ih (nonnegSq _)

theorem telescope (a b c u v w z : Int) (h : a+b+c = u*v) :
    a+z*(w-v)+(b+(z-u)*v)+c = z*w := by
  rw [mulSub, subMul]
  have step : (z*w-z*v)+(z*v-u*v)+u*v = z*w := by
    rw [addA, restore, restore]
  apply Eq.trans _ step
  rw [← h]
  conv => lhs; simp only [addA, addC, addL]
  conv => rhs; simp only [addA, addC, addL]

theorem summationByParts (f g : Signal) (n : Nat) :
    dot f (d g) (n+1) + dot (d f) (shift g) n + f 0*g 0 =
      f (.ofNat n)*g (.ofNat (n+1)) := by
  induction n with
  | zero =>
    change 0+f 0*(g 1-g 0)+0+f 0*g 0 = _
    rw [zeroAdd, Int.add_zero, mulSub, restore]
    rfl
  | succ n ih =>
    exact telescope _ _ _ _ _ (g (.ofNat (n+2))) (f (.ofNat (n+1))) ih

theorem byPartsZero (f g : Signal) (n : Nat) (l : g 0 = 0) (r : g (.ofNat (n+1)) = 0) :
    dot f (d g) (n+1) = 0 - dot (d f) (shift g) n := by
  have h := summationByParts f g n
  rw [l, r, mulZero, mulZero, Int.add_zero] at h
  rw [← h, addC, cancel]

def Boundary (n : Nat) (h : Signal) : Prop :=
  h 0 = 0 ∧ h 1 = 0 ∧ h 2 = 0 ∧
  h (.ofNat (n+3)) = 0 ∧ h (.ofNat (n+4)) = 0 ∧ h (.ofNat (n+5)) = 0

theorem secondZero (a b c : Int) (ha : a = 0) (hb : b = 0) (hc : c = 0) :
    (c-b)-(b-a) = 0 := by rw [ha, hb, hc]; rfl

/-- n free nodes, n+3 difference rows, n+6 samples. -/
theorem interiorAdjoint (x h : Signal) (n : Nat) (bh : Boundary n h) :
    dot (d3 x) (d3 h) (n+3) = 0 - dot (d6 x) (shift (shift (shift h))) n := by
  obtain ⟨a,b,c,u,v,w⟩ := bh
  have e1 := byPartsZero (d3 x) (d2 h) (n+2) (secondZero _ _ _ a b c) (secondZero _ _ _ u v w)
  have e2 := byPartsZero (d (d3 x)) (shift (d h)) (n+1)
    (show h 2 - h 1 = 0 by rw [c,b]; rfl)
    (show h (.ofNat (n+4)) - h (.ofNat (n+3)) = 0 by rw [v,u]; rfl)
  have e3 := byPartsZero (d2 (d3 x)) (shift (shift h)) n c u
  apply e1.trans
  apply congrArg (0 - ·)
  apply e2.trans
  change 0 - dot (d2 (d3 x)) (d (shift (shift h))) (n+1) = _
  rw [e3]
  apply balance
  rw [addC]
  exact (restore _ _).symm

theorem expandEnergy (x h : Signal) (n : Nat) :
    energy n (plus x h) = energy n x + energy n h + 2*dot (d3 x) (d3 h) n := by
  unfold energy
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot, ih, d3Add, dot, dot, dot, twice, twice]
    conv => lhs; simp only [dist, distR, mulC, addA, addC, addL]
    conv => rhs; simp only [addA, addC, addL, mulC]

theorem minimumJerk (x h : Signal) (n : Nat) (bh : Boundary n h)
    (stationary : ∀ i : Nat, i < n → d6 x (.ofNat i) = 0) :
    energy (n+3) (plus x h) = energy (n+3) x + energy (n+3) h ∧
    energy (n+3) x ≤ energy (n+3) (plus x h) := by
  have e := expandEnergy x h (n+3)
  rw [interiorAdjoint x h n bh, dotZero _ _ _ stationary, subSelf, mulZero, Int.add_zero] at e
  exact ⟨e, increase e (dotNonneg _ _)⟩

end Jerk
