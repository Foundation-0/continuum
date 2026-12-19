import Jerk.Arithmetic

namespace Jerk

abbrev Signal := Int → Int
def plus (x y : Signal) : Signal := fun t => x t + y t
def shift (x : Signal) : Signal := fun t => x (t+1)
def d (x : Signal) : Signal := fun t => x (t+1) - x t
def d2 (x : Signal) := d (d x)
def d3 (x : Signal) := d (d2 x)
def d6 (x : Signal) := d3 (d3 x)

theorem dCongr {x y : Signal} (h : ∀ t, x t = y t) (t : Int) : d x t = d y t := by
  unfold d
  rw [h, h]

theorem dAdd (x y : Signal) (t : Int) : d (plus x y) t = d x t + d y t :=
  subAdd _ _ _ _

theorem d3Add (x y : Signal) (t : Int) : d3 (plus x y) t = d3 x t + d3 y t := by
  have h : ∀ s, d (plus x y) s = plus (d x) (d y) s := dAdd x y
  have h' : ∀ s, d2 (plus x y) s = plus (d2 x) (d2 y) s :=
    fun s => (dCongr h s).trans (dAdd _ _ _)
  exact (dCongr h' t).trans (dAdd _ _ _)

theorem squareStep (t : Int) : d (fun s => s^2) t = 2*t+1 := by
  unfold d
  apply balance
  dsimp only
  rw [sq, sq, distR, dist, oneMul, unitMul, twice]
  conv => lhs; simp only [addA, addC, addL]
  conv => rhs; simp only [addA, addC, addL]

theorem quadraticStep (a b c t : Int) :
    d (fun s => a*s^2+b*s+c) t = (a*2)*t+(a+b) := by
  unfold d
  rw [subAdd, subSelf, Int.add_zero, subAdd, ← mulSub, ← mulSub,
      show (t+1)^2-t^2 = 2*t+1 from squareStep t, cancel, dist, unitMul, unitMul, mulA, addA]

theorem quadraticCurvature (a b c t : Int) :
    d2 (fun s => a*s^2+b*s+c) t = a*2 := by
  change d (fun s => d _ s) t = _
  rw [d, quadraticStep, quadraticStep, subAdd, subSelf, Int.add_zero, ← mulSub, cancel, unitMul]

theorem quadraticKernel (a b c t : Int) :
    d3 (fun s => a*s^2+b*s+c) t = 0 := by
  change d2 _ (t+1) - d2 _ t = _
  rw [quadraticCurvature, quadraticCurvature, subSelf]

theorem squareCurvature (t : Int) : d2 (fun s => s^2) t = 2 := by
  change d _ (t+1) - d _ t = _
  rw [squareStep, squareStep, subAdd, subSelf, Int.add_zero, ← mulSub, cancel, unitMul]

theorem triple (x : Int) : 3*x = x+x+x := by
  change (2+1)*x = _
  rw [distR, twice, oneMul]

theorem cubicStep (t : Int) : d (fun s => s^3) t = 3*t^2+3*t+1 := by
  unfold d
  apply balance
  dsimp only
  rw [cube, cube, sq, triple, triple]
  conv => lhs; simp only [dist, distR, oneMul, unitMul, addA, addC, addL]
  conv => rhs; simp only [addA, addC, addL]

theorem cubicJerk (t : Int) : d3 (fun s => s^3) t = 6 :=
  (dCongr (dCongr cubicStep) t).trans (quadraticCurvature 3 3 1 t)

end Jerk
