import Jerk.Arithmetic

namespace Jerk

/- For c = p/r the lags are r^j T_j(c), with T₀ = 1 and T₁ = c.
   Differencing both arguments of a stationary covariance replaces lag j by
   2R(j) - (R(j-1) + R(j+1)). At zero use R(-1) = R(1). -/
def t2 (p r : Int) := 2*p*p - r*r
def t3 (p r : Int) := 2*p*t2 p r - r*r*p

def center (a b : Int) := 2*a - 2*b
def side (a b c : Int) := 2*b - (c+a)

def gain1 (p r : Int) := center r p
def gain2 (p r : Int) :=
  center (center (r*r) (p*r)) (side (r*r) (p*r) (t2 p r))
def gain3 (p r : Int) :=
  let a := r*r*r
  let b := p*r*r
  let c := t2 p r*r
  let u := center a b
  let v := side a b c
  let w := side b c (t3 p r)
  center (center u v) (side u v w)

theorem centerScale (a b k : Int) : center (a*k) (b*k) = center a b*k := by
  unfold center
  rw [subMul, mulA, mulA]

theorem sideScale (a b c k : Int) : side (a*k) (b*k) (c*k) = side a b c*k := by
  unfold side
  rw [subMul, distR, mulA]

theorem firstLag (p r : Int) : side (r*r) (p*r) (t2 p r) = center r p*p := by
  unfold side t2 center
  rw [restore, subMul, mulC p r, mulA, mulA]

theorem secondLag (p r : Int) : side (p*r*r) (t2 p r*r) (t3 p r) = center r p*t2 p r := by
  unfold side t3 center
  rw [mulA p r r, mulC p (r*r), restore, subMul, mulC (t2 p r) r, mulA, mulA]

theorem responseOne (p r : Int) : gain1 p r = 2*r-2*p := rfl

theorem responseTwo (p r : Int) : gain2 p r = (2*r-2*p)^2 := by
  unfold gain2
  rw [centerScale, firstLag, mulC (center r p) r, mulC (center r p) p, centerScale, sq]
  rfl

theorem responseThree (p r : Int) : gain3 p r = (2*r-2*p)^3 := by
  unfold gain3
  dsimp only
  rw [centerScale, centerScale, sideScale, firstLag, secondLag,
      mulA (center r p) r r, mulA (center r p) p r,
      mulC (center r p) (r*r), mulC (center r p) (p*r), mulC (center r p) (t2 p r),
      centerScale (r*r), sideScale, centerScale]
  change gain2 p r * center r p = _
  rw [responseTwo, sq, cube]
  rfl

theorem nyquist : gain1 (-1) 1 = 4 ∧ gain2 (-1) 1 = 16 ∧ gain3 (-1) 1 = 64 :=
  ⟨rfl,rfl,rfl⟩

theorem lowFrequency :
    8*gain1 15 16 = 16 ∧ 64*gain2 15 16 = 16^2 ∧ 512*gain3 15 16 = 16^3 :=
  ⟨rfl,rfl,rfl⟩

theorem selectivity :
    gain1 (-1) 1 * 16 = 32 * gain1 15 16 ∧
    gain2 (-1) 1 * 16^2 = 1024 * gain2 15 16 ∧
    gain3 (-1) 1 * 16^3 = 32768 * gain3 15 16 :=
  ⟨rfl,rfl,rfl⟩

end Jerk
