import Jerk.Variation

namespace Jerk

/-- Common denominator 5040 for the interpolating quintic. -/
def quintic (t : Int) : Int :=
  5040 + t * (-1378 + t * (8945 + t * (-2840 + t * (325 - 12*t))))

theorem endpoints :
    quintic 0 = 5040*1 ∧ quintic 1 = 5040*2 ∧ quintic 2 = 5040*4 ∧
    quintic 8 = 5040*10 ∧ quintic 9 = 5040*14 ∧ quintic 10 = 5040*19 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem quinticStationary (i : Nat) (hi : i < 5) : d6 quintic (.ofNat i) = 0 := by
  revert hi
  iterate 5
    cases i
    · intro _; rfl
    rename_i i
    intro h
    have hi := Nat.lt_of_succ_lt_succ h
    clear h
    revert hi
  intro h
  exact False.elim (Nat.not_lt_zero _ h)

theorem quinticEnergy : 42 * energy 8 quintic = 169 * 5040^2 := rfl

theorem quinticMinimum (h : Signal) (bh : Boundary 5 h) :
    energy 8 (plus quintic h) = energy 8 quintic + energy 8 h ∧
    energy 8 quintic ≤ energy 8 (plus quintic h) :=
  minimumJerk _ _ 5 bh quinticStationary

structure Quartic where
  a₀ : Int
  a₁ : Int
  a₂ : Int
  a₃ : Int
  a₄ : Int

/-- Coefficients in ascending order, scaled by r, with s/r = ηλ and g/r = γ₃. -/
def quartic (s g r : Int) : Quartic := ⟨0-g, 3*g, 0-3*g, s-r+g, r⟩

def juryOuter (p : Quartic) : Prop := Int.ofNat p.a₀.natAbs < p.a₄

def atMinusOne (p : Quartic) := p.a₄ - (p.a₃ + p.a₁ - (p.a₂ + p.a₀))

theorem juryEndpoint (s g r : Int) :
    atMinusOne (quartic s g r) + (s + 8*g) = 2*r := by
  have neg : (0-3*g)+(0-g) = 0-(3*g+g) := by
    rw [← subAdd]
    rfl
  have shiftSum : s-r+g+3*g-(0-(3*g+g)) + r = s+8*g := by
    have h (x y : Int) : x-(0-y) = x+y := by
      apply balance
      rw [addA, addC y, restore, Int.add_zero]
    rw [h, show (8 : Int) = 1+3+(3+1) from rfl, distR, distR, distR, oneMul]
    rw [addC _ r, ← addA r, ← addA r, ← addA r, addC r, restore, addA, addA, addA]
  unfold atMinusOne quartic
  dsimp only
  rw [neg, ← shiftSum, ← addA, restore, twice]

theorem juryFailure :
    quartic 39 60 20 = ⟨-60,180,-180,79,20⟩ ∧ ¬ juryOuter (quartic 39 60 20) := by
  constructor
  · rfl
  · unfold juryOuter
    decide

end Jerk
