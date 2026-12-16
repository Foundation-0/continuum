import Exterior.Minors
namespace Exterior

-- A four-dimensional example with non-unit Hodge multiplier.
def gx := vars [1,2,-1,3,1,0]
def gy := vars [2,-1,3,1,0,1]
def columns : Mat
  | 4, i => -2 * gx i
  | 5, i => -2 * gy i
  | j, i => if j == i then 2 else 0

def kernelRow (i : Nat) :=
  decide (dot 6 (matT columns i) gx = 0) && decide (dot 6 (matT columns i) gy = 0)

theorem gale_four :
    [0,1,2,3].all kernelRow = true ∧
    det4 (columns 2) (columns 3) (columns 4) (columns 5) = 16 * wedge gx gy 0 1 ∧
    det4 (columns 1) (columns 3) (columns 4) (columns 5) = -16 * wedge gx gy 0 2 ∧
    det4 (columns 1) (columns 2) (columns 4) (columns 5) = 16 * wedge gx gy 0 3 ∧
    det4 (columns 1) (columns 2) (columns 3) (columns 5) = -16 * wedge gx gy 0 4 ∧
    det4 (columns 1) (columns 2) (columns 3) (columns 4) = 16 * wedge gx gy 0 5 ∧
    det4 (columns 0) (columns 3) (columns 4) (columns 5) = 16 * wedge gx gy 1 2 ∧
    det4 (columns 0) (columns 2) (columns 4) (columns 5) = -16 * wedge gx gy 1 3 ∧
    det4 (columns 0) (columns 2) (columns 3) (columns 5) = 16 * wedge gx gy 1 4 ∧
    det4 (columns 0) (columns 2) (columns 3) (columns 4) = -16 * wedge gx gy 1 5 ∧
    det4 (columns 0) (columns 1) (columns 4) (columns 5) = 16 * wedge gx gy 2 3 ∧
    det4 (columns 0) (columns 1) (columns 3) (columns 5) = -16 * wedge gx gy 2 4 ∧
    det4 (columns 0) (columns 1) (columns 3) (columns 4) = 16 * wedge gx gy 2 5 ∧
    det4 (columns 0) (columns 1) (columns 2) (columns 5) = 16 * wedge gx gy 3 4 ∧
    det4 (columns 0) (columns 1) (columns 2) (columns 4) = -16 * wedge gx gy 3 5 ∧
    det4 (columns 0) (columns 1) (columns 2) (columns 3) = 16 * wedge gx gy 4 5 := by
  decide +kernel

theorem nondecomposable (a b : Vec) :
    let p := wedge a b
    p 0 1 = 1 → p 0 2 = 0 → p 0 3 = 0 → p 1 2 = 0 →
    p 1 3 = 0 → p 2 3 = 1 → False := by
  intro p h₁ h₂ h₃ h₄ h₅ h₆
  have z : pf p = 0 := grassmann_plucker_3term_gr24 a b
  unfold pf at z
  rw [h₁, h₂, h₃, h₄, h₅, h₆] at z
  exact obstruction z
end Exterior
