import QuasicrystalInvariants.Arithmetic

namespace Quasicrystal

def crNum (x y z w : Int) := (x-z)*(y-w)
def crDen (x y z w : Int) := (x-w)*(y-z)
def crEq (a b c d : Int) := a*d = b*c

theorem common_factor (k a b : Int) : crEq (k*a) (k*b) a b := by
  unfold crEq
  rw [imul_assoc, imul_assoc, imul_comm a b]

theorem cross_ratio_translation_invariant (x y z w b : Int) :
    crNum (x+b) (y+b) (z+b) (w+b) = crNum x y z w ∧
    crDen (x+b) (y+b) (z+b) (w+b) = crDen x y z w := by
  unfold crNum crDen
  rw [idiff_add, idiff_add, idiff_add, idiff_add]
  exact ⟨rfl,rfl⟩

theorem cross_ratio_scale_invariant (x y z w c : Int) (_hc : c ≠ 0) :
    crNum (c*x) (c*y) (c*z) (c*w) = c^2 * crNum x y z w ∧
    crDen (c*x) (c*y) (c*z) (c*w) = c^2 * crDen x y z w ∧
    crEq (crNum (c*x) (c*y) (c*z) (c*w)) (crDen (c*x) (c*y) (c*z) (c*w))
      (crNum x y z w) (crDen x y z w) := by
  unfold crNum crDen
  rw [← imul_sub, ← imul_sub, ← imul_sub, ← imul_sub, isquare,
    imul_four_swap c (x-z), imul_four_swap c (x-w)]
  exact ⟨rfl,rfl,common_factor ..⟩

-- Each bracket clears both point denominators. In either product of
-- brackets each of the four denominators occurs exactly once.
def bracket (a b c d x y : Int) :=
  (a*x+b)*(c*y+d) - (a*y+b)*(c*x+d)

theorem bracket_det (a b c d x y : Int) :
    bracket a b c d x y = (a*d-b*c)*(x-y) := by
  unfold bracket
  have expand (u v : Int) : (a*u+b)*(c*v+d) =
      (a*c*(u*v)+b*d) + (a*d*u+b*c*v) := by
    rw [iadd_mul, imul_add, imul_add, imul_four_swap, imul_assoc a u d,
      imul_comm u d, ← imul_assoc a d u, ← imul_assoc b c v,
      iadd_comm (b*c*v) (b*d), iadd_four_swap]
  rw [expand, expand, imul_comm y x, iadd_comm (a*c*(x*y)+b*d),
    iadd_comm (a*c*(x*y)+b*d), idiff_add, isub_eq, ineg_add, iadd_four_swap,
    ← isub_eq, ← isub_eq, ← imul_sub, ← imul_sub, isub_mul, isub_eq x y,
    isub_eq y x, imul_add (b*c), imul_neg, isub_eq, imul_add (b*c), imul_neg,
    ineg_add, ineg_neg, iadd_comm (b*c*y)]

def mobNum (a b c d x y z w : Int) := bracket a b c d x z * bracket a b c d y w
def mobDen (a b c d x y z w : Int) := bracket a b c d x w * bracket a b c d y z

theorem cross_ratio_mobius_invariant (a b c d x y z w : Int) (_h : a*d-b*c ≠ 0) :
    mobNum a b c d x y z w = (a*d-b*c)^2 * crNum x y z w ∧
    mobDen a b c d x y z w = (a*d-b*c)^2 * crDen x y z w ∧
    crEq (mobNum a b c d x y z w) (mobDen a b c d x y z w)
      (crNum x y z w) (crDen x y z w) := by
  unfold mobNum mobDen crNum crDen
  rw [bracket_det, bracket_det, bracket_det, bracket_det, isquare,
    imul_four_swap _ (x-z), imul_four_swap _ (x-w)]
  exact ⟨rfl,rfl,common_factor ..⟩

theorem cross_ratio_inversion_invariant (x y z w : Int) :
    crEq (mobNum 0 1 1 0 x y z w) (mobDen 0 1 1 0 x y z w)
      (crNum x y z w) (crDen x y z w) :=
  (cross_ratio_mobius_invariant 0 1 1 0 x y z w (by decide)).2.2

theorem weber_ratio_scale_invariant (c x y : Int) : crEq (c*y-c*x) (c*x) (y-x) x := by
  rw [← imul_sub]
  exact common_factor ..

theorem ipow_product (a b : Int) (p : Nat) : (a*b)^p = a^p*b^p := by
  induction p with
  | zero => rw [ipow_zero, ipow_zero, ipow_zero]; rfl
  | succ n ih => rw [ipow_succ, ih, imul_four_swap, ipow_succ, ipow_succ]

theorem stevens_power_ratio_scale_invariant (c x y : Int) (p : Nat) :
    (c*x)^p*y^p = (c*y)^p*x^p := by
  rw [ipow_product, ipow_product]
  exact common_factor ..

theorem linear_difference_not_scale_invariant :
    (3: Int)*2-3*1 ≠ 2-1 := by decide

-- 1/2 - 1/1 versus 2 - 1, cleared by the product 2*1.
theorem linear_difference_not_mobius_invariant :
    bracket 0 1 1 0 2 1 ≠ (2-1)*(2*1) := by decide

end Quasicrystal
