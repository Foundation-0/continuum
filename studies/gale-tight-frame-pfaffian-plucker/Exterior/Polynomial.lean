import Exterior.Integer
namespace Exterior

-- Sparse expansion. A monomial is a sorted list of variable indices.
abbrev Mon := List Nat
abbrev Poly := List (Mon × Int)

def insertVar (i : Nat) : Mon → Mon
  | [] => [i]
  | j :: js => if i ≤ j then i :: j :: js else j :: insertVar i js

def product : Mon → Mon → Mon
  | [], b => b
  | i :: a, b => insertVar i (product a b)

def mon (v : Vec) : Mon → Int
  | [] => 1
  | i :: a => v i * mon v a

theorem insertVar_ok (v : Vec) (i : Nat) (m : Mon) :
    mon v (insertVar i m) = v i * mon v m := by
  induction m with
  | nil => rfl
  | cons j js ih =>
    rw [insertVar]
    split
    · rfl
    · rw [mon, ih, mon, ← imul_assoc, imul_comm (v j), imul_assoc]

theorem product_ok (v : Vec) (a b : Mon) :
    mon v (product a b) = mon v a * mon v b := by
  induction a with
  | nil => exact (ione_mul _).symm
  | cons i a ih => rw [product, insertVar_ok, ih, mon, imul_assoc]

def collect (a : Mon) (c : Int) : Poly → Poly
  | [] => if c = 0 then [] else [(a,c)]
  | (b,d) :: p =>
    if a = b then
      if c+d = 0 then p else (b,c+d) :: p
    else (b,d) :: collect a c p

def val (v : Vec) : Poly → Int
  | [] => 0
  | (a,c) :: p => c * mon v a + val v p

theorem collect_ok (v : Vec) (a : Mon) (c : Int) (p : Poly) :
    val v (collect a c p) = c * mon v a + val v p := by
  induction p with
  | nil =>
    rw [collect]
    split
    · rename_i h
      rw [h, izero_mul, izero_add]
    · rfl
  | cons t p ih =>
    obtain ⟨b,d⟩ := t
    rw [collect, val]
    split
    · rename_i h
      rw [h, ← iadd_assoc, ← iadd_mul]
      split
      · rename_i hz
        rw [hz, izero_mul, izero_add]
      · rfl
    · rw [val, ih, ← iadd_assoc, iadd_comm (d * _), iadd_assoc]

def accumulate (a : Mon) (c : Int) : Poly → Poly → Poly
  | [], q => q
  | (b,d) :: p, q => collect (product a b) (c*d) (accumulate a c p q)

theorem accumulate_ok (v : Vec) (a : Mon) (c : Int) (p q : Poly) :
    val v (accumulate a c p q) = (c * mon v a) * val v p + val v q := by
  induction p with
  | nil => rw [val, imul_zero, izero_add]; rfl
  | cons t p ih =>
    obtain ⟨b,d⟩ := t
    rw [accumulate, collect_ok, product_ok, ih, val,
        imul_add, iadd_assoc, imul_four_swap c d]

def times : Poly → Poly → Poly
  | [], _ => []
  | (a,c) :: p, q => accumulate a c q (times p q)

theorem times_ok (v : Vec) (p q : Poly) :
    val v (times p q) = val v p * val v q := by
  induction p with
  | nil => rw [val, izero_mul]; rfl
  | cons t p ih =>
    obtain ⟨a,c⟩ := t
    rw [times, accumulate_ok, ih, val, iadd_mul]

inductive Expr where
  | x (i : Nat)
  | k (c : Int)
  | plus (a b : Expr)
  | mul (a b : Expr)
  | sub (a b : Expr)

instance : Add Expr := ⟨Expr.plus⟩
instance : Sub Expr := ⟨Expr.sub⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance (n : Nat) : OfNat Expr n := ⟨.k n⟩

def expand : Expr → Poly
  | .x i => [([i],1)]
  | .k c => collect [] c []
  | .plus a b => accumulate [] 1 (expand a) (expand b)
  | .mul a b => times (expand a) (expand b)
  | .sub a b => accumulate [] (-1) (expand b) (expand a)

def eval (v : Vec) : Expr → Int
  | .x i => v i
  | .k c => c
  | .plus a b => eval v a + eval v b
  | .mul a b => eval v a * eval v b
  | .sub a b => eval v a - eval v b

theorem expand_ok (v : Vec) (a : Expr) : val v (expand a) = eval v a := by
  induction a with
  | x i => rw [expand, val, mon, mon, imul_one, ione_mul, val, iadd_zero]; rfl
  | k c => rw [expand, collect_ok, mon, imul_one, val, iadd_zero]; rfl
  | plus a b ha hb => rw [expand, accumulate_ok, mon, imul_one, ione_mul, ha, hb]; rfl
  | mul a b ha hb => rw [expand, times_ok, ha, hb]; rfl
  | sub a b ha hb =>
    rw [expand, accumulate_ok, mon, imul_one, ha, hb, ineg_mul, ione_mul, iadd_comm]
    rfl

theorem identity (v : Vec) (a b : Expr) (h : expand (a-b) = []) :
    eval v a = eval v b := by
  apply isub_eq_zero_iff.mp
  change eval v (a-b) = 0
  rw [← expand_ok, h]
  rfl
end Exterior
