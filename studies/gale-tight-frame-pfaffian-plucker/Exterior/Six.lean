import Init
namespace Exterior

-- Expand along the first remaining row. Each choice removes one column.
def alternating (f : Nat → List Nat → Int) : List Nat → Int
  | [] => 0
  | j :: js => f j js - alternating (fun k ks => f k (j :: ks)) js

def determinant (A : Nat → Nat → Int) : List Nat → List Nat → Int
  | [], _ => 1
  | i :: is, js => alternating (fun j rest => A i j * determinant A is rest) js

def matching (A : Nat → Nat → Int) : Nat → List Nat → Int
  | 0, _ => 1
  | _+1, [] => 0
  | n+1, i :: is => alternating (fun j rest => A i j * matching A n rest) is

def six (i j : Nat) : Int :=
  if i < j then Int.ofNat (i+j+1) else if j < i then -Int.ofNat (i+j+1) else 0

theorem pfaffian_sq_eq_det_6x6 :
    let ids := [0,1,2,3,4,5]
    let p := matching six 3 ids
    p ≠ 0 ∧ determinant six ids ids = p*p := by
  decide +kernel
end Exterior
