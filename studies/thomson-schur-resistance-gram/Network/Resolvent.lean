import Network.Polynomial
namespace Network
open Expr

abbrev Table := Nat → Nat → Expr

def skip (i k : Nat) := if k < i then k else k+1

def minor (A : Table) (i j : Nat) : Table :=
  fun r s => A (skip i r) (skip j s)

def sigma : Nat → (Nat → Expr) → Expr
  | 0, _ => 0
  | n+1, f => sigma n f + f n

def det : Nat → Table → Expr
  | 0, _ => 1
  | n+1, A => sigma (n+1) fun j =>
    let t := A 0 j * det n (minor A 0 j)
    if j%2 = 0 then t else 0-t

def unitEntry (i j : Nat) : Expr := if i = j then 1 else 0

def mm (n : Nat) (A B : Table) : Table :=
  fun i j => sigma n fun r => A i r * B r j

-- Independent upper-triangular variables, with the parameter at index zero.
def sym (i j : Nat) : Expr :=
  if i ≤ j then x (1+j*(j+1)/2+i) else x (1+i*(i+1)/2+j)

def pencil (i j : Nat) : Expr := unitEntry i j + x 0 * sym i j

def traceS (n : Nat) := sigma n fun i => sym i i

def pairs (n : Nat) := sigma n fun i => sigma i fun j =>
  sym i i * sym j j - sym i j * sym j i

def cof (n : Nat) (i j : Nat) : Expr :=
  let t := det (n-1) (minor sym j i)
  if (i+j)%2 = 0 then t else 0-t

def coeff (n m : Nat) (i j : Nat) : Expr :=
  match m with
  | 0 => unitEntry i j
  | 1 => traceS n * unitEntry i j - sym i j
  | 2 => if n = 3 then cof n i j else
      pairs n * unitEntry i j - (sym i j * traceS n - mm n sym sym i j)
  | _ => cof n i j

def series (n : Nat) (i j : Nat) : Expr :=
  let t := x 0
  coeff n 0 i j + t * coeff n 1 i j + t*t * coeff n 2 i j +
    (if n = 4 then t*t*t * coeff n 3 i j else 0)

def resolves (n i j : Nat) (v : Vec) : Prop :=
  eval v (mm n pencil (series n) i j) =
    eval v (det n pencil * unitEntry i j)

set_option maxRecDepth 8192
set_option maxHeartbeats 200000000

def scalar (n m : Nat) : Expr :=
  if m = n then det n sym else
  if m = 1 then traceS n else
  if m = 2 then pairs n else sigma n fun i => cof n i i

def step (n m i j : Nat) (v : Vec) : Prop :=
  eval v (mm n sym (coeff n (m-1)) i j +
    (if m = n then 0 else coeff n m i j)) =
    eval v (scalar n m * unitEntry i j)

def traceStep (n m : Nat) (v : Vec) : Prop :=
  eval v (sigma n fun i => mm n sym (coeff n (m-1)) i i) =
    eval v (k m * scalar n m)

theorem checkEntry (v : Vec) (n i j : Nat)
    (h : expand (mm n pencil (series n) i j - det n pencil * unitEntry i j) = []) :
    resolves n i j v := identity v _ _ h

theorem checkStep (v : Vec) (n m i j : Nat)
    (h : expand (mm n sym (coeff n (m-1)) i j +
      (if m = n then 0 else coeff n m i j) - scalar n m * unitEntry i j) = []) :
    step n m i j v := identity v _ _ h

theorem checkTrace (v : Vec) (n m : Nat)
    (h : expand ((sigma n fun i => mm n sym (coeff n (m-1)) i i) -
      k m * scalar n m) = []) : traceStep n m v := identity v _ _ h

def square3 (P : Nat → Nat → Prop) : Prop :=
  (P 0 0 ∧ P 0 1 ∧ P 0 2) ∧ (P 1 0 ∧ P 1 1 ∧ P 1 2) ∧ (P 2 0 ∧ P 2 1 ∧ P 2 2)

def square4 (P : Nat → Nat → Prop) : Prop :=
  (P 0 0 ∧ P 0 1 ∧ P 0 2 ∧ P 0 3) ∧ (P 1 0 ∧ P 1 1 ∧ P 1 2 ∧ P 1 3) ∧
  (P 2 0 ∧ P 2 1 ∧ P 2 2 ∧ P 2 3) ∧ (P 3 0 ∧ P 3 1 ∧ P 3 2 ∧ P 3 3)

theorem leverrier3_1 (v : Vec) :
    traceStep 3 1 v ∧
    square3 (fun i j => step 3 1 i j v) := by
  refine ⟨checkTrace v 3 1 rfl, ?_⟩
  exact ⟨⟨checkStep v 3 1 0 0 rfl, checkStep v 3 1 0 1 rfl, checkStep v 3 1 0 2 rfl⟩,
    ⟨checkStep v 3 1 1 0 rfl, checkStep v 3 1 1 1 rfl, checkStep v 3 1 1 2 rfl⟩,
    ⟨checkStep v 3 1 2 0 rfl, checkStep v 3 1 2 1 rfl, checkStep v 3 1 2 2 rfl⟩⟩

theorem leverrier3_2 (v : Vec) :
    traceStep 3 2 v ∧
    square3 (fun i j => step 3 2 i j v) := by
  refine ⟨checkTrace v 3 2 rfl, ?_⟩
  exact ⟨⟨checkStep v 3 2 0 0 rfl, checkStep v 3 2 0 1 rfl, checkStep v 3 2 0 2 rfl⟩,
    ⟨checkStep v 3 2 1 0 rfl, checkStep v 3 2 1 1 rfl, checkStep v 3 2 1 2 rfl⟩,
    ⟨checkStep v 3 2 2 0 rfl, checkStep v 3 2 2 1 rfl, checkStep v 3 2 2 2 rfl⟩⟩

theorem leverrier3_3 (v : Vec) :
    traceStep 3 3 v ∧
    square3 (fun i j => step 3 3 i j v) := by
  refine ⟨checkTrace v 3 3 rfl, ?_⟩
  exact ⟨⟨checkStep v 3 3 0 0 rfl, checkStep v 3 3 0 1 rfl, checkStep v 3 3 0 2 rfl⟩,
    ⟨checkStep v 3 3 1 0 rfl, checkStep v 3 3 1 1 rfl, checkStep v 3 3 1 2 rfl⟩,
    ⟨checkStep v 3 3 2 0 rfl, checkStep v 3 3 2 1 rfl, checkStep v 3 3 2 2 rfl⟩⟩

theorem resolvent3 (v : Vec) :
    square3 (fun i j => resolves 3 i j v) := by
  exact ⟨⟨checkEntry v 3 0 0 rfl, checkEntry v 3 0 1 rfl, checkEntry v 3 0 2 rfl⟩,
    ⟨checkEntry v 3 1 0 rfl, checkEntry v 3 1 1 rfl, checkEntry v 3 1 2 rfl⟩,
    ⟨checkEntry v 3 2 0 rfl, checkEntry v 3 2 1 rfl, checkEntry v 3 2 2 rfl⟩⟩

theorem leverrier4_1 (v : Vec) :
    traceStep 4 1 v ∧
    square4 (fun i j => step 4 1 i j v) := by
  refine ⟨checkTrace v 4 1 rfl, ?_⟩
  exact ⟨⟨checkStep v 4 1 0 0 rfl, checkStep v 4 1 0 1 rfl, checkStep v 4 1 0 2 rfl, checkStep v 4 1 0 3 rfl⟩,
    ⟨checkStep v 4 1 1 0 rfl, checkStep v 4 1 1 1 rfl, checkStep v 4 1 1 2 rfl, checkStep v 4 1 1 3 rfl⟩,
    ⟨checkStep v 4 1 2 0 rfl, checkStep v 4 1 2 1 rfl, checkStep v 4 1 2 2 rfl, checkStep v 4 1 2 3 rfl⟩,
    ⟨checkStep v 4 1 3 0 rfl, checkStep v 4 1 3 1 rfl, checkStep v 4 1 3 2 rfl, checkStep v 4 1 3 3 rfl⟩⟩

theorem leverrier4_2 (v : Vec) :
    traceStep 4 2 v ∧
    square4 (fun i j => step 4 2 i j v) := by
  refine ⟨checkTrace v 4 2 rfl, ?_⟩
  exact ⟨⟨checkStep v 4 2 0 0 rfl, checkStep v 4 2 0 1 rfl, checkStep v 4 2 0 2 rfl, checkStep v 4 2 0 3 rfl⟩,
    ⟨checkStep v 4 2 1 0 rfl, checkStep v 4 2 1 1 rfl, checkStep v 4 2 1 2 rfl, checkStep v 4 2 1 3 rfl⟩,
    ⟨checkStep v 4 2 2 0 rfl, checkStep v 4 2 2 1 rfl, checkStep v 4 2 2 2 rfl, checkStep v 4 2 2 3 rfl⟩,
    ⟨checkStep v 4 2 3 0 rfl, checkStep v 4 2 3 1 rfl, checkStep v 4 2 3 2 rfl, checkStep v 4 2 3 3 rfl⟩⟩

theorem leverrier4_3 (v : Vec) :
    traceStep 4 3 v ∧
    square4 (fun i j => step 4 3 i j v) := by
  refine ⟨checkTrace v 4 3 rfl, ?_⟩
  exact ⟨⟨checkStep v 4 3 0 0 rfl, checkStep v 4 3 0 1 rfl, checkStep v 4 3 0 2 rfl, checkStep v 4 3 0 3 rfl⟩,
    ⟨checkStep v 4 3 1 0 rfl, checkStep v 4 3 1 1 rfl, checkStep v 4 3 1 2 rfl, checkStep v 4 3 1 3 rfl⟩,
    ⟨checkStep v 4 3 2 0 rfl, checkStep v 4 3 2 1 rfl, checkStep v 4 3 2 2 rfl, checkStep v 4 3 2 3 rfl⟩,
    ⟨checkStep v 4 3 3 0 rfl, checkStep v 4 3 3 1 rfl, checkStep v 4 3 3 2 rfl, checkStep v 4 3 3 3 rfl⟩⟩

theorem leverrier4_4 (v : Vec) :
    traceStep 4 4 v ∧
    square4 (fun i j => step 4 4 i j v) := by
  refine ⟨checkTrace v 4 4 rfl, ?_⟩
  exact ⟨⟨checkStep v 4 4 0 0 rfl, checkStep v 4 4 0 1 rfl, checkStep v 4 4 0 2 rfl, checkStep v 4 4 0 3 rfl⟩,
    ⟨checkStep v 4 4 1 0 rfl, checkStep v 4 4 1 1 rfl, checkStep v 4 4 1 2 rfl, checkStep v 4 4 1 3 rfl⟩,
    ⟨checkStep v 4 4 2 0 rfl, checkStep v 4 4 2 1 rfl, checkStep v 4 4 2 2 rfl, checkStep v 4 4 2 3 rfl⟩,
    ⟨checkStep v 4 4 3 0 rfl, checkStep v 4 4 3 1 rfl, checkStep v 4 4 3 2 rfl, checkStep v 4 4 3 3 rfl⟩⟩

theorem resolvent4 (v : Vec) :
    square4 (fun i j => resolves 4 i j v) := by
  exact ⟨⟨checkEntry v 4 0 0 rfl, checkEntry v 4 0 1 rfl, checkEntry v 4 0 2 rfl, checkEntry v 4 0 3 rfl⟩,
    ⟨checkEntry v 4 1 0 rfl, checkEntry v 4 1 1 rfl, checkEntry v 4 1 2 rfl, checkEntry v 4 1 3 rfl⟩,
    ⟨checkEntry v 4 2 0 rfl, checkEntry v 4 2 1 rfl, checkEntry v 4 2 2 rfl, checkEntry v 4 2 3 rfl⟩,
    ⟨checkEntry v 4 3 0 rfl, checkEntry v 4 3 1 rfl, checkEntry v 4 3 2 rfl, checkEntry v 4 3 3 rfl⟩⟩

end Network
