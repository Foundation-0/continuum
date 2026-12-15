/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

@[expose] public section

/-!
# Exact ℤ[i]/ℚ(i) Kähler–Schur–Plücker, Singular Schur Associator, Scaled LDL*/DD & PT-Krein Invariants

Pure Lean 4 (`Init` only; zero external dependencies; zero custom data types).
Gaussian integers `ℤ[i]` are `Int × Int`; Gaussian rationals `ℚ(i)` are `(Int × Int) × Int`
with positive denominators and cross-multiplied equality `qiEq`.
-/

namespace KahlerSchurPTKrein

/-- Gaussian integer `(a, b)` representing `a + b·i ∈ ℤ[i]`. -/
abbrev ZI := Int × Int
def ziAdd (x y : ZI) : ZI := (x.1 + y.1, x.2 + y.2)
def ziSub (x y : ZI) : ZI := (x.1 - y.1, x.2 - y.2)
def ziMul (x y : ZI) : ZI := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def ziConj (x : ZI) : ZI := (x.1, -x.2)
def ziScale (k : Int) (x : ZI) : ZI := (k * x.1, k * x.2)
def ziNormSq (x : ZI) : Int := x.1 * x.1 + x.2 * x.2
def ziL1 (x : ZI) : Int := Int.ofNat (Int.natAbs x.1) + Int.ofNat (Int.natAbs x.2)

/-- Gaussian rational `(z, d)` representing `z / d ∈ ℚ(i)` (valid when `0 < d`). -/
abbrev QI := ZI × Int
def qiAdd (x y : QI) : QI := (ziAdd (ziScale y.2 x.1) (ziScale x.2 y.1), x.2 * y.2)
def qiSub (x y : QI) : QI := (ziSub (ziScale y.2 x.1) (ziScale x.2 y.1), x.2 * y.2)
def qiMul (x y : QI) : QI := (ziMul x.1 y.1, x.2 * y.2)
def qiEq (x y : QI) : Prop := y.2 * x.1.1 = x.2 * y.1.1 ∧ y.2 * x.1.2 = x.2 * y.1.2

/-- Ring operations tuple `(zero, one, add, sub, mul)`. -/
abbrev Ops (α : Type) := α × α × (α → α → α) × (α → α → α) × (α → α → α)
def ziOps : Ops ZI := ((0, 0), (1, 0), ziAdd, ziSub, ziMul)
def qiOps : Ops QI := (((0, 0), 1), ((1, 0), 1), qiAdd, qiSub, qiMul)

def finSum {α : Type} (z : α) (add : α → α → α) : (n : Nat) → (Fin n → α) → α
  | 0, _ => z
  | n + 1, f => add (finSum z add n fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (f ⟨n, Nat.lt_succ_self n⟩)

abbrev Mat (α : Type) (m n : Nat) := Fin m → Fin n → α
abbrev ZMat (m n : Nat) := Mat ZI m n
abbrev ZVec (n : Nat) := Fin n → ZI
abbrev QMat (m n : Nat) := Mat QI m n
abbrev Block2 (α : Type) (c d : Nat) := (Mat α c c × Mat α c d) × (Mat α d c × Mat α d d)
abbrev Row2 (α : Type) (a c d : Nat) := Mat α a c × Mat α a d
abbrev Col2 (α : Type) (c d a : Nat) := Mat α c a × Mat α d a
abbrev Block3 (α : Type) (a c d : Nat) :=
  (Mat α a a × Mat α a c × Mat α a d) × (Mat α c a × Mat α c c × Mat α c d) × (Mat α d a × Mat α d c × Mat α d d)
def blockBB {α : Type} {a c d : Nat} (M : Block3 α a c d) : Block2 α c d := ((M.2.1.2.1, M.2.1.2.2), (M.2.2.2.1, M.2.2.2.2))

def matZero {α : Type} (op : Ops α) (m n : Nat) : Mat α m n := fun _ _ => op.1
def matId {α : Type} (op : Ops α) (n : Nat) : Mat α n n := fun i j => if i = j then op.2.1 else op.1
def matAdd {α : Type} (op : Ops α) {m n : Nat} (A B : Mat α m n) : Mat α m n := fun i j => op.2.2.1 (A i j) (B i j)
def matSub {α : Type} (op : Ops α) {m n : Nat} (A B : Mat α m n) : Mat α m n := fun i j => op.2.2.2.1 (A i j) (B i j)
def matMul {α : Type} (op : Ops α) {m k n : Nat} (A : Mat α m k) (B : Mat α k n) : Mat α m n :=
  fun i j => finSum op.1 op.2.2.1 k fun t => op.2.2.2.2 (A i t) (B t j)
def b2Mul {α : Type} (op : Ops α) {c d : Nat} (X Y : Block2 α c d) : Block2 α c d :=
  let mm := @matMul α op; let ma := @matAdd α op
  ((ma (mm X.1.1 Y.1.1) (mm X.1.2 Y.2.1), ma (mm X.1.1 Y.1.2) (mm X.1.2 Y.2.2)),
   (ma (mm X.2.1 Y.1.1) (mm X.2.2 Y.2.1), ma (mm X.2.1 Y.1.2) (mm X.2.2 Y.2.2)))
def rowB2Mul {α : Type} (op : Ops α) {a c d : Nat} (Y : Row2 α a c d) (X : Block2 α c d) : Row2 α a c d :=
  (matAdd op (matMul op Y.1 X.1.1) (matMul op Y.2 X.2.1), matAdd op (matMul op Y.1 X.1.2) (matMul op Y.2 X.2.2))
def colB2Mul {α : Type} (op : Ops α) {c d a : Nat} (X : Block2 α c d) (Z : Col2 α c d a) : Col2 α c d a :=
  (matAdd op (matMul op X.1.1 Z.1) (matMul op X.1.2 Z.2), matAdd op (matMul op X.2.1 Z.1) (matMul op X.2.2 Z.2))
def rowColMul {α : Type} (op : Ops α) {a c d : Nat} (Y : Row2 α a c d) (Z : Col2 α c d a) : Mat α a a :=
  matAdd op (matMul op Y.1 Z.1) (matMul op Y.2 Z.2)

def zMatScale {m n : Nat} (k : Int) (A : ZMat m n) : ZMat m n := fun i j => ziScale k (A i j)
def zConjT {m n : Nat} (A : ZMat m n) : ZMat n m := fun i j => ziConj (A j i)
def zMatVec {m n : Nat} (A : ZMat m n) (v : ZVec n) : ZVec m := fun i => finSum (0, 0) ziAdd n fun j => ziMul (A i j) (v j)
def zVecAdd {n : Nat} (u v : ZVec n) : ZVec n := fun i => ziAdd (u i) (v i)
def zVecScale {n : Nat} (c : ZI) (v : ZVec n) : ZVec n := fun i => ziMul c (v i)
def zInner {n : Nat} (u v : ZVec n) : ZI := finSum (0, 0) ziAdd n fun i => ziMul (ziConj (u i)) (v i)
def zQuad {n : Nat} (G : ZMat n n) (v : ZVec n) : ZI := zInner v (zMatVec G v)
def zHerm {n : Nat} (G : ZMat n n) : Prop := zConjT G = G
def zPSD {n : Nat} (G : ZMat n n) : Prop := zHerm G ∧ ∀ v : ZVec n, 0 ≤ (zQuad G v).1
def blockQuad {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D : ZMat k k) (x : ZVec m) (y : ZVec k) : ZI :=
  ziAdd (ziAdd (zQuad A x) (zInner x (zMatVec B y))) (ziAdd (zInner y (zMatVec (zConjT B) x)) (zQuad D y))
def blockPSD {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D : ZMat k k) : Prop :=
  zHerm A ∧ zHerm D ∧ ∀ (x : ZVec m) (y : ZVec k), 0 ≤ (blockQuad A B D x y).1

def metricRe {n : Nat} (G : ZMat n n) (i j : Fin n) : Int := (G i j).1
def berryOmega {n : Nat} (G : ZMat n n) (i j : Fin n) : Int := 2 * (G i j).2
def vecNormSq {d : Nat} (u : ZVec d) : Int := finSum 0 (· + ·) d fun p => ziNormSq (u p)
def pluckerSum {d : Nat} (u v : ZVec d) : Int :=
  finSum 0 (· + ·) d fun p => finSum 0 (· + ·) d fun q =>
    if p.1 < q.1 then ziNormSq (ziSub (ziMul (u p) (v q)) (ziMul (u q) (v p))) else 0
def clearedSchur {m k : Nat} (A : ZMat m m) (B : ZMat m k) (d : Int) (Dadj : ZMat k k) : ZMat m m :=
  matSub ziOps (zMatScale d A) (matMul ziOps B (matMul ziOps Dadj (zConjT B)))
def darkCorr {m k : Nat} (B : ZMat m k) (Dadj : ZMat k k) : ZMat m m := matMul ziOps B (matMul ziOps Dadj (zConjT B))
def singSchur {m k : Nat} (A : ZMat m m) (B : ZMat m k) (Dp : ZMat k k) : ZMat m m :=
  matSub ziOps A (matMul ziOps B (matMul ziOps Dp (zConjT B)))
def bargmannTri (u v w : ZVec 2) : ZI := ziMul (ziMul (zInner u v) (zInner v w)) (zInner w u)

def schurC {α : Type} (op : Ops α) {a c d : Nat} (M : Block3 α a c d) (Dp : Mat α d d) : Mat α c c :=
  matSub op M.2.1.2.1 (matMul op M.2.1.2.2 (matMul op Dp M.2.2.2.1))
def darkCrossU {α : Type} (op : Ops α) {a c d : Nat} (M : Block3 α a c d) (Dp : Mat α d d) : Mat α c d :=
  matMul op M.2.1.2.2 (matSub op (matId op d) (matMul op Dp M.2.2.2.2))
def darkCrossV {α : Type} (op : Ops α) {a c d : Nat} (M : Block3 α a c d) (Dp : Mat α d d) : Mat α d c :=
  matMul op (matSub op (matId op d) (matMul op M.2.2.2.2 Dp)) M.2.2.2.1
def schurAssoc {α : Type} (op : Ops α) {a c d : Nat}
    (M : Block3 α a c d) (Dp : Mat α d d) (Cpp : Mat α c c) (BBp : Block2 α c d) : Mat α a a :=
  let mm := @matMul α op; let ms := @matSub α op
  let Ap := ms M.1.1 (mm M.1.2.2 (mm Dp M.2.2.1))
  let BACp := ms M.1.2.1 (mm M.1.2.2 (mm Dp M.2.2.2.1))
  let BCAp := ms M.2.1.1 (mm M.2.1.2.2 (mm Dp M.2.2.1))
  ms (ms Ap (mm BACp (mm Cpp BCAp))) (ms M.1.1 (rowColMul op (rowB2Mul op (M.1.2.1, M.1.2.2) BBp) (M.2.1.1, M.2.2.1)))
def closedAssoc {α : Type} (op : Ops α) {a c d : Nat}
    (M : Block3 α a c d) (Dp : Mat α d d) (Cpp : Mat α c c) (Y : Row2 α a c d) (Z : Col2 α c d a) : Mat α a a :=
  let mm := @matMul α op; let ma := @matAdd α op; let ms := @matSub α op
  let Yt := rowB2Mul op Y ((matId op c, mm M.2.1.2.2 Dp), (matZero op d c, matId op d))
  let Zt := colB2Mul op ((matId op c, matZero op c d), (mm Dp M.2.2.2.1, matId op d)) Z
  let Cp := schurC op M Dp; let U := darkCrossU op M Dp; let V := darkCrossV op M Dp
  let QC := ms (matId op c) (mm Cp Cpp); let PC := ms (matId op c) (mm Cpp Cp)
  ms (ma (mm Yt.1 (mm (mm QC U) Zt.2)) (mm Yt.2 (mm (mm V PC) Zt.1))) (mm Yt.2 (mm (mm V (mm Cpp U)) Zt.2))

def qMatPos {m n : Nat} (A : QMat m n) : Prop := ∀ i j, 0 < (A i j).2
def qMatEq {m n : Nat} (A B : QMat m n) : Prop := ∀ i j, qiEq (A i j) (B i j)
def qB2Pos {c d : Nat} (X : Block2 QI c d) : Prop := qMatPos X.1.1 ∧ qMatPos X.1.2 ∧ qMatPos X.2.1 ∧ qMatPos X.2.2
def qB2Eq {c d : Nat} (X Y : Block2 QI c d) : Prop := qMatEq X.1.1 Y.1.1 ∧ qMatEq X.1.2 Y.1.2 ∧ qMatEq X.2.1 Y.2.1 ∧ qMatEq X.2.2 Y.2.2
def qB3Pos {a c d : Nat} (M : Block3 QI a c d) : Prop :=
  qMatPos M.1.1 ∧ qMatPos M.1.2.1 ∧ qMatPos M.1.2.2 ∧ qMatPos M.2.1.1 ∧
  qMatPos M.2.1.2.1 ∧ qMatPos M.2.1.2.2 ∧ qMatPos M.2.2.1 ∧ qMatPos M.2.2.2.1 ∧ qMatPos M.2.2.2.2

def rQuad {n : Nat} (M : Mat Int n n) (x : Fin n → Int) : Int :=
  finSum 0 (· + ·) n fun i => finSum 0 (· + ·) n fun j => M i j * x i * x j
def rLdlt {n r : Nat} (L : Mat Int n r) (D : Fin r → Int) : Mat Int n n :=
  fun i j => finSum 0 (· + ·) r fun k => D k * (L i k * L j k)
def rRes {n r : Nat} (d : Int) (M : Mat Int n n) (L : Mat Int n r) (D : Fin r → Int) : Mat Int n n :=
  fun i j => d * M i j - rLdlt L D i j
def rOffAbs {n : Nat} (R : Mat Int n n) (i : Fin n) : Int :=
  finSum 0 (· + ·) n fun j => if j = i then 0 else Int.ofNat (Int.natAbs (R i j))
def hLdlt {n r : Nat} (L : ZMat n r) (D : Fin r → Int) : ZMat n n :=
  fun i j => finSum (0, 0) ziAdd r fun k => ziScale (D k) (ziMul (L i k) (ziConj (L j k)))
def hRes {n r : Nat} (d : Int) (M : ZMat n n) (L : ZMat n r) (D : Fin r → Int) : ZMat n n :=
  matSub ziOps (zMatScale d M) (hLdlt L D)
def hOffL1 {n : Nat} (R : ZMat n n) (i : Fin n) : Int :=
  finSum 0 (· + ·) n fun j => if j = i then 0 else ziL1 (R i j)
def allFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allFin n (fun i => p ⟨i.1, Nat.lt_succ_of_lt i.2⟩) && p ⟨n, Nat.lt_succ_self n⟩
def checkCholeskyDD (n r : Nat) (d : Int) (Z : Mat Int n n) (L : Mat Int n r) (D : Fin r → Int) : Bool :=
  decide (0 < d) && allFin r (fun k => decide (0 ≤ D k)) &&
    allFin n (fun i => decide (rOffAbs (rRes d Z L D) i ≤ rRes d Z L D i i))
def checkHermCholeskyDD (n r : Nat) (d : Int) (M : ZMat n n) (L : ZMat n r) (D : Fin r → Int) : Bool :=
  decide (0 < d) && allFin r (fun k => decide (0 ≤ D k)) &&
    allFin n (fun i => decide (hOffL1 (hRes d M L D) i ≤ (hRes d M L D i i).1))

def kreinInner {n : Nat} (eta : ZMat n n) (u v : ZVec n) : ZI := zInner u (zMatVec eta v)
def pseudoHerm {n : Nat} (eta H : ZMat n n) : Prop := matMul ziOps eta H = matMul ziOps (zConjT H) eta
def parityEta2 : ZMat 2 2 := fun i j => if i = j then (0, 0) else (1, 0)
def ptHam2 (gamma kappa : Int) : ZMat 2 2 :=
  fun i j => if i = 0 then (if j = 0 then (0, gamma) else (kappa, 0)) else (if j = 0 then (kappa, 0) else (0, -gamma))
def ptMetric2 (gamma kappa : Int) : ZMat 2 2 :=
  fun i j => if i = 0 then (if j = 0 then (kappa, 0) else (0, -gamma)) else (if j = 0 then (0, gamma) else (kappa, 0))

end KahlerSchurPTKrein

end
