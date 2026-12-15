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

-- Part A1: Exact ℤ[i] Kähler–Schur–Plücker & Hermitian Schur complement
theorem kahler_split_sym_skew {n : Nat} (G : ZMat n n) (hG : zHerm G) :
    (∀ i j, metricRe G i j = metricRe G j i) ∧ (∀ i j, berryOmega G i j = -berryOmega G j i) ∧
    (∀ i, berryOmega G i i = 0) ∧ (∀ v : ZVec n, (zQuad G v).2 = 0) := by sorry
theorem kahler_uncertainty_2x2_psd_iff (G : ZMat 2 2) (hG : zHerm G) :
    zPSD G ↔ 0 ≤ metricRe G 0 0 ∧ 0 ≤ metricRe G 1 1 ∧
      berryOmega G 0 1 * berryOmega G 0 1 ≤ 4 * (metricRe G 0 0 * metricRe G 1 1 - metricRe G 0 1 * metricRe G 0 1) := by sorry
theorem kahler_schur_lagrange_sos {d : Nat} (u v : ZVec d) :
    4 * (vecNormSq u * vecNormSq v - (zInner u v).1 * (zInner u v).1) -
      (2 * (zInner u v).2) * (2 * (zInner u v).2) = 4 * pluckerSum u v ∧ 0 ≤ pluckerSum u v := by sorry
theorem kahler_saturation_iff_plucker_zero {d : Nat} (u v : ZVec d) :
    4 * (vecNormSq u * vecNormSq v - (zInner u v).1 * (zInner u v).1) = (2 * (zInner u v).2) * (2 * (zInner u v).2) ↔
      ∀ p q : Fin d, p.1 < q.1 → ziSub (ziMul (u p) (v q)) (ziMul (u q) (v p)) = (0, 0) := by sorry
theorem herm_schur_congruence_cleared {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D Dadj : ZMat k k) (d : Int)
    (hD : zHerm D) (hDadj : zHerm Dadj) (hInvR : matMul ziOps D Dadj = zMatScale d (matId ziOps k)) (x : ZVec m) (y : ZVec k) :
    ziScale (d * d) (blockQuad A B D x y) = ziAdd (ziScale d (zQuad (clearedSchur A B d Dadj) x))
      (zQuad D (zVecAdd (zVecScale (d, 0) y) (zMatVec (matMul ziOps Dadj (zConjT B)) x))) := by sorry
theorem herm_schur_psd_iff {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D Dadj : ZMat k k) (d : Int) (hd : 0 < d)
    (hA : zHerm A) (hDadj : zHerm Dadj) (hDpsd : zPSD D) (hInvR : matMul ziOps D Dadj = zMatScale d (matId ziOps k)) :
    blockPSD A B D ↔ zPSD (clearedSchur A B d Dadj) := by sorry
theorem dark_mode_correction_psd {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D Dadj : ZMat k k) (d : Int) (hd : 0 < d)
    (hDadj : zHerm Dadj) (hDpsd : zPSD D) (hInvR : matMul ziOps D Dadj = zMatScale d (matId ziOps k)) :
    zPSD (darkCorr B Dadj) ∧
    (∀ i j, d * metricRe A i j = metricRe (clearedSchur A B d Dadj) i j + metricRe (darkCorr B Dadj) i j) ∧
    (∀ i j, d * berryOmega A i j = berryOmega (clearedSchur A B d Dadj) i j + berryOmega (darkCorr B Dadj) i j) := by sorry
/-- Split 2D Kähler–Berry inequality (incomparable to standard `(d·Ω_A)² ≤ 4 d² det g_A`). -/
theorem kahler_dark_mode_split_bound {k : Nat} (A : ZMat 2 2) (B : ZMat 2 k) (D Dadj : ZMat k k) (d : Int) (hd : 0 < d)
    (hDadj : zHerm Dadj) (hInvR : matMul ziOps D Dadj = zMatScale d (matId ziOps k)) (hBlock : blockPSD A B D) :
    let Sd := clearedSchur A B d Dadj; let Ld := darkCorr B Dadj
    berryOmega Sd 0 1 * berryOmega Sd 0 1 + berryOmega Ld 0 1 * berryOmega Ld 0 1 ≤
      4 * (d * d) * (metricRe A 0 0 * metricRe A 1 1 - metricRe A 0 1 * metricRe A 0 1) := by sorry
/-- Finite ℤ[i] product of the 8 octahedral Bargmann triangles (not a continuous Chern-number integral). -/
theorem octahedron_bargmann_product :
    let sN : ZVec 2 := fun i => if i = 0 then (1, 0) else (0, 0)
    let sS : ZVec 2 := fun i => if i = 0 then (0, 0) else (1, 0)
    let pX : ZVec 2 := fun _ => (1, 0); let pY : ZVec 2 := fun i => if i = 0 then (1, 0) else (0, 1)
    let mX : ZVec 2 := fun i => if i = 0 then (1, 0) else (-1, 0); let mY : ZVec 2 := fun i => if i = 0 then (1, 0) else (0, -1)
    let bs := [bargmannTri sN pX pY, bargmannTri sN pY mX, bargmannTri sN mX mY, bargmannTri sN mY pX,
               bargmannTri sS pY pX, bargmannTri sS mX pY, bargmannTri sS mY mX, bargmannTri sS pX mY]
    (∀ b ∈ bs, b = (1, 1)) ∧ (bs.take 4).foldl ziMul (1, 0) = (-4, 0) ∧ bs.foldl ziMul (1, 0) = (16, 0) := by sorry

-- Part A2: Exact ℤ[i] and ℚ(i) singular 3-block Schur associator & Berry-leakage witness
theorem qi_field_inverse (x : QI) (hx : 0 < x.2) (hne : x.1 ≠ (0, 0)) :
    ∃ y : QI, 0 < y.2 ∧ qiEq (qiMul x y) ((1, 0), 1) ∧ qiEq (qiMul y x) ((1, 0), 1) := by sorry
theorem zi_singular_schur_associator_closed_form {a c d : Nat} (M : Block3 ZI a c d) (Dp : ZMat d d) (Cpp : ZMat c c)
    (BBp : Block2 ZI c d) (Y : Row2 ZI a c d) (Z : Col2 ZI c d a)
    (hD1 : matMul ziOps M.2.2.2.2 (matMul ziOps Dp M.2.2.2.2) = M.2.2.2.2)
    (hD2 : matMul ziOps Dp (matMul ziOps M.2.2.2.2 Dp) = Dp)
    (hC1 : matMul ziOps (schurC ziOps M Dp) (matMul ziOps Cpp (schurC ziOps M Dp)) = schurC ziOps M Dp)
    (hBB : b2Mul ziOps (blockBB M) (b2Mul ziOps BBp (blockBB M)) = blockBB M)
    (hL : (M.1.2.1, M.1.2.2) = rowB2Mul ziOps Y (blockBB M)) (hR : (M.2.1.1, M.2.2.1) = colB2Mul ziOps (blockBB M) Z) :
    schurAssoc ziOps M Dp Cpp BBp = closedAssoc ziOps M Dp Cpp Y Z := by sorry
theorem qi_singular_schur_associator {a c d : Nat} (M : Block3 QI a c d) (Dp : QMat d d) (Cpp : QMat c c)
    (BBp : Block2 QI c d) (Y : Row2 QI a c d) (Z : Col2 QI c d a)
    (hMp : qB3Pos M) (hDp : qMatPos Dp) (hCp : qMatPos Cpp) (hBp : qB2Pos BBp) (hYp : qMatPos Y.1 ∧ qMatPos Y.2) (hZp : qMatPos Z.1 ∧ qMatPos Z.2)
    (hD1 : qMatEq (matMul qiOps M.2.2.2.2 (matMul qiOps Dp M.2.2.2.2)) M.2.2.2.2)
    (hD2 : qMatEq (matMul qiOps Dp (matMul qiOps M.2.2.2.2 Dp)) Dp)
    (hC1 : qMatEq (matMul qiOps (schurC qiOps M Dp) (matMul qiOps Cpp (schurC qiOps M Dp))) (schurC qiOps M Dp))
    (hBB : qB2Eq (b2Mul qiOps (blockBB M) (b2Mul qiOps BBp (blockBB M))) (blockBB M))
    (hL : qMatEq M.1.2.1 (rowB2Mul qiOps Y (blockBB M)).1 ∧ qMatEq M.1.2.2 (rowB2Mul qiOps Y (blockBB M)).2)
    (hR : qMatEq M.2.1.1 (colB2Mul qiOps (blockBB M) Z).1 ∧ qMatEq M.2.2.1 (colB2Mul qiOps (blockBB M) Z).2) :
    qMatEq (schurAssoc qiOps M Dp Cpp BBp) (closedAssoc qiOps M Dp Cpp Y Z) ∧
    (qMatEq (darkCrossU qiOps M Dp) (matZero qiOps c d) ∧ qMatEq (darkCrossV qiOps M Dp) (matZero qiOps d c) →
      qMatEq (schurAssoc qiOps M Dp Cpp BBp) (matZero qiOps a a)) := by sorry
theorem singular_herm_schur_congruence {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D Dp : ZMat k k)
    (hD : zHerm D) (hDp : zHerm Dp) (hRange : matMul ziOps D (matMul ziOps Dp (zConjT B)) = zConjT B) (x : ZVec m) (y : ZVec k) :
    blockQuad A B D x y = ziAdd (zQuad (singSchur A B Dp) x) (zQuad D (zVecAdd y (zMatVec (matMul ziOps Dp (zConjT B)) x))) := by sorry
theorem singular_herm_schur_psd_and_dark_correction {m k : Nat} (A : ZMat m m) (B : ZMat m k) (D Dp : ZMat k k)
    (hA : zHerm A) (hDp : zHerm Dp) (hDpsd : zPSD D) (hDpRefl : matMul ziOps Dp (matMul ziOps D Dp) = Dp)
    (hRange : matMul ziOps D (matMul ziOps Dp (zConjT B)) = zConjT B) :
    (blockPSD A B D ↔ zPSD (singSchur A B Dp)) ∧ zPSD (darkCorr B Dp) := by sorry
/-- Explicit 4×4 Hermitian witness exercising all 6 closed-form hypotheses with `U ≠ 0, V ≠ 0`, `Δg = 0`, `ΔΩ₀₁ = -2`. -/
theorem dark_mode_berry_leakage_witness_4x4 :
    ∃ (M : Block3 ZI 2 1 1) (Dp : ZMat 1 1) (Cpp : ZMat 1 1) (BBp : Block2 ZI 1 1) (Y : Row2 ZI 2 1 1) (Z : Col2 ZI 1 1 2),
      let MBB := blockBB M; let assoc := schurAssoc ziOps M Dp Cpp BBp
      zHerm M.1.1 ∧ zHerm M.2.1.2.1 ∧ zHerm M.2.2.2.2 ∧ M.2.1.1 = zConjT M.1.2.1 ∧ M.2.2.1 = zConjT M.1.2.2 ∧ M.2.2.2.1 = zConjT M.2.1.2.2 ∧
      matMul ziOps M.2.2.2.2 (matMul ziOps Dp M.2.2.2.2) = M.2.2.2.2 ∧ matMul ziOps Dp (matMul ziOps M.2.2.2.2 Dp) = Dp ∧
      matMul ziOps (schurC ziOps M Dp) (matMul ziOps Cpp (schurC ziOps M Dp)) = schurC ziOps M Dp ∧
      b2Mul ziOps MBB (b2Mul ziOps BBp MBB) = MBB ∧ (M.1.2.1, M.1.2.2) = rowB2Mul ziOps Y MBB ∧ (M.2.1.1, M.2.2.1) = colB2Mul ziOps MBB Z ∧
      darkCrossU ziOps M Dp 0 0 ≠ (0, 0) ∧ darkCrossV ziOps M Dp 0 0 ≠ (0, 0) ∧ assoc = closedAssoc ziOps M Dp Cpp Y Z ∧
      metricRe assoc 0 0 = 0 ∧ metricRe assoc 0 1 = 0 ∧ metricRe assoc 1 1 = 0 ∧ berryOmega assoc 0 1 = -2 := by sorry

-- Part B: Exact integer scaled LDLᵀ / LDL* + diagonal-dominance PSD verifiers (certificate checking only; no Bareiss solver)
theorem scaled_ldlt_dd_psd_sound {n r : Nat} (d : Int) (hd : 0 < d) (Z : Mat Int n n) (L : Mat Int n r) (D : Fin r → Int)
    (hSym : ∀ i j, Z i j = Z j i) (hDnn : ∀ k, 0 ≤ D k) (hDD : ∀ i, rOffAbs (rRes d Z L D) i ≤ rRes d Z L D i i) :
    ∀ x : Fin n → Int, 0 ≤ rQuad Z x := by sorry
theorem cleared_ldlt_psd_sound {n r : Nat} (d : Int) (hd : 0 < d) (Z : Mat Int n n) (L : Mat Int n r) (D : Fin r → Int)
    (hDnn : ∀ k, 0 ≤ D k) (hEq : ∀ i j, d * Z i j = rLdlt L D i j) : ∀ x : Fin n → Int, 0 ≤ rQuad Z x := by sorry
theorem cholesky_dd_psd_sound (n r : Nat) (d : Int) (Z : Mat Int n n) (L : Mat Int n r) (D : Fin r → Int)
    (hSym : ∀ i j, Z i j = Z j i) (hCheck : checkCholeskyDD n r d Z L D = true) : ∀ x : Fin n → Int, 0 ≤ rQuad Z x := by sorry
theorem herm_scaled_ldlt_dd_psd_sound {n r : Nat} (d : Int) (hd : 0 < d) (M : ZMat n n) (L : ZMat n r) (D : Fin r → Int)
    (hHerm : zHerm M) (hDnn : ∀ k, 0 ≤ D k) (hDD : ∀ i, hOffL1 (hRes d M L D) i ≤ (hRes d M L D i i).1) : zPSD M := by sorry
theorem herm_cholesky_dd_psd_sound (n r : Nat) (d : Int) (M : ZMat n n) (L : ZMat n r) (D : Fin r → Int)
    (hHerm : zHerm M) (hCheck : checkHermCholeskyDD n r d M L D = true) : zPSD M := by sorry
theorem cholesky_dd_nonvacuity_and_sharpness :
    (∃ Z L D, (∀ i j, Z i j = Z j i) ∧ Z 0 1 ≠ 0 ∧ L 1 0 ≠ 0 ∧ checkCholeskyDD 4 4 1 Z L D = true) ∧
    (∃ Z L D, (∀ i j, Z i j = Z j i) ∧ Z 0 1 ≠ 0 ∧ D 0 = 1 ∧ D 1 = 3 ∧ (∀ i j, rRes 2 Z L D i j = 0) ∧ checkCholeskyDD 2 2 2 Z L D = true) ∧
    (∃ M L D, zHerm M ∧ (M 0 1).2 ≠ 0 ∧ (L 1 0).2 ≠ 0 ∧ checkHermCholeskyDD 4 4 1 M L D = true) ∧
    (∃ Z L D x, (∀ i j, Z i j = Z j i) ∧ (∀ i, 0 < Z i i) ∧ checkCholeskyDD 4 4 1 Z L D = false ∧ rQuad Z x < 0) ∧
    (∃ M L D v, zHerm M ∧ (∀ i, 0 < (M i i).1) ∧ checkHermCholeskyDD 4 4 1 M L D = false ∧ (zQuad M v).1 < 0) := by sorry

-- Part C: Exact ℤ[i] PT-symmetric and Krein-space invariants
theorem krein_spectral_laws {n : Nat} (eta H : ZMat n n) (hInter : pseudoHerm eta H) :
    (∀ u v : ZVec n, kreinInner eta (zMatVec H u) v = kreinInner eta u (zMatVec H v)) ∧
    (∀ (lam : ZI) (v : ZVec n), lam.2 ≠ 0 → zMatVec H v = zVecScale lam v → kreinInner eta v v = (0, 0)) ∧
    (∀ (lam mu : ZI) (u v : ZVec n), ziConj lam ≠ mu →
      zMatVec H u = zVecScale lam u → zMatVec H v = zVecScale mu v → kreinInner eta u v = (0, 0)) := by sorry
theorem ep2_jordan_obstruction_2d (eta N : ZMat 2 2) (hInv : matMul ziOps eta eta = matId ziOps 2) (hHerm : zHerm eta)
    (hN2 : matMul ziOps N N = matZero ziOps 2 2) (hInter : pseudoHerm eta N) (v w : ZVec 2)
    (hv : v ≠ fun _ => (0, 0)) (hJ : zMatVec N w = v) :
    kreinInner eta v v = (0, 0) ∧ kreinInner eta v w ≠ (0, 0) := by sorry
theorem krein_dark_mode_separates_ep2 {n : Nat} (eta : ZMat n n) (v : ZVec n) (hNonNull : kreinInner eta v v ≠ (0, 0)) :
    (∀ N : ZMat n n, matMul ziOps N N = matZero ziOps n n → pseudoHerm eta N → ∀ w : ZVec n, zMatVec N w ≠ v) ∧
    (∀ H : ZMat n n, pseudoHerm eta H → ∀ lam : ZI, zMatVec H v = zVecScale lam v → lam.2 = 0) := by sorry
/-- Single-step Schur intertwining identity over ℤ[i] (no categorical functor laws claimed). -/
theorem ptkrein_schur_preserves_intertwining {m k : Nat} (etaA : ZMat m m) (etaD : ZMat k k) (HAA : ZMat m m)
    (HAD : ZMat m k) (HDA : ZMat k m) (HDD Dadj : ZMat k k) (d : Int) (hd : d ≠ 0)
    (hAA : pseudoHerm etaA HAA) (hAB : matMul ziOps etaA HAD = matMul ziOps (zConjT HDA) etaD)
    (hDC : matMul ziOps etaD HDA = matMul ziOps (zConjT HAD) etaA) (hDD : pseudoHerm etaD HDD)
    (hInvR : matMul ziOps HDD Dadj = zMatScale d (matId ziOps k)) :
    pseudoHerm etaA (matSub ziOps (zMatScale d HAA) (matMul ziOps HAD (matMul ziOps Dadj HDA))) := by sorry
theorem pt2_unbroken_metric_posdef_iff (gamma kappa : Int) :
    (zHerm (ptMetric2 gamma kappa) ∧ pseudoHerm parityEta2 (ptHam2 gamma kappa) ∧
      pseudoHerm (ptMetric2 gamma kappa) (ptHam2 gamma kappa)) ∧
    ((∀ v : ZVec 2, v ≠ (fun _ => (0, 0)) → 0 < (zQuad (ptMetric2 gamma kappa) v).1) ↔
      0 < kappa ∧ gamma * gamma < kappa * kappa) := by sorry
theorem pt2_broken_metric_indefinite_iff (gamma kappa : Int) :
    ((∃ v : ZVec 2, 0 < (zQuad (ptMetric2 gamma kappa) v).1) ∧ (∃ v : ZVec 2, (zQuad (ptMetric2 gamma kappa) v).1 < 0)) ↔
      kappa * kappa < gamma * gamma := by sorry
theorem ep2_dark_mode_and_defective_iff (gamma kappa : Int) :
    ((matMul ziOps (ptHam2 gamma kappa) (ptHam2 gamma kappa) = matZero ziOps 2 2 ∧ ptHam2 gamma kappa ≠ matZero ziOps 2 2) ↔
      (gamma = kappa ∨ gamma = -kappa) ∧ kappa ≠ 0) ∧
    (∃ v : ZVec 2, v ≠ (fun _ => (0, 0)) ∧ zMatVec (ptMetric2 kappa kappa) v = (fun _ => (0, 0)) ∧
      zMatVec (ptHam2 kappa kappa) v = (fun _ => (0, 0)) ∧
      kreinInner parityEta2 v v = (0, 0) ∧ kreinInner parityEta2 v (fun i => if i = 0 then (1, 0) else (0, 0)) = (1, 0)) := by sorry

end KahlerSchurPTKrein

end
