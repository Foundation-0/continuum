import Init

namespace Mechanics

/-- Only polynomial operations are needed. Pos denotes the strict positive cone. -/
class Scalar (A : Type) extends Add A, Mul A, Neg A, Zero A, OfNat A 1 where
  Pos : A → Prop
  ac (x y : A) : x + y = y + x
  aa (x y z : A) : x + y + z = x + (y + z)
  az (x : A) : x + 0 = x
  an (x : A) : x + -x = 0
  mc (x y : A) : x * y = y * x
  ma (x y z : A) : x * y * z = x * (y * z)
  mo (x : A) : x * 1 = x
  dist (x y z : A) : x * (y + z) = x*y + x*z
  unit : Pos 1
  empty : ¬ Pos 0
  plus {x y} : Pos x → Pos y → Pos (x+y)
  times {x y} : Pos x → Pos y → Pos (x*y)
  sign (x : A) : x = 0 ∨ Pos x ∨ Pos (-x)

namespace Integer
open Int (subNatNat negOfNat)

private theorem assoc (x y z : Nat) : x*y*z = x*(y*z) := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.mul_succ, ih, Nat.mul_succ y, Nat.mul_add]

private theorem distribute (x y z : Nat) : (x+y)*z = x*z+y*z := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm z x, Nat.mul_comm z y]

private theorem shift (x y : Nat) : subNatNat (x+1) (y+1) = subNatNat x y := by
  unfold subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

private theorem balance (x y k : Nat) : subNatNat (x+k) (y+k) = subNatNat x y := by
  induction k with
  | zero => rfl
  | succ k ih => exact (shift _ _).trans ih

private theorem positive (x : Nat) : subNatNat x 0 = Int.ofNat x := by
  unfold subNatNat
  rw [Nat.zero_sub]
  rfl

private theorem negative (x : Nat) : subNatNat 0 x = negOfNat x := by cases x <;> rfl

private theorem repr (x : Int) : ∃ a b, x = subNatNat a b := by
  cases x with
  | ofNat a => exact ⟨a,0,(positive a).symm⟩
  | negSucc b => exact ⟨0,b+1,rfl⟩

private theorem negD (a b : Nat) : -subNatNat a b = subNatNat b a := by
  induction a generalizing b with
  | zero =>
    rw [positive, negative]
    cases b <;> rfl
  | succ a ih =>
    cases b with
    | zero => rw [positive]; rfl
    | succ b => rw [shift, shift, ih]

private theorem addD (a b c d : Nat) :
    subNatNat a b + subNatNat c d = subNatNat (a+c) (b+d) := by
  induction a generalizing b with
  | succ a ih =>
    cases b with
    | succ b => rw [shift, Nat.succ_add, Nat.succ_add b, shift, ih]
    | zero =>
      rw [positive, Nat.zero_add]
      clear ih
      induction c generalizing d with
      | zero => cases d with
        | zero => exact (positive _).symm
        | succ d => rfl
      | succ c ih =>
        cases d with
        | zero => rw [positive, positive]; rfl
        | succ d => rw [shift]; exact (ih d).trans (shift (a+1+c) d).symm
  | zero =>
    rw [Nat.zero_add]
    induction c generalizing d with
    | succ c ih =>
      cases d with
      | zero =>
        rw [positive]
        cases b with
        | zero => rw [positive, positive]; exact congrArg Int.ofNat (Nat.zero_add _)
        | succ b => rfl
      | succ d => rw [shift]; exact (ih d).trans (shift c (b+d)).symm
    | zero =>
      rw [negative, negative, negative]
      cases b <;> cases d <;> first | rfl | rw [Nat.zero_add]; rfl | rw [Nat.succ_add]; rfl

private theorem mulD (a b c d : Nat) :
    subNatNat a b * subNatNat c d = subNatNat (a*c+b*d) (a*d+b*c) := by
  induction a generalizing b with
  | succ a ih =>
    cases b with
    | succ b =>
      rw [shift, ih, Nat.succ_mul, Nat.succ_mul b, Nat.succ_mul a, Nat.succ_mul b,
          Nat.add_assoc, Nat.add_left_comm c, ← Nat.add_assoc, Nat.add_assoc (a*d),
          Nat.add_left_comm d, ← Nat.add_assoc (a*d), Nat.add_comm d c, balance]
    | zero =>
      rw [positive, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
      clear ih
      induction c generalizing d with
      | zero => cases d <;> rfl
      | succ c ih =>
        cases d with
        | zero => rw [positive, Nat.mul_zero, positive]; rfl
        | succ d => rw [shift, Nat.mul_succ, Nat.mul_succ (a+1) d, ih]; exact (balance _ _ (a+1)).symm
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.zero_add]
    induction c generalizing d with
    | succ c ih =>
      cases d with
      | zero => rw [positive, Nat.mul_zero, negative, negative]; cases b <;> first | rfl | rw [Nat.zero_mul]; exact congrArg Int.ofNat (Nat.zero_mul _)
      | succ d => rw [shift, Nat.mul_succ, Nat.mul_succ b c, balance, ih]
    | zero =>
      rw [negative, negative, Nat.mul_zero, positive]
      cases b <;> cases d <;> first | rfl | rw [Nat.zero_mul]; exact congrArg negOfNat (Nat.zero_mul _)

private theorem comm (x y : Int) : x + y = y + x := by
  obtain ⟨a,b,rfl⟩ := repr x
  obtain ⟨c,d,rfl⟩ := repr y
  rw [addD, addD, Nat.add_comm a, Nat.add_comm b]

private theorem mulComm (x y : Int) : x*y = y*x := by
  cases x <;> cases y <;> unfold HMul.hMul instHMul Mul.mul Int.instMul Int.mul <;>
    dsimp only <;> rw [Nat.mul_comm]


private def IsPos (x : Int) := ∃ n : Nat, x = Int.ofNat (n+1)

instance : Scalar Int where
  Pos := IsPos
  ac := comm
  aa x y z := by
    obtain ⟨a,b,rfl⟩ := repr x
    obtain ⟨c,d,rfl⟩ := repr y
    obtain ⟨e,f,rfl⟩ := repr z
    rw [addD, addD, addD, addD, Nat.add_assoc, Nat.add_assoc b]
  az := Int.add_zero
  an x := by
    obtain ⟨a,b,rfl⟩ := repr x
    rw [negD, addD, Nat.add_comm b, ← Nat.zero_add (a+b), balance]
    rfl
  mc := mulComm
  ma x y z := by
    obtain ⟨a,b,rfl⟩ := repr x
    obtain ⟨c,d,rfl⟩ := repr y
    obtain ⟨e,f,rfl⟩ := repr z
    rw [mulD, mulD, mulD, mulD]
    conv => lhs; simp only [distribute, assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    conv => rhs; simp only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  mo x := by
    cases x with
    | ofNat n => exact congrArg Int.ofNat (Nat.mul_one n)
    | negSucc n => exact congrArg negOfNat (Nat.mul_one (n+1))
  dist x y z := by
    obtain ⟨a,b,rfl⟩ := repr x
    obtain ⟨c,d,rfl⟩ := repr y
    obtain ⟨e,f,rfl⟩ := repr z
    rw [addD, mulD, mulD, mulD, addD]
    conv => lhs; simp only [Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    conv => rhs; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  unit := ⟨0,rfl⟩
  empty := by rintro ⟨n,h⟩; cases h
  plus := by
    rintro _ _ ⟨n,rfl⟩ ⟨m,rfl⟩
    exact ⟨(n+1)+m,rfl⟩
  times := by
    rintro _ _ ⟨n,rfl⟩ ⟨m,rfl⟩
    exact ⟨(n+1)*m+n,rfl⟩
  sign x := by
    cases x with
    | ofNat n => cases n with
      | zero => exact .inl rfl
      | succ n => exact .inr (.inl ⟨n,rfl⟩)
    | negSucc n => exact .inr (.inr ⟨n,rfl⟩)

end Integer

open Scalar
variable {A : Type} [Scalar A]

theorem za (x : A) : 0+x=x := (ac _ _).trans (az _)
theorem om (x : A) : 1*x=x := (mc _ _).trans (mo _)
theorem al (x y z : A) : x+(y+z)=y+(x+z) := by rw [← aa, ac x, aa]
theorem ml (x y z : A) : x*(y*z)=y*(x*z) := by rw [← ma, mc x, ma]
theorem rd (x y z : A) : (x+y)*z=x*z+y*z := by rw [mc, dist, mc z x, mc z y]
theorem cancel (x y : A) : x + -y + y = x := by rw [aa, ac (-y), an, az]
theorem inverse {x y : A} (h : x+y=0) : x = -y := by
  rw [← az x, ← an y, ← aa, h, za]
theorem nn (x : A) : - -x=x := (inverse (an x)).symm
theorem nz : -(0:A)=0 := (inverse (az 0)).symm
theorem mz (x : A) : x*0=0 := by
  have h := dist x 0 0
  rw [az] at h
  have e := congrArg (fun u => u + -(x*0)) h
  rw [aa, an, az] at e
  exact e.symm
theorem zm (x : A) : 0*x=0 := (mc _ _).trans (mz _)
theorem nm (x y : A) : (-x)*y= -(x*y) := by
  apply inverse
  rw [← rd, ac (-x), an, zm]
theorem mn (x y : A) : x*(-y)= -(x*y) := by rw [mc, nm, mc y]
theorem na (x y : A) : -(x+y)= -x + -y := by
  symm
  apply inverse
  rw [aa, al (-y), ← aa, ac (-x), an, za, ac, an]

def gap (x y : A) := x + -y
private theorem toGap (x : A) : -x=gap 0 x := (za _).symm
private theorem ga (x y z : A) : gap x y + z = gap (x+z) y := by
  unfold gap
  rw [aa, ac (-y), aa]
private theorem ag (x y z : A) : x + gap y z = gap (x+y) z := (aa _ _ _).symm
private theorem gg (x y z w : A) : gap x y + gap z w = gap (x+z) (y+w) := by
  unfold gap
  rw [na, aa, al (-y), aa]
private theorem nested (x y z : A) : gap (gap x y) z = gap x (y+z) := by
  unfold gap
  rw [na, aa]
private theorem cross {x y z w : A} (h : x+w=z+y) : gap x y = gap z w := by
  unfold gap
  rw [← az x, ← an w, ← aa, h, aa z, aa, aa y, al y, an, az]

private theorem crossRight {x y z : A} (h : x=z+y) : gap x y = z := by
  rw [h, gap, aa, an, az]
private theorem crossLeft {x y z : A} (h : x=z+y) : z = gap x y := (crossRight h).symm

/-- Expand, collect negative summands, then sort the two cross sums.
Using conversions keeps the proof entirely in equality. -/
macro "polynomial" : tactic => `(tactic|
  (try conv => lhs; simp only [dist, rd, nm, mn, na, nn, nz, mz, zm, mo, om, az, za]
   try conv => rhs; simp only [dist, rd, nm, mn, na, nn, nz, mz, zm, mo, om, az, za]
   try conv => lhs; simp only [toGap, gg, ga, ag, nested]
   try conv => rhs; simp only [toGap, gg, ga, ag, nested]
   first | apply cross | apply crossRight | apply crossLeft | skip
   try conv => lhs; simp only [az, za, aa, ac, al, ma, mc, ml]
   try conv => rhs; simp only [az, za, aa, ac, al, ma, mc, ml]
   try rfl))

theorem squareNeg (x : A) : (-x)*(-x)=x*x := by rw [nm, mn, nn]
theorem neZero {x : A} (h : Pos x) : x ≠ 0 := by
  intro e
  rw [e] at h
  exact empty h

theorem squarePos {x : A} (h : x ≠ 0) : Pos (x*x) := by
  rcases sign x with e | p | p
  · exact False.elim (h e)
  · exact times p p
  · rw [← squareNeg]; exact times p p

theorem mulNe {x y : A} (h : x ≠ 0) (k : y ≠ 0) : x*y ≠ 0 := by
  have p := times (squarePos h) (squarePos k)
  rw [ma, ml x y, ← ma] at p
  intro e
  rw [e, zm] at p
  exact empty p

end Mechanics
