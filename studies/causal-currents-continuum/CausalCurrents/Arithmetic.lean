import Init

namespace Currents

/-- Nonnegative rational data. Denominator positivity is established separately. -/
structure Frac where
  n : Nat
  d : Nat

def Frac.eq (x y : Frac) := x.n * y.d = y.n * x.d
def Frac.lt (x y : Frac) := x.n * y.d < y.n * x.d
def Frac.pos (x : Frac) := 0 < x.n ∧ 0 < x.d
def Frac.sq (x : Frac) : Frac := ⟨x.n*x.n, x.d*x.d⟩

theorem assoc (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

theorem dist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem swap (a b c : Nat) : a*b*c=a*c*b := by
  rw [assoc, Nat.mul_comm b c, ← assoc]

theorem regroup (a b c d : Nat) : a*b*(c*d) = a*c*(b*d) := by
  rw [← assoc, swap a b c, assoc]

theorem reflect_lt {a b k : Nat} (h : a*k < b*k) : a < b :=
  Nat.lt_of_not_ge fun e => Nat.not_le_of_lt h (Nat.mul_le_mul_right k e)

theorem square_lt {x y : Frac} (h : x.lt y) : x.sq.lt y.sq := by
  unfold Frac.lt Frac.sq
  change x.n*x.n*(y.d*y.d) < y.n*y.n*(x.d*x.d)
  rw [regroup, regroup y.n]
  exact Nat.mul_lt_mul_of_lt_of_lt h h

/-- Integer entries with a common implicit denominator. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int

instance : OfNat Mat2 0 := ⟨⟨0,0,0,0⟩⟩
def mul (x y : Mat2) : Mat2 :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩
def sub (x y : Mat2) : Mat2 := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def transpose (x : Mat2) : Mat2 := ⟨x.a,x.c,x.b,x.d⟩
def det (x : Mat2) := x.a*x.d-x.b*x.c
def tr (x : Mat2) := x.a+x.d
def comm (x y : Mat2) := sub (mul x y) (mul y x)
def frobSq (x : Mat2) := x.a*x.a+x.b*x.b+x.c*x.c+x.d*x.d
def diag (u v : Int) : Mat2 := ⟨u,0,0,v⟩
def scalar (u : Int) := diag u u
def isOrthogonalScaled (x : Mat2) (k : Int) := mul (transpose x) x = scalar (k*k)
def mixes (x : Mat2) := x.b ≠ 0 ∨ x.c ≠ 0
abbrev Vec := Int × Int
def mulVec (x : Mat2) (v : Vec) : Vec := (x.a*v.1+x.b*v.2,x.c*v.1+x.d*v.2)

theorem im (x y : Int) : x*y=y*x := by
  cases x <;> cases y
  · exact congrArg Int.ofNat (Nat.mul_comm ..)
  · exact congrArg Int.negOfNat (Nat.mul_comm ..)
  · exact congrArg Int.negOfNat (Nat.mul_comm ..)
  · exact congrArg Int.ofNat (Nat.mul_comm ..)

theorem iz (x : Int) : 0*x=0 := (im 0 x).trans (Int.mul_zero x)

theorem za (x : Int) : 0+x=x := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (Nat.zero_add n)
  | negSucc n => rfl

theorem self_sub (x : Int) : x-x=0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change Int.subNatNat (n+1) (n+1) = 0
      unfold Int.subNatNat
      rw [Nat.sub_self]
      rfl
  | negSucc n =>
    change Int.subNatNat (n+1) (n+1) = 0
    unfold Int.subNatNat
    rw [Nat.sub_self]
    rfl

theorem diff_zero {m n : Nat} (h : Int.subNatNat m n = 0) : m = n := by
  unfold Int.subNatNat at h
  cases e : n - m with
  | zero =>
    rw [e] at h
    exact Nat.le_antisymm (Nat.le_of_sub_eq_zero (Int.ofNat_inj.mp h))
      (Nat.le_of_sub_eq_zero e)
  | succ k => rw [e] at h; contradiction

theorem sub_zero_eq {x y : Int} (h : x-y = 0) : x=y := by
  cases x with
  | ofNat m =>
    cases y with
    | ofNat n =>
      cases n with
      | zero => exact h
      | succ n => exact congrArg Int.ofNat (diff_zero (m:=m) (n:=n+1) h)
    | negSucc n =>
      change Int.ofNat (m+n.succ) = Int.ofNat 0 at h
      exact False.elim (Nat.ne_of_lt (Nat.add_pos_right m (Nat.succ_pos n) : 0 < m+n.succ) (Int.ofNat_inj.mp h).symm)
  | negSucc m =>
    cases y with
    | ofNat n => cases n <;> contradiction
    | negSucc n =>
      exact congrArg Int.negSucc (Nat.succ.inj (diff_zero (m:=n+1) (n:=m+1) h).symm)

theorem cancel_pos (k : Nat) {x y : Int}
    (h : Int.ofNat (k+1)*x = Int.ofNat (k+1)*y) : x=y := by
  cases x <;> cases y
  · exact congrArg Int.ofNat (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) (Int.ofNat_inj.mp h))
  · rename_i m n
    change Int.ofNat ((k+1)*m) = Int.negOfNat ((k+1)*(n+1)) at h
    rw [Nat.mul_comm (k+1) (n+1), Nat.mul_succ] at h
    contradiction
  · rename_i m n
    change Int.negOfNat ((k+1)*(m+1)) = Int.ofNat ((k+1)*n) at h
    rw [Nat.mul_comm (k+1) (m+1), Nat.mul_succ (m+1)] at h
    contradiction
  · rename_i m n
    have e : -(Int.ofNat ((k+1)*(m+1))) = -(Int.ofNat ((k+1)*(n+1))) := h
    exact congrArg Int.negSucc (Nat.succ.inj (Nat.eq_of_mul_eq_mul_left
      (Nat.succ_pos k) (Int.ofNat_inj.mp (Int.neg_inj.mp e))))

theorem cancel_int {k x y : Int} (p : k ≠ 0) (h : k*x=k*y) : x=y := by
  cases k with
  | ofNat k =>
    cases k with
    | zero => exact False.elim (p rfl)
    | succ k => exact cancel_pos k h
  | negSucc k =>
    have f (z : Int) : Int.negSucc k*z = -(Int.ofNat (k+1)*z) := by
      cases z with
      | ofNat => rfl
      | negSucc n => exact (Int.neg_neg (Int.ofNat ((k+1)*(n+1)))).symm
    rw [f, f] at h
    exact cancel_pos k (Int.neg_inj.mp h)

theorem right_diag (q : Mat2) (u v : Int) :
    mul q (diag u v) = ⟨q.a*u,q.b*v,q.c*u,q.d*v⟩ := by
  cases q
  unfold mul diag
  dsimp only
  rw [Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.mul_zero, Int.add_zero,
    Int.add_zero, za, za]

theorem left_diag (q : Mat2) (u v : Int) :
    mul (diag u v) q = ⟨q.a*u,q.b*u,q.c*v,q.d*v⟩ := by
  cases q
  unfold mul diag
  dsimp only
  rw [iz, iz, iz, iz, Int.add_zero, Int.add_zero, za, za,
    im u, im u, im v, im v]

/-- Rational matrices represented by integer numerators and a shared divisor. -/
structure RatMat where
  num : Mat2
  den : Int

def scale (k : Int) (m : Mat2) := mul (scalar k) m
def RatMat.same (x y : RatMat) :=
  scale y.den x.num = scale x.den y.num

def RatMat.push (b x : RatMat) : RatMat :=
  ⟨mul (mul b.num x.num) (transpose b.num), b.den*x.den*b.den⟩

def adj (x : Mat2) : Mat2 := ⟨x.d,-x.b,-x.c,x.a⟩

def RatMat.wishart (x : RatMat) (a s : Int) : RatMat :=
  let t := scale s x.num
  let b := sub t (scalar (-(a*x.den)))
  ⟨mul t (adj b), det b⟩

end Currents
