namespace Jerk


theorem nat_add_right_cancel : ∀ (k a b : Nat), a + k = b + k → a = b
  | 0, _, _, h => h
  | k + 1, a, b, h => nat_add_right_cancel k a b (Nat.succ.inj h)

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_mul_assoc : ∀ (a b c : Nat), a * b * c = a * (b * c)
  | _, _, 0 => rfl
  | a, b, c + 1 => by
    change a * b * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, Nat.mul_add]

theorem nat_add_four_swap (a b c d : Nat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc a b (c + d), ← Nat.add_assoc b c d, Nat.add_comm b c]
  rw [Nat.add_assoc c b d, ← Nat.add_assoc a c (b + d)]

/-- Exact constructive integers as Grothendieck pairs `(pos, neg)` representing `pos - neg`. -/
structure Z where
  pos : Nat
  neg : Nat

def zAdd (x y : Z) : Z := ⟨x.pos + y.pos, x.neg + y.neg⟩
def zMul (x y : Z) : Z := ⟨x.pos * y.pos + x.neg * y.neg, x.pos * y.neg + x.neg * y.pos⟩

/-- Exact integer equality on Grothendieck pairs: `x.pos - x.neg = y.pos - y.neg`. -/
def zEq (x y : Z) : Prop := x.pos + y.neg = y.pos + x.neg


theorem zEq_trans (x y z : Z) (h1 : zEq x y) (h2 : zEq y z) : zEq x z := by
  unfold zEq at h1 h2 ⊢
  have hsum : (x.pos + y.neg) + (y.pos + z.neg) = (y.pos + x.neg) + (z.pos + y.neg) := by
    rw [h1, h2]
  have hl : (x.pos + y.neg) + (y.pos + z.neg) = (x.pos + z.neg) + (y.pos + y.neg) := by
    rw [nat_add_four_swap x.pos y.neg y.pos z.neg]
    rw [Nat.add_assoc x.pos y.pos (y.neg + z.neg), Nat.add_comm y.neg z.neg]
    rw [← Nat.add_assoc x.pos y.pos (z.neg + y.neg)]
    rw [nat_add_four_swap x.pos y.pos z.neg y.neg]
  have hr : (y.pos + x.neg) + (z.pos + y.neg) = (z.pos + x.neg) + (y.pos + y.neg) := by
    rw [nat_add_four_swap y.pos x.neg z.pos y.neg]
    rw [Nat.add_comm y.pos z.pos, nat_add_four_swap z.pos y.pos x.neg y.neg]
  rw [hl, hr] at hsum
  exact nat_add_right_cancel (y.pos + y.neg) (x.pos + z.neg) (z.pos + x.neg) hsum

theorem zEq_add (x1 x2 y1 y2 : Z) (hx : zEq x1 x2) (hy : zEq y1 y2) :
    zEq (zAdd x1 y1) (zAdd x2 y2) := by
  unfold zEq at hx hy ⊢
  change (x1.pos + y1.pos) + (x2.neg + y2.neg) = (x2.pos + y2.pos) + (x1.neg + y1.neg)
  rw [nat_add_four_swap x1.pos y1.pos x2.neg y2.neg]
  rw [nat_add_four_swap x2.pos y2.pos x1.neg y1.neg]
  rw [hx, hy]

theorem zAdd_comm (x y : Z) : zEq (zAdd x y) (zAdd y x) := by
  unfold zEq zAdd
  rw [Nat.add_comm x.pos y.pos, Nat.add_comm x.neg y.neg]

theorem zAdd_assoc (x y z : Z) : zEq (zAdd (zAdd x y) z) (zAdd x (zAdd y z)) := by
  unfold zEq zAdd
  rw [Nat.add_assoc x.pos y.pos z.pos, Nat.add_assoc x.neg y.neg z.neg]

theorem zMul_comm (x y : Z) : zEq (zMul x y) (zMul y x) := by
  unfold zEq zMul
  rw [Nat.mul_comm x.pos y.pos, Nat.mul_comm x.neg y.neg]
  rw [Nat.mul_comm x.pos y.neg, Nat.mul_comm x.neg y.pos]
  rw [Nat.add_comm (y.neg * x.pos) (y.pos * x.neg)]

theorem zMul_add (x y z : Z) : zEq (zMul x (zAdd y z)) (zAdd (zMul x y) (zMul x z)) := by
  unfold zEq zMul zAdd
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [nat_add_four_swap (x.pos * y.pos) (x.pos * z.pos) (x.neg * y.neg) (x.neg * z.neg)]
  rw [nat_add_four_swap (x.pos * y.neg) (x.pos * z.neg) (x.neg * y.pos) (x.neg * z.pos)]

theorem zEq_mul_left (x y1 y2 : Z) (hy : zEq y1 y2) : zEq (zMul x y1) (zMul x y2) := by
  unfold zEq at hy ⊢
  change (x.pos * y1.pos + x.neg * y1.neg) + (x.pos * y2.neg + x.neg * y2.pos) =
         (x.pos * y2.pos + x.neg * y2.neg) + (x.pos * y1.neg + x.neg * y1.pos)
  have h1 : x.pos * (y1.pos + y2.neg) = x.pos * (y2.pos + y1.neg) := congrArg (x.pos * ·) hy
  have h2 : x.neg * (y2.pos + y1.neg) = x.neg * (y1.pos + y2.neg) := congrArg (x.neg * ·) (Eq.symm hy)
  rw [Nat.mul_add, Nat.mul_add] at h1
  rw [Nat.mul_add, Nat.mul_add] at h2
  rw [nat_add_four_swap (x.pos * y1.pos) (x.neg * y1.neg) (x.pos * y2.neg) (x.neg * y2.pos)]
  rw [nat_add_four_swap (x.pos * y2.pos) (x.neg * y2.neg) (x.pos * y1.neg) (x.neg * y1.pos)]
  rw [Nat.add_comm (x.neg * y1.neg) (x.neg * y2.pos)]
  rw [Nat.add_comm (x.neg * y2.neg) (x.neg * y1.pos)]
  rw [h1, h2]

theorem zEq_mul (x1 x2 y1 y2 : Z) (hx : zEq x1 x2) (hy : zEq y1 y2) :
    zEq (zMul x1 y1) (zMul x2 y2) :=
  zEq_trans _ (zMul x1 y2) _ (zEq_mul_left x1 y1 y2 hy)
    (zEq_trans _ (zMul y2 x1) _ (zMul_comm x1 y2)
      (zEq_trans _ (zMul y2 x2) _ (zEq_mul_left y2 x1 x2 hx) (zMul_comm y2 x2)))

theorem zMul_assoc (x y z : Z) : zEq (zMul (zMul x y) z) (zMul x (zMul y z)) := by
  unfold zEq zMul
  have hpos :
      (x.pos * y.pos + x.neg * y.neg) * z.pos + (x.pos * y.neg + x.neg * y.pos) * z.neg =
      x.pos * (y.pos * z.pos + y.neg * z.neg) + x.neg * (y.pos * z.neg + y.neg * z.pos) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add]
    rw [nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
    rw [nat_add_four_swap (x.pos * (y.pos * z.pos)) (x.neg * (y.neg * z.pos))
                          (x.pos * (y.neg * z.neg)) (x.neg * (y.pos * z.neg))]
    rw [Nat.add_comm (x.neg * (y.neg * z.pos)) (x.neg * (y.pos * z.neg))]
  have hneg :
      (x.pos * y.pos + x.neg * y.neg) * z.neg + (x.pos * y.neg + x.neg * y.pos) * z.pos =
      x.pos * (y.pos * z.neg + y.neg * z.pos) + x.neg * (y.pos * z.pos + y.neg * z.neg) := by
    rw [nat_add_mul, nat_add_mul, Nat.mul_add, Nat.mul_add]
    rw [nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
    rw [nat_add_four_swap (x.pos * (y.pos * z.neg)) (x.neg * (y.neg * z.neg))
                          (x.pos * (y.neg * z.pos)) (x.neg * (y.pos * z.pos))]
    rw [Nat.add_comm (x.neg * (y.neg * z.neg)) (x.neg * (y.pos * z.pos))]
  rw [hpos, hneg]

/- Represent Int without quotient elimination. Equal offsets cancel in subNatNat. -/
def rep : Int → Z
  | .ofNat n => ⟨n, 0⟩
  | .negSucc n => ⟨0, n+1⟩

theorem offset (a b : Nat) : ∀ n, Int.subNatNat (a+n) (b+n) = Int.subNatNat a b
  | 0 => rfl
  | n+1 => by
    apply Eq.trans _ (offset a b n)
    change Int.subNatNat (a+n).succ (b+n).succ = _
    unfold Int.subNatNat
    rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem decode (x : Int) : Int.subNatNat (rep x).pos (rep x).neg = x := by
  cases x with
  | ofNat n =>
    change Int.subNatNat n 0 = _
    unfold Int.subNatNat
    rw [Nat.zero_sub]
    rfl
  | negSucc n => rfl

theorem sound {x y : Int} (h : zEq (rep x) (rep y)) : x = y := by
  unfold zEq at h
  exact (decode x).symm.trans (((offset _ _ (rep y).neg).symm).trans (by
    rw [h, Nat.add_comm (rep x).neg, offset, decode]))

theorem mixed : ∀ a b : Nat, zEq (rep (Int.subNatNat a b)) ⟨a,b⟩
  | 0, 0 => rfl
  | 0, b+1 => rfl
  | a+1, 0 => by
    rw [show Int.subNatNat (a+1) 0 = Int.ofNat (a+1) from decode (.ofNat (a+1))]
    rfl
  | a+1, b+1 => by
    rw [offset a b 1]
    unfold zEq
    rw [Nat.succ_add]
    exact congrArg Nat.succ (mixed a b)

theorem repAdd (x y : Int) : zEq (rep (x+y)) (zAdd (rep x) (rep y)) := by
  cases x <;> cases y <;> unfold zAdd <;> dsimp only [rep]
  · rfl
  · rw [Nat.zero_add]
    apply mixed
  · rw [Nat.zero_add]
    apply mixed
  · rw [Nat.succ_add]
    rfl

theorem repMul (x y : Int) : zEq (rep (x*y)) (zMul (rep x) (rep y)) := by
  have hn : ∀ n, rep (Int.negOfNat n) = ⟨0,n⟩ := by intro n; cases n <;> rfl
  cases x <;> cases y <;> unfold zMul <;> dsimp only [rep] <;>
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  · rfl
  · change zEq (rep (Int.negOfNat _)) _
    rw [hn]
    rfl
  · change zEq (rep (Int.negOfNat _)) _
    rw [hn]
    rfl
  · rfl

theorem addC (x y : Int) : x+y = y+x :=
  sound (zEq_trans _ _ _ (repAdd x y) (zEq_trans _ _ _ (zAdd_comm _ _) (Eq.symm (repAdd y x))))

theorem mulC (x y : Int) : x*y = y*x :=
  sound (zEq_trans _ _ _ (repMul x y) (zEq_trans _ _ _ (zMul_comm _ _) (Eq.symm (repMul y x))))

theorem addA (x y z : Int) : x+y+z = x+(y+z) :=
  sound (zEq_trans _ _ _ (repAdd _ _) (zEq_trans _ _ _
    (zEq_add _ _ _ _ (repAdd x y) rfl) (zEq_trans _ _ _ (zAdd_assoc _ _ _)
      (zEq_trans _ _ _ (zEq_add _ _ _ _ rfl (Eq.symm (repAdd y z))) (Eq.symm (repAdd _ _))))))

theorem mulA (x y z : Int) : x*y*z = x*(y*z) :=
  sound (zEq_trans _ _ _ (repMul _ _) (zEq_trans _ _ _
    (zEq_mul _ _ _ _ (repMul x y) rfl) (zEq_trans _ _ _ (zMul_assoc _ _ _)
      (zEq_trans _ _ _ (zEq_mul _ _ _ _ rfl (Eq.symm (repMul y z))) (Eq.symm (repMul _ _))))))

theorem dist (x y z : Int) : x*(y+z) = x*y+x*z :=
  sound (zEq_trans _ _ _ (repMul _ _) (zEq_trans _ _ _
    (zEq_mul _ _ _ _ rfl (repAdd y z)) (zEq_trans _ _ _ (zMul_add _ _ _)
      (zEq_trans _ _ _ (zEq_add _ _ _ _ (Eq.symm (repMul x y)) (Eq.symm (repMul x z)))
        (Eq.symm (repAdd _ _))))))

theorem inv (x : Int) : x + -x = 0 := by
  apply sound
  apply zEq_trans _ _ _ (repAdd x (-x))
  cases x with
  | ofNat n =>
    cases n
    · rfl
    · unfold zEq zAdd
      dsimp only [rep]
      rw [Nat.zero_add, Nat.zero_add]
      rfl
  | negSucc n =>
    unfold zEq zAdd
    dsimp only [rep]
    rw [Nat.zero_add, Nat.zero_add]
    rfl

theorem unitMul (x : Int) : x*1 = x := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (Nat.mul_one n)
  | negSucc n => exact congrArg Int.negOfNat (Nat.mul_one (n+1))

theorem sq (x : Int) : x^2 = x*x := by
  have h (n : Nat) : n^2 = n*n := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  cases x with
  | ofNat n => exact congrArg Int.ofNat (h n)
  | negSucc n => exact congrArg Int.ofNat (h (n+1))

theorem cube (x : Int) : x^3 = x*x*x := by
  have h (n : Nat) : n^3 = n*n*n := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  cases x with
  | ofNat n => exact congrArg Int.ofNat (h n)
  | negSucc n => exact congrArg Int.negOfNat (h (n+1))

theorem addL (x y z : Int) : x+(y+z) = y+(x+z) := by
  rw [← addA, addC x y, addA]

theorem distR (x y z : Int) : (x+y)*z = x*z+y*z := by
  rw [mulC, dist, mulC z x, mulC z y]

theorem zeroAdd (x : Int) : 0+x = x := by rw [addC, Int.add_zero]

theorem oneMul (x : Int) : 1*x = x := by rw [mulC, unitMul]

theorem cancel (x y : Int) : x+y-x = y := by
  rw [Int.sub_eq_add_neg, addC x, addA, inv, Int.add_zero]

theorem subSelf (x : Int) : x-x = 0 := inv x

theorem restore (x y : Int) : x-y+y = x := by
  rw [Int.sub_eq_add_neg, addA, addC (-y), inv, Int.add_zero]

theorem balance {x y z : Int} (h : x = z+y) : x-y = z := by
  rw [h, addC, cancel]

theorem subAdd (x y z w : Int) : (x+y)-(z+w) = (x-z)+(y-w) := by
  apply balance
  conv => rhs; rw [addA, addL (y-w), ← addA, restore, restore]

theorem mulSub (a b c : Int) : a*(b-c) = a*b-a*c := by
  exact (balance (show a*b = a*(b-c)+a*c by rw [← dist, restore])).symm

theorem subMul (a b c : Int) : (a-b)*c = a*c-b*c := by
  rw [mulC, mulSub, mulC c a, mulC c b]

theorem zeroMul (x : Int) : 0*x = 0 := by
  rw [← subSelf 1, subMul, subSelf, subSelf]

theorem mulZero (x : Int) : x*0 = 0 := by rw [mulC, zeroMul]

theorem twice (x : Int) : 2*x = x+x := by
  change (1+1)*x = _
  rw [distR, oneMul]

theorem nonnegSq (x : Int) : Int.NonNeg (x*x) := by
  cases x <;> exact .mk _

theorem nonnegSum {x y : Int} (hx : Int.NonNeg x) (hy : Int.NonNeg y) :
    Int.NonNeg (x+y) := by
  cases hx; cases hy; exact .mk _

theorem increase {x y e : Int} (h : y = x+e) (he : Int.NonNeg e) : x ≤ y := by
  change Int.NonNeg (y-x)
  rw [h, cancel]
  exact he

end Jerk
