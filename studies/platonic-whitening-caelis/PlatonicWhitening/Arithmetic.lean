import Init

/-! Elementary integer laws with explicit dependency control. -/
namespace PlatonicWhitening
open Int (ofNat negSucc subNatNat)

theorem ac (a b : Int) : a + b = b + a := by
  cases a <;> cases b
  · exact congrArg ofNat (Nat.add_comm ..)
  · rfl
  · rfl
  · exact congrArg (fun n => negSucc n.succ) (Nat.add_comm ..)

theorem ds (m n : Nat) : subNatNat m.succ n.succ = subNatNat m n := by
  unfold subNatNat
  rw [Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

theorem dz (n : Nat) : subNatNat n 0 = ofNat n := by
  unfold subNatNat
  rw [Nat.zero_sub]
  rfl

theorem zd (n : Nat) : subNatNat 0 n = -ofNat n := by
  cases n <;> rfl

theorem shift (a b c : Nat) :
    subNatNat a b + ofNat c = subNatNat (a+c) b := by
  induction a generalizing b with
  | zero =>
    rw [Nat.zero_add]
    cases b with
    | zero => rw [dz, dz, ac]; exact Int.add_zero _
    | succ b => rfl
  | succ a ih =>
    cases b with
    | zero => rw [dz, dz]; rfl
    | succ b => rw [ds, ih, Nat.succ_add, ds]

theorem dn (a b : Nat) : -subNatNat a b = subNatNat b a := by
  induction a generalizing b with
  | zero => rw [zd, Int.neg_neg, dz]
  | succ a ih =>
    cases b with
    | zero => rw [dz, zd]
    | succ b => rw [ds, ds, ih]

theorem negAdd (x y : Int) : -(x+y) = -x + -y := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      cases a <;> cases b
      · rfl
      · rw [ac (ofNat 0), ac (-ofNat 0)]; rfl
      · rfl
      · rename_i i j
        change negSucc (i.succ+j) = negSucc (i+j).succ
        rw [Nat.succ_add]
    | negSucc b =>
      change -subNatNat a b.succ = _
      rw [dn]
      cases a
      · rw [dz, ac]; exact (Int.add_zero _).symm
      · rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      change -subNatNat b a.succ = _
      rw [dn]
      cases b
      · rw [dz]; exact (Int.add_zero _).symm
      · rfl
    | negSucc b =>
      change ofNat (a+b).succ.succ = ofNat (a.succ+b.succ)
      rw [Nat.succ_add]; rfl

theorem shiftNeg (a b c : Nat) :
    subNatNat a b + -ofNat c = subNatNat a (b+c) := by
  rw [← Int.neg_neg (subNatNat a b + _), negAdd, dn, Int.neg_neg, shift, dn]

theorem diffAdd (a b c d : Nat) :
    subNatNat a b + subNatNat c d = subNatNat (a+c) (b+d) := by
  induction c generalizing d with
  | zero => rw [zd, shiftNeg, Nat.add_zero]
  | succ c ih =>
    cases d with
    | zero => rw [dz, shift]; rfl
    | succ d => rw [ds, ih]; exact (ds _ _).symm

theorem reprDiff (x : Int) : ∃ a b, x = subNatNat a b := by
  cases x with
  | ofNat n => exact ⟨n,0,(dz n).symm⟩
  | negSucc n => exact ⟨0,n.succ,rfl⟩

theorem aa (x y z : Int) : x+y+z = x+(y+z) := by
  obtain ⟨a,b,rfl⟩ := reprDiff x
  obtain ⟨c,d,rfl⟩ := reprDiff y
  obtain ⟨e,f,rfl⟩ := reprDiff z
  rw [diffAdd, diffAdd, diffAdd, diffAdd, Nat.add_assoc, Nat.add_assoc]

theorem az (x : Int) : 0+x = x := (ac ..).trans (Int.add_zero _)

theorem cancel (x : Int) : x + -x = 0 := by
  have h (n : Nat) : subNatNat n n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [ds, ih]
  cases x with
  | ofNat n => cases n with
    | zero => rfl
    | succ n => exact h _
  | negSucc n => exact h _

theorem mc (x y : Int) : x*y = y*x := by
  cases x <;> cases y
  · exact congrArg ofNat (Nat.mul_comm ..)
  · exact congrArg Int.negOfNat (Nat.mul_comm ..)
  · exact congrArg Int.negOfNat (Nat.mul_comm ..)
  · exact congrArg ofNat (Nat.mul_comm ..)

theorem mz (x : Int) : 0*x = 0 := (mc ..).trans (Int.mul_zero _)

theorem mn (x y : Int) : x * -y = -(x*y) := by
  cases y with
  | ofNat n =>
    cases n with
    | zero => change x*0 = -(x*0); rw [Int.mul_zero]; rfl
    | succ n =>
      cases x with
      | ofNat m => rfl
      | negSucc m => exact (Int.neg_neg (ofNat (m.succ*n.succ))).symm
  | negSucc n =>
    cases x with
    | ofNat m => exact (Int.neg_neg (ofNat (m*n.succ))).symm
    | negSucc m => rfl

theorem nm (x y : Int) : -x * y = -(x*y) := by rw [mc, mn, mc]

theorem natDistrib (a b c : Nat) : (a+b)*c = a*c+b*c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_succ, Nat.add_assoc,
      Nat.add_left_comm (b*c), Nat.add_assoc]

theorem natAssoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ, ih, Nat.mul_succ, Nat.mul_comm a (b*c+b), natDistrib,
      Nat.mul_comm (b*c), Nat.mul_comm b a]

theorem diffMul (a b c : Nat) : subNatNat a b * ofNat c = subNatNat (a*c) (b*c) := by
  induction a generalizing b with
  | zero => rw [zd, nm, Nat.zero_mul, zd]; rfl
  | succ a ih =>
    cases b with
    | zero => rw [dz, Nat.zero_mul, dz]; rfl
    | succ b =>
      rw [ds, ih, Nat.succ_mul, Nat.succ_mul]
      generalize a*c = u
      generalize b*c = v
      exact (show ∀ k, subNatNat u v = subNatNat (u+k) (v+k) from by
        intro k
        induction k with
        | zero => rfl
        | succ k hk => exact hk.trans (ds _ _).symm) c

theorem am (x y z : Int) : (x+y)*z = x*z + y*z := by
  have h (c : Nat) : (x+y)*ofNat c = x*ofNat c + y*ofNat c := by
    obtain ⟨a,b,rfl⟩ := reprDiff x
    obtain ⟨d,e,rfl⟩ := reprDiff y
    rw [diffAdd, diffMul, natDistrib, natDistrib, diffMul, diffMul, diffAdd]
  cases z with
  | ofNat n => exact h n
  | negSucc n => rw [show negSucc n = -ofNat n.succ from rfl, mn, h n.succ, negAdd, mn, mn]

theorem ma (x y z : Int) : x*(y+z) = x*y+x*z := by rw [mc, am, mc y, mc z]

theorem mm (x y z : Int) : x*y*z = x*(y*z) := by
  have h (a b c : Nat) : ofNat a * ofNat b * ofNat c = ofNat a * (ofNat b * ofNat c) :=
    congrArg ofNat (natAssoc ..)
  cases x <;> cases y <;> cases z <;>
    try simp only [Int.negSucc_eq, nm, mn, Int.neg_neg]
  all_goals first | exact h _ _ _ | exact congrArg Neg.neg (h _ _ _)

theorem mo (x : Int) : x*1 = x := by
  cases x with
  | ofNat n => exact congrArg ofNat (Nat.mul_one _)
  | negSucc n => rw [Int.negSucc_eq, nm]; exact congrArg Neg.neg (congrArg ofNat (Nat.mul_one _))

theorem om (x : Int) : 1*x = x := (mc ..).trans (mo _)

theorem alc (x y z : Int) : x+(y+z) = y+(x+z) := by rw [← aa, ac x, aa]
theorem mlc (x y z : Int) : x*(y*z) = y*(x*z) := by rw [← mm, mc x, mm]

theorem ofSubZero {x y : Int} (h : x + -y = 0) : x = y := by
  have e := congrArg (· + y) h
  rw [aa, ac (-y), cancel, Int.add_zero, az] at e
  exact e

/- Accumulate positive and negative summands separately before AC sorting. -/
def collect (x p n : Int) := x + (p + -n)

theorem pushPos (x y p n : Int) : collect (x+y) p n = collect y (x+p) n := by
  unfold collect
  rw [aa, alc x y, aa]

theorem pushNeg (x y p n : Int) : collect (-x+y) p n = collect y p (x+n) := by
  unfold collect
  rw [aa, alc (-x) y, alc (-x) p, negAdd]

theorem start {x y : Int} (h : collect (x + -y + 0) 0 0 = 0) : x = y := by
  unfold collect at h
  rw [Int.neg_zero, Int.add_zero, Int.add_zero, Int.add_zero] at h
  exact ofSubZero h

theorem finish (x y : Int) : collect 0 x y = x + -y := az _

theorem two : (2 : Int) = 1+1 := rfl

def NN (x : Int) := ∃ n, x = ofNat n

theorem nnAdd {x y : Int} (hx : NN x) (hy : NN y) : NN (x+y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m+n,rfl⟩

theorem nnMul {x y : Int} (hx : NN x) (hy : NN y) : NN (x*y) := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  exact ⟨m*n,rfl⟩

theorem nnSq (x : Int) : NN (x*x) := by
  cases x with
  | ofNat n => exact ⟨n*n,rfl⟩
  | negSucc n => exact ⟨n.succ*n.succ,rfl⟩

theorem nzMul {x y : Int} (hx : x ≠ 0) (hy : y ≠ 0) : x*y ≠ 0 := by
  have h (a b : Nat) : ofNat (a.succ*b.succ) ≠ 0 :=
    Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)))
  have hn (a b : Nat) : -ofNat (a.succ*b.succ) ≠ 0 :=
    fun e => h a b (Int.neg_inj.mp e)
  cases x with
  | ofNat a =>
    cases a with
    | zero => exact (hx rfl).elim
    | succ a =>
      cases y with
      | ofNat b => cases b with
        | zero => exact (hy rfl).elim
        | succ b => exact h a b
      | negSucc b => exact hn a b
  | negSucc a =>
    cases y with
    | ofNat b => cases b with
      | zero => exact (hy rfl).elim
      | succ b => exact hn a b
    | negSucc b => exact h a b

theorem cancelMul {s x y : Int} (hs : s ≠ 0) (e : s*x = s*y) : x = y := by
  apply ofSubZero
  match decEq (x + -y) 0 with
  | isTrue h => exact h
  | isFalse h => exact (nzMul hs h (by rw [ma, mn, e, cancel])).elim

theorem zeroParts {x y : Int} (hx : NN x) (hy : NN y) (h : x+y = 0) :
    x = 0 ∧ y = 0 := by
  obtain ⟨m,rfl⟩ := hx
  obtain ⟨n,rfl⟩ := hy
  have e : m+n = 0 := Int.ofNat.inj h
  exact ⟨congrArg ofNat (Nat.eq_zero_of_add_eq_zero_left ((Nat.add_comm n m).trans e)),
    congrArg ofNat (Nat.eq_zero_of_add_eq_zero_left e)⟩

theorem positive {x : Int} (hx : NN x) (h : x ≠ 0) : 0 < x := by
  obtain ⟨n,rfl⟩ := hx
  cases n with
  | zero => exact (h rfl).elim
  | succ n =>
    change Int.NonNeg (subNatNat n.succ 1)
    rw [ds, dz]
    exact .mk _

theorem negative {x : Int} (hx : NN x) (h : x ≠ 0) : -x < 0 := by
  change Int.NonNeg (0 + -(-x+1))
  rw [az, negAdd, Int.neg_neg]
  exact positive hx h

end PlatonicWhitening
