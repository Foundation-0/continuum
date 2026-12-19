import CausalCurrents.Regime1CommutingAttractor

namespace Currents

theorem no_recovery {A B : Type} {f : A → B} {x y : A} (ne : x ≠ y)
    (e : f x = f y) : ¬ ∃ g, Function.LeftInverse g f := by
  intro h
  obtain ⟨g,hg⟩ := h
  exact ne ((hg x).symm.trans ((congrArg g e).trans (hg y)))

/-- Only additivity and cancellation are needed, even without idempotence. -/
theorem kernel_horizon {V : Type} [Add V] [OfNat V 0] (P : V → V)
    (zero : ∀ x : V, x+0=x)
    (cancel : ∀ x y z : V, x+y=x+z → y=z)
    (linear : ∀ x y, P (x+y) = P x + P y)
    (v : V) (ne : v ≠ 0) (ker : P v = 0) :
    (∀ x, P (x+v) = P x ∧ x+v ≠ x) ∧ ¬ ∃ g, Function.LeftInverse g P := by
  have h (x : V) : P (x+v) = P x ∧ x+v ≠ x := by
    constructor
    · rw [linear,ker,zero]
    · exact fun e => ne (cancel x v 0 (e.trans (zero x).symm))
  exact ⟨h,no_recovery (h v).2 (h v).1⟩

theorem projection_horizon {V : Type} [Add V] [OfNat V 0] (P : V → V)
    (zero : ∀ x : V, x+0=x)
    (cancel : ∀ x y z : V, x+y=x+z → y=z)
    (linear : ∀ x y, P (x+y) = P x + P y)
    (idem : ∀ x, P (P x) = P x)
    (v : V) (ne : v ≠ 0) (ker : P v = 0) :
    (∀ x, P (P x+v) = P x ∧ P x+v ≠ P x) ∧
    (∀ x, P (x+v) = P x ∧ x+v ≠ x) ∧ ¬ ∃ g, Function.LeftInverse g P := by
  have h := kernel_horizon P zero cancel linear v ne ker
  exact ⟨fun x => ⟨(h.1 (P x)).1.trans (idem x),(h.1 (P x)).2⟩,h⟩

theorem axis_collision (m : Mat2) (x y : Int)
    (h : m.a*x=m.b*y) (k : m.c*x=m.d*y) :
    mulVec m (x,0) = mulVec m (0,y) := by
  unfold mulVec
  dsimp only
  rw [Int.mul_zero,Int.mul_zero,Int.mul_zero,Int.mul_zero,
    Int.add_zero,Int.add_zero,za,za,h,k]

theorem singular (m : Mat2) (h : det m = 0) : ¬ Function.Injective (mulVec m) := by
  intro inj
  have e : m.a*m.d=m.b*m.c := sub_zero_eq h
  have p := inj (axis_collision m m.d m.c e (im ..))
  have r := inj (axis_collision m m.b m.a (im ..)
    ((im ..).trans (e.symm.trans (im ..))))
  have a : m.a=0 := congrArg Prod.snd r.symm
  have c : m.c=0 := congrArg Prod.snd p.symm
  have z : mulVec m (1,0) = mulVec m (0,0) := by
    unfold mulVec
    rw [a,c]
    rfl
  have impossible : (1:Int) = 0 := congrArg Prod.fst (inj z)
  exact Nat.ne_of_lt (Nat.succ_pos 0) (Int.ofNat_inj.mp impossible.symm)

def clamp : Int → Int
  | .negSucc _ => 0
  | .ofNat n => .ofNat n

theorem negative_fiber {A : Type} (x : A) (m n : Nat) (h : m ≠ n) :
    (x,Int.negSucc m) ≠ (x,Int.negSucc n) ∧
    (x,clamp (Int.negSucc m)) = (x,clamp (Int.negSucc n)) :=
  ⟨fun e => h (Int.negSucc.inj (congrArg Prod.snd e)),rfl⟩

/-- On the nonpositive cone use magnitudes, so the output coordinate
    is -max(4*x-total,0) in units of one quarter of the input unit. -/
abbrev Quad := Nat × Nat × Nat × Nat
def barrier (a b c d : Nat) : Quad :=
  let s := a+b+c+d
  (4*a-s,4*b-s,4*c-s,4*d-s)

theorem shift_sub (a b t : Nat) : a+t-(b+t) = a-b := by
  induction t with
  | zero => rfl
  | succ t ih => exact (Nat.succ_sub_succ ..).trans ih

theorem add_pair (a b c d : Nat) : a+b+(c+d) = a+c+(b+d) := by
  rw [Nat.add_assoc, ← Nat.add_assoc b, Nat.add_comm b c, Nat.add_assoc, Nat.add_assoc]

theorem barrier_fiber (a b c d t : Nat) (ht : 0 < t) :
    (a+t,b+t,c+t,d+t) ≠ (a,b,c,d) ∧
    barrier (a+t) (b+t) (c+t) (d+t) = barrier a b c d := by
  refine ⟨fun e => Nat.ne_of_lt (Nat.lt_add_of_pos_right ht) (congrArg Prod.fst e.symm),?_⟩
  have s : a+t+(b+t)+(c+t)+(d+t) = a+b+c+d+4*t := by
    rw [add_pair a t b, add_pair (a+b) (t+t) c, add_pair (a+b+c) _ d,
      Nat.mul_comm 4 t, Nat.mul_succ t 3, Nat.mul_succ t 2, Nat.mul_succ t 1, Nat.mul_one]
  unfold barrier
  dsimp only
  rw [s, Nat.mul_add, Nat.mul_add 4 b, Nat.mul_add 4 c, Nat.mul_add 4 d,
    shift_sub,shift_sub,shift_sub,shift_sub]

def gate (g : Int) (x : Vec) : Vec := (g*x.1,g*x.2)

theorem gate_zero (x : Vec) : gate 0 x = (0,0) := by
  unfold gate
  rw [iz,iz]

theorem gate_horizon (x y : Vec) (ne : x ≠ y) :
    gate 0 x = (0,0) ∧ gate 0 y = (0,0) ∧ ¬ ∃ g, Function.LeftInverse g (gate 0) :=
  ⟨gate_zero x,gate_zero y,no_recovery ne ((gate_zero x).trans (gate_zero y).symm)⟩

def proj : Mat2 := ⟨16,-12,-12,9⟩

theorem projection_example :
    det proj = 0 ∧ mul proj proj = mul (scalar 25) proj ∧
    ((25,0) : Vec) ≠ (16,-12) ∧ mulVec proj (25,0) = (400,-300) ∧
    mulVec proj (16,-12) = (400,-300) :=
  ⟨rfl,rfl,by decide,rfl,rfl⟩

theorem barrier_example :
    barrier 0 0 2 2 = (0,0,4,4) ∧ barrier 1 1 3 3 = (0,0,4,4) := ⟨rfl,rfl⟩

theorem gate_example :
    ((35,-33) : Vec) ≠ (-33,35) ∧ gate 0 (35,-33) = (0,0) ∧
    gate 0 (-33,35) = (0,0) := ⟨by decide,rfl,rfl⟩

end Currents
