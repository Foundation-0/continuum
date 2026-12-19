import CausalCurrents.Arithmetic

namespace Currents

theorem scalar_order (c : Int) (q : Mat2) : mul q (scalar c) = mul (scalar c) q := by
  unfold scalar
  rw [left_diag, right_diag]

theorem scalar_comm (c : Int) (q : Mat2) : comm q (scalar c) = 0 := by
  unfold comm
  rw [scalar_order]
  unfold sub
  rw [self_sub, self_sub, self_sub, self_sub]
  rfl

theorem scalar_null (c : Int) (q : Mat2) : frobSq (comm q (scalar c)) = 0 := by
  rw [scalar_comm]
  rfl

/-- Inputs x/s and a/s. Output x/(x+a). -/
def pulse (a x : Nat) : Frac := ⟨x,x+a⟩
def pulseDiag (a u v : Nat) := (pulse a u, pulse a v)

theorem pulse_fixed (a b s : Nat) (scale : b+a=s) :
    pulseDiag a b b = (⟨b,s⟩,⟨b,s⟩) := by
  rw [← scale]
  rfl

theorem fixed_iff (a x s : Nat) (p : 0 < x) :
    (pulse a x).eq ⟨x,s⟩ ↔ x+a=s := by
  change x*s=x*(x+a) ↔ _
  exact ⟨fun h => (Nat.eq_of_mul_eq_mul_left p h).symm,
    fun h => congrArg (x * ·) h.symm⟩

/-- The reciprocal update is affine. A positive reciprocal gap h/(xy)
    is multiplied by a/s, including below the fixed point. -/
def update (a s : Nat) (x : Frac) : Frac := ⟨x.n*s,x.n*s+a*x.d⟩

theorem reciprocal_step (a s : Nat) (x y : Frac) (h : Nat)
    (e : x.d*y.n = y.d*x.n+h) :
    (update a s x).d * (update a s y).n =
      (update a s y).d * (update a s x).n + a*h*s := by
  unfold update
  dsimp only
  rw [dist,dist (y.n*s), Nat.mul_comm (y.n*s) (x.n*s),
    ← assoc (a*x.d), ← assoc (a*y.d), assoc a x.d, assoc a y.d, e,
    Nat.mul_add a, dist, Nat.add_assoc]

theorem reciprocal_contracts (a s u v h : Nat) (small : a < s)
    (hu : 0 < u) (hv : 0 < v) (hh : 0 < h) :
    Frac.lt ⟨a*h*s,(u*s)*(v*s)⟩ ⟨h,u*v⟩ := by
  change a*h*s*(u*v) < h*(u*s*(v*s))
  rw [regroup u, Nat.mul_comm (u*v), ← assoc h, ← assoc h s, Nat.mul_comm h s]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right small hh) (Nat.lt_of_le_of_lt (Nat.zero_le _) small))
    (Nat.mul_pos hu hv)

theorem pulse_positive (a x : Nat) (hx : 0 < x) : (pulse a x).pos :=
  ⟨hx,Nat.add_pos_left hx a⟩

theorem remove_left (m h : Nat) : m+h-m=h := by
  induction m with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ m ih => rw [Nat.succ_add, Nat.succ_sub_succ, ih]

theorem remove_right (m h : Nat) : m-(m+h)=0 := by
  induction m with
  | zero => rw [Nat.zero_add, Nat.zero_sub]
  | succ m ih => rw [Nat.succ_add, Nat.succ_sub_succ, ih]

/-- The larger coordinate is (v+h)/s. Either labeling is allowed. -/
def gap (x y : Frac) : Frac := ⟨x.n*y.d-y.n*x.d, x.d*y.d⟩

theorem cross_gap (a v h : Nat) :
    (v+h)*(v+a) = v*(v+h+a)+a*h := by
  rw [Nat.mul_add, Nat.mul_add v (v+h), Nat.mul_comm (v+h) v, dist,
    Nat.mul_comm h a, Nat.add_assoc]

theorem pulse_gap (a v h : Nat) :
    gap (pulse a (v+h)) (pulse a v) = ⟨a*h,(v+h+a)*(v+a)⟩ := by
  unfold gap pulse
  dsimp only
  rw [cross_gap, remove_left]

theorem contraction_iff (a v h s : Nat) (hh : 0 < h) :
    (gap (pulse a (v+h)) (pulse a v)).lt ⟨h,s⟩ ↔ a*s < (v+h+a)*(v+a) := by
  rw [pulse_gap]
  change a*h*s < h*((v+h+a)*(v+a)) ↔ _
  rw [swap, Nat.mul_comm h]
  exact ⟨reflect_lt, fun e => Nat.mul_lt_mul_of_pos_right e hh⟩

theorem above_fixed (a v h s : Nat) (hv : 0 < v) (hs : 0 < s)
    (bound : s ≤ v+a) : a*s < (v+h+a)*(v+a) :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    (Nat.lt_add_of_pos_left (Nat.add_pos_left hv h)) hs)
    (Nat.mul_le_mul_left _ bound)

theorem expansion_example :
    Frac.lt ⟨1,10⟩ (gap (pulse 5 2) (pulse 5 1)) ∧
    Frac.eq (gap (pulse 5 2) (pulse 5 1)) ⟨5,42⟩ := by
  exact ⟨by unfold Frac.lt; decide, rfl⟩

theorem pos_diff (m h : Nat) :
    Int.ofNat (m+h) - Int.ofNat m = Int.ofNat h := by
  cases m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m =>
    change Int.subNatNat (m.succ+h) m.succ = _
    unfold Int.subNatNat
    rw [remove_right, remove_left]

theorem neg_diff (m h : Nat) :
    Int.ofNat m - Int.ofNat (m+h) = -Int.ofNat h := by
  cases h with
  | zero => exact self_sub _
  | succ h =>
    change Int.subNatNat m (m+h.succ) = _
    unfold Int.subNatNat
    rw [remove_left]
    rfl

theorem neg_sub (m n : Nat) :
    -Int.ofNat m - -Int.ofNat n = Int.ofNat n - Int.ofNat m := by
  rw [Int.sub_eq_add_neg, Int.neg_neg, Int.sub_eq_add_neg]
  cases m with
  | zero => exact za _
  | succ m => rfl

theorem sq_neg_nat (m : Nat) : (-Int.ofNat m)*(-Int.ofNat m) = Int.ofNat (m*m) := by
  cases m <;> rfl

theorem entry_sq (k : Int) (v h : Nat) :
    let x := k*Int.ofNat (v+h)
    let y := k*Int.ofNat v
    let t := k.natAbs*k.natAbs*(h*h)
    (x-y)*(x-y) = Int.ofNat t ∧ (y-x)*(y-x) = Int.ofNat t := by
  dsimp only
  rw [regroup]
  cases k with
  | ofNat k =>
    change (Int.ofNat (k*(v+h)) - Int.ofNat (k*v)) * _ = _ ∧
      (Int.ofNat (k*v) - Int.ofNat (k*(v+h))) * _ = _
    rw [Nat.mul_add]
    constructor
    · rw [pos_diff]
      change _ * (Int.ofNat (k*(v+h)) - Int.ofNat (k*v)) = _
      rw [Nat.mul_add, pos_diff]
      rfl
    · rw [neg_diff]
      change _ * (Int.ofNat (k*v) - Int.ofNat (k*(v+h))) = _
      rw [Nat.mul_add, neg_diff, sq_neg_nat]
      rfl
  | negSucc k =>
    let m := k+1
    let x := -Int.ofNat (m*(v+h))
    let y := -Int.ofNat (m*v)
    change (x-y)*(x-y) = Int.ofNat (m*h*(m*h)) ∧ (y-x)*(y-x) = _
    unfold x y
    rw [Nat.mul_add, neg_sub, neg_sub, pos_diff, neg_diff, sq_neg_nat]
    exact ⟨rfl,rfl⟩

def weight (q : Mat2) := q.b.natAbs*q.b.natAbs + q.c.natAbs*q.c.natAbs

theorem comm_formula (q : Mat2) (v h : Nat) :
    frobSq (comm q (diag (Int.ofNat (v+h)) (Int.ofNat v))) =
      Int.ofNat (weight q * (h*h)) := by
  unfold comm
  rw [left_diag, right_diag]
  unfold frobSq sub weight
  dsimp only
  rw [self_sub, self_sub, (entry_sq q.b v h).2, (entry_sq q.c v h).1,
    Int.mul_zero, za, Int.add_zero, dist]
  rfl

def current (q : Mat2) (g : Frac) : Frac := ⟨weight q*g.sq.n,g.sq.d⟩

theorem abs_pos {k : Int} (p : k ≠ 0) : 0 < k.natAbs := by
  cases k with
  | negSucc n => exact Nat.succ_pos n
  | ofNat n => exact Nat.pos_of_ne_zero (fun e => p (congrArg Int.ofNat e))

theorem weight_pos {q : Mat2} (p : mixes q) : 0 < weight q := by
  cases p with
  | inl e => exact Nat.add_pos_left (Nat.mul_pos (abs_pos e) (abs_pos e)) _
  | inr e => exact Nat.add_pos_right _ (Nat.mul_pos (abs_pos e) (abs_pos e))

theorem current_contracts (q : Mat2) (mix : mixes q) (a v h s : Nat)
    (hh : 0 < h) (bound : a*s < (v+h+a)*(v+a)) :
    (current q (gap (pulse a (v+h)) (pulse a v))).lt (current q ⟨h,s⟩) := by
  unfold current Frac.lt
  dsimp only
  rw [assoc, assoc (weight q)]
  exact Nat.mul_lt_mul_of_pos_left (square_lt ((contraction_iff a v h s hh).mpr bound))
    (weight_pos mix)

/-- The numerator of the actual commutator after putting both updated
    coordinates over their product denominator. -/
theorem pulse_current (q : Mat2) (a v h : Nat) :
    let u := v+h
    let g := gap (pulse a u) (pulse a v)
    frobSq (comm q (diag (Int.ofNat (u*(v+a))) (Int.ofNat (v*(u+a))))) =
      Int.ofNat (current q g).n := by
  dsimp only
  rw [pulse_gap, cross_gap, comm_formula]
  rfl

theorem ordered_contracts (q : Mat2) (mix : mixes q) (a u v s : Nat)
    (hu : v < u) (bound : a*s < (u+a)*(v+a)) :
    (gap (pulse a u) (pulse a v)).lt ⟨u-v,s⟩ ∧
    (current q (gap (pulse a u) (pulse a v))).lt (current q ⟨u-v,s⟩) := by
  obtain ⟨h,e⟩ := Nat.le.dest (Nat.le_of_lt hu)
  rw [← e,remove_left]
  rw [← e] at bound hu
  have hh : 0 < h := Nat.lt_of_add_lt_add_left hu
  exact ⟨(contraction_iff a v h s hh).mpr bound, current_contracts q mix a v h s hh bound⟩

def rotation : Mat2 := ⟨3,-4,4,3⟩
theorem current_expands :
    isOrthogonalScaled rotation 5 ∧
    (current rotation ⟨1,10⟩).lt (current rotation (gap (pulse 5 2) (pulse 5 1))) :=
  ⟨rfl,by unfold Frac.lt; decide⟩

def step := update 3 20
def orbit (x : Nat) : Nat → Frac
  | 0 => ⟨x,1⟩
  | n+1 => step (orbit x n)

def traceSq (n : Nat) : Frac :=
  let g := current rotation (gap (orbit 100 n) (orbit 1 n))
  ⟨g.n,25*g.d⟩

theorem trace_decreases :
    (traceSq 1).lt (traceSq 0) ∧ (traceSq 2).lt (traceSq 1) ∧
    (traceSq 3).lt (traceSq 2) ∧ (traceSq 4).lt (traceSq 3) ∧
    (traceSq 5).lt (traceSq 4) := by
  unfold Frac.lt
  decide

theorem five_pulses :
    isOrthogonalScaled rotation 5 ∧
    (traceSq 0).eq ⟨313632,25⟩ ∧
    (traceSq 5).eq ⟨7585651084492800000000,2008394004806202552975962273881⟩ ∧
    3321516486847 * (traceSq 5).n * (traceSq 0).d < (traceSq 0).n * (traceSq 5).d ∧
    frobSq (comm rotation (scalar 17)) = 0 := by
  refine ⟨rfl, rfl, rfl, ?_, scalar_null ..⟩
  decide

end Currents
