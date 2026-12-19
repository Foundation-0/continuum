import CausalGram.Arithmetic

/-! Minkowski space in 1+d dimensions, with the time-positive convention.
The spatial vector uses only entries i < d. All displacements are dimensionless. -/
namespace CausalGram
open Arithmetic

theorem pos_ne {x : Int} (h : 0 < x) : x ≠ 0 := by
  intro e
  rw [e] at h
  change Int.NonNeg (.negSucc 0) at h
  cases h

theorem sign_cases (x : Int) : x = 0 ∨ 0 < x ∨ 0 < -x := by
  have p (n : Nat) : 0 < Int.ofNat (n + 1) := by
    apply (izdiff_le_iff_nonneg 1 _).2
    exact ⟨n, by rw [Nat.add_comm n 1]; rfl⟩
  cases x with
  | ofNat n =>
    cases n with
    | zero => exact .inl rfl
    | succ n => exact .inr (.inl (p n))
  | negSucc n => exact .inr (.inr (p n))

theorem nonneg_of_pos {x : Int} (h : 0 < x) : 0 ≤ x :=
  ile_trans_af (show (0 : Int) ≤ 1 from Int.NonNeg.mk 1) h

theorem pos_add {x y : Int} (hx : 0 < x) (hy : 0 ≤ y) : 0 < x + y := by
  have h : (1 : Int) + 0 ≤ x + y := iadd_le_iadd_af hx hy
  rw [iadd_zero] at h
  exact h

theorem pos_mul {x y : Int} (hx : 0 < x) (hy : 0 < y) : 0 < x * y :=
  int_mul_pos_of_pos hx hy

theorem pos_cancel {x y : Int} (hx : 0 < x) (h : 0 < x * y) : 0 < y := by
  have hy := int_nonneg_of_mul_pos_left hx (nonneg_of_pos h)
  cases int_zero_or_pos_of_nonneg hy with
  | inl he => exact False.elim (pos_ne h (by rw [he, imul_zero]))
  | inr hp => exact hp

theorem pos_sq {x : Int} (h : x ≠ 0) : 0 < x * x := by
  cases int_zero_or_pos_of_nonneg (isq_nonneg_af x) with
  | inl he => exact False.elim (h (int_eq_zero_of_sq_zero he))
  | inr hp => exact hp

theorem pos_two : (0 : Int) < 2 := Int.NonNeg.mk 1

theorem opposite {x : Int} (h : 0 < x) (hn : 0 < -x) : False :=
  pos_ne (pos_add h (nonneg_of_pos hn)) (iadd_neg_right x)

theorem sub_swap (a b c e : Int) : (a - b) + (c - e) = (a + c) - (b + e) := by
  rw [isub_eq, isub_eq, isub_eq, ineg_add, iadd_four_swap]

theorem sub_sub (a b c e : Int) : (a - b) - (c - e) = (a - c) - (b - e) := by
  rw [isub_eq, isub_eq, isub_eq, ineg_add, iadd_four_swap]
  exact congrArg (fun t => a - c + t) (ineg_add b (-e)).symm

theorem sub_cancel (a b : Int) : a - b + b = a := by
  rw [isub_eq, iadd_assoc, iadd_neg_left, iadd_zero]

structure Event where
  t : Int
  x : Vec

def add (u v : Event) : Event := ⟨u.t + v.t, vecAdd u.x v.x⟩
def diff (v u : Event) : Event := ⟨v.t - u.t, vecSub v.x u.x⟩
def scale (k : Int) (u : Event) : Event := ⟨k * u.t, vecScale k u.x⟩
def origin : Event := ⟨0, fun _ => 0⟩
def eta (d : Nat) (u v : Event) : Int := u.t * v.t - dot d u.x v.x
def q (d : Nat) (v : Event) : Int := eta d v v

/-- Strict causal order includes nonzero lightlike displacements. -/
def Future (d : Nat) (v : Event) : Prop := 0 ≤ q d v ∧ 0 < v.t

def ZeroAt (d : Nat) (v : Event) : Prop :=
  v.t = 0 ∧ ∀ i, i < d → v.x i = 0

theorem eta_sym (d : Nat) (u v : Event) : eta d u v = eta d v u := by
  unfold eta
  rw [imul_comm, dot_comm]

theorem eta_origin (d : Nat) (v : Event) : eta d origin v = 0 := by
  have hz : normSq d origin.x = 0 := by
    unfold normSq dot
    exact (finSum_ext d _ (fun _ => 0) (fun _ _ => rfl)).trans (finSum_zero d)
  unfold eta
  rw [dot_comm, dot_zero_of_normSq_zero d v.x origin.x hz]
  exact (isub_eq_zero_iff.mpr (izero_mul v.t))

theorem eta_add (d : Nat) (u v z : Event) :
    eta d (add u v) z = eta d u z + eta d v z := by
  unfold eta add
  rw [dot_add_left, iadd_mul, sub_swap]

theorem eta_diff (d : Nat) (u v z : Event) :
    eta d (diff u v) z = eta d u z - eta d v z := by
  unfold eta diff
  rw [dot_sub_left, isub_mul, sub_sub]

theorem eta_scale (d : Nat) (k : Int) (u v : Event) :
    eta d (scale k u) v = k * eta d u v := by
  unfold eta scale
  rw [dot_scale_left, imul_assoc, imul_sub]

theorem q_diff (d : Nat) (v u : Event) :
    q d (diff v u) = q d v + q d u - 2 * eta d v u := by
  unfold q
  rw [eta_diff, eta_sym d v (diff v u), eta_sym d u (diff v u), eta_diff, eta_diff,
      eta_sym d u v, itwo_mul]
  rw [isub_eq, isub_eq, isub_eq, isub_eq, ineg_add, ineg_neg, ineg_add]
  rw [iadd_comm (-(eta d v u)) (eta d u u), iadd_four_swap]

theorem causal_zero (d : Nat) (v : Event) (hv : 0 ≤ q d v) (ht : v.t = 0) :
    ZeroAt d v := by
  have h : q d v + normSq d v.x = 0 := by
    unfold q eta normSq
    rw [sub_cancel, ht, izero_mul]
  exact ⟨ht, normSq_zero_entry d v.x
    (int_eq_zero_of_add_nonneg hv (normSq_nonneg d v.x) h).2⟩

theorem timelike_time {d : Nat} {v : Event} (hv : 0 < q d v) : v.t ≠ 0 := by
  intro ht
  have h := pos_add hv (normSq_nonneg d v.x)
  unfold q eta normSq at h
  rw [sub_cancel, ht, izero_mul] at h
  exact pos_ne h rfl

end CausalGram
