import CausalGram.Geometry

/-! A denominator-free certificate for the sign of the Minkowski pairing.
No change of frame, square roots or choice of a normalized velocity. -/
namespace CausalGram
open Arithmetic

theorem spatial_square (d : Nat) (x y : Vec) :
    normSq d (vecSub x y) = normSq d x + normSq d y - 2 * dot d x y := by
  unfold normSq
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm d y x, itwo_mul]
  rw [isub_eq, isub_eq, isub_eq, isub_eq, ineg_add, ineg_neg, ineg_add]
  rw [iadd_comm (-(dot d x y)) (dot d y y), iadd_four_swap]

theorem square_balance (a b c t : Int) :
    a + b - c + ((t - a) + (t - b)) = t + t - c := by
  rw [sub_swap, sub_swap, iadd_comm (a + b), ← sub_swap, isub_self, iadd_zero]

/-- 2ts η(u,v) = |t y − s x|² + t² Q(v) + s² Q(u). -/
theorem cone_identity (d : Nat) (u v : Event) :
    (u.t * v.t) * (2 * eta d u v) =
      normSq d (vecSub (vecScale u.t v.x) (vecScale v.t u.x)) +
        ((u.t * u.t) * q d v + (v.t * v.t) * q d u) := by
  rw [spatial_square]
  unfold normSq q eta
  rw [dot_scale_left, dot_scale_right, dot_scale_left, dot_scale_right,
      dot_scale_left, dot_scale_right, dot_comm d v.x u.x]
  rw [← imul_assoc u.t u.t, ← imul_assoc v.t, ← imul_assoc u.t v.t]
  rw [imul_sub (u.t * u.t), imul_sub (v.t * v.t), imul_comm (v.t * v.t) (u.t * u.t)]
  rw [square_balance, itwo_mul, imul_add, imul_sub, sub_swap, itwo_mul,
      imul_four_swap u.t v.t u.t v.t]

theorem eta_zero_time {d : Nat} (u v : Event) (hv : 0 ≤ q d v) (ht : v.t = 0) :
    eta d u v = 0 := by
  have hz : normSq d v.x = 0 := by
    unfold normSq dot
    refine (finSum_ext d _ (fun _ => 0) ?_).trans (finSum_zero d)
    intro i hi
    rw [(causal_zero d v hv ht).2 i hi, izero_mul]
  unfold eta
  rw [ht, imul_zero, dot_zero_of_normSq_zero d u.x v.x hz, isub_self]

theorem pair_pos {d : Nat} {u v : Event} (hu : 0 < q d u) (ht : 0 < u.t)
    (hv : 0 ≤ q d v) (hs : 0 < v.t) : 0 < 2 * eta d u v := by
  apply pos_cancel (pos_mul ht hs)
  rw [cone_identity, iadd_comm, iadd_comm (u.t * u.t * q d v)]
  exact pos_add (pos_add (pos_mul (pos_mul hs hs) hu)
    (imul_nonneg_af (isq_nonneg_af u.t) hv)) (normSq_nonneg d _)

theorem q_reverse (d : Nat) (u : Event) : q d (scale (-1) u) = q d u := by
  unfold q
  rw [eta_scale, eta_sym, eta_scale, ← imul_assoc]
  exact ione_mul _

theorem neg_unit (x : Int) : (-1) * x = -x := by rw [ineg_mul, ione_mul]

/-- A future timelike observer detects every nonzero future causal ray. -/
theorem cone_test {d : Nat} {u v : Event} (hu : 0 < q d u) (ht : 0 < u.t)
    (hv : 0 ≤ q d v) : 0 < 2 * eta d u v ↔ 0 < v.t := by
  refine ⟨fun h => ?_, pair_pos hu ht hv⟩
  rcases sign_cases v.t with he | hp | hn
  · rw [eta_zero_time u v hv he, imul_zero] at h
    exact False.elim (pos_ne h rfl)
  · exact hp
  · have hq : 0 ≤ q d (scale (-1) v) := by rw [q_reverse]; exact hv
    have hs : 0 < (scale (-1) v).t := by
      change 0 < (-1) * v.t
      rw [neg_unit]
      exact hn
    have hneg := pair_pos hu ht hq hs
    rw [eta_sym, eta_scale, neg_unit, eta_sym, imul_neg] at hneg
    exact False.elim (opposite h hneg)

/-- true keeps the sign and false reverses it. -/
def orient (b : Bool) (z : Int) : Int := if b then z else -z

theorem orientation_exists {d : Nat} {u : Event} (hu : 0 < q d u) :
    ∃ b, 0 < orient b u.t := by
  rcases sign_cases u.t with he | hp | hn
  · exact False.elim (timelike_time hu he)
  · exact ⟨true, hp⟩
  · exact ⟨false, hn⟩

theorem oriented_cone {d : Nat} {u v : Event} {b : Bool} (hu : 0 < q d u)
    (hb : 0 < orient b u.t) (hv : 0 ≤ q d v) :
    0 < orient b (2 * eta d u v) ↔ 0 < v.t := by
  cases b with
  | true => exact cone_test hu hb hv
  | false =>
    have hq : 0 < q d (scale (-1) u) := by rw [q_reverse]; exact hu
    have ht : 0 < (scale (-1) u).t := by
      change 0 < (-1) * u.t
      rw [neg_unit]
      exact hb
    have h := cone_test hq ht hv
    rw [eta_scale, neg_unit, imul_neg] at h
    exact h

end CausalGram
