import CausalGram.Moments

/-! A sparse timelike probe. In particular, the data need not contain a
timelike edge. One visible null edge and a third event suffice. -/
namespace CausalGram
open Arithmetic
variable {ι : Type}

def triangle (a b k : ι) (l c : Int) : Weights ι :=
  [(l, b), (c, k), (-(l + c), a)]

theorem balanced (a b k : ι) (l c : Int) : mass (triangle a b k l c) = 0 := by
  change l * 1 + (c * 1 + (-(l + c) * 1 + 0)) = 0
  rw [iadd_zero, imul_one, imul_one, imul_one, ← iadd_assoc, iadd_neg_right]

theorem triangle_pairing (d : Nat) (X : ι → Event) (a b k : ι) (l c : Int) (v : Event) :
    eta d (moment X (triangle a b k l c)) v =
      l * eta d (diff (X b) (X a)) v + c * eta d (diff (X k) (X a)) v := by
  rw [← integrated_pairing, eta_diff, eta_diff]
  unfold triangle
  rw [integral, integral, integral, integral, iadd_zero, ineg_mul, iadd_mul,
      ← iadd_assoc, imul_sub, imul_sub, sub_swap]
  rfl

theorem triangle_square (d : Nat) (X : ι → Event) (a b k : ι) (l c : Int) :
    q d (moment X (triangle a b k l c)) =
      l * l * intervals d X a b + c * c * intervals d X a k +
      l * c * (2 * eta d (diff (X b) (X a)) (diff (X k) (X a))) := by
  unfold intervals q
  rw [triangle_pairing, eta_sym d (diff (X b) (X a)) (moment X _),
      eta_sym d (diff (X k) (X a)) (moment X _), triangle_pairing, triangle_pairing,
      eta_sym d (diff (X k) (X a)) (diff (X b) (X a)), imul_add, imul_add]
  rw [← imul_assoc l l, ← imul_assoc l c, ← imul_assoc c l, ← imul_assoc c c, imul_comm c l]
  rw [iadd_comm (l * c * _) (c * c * _), iadd_four_swap, itwo_mul, imul_add]

theorem cancel_base (d : Nat) (u v z p : Event) :
    eta d (diff (diff v z) (diff u z)) p = eta d (diff v u) p := by
  rw [eta_diff, eta_diff, eta_diff, sub_sub, isub_self, eta_diff]
  exact iadd_zero _

theorem polar (d : Nat) (X : ι → Event) (a b k : ι) :
    intervals d X a b + intervals d X a k - intervals d X b k =
      2 * eta d (diff (X b) (X a)) (diff (X k) (X a)) := by
  have h := q_diff d (diff (X k) (X a)) (diff (X b) (X a))
  unfold q at h
  rw [cancel_base, eta_sym d (diff (X k) (X b)), cancel_base,
      eta_sym d (diff (X k) (X a)) (diff (X b) (X a)), iadd_comm] at h
  unfold intervals q
  rw [h, isub_eq, isub_eq, ineg_add, ineg_neg, ← iadd_assoc, iadd_neg_right, izero_add]

def synthetic (D : Table ι) (a b k : ι) : Weights ι :=
  triangle a b k (1 - D a k) (D a k - D b k)

theorem synthesis_identity (s c : Int) : c * c * s + (1 - s) * c * c = c * c := by
  rw [imul_assoc (1 - s), isub_mul, ione_mul, imul_comm s, iadd_comm, sub_cancel]

/-- This is an equality even when the rows coincide at k. -/
theorem synthetic_square {d : Nat} {X : ι → Event} {a b : ι}
    (h : intervals d X a b = 0) (k : ι) :
    q d (moment X (synthetic (intervals d X) a b k)) =
      (intervals d X a k - intervals d X b k) * (intervals d X a k - intervals d X b k) := by
  unfold synthetic
  rw [triangle_square, ← polar, h, imul_zero, izero_add, izero_add, synthesis_identity]

/-- Use the directed chord itself when timelike, and the three-event
construction otherwise. Both branches depend only on interval data. -/
def probe (D : Table ι) (a b k : ι) : Weights ι :=
  if D a b = 0 then synthetic D a b k else triangle a b k 1 0

theorem probe_mass (D : Table ι) (a b k : ι) : mass (probe D a b k) = 0 := by
  unfold probe
  split
  · exact balanced _ _ _ _ _
  · exact balanced _ _ _ _ _

theorem probe_timelike {d : Nat} {X : ι → Event} {a b k : ι}
    (h : 0 ≤ intervals d X a b) (hg : intervals d X a k ≠ intervals d X b k) :
    0 < tau (intervals d X) (probe (intervals d X) a b k) := by
  rw [tau_eq d X (probe_mass _ _ _ _)]
  apply pos_mul pos_two
  unfold probe
  split
  · rename_i hz
    rw [synthetic_square hz]
    exact pos_sq (fun e => hg (isub_eq_zero_iff.mp e))
  · rename_i hn
    rw [triangle_square, izero_mul, izero_mul, imul_zero, izero_mul, iadd_zero, iadd_zero,
        ione_mul, ione_mul]
    exact (int_zero_or_pos_of_nonneg h).resolve_left hn

end CausalGram
