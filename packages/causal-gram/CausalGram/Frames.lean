import CausalGram.Cone

/-! Lorentz symmetry with positive scale, so a rational frame change may
be represented by an integer matrix after clearing denominators. -/
namespace CausalGram
open Arithmetic

def Conformal (d e : Nat) (F : Event → Event) (k : Int) : Prop :=
  ∀ u v, eta e (F u) (F v) = k * eta d u v

theorem frame_interval {d e : Nat} {F : Event → Event} {k : Int}
    (h : Conformal d e F k) (u v : Event) :
    q e (diff (F v) (F u)) = k * q d (diff v u) := by
  rw [q_diff, q_diff]
  unfold q
  rw [h, h, h, imul_sub k, imul_add, ← imul_assoc 2, imul_comm 2, imul_assoc k 2]

theorem frame_pairing {d e : Nat} {F : Event → Event} {k : Int}
    (h : Conformal d e F k) (p u v : Event) :
    2 * eta e (F p) (diff (F v) (F u)) = k * (2 * eta d p (diff v u)) := by
  rw [eta_sym, eta_diff, h, h, ← imul_sub, ← eta_diff, eta_sym d, ← imul_assoc,
      imul_comm 2, imul_assoc]

/-- Time orientation need only be checked on a single timelike vector p.
For d = e and k = 1 this includes integral orthochronous Lorentz transformations. -/
theorem frame_future {d e : Nat} {F : Event → Event} {k : Int} {p : Event}
    (h : Conformal d e F k) (hk : 0 < k)
    (hp : 0 < q d p) (ht : 0 < p.t) (hf : 0 < (F p).t) (u v : Event) :
    Future e (diff (F v) (F u)) ↔ Future d (diff v u) := by
  have hq : 0 < q e (F p) := by unfold q; rw [h]; exact pos_mul hk hp
  constructor
  · rintro ⟨hv,hs⟩
    have test := pair_pos hq hf hv hs
    rw [frame_interval h] at hv
    rw [frame_pairing h] at test
    have hv' := int_nonneg_of_mul_pos_left hk hv
    exact ⟨hv', (cone_test hp ht hv').mp (pos_cancel hk test)⟩
  · rintro ⟨hv,hs⟩
    have hv' : 0 ≤ q e (diff (F v) (F u)) := by
      rw [frame_interval h]
      exact imul_nonneg_af (nonneg_of_pos hk) hv
    refine ⟨hv', (cone_test hq hf hv').mp ?_⟩
    rw [frame_pairing h]
    exact pos_mul hk (pair_pos hp ht hv hs)

theorem translate_pairing (d : Nat) (z u v p : Event) :
    eta d (diff (add v z) (add u z)) p = eta d (diff v u) p := by
  rw [eta_diff, eta_add, eta_add, eta_diff, isub_eq, isub_eq, ineg_add,
      iadd_four_swap, iadd_neg_right, iadd_zero]

theorem translate_interval (d : Nat) (z u v : Event) :
    q d (diff (add v z) (add u z)) = q d (diff v u) := by
  unfold q
  rw [translate_pairing, eta_sym, translate_pairing]

theorem translate_future (d : Nat) (z u v : Event) :
    Future d (diff (add v z) (add u z)) ↔ Future d (diff v u) := by
  have he : (diff (add v z) (add u z)).t = (diff v u).t := by
    change v.t + z.t - (u.t + z.t) = v.t - u.t
    rw [isub_eq, ineg_add, iadd_four_swap, iadd_neg_right, iadd_zero]
    rfl
  unfold Future
  rw [translate_interval, he]

/-- In 1+1 dimensions (a,b) = (5,3) is four times a rational boost. -/
def boost (a b : Int) (u : Event) : Event :=
  ⟨a * u.t + b * u.x 0, fun _ => b * u.t + a * u.x 0⟩

theorem boost_product (a b s x t y : Int) :
    (a*s + b*x) * (a*t + b*y) - (b*s + a*x) * (b*t + a*y) =
      (a*a - b*b) * (s*t - x*y) := by
  rw [iadd_mul, iadd_mul, imul_add, imul_add, imul_add, imul_add]
  rw [imul_four_swap a s a t, imul_four_swap a s b y, imul_four_swap b x a t,
      imul_four_swap b x b y, imul_four_swap b s b t, imul_four_swap b s a y,
      imul_four_swap a x b t, imul_four_swap a x a y, imul_comm b a]
  rw [← sub_swap, ← sub_swap, isub_self, iadd_zero, ← sub_swap, isub_self, izero_add]
  have flip : b*b - a*a = -(a*a - b*b) := by
    rw [isub_eq, isub_eq, ineg_add, ineg_neg, iadd_comm]
  rw [← isub_mul, ← isub_mul, flip, ineg_mul, imul_sub]
  rfl

theorem boost_gram (a b : Int) : Conformal 1 1 (boost a b) (a*a - b*b) := by
  intro u v
  have he (p r : Event) : eta 1 p r = p.t * r.t - p.x 0 * r.x 0 := by
    change p.t * r.t - (0 + p.x 0 * r.x 0) = _
    rw [izero_add]
  rw [he, he]
  exact boost_product a b u.t (u.x 0) v.t (v.x 0)

theorem boost_future (a b : Int) (ha : 0 < a) (hk : 0 < a*a - b*b) (u v : Event) :
    Future 1 (diff (boost a b v) (boost a b u)) ↔ Future 1 (diff v u) := by
  let p : Event := ⟨1, fun _ => 0⟩
  have hf : 0 < (boost a b p).t := by
    change 0 < a * 1 + b * 0
    rw [imul_one, imul_zero, iadd_zero]
    exact ha
  exact frame_future (p := p) (boost_gram a b) hk (Int.NonNeg.mk 0) (Int.NonNeg.mk 0) hf u v

end CausalGram
