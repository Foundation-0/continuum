import CausalGram.Cone

/-! A finitely supported signed measure on arbitrary labels. Repeated labels
are allowed. Taking the first moment avoids materializing the interval matrix. -/
namespace CausalGram
open Arithmetic

abbrev Weights (ι : Type) := List (Int × ι)
abbrev Table (ι : Type) := ι → ι → Int

variable {ι : Type}

def integral (f : ι → Int) : Weights ι → Int
  | [] => 0
  | (c, i) :: w => c * f i + integral f w

def mass (w : Weights ι) : Int := integral (fun _ => 1) w

def moment (X : ι → Event) : Weights ι → Event
  | [] => origin
  | (c, i) :: w => add (scale c (X i)) (moment X w)

def intervals (d : Nat) (X : ι → Event) : Table ι :=
  fun i j => q d (diff (X j) (X i))

def potential (D : Table ι) (w : Weights ι) (i : ι) := integral (D i) w
def tau (D : Table ι) (w : Weights ι) := -integral (potential D w) w
def delta (D : Table ι) (w : Weights ι) (i j : ι) :=
  potential D w i - potential D w j

def reads (D : Table ι) (w : Weights ι) (b : Bool) (i j : ι) : Prop :=
  0 ≤ D i j ∧ 0 < orient b (delta D w i j)

theorem integral_congr (w : Weights ι) {f g : ι → Int} (h : ∀ i, f i = g i) :
    integral f w = integral g w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨c, i⟩ := p
    rw [integral, integral, h i, ih]

theorem integral_const (w : Weights ι) (k : Int) :
    integral (fun _ => k) w = k * mass w := by
  unfold mass
  induction w with
  | nil => exact (imul_zero k).symm
  | cons p w ih =>
    obtain ⟨c, i⟩ := p
    rw [integral, integral, ih, imul_one, imul_add, imul_comm c k]

theorem integral_add (w : Weights ι) (f g : ι → Int) :
    integral (fun i => f i + g i) w = integral f w + integral g w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨c, i⟩ := p
    rw [integral, integral, integral, ih, imul_add, iadd_four_swap]

theorem integral_sub (w : Weights ι) (f g : ι → Int) :
    integral (fun i => f i - g i) w = integral f w - integral g w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨c, i⟩ := p
    rw [integral, integral, integral, ih, imul_sub, sub_swap]

theorem integral_scale (w : Weights ι) (k : Int) (f : ι → Int) :
    integral (fun i => k * f i) w = k * integral f w := by
  induction w with
  | nil => exact (imul_zero k).symm
  | cons p w ih =>
    obtain ⟨c, i⟩ := p
    rw [integral, integral, ih, imul_add, ← imul_assoc c, imul_comm c k, imul_assoc]

theorem integrated_pairing (d : Nat) (X : ι → Event) (w : Weights ι) (v : Event) :
    integral (fun i => eta d (X i) v) w = eta d (moment X w) v := by
  induction w with
  | nil => exact (eta_origin d v).symm
  | cons p w ih =>
    obtain ⟨c, i⟩ := p
    rw [integral, moment, eta_add, eta_scale, ih]

theorem intervals_sym (d : Nat) (X : ι → Event) (i j : ι) :
    intervals d X i j = intervals d X j i := by
  unfold intervals
  rw [q_diff, q_diff, eta_sym, iadd_comm]

theorem interval_diagonal (d : Nat) (X : ι → Event) (i : ι) : intervals d X i i = 0 := by
  unfold intervals
  rw [q_diff, itwo_mul]
  exact isub_self _

/-- Exact affine offset, including the defect when the weights do not balance. -/
theorem potential_formula (d : Nat) (X : ι → Event) (w : Weights ι) (i : ι) :
    potential (intervals d X) w i =
      integral (fun k => q d (X k)) w + q d (X i) * mass w - 2 * eta d (moment X w) (X i) := by
  unfold potential
  refine (integral_congr w (f := intervals d X i)
    (g := fun k => q d (X k) + q d (X i) - 2 * eta d (X k) (X i))
    (fun k => q_diff d (X k) (X i))).trans ?_
  rw [integral_sub, integral_add, integral_const w (q d (X i)), integral_scale,
      integrated_pairing]

theorem centered (d : Nat) (X : ι → Event) {w : Weights ι} (hw : mass w = 0) (i : ι) :
    potential (intervals d X) w i =
      integral (fun k => q d (X k)) w - 2 * eta d (X i) (moment X w) := by
  rw [potential_formula, hw, imul_zero, iadd_zero, eta_sym]

/-- The timelike test uses only the signed interval matrix and weights. -/
theorem tau_eq (d : Nat) (X : ι → Event) {w : Weights ι} (hw : mass w = 0) :
    tau (intervals d X) w = 2 * q d (moment X w) := by
  unfold tau
  rw [integral_congr w (centered d X hw), integral_sub, integral_const, hw, imul_zero,
      integral_scale, integrated_pairing, isub_eq, izero_add, ineg_neg]
  rfl

/-- Pair scores are differences of a single scalar potential per event. -/
theorem delta_eq (d : Nat) (X : ι → Event) {w : Weights ι} (hw : mass w = 0) (i j : ι) :
    delta (intervals d X) w i j = 2 * eta d (moment X w) (diff (X j) (X i)) := by
  unfold delta
  rw [centered d X hw, centered d X hw, sub_sub, isub_self, isub_eq, izero_add,
      isub_eq, ineg_add, ineg_neg, iadd_comm, eta_sym d (moment X w), eta_diff, imul_sub]
  rfl

/-- Exact causal inversion on the whole cloud, including queries outside the support. -/
theorem recover {d : Nat} {X : ι → Event} {w : Weights ι} {b : Bool}
    (hw : mass w = 0) (hp : 0 < tau (intervals d X) w)
    (hb : 0 < orient b (moment X w).t) (i j : ι) :
    reads (intervals d X) w b i j ↔ Future d (diff (X j) (X i)) := by
  rw [tau_eq d X hw] at hp
  unfold reads
  rw [delta_eq d X hw]
  have h := pos_cancel pos_two hp
  exact ⟨fun ⟨hv,hs⟩ => ⟨hv,(oriented_cone h hb hv).mp hs⟩,
         fun ⟨hv,hs⟩ => ⟨hv,(oriented_cone h hb hv).mpr hs⟩⟩

end CausalGram
