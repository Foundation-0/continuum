import CausalGram.Obstructions

/-! Sharp obstruction, with the known arrow held fixed. The two alternative
realizations are built in the input dimension, moving just one label. -/
namespace CausalGram
open Arithmetic
variable {ι : Type}

theorem future_asymm {d : Nat} {u v : Event} (h : Future d (diff v u)) :
    ¬Future d (diff u v) := by
  intro g
  have eq : u.t - v.t = -(v.t - u.t) := by
    rw [isub_eq, isub_eq, ineg_add, ineg_neg, iadd_comm]
  exact opposite h.2 (eq ▸ g.2)

/-- Orthogonality of the invisible displacement to *all* affine differences. -/
theorem radical {d : Nat} {X : ι → Event} {a b : ι}
    (rows : ∀ k, intervals d X a k = intervals d X b k) (i j : ι) :
    2 * eta d (diff (X b) (X a)) (diff (X j) (X i)) = 0 := by
  have h (k : ι) := polar d X a b k
  have hh : ∀ k, 2 * eta d (diff (X b) (X a)) (diff (X k) (X a)) = 0 := by
    intro k
    rw [← h k, rows b, interval_diagonal, izero_add, rows k, isub_self]
  rw [eta_sym, ← cancel_base d (X i) (X j) (X a), eta_diff, imul_sub,
      eta_sym d (diff (X j) (X a)), eta_sym d (diff (X i) (X a)), hh, hh, isub_self]

theorem offset_pairing (d : Nat) (v u r z : Event) :
    eta d (diff (add v r) u) z = eta d (diff v u) z + eta d r z := by
  rw [eta_diff, eta_add, eta_diff, isub_eq, isub_eq, iadd_assoc, iadd_comm (eta d r z),
      ← iadd_assoc]

theorem null_shift {d : Nat} {v u r : Event} (hr : q d r = 0)
    (hz : 2 * eta d r (diff v u) = 0) :
    q d (diff (add v r) u) = q d (diff v u) := by
  unfold q at *
  rw [offset_pairing, eta_sym d (diff v u), offset_pairing,
      eta_sym d r (diff (add v r) u), offset_pairing, hr, iadd_zero,
      eta_sym d (diff v u) r, iadd_assoc, ← itwo_mul, hz, iadd_zero]

theorem invisible_rows {d : Nat} {X : ι → Event} {a b : ι}
    (hab : Future d (diff (X b) (X a))) (rows : ∀ k, intervals d X a k = intervals d X b k)
    {i j : ι} (h : 0 ≤ intervals d X j i) (k : ι) :
    intervals d X j k = intervals d X i k := by
  by_cases he : intervals d X j k = intervals d X i k
  · exact he
  · have ht := probe_timelike h he
    obtain ⟨l,hl⟩ := (visible_iff hab).mpr ⟨_, probe_mass _ _ _ _, ht⟩
    exact False.elim (hl (rows l))

def move [DecidableEq ι] (X : ι → Event) (i j : ι) (r : Event) (k : ι) :=
  if k = i then add (X j) r else X k

theorem move_table [DecidableEq ι] {d : Nat} {X : ι → Event} {i j : ι} {r : Event}
    (rows : ∀ k, intervals d X j k = intervals d X i k)
    (hr : q d r = 0) (hz : ∀ k, 2 * eta d r (diff (X j) (X k)) = 0) (l m : ι) :
    intervals d X l m = intervals d (move X i j r) l m := by
  have h (k : ι) (hk : k ≠ i) :
      intervals d X k i = intervals d (move X i j r) k i := by
    have eq : intervals d X k i = intervals d X k j := by
      rw [intervals_sym, ← rows, intervals_sym]
    rw [eq]
    unfold intervals move
    rw [ite_eq_left (show i = i from rfl), ite_eq_right hk, null_shift hr (hz k)]
  by_cases hl : l = i
  · rw [hl]
    by_cases hm : m = i
    · rw [hm, interval_diagonal, interval_diagonal]
    · rw [intervals_sym, h m hm, intervals_sym]
  · by_cases hm : m = i
    · rw [hm]
      exact h l hl
    · unfold intervals move
      rw [ite_eq_right hl, ite_eq_right hm]

/-- A realization of the observed table, with a specific known future arrow. -/
def Fits (D : Table ι) (d : Nat) (a b : ι) (X : ι → Event) : Prop :=
  (∀ i j, D i j = intervals d X i j) ∧ Future d (diff (X b) (X a))

def Reversible (D : Table ι) (d : Nat) (a b j i : ι) : Prop :=
  ∃ Y Z, Fits D d a b Y ∧ Fits D d a b Z ∧
    Future d (diff (Y i) (Y j)) ∧ Future d (diff (Z j) (Z i))

theorem moved_time [DecidableEq ι] (X : ι → Event) {i j : ι} (h : i ≠ j) (r : Event) :
    (diff (move X i j r i) (move X i j r j)).t = r.t := by
  unfold move
  rw [ite_eq_left (show i = i from rfl), ite_eq_right (Ne.symm h)]
  change (X j).t + r.t - (X j).t = r.t
  rw [iadd_comm, isub_eq, iadd_assoc, iadd_neg_right, iadd_zero]

/-- A query distinct from the supplied arrow, with one free endpoint, admits
both strict directions exactly in this case. No change of dimension is needed. -/
theorem reversible_iff [DecidableEq ι] {d : Nat} {X : ι → Event} {a b i j : ι}
    (hab : Future d (diff (X b) (X a))) (ha : i ≠ a) (hb : i ≠ b) (hne : i ≠ j) :
    Reversible (intervals d X) d a b j i ↔
      0 ≤ intervals d X j i ∧ ∀ k, intervals d X a k = intervals d X b k := by
  constructor
  · rintro ⟨Y,Z,⟨hy,ay⟩,⟨hz,az⟩,fy,fz⟩
    refine ⟨by rw [hy]; exact fy.1, fun k => ?_⟩
    by_cases hg : intervals d X a k = intervals d X b k
    · exact hg
    · have readout := (reconstruct hy ay hg j i).mpr fy
      exact False.elim (future_asymm fz ((reconstruct hz az hg j i).mp readout))
  · rintro ⟨h, rows⟩
    let r := diff (X b) (X a)
    have hr : q d r = 0 := (rows b).trans (interval_diagonal d X b)
    have fit (c : Int) : Fits (intervals d X) d a b (move X i j (scale c r)) := by
      constructor
      · apply move_table (invisible_rows hab rows h)
        · unfold q at *
          rw [eta_scale, eta_sym, eta_scale, hr, imul_zero, imul_zero]
        · intro k
          rw [eta_scale, ← imul_assoc, imul_comm 2, imul_assoc, radical rows k j, imul_zero]
      · unfold move
        rw [ite_eq_right (Ne.symm hb), ite_eq_right (Ne.symm ha)]
        exact hab
    refine ⟨_, _, fit 1, fit (-1), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [(fit 1).1] at h
      exact h
    · rw [moved_time X hne]
      change 0 < 1 * r.t
      rw [ione_mul]
      exact hab.2
    · rw [(fit (-1)).1, intervals_sym] at h
      exact h
    · have he := moved_time X hne (scale (-1) r)
      let Z := move X i j (scale (-1) r)
      change (Z i).t - (Z j).t = (-1) * r.t at he
      rw [neg_unit] at he
      have he' := congrArg Neg.neg he
      rw [isub_eq, ineg_add, ineg_neg, ineg_neg, iadd_comm] at he'
      change 0 < (Z j).t + -(Z i).t
      rw [he']
      exact hab.2

end CausalGram
