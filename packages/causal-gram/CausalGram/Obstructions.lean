import CausalGram.Inversion

/-! Information lost by forgetting time orientation, and by a null radical. -/
namespace CausalGram
open Arithmetic
variable {ι : Type}

def reflectTime (u : Event) : Event := ⟨-u.t, u.x⟩

theorem reflection_gram (d : Nat) (u v : Event) :
    eta d (reflectTime u) (reflectTime v) = eta d u v := by
  change (-u.t) * (-v.t) - dot d u.x v.x = _
  rw [ineg_mul, imul_neg, ineg_neg]
  rfl

theorem reflection_table (d : Nat) (X : ι → Event) (i j : ι) :
    intervals d (fun k => reflectTime (X k)) i j = intervals d X i j := by
  unfold intervals
  rw [q_diff, q_diff]
  unfold q
  rw [reflection_gram, reflection_gram, reflection_gram]

theorem reflection_flips {d : Nat} {u v : Event} (h : Future d (diff v u)) :
    ¬Future d (diff (reflectTime v) (reflectTime u)) := by
  intro hf
  have he : (diff (reflectTime v) (reflectTime u)).t = -(diff v u).t :=
    (ineg_add v.t (-u.t)).symm
  exact opposite h.2 (he ▸ hf.2)

def merge [DecidableEq ι] (a b i : ι) : ι := if i = b then a else i

/-- Identical rows allow the two labels to occupy exactly the same event. -/
theorem collapse [DecidableEq ι] {d : Nat} {X : ι → Event} {a b : ι}
    (rows : ∀ k, intervals d X a k = intervals d X b k) (i j : ι) :
    intervals d (fun k => X (merge a b k)) i j = intervals d X i j := by
  have row (p r : ι) : intervals d X (merge a b p) r = intervals d X p r := by
    unfold merge
    split
    · rename_i h
      rw [h, rows]
    · rfl
  change intervals d X (merge a b i) (merge a b j) = _
  rw [row, intervals_sym, row, intervals_sym]

theorem collapsed_arrow [DecidableEq ι] (d : Nat) (X : ι → Event) (a b : ι) :
    ¬Future d (diff (X (merge a b b)) (X (merge a b a))) := by
  intro h
  have hb : merge a b b = a := ite_eq_left rfl
  have ha : merge a b a = a := by unfold merge; split <;> rfl
  rw [hb, ha] at h
  exact pos_ne h.2 (isub_self _)

/-- Three labels on a single light ray, with an independently movable third label. -/
inductive Label where
  | start | stop | query

def ray (t : Int) : Event := ⟨t, fun _ => t⟩
def position (s : Int) : Label → Int
  | .start => 0
  | .stop => 2
  | .query => s

def cloud (s : Int) (i : Label) : Event := ray (position s i)

theorem null_line (s : Int) (i j : Label) : intervals 1 (cloud s) i j = 0 := by
  let t := position s j - position s i
  change t * t - (0 + t * t) = 0
  rw [izero_add, isub_self]

/-- Even after fixing start → stop, interval data alone cannot locate the
third event on this light ray. All three times are distinct in each cloud. -/
theorem anchored_ambiguity :
    (∀ i j, intervals 1 (cloud 1) i j = intervals 1 (cloud 3) i j) ∧
    Future 1 (diff (cloud 1 .stop) (cloud 1 .start)) ∧
    Future 1 (diff (cloud 3 .stop) (cloud 3 .start)) ∧
    Future 1 (diff (cloud 1 .stop) (cloud 1 .query)) ∧
    ¬Future 1 (diff (cloud 3 .stop) (cloud 3 .query)) := by
  refine ⟨fun i j => (null_line 1 i j).trans (null_line 3 i j).symm,
    ⟨Int.NonNeg.mk 0, Int.NonNeg.mk 1⟩, ⟨Int.NonNeg.mk 0, Int.NonNeg.mk 1⟩,
    ⟨Int.NonNeg.mk 0, Int.NonNeg.mk 0⟩, fun h => ?_⟩
  exact opposite h.2 (Int.NonNeg.mk 0)

/-- There need be no timelike chord. The two off-ray intervals are −5 and
−3, so the three-event construction has Q(P) = 4. -/
def exampleCloud : Label → Event
  | .start => origin
  | .stop => ⟨1, fun i => if Nat.beq i 0 then 1 else 0⟩
  | .query => ⟨0, fun i => if Nat.beq i 0 then 1 else 2⟩

theorem visible_null_example :
    Future 2 (diff (exampleCloud .stop) (exampleCloud .start)) ∧
    intervals 2 exampleCloud .start .stop = 0 ∧
    intervals 2 exampleCloud .start .query = -5 ∧
    intervals 2 exampleCloud .stop .query = -3 ∧
    tau (intervals 2 exampleCloud) (probe (intervals 2 exampleCloud) .start .stop .query) = 8 ∧
    delta (intervals 2 exampleCloud) (probe (intervals 2 exampleCloud) .start .stop .query)
      .start .stop = 4 :=
  ⟨⟨Int.NonNeg.mk 0, Int.NonNeg.mk 0⟩, rfl, rfl, rfl, rfl, rfl⟩

end CausalGram
