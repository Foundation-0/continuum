import CausalGram.Probe

/-! The input is a signed interval table and a single known future arrow.
Both the finite support of a timelike probe and its orientation can be
recovered without an external observer. -/
namespace CausalGram
open Arithmetic
variable {ι : Type}

/-- Unequal integrals imply a pointwise difference. -/
theorem integral_gap {f g : ι → Int} {w : Weights ι}
    (h : integral f w ≠ integral g w) : ∃ k, f k ≠ g k := by
  induction w with
  | nil => exact False.elim (h rfl)
  | cons p w ih =>
    obtain ⟨c, i⟩ := p
    by_cases eq : f i = g i
    · exact ih (fun he => h (by rw [integral, integral, eq, he]))
    · exact ⟨i, eq⟩

/-- For any probe, the known arrow supplies the sign bit. -/
theorem calibrate {d : Nat} {X : ι → Event} {a b : ι} {w : Weights ι}
    (hab : Future d (diff (X b) (X a)))
    (hw : mass w = 0) (hp : 0 < tau (intervals d X) w) :
    ∃ bit, 0 < orient bit (moment X w).t ∧
           0 < orient bit (delta (intervals d X) w a b) := by
  have hq := hp
  rw [tau_eq d X hw] at hq
  obtain ⟨bit, ht⟩ := orientation_exists (pos_cancel pos_two hq)
  exact ⟨bit, ht, ((recover hw hp ht a b).mpr hab).2⟩

/-- Necessary and sufficient visibility test for a strict causal arrow.
The forward direction constructs weights on at most three labels. -/
theorem visible_iff {d : Nat} {X : ι → Event} {a b : ι}
    (hab : Future d (diff (X b) (X a))) :
    (∃ k, intervals d X a k ≠ intervals d X b k) ↔
    (∃ w, mass w = 0 ∧ 0 < tau (intervals d X) w) := by
  constructor
  · rintro ⟨k, hg⟩
    exact ⟨probe (intervals d X) a b k, probe_mass _ _ _ _, probe_timelike hab.1 hg⟩
  · rintro ⟨w, hw, hp⟩
    obtain ⟨bit, _, hs⟩ := calibrate hab hw hp
    apply integral_gap (w := w)
    intro he
    have hz : delta (intervals d X) w a b = 0 := isub_eq_zero_iff.mpr he
    rw [hz] at hs
    cases bit <;> exact pos_ne hs rfl

theorem probe_score {d : Nat} {X : ι → Event} {a b k : ι}
    (h : 0 ≤ intervals d X a b) (hg : intervals d X a k ≠ intervals d X b k) :
    0 < delta (intervals d X) (probe (intervals d X) a b k) a b := by
  rw [delta_eq d X (probe_mass _ _ _ _) a b]
  unfold probe
  split
  · rename_i hz
    unfold synthetic
    rw [triangle_pairing, show eta d (diff (X b) (X a)) (diff (X b) (X a)) = 0 from hz,
        imul_zero, izero_add, eta_sym, imul_comm 2, imul_assoc, imul_comm _ 2,
        ← polar, hz, izero_add]
    exact pos_sq (fun e => hg (isub_eq_zero_iff.mp e))
  · rename_i hn
    rw [triangle_pairing, ione_mul, izero_mul, iadd_zero]
    exact pos_mul pos_two ((int_zero_or_pos_of_nonneg h).resolve_left hn)

/-- Pointwise equality of observations suffices even across different dimensions. -/
theorem delta_congr {D E : Table ι} (h : ∀ i j, D i j = E i j)
    (w : Weights ι) (i j : ι) : delta D w i j = delta E w i j := by
  unfold delta potential
  rw [integral_congr w (h i), integral_congr w (h j)]

theorem tau_congr {D E : Table ι} (h : ∀ i j, D i j = E i j)
    (w : Weights ι) : tau D w = tau E w := by
  exact congrArg Neg.neg (integral_congr w (fun i => integral_congr w (h i)))

theorem probe_congr {D E : Table ι} (h : ∀ i j, D i j = E i j)
    (a b k : ι) : probe D a b k = probe E a b k := by
  unfold probe synthetic
  rw [h a b, h a k, h b k]

/-- Matrix-only reconstruction from one arrow. The same D can be realized in
any dimension. No condition is imposed on either queried label. -/
theorem reconstruct {d : Nat} {X : ι → Event} {D : Table ι} {a b k : ι}
    (observed : ∀ i j, D i j = intervals d X i j)
    (hab : Future d (diff (X b) (X a))) (hg : D a k ≠ D b k) (i j : ι) :
    reads D (probe D a b k) true i j ↔ Future d (diff (X j) (X i)) := by
  rw [observed a k, observed b k] at hg
  have hw := probe_mass (intervals d X) a b k
  have hp := probe_timelike hab.1 hg
  obtain ⟨bit, ht, hs⟩ := calibrate hab hw hp
  cases bit with
  | false => exact False.elim (opposite (probe_score hab.1 hg) hs)
  | true =>
    unfold reads
    rw [observed i j, probe_congr observed, delta_congr observed]
    exact recover hw hp ht i j

theorem realization_invariance {d e : Nat} {X Y : ι → Event} {a b k : ι}
    (same : ∀ i j, intervals d X i j = intervals e Y i j)
    (hx : Future d (diff (X b) (X a))) (hy : Future e (diff (Y b) (Y a)))
    (hg : intervals d X a k ≠ intervals d X b k) (i j : ι) :
    Future d (diff (X j) (X i)) ↔ Future e (diff (Y j) (Y i)) :=
  (reconstruct (fun _ _ => rfl) hx hg i j).symm.trans (reconstruct same hy hg i j)

/-- Executable query. Supply a known future arrow a → b and a column k
distinguishing their rows. All evaluation is on the input table. -/
def decode (D : Table ι) (a b k i j : ι) : Bool :=
  decide (0 ≤ D i j ∧ 0 < delta D (probe D a b k) i j)

theorem decode_correct {d : Nat} {X : ι → Event} {D : Table ι} {a b k : ι}
    (observed : ∀ i j, D i j = intervals d X i j)
    (hab : Future d (diff (X b) (X a))) (hg : D a k ≠ D b k) (i j : ι) :
    decode D a b k i j = true ↔ Future d (diff (X j) (X i)) := by
  unfold decode
  have h : (0 ≤ D i j ∧ 0 < delta D (probe D a b k) i j) ↔ Future d (diff (X j) (X i)) :=
    reconstruct observed hab hg i j
  exact ⟨fun e => h.mp (of_decide_eq_true e), fun f => decide_eq_true (h.mpr f)⟩

end CausalGram
