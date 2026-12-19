import Init

namespace DiscreteIVT

def parity : Nat → Bool
  | 0 => false
  | n+1 => !(parity n)

theorem parity_add (a b : Nat) : parity (a+b) = (parity a ^^ parity b) := by
  induction b with
  | zero => change parity a = (parity a ^^ false); cases parity a <;> rfl
  | succ b ih =>
    change (!parity (a+b)) = (parity a ^^ !parity b)
    rw [ih]
    cases parity a <;> cases parity b <;> rfl

theorem parity_twice (a : Nat) : parity (a+a) = false := by
  rw [parity_add]; cases parity a <;> rfl

theorem parity_two_more (a : Nat) : parity (a+2) = parity a := by
  change (!!parity a) = parity a
  cases parity a <;> rfl

-- Induct on the fuel in Init's remainder algorithm.
theorem remainder_loop (fuel x : Nat) (h : x < fuel) :
    Nat.modCore.go 2 (by decide) fuel x h = (parity x).toNat := by
  induction fuel generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    rw [Nat.modCore.go.eq_def]
    cases x with
    | zero => rfl
    | succ x =>
      cases x with
      | zero => rfl
      | succ x =>
        have hx : x < f := Nat.lt_of_succ_lt_succ (Nat.lt_trans (Nat.lt_succ_self _) h)
        rw [parity_two_more]
        exact ih x hx

theorem mod_two (a : Nat) : a % 2 = (parity a).toNat := by
  cases a with
  | zero => rfl
  | succ a =>
    cases a with
    | zero => rfl
    | succ a =>
      change Nat.modCore (a+2) 2 = _
      rw [Nat.modCore.eq_def]
      exact remainder_loop _ (a+2) (Nat.lt_succ_self _)

theorem odd_positive {a : Nat} (h : a % 2 = 1) : 0 < a := by
  cases a with
  | zero => contradiction
  | succ => exact Nat.zero_lt_succ _

def edge (a b : Bool) := (a ^^ b).toNat

def transitions (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => transitions f n + edge (f n) (f (n+1))

theorem edge_same (a : Bool) : edge a a = 0 := by cases a <;> rfl

theorem edge_diff {a b : Bool} (h : a ≠ b) : edge a b = 1 := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem edge_parity (a b : Bool) : parity (edge a b) = (a ^^ b) := by
  cases a <;> cases b <;> rfl

theorem telescope (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem path_parity (f : Nat → Bool) (n : Nat) :
    parity (transitions f n) = (f 0 ^^ f n) := by
  induction n with
  | zero => change false = (f 0 ^^ f 0); cases f 0 <;> rfl
  | succ n ih => rw [transitions, parity_add, ih, edge_parity, telescope]

theorem path_remainder (f : Nat → Bool) (n : Nat) :
    transitions f n % 2 = edge (f 0) (f n) := by rw [mod_two, path_parity]; rfl

theorem boundary_transitions_odd {f : Nat → Bool} {n : Nat} (h : f 0 ≠ f n) :
    transitions f n % 2 = 1 := (path_remainder f n).trans (edge_diff h)

theorem closed_path_even {f : Nat → Bool} {n : Nat} (h : f 0 = f n) :
    transitions f n % 2 = 0 := by rw [path_remainder, h, edge_same]

theorem exists_boundary_edge {f : Nat → Bool} {n : Nat} (h : f 0 ≠ f n) :
    ∃ i, i < n ∧ f i ≠ f (i+1) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases e : f n = f (n+1)
    · obtain ⟨i, hi, he⟩ := ih (fun p => h (p.trans e))
      exact ⟨i, Nat.lt_succ_of_lt hi, he⟩
    · exact ⟨n, Nat.lt_succ_self _, e⟩

def flip (f : Nat → Bool) (k i : Nat) := if i = k then !f i else f i

theorem flip_at (f : Nat → Bool) (k : Nat) : flip f k k = !f k := ite_eq_left rfl

theorem flip_other (f : Nat → Bool) {k i : Nat} (h : i ≠ k) : flip f k i = f i :=
  ite_eq_right h

theorem interior_parity (f : Nat → Bool) {k n : Nat} (l : 0 < k) (r : k < n) :
    transitions (flip f k) n % 2 = transitions f n % 2 := by
  rw [path_remainder, path_remainder, flip_other f (Nat.ne_of_lt l),
    flip_other f (Ne.symm (Nat.ne_of_lt r))]

theorem left_flip (f : Nat → Bool) {n : Nat} (h : 0 < n) :
    transitions (flip f 0) n % 2 + transitions f n % 2 = 1 := by
  rw [path_remainder, path_remainder, flip_at, flip_other f (Ne.symm (Nat.ne_of_lt h))]
  cases f 0 <;> cases f n <;> rfl

theorem right_flip (f : Nat → Bool) {n : Nat} (h : 0 < n) :
    transitions (flip f n) n % 2 + transitions f n % 2 = 1 := by
  rw [path_remainder, path_remainder, flip_at, flip_other f (Nat.ne_of_lt h)]
  cases f 0 <;> cases f n <;> rfl

def Nearby (x y : Nat) := x+2 = y ∨ x = y ∨ x = y+2

theorem nearby_add {x y : Nat} (h : Nearby x y) (z : Nat) : Nearby (x+z) (y+z) := by
  rcases h with e | e | e
  · exact Or.inl (by rw [← e, Nat.add_right_comm])
  · exact Or.inr (Or.inl (by rw [e]))
  · exact Or.inr (Or.inr (by rw [e, Nat.add_right_comm]))

theorem two_edges (x : Nat) (a b c : Bool) :
    Nearby (x + edge a (!b) + edge (!b) c) (x + edge a b + edge b c) := by
  cases a <;> cases b <;> cases c <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

theorem unchanged_prefix (f : Nat → Bool) {k n : Nat} (h : n < k) :
    transitions (flip f k) n = transitions f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := Nat.lt_trans (Nat.lt_succ_self n) h
    rw [transitions, transitions.eq_2 f, ih e, flip_other f (Nat.ne_of_lt e),
      flip_other f (Nat.ne_of_lt h)]

theorem interior_flip (f : Nat → Bool) {k n : Nat} (l : 0 < k) (r : k < n) :
    Nearby (transitions (flip f k) n) (transitions f n) := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ r)
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ r) with h | h
    · rw [transitions, transitions.eq_2 f, flip_other f (Ne.symm (Nat.ne_of_lt h)),
        flip_other f (Ne.symm (Nat.ne_of_lt r))]
      exact nearby_add (ih h) _
    · subst n
      cases k with
      | zero => exact False.elim (Nat.lt_irrefl _ l)
      | succ k =>
        have e := Nat.lt_succ_self k
        rw [transitions, transitions.eq_2 f, transitions, transitions.eq_2 f, unchanged_prefix f e,
          flip_at, flip_other f (Nat.ne_of_lt e), flip_other f (Ne.symm (Nat.ne_of_lt r))]
        exact two_edges _ _ _ _

def step (m i : Nat) := decide (m < i)

def cutCount (f : Nat → Bool) (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cutCount f m n + if n = m then 0 else edge (f n) (f (n+1))

theorem step_flat {m i : Nat} (h : i ≠ m) : step m i = step m (i+1) := by
  unfold step
  rcases Nat.lt_or_ge m i with e | e
  · rw [decide_eq_true e, decide_eq_true (Nat.lt_succ_of_lt e)]
  · have l := Nat.lt_of_le_of_ne e h
    rw [decide_eq_false (Nat.not_lt_of_ge e), decide_eq_false (Nat.not_lt_of_ge l)]

theorem cut_step (m n : Nat) : cutCount (step m) m n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cutCount, ih]
    by_cases h : n = m
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, step_flat h, edge_same]

theorem disconnected_zero_leakage {m n : Nat} (h : m < n) :
    ∃ f, f 0 = false ∧ f n = true ∧ cutCount f m n = 0 :=
  ⟨step m, decide_eq_false (Nat.not_lt_zero _), decide_eq_true h, cut_step m n⟩

end DiscreteIVT
