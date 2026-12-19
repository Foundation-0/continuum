namespace CausalEndocrine

abbrev Stream := Nat → Int

def state (step : Int → Int → Int) (g : Int) (u : Stream) : Stream
  | 0 => g
  | t+1 => step (state step g u t) (u t)

def output (step gate : Int → Int → Int) (g : Int) (u x : Stream) (t : Nat) :=
  gate (x t) (state step g u t)

theorem prefixCausality (step gate : Int → Int → Int) (g : Int)
    (u v x y : Stream) (t : Nat) (h : ∀ s ≤ t, u s = v s ∧ x s = y s) :
    state step g u t = state step g v t ∧
    output step gate g u x t = output step gate g v y t := by
  have hg : state step g u t = state step g v t := by
    induction t with
    | zero => rfl
    | succ n ih =>
      have p := fun s (i : s ≤ n) => h s (Nat.le.step i)
      change step (state step g u n) (u n) = step (state step g v n) (v n)
      rw [ih p, (p n (Nat.le_refl n)).1]
  refine ⟨hg, ?_⟩
  unfold output
  rw [hg, (h t (Nat.le_refl t)).2]

def peek (u : Stream) (t : Nat) := u (t+1)

theorem lookaheadViolation (t : Nat) :
    ∃ u v : Stream, (∀ s ≤ t, u s = v s) ∧ peek u t ≠ peek v t := by
  refine ⟨fun _ => 0, fun s => if s ≤ t then 0 else 1, ?_, ?_⟩
  · intro s h
    exact (ite_eq_left h).symm
  · unfold peek
    change (0 : Int) ≠ (if t+1 ≤ t then 0 else 1)
    have hn : ¬ t+1 ≤ t := Nat.lt_irrefl t
    rw [ite_eq_right hn]
    intro h
    cases h

end CausalEndocrine
