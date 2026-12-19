namespace CausalEndocrine

def fast (θ x : Nat) : Bool := if x < θ then false else true

def relay (lo hi x : Nat) (old : Bool) :=
  if x ≤ lo then false else if hi ≤ x then true else old

def slow (lo hi : Nat) (g : Nat → Nat) (initial : Bool) : Nat → Bool
  | 0 => relay lo hi (g 0) initial
  | t+1 => relay lo hi (g (t+1)) (slow lo hi g initial t)

def switches (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 => switches f t + if f t = f (t+1) then 0 else 1

def straddles (θ x y : Nat) := (x < θ ∧ θ ≤ y) ∨ (y < θ ∧ θ ≤ x)

theorem alternation {θ x y : Nat} (h : straddles θ x y) : fast θ x ≠ fast θ y := by
  unfold fast
  cases h with
  | inl p =>
    rw [ite_eq_left p.1, ite_eq_right (Nat.not_lt_of_ge p.2)]
    intro i
    cases i
  | inr p =>
    rw [ite_eq_left p.1, ite_eq_right (Nat.not_lt_of_ge p.2)]
    intro i
    cases i

theorem deadband {lo hi θ : Nat} (g u : Nat → Nat) (initial : Bool)
    (inside : ∀ t, lo < g t ∧ g t < hi)
    (osc : ∀ t, straddles θ (u t) (u (t+1))) (T : Nat) :
    switches (slow lo hi g initial) T = 0 ∧ switches (fun t => fast θ (u t)) T = T := by
  induction T with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    have held : slow lo hi g initial t = slow lo hi g initial (t+1) := by
      change _ = relay lo hi (g (t+1)) _
      unfold relay
      rw [ite_eq_right (Nat.not_le_of_gt (inside (t+1)).1),
          ite_eq_right (Nat.not_le_of_gt (inside (t+1)).2)]
    let f := slow lo hi g initial
    let m := fun n => fast θ (u n)
    change switches f t + (if f t = f (t+1) then 0 else 1) = 0 ∧
      switches m t + (if fast θ (u t) = fast θ (u (t+1)) then 0 else 1) = t+1
    rw [ite_eq_left held, ite_eq_right (alternation (osc t)), ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- A clean step from 1/8 to 7/8. The first EMA sample is 14/64. -/
def stepNumerator : Nat → Nat
  | 0 => 1
  | t+1 => 7 * stepNumerator t + 7 * 8^t

def lagCost (c n : Nat) (tier : Bool) := (if tier then 0 else 1) + c*n

theorem cleanStepNull :
    lagCost 0 1 (fast 4 7) = 0 ∧
    0 < lagCost 0 0 (fast (4*8) (stepNumerator 1)) ∧
    relay (3*8) (5*8) (stepNumerator 1) false = false :=
  ⟨rfl, Nat.zero_lt_succ _, rfl⟩

end CausalEndocrine
