import LatentCodecDuality.Core
import LatentCodecDuality.Arithmetic

namespace LatentCodecDuality

/-- Nearest grid index for a nonnegative count of half-grid units. Ties go up. -/
def halfUp : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => halfUp n + 1

def snap (x : Nat) := 2 * halfUp x

theorem even_half (k : Nat) : halfUp (2*k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ]; exact congrArg Nat.succ ih

theorem odd_half (k : Nat) : halfUp (2*k+1) = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ]; exact congrArg Nat.succ ih

theorem grid_fixed (k : Nat) : snap (2*k) = 2*k := congrArg (2 * ·) (even_half k)

theorem tie_up (k : Nat) : snap (2*k+1) = 2*k+2 := by
  unfold snap
  rw [odd_half, Nat.mul_succ]

theorem snap_idem (x : Nat) : snap (snap x) = snap x := grid_fixed _

theorem snap_range (x : Nat) : snap x = x ∨ snap x = x+1 := by
  match x with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | x+2 =>
    have ih := snap_range x
    have e : snap (x+2) = snap x+2 := Nat.mul_succ 2 (halfUp x)
    cases ih with
    | inl h => exact Or.inl (e.trans (congrArg (· + 2) h))
    | inr h => exact Or.inr (e.trans (congrArg (· + 2) h))

theorem boundary_bound (x : Nat) : x ≤ snap x ∧ snap x ≤ x+1 := by
  cases snap_range x with
  | inl h => rw [h]; exact ⟨Nat.le_refl _,Nat.le_succ _⟩
  | inr h => rw [h]; exact ⟨Nat.le_succ _,Nat.le_refl _⟩

def drift (x : Nat) := snap (x+1)

theorem clean_path (n x : Nat) : run Nat.succ n x = x+n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem drift_path (n k : Nat) : run drift n (2*k) = 2*(k+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change snap (run drift n (2*k)+1) = _
    rw [ih,tie_up,← Nat.mul_succ]; rfl

theorem drift_residual (n k : Nat) :
    run drift n (2*k) = run Nat.succ n (2*k) + n := by
  rw [drift_path, clean_path, Nat.mul_add, Nat.mul_comm 2 n, Nat.mul_succ, Nat.mul_one,
      Nat.add_assoc]

theorem even_boundary (n k : Nat) :
    snap (run Nat.succ (2*n) (2*k)) = run Nat.succ (2*n) (2*k) := by
  rw [clean_path, ← Nat.mul_add, grid_fixed]

theorem neutral_separation (n k : Nat) (h : 1 < n) :
    snap (run Nat.succ n (2*k)) < run drift n (2*k) := by
  rw [drift_residual]
  exact Nat.lt_of_le_of_lt (boundary_bound _).2 (Nat.add_lt_add_left h _)

theorem neutral_sixteen :
    run Nat.succ 16 32 = 48 ∧ snap 48 = 48 ∧ run drift 16 32 = 64 ∧
    64 = 48 + 16 ∧ 16 ≥ 8*1 := by decide

/-- Grid indices in sixteenths. The unrounded next index is 3*x/2. -/
def expand (x : Nat) := halfUp (3*x)

theorem expand_local (x : Nat) : 3*x ≤ 2*expand x ∧ 2*expand x ≤ 3*x+1 :=
  boundary_bound (3*x)

theorem expand_first : 2*expand 1 = 3+1 := by decide

theorem expand_lower (n : Nat) :
    3^(n+1) + 3^n ≤ 2^(n+1) * run expand (n+1) 1 := by
  induction n with
  | zero => exact Nat.le_refl 4
  | succ n ih =>
    have h := Nat.mul_le_mul_right 3 ih
    rw [nat_add_mul_af, ← Nat.pow_succ, ← Nat.pow_succ, nat_mul_assoc_af, Nat.mul_comm _ 3] at h
    have g := Nat.mul_le_mul_left (2^(n+1)) (expand_local (run expand (n+1) 1)).1
    rw [← nat_mul_assoc_af _ 2, ← Nat.pow_succ] at g
    exact Nat.le_trans h g

set_option maxRecDepth 8192 in
theorem expand_samples :
    3^2 + 3^1 ≤ 2^2 * run expand 2 1 ∧ 3^4 + 3^3 ≤ 2^4 * run expand 4 1 ∧
    3^8 + 3^7 ≤ 2^8 * run expand 8 1 ∧ 3^16 + 3^15 ≤ 2^16 * run expand 16 1 :=
  ⟨expand_lower 1,expand_lower 3,expand_lower 7,expand_lower 15⟩

/-- Input noise in eighths, output in whole units. -/
def repeatStep (noise x : Nat) := (8*x+noise+4)/8

theorem repeater_fixed : repeatStep 1 1 = 1 := by decide

theorem repeater_stable (n : Nat) : run (repeatStep 1) n 1 = 1 :=
  run_fixed _ n 1 repeater_fixed

theorem repeater_threshold : repeatStep 3 1 = 1 ∧ repeatStep 4 1 = 2 ∧ repeatStep 5 1 = 2 :=
  by decide

theorem noise_twenty : run Nat.succ 20 8 = 28 ∧ 28 = 8+20 ∧
    run (repeatStep 1) 20 1 = 1 ∧ run (repeatStep 5) 20 1 = 21 := by decide

end LatentCodecDuality
