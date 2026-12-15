import LatentCodecDuality.Arithmetic
import LatentCodecDuality.Core

namespace LatentCodecDuality

def latentCost (t : Nat) := t*64*64 + 2*64*32768
def tokenCost (t : Nat) := t*(64*64 + 2*64*32768)

theorem cost_factor (t : Nat) : latentCost t = (t+1024)*4096 := by
  unfold latentCost
  rw [nat_mul_assoc_af, nat_add_mul_af]

theorem token_factor (t : Nat) : tokenCost t = t*1025*4096 := by
  rw [nat_mul_assoc_af]; rfl

theorem cost_crossover : tokenCost 1 = latentCost 1 := by decide

theorem cost_excess (t : Nat) :
    tokenCost (t+1) = latentCost (t+1) + t*4194304 := by
  unfold tokenCost latentCost
  rw [Nat.mul_add, nat_mul_assoc_af, nat_add_mul_af t 1 (2*64*32768), Nat.one_mul,
      Nat.add_comm (t*(2*64*32768)), ← Nat.add_assoc, nat_mul_assoc_af (t+1) 64 64]

theorem cost_strict (t : Nat) (h : 0 < t) : latentCost (t+1) < tokenCost (t+1) := by
  rw [cost_excess]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos h (by decide))

theorem ratio_increases (a b c : Nat) (h : a < b) (p : 0 < c) :
    a*(c+1)*(b+c) < b*(c+1)*(a+c) := by
  have g (x y : Nat) : x*(c+1)*(y+c) = (x*y+x*c)*(c+1) := by
    rw [nat_mul_assoc_af, Nat.mul_comm (c+1), ← nat_mul_assoc_af, Nat.mul_add x]
  rw [g, g b, Nat.mul_comm b a]
  exact Nat.mul_lt_mul_of_pos_right
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h p) _) (Nat.succ_pos _)

theorem ratio_gap (t c : Nat) : (t+c)*(c+1) = t*(c+1) + c*(c+1) :=
  nat_add_mul_af _ _ _

theorem ratio_ceiling (t : Nat) : t*1025 < (t+1024)*1025 :=
  Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right (by decide)) (by decide)

theorem cost_half_limit : 2*tokenCost 1024 = 1025*latentCost 1024 := by decide

/-- Scores use the numerator of 2H. Each step doubles the denominator. -/
abbrev Scores := Nat × Nat × Nat × Nat
def H (v : Scores) : Scores := (v.1,2*v.2.1,4*v.2.2.1,10*v.2.2.2)
def weights : Scores := (4,3,2,1)
def firstOnly : Scores := (10,0,0,0)

theorem score_channels (v : Scores) :
    H (H v) = (v.1,4*v.2.1,16*v.2.2.1,100*v.2.2.2) := by
  unfold H
  dsimp only
  rw [← nat_mul_assoc_af, ← nat_mul_assoc_af 4, ← nat_mul_assoc_af 10]

theorem last_channel (n : Nat) (v : Scores) :
    (run H n v).2.2.2 = 10^n*v.2.2.2 := by
  induction n with
  | zero => exact (Nat.one_mul _).symm
  | succ n ih =>
    change 10*(run H n v).2.2.2 = _
    rw [ih, Nat.pow_succ, Nat.mul_comm _ 10, nat_mul_assoc_af]

theorem no_revival (n : Nat) (v : Scores) (h : v.2.2.2 = 0) :
    (run H n v).2.2.2 = 0 := by rw [last_channel,h,Nat.mul_zero]

theorem prior_max : weights.1 > weights.2.1 ∧ weights.1 > weights.2.2.1 ∧
    weights.1 > weights.2.2.2 := by decide

theorem posterior_scores : run H 2 weights = (4,12,32,100) := by decide

theorem posterior_max : let w := run H 2 weights
    w.2.2.2 > w.1 ∧ w.2.2.2 > w.2.1 ∧ w.2.2.2 > w.2.2.1 ∧ w.2.2.2 = 25*w.1 := by
  decide

theorem collapsed_path (n : Nat) : run H n firstOnly = firstOnly :=
  run_fixed H n firstOnly (by decide)

end LatentCodecDuality
