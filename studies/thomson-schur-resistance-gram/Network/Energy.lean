import Network.Polynomial
namespace Network

def weight (r i : Vec) : Vec := fun e => r e * i e
def energy (m : Nat) (r i : Vec) := dot m (weight r i) i

theorem expandEnergy (m : Nat) (r i d : Vec) (h : dot m (weight r i) d = 0) :
    energy m r (vecAdd i d) = energy m r i + energy m r d := by
  have a : energy m r (vecAdd i d) =
      dot m (vecAdd (weight r i) (weight r d)) (vecAdd i d) := by
    apply finSum_ext
    intro e _
    exact congrArg (· * (i e + d e)) (imul_add (r e) (i e) (d e))
  have b : dot m (weight r d) i = dot m (weight r i) d := by
    apply finSum_ext
    intro e _
    change r e * d e * i e = r e * i e * d e
    rw [imul_assoc, imul_comm (d e), imul_assoc]
  rw [a, dot_add_left, dot_add_right, dot_add_right, b, h, iadd_zero, izero_add]
  rfl

def divAt (m : Nat) (B : Mat) (d : Vec) (u : Nat) := dot m (B u) d
def dropAt (n : Nat) (B : Mat) (v : Vec) (e : Nat) := dot n (matT B e) v

theorem green (n m : Nat) (B : Mat) (v d : Vec) :
    dot m (dropAt n B v) d = dot n v (divAt m B d) := by
  unfold divAt dropAt dot matT
  have h := finSum_ext m _ _ (fun e _ =>
    (finSum_scale_right n (d e) (fun u => B u e * v u)).symm)
  rw [h, finSum_swap]
  apply finSum_ext
  intro u _
  rw [← finSum_scale]
  apply finSum_ext
  intro e _
  rw [imul_comm (B u e), imul_assoc]

def Cycle (n m : Nat) (B : Mat) (d : Vec) :=
  ∀ u, u < n → divAt m B d u = 0

theorem thomson (n m : Nat) (B : Mat) (r i v d : Vec)
    (ohm : ∀ e, e < m → r e * i e = dropAt n B v e)
    (cycle : Cycle n m B d) :
    energy m r (vecAdd i d) = energy m r i + energy m r d := by
  apply expandEnergy
  have h : dot m (weight r i) d = dot m (dropAt n B v) d :=
    finSum_ext m _ _ fun e he => congrArg (· * d e) (ohm e he)
  rw [h, green, ← finSum_zero n]
  apply finSum_ext
  intro u hu
  rw [cycle u hu, imul_zero]

theorem cycleAdd {n m : Nat} {B : Mat} {a b : Vec}
    (ha : Cycle n m B a) (hb : Cycle n m B b) (x y : Int) :
    Cycle n m B (vecAdd (vecScale x a) (vecScale y b)) := by
  intro u hu
  unfold divAt
  rw [dot_add_right, dot_scale_right, dot_scale_right, show dot m (B u) a = 0 from ha u hu,
      show dot m (B u) b = 0 from hb u hu, imul_zero, imul_zero, iadd_zero]

theorem twoCycles (n m : Nat) (B : Mat) (r i v a b : Vec) (x y : Int)
    (ohm : ∀ e, e < m → r e * i e = dropAt n B v e)
    (ha : Cycle n m B a) (hb : Cycle n m B b) :
    let d := vecAdd (vecScale x a) (vecScale y b)
    energy m r (vecAdd i d) = energy m r i + energy m r d :=
  thomson n m B r i v _ ohm (cycleAdd ha hb x y)

theorem threeCycles (n m : Nat) (B : Mat) (r i v a b c : Vec) (x y z : Int)
    (ohm : ∀ e, e < m → r e * i e = dropAt n B v e)
    (ha : Cycle n m B a) (hb : Cycle n m B b) (hc : Cycle n m B c) :
    let d := vecAdd (vecScale 1 (vecAdd (vecScale x a) (vecScale y b))) (vecScale z c)
    energy m r (vecAdd i d) = energy m r i + energy m r d :=
  thomson n m B r i v _ ohm (cycleAdd (cycleAdd ha hb x y) hc 1 z)

theorem nonnegWeight {r : Int} (hr : 1 ≤ r) : 0 ≤ r :=
  ile_trans_af (by decide +kernel : (0:Int) ≤ 1) hr

theorem energyNonneg (m : Nat) (r d : Vec) (hr : ∀ e, e < m → 1 ≤ r e) :
    0 ≤ energy m r d := by
  apply finSum_nonneg
  intro e he
  change 0 ≤ r e * d e * d e
  rw [imul_assoc]
  exact imul_nonneg_af (nonnegWeight (hr e he)) (isq_nonneg_af _)

theorem cancelPositive {r x : Int} (hr : 1 ≤ r) (h : r*x = 0) : x = 0 := by
  have a := int_nonneg_of_mul_pos_left hr (show 0 ≤ r*x by rw [h]; exact ile_refl_af _)
  have b := int_nonneg_of_mul_pos_left hr (show 0 ≤ r*(-x) by
    rw [imul_neg, h]; exact ile_refl_af 0)
  exact (int_eq_zero_of_add_nonneg a b (iadd_neg_right _)).1

theorem zeroEnergy (m : Nat) (r d : Vec) (hr : ∀ e, e < m → 1 ≤ r e) :
    energy m r d = 0 ↔ ∀ e, e < m → d e = 0 := by
  constructor
  · induction m with
    | zero => exact fun _ e he => False.elim (Nat.not_lt_zero e he)
    | succ m ih =>
      intro h
      have hm := hr m (Nat.lt_succ_self m)
      have hs : ∀ e, e < m → 1 ≤ r e := fun e he => hr e (Nat.lt_succ_of_lt he)
      change energy m r d + r m * d m * d m = 0 at h
      rw [imul_assoc] at h
      have p := int_eq_zero_of_add_nonneg (energyNonneg m r d hs)
        (imul_nonneg_af (nonnegWeight hm) (isq_nonneg_af (d m))) h
      intro e he
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ he) with eq | lt
      · rw [eq]; exact int_eq_zero_of_sq_zero (cancelPositive hm p.2)
      · exact ih hs p.1 e lt
  · intro h
    rw [← finSum_zero m]
    apply finSum_ext
    intro e he
    change r e * d e * d e = 0
    rw [h e he, imul_zero]

theorem minimumEnergy (m : Nat) (r i d : Vec) (hr : ∀ e, e < m → 1 ≤ r e)
    (splitEnergy : energy m r (vecAdd i d) = energy m r i + energy m r d) :
    energy m r i ≤ energy m r (vecAdd i d) ∧
    (energy m r (vecAdd i d) = energy m r i ↔ ∀ e, e < m → d e = 0) := by
  rw [splitEnergy]
  have a := iadd_le_iadd_af (ile_refl_af (energy m r i)) (energyNonneg m r d hr)
  rw [iadd_zero] at a
  refine ⟨a, fun h => (zeroEnergy m r d hr).mp (iadd_left_cancel
    (h.trans (iadd_zero _).symm)), ?_⟩
  intro h
  rw [(zeroEnergy m r d hr).mpr h, iadd_zero]
end Network
