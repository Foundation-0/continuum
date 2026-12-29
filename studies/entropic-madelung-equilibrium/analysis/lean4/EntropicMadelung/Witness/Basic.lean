import EntropicMadelung.Basic

/-!
# Witnesses for `EntropicMadelung.Basic`

One theorem per list of premises, with explicit rational data, showing that the premises can hold together
(invariant I3 of `aletheia claims-lock`). The statements are those that the checker asks for, so constants and
operations are written out in full. The body of each `∃` is `True`, so its bound names are never used, and the
linter for unused names is off in this file.
-/

set_option linter.unusedVariables false

theorem EntropicMadelung.zero_add_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (a : R), True :=
  ⟨Rat, inferInstance, 1, trivial⟩

theorem EntropicMadelung.add_left_comm_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (a : R) (b : R) (c : R), True :=
  ⟨Rat, inferInstance, 1, 2, 2, trivial⟩

theorem EntropicMadelung.add_add_add_comm_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (a : R) (b : R) (c : R) (d : R), True :=
  ⟨Rat, inferInstance, 1, 2, 2, 1, trivial⟩

theorem EntropicMadelung.ind_true_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (p : Prop) (_ : Decidable p) (h : p), True :=
  ⟨Rat, inferInstance, True, inferInstance, trivial, trivial⟩

theorem EntropicMadelung.ind_false_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (p : Prop) (_ : Decidable p) (h : Not p), True :=
  ⟨Rat, inferInstance, False, inferInstance, id, trivial⟩

theorem EntropicMadelung.sum_congr_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (n : Nat) (f : Fin n → R) (g : Fin n → R) (h : ∀ (i : Fin n), Eq (f i) (g i)), True :=
  ⟨Rat, inferInstance, 2, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, fun _ => rfl, trivial⟩

theorem EntropicMadelung.sum_zero_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (n : Nat), True :=
  ⟨Rat, inferInstance, 2, trivial⟩

theorem EntropicMadelung.sum_add_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (n : Nat) (f : Fin n → R) (g : Fin n → R), True :=
  ⟨Rat, inferInstance, 2, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.mul_sum_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (n : Nat) (a : R) (f : Fin n → R), True :=
  ⟨Rat, inferInstance, 2, 1, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.sum_mul_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (n : Nat) (f : Fin n → R) (a : R), True :=
  ⟨Rat, inferInstance, 2, fun i => (i.1 : Rat) + 1, 1, trivial⟩

theorem EntropicMadelung.sum_swap_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (m : Nat) (n : Nat) (f : Fin m → Fin n → R), True :=
  ⟨Rat, inferInstance, 2, 2, fun i j => (i.1 : Rat) + 2 * j.1, trivial⟩

theorem EntropicMadelung.sum_ind_mul_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (n : Nat) (k : Fin n) (f : Fin n → R), True :=
  ⟨Rat, inferInstance, 2, 0, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.sumTo_congr_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (f : Nat → R) (g : Nat → R) (n : Nat) (h : ∀ (i : Nat), LT.lt i n → Eq (f i) (g i)), True :=
  ⟨Rat, inferInstance, fun i => (i : Rat), fun i => (i : Rat), 2, fun _ _ => rfl, trivial⟩

theorem EntropicMadelung.mul_sumTo_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (a : R) (f : Nat → R) (n : Nat), True :=
  ⟨Rat, inferInstance, 1, fun i => (i : Rat), 2, trivial⟩

theorem EntropicMadelung.sumTo_mul_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (f : Nat → R) (a : R) (n : Nat), True :=
  ⟨Rat, inferInstance, fun i => (i : Rat), 1, 2, trivial⟩

theorem EntropicMadelung.sum_eq_sumTo_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (n : Nat) (f : Nat → R), True :=
  ⟨Rat, inferInstance, 2, fun i => (i : Rat), trivial⟩

theorem EntropicMadelung.pow_succ_left_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (a : R) (n : Nat), True :=
  ⟨Rat, inferInstance, 1, 2, trivial⟩

theorem EntropicMadelung.add_neg_self_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (a : R), True :=
  ⟨Rat, inferInstance, 1, trivial⟩

theorem EntropicMadelung.sub_self_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (a : R), True :=
  ⟨Rat, inferInstance, 1, trivial⟩

theorem EntropicMadelung.sub_add_cancel_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (a : R) (b : R), True :=
  ⟨Rat, inferInstance, 1, 2, trivial⟩

theorem EntropicMadelung.add_left_cancel_satisfiable_witness :
    ∃ (R : Type) (x_2 : Lean.Grind.Ring R) (a : R) (b : R) (c : R) (h : Eq (HAdd.hAdd a b) (HAdd.hAdd a c)), True :=
  ⟨Rat, inferInstance, 1, 2, 2, by decide +kernel, trivial⟩

theorem EntropicMadelung.add_right_cancel_satisfiable_witness :
    ∃ (R : Type) (x_2 : Lean.Grind.Ring R) (a : R) (b : R) (c : R) (h : Eq (HAdd.hAdd b a) (HAdd.hAdd c a)), True :=
  ⟨Rat, inferInstance, 1, 2, 2, by decide +kernel, trivial⟩

theorem EntropicMadelung.eq_sub_of_add_satisfiable_witness :
    ∃ (R : Type) (x_2 : Lean.Grind.Ring R) (x : R) (a : R) (b : R) (h : Eq (HAdd.hAdd x b) a), True :=
  ⟨Rat, inferInstance, 1, 3, 2, by decide +kernel, trivial⟩

theorem EntropicMadelung.eq_neg_of_add_satisfiable_witness :
    ∃ (R : Type) (x_2 : Lean.Grind.Ring R) (a : R) (b : R) (h : Eq (HAdd.hAdd a b) 0), True :=
  ⟨Rat, inferInstance, 1, -1, by decide +kernel, trivial⟩

theorem EntropicMadelung.neg_add_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (a : R) (b : R), True :=
  ⟨Rat, inferInstance, 1, 2, trivial⟩

theorem EntropicMadelung.neg_zero_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R), True :=
  ⟨Rat, inferInstance, trivial⟩

theorem EntropicMadelung.neg_neg_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (a : R), True :=
  ⟨Rat, inferInstance, 1, trivial⟩

theorem EntropicMadelung.neg_mul_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (a : R) (b : R), True :=
  ⟨Rat, inferInstance, 1, 2, trivial⟩

theorem EntropicMadelung.mul_neg_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (a : R) (b : R), True :=
  ⟨Rat, inferInstance, 1, 2, trivial⟩

theorem EntropicMadelung.mul_sub_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (a : R) (b : R) (c : R), True :=
  ⟨Rat, inferInstance, 1, 2, 2, trivial⟩

theorem EntropicMadelung.sub_mul_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (a : R) (b : R) (c : R), True :=
  ⟨Rat, inferInstance, 1, 2, 2, trivial⟩

theorem EntropicMadelung.sub_split_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (a : R) (b : R) (c : R), True :=
  ⟨Rat, inferInstance, 1, 2, 2, trivial⟩

theorem EntropicMadelung.sum_neg_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (n : Nat) (f : Fin n → R), True :=
  ⟨Rat, inferInstance, 2, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.sum_sub_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (n : Nat) (f : Fin n → R) (g : Fin n → R), True :=
  ⟨Rat, inferInstance, 2, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.mul_left_comm_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.CommRing R) (a : R) (b : R) (c : R), True :=
  ⟨Rat, inferInstance, 1, 2, 2, trivial⟩

theorem EntropicMadelung.mul_mul_mul_comm_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.CommRing R) (a : R) (b : R) (c : R) (d : R), True :=
  ⟨Rat, inferInstance, 1, 2, 2, 1, trivial⟩

theorem EntropicMadelung.mul_div_cancel_left_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (m : K) (h : Ne m 0) (a : K), True :=
  ⟨Rat, inferInstance, 1, by decide +kernel, 1, trivial⟩

theorem EntropicMadelung.mul_left_cancel_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (m : K) (a : K) (b : K) (h : Ne m 0) (e : Eq (HMul.hMul m a) (HMul.hMul m b)), True :=
  ⟨Rat, inferInstance, 2, 3, 3, by decide +kernel, by decide +kernel, trivial⟩

theorem EntropicMadelung.succ_sub_of_le_satisfiable_witness :
    ∃ (s : Nat) (t : Nat) (h : LE.le s t), True :=
  ⟨2, 5, by decide, trivial⟩
