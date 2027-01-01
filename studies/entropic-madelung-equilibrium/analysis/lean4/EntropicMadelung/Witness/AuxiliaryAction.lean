import EntropicMadelung.AuxiliaryAction

/-!
# Witnesses for `EntropicMadelung.AuxiliaryAction`

One theorem per list of premises, with explicit rational data, showing that the premises can hold together
(invariant I3 of `aletheia claims-lock`). The statements are those that the checker asks for, so constants and
operations are written out in full. The body of each `∃` is `True`, so its bound names are never used, and the
linter for unused names is off in this file.
-/

set_option linter.unusedVariables false

theorem EntropicMadelung.mul_one_add_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (n : Nat) (H : EntropicMadelung.Mat n R) (X : EntropicMadelung.Mat n R) (i : Fin n) (j : Fin n), True :=
  ⟨Rat, inferInstance, 2, fun i j => (i.1 : Rat) + 2 * j.1, fun i j => (i.1 : Rat) + 2 * j.1, 0, 1, trivial⟩

theorem EntropicMadelung.sub_one_mul_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (n : Nat) (H : EntropicMadelung.Mat n R) (X : EntropicMadelung.Mat n R) (i : Fin n) (j : Fin n), True :=
  ⟨Rat, inferInstance, 2, fun i j => (i.1 : Rat) + 2 * j.1, fun i j => (i.1 : Rat) + 2 * j.1, 0, 1, trivial⟩

theorem EntropicMadelung.repaired_entry_zero_satisfiable_witness :
    ∃ (R : Type) (x_2 : Lean.Grind.Ring R) (n : Nat) (H : EntropicMadelung.Mat n R) (X : EntropicMadelung.Mat n R) (h : EntropicMadelung.OnShell H X) (i : Fin n) (j : Fin n), True :=
  ⟨Rat, inferInstance, 2, fun i j => (1 / 2 : Rat) * EntropicMadelung.Mat.one i j, EntropicMadelung.Mat.one, EntropicMadelung.printed_residual_example.1, 0, 1, trivial⟩

theorem EntropicMadelung.repaired_trace_zero_satisfiable_witness :
    ∃ (R : Type) (x_2 : Lean.Grind.Ring R) (n : Nat) (H : EntropicMadelung.Mat n R) (X : EntropicMadelung.Mat n R) (h : EntropicMadelung.OnShell H X), True :=
  ⟨Rat, inferInstance, 2, fun i j => (1 / 2 : Rat) * EntropicMadelung.Mat.one i j, EntropicMadelung.Mat.one, EntropicMadelung.printed_residual_example.1, trivial⟩

theorem EntropicMadelung.printed_eq_repaired_add_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (n : Nat) (H : EntropicMadelung.Mat n R) (X : EntropicMadelung.Mat n R) (i : Fin n) (j : Fin n), True :=
  ⟨Rat, inferInstance, 2, fun i j => (i.1 : Rat) + 2 * j.1, fun i j => (i.1 : Rat) + 2 * j.1, 0, 1, trivial⟩

theorem EntropicMadelung.printed_trace_eq_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (n : Nat) (H : EntropicMadelung.Mat n R) (X : EntropicMadelung.Mat n R), True :=
  ⟨Rat, inferInstance, 2, fun i j => (i.1 : Rat) + 2 * j.1, fun i j => (i.1 : Rat) + 2 * j.1, trivial⟩

theorem EntropicMadelung.printed_trace_residual_satisfiable_witness :
    ∃ (R : Type) (x_2 : Lean.Grind.Ring R) (n : Nat) (H : EntropicMadelung.Mat n R) (X : EntropicMadelung.Mat n R) (h : EntropicMadelung.OnShell H X), True :=
  ⟨Rat, inferInstance, 2, fun i j => (1 / 2 : Rat) * EntropicMadelung.Mat.one i j, EntropicMadelung.Mat.one, EntropicMadelung.printed_residual_example.1, trivial⟩

theorem EntropicMadelung.printed_value_iff_satisfiable_witness :
    ∃ (R : Type) (x_2 : Lean.Grind.Ring R) (n : Nat) (H : EntropicMadelung.Mat n R) (X : EntropicMadelung.Mat n R) (h : EntropicMadelung.OnShell H X) (l : R), True :=
  ⟨Rat, inferInstance, 2, fun i j => (1 / 2 : Rat) * EntropicMadelung.Mat.one i j, EntropicMadelung.Mat.one, EntropicMadelung.printed_residual_example.1, 1, trivial⟩

theorem EntropicMadelung.printed_residual_example_satisfiable_witness_1 :
    ∃ (i : Fin 2) (j : Fin 2), True :=
  ⟨0, 1, trivial⟩

theorem EntropicMadelung.Mat2.det_mul_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.CommRing R) (M : EntropicMadelung.Mat2 R) (N : EntropicMadelung.Mat2 R), True :=
  ⟨Rat, inferInstance, ⟨1, 2, 3, 4⟩, ⟨1, 2, 3, 4⟩, trivial⟩

theorem EntropicMadelung.Mat2.quarter_turn_sq_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.CommRing R), True :=
  ⟨Rat, inferInstance, trivial⟩

theorem EntropicMadelung.Mat2.rot_mul_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.CommRing R) (c : R) (s : R) (c' : R) (s' : R), True :=
  ⟨Rat, inferInstance, 2, 1, 1, 1, trivial⟩

theorem EntropicMadelung.Mat2.det_rot_satisfiable_witness :
    ∃ (R : Type) (x_2 : Lean.Grind.CommRing R) (c : R) (s : R) (h : Eq (HAdd.hAdd (HMul.hMul c c) (HMul.hMul s s)) 1), True :=
  ⟨Rat, inferInstance, 3 / 5, 4 / 5, by decide +kernel, trivial⟩

theorem EntropicMadelung.Mat2.negOne_on_rotation_group_satisfiable_witness_1 :
    ∃ (R : Type) (x_2 : Lean.Grind.CommRing R) (T : Type) (x_4 : Add T) (c : T → R) (s : T → R) (hc : ∀ (x y : T), Eq (c (HAdd.hAdd x y)) (HSub.hSub (HMul.hMul (c x) (c y)) (HMul.hMul (s x) (s y)))) (hs : ∀ (x y : T), Eq (s (HAdd.hAdd x y)) (HAdd.hAdd (HMul.hMul (s x) (c y)) (HMul.hMul (c x) (s y)))) (p : T) (hcp : Eq (c p) (-1)) (hsp : Eq (s p) 0) (x : T) (y : T), True :=
  ⟨Rat, inferInstance, Nat, inferInstance, fun x => if x % 2 = 0 then 1 else -1, fun _ => 0, by intro x y; grind, by intro x y; grind, 1, rfl, rfl, 1, 2, trivial⟩

theorem EntropicMadelung.Mat2.negOne_on_rotation_group_satisfiable_witness :
    ∃ (R : Type) (x_2 : Lean.Grind.CommRing R) (T : Type) (x_4 : Add T) (c : T → R) (s : T → R) (hc : ∀ (x y : T), Eq (c (HAdd.hAdd x y)) (HSub.hSub (HMul.hMul (c x) (c y)) (HMul.hMul (s x) (s y)))) (hs : ∀ (x y : T), Eq (s (HAdd.hAdd x y)) (HAdd.hAdd (HMul.hMul (s x) (c y)) (HMul.hMul (c x) (s y)))) (p : T) (hcp : Eq (c p) (-1)) (hsp : Eq (s p) 0), True :=
  ⟨Rat, inferInstance, Nat, inferInstance, fun x => if x % 2 = 0 then 1 else -1, fun _ => 0, by intro x y; grind, by intro x y; grind, 1, rfl, rfl, trivial⟩

theorem EntropicMadelung.Mat2.lorentz_path_satisfiable_witness :
    ∃ (R : Type) (x_2 : Lean.Grind.CommRing R) (c : R) (s : R) (h : Eq (HAdd.hAdd (HMul.hMul c c) (HMul.hMul s s)) 1), True :=
  ⟨Rat, inferInstance, 3 / 5, 4 / 5, by decide +kernel, trivial⟩

theorem EntropicMadelung.Mat2.culver_spectrum_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, trivial⟩

theorem EntropicMadelung.Mat2.culver_negative_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (x : K) (y : K) (h : Or (Ne x 0) (Ne y 0)), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 0, .inl (by decide +kernel), trivial⟩

theorem EntropicMadelung.Mat2.culver_not_square_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (S : EntropicMadelung.Mat2 K), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨1, 2, 3, 4⟩, trivial⟩

theorem EntropicMadelung.Mat2.culver_not_on_group_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (f : K → EntropicMadelung.Mat2 K) (h : ∀ (s t : K), Eq (f (HAdd.hAdd s t)) (EntropicMadelung.Mat2.mul (f s) (f t))) (t : K), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun t => ⟨1, t, 0, 1⟩, by
    intro s t
    simp only [EntropicMadelung.Mat2.mul, EntropicMadelung.Mat2.mk.injEq]
    grind, 1, trivial⟩
