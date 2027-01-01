import EntropicMadelung.Order

/-!
# Witnesses for `EntropicMadelung.Order`

One theorem per list of premises, with explicit rational data, showing that the premises can hold together
(invariant I3 of `aletheia claims-lock`). The statements are those that the checker asks for, so constants and
operations are written out in full. The body of each `∃` is `True`, so its bound names are never used, and the
linter for unused names is off in this file.
-/

set_option linter.unusedVariables false

theorem EntropicMadelung.mul_self_nonneg_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (a : K), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, trivial⟩

theorem EntropicMadelung.mul_self_pos_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (a : K) (h : Ne a 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, by decide +kernel, trivial⟩

theorem EntropicMadelung.div_pos_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (a : K) (b : K) (ha : LT.lt 0 a) (hb : LT.lt 0 b), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 2, by decide +kernel, by decide +kernel, trivial⟩

theorem EntropicMadelung.sum_nonneg_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (n : Nat) (f : Fin n → K) (h : ∀ (i : Fin n), LE.le (0 : K) (f i)), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 2, fun i => (i.1 : Rat) + 1, by decide +kernel, trivial⟩

theorem EntropicMadelung.le_sum_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (n : Nat) (f : Fin n → K) (h : ∀ (i : Fin n), LE.le (0 : K) (f i)) (k : Fin n), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 2, fun i => (i.1 : Rat) + 1, by decide +kernel, 0, trivial⟩

theorem EntropicMadelung.no_linear_term_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (c : K) (k : K) (h : ∀ (x : K), LE.le (0 : K) (HAdd.hAdd (HMul.hMul c x) (HMul.hMul k (HMul.hMul x x)))), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 0, 1, fun x => by
    have h := EntropicMadelung.mul_self_nonneg x
    grind, trivial⟩

theorem EntropicMadelung.Within.mono_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (B : K) (C : K) (y : K) (h : EntropicMadelung.Within B y) (hBC : LE.le B C), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 2, 3, -1, ⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, trivial⟩

theorem EntropicMadelung.Within.add_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (A : K) (B : K) (x : K) (y : K) (hx : EntropicMadelung.Within A x) (hy : EntropicMadelung.Within B y), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 2, 1, -1, ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, trivial⟩

theorem EntropicMadelung.Within.neg_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (A : K) (x : K) (hx : EntropicMadelung.Within A x), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 1, ⟨by decide +kernel, by decide +kernel⟩, trivial⟩

theorem EntropicMadelung.Within.mul_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (A : K) (B : K) (x : K) (y : K) (hx : EntropicMadelung.Within A x) (hy : EntropicMadelung.Within B y), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 2, 1, -1, ⟨by decide +kernel, by decide +kernel⟩, ⟨by decide +kernel, by decide +kernel⟩, trivial⟩

theorem EntropicMadelung.exists_within_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (y : K), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, trivial⟩
