import EntropicMadelung.QuadraticInstability

/-!
# Witnesses for `EntropicMadelung.QuadraticInstability`

One theorem per list of premises, with explicit rational data, showing that the premises can hold together
(invariant I3 of `aletheia claims-lock`). The statements are those that the checker asks for, so constants and
operations are written out in full. The body of each `∃` is `True`, so its bound names are never used, and the
linter for unused names is off in this file.
-/

set_option linter.unusedVariables false

theorem EntropicMadelung.three_a_add_b_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (x : K) (y : K) (u : K), True :=
  ⟨Rat, inferInstance, 1, 1, 1, trivial⟩

theorem EntropicMadelung.spin0_zero_iff_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (β : K) (x : K) (y : K) (u : K) (hβ : Ne β 0) (h : Ne (HAdd.hAdd (HMul.hMul 3 (EntropicMadelung.coefA x y u)) (EntropicMadelung.coefB x y u)) 0) (z : K), True :=
  ⟨Rat, inferInstance, 1, 1, 1, 1, by decide +kernel, by decide +kernel, 1, trivial⟩

theorem EntropicMadelung.ratio_of_a_zero_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (β : K) (x : K) (y : K) (u : K) (ha : Eq (EntropicMadelung.coefA x y u) 0), True :=
  ⟨Rat, inferInstance, 1, 1, 1, 1, by decide +kernel, trivial⟩

theorem EntropicMadelung.ricci_masses_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (β : K), True :=
  ⟨Rat, inferInstance, 1, trivial⟩

theorem EntropicMadelung.spin2_zero_iff_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (β : K) (x : K) (y : K) (u : K) (hβ : Ne β 0) (h : Ne (EntropicMadelung.coefB x y u) 0) (z : K), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 1, 1, 1, by decide +kernel, by decide +kernel, 1, trivial⟩

theorem EntropicMadelung.coef_pos_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (x : K) (y : K) (u : K) (hx : LE.le 0 x) (hy : LE.le 0 y) (hb : LT.lt (0 : K) (HAdd.hAdd y (HMul.hMul 4 u))), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 1, 1, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

theorem EntropicMadelung.pole_product_eq_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (β : K) (x : K) (y : K) (u : K) (hβ : Ne β 0) (hb : Ne (EntropicMadelung.coefB x y u) 0) (hd : Ne (HAdd.hAdd (HMul.hMul 3 (EntropicMadelung.coefA x y u)) (EntropicMadelung.coefB x y u)) 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 1, 1, 1, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

theorem EntropicMadelung.pole_product_neg_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (β : K) (x : K) (y : K) (u : K) (hx : LE.le 0 x) (hy : LE.le 0 y) (hb : LT.lt (0 : K) (HAdd.hAdd y (HMul.hMul 4 u))) (hβ : Ne β 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 1, 1, 1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

theorem EntropicMadelung.opposite_signs_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (β : K) (x : K) (y : K) (u : K) (hx : LE.le 0 x) (hy : LE.le 0 y) (hb : LT.lt (0 : K) (HAdd.hAdd y (HMul.hMul 4 u))) (hβ : Ne β 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 1, 1, 1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

theorem EntropicMadelung.three_block_masses_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (β : K), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, trivial⟩

theorem EntropicMadelung.scalar_only_satisfiable_witness_1 :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (β : K) (x : K) (hx : LT.lt 0 x) (hβ : Ne β 0) (z : K), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 1, by decide +kernel, by decide +kernel, 1, trivial⟩

theorem EntropicMadelung.scalar_only_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (β : K) (x : K) (hx : LT.lt 0 x) (hβ : Ne β 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 1, by decide +kernel, by decide +kernel, trivial⟩

theorem EntropicMadelung.nonneg_dichotomy_satisfiable_witness_1 :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (x : K) (y : K) (u : K) (hx : LE.le 0 x) (hy : LE.le 0 y) (hu : LE.le 0 u) (β : K) (_ : Ne β 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 1, 1, by decide +kernel, by decide +kernel, by decide +kernel, 1, by decide +kernel, trivial⟩

theorem EntropicMadelung.nonneg_dichotomy_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (x : K) (y : K) (u : K) (hx : LE.le 0 x) (hy : LE.le 0 y) (hu : LE.le 0 u), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 1, 1, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

theorem EntropicMadelung.signed_weights_control_satisfiable_witness_1 :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (β : K) (_ : Ne β 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, by decide +kernel, trivial⟩

theorem EntropicMadelung.signed_weights_control_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, trivial⟩
