import EntropicMadelung.RotatingHorizon

/-!
# Witnesses for `EntropicMadelung.RotatingHorizon`

One theorem per list of premises, with explicit rational data, showing that the premises can hold together
(invariant I3 of `aletheia claims-lock`). The statements are those that the checker asks for, so constants and
operations are written out in full. The body of each `∃` is `True`, so its bound names are never used, and the
linter for unused names is off in this file.
-/

set_option linter.unusedVariables false

theorem EntropicMadelung.eval_add_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (p : List K) (x : K) (h : K), True :=
  ⟨Rat, inferInstance, [1, 2], 1, 1, trivial⟩

theorem EntropicMadelung.evalD_add_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (p : List K) (x : K) (h : K), True :=
  ⟨Rat, inferInstance, [1, 2], 1, 1, trivial⟩

theorem EntropicMadelung.evalDual_eq_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (p : List K) (z : EntropicMadelung.Dual K), True :=
  ⟨Rat, inferInstance, [1, 2], ⟨1, 1⟩, trivial⟩

theorem EntropicMadelung.root_shift_iff_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (p0 : List K) (p2 : List K) (r0 : K) (h0 : Eq (EntropicMadelung.eval p0 r0) 0) (h1 : Ne (EntropicMadelung.evalD p0 r0) 0) (d : K), True :=
  ⟨Rat, inferInstance, [3, -4, 1], [1], 1, by decide +kernel, by decide +kernel, 1 / 2, trivial⟩

theorem EntropicMadelung.root_shift_residual_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (p0 : List K) (p2 : List K) (r0 : K) (d : K) (h0 : Eq (EntropicMadelung.eval p0 r0) 0) (h1 : Ne (EntropicMadelung.evalD p0 r0) 0) (hd : Eq d (HDiv.hDiv (Neg.neg (EntropicMadelung.eval p2 r0)) (EntropicMadelung.evalD p0 r0))) (s : K), True :=
  ⟨Rat, inferInstance, [3, -4, 1], [1], 1, 1 / 2, by decide +kernel, by decide +kernel, by decide +kernel, 1, trivial⟩

theorem EntropicMadelung.eval_linMul_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (r : K) (q : List K) (x : K), True :=
  ⟨Rat, inferInstance, 1, [1, 2], 1, trivial⟩

theorem EntropicMadelung.evalD_linMul_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (r : K) (q : List K) (x : K), True :=
  ⟨Rat, inferInstance, 1, [1, 2], 1, trivial⟩

theorem EntropicMadelung.eval_rootPow_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (r : K) (m : Nat) (g : List K) (x : K), True :=
  ⟨Rat, inferInstance, 1, 2, [1, 2], 1, trivial⟩

theorem EntropicMadelung.surface_gravity_ne_zero_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (slope : K) (r : K) (s : K) (h : Ne slope 0) (h2 : Ne (HMul.hMul 2 (HAdd.hAdd (HMul.hMul r r) s)) 0), True :=
  ⟨Rat, inferInstance, 1, 1, 1, by decide +kernel, by decide +kernel, trivial⟩

theorem EntropicMadelung.rem_bounded_satisfiable_witness_1 :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (p : List K) (x : K) (B : K) (_ : And (LE.le 0 B) (∀ (h : K), EntropicMadelung.Within 1 h → And (EntropicMadelung.Within B (EntropicMadelung.rem2 p x h)) (EntropicMadelung.Within B (EntropicMadelung.remD p x h)))) (h : K) (_ : EntropicMadelung.Within 1 h), True :=
  by
  obtain ⟨t, ht⟩ := EntropicMadelung.rem_bounded [1, 2] (1 : Rat)
  exact ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, [1, 2], 1, t, ht, 0, ⟨by decide +kernel, by decide +kernel⟩, trivial⟩

theorem EntropicMadelung.rem_bounded_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (p : List K) (x : K), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, [1, 2], 1, trivial⟩

theorem EntropicMadelung.small_of_bound_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (B : K) (t : K) (e : K) (y : K) (ht : LE.le 0 t) (he : LT.lt 0 e) (h : LE.le (HMul.hMul t (HAdd.hAdd B 1)) e) (hy : EntropicMadelung.Within (HMul.hMul t B) y), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 1 / 2, 1, 1 / 4, by decide +kernel, by decide +kernel, by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, trivial⟩

theorem EntropicMadelung.exists_radius_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (B : K) (e : K) (hB : LE.le 0 B) (he : LT.lt 0 e), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 1, by decide +kernel, by decide +kernel, trivial⟩

theorem EntropicMadelung.eval_pos_near_satisfiable_witness_1 :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (g : List K) (r : K) (h : LT.lt (0 : K) (EntropicMadelung.eval g r)) (t : K) (_ : And (LT.lt 0 t) (∀ (e : K), EntropicMadelung.Within t e → LT.lt (0 : K) (EntropicMadelung.eval g (HAdd.hAdd r e)))) (e : K) (_ : EntropicMadelung.Within t e), True :=
  by
  obtain ⟨t, ht⟩ := EntropicMadelung.eval_pos_near (g := [1, 1]) (r := (1 : Rat)) (by decide +kernel)
  exact ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, [1, 1], 1, by decide +kernel, t, ht, 0, ⟨by have h := ht.1; grind, by have h := ht.1; grind⟩, trivial⟩

theorem EntropicMadelung.eval_pos_near_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (g : List K) (r : K) (h : LT.lt (0 : K) (EntropicMadelung.eval g r)), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, [1, 1], 1, by decide +kernel, trivial⟩

theorem EntropicMadelung.eval_neg_near_satisfiable_witness_1 :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (g : List K) (r : K) (h : LT.lt (EntropicMadelung.eval g r) 0) (t : K) (_ : And (LT.lt 0 t) (∀ (e : K), EntropicMadelung.Within t e → LT.lt (EntropicMadelung.eval g (HAdd.hAdd r e)) 0)) (e : K) (_ : EntropicMadelung.Within t e), True :=
  by
  obtain ⟨t, ht⟩ := EntropicMadelung.eval_neg_near (g := [-5, 1]) (r := (1 : Rat)) (by decide +kernel)
  exact ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, [-5, 1], 1, by decide +kernel, t, ht, 0, ⟨by have h := ht.1; grind, by have h := ht.1; grind⟩, trivial⟩

theorem EntropicMadelung.eval_neg_near_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (g : List K) (r : K) (h : LT.lt (EntropicMadelung.eval g r) 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, [-5, 1], 1, by decide +kernel, trivial⟩

theorem EntropicMadelung.slope_survives_satisfiable_witness_1 :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (p0 : List K) (r0 : K) (h1 : Ne (EntropicMadelung.evalD p0 r0) 0) (p2 : List K) (t : K) (_ : And (LT.lt 0 t) (∀ (e s : K), EntropicMadelung.Within t e → EntropicMadelung.Within t s → Ne (HAdd.hAdd (EntropicMadelung.evalD p0 (HAdd.hAdd r0 e)) (HMul.hMul s (EntropicMadelung.evalD p2 (HAdd.hAdd r0 e)))) 0)) (e : K) (s : K) (_ : EntropicMadelung.Within t e) (_ : EntropicMadelung.Within t s), True :=
  by
  obtain ⟨t, ht⟩ := EntropicMadelung.slope_survives (p0 := [3, -4, 1]) (r0 := (1 : Rat)) (by decide +kernel) [1]
  exact ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, [3, -4, 1], 1, by decide +kernel, [1], t, ht, 0, 0, ⟨by have h := ht.1; grind, by have h := ht.1; grind⟩, ⟨by have h := ht.1; grind, by have h := ht.1; grind⟩, trivial⟩

theorem EntropicMadelung.slope_survives_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (p0 : List K) (r0 : K) (h1 : Ne (EntropicMadelung.evalD p0 r0) 0) (p2 : List K), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, [3, -4, 1], 1, by decide +kernel, [1], trivial⟩

theorem EntropicMadelung.slope_stays_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (D0 : K → K) (D2 : K → K) (I : K → Prop) (c : K) (L : K) (s : K) (h0 : ∀ (r : K), I r → LE.le (D0 r) (Neg.neg c)) (h2 : ∀ (r : K), I r → LE.le (D2 r) L) (hs : LE.le 0 s) (hsL : LT.lt (HMul.hMul s L) c) (r : K) (hr : I r), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun r => 2 * r - 4, fun _ => 0, fun r => r ≤ 3 / 2, 1, 0, 1, by intro r hr; grind, fun _ _ => Rat.le_refl, by decide +kernel, by decide +kernel, 1, by decide +kernel, trivial⟩

theorem EntropicMadelung.pow_pos_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (x : K) (h : LT.lt 0 x) (m : Nat), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 2, by decide +kernel, 3, trivial⟩

theorem EntropicMadelung.even_pow_pos_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (x : K) (h : Ne x 0) (m : Nat) (hm : Eq (HMod.hMod m 2) 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, -2, by decide +kernel, 2, by decide +kernel, trivial⟩

theorem EntropicMadelung.inner_multiplicity_odd_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (rm : K) (rp : K) (m : Nat) (g : List K) (h : EntropicMadelung.HorizonProfile (EntropicMadelung.rootPow rm m g) rm rp) (hg : Ne (EntropicMadelung.eval g rm) 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 3, 3, [-3, 1], EntropicMadelung.triple_inner_attained.1, by decide +kernel, trivial⟩

theorem EntropicMadelung.degenerate_inner_ge_three_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (rm : K) (rp : K) (m : Nat) (g : List K) (h : EntropicMadelung.HorizonProfile (EntropicMadelung.rootPow rm m g) rm rp) (hg : Ne (EntropicMadelung.eval g rm) 0) (hd : Eq (EntropicMadelung.evalD (EntropicMadelung.rootPow rm m g) rm) 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 3, 3, [-3, 1], EntropicMadelung.triple_inner_attained.1, by decide +kernel, EntropicMadelung.triple_inner_attained.2, trivial⟩

theorem EntropicMadelung.inner_not_double_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (rm : K) (rp : K) (g : List K) (hg : Ne (EntropicMadelung.eval g rm) 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 1, [1, 2], by decide +kernel, trivial⟩

theorem EntropicMadelung.center_sign_parity_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (rp : K) (rm : K) (q : K) (m : Nat) (hp : LT.lt 0 rp) (hm : Ne rm 0) (hq : LT.lt 0 q) (h : LT.lt (0 : K) (HMul.hMul (HMul.hMul (HSub.hSub 0 rp) (HPow.hPow (HSub.hSub 0 rm) m)) q)), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 3, 1, 1, 3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

theorem EntropicMadelung.triple_inner_attained_satisfiable_witness_1 :
    ∃ (center_pos : LT.lt (0 : Rat) (EntropicMadelung.eval (EntropicMadelung.rootPow (1 : Rat) 3 (List.cons (-3) (List.cons 1 List.nil))) 0)) (inner_gt : LT.lt (0 : Rat) 1) (inner_lt : LT.lt (1 : Rat) 3) (outer_root : Eq (EntropicMadelung.eval (EntropicMadelung.rootPow (1 : Rat) 3 (List.cons (-3) (List.cons 1 List.nil))) 3) 0) (outer_simple : Ne (EntropicMadelung.evalD (EntropicMadelung.rootPow (1 : Rat) 3 (List.cons (-3) (List.cons 1 List.nil))) 3) 0) (pos_inside : ∀ (r : Rat), LT.lt (0 : Rat) r → LT.lt r 1 → LT.lt (0 : Rat) (EntropicMadelung.eval (EntropicMadelung.rootPow (1 : Rat) 3 (List.cons (-3) (List.cons 1 List.nil))) r)) (neg_between : ∀ (r : Rat), LT.lt (1 : Rat) r → LT.lt r 3 → LT.lt (EntropicMadelung.eval (EntropicMadelung.rootPow (1 : Rat) 3 (List.cons (-3) (List.cons 1 List.nil))) r) 0) (r : Rat) (_ : LT.lt (0 : Rat) r) (_ : LT.lt r 1), True :=
  ⟨EntropicMadelung.triple_inner_attained.1.center_pos, EntropicMadelung.triple_inner_attained.1.inner_gt, EntropicMadelung.triple_inner_attained.1.inner_lt, EntropicMadelung.triple_inner_attained.1.outer_root, EntropicMadelung.triple_inner_attained.1.outer_simple, EntropicMadelung.triple_inner_attained.1.pos_inside, EntropicMadelung.triple_inner_attained.1.neg_between, 1 / 2, by decide +kernel, by decide +kernel, trivial⟩

theorem EntropicMadelung.triple_inner_attained_satisfiable_witness_2 :
    ∃ (center_pos : LT.lt (0 : Rat) (EntropicMadelung.eval (EntropicMadelung.rootPow (1 : Rat) 3 (List.cons (-3) (List.cons 1 List.nil))) 0)) (inner_gt : LT.lt (0 : Rat) 1) (inner_lt : LT.lt (1 : Rat) 3) (outer_root : Eq (EntropicMadelung.eval (EntropicMadelung.rootPow (1 : Rat) 3 (List.cons (-3) (List.cons 1 List.nil))) 3) 0) (outer_simple : Ne (EntropicMadelung.evalD (EntropicMadelung.rootPow (1 : Rat) 3 (List.cons (-3) (List.cons 1 List.nil))) 3) 0) (pos_inside : ∀ (r : Rat), LT.lt (0 : Rat) r → LT.lt r 1 → LT.lt (0 : Rat) (EntropicMadelung.eval (EntropicMadelung.rootPow (1 : Rat) 3 (List.cons (-3) (List.cons 1 List.nil))) r)) (neg_between : ∀ (r : Rat), LT.lt (1 : Rat) r → LT.lt r 3 → LT.lt (EntropicMadelung.eval (EntropicMadelung.rootPow (1 : Rat) 3 (List.cons (-3) (List.cons 1 List.nil))) r) 0) (r : Rat) (_ : LT.lt (1 : Rat) r) (_ : LT.lt r 3), True :=
  ⟨EntropicMadelung.triple_inner_attained.1.center_pos, EntropicMadelung.triple_inner_attained.1.inner_gt, EntropicMadelung.triple_inner_attained.1.inner_lt, EntropicMadelung.triple_inner_attained.1.outer_root, EntropicMadelung.triple_inner_attained.1.outer_simple, EntropicMadelung.triple_inner_attained.1.pos_inside, EntropicMadelung.triple_inner_attained.1.neg_between, 2, by decide +kernel, by decide +kernel, trivial⟩
