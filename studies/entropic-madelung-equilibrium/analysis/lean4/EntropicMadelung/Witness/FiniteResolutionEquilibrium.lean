import EntropicMadelung.FiniteResolutionEquilibrium

/-!
# Witnesses for `EntropicMadelung.FiniteResolutionEquilibrium`

One theorem per list of premises, with explicit rational data, showing that the premises can hold together
(invariant I3 of `aletheia claims-lock`). The statements are those that the checker asks for, so constants and
operations are written out in full. The body of each `∃` is `True`, so its bound names are never used, and the
linter for unused names is off in this file.
-/

set_option linter.unusedVariables false

theorem EntropicMadelung.mori_zwanzig_satisfiable_witness :
    ∃ (R : Type) (x_2 : Lean.Grind.Semiring R) (P : R) (Q : R) (h : Eq (HAdd.hAdd P Q) 1) (U : R) (t : Nat), True :=
  ⟨Rat, inferInstance, 1 / 3, 2 / 3, by decide +kernel, 2, 3, trivial⟩

theorem EntropicMadelung.no_memory_satisfiable_witness :
    ∃ (R : Type) (x_2 : Lean.Grind.Semiring R) (P : R) (Q : R) (h : Eq (HAdd.hAdd P Q) 1) (U : R) (hU : Eq (HMul.hMul (HMul.hMul P U) Q) 0) (t : Nat), True :=
  ⟨Rat, inferInstance, 1, 0, by decide +kernel, 2, by decide +kernel, 3, trivial⟩

theorem EntropicMadelung.defect_telescope_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (p : R) (U : R) (W : R) (T : Nat), True :=
  ⟨Rat, inferInstance, 1, 1, 1, 3, trivial⟩

theorem EntropicMadelung.closure_defect_satisfiable_witness :
    ∃ (R : Type) (x_2 : Lean.Grind.Ring R) (P : R) (Q : R) (h : Eq (HAdd.hAdd P Q) 1) (U : R) (T : Nat), True :=
  ⟨Rat, inferInstance, 1 / 3, 2 / 3, by decide +kernel, 2, 3, trivial⟩

theorem EntropicMadelung.orbit_telescope_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (α : Type) (β : Type) (dist : β → β → K) (l : K) (δ : Nat → K) (π : α → β) (Φ : α → α) (Ψ : β → β) (x : α) (hself : ∀ (a : β), Eq (dist a a) 0) (htri : ∀ (a b c : β), LE.le (dist a c) (HAdd.hAdd (dist a b) (dist b c))) (hl : LE.le 0 l) (hΨ : ∀ (a b : β), LE.le (dist (Ψ a) (Ψ b)) (HMul.hMul l (dist a b))) (hd : ∀ (t : Nat), LE.le (dist (π (Φ (EntropicMadelung.iter Φ t x))) (Ψ (π (EntropicMadelung.iter Φ t x)))) (δ t)) (T : Nat), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Nat, Rat, fun a b => if a = b then 0 else 1, 1, fun _ => 1, fun n => ((n % 2 : Nat) : Rat), fun n => n + 1, fun y => y + 1, 0, by intros; grind, by intros; grind, by decide +kernel, by intros; grind, by intros; grind, 3, trivial⟩

theorem EntropicMadelung.sum_perm_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Semiring R) (n : Nat) (σ : Fin n → Fin n) (τ : Fin n → Fin n) (h1 : ∀ (i : Fin n), Eq (τ (σ i)) i) (h2 : ∀ (i : Fin n), Eq (σ (τ i)) i) (f : Fin n → R), True :=
  ⟨Rat, inferInstance, 4, fun i => i + 1, fun i => i + 3, by decide, by decide, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.mass_resolved_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (n : Nat) (w : Fin n → K) (b : Fin n → Nat) (i : Fin n) (j : Fin n) (_ : Eq (b i) (b j)), True :=
  ⟨Rat, inferInstance, 4, fun i => (i.1 : Rat) + 1, fun i => i.1 / 2, 1, 0, by decide +kernel, trivial⟩

theorem EntropicMadelung.avg_resolved_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (n : Nat) (w : Fin n → K) (b : Fin n → Nat) (f : Fin n → K) (i : Fin n) (j : Fin n) (_ : Eq (b i) (b j)), True :=
  ⟨Rat, inferInstance, 4, fun i => (i.1 : Rat) + 1, fun i => i.1 / 2, fun i => (i.1 : Rat) + 1, 1, 0, by decide +kernel, trivial⟩

theorem EntropicMadelung.avg_of_resolved_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (n : Nat) (w : Fin n → K) (b : Fin n → Nat) (hm : ∀ (i : Fin n), Ne (EntropicMadelung.mass w b i) 0) (f : Fin n → K) (hf : EntropicMadelung.Resolved b f) (i : Fin n), True :=
  ⟨Rat, inferInstance, 4, fun i => (i.1 : Rat) + 1, fun i => i.1 / 2, by decide +kernel, fun i => ((i.1 / 2 : Nat) : Rat), fun _ _ h => congrArg (fun k : Nat => (k : Rat)) h, 1, trivial⟩

theorem EntropicMadelung.avg_idem_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (n : Nat) (w : Fin n → K) (b : Fin n → Nat) (hm : ∀ (i : Fin n), Ne (EntropicMadelung.mass w b i) 0) (f : Fin n → K) (i : Fin n), True :=
  ⟨Rat, inferInstance, 4, fun i => (i.1 : Rat) + 1, fun i => i.1 / 2, by decide +kernel, fun i => (i.1 : Rat) + 1, 1, trivial⟩

theorem EntropicMadelung.avg_symm_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (n : Nat) (w : Fin n → K) (b : Fin n → Nat) (f : Fin n → K) (g : Fin n → K), True :=
  ⟨Rat, inferInstance, 2, fun i => (i.1 : Rat) + 1, fun i => i.1, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.inner_avg_left_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (n : Nat) (w : Fin n → K) (b : Fin n → Nat) (hm : ∀ (i : Fin n), Ne (EntropicMadelung.mass w b i) 0) (g : Fin n → K) (hg : EntropicMadelung.Resolved b g) (f : Fin n → K), True :=
  ⟨Rat, inferInstance, 4, fun i => (i.1 : Rat) + 1, fun i => i.1 / 2, by decide +kernel, fun i => ((i.1 / 2 : Nat) : Rat), fun _ _ h => congrArg (fun k : Nat => (k : Rat)) h, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.avg_fine_coarse_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (n : Nat) (w : Fin n → K) (b : Fin n → Nat) (hm : ∀ (i : Fin n), Ne (EntropicMadelung.mass w b i) 0) (c : Fin n → Nat) (hc : ∀ (i j : Fin n), Eq (b i) (b j) → Eq (c i) (c j)) (f : Fin n → K) (i : Fin n), True :=
  ⟨Rat, inferInstance, 4, fun i => (i.1 : Rat) + 1, fun i => i.1 / 2, by decide +kernel, fun _ => 0, fun _ _ _ => rfl, fun i => (i.1 : Rat) + 1, 1, trivial⟩

theorem EntropicMadelung.avg_coarse_fine_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (n : Nat) (w : Fin n → K) (b : Fin n → Nat) (hm : ∀ (i : Fin n), Ne (EntropicMadelung.mass w b i) 0) (c : Fin n → Nat) (hc : ∀ (i j : Fin n), Eq (b i) (b j) → Eq (c i) (c j)) (f : Fin n → K) (i : Fin n), True :=
  ⟨Rat, inferInstance, 4, fun i => (i.1 : Rat) + 1, fun i => i.1 / 2, by decide +kernel, fun _ => 0, fun _ _ _ => rfl, fun i => (i.1 : Rat) + 1, 1, trivial⟩

theorem EntropicMadelung.inner_comm_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (n : Nat) (w : Fin n → K) (f : Fin n → K) (g : Fin n → K), True :=
  ⟨Rat, inferInstance, 2, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.inner_sub_left_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (n : Nat) (w : Fin n → K) (f : Fin n → K) (g : Fin n → K) (h : Fin n → K), True :=
  ⟨Rat, inferInstance, 2, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.pythagoras_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (n : Nat) (w : Fin n → K) (b : Fin n → Nat) (hm : ∀ (i : Fin n), Ne (EntropicMadelung.mass w b i) 0) (c : Fin n → Nat) (hc : ∀ (i j : Fin n), Eq (b i) (b j) → Eq (c i) (c j)) (f : Fin n → K), True :=
  ⟨Rat, inferInstance, 4, fun i => (i.1 : Rat) + 1, fun i => i.1 / 2, by decide +kernel, fun _ => 0, fun _ _ _ => rfl, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.rel_eq_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (n : Nat) (l : K → K) (w : Fin n → K) (f : Fin n → K) (g : Fin n → K), True :=
  ⟨Rat, inferInstance, 2, fun x => x, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.coarse_gap_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (n : Nat) (w : Fin n → K) (b : Fin n → Nat) (hm : ∀ (i : Fin n), Ne (EntropicMadelung.mass w b i) 0) (l : K → K) (f : Fin n → K), True :=
  ⟨Rat, inferInstance, 4, fun i => (i.1 : Rat) + 1, fun i => i.1 / 2, by decide +kernel, fun x => x, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.rel_chain_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (n : Nat) (w : Fin n → K) (b : Fin n → Nat) (hm : ∀ (i : Fin n), Ne (EntropicMadelung.mass w b i) 0) (c : Fin n → Nat) (hc : ∀ (i j : Fin n), Eq (b i) (b j) → Eq (c i) (c j)) (l : K → K) (f : Fin n → K), True :=
  ⟨Rat, inferInstance, 4, fun i => (i.1 : Rat) + 1, fun i => i.1 / 2, by decide +kernel, fun _ => 0, fun _ _ _ => rfl, fun x => x, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.ent_perm_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (n : Nat) (w : Fin n → K) (σ : Fin n → Fin n) (τ : Fin n → Fin n) (h1 : ∀ (i : Fin n), Eq (τ (σ i)) i) (h2 : ∀ (i : Fin n), Eq (σ (τ i)) i) (hw : ∀ (i : Fin n), Eq (w (σ i)) (w i)) (l : K → K) (f : Fin n → K), True :=
  ⟨Rat, inferInstance, 4, fun _ => 1, fun i => i + 1, fun i => i + 3, by decide, by decide, fun _ => rfl, fun x => x, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.deterministic_gap_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (n : Nat) (w : Fin n → K) (b : Fin n → Nat) (hm : ∀ (i : Fin n), Ne (EntropicMadelung.mass w b i) 0) (σ : Fin n → Fin n) (τ : Fin n → Fin n) (h1 : ∀ (i : Fin n), Eq (τ (σ i)) i) (h2 : ∀ (i : Fin n), Eq (σ (τ i)) i) (hw : ∀ (i : Fin n), Eq (w (σ i)) (w i)) (l : K → K) (f : Fin n → K), True :=
  ⟨Rat, inferInstance, 4, fun _ => 1, fun i => i.1 / 2, by decide +kernel, fun i => i + 1, fun i => i + 3, by decide, by decide, fun _ => rfl, fun x => x, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.mass_ne_zero_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (n : Nat) (w : Fin n → K) (hw : ∀ (i : Fin n), LT.lt (0 : K) (w i)) (b : Fin n → Nat) (i : Fin n), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 4, fun i => (i.1 : Rat) + 1, by decide +kernel, fun i => i.1 / 2, 1, trivial⟩

theorem EntropicMadelung.rel_nonneg_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (n : Nat) (w : Fin n → K) (hw : ∀ (i : Fin n), LT.lt (0 : K) (w i)) (b : Fin n → Nat) (l : K → K) (f : Fin n → K) (h : ∀ (i : Fin n), LE.le (HSub.hSub (f i) (EntropicMadelung.avg w b f i)) (HMul.hMul (f i) (HSub.hSub (l (f i)) (l (EntropicMadelung.avg w b f i))))), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 2, fun _ => 1, by decide +kernel, fun _ => 0, fun p => if p = 3 / 4 then 2 / 5 else if p = 1 / 4 then -7 / 10 else 0, fun i => if i.1 = 0 then 3 / 4 else 1 / 4, by decide +kernel, trivial⟩

theorem EntropicMadelung.rev_iter_satisfiable_witness :
    ∃ (α : Type) (S : EntropicMadelung.Reversible α) (t : Nat) (x : α), True :=
  ⟨Fin 4, EntropicMadelung.ring4, 3, 1, trivial⟩

theorem EntropicMadelung.resolved_even_satisfiable_witness :
    ∃ (α : Type) (γ : Type) (S : EntropicMadelung.Reversible α) (P : α → α) (hP : ∀ (x : α), Eq (EntropicMadelung.Reversible.rev S (P x)) (P (EntropicMadelung.Reversible.rev S x))) (x : α) (hx : Eq (EntropicMadelung.Reversible.rev S x) x) (A : α → γ) (hA : ∀ (y : α), Eq (A (EntropicMadelung.Reversible.rev S y)) (A y)) (t : Nat), True :=
  ⟨Fin 4, Nat, EntropicMadelung.ring4, fun x => x, fun _ => rfl, 0, by decide, fun y => (y * y).1, by decide, 3, trivial⟩

theorem EntropicMadelung.no_arrow_if_periodic_satisfiable_witness :
    ∃ (K : Type) (x_2 : LE K) (_ : Std.IsLinearOrder K) (S : Nat → K) (N : Nat) (hm : ∀ (t : Nat), LE.le (S t) (S (HAdd.hAdd t 1))) (hN : Eq (S N) (S 0)) (t : Nat) (ht : LE.le t N), True :=
  ⟨Rat, inferInstance, inferInstance, fun _ => 1, 3, fun _ => Rat.le_refl, rfl, 2, by decide, trivial⟩

theorem EntropicMadelung.step9_driven_satisfiable_witness_1 :
    ∃ (a : Fin 3) (b : Fin 3) (c : Fin 3) (d : Fin 3) (_ : Eq (EntropicMadelung.step9 { fst := a, snd := b }) (EntropicMadelung.step9 { fst := c, snd := d })), True :=
  ⟨0, 0, 0, 0, rfl, trivial⟩

theorem EntropicMadelung.step9_driven_satisfiable_witness_2 :
    ∃ (i : Fin 3), True :=
  ⟨0, trivial⟩

theorem EntropicMadelung.dot_comm_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (n : Nat) (v : Fin n → K) (u : Fin n → K), True :=
  ⟨Rat, inferInstance, 2, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.dot_add_right_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (n : Nat) (v : Fin n → K) (u : Fin n → K) (z : Fin n → K), True :=
  ⟨Rat, inferInstance, 2, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.dot_smul_right_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (n : Nat) (a : K) (v : Fin n → K) (u : Fin n → K), True :=
  ⟨Rat, inferInstance, 2, 1, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.app_add_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (n : Nat) (M : Fin n → Fin n → K) (v : Fin n → K) (u : Fin n → K) (i : Fin n), True :=
  ⟨Rat, inferInstance, 2, fun i j => (i.1 : Rat) + 2 * j.1, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, 0, trivial⟩

theorem EntropicMadelung.app_smul_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (n : Nat) (M : Fin n → Fin n → K) (a : K) (v : Fin n → K) (i : Fin n), True :=
  ⟨Rat, inferInstance, 2, fun i j => (i.1 : Rat) + 2 * j.1, 1, fun i => (i.1 : Rat) + 1, 0, trivial⟩

theorem EntropicMadelung.dot_app_satisfiable_witness :
    ∃ (K : Type) (_ : Lean.Grind.Field K) (n : Nat) (M : Fin n → Fin n → K) (v : Fin n → K) (u : Fin n → K), True :=
  ⟨Rat, inferInstance, 2, fun i j => (i.1 : Rat) + 2 * j.1, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.dot_skew_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (n : Nat) (L : Fin n → Fin n → K) (hL : ∀ (i j : Fin n), Eq (L j i) (Neg.neg (L i j))) (v : Fin n → K) (u : Fin n → K), True :=
  ⟨Rat, inferInstance, 2, fun i j => (i.1 : Rat) - j.1, by decide +kernel, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.psd_cross_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (n : Nat) (M : Fin n → Fin n → K) (hM : ∀ (v : Fin n → K), LE.le (0 : K) (EntropicMadelung.dot v (EntropicMadelung.app M v))) (e : Fin n → K) (he : Eq (EntropicMadelung.dot e (EntropicMadelung.app M e)) 0) (v : Fin n → K), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 2, fun i j => if i.1 = 0 ∧ j.1 = 0 then 1 else 0, fun v => by
      have h := EntropicMadelung.mul_self_nonneg (v 0)
      simp only [EntropicMadelung.dot, EntropicMadelung.app, EntropicMadelung.sum]
      grind, fun i => (i.1 : Rat), by decide +kernel, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.psd_kernel_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (n : Nat) (M : Fin n → Fin n → K) (hS : ∀ (i j : Fin n), Eq (M i j) (M j i)) (hM : ∀ (v : Fin n → K), LE.le (0 : K) (EntropicMadelung.dot v (EntropicMadelung.app M v))) (v : Fin n → K) (hv : Eq (EntropicMadelung.dot v (EntropicMadelung.app M v)) 0) (i : Fin n), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 2, fun i j => if i.1 = 0 ∧ j.1 = 0 then 1 else 0, by decide +kernel, fun v => by
      have h := EntropicMadelung.mul_self_nonneg (v 0)
      simp only [EntropicMadelung.dot, EntropicMadelung.app, EntropicMadelung.sum]
      grind, fun i => (i.1 : Rat), by decide +kernel, 0, trivial⟩

theorem EntropicMadelung.gradient_flow_no_cycle_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (n : Nat) (S : (Fin n → K) → K) (dS : (Fin n → K) → Fin n → K) (M : (Fin n → K) → Fin n → Fin n → K) (x : Nat → Fin n → K) (N : Nat) (hS : ∀ (y : Fin n → K) (i j : Fin n), Eq (M y i j) (M y j i)) (hM : ∀ (y v : Fin n → K), LE.le (0 : K) (EntropicMadelung.dot v (EntropicMadelung.app (M y) v))) (hx : ∀ (k : Nat) (i : Fin n), Eq (x (HAdd.hAdd k 1) i) (HAdd.hAdd (x k i) (EntropicMadelung.app (M (x k)) (dS (x k)) i))) (hup : ∀ (k : Nat), LE.le (EntropicMadelung.dot (dS (x k)) (EntropicMadelung.app (M (x k)) (dS (x k)))) (HSub.hSub (S (x (HAdd.hAdd k 1))) (S (x k)))) (hN : ∀ (i : Fin n), Eq (x N i) (x 0 i)) (k : Nat) (hk : LE.le k N) (i : Fin n), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 2, fun y => y 0, fun _ i => (i.1 : Rat), fun _ i j => if i.1 = 0 ∧ j.1 = 0 then 1 else 0, fun _ i => (i.1 : Rat), 3, fun _ => (by decide +kernel : ∀ i j : Fin 2, (if i.1 = 0 ∧ j.1 = 0 then (1 : Rat) else 0) = if j.1 = 0 ∧ i.1 = 0 then 1 else 0), fun _ => fun v => by
      have h := EntropicMadelung.mul_self_nonneg (v 0)
      simp only [EntropicMadelung.dot, EntropicMadelung.app, EntropicMadelung.sum]
      grind, fun _ => (by decide +kernel : ∀ i : Fin 2, (i.1 : Rat) = i.1 + EntropicMadelung.app (fun i j => if i.1 = 0 ∧ j.1 = 0 then (1 : Rat) else 0) (fun i : Fin 2 => (i.1 : Rat)) i), fun _ => (by decide +kernel : EntropicMadelung.dot (fun i : Fin 2 => (i.1 : Rat)) (EntropicMadelung.app (fun i j => if i.1 = 0 ∧ j.1 = 0 then (1 : Rat) else 0) (fun i : Fin 2 => (i.1 : Rat))) ≤ ((0 : Fin 2).1 : Rat) - ((0 : Fin 2).1 : Rat)), fun _ => rfl, 2, by decide, 0, trivial⟩

theorem EntropicMadelung.strict_drift_no_return_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (α : Type) (S : α → K) (D : α → K) (x : Nat → α) (hD : ∀ (y : α), LE.le (0 : K) (D y)) (hup : ∀ (k : Nat), LE.le (D (x k)) (HSub.hSub (S (x (HAdd.hAdd k 1))) (S (x k)))) (k : Nat) (N : Nat) (hk : LT.lt k N) (hpos : LT.lt (0 : K) (D (x k))), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Nat, fun n => (n : Rat), fun _ => 1, fun n => n, fun _ => (by decide +kernel : (0 : Rat) ≤ 1), fun k => by
    show (1 : Rat) ≤ ((k + 1 : Nat) : Rat) - (k : Rat)
    rw [Rat.natCast_add]
    grind, 0, 1, by decide, by decide +kernel, trivial⟩

theorem EntropicMadelung.generic_flow_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (n : Nat) (L : Fin n → Fin n → K) (M : Fin n → Fin n → K) (dE : Fin n → K) (dS : Fin n → K) (hL : ∀ (i j : Fin n), Eq (L j i) (Neg.neg (L i j))) (hM : ∀ (v : Fin n → K), LE.le (0 : K) (EntropicMadelung.dot v (EntropicMadelung.app M v))) (hLS : ∀ (i : Fin n), Eq (EntropicMadelung.app L dS i) 0) (hME : ∀ (i : Fin n), Eq (EntropicMadelung.app M dE i) 0), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 3, fun i j => if i.1 = 0 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 0 then -1 else 0, fun i j => if i.1 = 2 ∧ j.1 = 2 then 1 else 0, fun i => if i.1 = 0 then 1 else 0, fun i => if i.1 = 2 then 1 else 0, by decide +kernel, fun v => by
      have h := EntropicMadelung.mul_self_nonneg (v 2)
      simp only [EntropicMadelung.dot, EntropicMadelung.app, EntropicMadelung.sum]
      grind, by decide +kernel, by decide +kernel, trivial⟩

theorem EntropicMadelung.skew_moves_without_dissipation_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (v0 : K) (v1 : K) (h : Or (Ne v0 0) (Ne v1 0)), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 1, 0, .inl (by decide +kernel), trivial⟩

theorem EntropicMadelung.oscillator_not_gradient_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K) (a : K) (b : K) (c : K) (ha : LE.le 0 a) (hc : LE.le 0 c) (hd : LE.le (HMul.hMul b b) (HMul.hMul a c)) (x : K) (y : K) (z : K), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, 2, 1, 1, by decide +kernel, by decide +kernel, by decide +kernel, 1, 1, 1, trivial⟩

theorem EntropicMadelung.oscillator_indefinite_gradient_satisfiable_witness :
    ∃ (K : Type) (x_2 : Lean.Grind.Field K) (x_3 : LE K) (x_4 : LT K) (x_5 : Std.IsLinearOrder K) (_ : Std.LawfulOrderLT K) (_ : Lean.Grind.OrderedRing K), True :=
  ⟨Rat, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, trivial⟩

theorem EntropicMadelung.winding_invariant_satisfiable_witness :
    ∃ (R : Type) (_ : Lean.Grind.Ring R) (N : Nat) (ω : Fin N → R) (θ : Fin N → R), True :=
  ⟨Rat, inferInstance, 3, fun i => (i.1 : Rat) + 1, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.winding_obstruction_satisfiable_witness :
    ∃ (R : Type) (x_2 : Lean.Grind.Ring R) (N : Nat) (ω : Fin N → R) (h : Ne (EntropicMadelung.sum ω) 0) (θ : Fin N → R), True :=
  ⟨Rat, inferInstance, 3, fun _ => 1, by decide +kernel, fun i => (i.1 : Rat) + 1, trivial⟩

theorem EntropicMadelung.prev_next_satisfiable_witness : ∃ (N : Nat) (i : Fin N), True :=
  ⟨3, 2, trivial⟩

theorem EntropicMadelung.next_prev_satisfiable_witness : ∃ (N : Nat) (i : Fin N), True :=
  ⟨3, 0, trivial⟩
