/-
TaylorAD Group 5: exact epoch / lexical-region lifetime anti-confusion invariant.
Foreign-epoch towers lift as constants. Epochs are issued from a strict
monotonic counter: an epoch is fresh only if it was NEVER issued before
(popped epochs remain in the issued history and can never be reused), and
towers combine only at a common epoch that is currently live (pure Init).
-/

import TaylorAD.TaylorRing

namespace TaylorAD.EpochRegion

def ETower : Type := Nat × TaylorRing.Ser3

def useOk : List Nat → Nat → Bool
  | [], _ => false
  | a :: rest, e => if a = e then true else useOk rest e

def combineMul (live : List Nat) (x y : ETower) : Option ETower :=
  if x.1 = y.1 ∧ useOk live x.1 = true then
    some (x.1, TaylorRing.smul x.2 y.2)
  else
    none

def liftConst (outer : Nat) (t : ETower) : ETower :=
  (outer, (t.2.1, 0, 0))

def strictInc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && strictInc (b :: rest)

def issueEpoch (issued : List Nat) (next : Nat) : List Nat × Nat :=
  (next :: issued, next + 1)

theorem combine_same_epoch_live (live : List Nat) (x y : ETower)
    (h : x.1 = y.1) (hlive : useOk live x.1 = true) :
    combineMul live x y = some (x.1, TaylorRing.smul x.2 y.2) := by
  show (if x.1 = y.1 ∧ useOk live x.1 = true then
      some (x.1, TaylorRing.smul x.2 y.2) else none) =
    some (x.1, TaylorRing.smul x.2 y.2)
  rw [ite_eq_left ⟨h, hlive⟩]

theorem combine_diff_epoch_none (live : List Nat) (x y : ETower)
    (h : x.1 ≠ y.1) : combineMul live x y = none := by
  simp [combineMul, h]

theorem combine_not_live_none (live : List Nat) (x y : ETower)
    (h : useOk live x.1 = false) : combineMul live x y = none := by
  simp [combineMul, h]

theorem fresh_epoch_not_issued (issued : List Nat) (next : Nat)
    (h : ∀ e : Nat, e ∈ issued → e < next) : next ∉ issued := by
  intro hm
  have hlt : next < next := h next hm
  omega

theorem issued_ne_fresh (issued : List Nat) (next e : Nat)
    (h : ∀ f : Nat, f ∈ issued → f < next) (hmem : e ∈ issued) :
    e ≠ next := by
  have hlt : e < next := h e hmem
  omega

theorem issue_epoch_preserves_bound (issued : List Nat) (next : Nat)
    (h : ∀ e : Nat, e ∈ issued → e < next) :
    ∀ e : Nat, e ∈ (issueEpoch issued next).1 → e < (issueEpoch issued next).2 := by
  intro e hm
  have hdef : issueEpoch issued next = (next :: issued, next + 1) := rfl
  rw [hdef] at hm
  show e < next + 1
  cases List.mem_cons.mp hm with
  | inl heq => omega
  | inr hmem =>
    have hlt : e < next := h e hmem
    omega

theorem issue_epoch_next_not_issued (issued : List Nat) (next : Nat)
    (h : ∀ e : Nat, e ∈ issued → e < next) :
    (issueEpoch issued next).2 ∉ (issueEpoch issued next).1 := by
  exact fresh_epoch_not_issued _ _
    (issue_epoch_preserves_bound issued next h)

theorem useOk_of_mem (live : List Nat) (e : Nat)
    (h : e ∈ live) : useOk live e = true := by
  induction live with
  | nil => cases h
  | cons a rest ih =>
    have hstep : useOk (a :: rest) e =
        (if a = e then true else useOk rest e) := rfl
    cases List.mem_cons.mp h with
    | inl heq => rw [hstep, ite_eq_left heq.symm]
    | inr hmem =>
      rw [hstep]
      by_cases hc : a = e
      · rw [ite_eq_left hc]
      · rw [ite_eq_right hc]; exact ih hmem

theorem useOk_false_of_not_mem (live : List Nat) (e : Nat)
    (h : e ∉ live) : useOk live e = false := by
  induction live with
  | nil => rfl
  | cons a rest ih =>
    have hne : a ≠ e := by
      intro heq
      exact h (List.mem_cons.mpr (Or.inl heq.symm))
    have hrest : e ∉ rest := fun hm => h (List.mem_cons.mpr (Or.inr hm))
    have hstep : useOk (a :: rest) e =
        (if a = e then true else useOk rest e) := rfl
    rw [hstep, ite_eq_right hne]; exact ih hrest

theorem strictInc_head_lt (a b : Nat) (rest : List Nat)
    (h : strictInc (a :: b :: rest) = true) : a < b := by
  simp only [strictInc, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem nonvacuity_epoch_region :
    (combineMul [3] (3, (2, 1, 0)) (3, (5, 7, 0)) = some (3, (10, 19, 7))) ∧
    (combineMul [3] (3, (2, 1, 0)) (4, (5, 7, 0)) = none) ∧
    (combineMul [] (3, (2, 1, 0)) (3, (5, 7, 0)) = none) ∧
    (useOk [1, 2, 3] 2 = true ∧ useOk [1, 2, 3] 4 = false) ∧
    (strictInc [1, 2, 3] = true ∧ strictInc [1, 3, 2] = false) ∧
    ((5 : Nat) ∉ [1, 2, 4]) ∧
    issueEpoch [4, 2, 1] 5 = ([5, 4, 2, 1], 6) := by
  have hF : (5 : Nat) ∉ [1, 2, 4] := by
    intro hm
    cases List.mem_cons.mp hm with
    | inl h1 => omega
    | inr hm2 =>
      cases List.mem_cons.mp hm2 with
      | inl h2 => omega
      | inr hm3 =>
        cases List.mem_cons.mp hm3 with
        | inl h3 => omega
        | inr hm4 => cases hm4
  exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hF, rfl⟩

end TaylorAD.EpochRegion
