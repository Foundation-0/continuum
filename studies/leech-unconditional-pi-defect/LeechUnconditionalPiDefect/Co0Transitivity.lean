-- SPDX-License-Identifier: Apache-2.0
/-
LeechUnconditionalPiDefect/Co0Transitivity.lean
Pure-Init Lean 4.36.0 (permitted axioms: [], [propext], [Quot.sound], [propext, Quot.sound]).

Constructive proof that Conway's group `Co_0 = Aut(Lambda_24)` acts transitively on the
196,560 minimal shell vectors `leechShell`:
  1. Explicit `LeechAuto` structure (bijections of `InLeech` preserving `dotI`) and
     permutation-invariance of `RingView.sumListR` over `leechShell`.
  2. Four explicit `Co_0` generators verified directly on the 37 Leech lattice generators:
       - `permShiftAuto`: `M_24` order-23 shift `(0 1 ... 22)(23)`
       - `permInvAuto`: `M_24` involution `i <-> -i^(-1) mod 23`, `0 <-> 23`
       - `signAuto c hc`: Golay codeword sign flips for any `c ∈ G_24`
       - `zetaAuto`: Conway's sextet involution (6 disjoint tetrads of `G_24`, sign `-1` on block 0)
  3. Exact BFS word tables for `M_24` acting transitively on coordinates (`24`), unordered
     pairs (`276`), and `G_24` octads (`759`), certified via bounded-depth `decide`.
  4. Three-step transitivity chain (`Shape C -> Shape B -> Shape A -> u0Vec`), yielding
     all five exact `S^23` Sidelnikov pairwise moment equations (`k = 1..5`, spherical 11-design)
     plus strict sharpness at `k = 6` (not a 12-design).
-/

import LeechUnconditionalPiDefect.GolayLeechShell

namespace LeechUnconditionalPiDefect

/-! ## Section 1: `LeechAuto` & Permutation-Invariant Sums -/

instance decEqVec24 : DecidableEq (Fin 24 → Int) := fun u v =>
  if h : ∀ i : Fin 24, u i = v i then isTrue (funext h)
  else isFalse (fun heq => h (fun i => congrFun heq i))

structure LeechAuto where
  apply : (Fin 24 → Int) → (Fin 24 → Int)
  inv : (Fin 24 → Int) → (Fin 24 → Int)
  preserves_inLeech : ∀ v, InLeech v → InLeech (apply v)
  inv_preserves_inLeech : ∀ v, InLeech v → InLeech (inv v)
  left_inv : ∀ v, InLeech v → inv (apply v) = v
  right_inv : ∀ v, InLeech v → apply (inv v) = v
  preserves_dot : ∀ u v, InLeech u → InLeech v → dotI (apply u) (apply v) = dotI u v

namespace LeechAuto

def id : LeechAuto where
  apply := fun v => v
  inv := fun v => v
  preserves_inLeech := fun _ h => h
  inv_preserves_inLeech := fun _ h => h
  left_inv := fun _ _ => rfl
  right_inv := fun _ _ => rfl
  preserves_dot := fun _ _ _ _ => rfl

def comp (g2 g1 : LeechAuto) : LeechAuto where
  apply := fun v => g2.apply (g1.apply v)
  inv := fun v => g1.inv (g2.inv v)
  preserves_inLeech := fun v hv => g2.preserves_inLeech _ (g1.preserves_inLeech v hv)
  inv_preserves_inLeech := fun v hv => g1.inv_preserves_inLeech _ (g2.inv_preserves_inLeech v hv)
  left_inv := fun v hv => by
    rw [g2.left_inv _ (g1.preserves_inLeech v hv), g1.left_inv v hv]
  right_inv := fun v hv => by
    rw [g1.right_inv _ (g2.inv_preserves_inLeech v hv), g2.right_inv v hv]
  preserves_dot := fun u v hu hv => by
    rw [g2.preserves_dot _ _ (g1.preserves_inLeech u hu) (g1.preserves_inLeech v hv),
        g1.preserves_dot u v hu hv]

def symm (g : LeechAuto) : LeechAuto where
  apply := g.inv
  inv := g.apply
  preserves_inLeech := g.inv_preserves_inLeech
  inv_preserves_inLeech := g.preserves_inLeech
  left_inv := g.right_inv
  right_inv := g.left_inv
  preserves_dot := fun u v hu hv => by
    have h := g.preserves_dot (g.inv u) (g.inv v)
      (g.inv_preserves_inLeech u hu) (g.inv_preserves_inLeech v hv)
    rw [g.right_inv u hu, g.right_inv v hv] at h
    exact h.symm

theorem preserves_normSq (g : LeechAuto) {v : Fin 24 → Int} (hv : InLeech v) :
    normSqI (g.apply v) = normSqI v :=
  g.preserves_dot v v hv hv

theorem preserves_mem_leechShell (g : LeechAuto) {v : Fin 24 → Int} (hv : v ∈ leechShell) :
    g.apply v ∈ leechShell := by
  rw [mem_leechShell_iff] at hv ⊢
  exact ⟨g.preserves_inLeech v hv.1, g.preserves_normSq hv.1 ▸ hv.2⟩

theorem inv_preserves_mem_leechShell (g : LeechAuto) {v : Fin 24 → Int} (hv : v ∈ leechShell) :
    g.inv v ∈ leechShell :=
  g.symm.preserves_mem_leechShell hv

end LeechAuto

private theorem list_split_mem {α : Type} [DecidableEq α] {a : α} {l : List α}
    (ha : a ∈ l) : ∃ pre post : List α, l = pre ++ a :: post := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    by_cases hax : a = x
    · subst hax; exact ⟨[], xs, rfl⟩
    · have ha' : a ∈ xs := by
        cases ha with
        | head => exact absurd rfl hax
        | tail _ h => exact h
      rcases ih ha' with ⟨pre, post, heq⟩
      exact ⟨x :: pre, post, by rw [heq]; rfl⟩

private theorem nodup_remove_middle {α : Type} (pre post : List α) (a : α)
    (h : (pre ++ a :: post).Nodup) : (pre ++ post).Nodup ∧ a ∉ pre ++ post := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.nodup_cons] at h ⊢
    exact ⟨h.2, h.1⟩
  | cons x xs ih =>
    simp only [List.cons_append, List.nodup_cons] at h ⊢
    rcases ih h.2 with ⟨hnd, han⟩
    refine ⟨⟨?_, hnd⟩, ?_⟩
    · intro hx
      apply h.1
      rw [List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr (List.mem_cons_of_mem a hx)
    · intro ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact h.1 (List.mem_append.mpr (Or.inr (List.mem_cons_self ..)))
      · exact han ha'

private theorem sumListR_append_aux {α β : Type} (rv : RingView α) (l1 l2 : List β) (f : β → α) :
    rv.sumListR (l1 ++ l2) f = rv.add (rv.sumListR l1 f) (rv.sumListR l2 f) := by
  induction l1 with
  | nil =>
    simp only [List.nil_append, RingView.sumListR]
    exact (rv.zero_add _).symm
  | cons x xs ih =>
    simp only [List.cons_append, RingView.sumListR]
    rw [ih, rv.add_assoc]

private theorem sumListR_map_aux {α β γ : Type} (rv : RingView α) (l : List β)
    (g : β → γ) (f : γ → α) :
    rv.sumListR (l.map g) f = rv.sumListR l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, RingView.sumListR]
    rw [ih]

theorem sumListR_eq_of_nodup_same_mem {α β : Type} [DecidableEq β] (rv : RingView α)
    {l1 l2 : List β} (h1 : l1.Nodup) (h2 : l2.Nodup) (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2)
    (f : β → α) : rv.sumListR l1 f = rv.sumListR l2 f := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      have hy : y ∈ ([] : List β) := (hmem y).2 (List.mem_cons_self ..)
      cases hy
  | cons a xs ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ l2 := (hmem a).1 (List.mem_cons_self ..)
    rcases list_split_mem ha2 with ⟨pre, post, rfl⟩
    rcases nodup_remove_middle pre post a h2 with ⟨h2', han⟩
    have hmem' : ∀ x, x ∈ xs ↔ x ∈ pre ++ post := by
      intro x
      constructor
      · intro hx
        have hne : x ≠ a := fun heq => h1.1 (heq ▸ hx)
        have hx2 : x ∈ pre ++ a :: post := (hmem x).1 (List.mem_cons_of_mem a hx)
        rw [List.mem_append, List.mem_cons] at hx2
        rw [List.mem_append]
        rcases hx2 with h | rfl | h
        · exact Or.inl h
        · exact absurd rfl hne
        · exact Or.inr h
      · intro hx
        have hne : x ≠ a := fun heq => han (heq ▸ hx)
        have hx2 : x ∈ pre ++ a :: post := by
          rw [List.mem_append] at hx ⊢
          rcases hx with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem a h)
        have hx1 := (hmem x).2 hx2
        rcases List.mem_cons.mp hx1 with rfl | hx'
        · exact absurd rfl hne
        · exact hx'
    simp only [RingView.sumListR]
    rw [ih h1.2 h2' hmem', sumListR_append_aux, sumListR_append_aux]
    simp only [RingView.sumListR]
    rw [← rv.add_assoc (f a), rv.add_comm (f a) (rv.sumListR pre f), rv.add_assoc]

theorem intRingView_sumListR_eq {β : Type} (l : List β) (f : β → Int) :
    intRingView.sumListR l f = sumList l f := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    change f a + intRingView.sumListR xs f = f a + sumList xs f
    rw [ih]

theorem leechAuto_sumListR_eq {α : Type} (rv : RingView α) (g : LeechAuto)
    (f : (Fin 24 → Int) → α) :
    rv.sumListR leechShell (fun v => f (g.apply v)) = rv.sumListR leechShell f := by
  rw [← sumListR_map_aux]
  apply sumListR_eq_of_nodup_same_mem rv
  · apply list_nodup_map_on _ leechShell_nodup
    intro u hu v hv heq
    have huL := (mem_leechShell_iff u).1 hu |>.1
    have hvL := (mem_leechShell_iff v).1 hv |>.1
    have h := congrArg g.inv heq
    rw [g.left_inv u huL, g.left_inv v hvL] at h
    exact h
  · exact leechShell_nodup
  · intro w
    constructor
    · intro hw
      rcases List.mem_map.1 hw with ⟨v, hv, rfl⟩
      exact g.preserves_mem_leechShell hv
    · intro hw
      rw [List.mem_map]
      have hwL := (mem_leechShell_iff w).1 hw |>.1
      exact ⟨g.inv w, g.inv_preserves_mem_leechShell hw, g.right_inv w hwL⟩

theorem leechAuto_sumList_eq (g : LeechAuto) (f : (Fin 24 → Int) → Int) :
    sumList leechShell (fun v => f (g.apply v)) = sumList leechShell f := by
  rw [← intRingView_sumListR_eq, ← intRingView_sumListR_eq]
  exact leechAuto_sumListR_eq intRingView g f

/-- Sum over `Fin n` equals `sumList` over `List.finRange n`. -/
private theorem sumFin_eq_sumList_finRange {n : Nat} (f : Fin n → Int) :
    sumFin f = sumList (List.finRange n) f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hfr : List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
      have hlen : (List.finRange (k + 1)).length = ((List.finRange k).map Fin.castSucc ++ [Fin.last k]).length := by
        simp [List.length_finRange]
      apply List.ext_getElem hlen
      intro i h1 h2
      rw [List.getElem_finRange]
      by_cases hik : i < k
      · have hlen1 : i < ((List.finRange k).map Fin.castSucc).length := by simp [List.length_finRange, hik]
        rw [List.getElem_append_left hlen1, List.getElem_map, List.getElem_finRange]
        rfl
      · have hieq : i = k := by simp [List.length_finRange] at h1; omega
        have hlen1 : ((List.finRange k).map Fin.castSucc).length = k := by simp [List.length_finRange]
        rw [List.getElem_append_right (by omega)]
        simp only [hieq, hlen1, Nat.sub_self, List.getElem_cons_zero]
        rfl
    rw [hfr, sumList_append]
    simp only [sumFin, sumList, Int.add_zero]
    rw [← intRingView_sumListR_eq, sumListR_map_aux, intRingView_sumListR_eq, ih]

theorem sumFin_perm {n : Nat} (p pInv : Fin n → Fin n)
    (hLR : ∀ i, p (pInv i) = i) (hRL : ∀ i, pInv (p i) = i) (f : Fin n → Int) :
    sumFin (fun i => f (pInv i)) = sumFin f := by
  rw [sumFin_eq_sumList_finRange, sumFin_eq_sumList_finRange]
  rw [← intRingView_sumListR_eq, ← intRingView_sumListR_eq, ← sumListR_map_aux]
  apply sumListR_eq_of_nodup_same_mem intRingView
  · apply list_nodup_map_on _ (List.nodup_finRange n)
    intro a _ b _ heq
    have h := congrArg p heq
    rw [hLR a, hLR b] at h
    exact h
  · exact List.nodup_finRange n
  · intro j
    constructor
    · intro _; exact List.mem_finRange j
    · intro _
      rw [List.mem_map]
      exact ⟨p j, List.mem_finRange (p j), hRL j⟩

/-! ## Section 2: `M_24` Generators (`permShiftAuto`, `permInvAuto`) -/

def permVec (pInv : Fin 24 → Fin 24) (v : Fin 24 → Int) (i : Fin 24) : Int :=
  v (pInv i)

def mkPermAuto (p pInv : Fin 24 → Fin 24)
    (hLR : ∀ i, p (pInv i) = i) (hRL : ∀ i, pInv (p i) = i)
    (hC0 : InLeech (permVec pInv genC0))
    (hRow : ∀ k : Fin 12, InLeech (permVec pInv (genRow k)))
    (hDiff : ∀ j : Fin 23, InLeech (permVec pInv (genDiff j)))
    (hEight : InLeech (permVec pInv genEight))
    (hC0i : InLeech (permVec p genC0))
    (hRowi : ∀ k : Fin 12, InLeech (permVec p (genRow k)))
    (hDiffi : ∀ j : Fin 23, InLeech (permVec p (genDiff j)))
    (hEighti : InLeech (permVec p genEight)) : LeechAuto where
  apply := permVec pInv
  inv := permVec p
  preserves_inLeech := linear_preserves_inLeech (permVec pInv)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hC0 hRow hDiff hEight
  inv_preserves_inLeech := linear_preserves_inLeech (permVec p)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hC0i hRowi hDiffi hEighti
  left_inv := fun v _ => by funext i; unfold permVec; rw [hRL i]
  right_inv := fun v _ => by funext i; unfold permVec; rw [hLR i]
  preserves_dot := fun u v _ _ => by
    unfold dotI permVec
    exact sumFin_perm p pInv hLR hRL (fun i => u i * v i)

def permShift (i : Fin 24) : Fin 24 :=
  if h : i.val < 22 then ⟨i.val + 1, by omega⟩
  else if i.val = 22 then ⟨0, by decide⟩
  else ⟨23, by decide⟩

def permShiftInv (i : Fin 24) : Fin 24 :=
  if i.val = 0 then ⟨22, by decide⟩
  else if h : i.val < 23 then ⟨i.val - 1, by omega⟩
  else ⟨23, by decide⟩

def permInvFn (i : Fin 24) : Fin 24 :=
  match i.val with
  | 0  => ⟨23, by decide⟩ | 1  => ⟨22, by decide⟩ | 2  => ⟨11, by decide⟩
  | 3  => ⟨15, by decide⟩ | 4  => ⟨17, by decide⟩ | 5  => ⟨9,  by decide⟩
  | 6  => ⟨19, by decide⟩ | 7  => ⟨13, by decide⟩ | 8  => ⟨20, by decide⟩
  | 9  => ⟨5,  by decide⟩ | 10 => ⟨16, by decide⟩ | 11 => ⟨2,  by decide⟩
  | 12 => ⟨21, by decide⟩ | 13 => ⟨7,  by decide⟩ | 14 => ⟨18, by decide⟩
  | 15 => ⟨3,  by decide⟩ | 16 => ⟨10, by decide⟩ | 17 => ⟨4,  by decide⟩
  | 18 => ⟨14, by decide⟩ | 19 => ⟨6,  by decide⟩ | 20 => ⟨8,  by decide⟩
  | 21 => ⟨12, by decide⟩ | 22 => ⟨1,  by decide⟩ | _  => ⟨0,  by decide⟩

theorem permShift_left_inv : ∀ i : Fin 24, permShift (permShiftInv i) = i := by decide
theorem permShift_right_inv : ∀ i : Fin 24, permShiftInv (permShift i) = i := by decide
theorem permInvFn_invol : ∀ i : Fin 24, permInvFn (permInvFn i) = i := by decide

def permShiftAuto : LeechAuto :=
  mkPermAuto permShift permShiftInv permShift_left_inv permShift_right_inv
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

def permInvAuto : LeechAuto :=
  mkPermAuto permInvFn permInvFn permInvFn_invol permInvFn_invol
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-! ## Section 3: Golay Sign-Flip Automorphism `signAuto` -/

def signVec (c : Nat) (v : Fin 24 → Int) (i : Fin 24) : Int :=
  if c.testBit i.val then -v i else v i

private theorem golay_popcount_mod4 {c : Nat} (hc : InGolay c) : popcount24 c % 4 = 0 := by
  rcases golay_weight_cases hc with h | h | h | h | h <;> omega

private theorem golay_and_mod2 {c d : Nat} (hc : InGolay c) (hd : InGolay d) :
    popcount24 (c &&& d) % 2 = 0 := by
  have h1 := golay_popcount_mod4 hc
  have h2 := golay_popcount_mod4 hd
  have h3 := golay_popcount_mod4 (inGolay_xor hc hd)
  have h4 := popcount24_xor_add c d
  omega

private theorem sumFin_mod8_congr {f g : Fin 24 → Int}
    (h : ∀ i : Fin 24, f i % 8 = g i % 8) : sumFin f % 8 = sumFin g % 8 := by
  have hgen : ∀ n (hn : n ≤ 24),
      sumFin (n := n) (fun i => f ⟨i.val, by omega⟩) % 8 =
      sumFin (n := n) (fun i => g ⟨i.val, by omega⟩) % 8 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [sumFin, Fin.val_castSucc, Fin.val_last]
      have h1 := ih (by omega)
      have h2 := h ⟨k, hk⟩
      omega
  exact hgen 24 (Nat.le_refl 24)

theorem signVec_preserves_inLeech {c : Nat} (hc : InGolay c) :
    ∀ v, InLeech v → InLeech (signVec c v) := by
  intro v hv
  rcases hv with ⟨hpar, hsum, hgol⟩
  have hmod2 : ∀ x : Int, (-x) % 2 = x % 2 := by intro x; omega
  have h0eq : (signVec c v ⟨0, by decide⟩) % 2 = (v ⟨0, by decide⟩) % 2 := by
    unfold signVec; cases c.testBit 0 <;> simp [hmod2]
  have hpar' : ∀ i : Fin 24, (signVec c v i) % 2 = (signVec c v ⟨0, by decide⟩) % 2 := by
    intro i; rw [h0eq]; unfold signVec
    cases c.testBit i.val
    · simp only [Bool.false_eq_true, ite_false]; exact hpar i
    · simp only [ite_true]; rw [hmod2]; exact hpar i
  let m := (v ⟨0, by decide⟩) % 2
  have hm01 : m = 0 ∨ m = 1 := by dsimp [m]; omega
  refine ⟨hpar', ?_, ?_⟩
  · -- sumFin (signVec c v) ≡ sumFin v (mod 8)
    rw [h0eq]
    have hdiff : sumFin (signVec c v) - sumFin v =
        sumFin (fun i : Fin 24 => if c.testBit i.val then -2 * v i else 0) := by
      rw [← sumFin_sub]
      apply sumFin_congr; intro i; unfold signVec
      cases c.testBit i.val <;> simp <;> omega
    rcases hm01 with hm0 | hm1
    · let d := leechCode v 0
      have hdG : InGolay d := by dsimp [d]; rw [← hm0]; exact hgol
      have hcd2 := golay_and_mod2 hc hdG
      have hmod8 : sumFin (fun i : Fin 24 => if c.testBit i.val then -2 * v i else 0) % 8 =
          sumFin (fun i : Fin 24 => if (c &&& d).testBit i.val then (4 : Int) else 0) % 8 := by
        apply sumFin_mod8_congr; intro i
        rw [Nat.testBit_and]
        have hpi : (v i) % 2 = 0 := by rw [← hm0]; exact hpar i
        have hdi : d.testBit i.val = decide ((v i) % 4 = 2) := by
          dsimp [d, leechCode]; rw [maskFromPred_testBit]
        cases hcb : c.testBit i.val
        · simp
        · simp only [Bool.true_and, ite_true]
          rw [hdi]
          by_cases h4 : (v i) % 4 = 2
          · simp only [decide_eq_true h4, ite_true]; omega
          · simp only [decide_eq_false h4, Bool.false_eq_true, ite_false]; omega
      have hsum4 : sumFin (fun i : Fin 24 => if (c &&& d).testBit i.val then (4 : Int) else 0) =
          4 * (popcount24 (c &&& d) : Int) := by
        rw [popcount24_eq_sumFin, ← sumFin_mul_left]
        apply sumFin_congr; intro i; split <;> rfl
      rw [hsum4] at hmod8
      omega
    · let d := leechCode v 1
      have hdG : InGolay d := by dsimp [d]; rw [← hm1]; exact hgol
      have hcd2 := golay_and_mod2 hc hdG
      have hc4 := golay_popcount_mod4 hc
      have hmod8 : sumFin (fun i : Fin 24 => if c.testBit i.val then -2 * v i else 0) % 8 =
          sumFin (fun i : Fin 24 =>
            4 * (if (c &&& d).testBit i.val then (1 : Int) else 0) -
            2 * (if c.testBit i.val then (1 : Int) else 0)) % 8 := by
        apply sumFin_mod8_congr; intro i
        rw [Nat.testBit_and]
        have hpi : (v i) % 2 = 1 := by rw [← hm1]; exact hpar i
        have hdi : d.testBit i.val = decide ((v i) % 4 = 3) := by
          dsimp [d, leechCode]; rw [maskFromPred_testBit]
        cases hcb : c.testBit i.val
        · simp
        · simp only [Bool.true_and, ite_true]
          rw [hdi]
          by_cases h4 : (v i) % 4 = 3
          · simp only [decide_eq_true h4, ite_true]; omega
          · simp only [decide_eq_false h4, Bool.false_eq_true, ite_false]; omega
      have hsum_comb :
          sumFin (fun i : Fin 24 =>
            4 * (if (c &&& d).testBit i.val then (1 : Int) else 0) -
            2 * (if c.testBit i.val then (1 : Int) else 0)) =
          4 * (popcount24 (c &&& d) : Int) - 2 * (popcount24 c : Int) := by
        rw [sumFin_sub, sumFin_mul_left, sumFin_mul_left, ← popcount24_eq_sumFin, ← popcount24_eq_sumFin]
      rw [hsum_comb] at hmod8
      omega
  · -- InGolay (leechCode (signVec c v) m)
    rw [h0eq]
    rcases hm01 with hm0 | hm1
    · have hm0' : (v ⟨0, by decide⟩) % 2 = 0 := hm0
      rw [hm0'] at hgol ⊢
      have heq : leechCode (signVec c v) 0 = leechCode v 0 := by
        apply maskFromPred_congr; intro i
        have hpi : (v i) % 2 = 0 := by rw [← hm0']; exact hpar i
        unfold signVec
        simp only [Int.zero_add]
        cases c.testBit i.val
        · rfl
        · simp only [ite_true]
          by_cases h4 : (v i) % 4 = 2
          · rw [decide_eq_true (by omega), decide_eq_true h4]
          · rw [decide_eq_false (by omega), decide_eq_false h4]
      rw [heq]; exact hgol
    · have hm1' : (v ⟨0, by decide⟩) % 2 = 1 := hm1
      rw [hm1'] at hgol ⊢
      have heq : leechCode (signVec c v) 1 = c ^^^ leechCode v 1 := by
        have hxor_lt : c ^^^ leechCode v 1 < 16777216 := (inGolay_xor hc hgol).1
        apply maskFromPred_eq_of_testBit hxor_lt
        intro i
        rw [Nat.testBit_xor, leechCode, maskFromPred_testBit]
        have hpi : (v i) % 2 = 1 := by rw [← hm1']; exact hpar i
        have h12 : (1 + 2 : Int) = 3 := rfl
        simp only [h12]
        unfold signVec
        cases c.testBit i.val
        · simp
        · simp only [ite_true, Bool.true_xor]
          by_cases h4 : (v i) % 4 = 3
          · rw [decide_eq_true h4, decide_eq_false (by omega)]; rfl
          · rw [decide_eq_false h4, decide_eq_true (by omega)]; rfl
      rw [heq]; exact inGolay_xor hc hgol

def signAuto (c : Nat) (hc : InGolay c) : LeechAuto where
  apply := signVec c
  inv := signVec c
  preserves_inLeech := signVec_preserves_inLeech hc
  inv_preserves_inLeech := signVec_preserves_inLeech hc
  left_inv := fun v _ => by
    funext i; unfold signVec; cases c.testBit i.val <;> simp
  right_inv := fun v _ => by
    funext i; unfold signVec; cases c.testBit i.val <;> simp
  preserves_dot := fun u v _ _ => by
    unfold dotI signVec
    apply sumFin_congr; intro i
    cases c.testBit i.val <;> simp [Int.neg_mul_neg]

/-- Global antipodal negation automorphism `v ↦ -v` (`signAuto 0xffffff`). -/
def negAuto : LeechAuto := signAuto 16777215 inGolay_allOnes

theorem negAuto_apply (v : Fin 24 → Int) : negAuto.apply v = fun i => -v i := by
  funext i
  change signVec 16777215 v i = -v i
  unfold signVec
  have htb : ∀ j : Fin 24, (16777215 : Nat).testBit j.val = true := by decide
  rw [htb i]; rfl

theorem leechShell_antipodal_sumListR {α : Type} (rv : RingView α) (f : (Fin 24 → Int) → α) :
    rv.sumListR leechShell (fun v => f (fun i => -v i)) = rv.sumListR leechShell f := by
  have h := leechAuto_sumListR_eq rv negAuto f
  have hcongr : rv.sumListR leechShell (fun v => f (negAuto.apply v)) =
      rv.sumListR leechShell (fun v => f (fun i => -v i)) := by
    apply rv.sumListR_congr; intro v _; rw [negAuto_apply]
  rw [← hcongr]; exact h

/-! ## Section 4: Conway's Sextet Involution `zetaAuto` -/

/-- Sextet block assignment for the 6 disjoint tetrads of `G_24`:
    `B0 = {0,1,2,3}`, `B1 = {5,6,8,13}`, `B2 = {7,10,11,18}`,
    `B3 = {4,15,17,20}`, `B4 = {9,12,21,23}`, `B5 = {14,16,19,22}`. -/
def tetradOf (i : Fin 24) : Fin 6 :=
  match i.val with
  | 0 | 1 | 2 | 3     => ⟨0, by decide⟩
  | 5 | 6 | 8 | 13    => ⟨1, by decide⟩
  | 7 | 10 | 11 | 18  => ⟨2, by decide⟩
  | 4 | 15 | 17 | 20  => ⟨3, by decide⟩
  | 9 | 12 | 21 | 23  => ⟨4, by decide⟩
  | _                 => ⟨5, by decide⟩

def tetradMembers (b : Fin 6) : Fin 4 → Fin 24 :=
  match b.val with
  | 0 => fun r => match r.val with
    | 0 => ⟨0, by decide⟩ | 1 => ⟨1, by decide⟩ | 2 => ⟨2, by decide⟩ | _ => ⟨3, by decide⟩
  | 1 => fun r => match r.val with
    | 0 => ⟨5, by decide⟩ | 1 => ⟨6, by decide⟩ | 2 => ⟨8, by decide⟩ | _ => ⟨13, by decide⟩
  | 2 => fun r => match r.val with
    | 0 => ⟨7, by decide⟩ | 1 => ⟨10, by decide⟩ | 2 => ⟨11, by decide⟩ | _ => ⟨18, by decide⟩
  | 3 => fun r => match r.val with
    | 0 => ⟨4, by decide⟩ | 1 => ⟨15, by decide⟩ | 2 => ⟨17, by decide⟩ | _ => ⟨20, by decide⟩
  | 4 => fun r => match r.val with
    | 0 => ⟨9, by decide⟩ | 1 => ⟨12, by decide⟩ | 2 => ⟨21, by decide⟩ | _ => ⟨23, by decide⟩
  | _ => fun r => match r.val with
    | 0 => ⟨14, by decide⟩ | 1 => ⟨16, by decide⟩ | 2 => ⟨19, by decide⟩ | _ => ⟨22, by decide⟩

def tetradSum (v : Fin 24 → Int) (b : Fin 6) : Int :=
  v (tetradMembers b ⟨0, by decide⟩) + v (tetradMembers b ⟨1, by decide⟩) +
  v (tetradMembers b ⟨2, by decide⟩) + v (tetradMembers b ⟨3, by decide⟩)

def zetaSign (b : Fin 6) : Int :=
  if b.val = 0 then -1 else 1

def zetaApply (v : Fin 24 → Int) (i : Fin 24) : Int :=
  let b := tetradOf i
  zetaSign b * (v i - tetradSum v b / 2)

private theorem tetradSum_even {v : Fin 24 → Int} (hv : InLeech v) (b : Fin 6) :
    tetradSum v b % 2 = 0 := by
  have h0 := hv.1 (tetradMembers b ⟨0, by decide⟩)
  have h1 := hv.1 (tetradMembers b ⟨1, by decide⟩)
  have h2 := hv.1 (tetradMembers b ⟨2, by decide⟩)
  have h3 := hv.1 (tetradMembers b ⟨3, by decide⟩)
  unfold tetradSum
  omega

private theorem tetradSum_add (u v : Fin 24 → Int) (b : Fin 6) :
    tetradSum (fun i => u i + v i) b = tetradSum u b + tetradSum v b := by
  unfold tetradSum; dsimp only; omega

private theorem tetradSum_smul (z : Int) (u : Fin 24 → Int) (b : Fin 6) :
    tetradSum (fun i => z * u i) b = z * tetradSum u b := by
  unfold tetradSum
  simp only [Int.mul_add]

private theorem int_mul_ediv_two {z s : Int} (hs : s % 2 = 0) :
    (z * s) / 2 = z * (s / 2) := by
  have hk : s = 2 * (s / 2) := by omega
  have h1 : z * s = 2 * (z * (s / 2)) := by
    calc z * s = z * (2 * (s / 2)) := congrArg (z * ·) hk
      _ = 2 * (z * (s / 2)) := by rw [← Int.mul_assoc, Int.mul_comm z 2, Int.mul_assoc]
  rw [h1]
  exact Int.mul_ediv_cancel_left (z * (s / 2)) (by decide)

private theorem zetaApply_add (u v : Fin 24 → Int) (hu : InLeech u) (hv : InLeech v) :
    zetaApply (fun i => u i + v i) = fun i => zetaApply u i + zetaApply v i := by
  funext i
  unfold zetaApply
  dsimp only
  rw [tetradSum_add]
  have heu := tetradSum_even hu (tetradOf i)
  have hev := tetradSum_even hv (tetradOf i)
  have hdiv : (tetradSum u (tetradOf i) + tetradSum v (tetradOf i)) / 2 =
      tetradSum u (tetradOf i) / 2 + tetradSum v (tetradOf i) / 2 := by omega
  rw [hdiv]
  unfold zetaSign
  split <;> omega

private theorem zetaApply_smul (z : Int) (u : Fin 24 → Int) (hu : InLeech u) :
    zetaApply (fun i => z * u i) = fun i => z * zetaApply u i := by
  funext i
  unfold zetaApply
  dsimp only
  rw [tetradSum_smul, int_mul_ediv_two (tetradSum_even hu (tetradOf i))]
  unfold zetaSign
  split
  · rw [Int.neg_one_mul, Int.neg_one_mul, Int.mul_neg, Int.mul_sub]
  · simp only [Int.one_mul, Int.mul_sub]

theorem zetaApply_preserves_inLeech : ∀ v, InLeech v → InLeech (zetaApply v) :=
  linear_preserves_inLeech zetaApply zetaApply_add zetaApply_smul
    (by decide) (by decide) (by decide) (by decide)

private theorem tetradOf_tetradMembers :
    ∀ (b : Fin 6) (r : Fin 4), tetradOf (tetradMembers b r) = b := by decide

private theorem zetaApply_invol {v : Fin 24 → Int} (hv : InLeech v) :
    zetaApply (zetaApply v) = v := by
  funext i
  let b := tetradOf i
  have hsum_z : tetradSum (zetaApply v) b = -(zetaSign b) * tetradSum v b := by
    have he := tetradSum_even hv b
    unfold tetradSum
    unfold zetaApply
    simp only [tetradOf_tetradMembers]
    unfold tetradSum at he ⊢
    unfold zetaSign
    split <;> omega
  have he := tetradSum_even hv b
  have hdiv_z : tetradSum (zetaApply v) b / 2 = -(zetaSign b) * (tetradSum v b / 2) := by
    rw [hsum_z]
    exact int_mul_ediv_two he
  change zetaSign b * (zetaSign b * (v i - tetradSum v b / 2) - tetradSum (zetaApply v) b / 2) = v i
  rw [hdiv_z]
  unfold zetaSign
  split <;> omega

/-- Permutation encoding the 6 disjoint tetrads in order, to split `dotI` into 6 blocks of 4. -/
private def tetradOrder (i : Fin 24) : Fin 24 :=
  match i.val with
  | 0  => ⟨0, by decide⟩  | 1  => ⟨1, by decide⟩  | 2  => ⟨2, by decide⟩  | 3  => ⟨3, by decide⟩
  | 4  => ⟨5, by decide⟩  | 5  => ⟨6, by decide⟩  | 6  => ⟨8, by decide⟩  | 7  => ⟨13, by decide⟩
  | 8  => ⟨7, by decide⟩  | 9  => ⟨10, by decide⟩ | 10 => ⟨11, by decide⟩ | 11 => ⟨18, by decide⟩
  | 12 => ⟨4, by decide⟩  | 13 => ⟨15, by decide⟩ | 14 => ⟨17, by decide⟩ | 15 => ⟨20, by decide⟩
  | 16 => ⟨9, by decide⟩  | 17 => ⟨12, by decide⟩ | 18 => ⟨21, by decide⟩ | 19 => ⟨23, by decide⟩
  | 20 => ⟨14, by decide⟩ | 21 => ⟨16, by decide⟩ | 22 => ⟨19, by decide⟩ | _  => ⟨22, by decide⟩

private def tetradOrderInv (i : Fin 24) : Fin 24 :=
  match i.val with
  | 0  => ⟨0, by decide⟩  | 1  => ⟨1, by decide⟩  | 2  => ⟨2, by decide⟩  | 3  => ⟨3, by decide⟩
  | 5  => ⟨4, by decide⟩  | 6  => ⟨5, by decide⟩  | 8  => ⟨6, by decide⟩  | 13 => ⟨7, by decide⟩
  | 7  => ⟨8, by decide⟩  | 10 => ⟨9, by decide⟩  | 11 => ⟨10, by decide⟩ | 18 => ⟨11, by decide⟩
  | 4  => ⟨12, by decide⟩ | 15 => ⟨13, by decide⟩ | 17 => ⟨14, by decide⟩ | 20 => ⟨15, by decide⟩
  | 9  => ⟨16, by decide⟩ | 12 => ⟨17, by decide⟩ | 21 => ⟨18, by decide⟩ | 23 => ⟨19, by decide⟩
  | 14 => ⟨20, by decide⟩ | 16 => ⟨21, by decide⟩ | 19 => ⟨22, by decide⟩ | _  => ⟨23, by decide⟩

private theorem tetradOrder_LR : ∀ i : Fin 24, tetradOrderInv (tetradOrder i) = i := by decide
private theorem tetradOrder_RL : ∀ i : Fin 24, tetradOrder (tetradOrderInv i) = i := by decide

private def blockDot (b : Fin 6) (u v : Fin 24 → Int) : Int :=
  u (tetradMembers b ⟨0, by decide⟩) * v (tetradMembers b ⟨0, by decide⟩) +
  u (tetradMembers b ⟨1, by decide⟩) * v (tetradMembers b ⟨1, by decide⟩) +
  u (tetradMembers b ⟨2, by decide⟩) * v (tetradMembers b ⟨2, by decide⟩) +
  u (tetradMembers b ⟨3, by decide⟩) * v (tetradMembers b ⟨3, by decide⟩)

private theorem sumFin24_expand (f : Fin 24 → Int) :
    sumFin f =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
      f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
      f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩ +
      f ⟨16, by decide⟩ + f ⟨17, by decide⟩ + f ⟨18, by decide⟩ + f ⟨19, by decide⟩ +
      f ⟨20, by decide⟩ + f ⟨21, by decide⟩ + f ⟨22, by decide⟩ + f ⟨23, by decide⟩ := by
  simp only [sumFin, Int.zero_add]
  rfl

private theorem dotI_eq_sum_blockDot (u v : Fin 24 → Int) :
    dotI u v =
      blockDot ⟨0, by decide⟩ u v + blockDot ⟨1, by decide⟩ u v +
      blockDot ⟨2, by decide⟩ u v + blockDot ⟨3, by decide⟩ u v +
      blockDot ⟨4, by decide⟩ u v + blockDot ⟨5, by decide⟩ u v := by
  unfold dotI
  rw [← sumFin_perm tetradOrderInv tetradOrder tetradOrder_LR tetradOrder_RL (fun i => u i * v i)]
  rw [sumFin24_expand]
  simp only [tetradOrder, blockDot, tetradMembers]
  omega

private theorem tetrad_dot_inv (u0 u1 u2 u3 v0 v1 v2 v3 hu2 hv2 : Int)
    (hsu : u0 + u1 + u2 + u3 = 2 * hu2) (hsv : v0 + v1 + v2 + v3 = 2 * hv2) :
    (u0 - hu2) * (v0 - hv2) + (u1 - hu2) * (v1 - hv2) +
    (u2 - hu2) * (v2 - hv2) + (u3 - hu2) * (v3 - hv2) =
    u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3 := by
  have hexp : ∀ x y : Int, (x - hu2) * (y - hv2) = x * y - x * hv2 - hu2 * y + hu2 * hv2 := by
    intro x y
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [hexp u0 v0, hexp u1 v1, hexp u2 v2, hexp u3 v3]
  have h1 : u0 * hv2 + u1 * hv2 + u2 * hv2 + u3 * hv2 = 2 * (hu2 * hv2) := by
    rw [← Int.add_mul, ← Int.add_mul, ← Int.add_mul, hsu, Int.mul_assoc]
  have h2 : hu2 * v0 + hu2 * v1 + hu2 * v2 + hu2 * v3 = 2 * (hu2 * hv2) := by
    rw [← Int.mul_add, ← Int.mul_add, ← Int.mul_add, hsv, ← Int.mul_assoc, Int.mul_comm hu2 2, Int.mul_assoc]
  omega

private theorem blockDot_zeta (b : Fin 6) {u v : Fin 24 → Int} (hu : InLeech u) (hv : InLeech v) :
    blockDot b (zetaApply u) (zetaApply v) = blockDot b u v := by
  unfold blockDot zetaApply
  simp only [tetradOf_tetradMembers]
  have hsq : ∀ x y : Int, (zetaSign b * x) * (zetaSign b * y) = x * y := by
    intro x y; unfold zetaSign; split
    · simp only [Int.neg_one_mul, Int.neg_mul_neg]
    · simp only [Int.one_mul]
  rw [hsq, hsq, hsq, hsq]
  have hsu : u (tetradMembers b ⟨0, by decide⟩) + u (tetradMembers b ⟨1, by decide⟩) +
      u (tetradMembers b ⟨2, by decide⟩) + u (tetradMembers b ⟨3, by decide⟩) =
      2 * (tetradSum u b / 2) := by
    have := tetradSum_even hu b; unfold tetradSum at this ⊢; omega
  have hsv : v (tetradMembers b ⟨0, by decide⟩) + v (tetradMembers b ⟨1, by decide⟩) +
      v (tetradMembers b ⟨2, by decide⟩) + v (tetradMembers b ⟨3, by decide⟩) =
      2 * (tetradSum v b / 2) := by
    have := tetradSum_even hv b; unfold tetradSum at this ⊢; omega
  exact tetrad_dot_inv _ _ _ _ _ _ _ _ _ _ hsu hsv

def zetaAuto : LeechAuto where
  apply := zetaApply
  inv := zetaApply
  preserves_inLeech := zetaApply_preserves_inLeech
  inv_preserves_inLeech := zetaApply_preserves_inLeech
  left_inv := fun _ hv => zetaApply_invol hv
  right_inv := fun _ hv => zetaApply_invol hv
  preserves_dot := fun u v hu hv => by
    rw [dotI_eq_sum_blockDot, dotI_eq_sum_blockDot]
    rw [blockDot_zeta ⟨0, by decide⟩ hu hv, blockDot_zeta ⟨1, by decide⟩ hu hv,
        blockDot_zeta ⟨2, by decide⟩ hu hv, blockDot_zeta ⟨3, by decide⟩ hu hv,
        blockDot_zeta ⟨4, by decide⟩ hu hv, blockDot_zeta ⟨5, by decide⟩ hu hv]

/-! ## Section 5: `M_24` Bitmask Action & Certified BFS Word Tables -/

def permShiftBits (c : Nat) : Nat :=
  ((c &&& 4194303) <<< 1) ||| ((c >>> 22) &&& 1) ||| (c &&& 8388608)

def invNib0 : Nat → Nat
  | 0 => 0
  | 1 => 8388608
  | 2 => 4194304
  | 3 => 12582912
  | 4 => 2048
  | 5 => 8390656
  | 6 => 4196352
  | 7 => 12584960
  | 8 => 32768
  | 9 => 8421376
  | 10 => 4227072
  | 11 => 12615680
  | 12 => 34816
  | 13 => 8423424
  | 14 => 4229120
  | 15 => 12617728
  | _ => 0

def invNib1 : Nat → Nat
  | 0 => 0
  | 1 => 131072
  | 2 => 512
  | 3 => 131584
  | 4 => 524288
  | 5 => 655360
  | 6 => 524800
  | 7 => 655872
  | 8 => 8192
  | 9 => 139264
  | 10 => 8704
  | 11 => 139776
  | 12 => 532480
  | 13 => 663552
  | 14 => 532992
  | 15 => 664064
  | _ => 0

def invNib2 : Nat → Nat
  | 0 => 0
  | 1 => 1048576
  | 2 => 32
  | 3 => 1048608
  | 4 => 65536
  | 5 => 1114112
  | 6 => 65568
  | 7 => 1114144
  | 8 => 4
  | 9 => 1048580
  | 10 => 36
  | 11 => 1048612
  | 12 => 65540
  | 13 => 1114116
  | 14 => 65572
  | 15 => 1114148
  | _ => 0

def invNib3 : Nat → Nat
  | 0 => 0
  | 1 => 2097152
  | 2 => 128
  | 3 => 2097280
  | 4 => 262144
  | 5 => 2359296
  | 6 => 262272
  | 7 => 2359424
  | 8 => 8
  | 9 => 2097160
  | 10 => 136
  | 11 => 2097288
  | 12 => 262152
  | 13 => 2359304
  | 14 => 262280
  | 15 => 2359432
  | _ => 0

def invNib4 : Nat → Nat
  | 0 => 0
  | 1 => 1024
  | 2 => 16
  | 3 => 1040
  | 4 => 16384
  | 5 => 17408
  | 6 => 16400
  | 7 => 17424
  | 8 => 64
  | 9 => 1088
  | 10 => 80
  | 11 => 1104
  | 12 => 16448
  | 13 => 17472
  | 14 => 16464
  | 15 => 17488
  | _ => 0

def invNib5 : Nat → Nat
  | 0 => 0
  | 1 => 256
  | 2 => 4096
  | 3 => 4352
  | 4 => 2
  | 5 => 258
  | 6 => 4098
  | 7 => 4354
  | 8 => 1
  | 9 => 257
  | 10 => 4097
  | 11 => 4353
  | 12 => 3
  | 13 => 259
  | 14 => 4099
  | 15 => 4355
  | _ => 0

def permInvBits (c : Nat) : Nat :=
  invNib0 (c &&& 15) |||
  invNib1 ((c >>> 4) &&& 15) |||
  invNib2 ((c >>> 8) &&& 15) |||
  invNib3 ((c >>> 12) &&& 15) |||
  invNib4 ((c >>> 16) &&& 15) |||
  invNib5 ((c >>> 20) &&& 15)

private theorem permShiftBits_testBit (c : Nat) (i : Fin 24) :
    (permShiftBits c).testBit i.val = c.testBit (permShiftInv i).val := by
  unfold permShiftBits permShiftInv
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · have hieq : i = ⟨0, by decide⟩ := Fin.ext h0
    subst hieq; simp; rfl
  · by_cases h23 : i.val < 23
    · have h1 : decide (1 ≤ i.val) = true := decide_eq_true (by omega)
      have hmask1 : (4194303 : Nat).testBit (i.val - 1) = true := by
        have hlt : i.val - 1 < 22 := by omega
        have htest : ∀ j : Fin 22, (4194303 : Nat).testBit j.val = true := by decide
        exact htest ⟨i.val - 1, hlt⟩
      have hmask2 : (1 : Nat).testBit i.val = false := by
        have htest : ∀ j : Fin 24, j.val ≠ 0 → (1 : Nat).testBit j.val = false := by decide
        exact htest i h0
      have hmask3 : (8388608 : Nat).testBit i.val = false := by
        have htest : ∀ j : Fin 24, j.val < 23 → (8388608 : Nat).testBit j.val = false := by decide
        exact htest i h23
      simp [h0, h23, h1, hmask1, hmask2, hmask3]
    · have hieq : i = ⟨23, by decide⟩ := Fin.ext (show i.val = 23 by omega)
      subst hieq
      have h1 : (4194303 : Nat).testBit 22 = false := by decide
      have h2 : (1 : Nat).testBit 23 = false := by decide
      have h3 : (8388608 : Nat).testBit 23 = true := by decide
      simp [h1, h2, h3]; rfl

private theorem invNib0_tb : ∀ (n : Fin 16) (i : Fin 24),
    (invNib0 n.val).testBit i.val =
      if (permInvFn i).val < 4 then n.val.testBit (permInvFn i).val else false := by decide

private theorem invNib1_tb : ∀ (n : Fin 16) (i : Fin 24),
    (invNib1 n.val).testBit i.val =
      if 4 ≤ (permInvFn i).val ∧ (permInvFn i).val < 8 then n.val.testBit ((permInvFn i).val - 4) else false := by decide

private theorem invNib2_tb : ∀ (n : Fin 16) (i : Fin 24),
    (invNib2 n.val).testBit i.val =
      if 8 ≤ (permInvFn i).val ∧ (permInvFn i).val < 12 then n.val.testBit ((permInvFn i).val - 8) else false := by decide

private theorem invNib3_tb : ∀ (n : Fin 16) (i : Fin 24),
    (invNib3 n.val).testBit i.val =
      if 12 ≤ (permInvFn i).val ∧ (permInvFn i).val < 16 then n.val.testBit ((permInvFn i).val - 12) else false := by decide

private theorem invNib4_tb : ∀ (n : Fin 16) (i : Fin 24),
    (invNib4 n.val).testBit i.val =
      if 16 ≤ (permInvFn i).val ∧ (permInvFn i).val < 20 then n.val.testBit ((permInvFn i).val - 16) else false := by decide

private theorem invNib5_tb : ∀ (n : Fin 16) (i : Fin 24),
    (invNib5 n.val).testBit i.val =
      if 20 ≤ (permInvFn i).val then n.val.testBit ((permInvFn i).val - 20) else false := by decide

private theorem and15_lt (x : Nat) : x &&& 15 < 16 :=
  Nat.lt_succ_of_le Nat.and_le_right

private theorem testBit_and15_of_lt4 (x j : Nat) (hj : j < 4) :
    (x &&& 15).testBit j = x.testBit j := by
  rw [Nat.testBit_and]
  have h15 : ∀ r : Fin 4, (15 : Nat).testBit r.val = true := by decide
  rw [h15 ⟨j, hj⟩, Bool.and_true]

private theorem permInvBits_nib_dispatch (c p : Nat) (hp : p < 24) :
    ((if p < 4 then (c &&& 15).testBit p else false) ||
     (if 4 ≤ p ∧ p < 8 then ((c >>> 4) &&& 15).testBit (p - 4) else false) ||
     (if 8 ≤ p ∧ p < 12 then ((c >>> 8) &&& 15).testBit (p - 8) else false) ||
     (if 12 ≤ p ∧ p < 16 then ((c >>> 12) &&& 15).testBit (p - 12) else false) ||
     (if 16 ≤ p ∧ p < 20 then ((c >>> 16) &&& 15).testBit (p - 16) else false) ||
     (if 20 ≤ p then ((c >>> 20) &&& 15).testBit (p - 20) else false)) = c.testBit p := by
  have h_if : ∀ {P : Prop} [Decidable P] {a b : Bool}, P → (if P then a else b) = a :=
    fun h => by split <;> first | rfl | contradiction
  have h_nif : ∀ {P : Prop} [Decidable P] {a b : Bool}, ¬ P → (if P then a else b) = b :=
    fun h => by split <;> first | contradiction | rfl
  by_cases h0 : p < 4
  · have h1 : ¬ (4 ≤ p ∧ p < 8) := fun ⟨ha, _⟩ => by omega
    have h2 : ¬ (8 ≤ p ∧ p < 12) := fun ⟨ha, _⟩ => by omega
    have h3 : ¬ (12 ≤ p ∧ p < 16) := fun ⟨ha, _⟩ => by omega
    have h4 : ¬ (16 ≤ p ∧ p < 20) := fun ⟨ha, _⟩ => by omega
    have h5 : ¬ (20 ≤ p) := by omega
    rw [h_if h0, h_nif h1, h_nif h2, h_nif h3, h_nif h4, h_nif h5]
    simp only [Bool.or_false]
    exact testBit_and15_of_lt4 c p h0
  · by_cases h1 : p < 8
    · have hc1 : 4 ≤ p ∧ p < 8 := ⟨by omega, h1⟩
      have h2 : ¬ (8 ≤ p ∧ p < 12) := fun ⟨ha, _⟩ => by omega
      have h3 : ¬ (12 ≤ p ∧ p < 16) := fun ⟨ha, _⟩ => by omega
      have h4 : ¬ (16 ≤ p ∧ p < 20) := fun ⟨ha, _⟩ => by omega
      have h5 : ¬ (20 ≤ p) := by omega
      rw [h_nif h0, h_if hc1, h_nif h2, h_nif h3, h_nif h4, h_nif h5]
      simp only [Bool.or_false, Bool.false_or]
      rw [testBit_and15_of_lt4 _ _ (by omega), Nat.testBit_shiftRight]
      congr 1; omega
    · by_cases h2 : p < 12
      · have hc1 : ¬ (4 ≤ p ∧ p < 8) := fun ⟨_, hb⟩ => by omega
        have hc2 : 8 ≤ p ∧ p < 12 := ⟨by omega, h2⟩
        have h3 : ¬ (12 ≤ p ∧ p < 16) := fun ⟨ha, _⟩ => by omega
        have h4 : ¬ (16 ≤ p ∧ p < 20) := fun ⟨ha, _⟩ => by omega
        have h5 : ¬ (20 ≤ p) := by omega
        rw [h_nif h0, h_nif hc1, h_if hc2, h_nif h3, h_nif h4, h_nif h5]
        simp only [Bool.or_false, Bool.false_or]
        rw [testBit_and15_of_lt4 _ _ (by omega), Nat.testBit_shiftRight]
        congr 1; omega
      · by_cases h3 : p < 16
        · have hc1 : ¬ (4 ≤ p ∧ p < 8) := fun ⟨_, hb⟩ => by omega
          have hc2 : ¬ (8 ≤ p ∧ p < 12) := fun ⟨_, hb⟩ => by omega
          have hc3 : 12 ≤ p ∧ p < 16 := ⟨by omega, h3⟩
          have h4 : ¬ (16 ≤ p ∧ p < 20) := fun ⟨ha, _⟩ => by omega
          have h5 : ¬ (20 ≤ p) := by omega
          rw [h_nif h0, h_nif hc1, h_nif hc2, h_if hc3, h_nif h4, h_nif h5]
          simp only [Bool.or_false, Bool.false_or]
          rw [testBit_and15_of_lt4 _ _ (by omega), Nat.testBit_shiftRight]
          congr 1; omega
        · by_cases h4 : p < 20
          · have hc1 : ¬ (4 ≤ p ∧ p < 8) := fun ⟨_, hb⟩ => by omega
            have hc2 : ¬ (8 ≤ p ∧ p < 12) := fun ⟨_, hb⟩ => by omega
            have hc3 : ¬ (12 ≤ p ∧ p < 16) := fun ⟨_, hb⟩ => by omega
            have hc4 : 16 ≤ p ∧ p < 20 := ⟨by omega, h4⟩
            have h5 : ¬ (20 ≤ p) := by omega
            rw [h_nif h0, h_nif hc1, h_nif hc2, h_nif hc3, h_if hc4, h_nif h5]
            simp only [Bool.or_false, Bool.false_or]
            rw [testBit_and15_of_lt4 _ _ (by omega), Nat.testBit_shiftRight]
            congr 1; omega
          · have hc1 : ¬ (4 ≤ p ∧ p < 8) := fun ⟨_, hb⟩ => by omega
            have hc2 : ¬ (8 ≤ p ∧ p < 12) := fun ⟨_, hb⟩ => by omega
            have hc3 : ¬ (12 ≤ p ∧ p < 16) := fun ⟨_, hb⟩ => by omega
            have hc4 : ¬ (16 ≤ p ∧ p < 20) := fun ⟨_, hb⟩ => by omega
            have hc5 : 20 ≤ p := by omega
            rw [h_nif h0, h_nif hc1, h_nif hc2, h_nif hc3, h_nif hc4, h_if hc5]
            simp only [Bool.or_false, Bool.false_or]
            rw [testBit_and15_of_lt4 _ _ (by omega), Nat.testBit_shiftRight]
            congr 1; omega

private theorem permInvBits_testBit (c : Nat) (i : Fin 24) :
    (permInvBits c).testBit i.val = c.testBit (permInvFn i).val := by
  unfold permInvBits
  simp only [Nat.testBit_or]
  rw [invNib0_tb ⟨c &&& 15, and15_lt _⟩ i,
      invNib1_tb ⟨(c >>> 4) &&& 15, and15_lt _⟩ i,
      invNib2_tb ⟨(c >>> 8) &&& 15, and15_lt _⟩ i,
      invNib3_tb ⟨(c >>> 12) &&& 15, and15_lt _⟩ i,
      invNib4_tb ⟨(c >>> 16) &&& 15, and15_lt _⟩ i,
      invNib5_tb ⟨(c >>> 20) &&& 15, and15_lt _⟩ i]
  exact permInvBits_nib_dispatch c (permInvFn i).val (permInvFn i).isLt

def applyWordBitsGo : Nat → Nat → Nat → Nat
  | 0, _, c => c
  | fuel + 1, w, c =>
    if w ≤ 1 then c
    else applyWordBitsGo fuel (w / 2) (if w % 2 = 1 then permInvBits c else permShiftBits c)

def applyWordBits (w c : Nat) : Nat := applyWordBitsGo 20 w c

def applyWordPermInvGo : Nat → Nat → Fin 24 → Fin 24
  | 0, _, i => i
  | fuel + 1, w, i =>
    if w ≤ 1 then i
    else (if w % 2 = 1 then permInvFn else permShiftInv) (applyWordPermInvGo fuel (w / 2) i)

def applyWordPermInv (w : Nat) (i : Fin 24) : Fin 24 := applyWordPermInvGo 20 w i

def applyWordAutoGo : Nat → Nat → LeechAuto
  | 0, _ => LeechAuto.id
  | fuel + 1, w =>
    if w ≤ 1 then LeechAuto.id
    else (applyWordAutoGo fuel (w / 2)).comp (if w % 2 = 1 then permInvAuto else permShiftAuto)

def applyWordAuto (w : Nat) : LeechAuto := applyWordAutoGo 20 w

theorem applyWordAutoGo_apply (fuel w : Nat) (v : Fin 24 → Int) (i : Fin 24) :
    (applyWordAutoGo fuel w).apply v i = v (applyWordPermInvGo fuel w i) := by
  induction fuel generalizing w v with
  | zero => rfl
  | succ k ih =>
    simp only [applyWordAutoGo, applyWordPermInvGo]
    split
    · rfl
    · simp only [LeechAuto.comp]
      rw [ih (w / 2)]
      split <;> rfl

theorem applyWordAuto_apply (w : Nat) (v : Fin 24 → Int) (i : Fin 24) :
    (applyWordAuto w).apply v i = v (applyWordPermInv w i) :=
  applyWordAutoGo_apply 20 w v i

theorem applyWordBitsGo_testBit (fuel w c : Nat) (i : Fin 24) :
    (applyWordBitsGo fuel w c).testBit i.val = c.testBit (applyWordPermInvGo fuel w i).val := by
  induction fuel generalizing w c with
  | zero => rfl
  | succ k ih =>
    simp only [applyWordBitsGo, applyWordPermInvGo]
    split
    · rfl
    · rw [ih (w / 2)]
      split
      · exact permInvBits_testBit c _
      · exact permShiftBits_testBit c _

theorem applyWordBits_testBit (w c : Nat) (i : Fin 24) :
    (applyWordBits w c).testBit i.val = c.testBit (applyWordPermInv w i).val :=
  applyWordBitsGo_testBit 20 w c i

/-- BFS word mapping each coordinate `k ∈ Fin 24` to coordinate `0` (`1 <<< 0 = 1`). -/
def coordWordFn (k : Fin 24) : Nat :=
  match k.val with
  | 0 => 1
  | 1 => 5
  | 2 => 37
  | 3 => 258
  | 4 => 129
  | 5 => 66
  | 6 => 33
  | 7 => 34
  | 8 => 17
  | 9 => 72
  | 10 => 36
  | 11 => 18
  | 12 => 9
  | 13 => 69
  | 14 => 65
  | 15 => 146
  | 16 => 73
  | 17 => 64
  | 18 => 32
  | 19 => 16
  | 20 => 8
  | 21 => 4
  | 22 => 2
  | 23 => 3
  | _ => 0

theorem coordWords_all :
    ∀ k : Fin 24, applyWordBits (coordWordFn k) (1 <<< k.val) = 1 := by
  decide

/-- BFS word mapping each unordered pair `(i, j)` with `i < j` to `{0, 1}` (`mask = 3`). -/
def pairWordFn (i j : Fin 24) : Nat :=
  match i.val with
  | 0 => match j.val with
    | 1 => 1 | 2 => 2112 | 3 => 769 | 4 => 193 | 5 => 33801 | 6 => 49
    | 7 => 3073 | 8 => 25 | 9 => 9362 | 10 => 385 | 11 => 18 | 12 => 13
    | 13 => 4164 | 14 => 97 | 15 => 146 | 16 => 16901 | 17 => 1170 | 18 => 1537
    | 19 => 3088 | 20 => 6152 | 21 => 6145 | 22 => 2 | 23 => 10
    | _ => 0
  | 1 => match j.val with
    | 2 => 53 | 3 => 1056 | 4 => 3344 | 5 => 1541 | 6 => 17426 | 7 => 389
    | 8 => 2052 | 9 => 197 | 10 => 4681 | 11 => 1032 | 12 => 9 | 13 => 101
    | 14 => 2082 | 15 => 773 | 16 => 73 | 17 => 17538 | 18 => 585 | 19 => 12293
    | 20 => 1544 | 21 => 3076 | 22 => 4224 | 23 => 5
    | _ => 0
  | 2 => match j.val with
    | 3 => 421 | 4 => 528 | 5 => 1672 | 6 => 1088 | 7 => 8713 | 8 => 1028
    | 9 => 1026 | 10 => 1040 | 11 => 18722 | 12 => 516 | 13 => 69 | 14 => 805
    | 15 => 1041 | 16 => 4388 | 17 => 581 | 18 => 8769 | 19 => 784 | 20 => 8770
    | 21 => 772 | 22 => 1538 | 23 => 37
    | _ => 0
  | 3 => match j.val with
    | 4 => 2121 | 5 => 264 | 6 => 836 | 7 => 544 | 8 => 4610 | 9 => 514
    | 10 => 513 | 11 => 520 | 12 => 9361 | 13 => 258 | 14 => 549 | 15 => 3218
    | 16 => 3145 | 17 => 2194 | 18 => 800 | 19 => 24834 | 20 => 392 | 21 => 4385
    | 22 => 386 | 23 => 293
    | _ => 0
  | 4 => match j.val with
    | 5 => 6416 | 6 => 132 | 7 => 418 | 8 => 272 | 9 => 2305 | 10 => 257
    | 11 => 290 | 12 => 260 | 13 => 12418 | 14 => 129 | 15 => 3204 | 16 => 1609
    | 17 => 12578 | 18 => 1097 | 19 => 400 | 20 => 12417 | 21 => 196 | 22 => 35077
    | 23 => 2341
    | _ => 0
  | 5 => match j.val with
    | 6 => 3208 | 7 => 66 | 8 => 209 | 9 => 136 | 10 => 3138 | 11 => 2053
    | 12 => 145 | 13 => 130 | 14 => 6209 | 15 => 1029 | 16 => 1602 | 17 => 1152
    | 18 => 6289 | 19 => 834 | 20 => 200 | 21 => 12292 | 22 => 98 | 23 => 12354
    | _ => 0
  | 6 => match j.val with
    | 7 => 1604 | 8 => 33 | 9 => 1669 | 10 => 68 | 11 => 1569 | 12 => 4232
    | 13 => 577 | 14 => 65 | 15 => 24832 | 16 => 3105 | 17 => 801 | 18 => 576
    | 19 => 6160 | 20 => 417 | 21 => 100 | 22 => 6146 | 23 => 6177
    | _ => 0
  | 7 => match j.val with
    | 8 => 802 | 9 => 261 | 10 => 2193 | 11 => 34 | 12 => 1169 | 13 => 2116
    | 14 => 1570 | 15 => 517 | 16 => 12416 | 17 => 16528 | 18 => 416 | 19 => 288
    | 20 => 3080 | 21 => 3333 | 22 => 50 | 23 => 8329
    | _ => 0
  | 8 => match j.val with
    | 9 => 401 | 10 => 2085 | 11 => 17541 | 12 => 17 | 13 => 6161 | 14 => 1058
    | 15 => 785 | 16 => 4133 | 17 => 6208 | 18 => 8264 | 19 => 208 | 20 => 144
    | 21 => 1540 | 22 => 3089 | 23 => 12305
    | _ => 0
  | 9 => match j.val with
    | 10 => 3205 | 11 => 3345 | 12 => 17536 | 13 => 133 | 14 => 3144 | 15 => 529
    | 16 => 1608 | 17 => 8482 | 18 => 3104 | 19 => 4132 | 20 => 104 | 21 => 72
    | 22 => 770 | 23 => 16900
    | _ => 0
  | 10 => match j.val with
    | 11 => 3090 | 12 => 8712 | 13 => 8768 | 14 => 420 | 15 => 1572 | 16 => 2114
    | 17 => 804 | 18 => 4241 | 19 => 1552 | 20 => 2066 | 21 => 52 | 22 => 36
    | 23 => 8450
    | _ => 0
  | 11 => match j.val with
    | 12 => 1545 | 13 => 4356 | 14 => 4384 | 15 => 210 | 16 => 786 | 17 => 1057
    | 18 => 402 | 19 => 2177 | 20 => 776 | 21 => 1033 | 22 => 26 | 23 => 4225
    | _ => 0
  | 12 => match j.val with
    | 13 => 1666 | 14 => 2178 | 15 => 2192 | 16 => 105 | 17 => 393 | 18 => 6418
    | 19 => 201 | 20 => 1168 | 21 => 388 | 22 => 6153 | 23 => 3072
    | _ => 0
  | 13 => match j.val with
    | 14 => 833 | 15 => 1089 | 16 => 1096 | 17 => 837 | 18 => 2306 | 19 => 3209
    | 20 => 1605 | 21 => 584 | 22 => 194 | 23 => 1536
    | _ => 0
  | 14 => match j.val with
    | 15 => 512 | 16 => 2120 | 17 => 548 | 18 => 3346 | 19 => 1153 | 20 => 9360
    | 21 => 4226 | 22 => 292 | 23 => 768
    | _ => 0
  | 15 => match j.val with
    | 16 => 256 | 17 => 1060 | 18 => 274 | 19 => 1673 | 20 => 9221 | 21 => 4680
    | 22 => 2113 | 23 => 384
    | _ => 0
  | 16 => match j.val with
    | 17 => 128 | 18 => 530 | 19 => 137 | 20 => 1042 | 21 => 6148 | 22 => 2340
    | 23 => 192
    | _ => 0
  | 17 => match j.val with
    | 18 => 64 | 19 => 265 | 20 => 545 | 21 => 521 | 22 => 3074 | 23 => 96
    | _ => 0
  | 18 => match j.val with
    | 19 => 32 | 20 => 2117 | 21 => 4357 | 22 => 4165 | 23 => 48
    | _ => 0
  | 19 => match j.val with
    | 20 => 16 | 21 => 8210 | 22 => 12304 | 23 => 24
    | _ => 0
  | 20 => match j.val with
    | 21 => 8 | 22 => 4105 | 23 => 12
    | _ => 0
  | 21 => match j.val with
    | 22 => 4 | 23 => 6
    | _ => 0
  | 22 => match j.val with
    | 23 => 3
    | _ => 0
  | _ => 0

theorem pairWords_all :
    ∀ i : Fin 24, ∀ j : Fin 24, i.val < j.val →
      applyWordBits (pairWordFn i j) ((1 <<< i.val) ||| (1 <<< j.val)) = 3 := by
  decide

/-- Sliced BFS words mapping each `G_24` octad `c = encodeGolay (256*a + 16*b + r)`
    to `O0 = 0x216f = 8559` (the union of sextet blocks 0 and 1). -/
def octadWordSlice0 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 1 => 33281 | 2 => 49441 | 3 => 3074 | 4 => 2048 | 5 => 139556 | 6 => 9 | 7 => 1537 | 8 => 1024 | 9 => 26640 | 10 => 69778 | 12 => 6657 | 13 => 69 | 15 => 12293 | _ => 0
  | 1 => match r.val with
    | 0 => 512 | 2 => 13320 | 3 => 16968 | 4 => 74825 | 5 => 34889 | 6 => 2341 | 8 => 25600 | 9 => 1168 | 10 => 549 | 11 => 74753 | 12 => 8322 | 15 => 65538 | _ => 0
  | 2 => match r.val with
    | 0 => 67877 | 1 => 256 | 2 => 1568 | 4 => 6660 | 5 => 2120 | 6 => 8484 | 8 => 4226 | 9 => 51474 | 10 => 17553 | 11 => 24850 | 12 => 18725 | 13 => 33033 | _ => 0
  | 3 => match r.val with
    | 0 => 198912 | 1 => 12800 | 2 => 1541 | 3 => 584 | 4 => 4389 | 6 => 66692 | 9 => 4161 | 14 => 32769 | _ => 0
  | 4 => match r.val with
    | 0 => 74752 | 1 => 13 | 2 => 128 | 3 => 205953 | 4 => 12805 | 5 => 784 | 8 => 3330 | 9 => 35074 | 10 => 1060 | 12 => 4361 | 13 => 4242 | 14 => 8261 | _ => 0
  | 5 => match r.val with
    | 0 => 2113 | 1 => 274 | 2 => 25737 | 5 => 16400 | 6 => 1666 | 7 => 12425 | 8 => 49424 | 10 => 17540 | _ => 0
  | 6 => match r.val with
    | 0 => 2084 | 1 => 99456 | 3 => 6400 | 4 => 12325 | 5 => 12289 | 6 => 292 | 8 => 37440 | 9 => 33024 | 12 => 33346 | _ => 0
  | 7 => match r.val with
    | 0 => 51217 | 3 => 12433 | 10 => 3218 | 12 => 49289 | _ => 0
  | 8 => match r.val with
    | 0 => 37376 | 1 => 3088 | 2 => 101 | 3 => 3106 | 4 => 777 | 5 => 64 | 6 => 9220 | 7 => 135746 | 8 => 12304 | 9 => 66050 | 10 => 392 | 14 => 37381 | _ => 0
  | 9 => match r.val with
    | 0 => 1665 | 1 => 32912 | 2 => 17537 | 5 => 530 | 8 => 3204 | 10 => 2121 | 12 => 6273 | 13 => 4164 | _ => 0
  | 10 => match r.val with
    | 1 => 4674 | 2 => 37385 | 3 => 137 | 4 => 18569 | 8 => 1154 | 11 => 8200 | 12 => 833 | 14 => 65664 | _ => 0
  | 11 => match r.val with
    | 0 => 3141 | 1 => 24712 | 4 => 8770 | 7 => 2 | 8 => 24834 | _ => 0
  | 12 => match r.val with
    | 0 => 1042 | 2 => 49728 | 4 => 6672 | 7 => 3200 | 8 => 24580 | 10 => 6177 | 11 => 1056 | 13 => 146 | _ => 0
  | 13 => match r.val with
    | 0 => 18720 | 1 => 16640 | 2 => 16512 | 4 => 3080 | 8 => 16673 | _ => 0
  | 14 => match r.val with
    | 0 => 53320 | 1 => 49440 | 2 => 36932 | 6 => 24832 | _ => 0
  | 15 => match r.val with
    | 4 => 1609 | 9 => 66082 | _ => 0
  | _ => 0

def octadWordSlice1 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 0 => 49225 | 1 => 18688 | 3 => 1544 | 4 => 805 | 6 => 1553 | 7 => 67720 | 8 => 12868 | 9 => 6213 | 10 => 24581 | 11 => 32 | 12 => 4610 | 14 => 67873 | _ => 0
  | 1 => match r.val with
    | 0 => 106498 | 1 => 6152 | 2 => 6149 | 3 => 33025 | 4 => 196 | 5 => 384 | 8 => 13348 | 12 => 132161 | _ => 0
  | 2 => match r.val with
    | 0 => 13317 | 1 => 26661 | 2 => 16456 | 3 => 53266 | 5 => 66704 | 6 => 25122 | 10 => 265 | 12 => 98850 | _ => 0
  | 3 => match r.val with
    | 0 => 1602 | 5 => 16965 | 8 => 3209 | 9 => 4612 | 10 => 2082 | _ => 0
  | 4 => match r.val with
    | 0 => 65 | 2 => 49161 | 3 => 2337 | 4 => 100489 | 5 => 3109 | 6 => 1093 | 9 => 148549 | 10 => 16421 | _ => 0
  | 5 => match r.val with
    | 0 => 24 | 1 => 577 | 6 => 4100 | 9 => 6661 | 12 => 32832 | _ => 0
  | 6 => match r.val with
    | 0 => 3208 | 2 => 12356 | 8 => 4385 | 15 => 1 | _ => 0
  | 7 => match r.val with
    | 0 => 12417 | 4 => 25728 | _ => 0
  | 8 => match r.val with
    | 0 => 16521 | 1 => 521 | 2 => 1090 | 4 => 24864 | 8 => 49168 | 9 => 3336 | 13 => 289 | 14 => 1600 | _ => 0
  | 9 => match r.val with
    | 1 => 12290 | 2 => 26626 | 4 => 36881 | 6 => 528 | 11 => 73 | _ => 0
  | 10 => match r.val with
    | 0 => 9360 | 2 => 8320 | 4 => 37442 | 5 => 8256 | 8 => 1540 | _ => 0
  | 11 => match r.val with
    | 0 => 25668 | _ => 0
  | 12 => match r.val with
    | 0 => 98852 | 1 => 26660 | 3 => 24720 | 4 => 18466 | 12 => 12416 | _ => 0
  | 13 => match r.val with
    | 8 => 50 | _ => 0
  | 14 => match r.val with
    | 1 => 33348 | 8 => 12869 | _ => 0
  | 15 => match r.val with
    | 2 => 33041 | _ => 0
  | _ => 0

def octadWordSlice2 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 0 => 72 | 1 => 53256 | 2 => 135744 | 3 => 9344 | 5 => 2065 | 6 => 772 | 8 => 6404 | 9 => 4132 | 10 => 2192 | 12 => 12421 | 14 => 33860 | 15 => 25744 | _ => 0
  | 1 => match r.val with
    | 0 => 9225 | 1 => 6434 | 3 => 49701 | 4 => 133410 | 5 => 9232 | 6 => 16 | 9 => 2305 | 10 => 8449 | 12 => 73860 | _ => 0
  | 2 => match r.val with
    | 0 => 53249 | 2 => 3076 | 3 => 32833 | 4 => 16453 | 5 => 8209 | 7 => 36896 | 8 => 98 | 10 => 192 | _ => 0
  | 3 => match r.val with
    | 0 => 6674 | 1 => 24585 | 8 => 106500 | 12 => 6433 | _ => 0
  | 4 => match r.val with
    | 0 => 16520 | 1 => 106533 | 2 => 25601 | 3 => 67592 | 4 => 8228 | 6 => 26633 | 11 => 33352 | 12 => 12561 | _ => 0
  | 5 => match r.val with
    | 0 => 2185 | 4 => 2117 | 8 => 4169 | 9 => 49425 | _ => 0
  | 6 => match r.val with
    | 0 => 801 | 6 => 3105 | 9 => 6153 | 10 => 16386 | _ => 0
  | 7 => match r.val with
    | 0 => 9352 | 2 => 2306 | 5 => 1041 | _ => 0
  | 8 => match r.val with
    | 0 => 25730 | 1 => 517 | 4 => 24649 | 6 => 18693 | 8 => 1570 | 9 => 148548 | 11 => 16641 | 12 => 1160 | _ => 0
  | 9 => match r.val with
    | 0 => 32913 | 2 => 66064 | 3 => 196896 | 4 => 98576 | _ => 0
  | 10 => match r.val with
    | 0 => 12 | 1 => 273 | 2 => 4613 | 4 => 1029 | 13 => 2050 | _ => 0
  | 11 => match r.val with
    | 2 => 50241 | 8 => 16416 | _ => 0
  | 12 => match r.val with
    | 1 => 1604 | 2 => 8776 | 4 => 6178 | 5 => 261 | 8 => 131650 | _ => 0
  | 13 => match r.val with
    | 1 => 35077 | 14 => 53 | _ => 0
  | 14 => match r.val with
    | 0 => 70162 | 8 => 12864 | _ => 0
  | _ => 0

def octadWordSlice3 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 0 => 132165 | 1 => 8324 | 2 => 4165 | 4 => 35105 | 5 => 545 | 6 => 194 | 8 => 12432 | 9 => 9353 | _ => 0
  | 1 => match r.val with
    | 0 => 24584 | 2 => 1668 | 10 => 2309 | 13 => 800 | _ => 0
  | 2 => match r.val with
    | 0 => 6209 | 3 => 6145 | 4 => 13313 | 9 => 147522 | 12 => 264 | _ => 0
  | 3 => match r.val with
    | 0 => 32773 | 6 => 581 | _ => 0
  | 4 => match r.val with
    | 0 => 4680 | 5 => 4160 | 8 => 18721 | 10 => 4128 | 12 => 4232 | _ => 0
  | 5 => match r.val with
    | 0 => 770 | 3 => 6658 | _ => 0
  | 6 => match r.val with
    | 0 => 136 | 1 => 12834 | _ => 0
  | 8 => match r.val with
    | 0 => 49426 | 1 => 1169 | 2 => 13330 | 7 => 12360 | 8 => 9233 | _ => 0
  | 9 => match r.val with
    | 4 => 24705 | 8 => 6208 | _ => 0
  | 10 => match r.val with
    | 10 => 26624 | _ => 0
  | 11 => match r.val with
    | 1 => 25 | _ => 0
  | 12 => match r.val with
    | 2 => 16674 | _ => 0
  | 13 => match r.val with
    | 0 => 33928 | _ => 0
  | 14 => match r.val with
    | 4 => 67876 | _ => 0
  | _ => 0

def octadWordSlice4 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 0 => 8210 | 1 => 36 | 2 => 102930 | 3 => 26628 | 4 => 67872 | 5 => 37 | 6 => 4672 | 7 => 4677 | 8 => 1605 | 10 => 16904 | 11 => 16517 | 12 => 386 | _ => 0
  | 1 => match r.val with
    | 0 => 52 | 1 => 3202 | 3 => 2066 | 4 => 1096 | 8 => 8336 | 9 => 49156 | 12 => 16930 | 14 => 12872 | _ => 0
  | 2 => match r.val with
    | 0 => 12424 | 1 => 36880 | 2 => 3217 | 7 => 25092 | 8 => 66705 | 10 => 4616 | 13 => 8 | 14 => 99336 | _ => 0
  | 3 => match r.val with
    | 1 => 24865 | 2 => 4224 | 4 => 35073 | 5 => 4609 | 8 => 36930 | _ => 0
  | 4 => match r.val with
    | 1 => 33809 | 2 => 1161 | 4 => 1538 | 6 => 53392 | 8 => 33937 | 9 => 99457 | 11 => 37377 | 14 => 18448 | _ => 0
  | 5 => match r.val with
    | 0 => 260 | 1 => 49 | 2 => 257 | 4 => 96 | 13 => 102912 | _ => 0
  | 6 => match r.val with
    | 0 => 3337 | 2 => 17538 | 3 => 145 | 4 => 4113 | _ => 0
  | 7 => match r.val with
    | 0 => 53250 | 8 => 51461 | _ => 0
  | 8 => match r.val with
    | 0 => 288 | 1 => 8260 | 2 => 8768 | 3 => 102976 | 4 => 16450 | 5 => 36928 | 6 => 33796 | 9 => 4114 | 12 => 16385 | _ => 0
  | 9 => match r.val with
    | 0 => 8258 | 6 => 16676 | 9 => 12420 | 10 => 24612 | _ => 0
  | 10 => match r.val with
    | 0 => 4233 | 4 => 12322 | 8 => 1092 | 9 => 258 | _ => 0
  | 11 => match r.val with
    | 0 => 33349 | 2 => 106513 | _ => 0
  | 12 => match r.val with
    | 0 => 2114 | 1 => 6405 | 8 => 2049 | 12 => 8194 | _ => 0
  | 13 => match r.val with
    | 3 => 16928 | 4 => 8193 | _ => 0
  | 14 => match r.val with
    | 0 => 4676 | 5 => 1153 | 10 => 8325 | _ => 0
  | _ => 0

def octadWordSlice5 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 0 => 12865 | 1 => 10 | 2 => 4133 | 4 => 208 | 8 => 26697 | 11 => 139557 | 12 => 99330 | 13 => 140292 | _ => 0
  | 1 => match r.val with
    | 0 => 785 | 2 => 74274 | 4 => 1028 | 7 => 133125 | 8 => 580 | _ => 0
  | 2 => match r.val with
    | 0 => 1152 | 1 => 147712 | 4 => 33032 | 6 => 98448 | 9 => 49288 | _ => 0
  | 3 => match r.val with
    | 2 => 4681 | _ => 0
  | 4 => match r.val with
    | 0 => 6 | 1 => 832 | 2 => 2181 | 5 => 4112 | 8 => 4608 | _ => 0
  | 5 => match r.val with
    | 10 => 1025 | _ => 0
  | 6 => match r.val with
    | 4 => 49409 | 8 => 9361 | _ => 0
  | 7 => match r.val with
    | 1 => 8208 | _ => 0
  | 8 => match r.val with
    | 2 => 802 | 5 => 4388 | 8 => 3089 | 10 => 2085 | _ => 0
  | 9 => match r.val with
    | 0 => 65825 | 1 => 149505 | _ => 0
  | 10 => match r.val with
    | 0 => 99396 | 3 => 49169 | _ => 0
  | 11 => match r.val with
    | 12 => 209 | _ => 0
  | 12 => match r.val with
    | 0 => 35081 | 6 => 2052 | _ => 0
  | 13 => match r.val with
    | 0 => 6432 | _ => 0
  | _ => 0

def octadWordSlice6 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 0 => 98577 | 2 => 4162 | 4 => 133 | 5 => 16402 | 8 => 66697 | 9 => 3205 | 10 => 3137 | 13 => 97 | _ => 0
  | 1 => match r.val with
    | 0 => 6216 | 1 => 18692 | 2 => 51337 | 6 => 1097 | _ => 0
  | 2 => match r.val with
    | 0 => 49666 | 1 => 12292 | 2 => 3072 | 4 => 834 | 8 => 66706 | _ => 0
  | 3 => match r.val with
    | 4 => 18469 | 11 => 400 | _ => 0
  | 4 => match r.val with
    | 0 => 49669 | 1 => 17554 | 4 => 37380 | 7 => 49157 | 8 => 106501 | _ => 0
  | 5 => match r.val with
    | 2 => 73761 | 8 => 132 | _ => 0
  | 6 => match r.val with
    | 1 => 33929 | 12 => 1088 | _ => 0
  | 8 => match r.val with
    | 0 => 2340 | 3 => 24849 | 10 => 2080 | 12 => 26689 | _ => 0
  | 9 => match r.val with
    | 0 => 24722 | 5 => 2064 | 8 => 2116 | _ => 0
  | 10 => match r.val with
    | 1 => 385 | 6 => 3329 | _ => 0
  | 12 => match r.val with
    | 0 => 68 | 2 => 6417 | _ => 0
  | 15 => match r.val with
    | 0 => 13349 | _ => 0
  | _ => 0

def octadWordSlice7 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 1 => 24713 | 2 => 25608 | 3 => 8450 | 4 => 6665 | 14 => 6180 | _ => 0
  | 1 => match r.val with
    | 1 => 18468 | 8 => 513 | _ => 0
  | 2 => match r.val with
    | 8 => 25120 | _ => 0
  | 3 => match r.val with
    | 0 => 3104 | _ => 0
  | 4 => match r.val with
    | 0 => 1608 | _ => 0
  | 5 => match r.val with
    | 4 => 13312 | _ => 0
  | 6 => match r.val with
    | 2 => 197 | _ => 0
  | 8 => match r.val with
    | 0 => 3081 | 4 => 8337 | _ => 0
  | 10 => match r.val with
    | 0 => 16964 | _ => 0
  | 12 => match r.val with
    | 9 => 33938 | _ => 0
  | _ => 0

def octadWordSlice8 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 0 => 66562 | 1 => 4105 | 2 => 4096 | 3 => 18 | 4 => 51465 | 6 => 13314 | 9 => 33936 | 10 => 16645 | 11 => 293 | 12 => 2336 | 13 => 149506 | 14 => 16644 | _ => 0
  | 1 => match r.val with
    | 0 => 8485 | 1 => 3136 | 2 => 3201 | 4 => 8452 | 5 => 25617 | 6 => 66066 | 8 => 73857 | 9 => 193 | _ => 0
  | 2 => match r.val with
    | 0 => 26 | 1 => 51489 | 2 => 1601 | 4 => 70148 | 6 => 8722 | 7 => 1033 | 8 => 548 | 11 => 3332 | _ => 0
  | 3 => match r.val with
    | 0 => 4168 | 2 => 24578 | 4 => 6181 | 8 => 8465 | 13 => 6436 | _ => 0
  | 4 => match r.val with
    | 0 => 6176 | 1 => 6212 | 2 => 1554 | 3 => 18440 | 4 => 25733 | 7 => 4673 | 8 => 36897 | 14 => 12546 | _ => 0
  | 5 => match r.val with
    | 1 => 74770 | 4 => 2308 | 8 => 393 | 11 => 4 | 12 => 49668 | _ => 0
  | 6 => match r.val with
    | 2 => 13344 | 5 => 2112 | 8 => 24721 | 10 => 6160 | _ => 0
  | 7 => match r.val with
    | 0 => 18465 | 1 => 12357 | _ => 0
  | 8 => match r.val with
    | 0 => 98450 | 3 => 25745 | 4 => 9285 | 5 => 3073 | 8 => 36933 | 9 => 769 | 10 => 768 | 12 => 26696 | _ => 0
  | 9 => match r.val with
    | 0 => 3333 | 1 => 106532 | 3 => 50244 | 6 => 197700 | 12 => 9224 | _ => 0
  | 10 => match r.val with
    | 0 => 130 | 1 => 98322 | 2 => 389 | 5 => 2053 | 8 => 48 | _ => 0
  | 11 => match r.val with
    | 10 => 51456 | _ => 0
  | 12 => match r.val with
    | 0 => 8329 | 1 => 2180 | 4 => 8769 | 6 => 578 | 9 => 32901 | _ => 0
  | 13 => match r.val with
    | 2 => 74884 | _ => 0
  | 14 => match r.val with
    | 0 => 26625 | 12 => 100 | _ => 0
  | 15 => match r.val with
    | 0 => 66696 | _ => 0
  | _ => 0

def octadWordSlice9 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 0 => 144 | 1 => 65665 | 2 => 4130 | 4 => 12808 | 5 => 4384 | 7 => 51488 | 8 => 8225 | 10 => 18464 | 13 => 16898 | _ => 0
  | 1 => match r.val with
    | 1 => 9345 | 2 => 2057 | 8 => 49170 | 14 => 12866 | _ => 0
  | 2 => match r.val with
    | 0 => 33040 | 1 => 4129 | 8 => 2321 | 12 => 8338 | _ => 0
  | 3 => match r.val with
    | 3 => 6210 | 4 => 12306 | _ => 0
  | 4 => match r.val with
    | 0 => 33861 | 4 => 3140 | 8 => 6161 | 9 => 132128 | _ => 0
  | 5 => match r.val with
    | 0 => 546 | 2 => 129 | _ => 0
  | 6 => match r.val with
    | 1 => 17552 | 2 => 33 | 4 => 98449 | _ => 0
  | 8 => match r.val with
    | 0 => 1057 | 2 => 32801 | 3 => 388 | 4 => 18706 | _ => 0
  | 9 => match r.val with
    | 0 => 12418 | 8 => 4097 | _ => 0
  | 10 => match r.val with
    | 6 => 8464 | 9 => 13316 | _ => 0
  | 11 => match r.val with
    | 0 => 272 | _ => 0
  | 12 => match r.val with
    | 0 => 2338 | 10 => 9221 | _ => 0
  | 13 => match r.val with
    | 5 => 16905 | _ => 0
  | _ => 0

def octadWordSlice10 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 0 => 16420 | 1 => 16513 | 2 => 5 | 3 => 585 | 4 => 201 | 5 => 12873 | 8 => 104 | 12 => 16672 | _ => 0
  | 1 => match r.val with
    | 0 => 73760 | 7 => 198672 | 8 => 49665 | 10 => 70146 | _ => 0
  | 2 => match r.val with
    | 1 => 2177 | 4 => 37137 | 8 => 520 | 9 => 514 | 14 => 205824 | _ => 0
  | 3 => match r.val with
    | 1 => 290 | 2 => 8226 | _ => 0
  | 4 => match r.val with
    | 0 => 576 | 1 => 17536 | 2 => 73856 | 8 => 16516 | 13 => 49224 | _ => 0
  | 5 => match r.val with
    | 2 => 24644 | 4 => 516 | _ => 0
  | 6 => match r.val with
    | 0 => 529 | 4 => 4098 | _ => 0
  | 8 => match r.val with
    | 0 => 3 | 2 => 416 | 5 => 17445 | 6 => 24613 | 10 => 2056 | _ => 0
  | 9 => match r.val with
    | 0 => 2304 | 9 => 9362 | _ => 0
  | 10 => match r.val with
    | 0 => 1664 | _ => 0
  | 11 => match r.val with
    | 4 => 8197 | _ => 0
  | 12 => match r.val with
    | 8 => 133385 | _ => 0
  | 13 => match r.val with
    | 0 => 74885 | _ => 0
  | 14 => match r.val with
    | 3 => 4104 | _ => 0
  | _ => 0

def octadWordSlice11 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 2 => 17 | 4 => 401 | 8 => 37384 | 11 => 2194 | _ => 0
  | 1 => match r.val with
    | 0 => 17541 | 1 => 6144 | 4 => 16677 | _ => 0
  | 2 => match r.val with
    | 0 => 35108 | 2 => 74760 | _ => 0
  | 4 => match r.val with
    | 1 => 49698 | 6 => 53378 | _ => 0
  | 7 => match r.val with
    | 8 => 1669 | _ => 0
  | 8 => match r.val with
    | 1 => 51216 | 12 => 1026 | _ => 0
  | 10 => match r.val with
    | 0 => 3216 | _ => 0
  | 12 => match r.val with
    | 0 => 6162 | _ => 0
  | _ => 0

def octadWordSlice12 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 0 => 133124 | 1 => 8192 | 5 => 2081 | 6 => 299012 | 8 => 1061 | 9 => 6402 | 10 => 8201 | 12 => 33797 | _ => 0
  | 1 => match r.val with
    | 0 => 102978 | 2 => 13345 | 3 => 17444 | 5 => 6664 | 10 => 773 | _ => 0
  | 2 => match r.val with
    | 0 => 12352 | 1 => 3108 | 3 => 9346 | 4 => 33345 | 12 => 786 | _ => 0
  | 3 => match r.val with
    | 8 => 1545 | _ => 0
  | 4 => match r.val with
    | 0 => 24833 | 2 => 6146 | 4 => 4617 | 5 => 1536 | 8 => 417 | _ => 0
  | 5 => match r.val with
    | 0 => 33353 | _ => 0
  | 6 => match r.val with
    | 0 => 16658 | 9 => 147721 | _ => 0
  | 7 => match r.val with
    | 6 => 200 | _ => 0
  | 8 => match r.val with
    | 0 => 106785 | 2 => 8777 | 8 => 18690 | 15 => 25732 | _ => 0
  | 9 => match r.val with
    | 0 => 66080 | 4 => 4642 | _ => 0
  | 10 => match r.val with
    | 2 => 6280 | 4 => 264256 | _ => 0
  | 11 => match r.val with
    | 1 => 66 | _ => 0
  | 12 => match r.val with
    | 1 => 776 | 2 => 37412 | _ => 0
  | 13 => match r.val with
    | 8 => 544 | _ => 0
  | _ => 0

def octadWordSlice13 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 0 => 6401 | 1 => 1170 | 2 => 402 | 6 => 18449 | _ => 0
  | 1 => match r.val with
    | 4 => 1040 | 9 => 16452 | _ => 0
  | 2 => match r.val with
    | 0 => 12361 | 10 => 1032 | _ => 0
  | 3 => match r.val with
    | 0 => 1058 | _ => 0
  | 4 => match r.val with
    | 3 => 3077 | 12 => 18724 | _ => 0
  | 5 => match r.val with
    | 0 => 3328 | _ => 0
  | 8 => match r.val with
    | 1 => 34 | 4 => 6281 | 8 => 2193 | _ => 0
  | 14 => match r.val with
    | 0 => 12324 | _ => 0
  | _ => 0

def octadWordSlice14 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 0 => 16384 | 3 => 197701 | 4 => 12804 | 6 => 4225 | 9 => 34888 | _ => 0
  | 1 => match r.val with
    | 0 => 24704 | 12 => 3090 | _ => 0
  | 2 => match r.val with
    | 2 => 9234 | _ => 0
  | 3 => match r.val with
    | 0 => 4101 | _ => 0
  | 4 => match r.val with
    | 10 => 9284 | _ => 0
  | 5 => match r.val with
    | 1 => 12560 | _ => 0
  | 6 => match r.val with
    | 0 => 1552 | _ => 0
  | 8 => match r.val with
    | 0 => 4241 | 1 => 804 | _ => 0
  | 10 => match r.val with
    | 8 => 6656 | _ => 0
  | 12 => match r.val with
    | 4 => 1573 | _ => 0
  | _ => 0

def octadWordSlice15 (b r : Fin 16) : Nat :=
  match b.val with
  | 0 => match r.val with
    | 0 => 24645 | 8 => 49408 | _ => 0
  | 2 => match r.val with
    | 5 => 18568 | _ => 0
  | 4 => match r.val with
    | 0 => 8482 | _ => 0
  | 9 => match r.val with
    | 2 => 16969 | _ => 0
  | _ => 0

def octadWordFn (a b r : Fin 16) : Nat :=
  match a.val with
  | 0 => octadWordSlice0 b r
  | 1 => octadWordSlice1 b r
  | 2 => octadWordSlice2 b r
  | 3 => octadWordSlice3 b r
  | 4 => octadWordSlice4 b r
  | 5 => octadWordSlice5 b r
  | 6 => octadWordSlice6 b r
  | 7 => octadWordSlice7 b r
  | 8 => octadWordSlice8 b r
  | 9 => octadWordSlice9 b r
  | 10 => octadWordSlice10 b r
  | 11 => octadWordSlice11 b r
  | 12 => octadWordSlice12 b r
  | 13 => octadWordSlice13 b r
  | 14 => octadWordSlice14 b r
  | 15 => octadWordSlice15 b r
  | _ => 0

private theorem octadWords_slice_0 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (0 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice0 b r) (encodeGolay (0 + 16 * b.val + r.val)) = 8559 := by
  decide

private theorem octadWords_slice_1 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (256 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice1 b r) (encodeGolay (256 + 16 * b.val + r.val)) = 8559 := by
  decide

private theorem octadWords_slice_2 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (512 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice2 b r) (encodeGolay (512 + 16 * b.val + r.val)) = 8559 := by
  decide

private theorem octadWords_slice_3 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (768 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice3 b r) (encodeGolay (768 + 16 * b.val + r.val)) = 8559 := by
  decide

private theorem octadWords_slice_4 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (1024 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice4 b r) (encodeGolay (1024 + 16 * b.val + r.val)) = 8559 := by
  decide

private theorem octadWords_slice_5 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (1280 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice5 b r) (encodeGolay (1280 + 16 * b.val + r.val)) = 8559 := by
  decide

private theorem octadWords_slice_6 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (1536 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice6 b r) (encodeGolay (1536 + 16 * b.val + r.val)) = 8559 := by
  decide

private theorem octadWords_slice_7 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (1792 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice7 b r) (encodeGolay (1792 + 16 * b.val + r.val)) = 8559 := by
  decide

private theorem octadWords_slice_8 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (2048 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice8 b r) (encodeGolay (2048 + 16 * b.val + r.val)) = 8559 := by
  decide

private theorem octadWords_slice_9 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (2304 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice9 b r) (encodeGolay (2304 + 16 * b.val + r.val)) = 8559 := by
  decide

private theorem octadWords_slice_10 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (2560 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice10 b r) (encodeGolay (2560 + 16 * b.val + r.val)) = 8559 := by
  decide

private theorem octadWords_slice_11 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (2816 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice11 b r) (encodeGolay (2816 + 16 * b.val + r.val)) = 8559 := by
  decide

private theorem octadWords_slice_12 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (3072 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice12 b r) (encodeGolay (3072 + 16 * b.val + r.val)) = 8559 := by
  decide

private theorem octadWords_slice_13 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (3328 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice13 b r) (encodeGolay (3328 + 16 * b.val + r.val)) = 8559 := by
  decide

private theorem octadWords_slice_14 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (3584 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice14 b r) (encodeGolay (3584 + 16 * b.val + r.val)) = 8559 := by
  decide

private theorem octadWords_slice_15 :
    ∀ b : Fin 16, ∀ r : Fin 16,
      popcount24 (encodeGolay (3840 + 16 * b.val + r.val)) = 8 →
      applyWordBits (octadWordSlice15 b r) (encodeGolay (3840 + 16 * b.val + r.val)) = 8559 := by
  decide

theorem octadWords_all (a b r : Fin 16) :
    popcount24 (encodeGolay (256 * a.val + 16 * b.val + r.val)) = 8 →
    applyWordBits (octadWordFn a b r) (encodeGolay (256 * a.val + 16 * b.val + r.val)) = 8559 :=
  match a with
  | ⟨0, _⟩ => octadWords_slice_0 b r
  | ⟨1, _⟩ => octadWords_slice_1 b r
  | ⟨2, _⟩ => octadWords_slice_2 b r
  | ⟨3, _⟩ => octadWords_slice_3 b r
  | ⟨4, _⟩ => octadWords_slice_4 b r
  | ⟨5, _⟩ => octadWords_slice_5 b r
  | ⟨6, _⟩ => octadWords_slice_6 b r
  | ⟨7, _⟩ => octadWords_slice_7 b r
  | ⟨8, _⟩ => octadWords_slice_8 b r
  | ⟨9, _⟩ => octadWords_slice_9 b r
  | ⟨10, _⟩ => octadWords_slice_10 b r
  | ⟨11, _⟩ => octadWords_slice_11 b r
  | ⟨12, _⟩ => octadWords_slice_12 b r
  | ⟨13, _⟩ => octadWords_slice_13 b r
  | ⟨14, _⟩ => octadWords_slice_14 b r
  | ⟨15, _⟩ => octadWords_slice_15 b r
  | ⟨_ + 16, h⟩ => absurd h (by omega)

theorem exists_coordWord (k : Fin 24) : ∃ w : Nat, applyWordBits w (1 <<< k.val) = 1 :=
  ⟨coordWordFn k, coordWords_all k⟩

theorem exists_pairWord (p : Fin 24 × Fin 24) (hp : p.1.val < p.2.val) :
    ∃ w : Nat, applyWordBits w ((1 <<< p.1.val) ||| (1 <<< p.2.val)) = 3 :=
  ⟨pairWordFn p.1 p.2, pairWords_all p.1 p.2 hp⟩

theorem exists_octadWord {c : Nat} (hcG : InGolay c) (hc8 : popcount24 c = 8) :
    ∃ w : Nat, applyWordBits w c = 8559 := by
  let x := c % 4096
  have hx : x < 4096 := Nat.mod_lt c (by decide)
  let a : Fin 16 := ⟨x / 256, by omega⟩
  let b : Fin 16 := ⟨(x / 16) % 16, by omega⟩
  let r : Fin 16 := ⟨x % 16, by omega⟩
  have hrecon : 256 * a.val + 16 * b.val + r.val = x := by dsimp [a, b, r]; omega
  have henc : encodeGolay (256 * a.val + 16 * b.val + r.val) = c := by
    rw [hrecon]; exact hcG.2
  have h := octadWords_all a b r (by rw [henc]; exact hc8)
  rw [henc] at h
  exact ⟨octadWordFn a b r, h⟩

/-! ## Section 6: Three-Step `Co_0` Transitivity (`Shape C -> Shape B -> Shape A -> u0Vec`) -/

private theorem bit_single_testBit (k i : Fin 24) :
    (1 <<< k.val).testBit i.val = decide (i = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hik : i = k
  · subst hik; simp
  · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
    by_cases hle : k.val ≤ i.val
    · have hpos : 1 ≤ i.val - k.val := by omega
      have h1 : (1 : Nat).testBit (i.val - k.val) = false :=
        testBit_eq_false_of_lt_pow (k := 1) (by decide : 1 < 2 ^ 1) hpos
      simp [hik, hle, h1]
    · simp [hik, hle]

/-- Step 1: Every Shape A vector maps to `u0Vec` under `Co_0`. -/
theorem co0_shapeA_to_u0 (p : Fin 24 × Fin 24) (hp : p.1.val < p.2.val) (si sj : Bool) :
    ∃ g : LeechAuto, g.apply (shapeAVec p.1 p.2 si sj) = u0Vec := by
  rcases exists_pairWord p hp with ⟨w, hw⟩
  let g1 := applyWordAuto w
  let v1 := g1.apply (shapeAVec p.1 p.2 si sj)
  have hne21 : p.2 ≠ p.1 := fun h => Nat.ne_of_lt hp (congrArg Fin.val h).symm
  have hv1_supp : ∀ i : Fin 24,
      (v1 i = 4 ∨ v1 i = -4) ∧ (i.val = 0 ∨ i.val = 1) ∨
      (v1 i = 0 ∧ i.val ≠ 0 ∧ i.val ≠ 1) := by
    intro i
    have htb : (applyWordBits w ((1 <<< p.1.val) ||| (1 <<< p.2.val))).testBit i.val =
        ((1 <<< p.1.val) ||| (1 <<< p.2.val)).testBit (applyWordPermInv w i).val :=
      applyWordBits_testBit w _ i
    rw [hw, Nat.testBit_or, bit_single_testBit, bit_single_testBit] at htb
    have hv1i : v1 i = shapeAVec p.1 p.2 si sj (applyWordPermInv w i) :=
      applyWordAuto_apply w _ i
    rw [hv1i]; unfold shapeAVec
    have h3 : (3 : Nat).testBit i.val = decide (i.val = 0 ∨ i.val = 1) := by
      have hall : ∀ r : Fin 24, (3 : Nat).testBit r.val = decide (r.val = 0 ∨ r.val = 1) := by decide
      exact hall i
    rw [h3] at htb
    by_cases h01 : i.val = 0 ∨ i.val = 1
    · left
      rw [decide_eq_true h01] at htb
      have hhit : applyWordPermInv w i = p.1 ∨ applyWordPermInv w i = p.2 := by
        have h' := htb.symm
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
        exact h'
      refine ⟨?_, h01⟩
      rcases hhit with h1 | h2
      · rw [h1]; simp only [ite_true]; cases si <;> simp
      · rw [h2]; simp only [hne21, ite_false, ite_true]; cases sj <;> simp
    · right
      rw [decide_eq_false h01] at htb
      have hmiss : applyWordPermInv w i ≠ p.1 ∧ applyWordPermInv w i ≠ p.2 := by
        have h' := htb.symm
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h'
        exact h'
      refine ⟨?_, fun h => h01 (Or.inl h), fun h => h01 (Or.inr h)⟩
      simp only [hmiss.1, hmiss.2, ite_false]
  let c0 := if v1 ⟨0, by decide⟩ = -4 then golayRow 0 else 0
  let c1 := if v1 ⟨1, by decide⟩ = -4 then golayRow 1 else 0
  let cflip := c0 ^^^ c1
  have hc0G : InGolay c0 := by
    dsimp [c0]
    split
    · exact inGolay_golayRow 0 (by decide)
    · exact inGolay_zero
  have hc1G : InGolay c1 := by
    dsimp [c1]
    split
    · exact inGolay_golayRow 1 (by decide)
    · exact inGolay_zero
  have hcfG : InGolay cflip := inGolay_xor hc0G hc1G
  refine ⟨(signAuto cflip hcfG).comp g1, ?_⟩
  funext i
  change signVec cflip v1 i = u0Vec i
  unfold signVec u0Vec shapeAVec
  rcases hv1_supp i with ⟨hpm, h01⟩ | ⟨hz, hne0, hne1⟩
  · rcases h01 with hi0 | hi1
    · have hieq : i = ⟨0, by decide⟩ := Fin.ext hi0
      subst hieq
      simp only [ite_true]
      have htb0 : cflip.testBit 0 = decide (v1 ⟨0, by decide⟩ = -4) := by
        dsimp [cflip, c0, c1]; rw [Nat.testBit_xor]
        have hg0 : (golayRow 0).testBit 0 = true := by decide
        have hg1 : (golayRow 1).testBit 0 = false := by decide
        split <;> split <;> simp_all
      rw [htb0]
      rcases hpm with h4 | hm4
      · rw [h4]; decide
      · rw [hm4]; decide
    · have hieq : i = ⟨1, by decide⟩ := Fin.ext hi1
      subst hieq
      have hne : (⟨1, by decide⟩ : Fin 24) ≠ ⟨0, by decide⟩ := by decide
      simp only [hne, ite_false, ite_true]
      have htb1 : cflip.testBit 1 = decide (v1 ⟨1, by decide⟩ = -4) := by
        dsimp [cflip, c0, c1]; rw [Nat.testBit_xor]
        have hg0 : (golayRow 0).testBit 1 = false := by decide
        have hg1 : (golayRow 1).testBit 1 = true := by decide
        split <;> split <;> simp_all
      rw [htb1]
      rcases hpm with h4 | hm4
      · rw [h4]; decide
      · rw [hm4]; decide
  · have hne0' : i ≠ ⟨0, by decide⟩ := fun h => hne0 (congrArg Fin.val h)
    have hne1' : i ≠ ⟨1, by decide⟩ := fun h => hne1 (congrArg Fin.val h)
    simp only [hne0', hne1', ite_false, hz, Int.neg_zero, ite_self]

/-- Target Shape B vector on `O0 = {0,1,2,3,5,6,8,13}` with `-2` at `{0, 13}` and `+2` elsewhere. -/
def vTargetB (i : Fin 24) : Int :=
  if i.val = 0 ∨ i.val = 13 then -2
  else if (8559 : Nat).testBit i.val then 2
  else 0

theorem vTargetB_inLeech : InLeech vTargetB := by decide

theorem zeta_vTargetB :
    zetaAuto.apply vTargetB = shapeAVec ⟨0, by decide⟩ ⟨13, by decide⟩ false true := by
  funext i; revert i; decide

/-- Sign-flip Golay codeword turning any `O0`-supported Shape B vector into `vTargetB`. -/
def flipMaskO0 (w : Fin 24 → Int) : Nat :=
  (if w ⟨0, by decide⟩ = 2  then golayRow 0 else 0) ^^^
  (if w ⟨1, by decide⟩ = -2 then golayRow 1 else 0) ^^^
  (if w ⟨2, by decide⟩ = -2 then golayRow 2 else 0) ^^^
  (if w ⟨3, by decide⟩ = -2 then golayRow 3 else 0) ^^^
  (if w ⟨5, by decide⟩ = -2 then golayRow 5 else 0) ^^^
  (if w ⟨6, by decide⟩ = -2 then golayRow 6 else 0) ^^^
  (if w ⟨8, by decide⟩ = -2 then golayRow 8 else 0)

theorem flipMaskO0_inGolay (w : Fin 24 → Int) : InGolay (flipMaskO0 w) := by
  unfold flipMaskO0
  have hrow : ∀ (k : Nat) (hk : k < 12) (P : Prop) [Decidable P],
      InGolay (if P then golayRow k else 0) := by
    intro k hk P _
    split
    · exact inGolay_golayRow k hk
    · exact inGolay_zero
  exact inGolay_xor
    (inGolay_xor
      (inGolay_xor
        (inGolay_xor
          (inGolay_xor
            (inGolay_xor (hrow 0 (by decide) _) (hrow 1 (by decide) _))
            (hrow 2 (by decide) _))
          (hrow 3 (by decide) _))
        (hrow 5 (by decide) _))
      (hrow 6 (by decide) _))
    (hrow 8 (by decide) _)

/-- Step 2: Any Shape B vector (`InLeech`, supported on a `G_24` octad `c` with `±2` entries)
    maps to `u0Vec` under `Co_0`. -/
theorem co0_octadB_to_u0 {c : Nat} (hcG : InGolay c) (hc8 : popcount24 c = 8)
    {v : Fin 24 → Int} (hvL : InLeech v)
    (hv_supp : ∀ i : Fin 24,
      if c.testBit i.val then (v i = 2 ∨ v i = -2) else v i = 0) :
    ∃ g : LeechAuto, g.apply v = u0Vec := by
  rcases exists_octadWord hcG hc8 with ⟨w, hw⟩
  let g1 := applyWordAuto w
  let v1 := g1.apply v
  have hv1L : InLeech v1 := g1.preserves_inLeech v hvL
  have hv1_supp : ∀ i : Fin 24,
      if (8559 : Nat).testBit i.val then (v1 i = 2 ∨ v1 i = -2) else v1 i = 0 := by
    intro i
    have htb : (applyWordBits w c).testBit i.val = c.testBit (applyWordPermInv w i).val :=
      applyWordBits_testBit w c i
    rw [hw] at htb
    have hv1i : v1 i = v (applyWordPermInv w i) := applyWordAuto_apply w v i
    rw [hv1i, htb]
    exact hv_supp (applyWordPermInv w i)
  let cf := flipMaskO0 v1
  have hcfG : InGolay cf := flipMaskO0_inGolay v1
  let v2 := (signAuto cf hcfG).apply v1
  have hv2L : InLeech v2 := (signAuto cf hcfG).preserves_inLeech v1 hv1L
  have hbit_low : ∀ (r : Fin 24), r.val < 12 →
      cf.testBit r.val =
        if r.val = 0 then decide (v1 ⟨0, by decide⟩ = 2)
        else if r.val = 1 then decide (v1 ⟨1, by decide⟩ = -2)
        else if r.val = 2 then decide (v1 ⟨2, by decide⟩ = -2)
        else if r.val = 3 then decide (v1 ⟨3, by decide⟩ = -2)
        else if r.val = 5 then decide (v1 ⟨5, by decide⟩ = -2)
        else if r.val = 6 then decide (v1 ⟨6, by decide⟩ = -2)
        else if r.val = 8 then decide (v1 ⟨8, by decide⟩ = -2)
        else false := by
    intro r hr
    dsimp [cf]; unfold flipMaskO0
    simp only [Nat.testBit_xor]
    have hterm : ∀ (k : Nat) (hk : k < 12) (P : Prop) [Decidable P],
        (if P then golayRow k else 0).testBit r.val = if r.val = k then decide P else false := by
      intro k hk P _
      by_cases hrk : r.val = k
      · subst hrk
        have hd : (golayRow r.val).testBit r.val = true := golayRow_diag_true ⟨r.val, hr⟩
        by_cases hp : P <;> simp [hp, hd]
      · have hoff : (golayRow k).testBit r.val = false :=
          golayRow_offdiag_false ⟨k, hk⟩ ⟨r.val, hr⟩ (by dsimp; omega)
        by_cases hp : P <;> simp [hp, hrk, hoff]
    rw [hterm 0 (by decide), hterm 1 (by decide), hterm 2 (by decide),
        hterm 3 (by decide), hterm 5 (by decide), hterm 6 (by decide), hterm 8 (by decide)]
    have hcases : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
        r.val = 5 ∨ r.val = 6 ∨ r.val = 8 ∨
        (r.val ≠ 0 ∧ r.val ≠ 1 ∧ r.val ≠ 2 ∧ r.val ≠ 3 ∧ r.val ≠ 5 ∧ r.val ≠ 6 ∧ r.val ≠ 8) := by
      generalize r.val = n
      match n with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
      | 2 => exact Or.inr (Or.inr (Or.inl rfl))
      | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | 8 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
      | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))))
      | k + 9 =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩))))))
    rcases hcases with h | h | h | h | h | h | h | ⟨h0, h1, h2, h3, h5, h6, h8⟩
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h0, h1, h2, h3, h5, h6, h8]
  have hv2_ne13 : ∀ i : Fin 24, i.val ≠ 13 → v2 i = vTargetB i := by
    intro i hi13
    change signVec cf v1 i = vTargetB i
    unfold signVec vTargetB
    have hsi := hv1_supp i
    by_cases hmem : (8559 : Nat).testBit i.val = true
    · simp only [hmem, ite_true] at hsi ⊢
      have hvals : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
          i.val = 5 ∨ i.val = 6 ∨ i.val = 8 := by
        have hall : ∀ r : Fin 24, (8559 : Nat).testBit r.val = true →
            r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨
            r.val = 5 ∨ r.val = 6 ∨ r.val = 8 ∨ r.val = 13 := by decide
        rcases hall i hmem with h | h | h | h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        · exact absurd h hi13
      rcases hvals with h | h | h | h | h | h | h
      · have hieq : i = ⟨0, by decide⟩ := Fin.ext h
        subst hieq; rw [hbit_low ⟨0, by decide⟩ (by decide)]
        rcases hsi with h2 | hm2
        · rw [h2]; simp
        · rw [hm2]; simp
      · have hieq : i = ⟨1, by decide⟩ := Fin.ext h
        subst hieq; rw [hbit_low ⟨1, by decide⟩ (by decide)]
        rcases hsi with h2 | hm2
        · rw [h2]; simp
        · rw [hm2]; simp
      · have hieq : i = ⟨2, by decide⟩ := Fin.ext h
        subst hieq; rw [hbit_low ⟨2, by decide⟩ (by decide)]
        rcases hsi with h2 | hm2
        · rw [h2]; simp
        · rw [hm2]; simp
      · have hieq : i = ⟨3, by decide⟩ := Fin.ext h
        subst hieq; rw [hbit_low ⟨3, by decide⟩ (by decide)]
        rcases hsi with h2 | hm2
        · rw [h2]; simp
        · rw [hm2]; simp
      · have hieq : i = ⟨5, by decide⟩ := Fin.ext h
        subst hieq; rw [hbit_low ⟨5, by decide⟩ (by decide)]
        rcases hsi with h2 | hm2
        · rw [h2]; simp
        · rw [hm2]; simp
      · have hieq : i = ⟨6, by decide⟩ := Fin.ext h
        subst hieq; rw [hbit_low ⟨6, by decide⟩ (by decide)]
        rcases hsi with h2 | hm2
        · rw [h2]; simp
        · rw [hm2]; simp
      · have hieq : i = ⟨8, by decide⟩ := Fin.ext h
        subst hieq; rw [hbit_low ⟨8, by decide⟩ (by decide)]
        rcases hsi with h2 | hm2
        · rw [h2]; simp
        · rw [hm2]; simp
    · simp [hmem] at hsi
      have hne0 : i.val ≠ 0 := by intro h0; rw [h0] at hmem; exact hmem (by decide)
      simp [hmem, hne0, hi13, hsi]
  have hv2_eq : v2 = vTargetB := by
    funext i
    by_cases hi13 : i.val = 13
    · have hieq : i = ⟨13, by decide⟩ := Fin.ext hi13
      subst hieq
      have hdiff_sum : sumFin v2 - sumFin vTargetB = v2 ⟨13, by decide⟩ - vTargetB ⟨13, by decide⟩ := by
        rw [← sumFin_sub]
        have hterm : ∀ j : Fin 24, v2 j - vTargetB j =
            if j = ⟨13, by decide⟩ then v2 ⟨13, by decide⟩ - vTargetB ⟨13, by decide⟩ else 0 := by
          intro j
          by_cases hj : j = ⟨13, by decide⟩
          · subst hj; simp
          · simp only [hj, ite_false]
            have hj13 : j.val ≠ 13 := fun h => hj (Fin.ext h)
            rw [hv2_ne13 j hj13]; omega
        rw [sumFin_congr hterm, sumFin_ite_eq_right ⟨13, by decide⟩]
      have hv2_0 : v2 ⟨0, by decide⟩ = -2 := by rw [hv2_ne13 ⟨0, by decide⟩ (by decide)]; decide
      have hv2_sum : (sumFin v2 - 4 * (v2 ⟨0, by decide⟩ % 2)) % 8 = 0 := hv2L.2.1
      rw [hv2_0] at hv2_sum
      have hT_sum : sumFin vTargetB = 8 := by decide
      have hT13 : vTargetB ⟨13, by decide⟩ = -2 := by decide
      have hv1_13 : v1 ⟨13, by decide⟩ = 2 ∨ v1 ⟨13, by decide⟩ = -2 := by
        have h := hv1_supp ⟨13, by decide⟩
        have ht : (8559 : Nat).testBit 13 = true := by decide
        simpa [ht] using h
      have hv2_13 : v2 ⟨13, by decide⟩ = 2 ∨ v2 ⟨13, by decide⟩ = -2 := by
        change signVec cf v1 ⟨13, by decide⟩ = 2 ∨ signVec cf v1 ⟨13, by decide⟩ = -2
        unfold signVec
        dsimp only
        cases cf.testBit 13 <;> rcases hv1_13 with h | h <;> rw [h] <;> decide
      rcases hv2_13 with h | h <;> omega
    · exact hv2_ne13 i hi13
  rcases co0_shapeA_to_u0 (⟨0, by decide⟩, ⟨13, by decide⟩) (by decide) false true with ⟨gA, hgA⟩
  refine ⟨gA.comp (zetaAuto.comp ((signAuto cf hcfG).comp g1)), ?_⟩
  change gA.apply (zetaAuto.apply v2) = u0Vec
  rw [hv2_eq, zeta_vTargetB, hgA]

theorem co0_shapeB_to_u0 {c : Nat} (hcG : InGolay c) (hc8 : popcount24 c = 8) (s : Nat) :
    ∃ g : LeechAuto, g.apply (shapeBVec c s) = u0Vec := by
  apply co0_octadB_to_u0 hcG hc8 (shapeBVec_inLeech hcG hc8 s)
  intro i; unfold shapeBVec
  cases h : c.testBit i.val
  · simp
  · simp only [ite_true]; split <;> split <;> simp

/-- Explicit Shape B image of `genC0` under `zetaAuto ∘ signAuto (golayRow 0)`. -/
def vCtoB : Fin 24 → Int :=
  zetaAuto.apply ((signAuto (golayRow 0) (inGolay_golayRow 0 (by decide))).apply genC0)

theorem vCtoB_inLeech : InLeech vCtoB :=
  zetaAuto.preserves_inLeech _
    ((signAuto (golayRow 0) (inGolay_golayRow 0 (by decide))).preserves_inLeech _ (by decide))

theorem octad_CtoB_inGolay : InGolay 926222 := by decide
theorem octad_CtoB_wt : popcount24 926222 = 8 := by decide

theorem vCtoB_supp : ∀ i : Fin 24,
    if (926222 : Nat).testBit i.val then (vCtoB i = 2 ∨ vCtoB i = -2) else vCtoB i = 0 := by
  decide

/-- Step 3: Every Shape C vector maps to `u0Vec` under `Co_0`. -/
theorem co0_shapeC_to_u0 (k : Fin 24) {c : Nat} (hcG : InGolay c) :
    ∃ g : LeechAuto, g.apply (shapeCVec k c) = u0Vec := by
  have hflip : (signAuto c hcG).apply (shapeCVec k c) = shapeCVec k 0 := by
    funext i
    change signVec c (shapeCVec k c) i = shapeCVec k 0 i
    unfold signVec shapeCVec
    simp only [Nat.zero_testBit, Bool.false_eq_true, ite_false]
    by_cases hik : i = k
    · subst hik; simp only [ite_true]; cases c.testBit i.val <;> decide
    · simp only [hik, ite_false]; cases c.testBit i.val <;> decide
  rcases exists_coordWord k with ⟨w, hw⟩
  have hshift : (applyWordAuto w).apply (shapeCVec k 0) = genC0 := by
    funext i
    rw [applyWordAuto_apply]
    have htb : (applyWordBits w (1 <<< k.val)).testBit i.val =
        (1 <<< k.val).testBit (applyWordPermInv w i).val := applyWordBits_testBit w _ i
    rw [hw, bit_single_testBit] at htb
    have h1 : (1 : Nat).testBit i.val = decide (i.val = 0) := by
      have hall : ∀ r : Fin 24, (1 : Nat).testBit r.val = decide (r.val = 0) := by decide
      exact hall i
    rw [h1] at htb
    unfold shapeCVec genC0
    simp only [Nat.zero_testBit, Bool.false_eq_true, ite_false]
    by_cases hi0 : i.val = 0
    · rw [decide_eq_true hi0] at htb
      have hhit : applyWordPermInv w i = k := of_decide_eq_true htb.symm
      simp [hi0, hhit]
    · rw [decide_eq_false hi0] at htb
      have hmiss : applyWordPermInv w i ≠ k := of_decide_eq_false htb.symm
      simp [hi0, hmiss]
  rcases co0_octadB_to_u0 octad_CtoB_inGolay octad_CtoB_wt vCtoB_inLeech vCtoB_supp with ⟨gB, hgB⟩
  refine ⟨gB.comp (zetaAuto.comp ((signAuto (golayRow 0) (inGolay_golayRow 0 (by decide))).comp
    ((applyWordAuto w).comp (signAuto c hcG)))), ?_⟩
  change gB.apply (zetaAuto.apply ((signAuto (golayRow 0) (inGolay_golayRow 0 (by decide))).apply
    ((applyWordAuto w).apply ((signAuto c hcG).apply (shapeCVec k c))))) = u0Vec
  rw [hflip, hshift]
  exact hgB

/-- **Main Transitivity Theorem:** Conway's group `Co_0` acts transitively on all 196,560
    minimal vectors of the Leech lattice shell `leechShell`. -/
theorem co0_transitive_on_leechShell (u : Fin 24 → Int) (hu : u ∈ leechShell) :
    ∃ g : LeechAuto, g.apply u = u0Vec := by
  unfold leechShell at hu
  simp only [List.mem_append] at hu
  rcases hu with (hA | hB) | hC
  · unfold shapeAList at hA
    simp only [List.mem_flatMap, List.mem_map] at hA
    rcases hA with ⟨p, hp, s, _, rfl⟩
    exact co0_shapeA_to_u0 p ((mem_pairs24_iff p).1 hp) s.1 s.2
  · unfold shapeBList at hB
    simp only [List.mem_flatMap, List.mem_map] at hB
    rcases hB with ⟨c, hc, s, _, rfl⟩
    rcases (mem_octadList_iff c).1 hc with ⟨hcG, hc8⟩
    exact co0_shapeB_to_u0 hcG hc8 s
  · unfold shapeCList at hC
    simp only [List.mem_flatMap, List.mem_map] at hC
    rcases hC with ⟨k, _, c, hc, rfl⟩
    exact co0_shapeC_to_u0 k ((mem_golayList_iff c).1 hc)

/-! ## Section 7: Unconditional Sidelnikov Pairwise Moments (`k = 1..5`) & Sharpness (`k = 6`) -/

theorem leechShell_moment_eq_u0 (u : Fin 24 → Int) (hu : u ∈ leechShell) (k : Nat) :
    sumList leechShell (fun v => (dotI u v) ^ (2 * k)) =
      sumList leechShell (fun v => (dotI u0Vec v) ^ (2 * k)) := by
  rcases co0_transitive_on_leechShell u hu with ⟨g, hg⟩
  have huL := (mem_leechShell_iff u).1 hu |>.1
  have h1 : sumList leechShell (fun v => (dotI u v) ^ (2 * k)) =
      sumList leechShell (fun v => (dotI u0Vec (g.apply v)) ^ (2 * k)) := by
    apply sumList_congr
    intro v hv
    have hvL := (mem_leechShell_iff v).1 hv |>.1
    rw [← g.preserves_dot u v huL hvL, hg]
  rw [h1]
  exact leechAuto_sumList_eq g (fun v => (dotI u0Vec v) ^ (2 * k))

private theorem sumList_const_int {α : Type} (l : List α) (c : Int) :
    sumList l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumList]
  | cons a xs ih =>
    simp only [sumList, List.length_cons, ih]
    rw [Int.natCast_add, Int.add_mul, Int.ofNat_one, Int.one_mul, Int.add_comm]

theorem leechShell_pairwise_sum_eq (k : Nat) :
    sumList leechShell (fun u => sumList leechShell (fun v => (dotI u v) ^ (2 * k))) =
      (leechShell.length : Int) * sumList leechShell (fun v => (dotI u0Vec v) ^ (2 * k)) := by
  have h := sumList_congr (l := leechShell)
    (f := fun u => sumList leechShell (fun v => (dotI u v) ^ (2 * k)))
    (g := fun _ => sumList leechShell (fun v => (dotI u0Vec v) ^ (2 * k)))
    (fun u hu => leechShell_moment_eq_u0 u hu k)
  rw [h, sumList_const_int]

theorem leechShell_pair1 :
    pochhammerEven 24 1 *
      sumList leechShell (fun u => sumList leechShell (fun v => (dotI u v) ^ 2)) =
    doubleFact 1 * ((leechShell.length : Int) * (leechShell.length : Int)) * (32 : Int) ^ 2 := by
  have h := leechShell_pairwise_sum_eq 1
  rw [show 2 * 1 = 2 from rfl] at h
  rw [h, leechShell_length, u0_moment2]; decide

theorem leechShell_pair2 :
    pochhammerEven 24 2 *
      sumList leechShell (fun u => sumList leechShell (fun v => (dotI u v) ^ 4)) =
    doubleFact 2 * ((leechShell.length : Int) * (leechShell.length : Int)) * (32 : Int) ^ 4 := by
  have h := leechShell_pairwise_sum_eq 2
  rw [show 2 * 2 = 4 from rfl] at h
  rw [h, leechShell_length, u0_moment4]; decide

theorem leechShell_pair3 :
    pochhammerEven 24 3 *
      sumList leechShell (fun u => sumList leechShell (fun v => (dotI u v) ^ 6)) =
    doubleFact 3 * ((leechShell.length : Int) * (leechShell.length : Int)) * (32 : Int) ^ 6 := by
  have h := leechShell_pairwise_sum_eq 3
  rw [show 2 * 3 = 6 from rfl] at h
  rw [h, leechShell_length, u0_moment6]; decide

theorem leechShell_pair4 :
    pochhammerEven 24 4 *
      sumList leechShell (fun u => sumList leechShell (fun v => (dotI u v) ^ 8)) =
    doubleFact 4 * ((leechShell.length : Int) * (leechShell.length : Int)) * (32 : Int) ^ 8 := by
  have h := leechShell_pairwise_sum_eq 4
  rw [show 2 * 4 = 8 from rfl] at h
  rw [h, leechShell_length, u0_moment8]; decide

theorem leechShell_pair5 :
    pochhammerEven 24 5 *
      sumList leechShell (fun u => sumList leechShell (fun v => (dotI u v) ^ 10)) =
    doubleFact 5 * ((leechShell.length : Int) * (leechShell.length : Int)) * (32 : Int) ^ 10 := by
  have h := leechShell_pairwise_sum_eq 5
  rw [show 2 * 5 = 10 from rfl] at h
  rw [h, leechShell_length, u0_moment10]; decide

/-- Sharpness: the `k = 6` (degree-12) Sidelnikov pairwise moment equation FAILS on `leechShell`. -/
theorem leechShell_pair6_ne :
    pochhammerEven 24 6 *
      sumList leechShell (fun u => sumList leechShell (fun v => (dotI u v) ^ 12)) ≠
    doubleFact 6 * ((leechShell.length : Int) * (leechShell.length : Int)) * (32 : Int) ^ 12 := by
  have h := leechShell_pairwise_sum_eq 6
  rw [show 2 * 6 = 12 from rfl] at h
  rw [h, leechShell_length, u0_even_moment_formula 6 (by decide)]
  decide

end LeechUnconditionalPiDefect
