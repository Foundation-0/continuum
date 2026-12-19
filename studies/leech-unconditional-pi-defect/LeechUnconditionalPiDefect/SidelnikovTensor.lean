/-
SPDX-License-Identifier: Apache-2.0
LeechUnconditionalPiDefect/SidelnikovTensor.lean

General pure-Init Sidelnikov-Venkov spherical 2k-design tensor theorem for
arbitrary dimension d and degree 2k, antipodal odd-moment vanishing, and the
exact even-power degree-8 SOS certificate
  G(a, B) = 560 a^4 - 232 a^3 B + 27 a^2 B^2 - a B^3
on S^23 over Int, RatQ, and CReal.

Axioms used: propext and Quot.sound only (zero Classical.choice, zero sorryAx,
zero Lean.ofReduceBool / Lean.ofReduceNat / Lean.trustCompiler).
-/

import TrigCReal.RatQ
import TrigCReal.ConstructiveReal
import TrigCReal.ChebyshevNiven

namespace LeechUnconditionalPiDefect

open TrigCReal

/-! ### Part 1: Finite sums over `Fin n` and `List` in `Int` -/

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f i.castSucc) + f (Fin.last n)

def sumList {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a :: as, f => f a + sumList as f

def dotI {d : Nat} (u v : Fin d → Int) : Int :=
  sumFin (fun i => u i * v i)

def normSqI {d : Nat} (v : Fin d → Int) : Int :=
  dotI v v

theorem sumFin_zero {n : Nat} : sumFin (n := n) (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin
    rw [ih, Int.add_zero]

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFin_const {n : Nat} (c : Int) :
    sumFin (n := n) (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    unfold sumFin
    rw [ih]
    have hnat : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hnat, Int.add_mul, Int.one_mul]

theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin
    dsimp only
    rw [ih]
    omega

theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumFin
    dsimp only
    rw [ih]
    omega

theorem sumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFin (fun i => c * f i) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    unfold sumFin
    rw [ih, Int.mul_add]

theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFin (fun i => f i * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    unfold sumFin
    rw [ih, Int.add_mul]

theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) =
    sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    change 0 = sumFin (fun _ : Fin n => 0)
    exact sumFin_zero.symm
  | succ m ih =>
    change sumFin (fun i : Fin m => sumFin (fun j : Fin n => f i.castSucc j)) +
        sumFin (fun j : Fin n => f (Fin.last m) j) =
      sumFin (fun j : Fin n =>
        sumFin (fun i : Fin m => f i.castSucc j) + f (Fin.last m) j)
    rw [ih, ← sumFin_add]

theorem sumFin_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    unfold sumFin
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem sumFin_eq_zero_of_nonneg {n : Nat} {f : Fin n → Int}
    (hnn : ∀ i, 0 ≤ f i) (hsum : sumFin f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact nomatch i
  | succ n ih =>
    unfold sumFin at hsum
    have h1 : 0 ≤ sumFin (fun i : Fin n => f i.castSucc) :=
      sumFin_nonneg (fun i => hnn i.castSucc)
    have h2 : 0 ≤ f (Fin.last n) := hnn (Fin.last n)
    have hlast : f (Fin.last n) = 0 := by omega
    have hrest : sumFin (fun i : Fin n => f i.castSucc) = 0 := by omega
    have ih' := ih (fun i => hnn i.castSucc) hrest
    intro i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast
    · intro j; exact ih' j

theorem sumFin_ite_eq {n : Nat} (a : Fin n) (f : Fin n → Int) :
    sumFin (fun y => if a = y then f y else 0) = f a := by
  induction n with
  | zero => exact nomatch a
  | succ n ih =>
    unfold sumFin
    refine Fin.lastCases ?_ ?_ a
    · have hzero : sumFin (fun i : Fin n => if Fin.last n = i.castSucc then f i.castSucc else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero
        · intro i
          have hne : Fin.last n ≠ i.castSucc := by
            intro h
            have hval := congrArg Fin.val h
            simp only [Fin.val_last, Fin.val_castSucc] at hval
            omega
          simp [hne]
      rw [hzero, Int.zero_add]
      simp
    · intro j
      have hne : j.castSucc ≠ Fin.last n := by
        intro h
        have hval := congrArg Fin.val h
        simp only [Fin.val_last, Fin.val_castSucc] at hval
        omega
      have h1 : (if j.castSucc = Fin.last n then f (Fin.last n) else 0) = 0 := by simp [hne]
      dsimp only
      rw [h1, Int.add_zero]
      have hcongr : sumFin (fun i : Fin n => if j.castSucc = i.castSucc then f i.castSucc else 0) =
          sumFin (fun i : Fin n => if j = i then f i.castSucc else 0) := by
        apply sumFin_congr
        intro i
        by_cases hji : j = i
        · subst hji; simp
        · have hne' : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_inj.mp h)
          simp [hji, hne']
      rw [hcongr, ih j (fun i => f i.castSucc)]

theorem sumFin_ite_eq_right {n : Nat} (y : Fin n) (f : Fin n → Int) :
    sumFin (fun a => if a = y then f a else 0) = f y := by
  rw [sumFin_congr (g := fun a => if y = a then f a else 0)]
  · exact sumFin_ite_eq y f
  · intro a
    by_cases h : a = y
    · subst h; simp
    · have h' : y ≠ a := fun heq => h heq.symm
      simp [h, h']

theorem sumList_congr {α : Type} {l : List α} {f g : α → Int} (h : ∀ a ∈ l, f a = g a) :
    sumList l f = sumList l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold sumList
    rw [h x (List.Mem.head _), ih (fun a ha => h a (List.Mem.tail _ ha))]

theorem sumList_const {α : Type} (l : List α) (c : Int) :
    sumList l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumList]
  | cons _ xs ih =>
    unfold sumList
    rw [ih, List.length_cons]
    have hnat : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [hnat, Int.add_mul, Int.one_mul, Int.add_comm]

theorem sumList_add {α : Type} (l : List α) (f g : α → Int) :
    sumList l (fun a => f a + g a) = sumList l f + sumList l g := by
  induction l with
  | nil => rfl
  | cons _ xs ih => unfold sumList; dsimp only; rw [ih]; omega

theorem sumList_mul_left {α : Type} (c : Int) (l : List α) (f : α → Int) :
    sumList l (fun a => c * f a) = c * sumList l f := by
  induction l with
  | nil => simp [sumList]
  | cons _ xs ih => unfold sumList; rw [ih, Int.mul_add]

theorem sumList_mul_right {α : Type} (l : List α) (f : α → Int) (c : Int) :
    sumList l (fun a => f a * c) = sumList l f * c := by
  induction l with
  | nil => simp [sumList]
  | cons _ xs ih => unfold sumList; rw [ih, Int.add_mul]

theorem sumList_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumList (l1 ++ l2) f = sumList l1 f + sumList l2 f := by
  induction l1 with
  | nil => simp [sumList]
  | cons _ xs ih => simp only [List.cons_append, sumList, ih]; omega

theorem sumList_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumList (l.map g) f = sumList l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp only [List.map_cons, sumList, ih]

theorem sumList_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → Int) :
    sumList (l.flatMap g) f = sumList l (fun a => sumList (g a) f) := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, sumList_append, sumList, ih]

theorem sumList_comm {α β : Type} (l1 : List α) (l2 : List β) (f : α → β → Int) :
    sumList l1 (fun a => sumList l2 (fun b => f a b)) =
    sumList l2 (fun b => sumList l1 (fun a => f a b)) := by
  induction l1 with
  | nil =>
    change 0 = sumList l2 (fun _ => 0)
    rw [sumList_const, Int.mul_zero]
  | cons a xs ih =>
    change sumList l2 (fun b => f a b) + sumList xs (fun a' => sumList l2 (fun b => f a' b)) =
      sumList l2 (fun b => f a b + sumList xs (fun a' => f a' b))
    rw [ih, ← sumList_add]

theorem sumList_sumFin_comm {α : Type} {n : Nat} (l : List α) (f : α → Fin n → Int) :
    sumList l (fun a => sumFin (fun i => f a i)) =
    sumFin (fun i => sumList l (fun a => f a i)) := by
  induction l with
  | nil =>
    change 0 = sumFin (fun _ : Fin n => 0)
    exact sumFin_zero.symm
  | cons a xs ih =>
    change sumFin (fun i => f a i) + sumList xs (fun a' => sumFin (fun i => f a' i)) =
      sumFin (fun i => f a i + sumList xs (fun a' => f a' i))
    rw [ih, ← sumFin_add]

theorem sumList_nonpos {α : Type} {l : List α} {f : α → Int} (h : ∀ a ∈ l, f a ≤ 0) :
    sumList l f ≤ 0 := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a xs ih =>
    unfold sumList
    have h1 := h a (List.Mem.head _)
    have h2 := ih (fun b hb => h b (List.Mem.tail _ hb))
    omega

/-! ### Part 2: Tuple sums, `sumSplit`, and permutation-invariant `pairSumK` -/

def sumListTuples (d : Nat) : Nat → (List (Fin d) → Int) → Int
  | 0, f => f []
  | n + 1, f => sumFin (fun a : Fin d => sumListTuples d n (fun l => f (a :: l)))

theorem sumListTuples_congr {d n : Nat} {f g : List (Fin d) → Int}
    (h : ∀ l, l.length = n → f l = g l) :
    sumListTuples d n f = sumListTuples d n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    unfold sumListTuples
    apply sumFin_congr
    intro a
    exact ih (fun l hl => h (a :: l) (by simp [hl]))

theorem sumListTuples_zero {d n : Nat} : sumListTuples d n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumListTuples
    rw [sumFin_congr (fun _ => ih), sumFin_zero]

theorem sumListTuples_add {d n : Nat} (f g : List (Fin d) → Int) :
    sumListTuples d n (fun l => f l + g l) =
    sumListTuples d n f + sumListTuples d n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    unfold sumListTuples
    rw [sumFin_congr (fun a => ih (fun l => f (a :: l)) (fun l => g (a :: l))), sumFin_add]

theorem sumListTuples_sub {d n : Nat} (f g : List (Fin d) → Int) :
    sumListTuples d n (fun l => f l - g l) =
    sumListTuples d n f - sumListTuples d n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    unfold sumListTuples
    rw [sumFin_congr (fun a => ih (fun l => f (a :: l)) (fun l => g (a :: l))), sumFin_sub]

theorem sumListTuples_mul_left {d n : Nat} (c : Int) (f : List (Fin d) → Int) :
    sumListTuples d n (fun l => c * f l) = c * sumListTuples d n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    unfold sumListTuples
    rw [sumFin_congr (fun a => ih (fun l => f (a :: l))), sumFin_mul_left]

theorem sumListTuples_mul_right {d n : Nat} (f : List (Fin d) → Int) (c : Int) :
    sumListTuples d n (fun l => f l * c) = sumListTuples d n f * c := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    unfold sumListTuples
    rw [sumFin_congr (fun a => ih (fun l => f (a :: l))), sumFin_mul_right]

theorem sumListTuples_sumFin_comm {d n m : Nat} (f : Fin m → List (Fin d) → Int) :
    sumListTuples d n (fun l => sumFin (fun i => f i l)) =
    sumFin (fun i => sumListTuples d n (fun l => f i l)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    unfold sumListTuples
    rw [sumFin_congr (fun a => ih (fun i l => f i (a :: l))), sumFin_comm]

theorem sumListTuples_sumList_comm {α : Type} {d n : Nat} (xs : List α)
    (f : α → List (Fin d) → Int) :
    sumListTuples d n (fun l => sumList xs (fun a => f a l)) =
    sumList xs (fun a => sumListTuples d n (fun l => f a l)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    unfold sumListTuples
    rw [sumFin_congr (fun c => ih (fun a l => f a (c :: l))), ← sumList_sumFin_comm]

theorem sumListTuples_nonneg {d n : Nat} {f : List (Fin d) → Int}
    (h : ∀ l, l.length = n → 0 ≤ f l) :
    0 ≤ sumListTuples d n f := by
  induction n generalizing f with
  | zero => exact h [] rfl
  | succ n ih =>
    unfold sumListTuples
    exact sumFin_nonneg (fun a => ih (fun l hl => h (a :: l) (by rw [List.length_cons, hl])))

theorem sumListTuples_eq_zero_of_nonneg {d n : Nat} {f : List (Fin d) → Int}
    (hnn : ∀ l, l.length = n → 0 ≤ f l) (hsum : sumListTuples d n f = 0) :
    ∀ l, l.length = n → f l = 0 := by
  induction n generalizing f with
  | zero =>
    intro l hl
    cases l with
    | nil => exact hsum
    | cons _ _ => cases hl
  | succ n ih =>
    unfold sumListTuples at hsum
    have ha0 := sumFin_eq_zero_of_nonneg
      (fun a => sumListTuples_nonneg (fun l hl => hnn (a :: l) (by rw [List.length_cons, hl]))) hsum
    intro l hl
    cases l with
    | nil => cases hl
    | cons a ls =>
      exact ih (fun r hr => hnn (a :: r) (by rw [List.length_cons, hr])) (ha0 a) ls (Nat.succ.inj hl)

def prodMap {d : Nat} (l : List (Fin d)) (x : Fin d → Int) : Int :=
  match l with
  | [] => 1
  | a :: ls => x a * prodMap ls x

theorem prodMap_append {d : Nat} (l1 l2 : List (Fin d)) (x : Fin d → Int) :
    prodMap (l1 ++ l2) x = prodMap l1 x * prodMap l2 x := by
  induction l1 with
  | nil => simp [prodMap]
  | cons a ls ih =>
    simp only [List.cons_append, prodMap, ih, Int.mul_assoc]

theorem sumListTuples_prodMap_mul {d m : Nat} (u v : Fin d → Int) :
    sumListTuples d m (fun l => prodMap l u * prodMap l v) = (dotI u v) ^ m := by
  induction m with
  | zero => simp [sumListTuples, prodMap]
  | succ m ih =>
    unfold sumListTuples
    have hstep : ∀ a : Fin d,
        sumListTuples d m (fun l => prodMap (a :: l) u * prodMap (a :: l) v) =
        (u a * v a) * (dotI u v) ^ m := by
      intro a
      rw [sumListTuples_congr (g := fun l => (u a * v a) * (prodMap l u * prodMap l v))]
      · rw [sumListTuples_mul_left, ih]
      · intro l _
        simp only [prodMap]
        calc (u a * prodMap l u) * (v a * prodMap l v)
            = u a * (prodMap l u * (v a * prodMap l v)) := Int.mul_assoc _ _ _
          _ = u a * (v a * (prodMap l u * prodMap l v)) := by rw [Int.mul_left_comm (prodMap l u)]
          _ = (u a * v a) * (prodMap l u * prodMap l v) := (Int.mul_assoc _ _ _).symm
    rw [sumFin_congr hstep, sumFin_mul_right]
    change dotI u v * (dotI u v) ^ m = (dotI u v) ^ (m + 1)
    rw [Int.pow_succ, Int.mul_comm]

/-- Sum over all splits `l = pre ++ y :: post`. -/
def sumSplit {α : Type} : List α → (List α → α → List α → Int) → Int
  | [], _ => 0
  | y :: post, f => f [] y post + sumSplit post (fun pre z rest => f (y :: pre) z rest)

theorem sumSplit_congr {α : Type} {l : List α} {f g : List α → α → List α → Int}
    (h : ∀ pre y post, pre ++ y :: post = l → f pre y post = g pre y post) :
    sumSplit l f = sumSplit l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons y post ih =>
    unfold sumSplit
    rw [h [] y post rfl]
    congr 1
    exact ih (fun pre z rest heq => h (y :: pre) z rest (by simp [heq]))

theorem sumSplit_add {α : Type} (l : List α) (f g : List α → α → List α → Int) :
    sumSplit l (fun pre y post => f pre y post + g pre y post) =
    sumSplit l f + sumSplit l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons y post ih =>
    unfold sumSplit
    dsimp only
    rw [ih (fun pre z rest => f (y :: pre) z rest) (fun pre z rest => g (y :: pre) z rest)]
    omega

theorem sumSplit_mul_left {α : Type} (c : Int) (l : List α) (f : List α → α → List α → Int) :
    sumSplit l (fun pre y post => c * f pre y post) = c * sumSplit l f := by
  induction l generalizing f with
  | nil => simp [sumSplit]
  | cons y post ih =>
    unfold sumSplit
    rw [ih, Int.mul_add]

theorem sumSplit_mul_right {α : Type} (l : List α) (f : List α → α → List α → Int) (c : Int) :
    sumSplit l (fun pre y post => f pre y post * c) = sumSplit l f * c := by
  induction l generalizing f with
  | nil => simp [sumSplit]
  | cons y post ih =>
    unfold sumSplit
    rw [ih, Int.add_mul]

theorem sumSplit_const {α : Type} (l : List α) (c : Int) :
    sumSplit l (fun _ _ _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [sumSplit]
  | cons _ post ih =>
    unfold sumSplit
    rw [ih, List.length_cons]
    have hnat : ((post.length + 1 : Nat) : Int) = (post.length : Int) + 1 := by omega
    rw [hnat, Int.add_mul, Int.one_mul, Int.add_comm]

theorem sumSplit_sumFin_comm {α : Type} {n : Nat} (l : List α)
    (f : Fin n → List α → α → List α → Int) :
    sumSplit l (fun pre y post => sumFin (fun i => f i pre y post)) =
    sumFin (fun i => sumSplit l (fun pre y post => f i pre y post)) := by
  induction l generalizing f with
  | nil =>
    unfold sumSplit
    rw [sumFin_congr (g := fun _ => 0) (fun _ => rfl), sumFin_zero]
  | cons y post ih =>
    unfold sumSplit
    rw [ih, ← sumFin_add]

theorem sumSplit_swap {α : Type} (l : List α) (f : α → α → List α → Int) :
    sumSplit l (fun p1 z q1 => sumSplit (p1 ++ q1) (fun p2 w q2 => f z w (p2 ++ q2))) =
    sumSplit l (fun p1 w q1 => sumSplit (p1 ++ q1) (fun p2 z q2 => f z w (p2 ++ q2))) := by
  induction l generalizing f with
  | nil => rfl
  | cons a ls ih =>
    unfold sumSplit
    simp only [List.nil_append, List.cons_append]
    have hl :
        sumSplit ls (fun pre z rest =>
          sumSplit (a :: (pre ++ rest)) (fun p2 w q2 => f z w (p2 ++ q2))) =
        sumSplit ls (fun pre z rest => f z a (pre ++ rest)) +
        sumSplit ls (fun pre z rest =>
          sumSplit (pre ++ rest) (fun p2 w q2 => f z w (a :: (p2 ++ q2)))) := by
      rw [← sumSplit_add]
      apply sumSplit_congr
      intro pre z rest _
      rfl
    have hr :
        sumSplit ls (fun pre w rest =>
          sumSplit (a :: (pre ++ rest)) (fun p2 z q2 => f z w (p2 ++ q2))) =
        sumSplit ls (fun pre w rest => f a w (pre ++ rest)) +
        sumSplit ls (fun pre w rest =>
          sumSplit (pre ++ rest) (fun p2 z q2 => f z w (a :: (p2 ++ q2)))) := by
      rw [← sumSplit_add]
      apply sumSplit_congr
      intro pre w rest _
      rfl
    rw [hl, hr, ih (fun z w r => f z w (a :: r))]
    omega

theorem sumSplit_perm_dep {α : Type} {l1 l2 : List α} (h : List.Perm l1 l2)
    (f : α → List α → Int)
    (hf : ∀ y r1 r2, List.Perm r1 r2 → f y r1 = f y r2) :
    sumSplit l1 (fun pre y post => f y (pre ++ post)) =
    sumSplit l2 (fun pre y post => f y (pre ++ post)) := by
  induction h generalizing f with
  | nil => rfl
  | cons z h' ih =>
    rename_i a b
    unfold sumSplit
    dsimp only [List.nil_append, List.cons_append]
    rw [hf z a b h']
    congr 1
    exact ih (fun y r => f y (z :: r)) (fun y r1 r2 hr => hf y _ _ (List.Perm.cons z hr))
  | swap x y l =>
    change f y (x :: l) + (f x (y :: l) + sumSplit l (fun pre z post => f z (y :: x :: (pre ++ post)))) =
      f x (y :: l) + (f y (x :: l) + sumSplit l (fun pre z post => f z (x :: y :: (pre ++ post))))
    have htail :
        sumSplit l (fun pre z post => f z (y :: x :: (pre ++ post))) =
        sumSplit l (fun pre z post => f z (x :: y :: (pre ++ post))) := by
      apply sumSplit_congr
      intro pre z post _
      exact hf z _ _ (List.Perm.swap x y (pre ++ post))
    rw [htail]
    omega
  | trans _ _ ih1 ih2 =>
    exact (ih1 f hf).trans (ih2 f hf)

/-- Number of perfect matchings of a list of length `2k` that pair only equal coordinates. -/
def pairSumK {d : Nat} : Nat → List (Fin d) → Int
  | 0, [] => 1
  | 0, _ :: _ => 0
  | _ + 1, [] => 0
  | k + 1, x :: l =>
      sumSplit l (fun pre y post => if x = y then pairSumK k (pre ++ post) else 0)

theorem pairSumK_perm {d : Nat} (k : Nat) {l1 l2 : List (Fin d)} (h : List.Perm l1 l2) :
    pairSumK k l1 = pairSumK k l2 := by
  induction k generalizing l1 l2 with
  | zero =>
    cases l1 with
    | nil =>
      cases l2 with
      | nil => rfl
      | cons _ _ => exact absurd h.length_eq (by intro heq; cases heq)
    | cons _ _ =>
      cases l2 with
      | nil => exact absurd h.length_eq (by intro heq; cases heq)
      | cons _ _ => rfl
  | succ k ihk =>
    induction h with
    | nil => rfl
    | cons x h' _ =>
      unfold pairSumK
      exact sumSplit_perm_dep h' (fun y r => if x = y then pairSumK k r else 0)
        (fun y r1 r2 hr => by by_cases hxy : x = y <;> simp [hxy, ihk hr])
    | swap x y l =>
      unfold pairSumK
      unfold sumSplit
      simp only [List.nil_append, List.cons_append]
      have hhead : (if y = x then pairSumK k l else 0) = (if x = y then pairSumK k l else 0) := by
        by_cases hxy : x = y
        · subst hxy; simp
        · have hyx : y ≠ x := fun h => hxy h.symm
          simp [hxy, hyx]
      rw [hhead]
      congr 1
      cases k with
      | zero =>
        have hz1 : sumSplit l (fun pre z post => if y = z then pairSumK 0 (x :: (pre ++ post)) else 0) = 0 := by
          rw [sumSplit_congr (g := fun _ _ _ => 0)]
          · rw [sumSplit_const, Int.mul_zero]
          · intro pre z post _; simp [pairSumK]
        have hz2 : sumSplit l (fun pre z post => if x = z then pairSumK 0 (y :: (pre ++ post)) else 0) = 0 := by
          rw [sumSplit_congr (g := fun _ _ _ => 0)]
          · rw [sumSplit_const, Int.mul_zero]
          · intro pre z post _; simp [pairSumK]
        rw [hz1, hz2]
      | succ k' =>
        have hl :
            sumSplit l (fun pre z post => if y = z then pairSumK (k' + 1) (x :: (pre ++ post)) else 0) =
            sumSplit l (fun p1 z q1 =>
              sumSplit (p1 ++ q1) (fun p2 w q2 =>
                if y = z ∧ x = w then pairSumK k' (p2 ++ q2) else 0)) := by
          apply sumSplit_congr
          intro p1 z q1 _
          by_cases hyz : y = z
          · simp only [hyz, ite_true]
            change sumSplit (p1 ++ q1) (fun pre w post => if x = w then pairSumK k' (pre ++ post) else 0) = _
            apply sumSplit_congr
            intro p2 w q2 _
            by_cases hxw : x = w
            · simp only [hxw, and_self, ite_true]
            · simp only [hxw, and_false, ite_false]
          · simp only [hyz, ite_false]
            rw [sumSplit_congr (g := fun _ _ _ => 0), sumSplit_const, Int.mul_zero]
            intro p2 w q2 _
            simp only [false_and, ite_false]
        have hr :
            sumSplit l (fun pre w post => if x = w then pairSumK (k' + 1) (y :: (pre ++ post)) else 0) =
            sumSplit l (fun p1 w q1 =>
              sumSplit (p1 ++ q1) (fun p2 z q2 =>
                if y = z ∧ x = w then pairSumK k' (p2 ++ q2) else 0)) := by
          apply sumSplit_congr
          intro p1 w q1 _
          by_cases hxw : x = w
          · simp only [hxw, ite_true]
            change sumSplit (p1 ++ q1) (fun pre z post => if y = z then pairSumK k' (pre ++ post) else 0) = _
            apply sumSplit_congr
            intro p2 z q2 _
            by_cases hyz : y = z
            · simp only [hyz, and_self, ite_true]
            · simp only [hyz, false_and, ite_false]
          · simp only [hxw, ite_false]
            rw [sumSplit_congr (g := fun _ _ _ => 0), sumSplit_const, Int.mul_zero]
            intro p2 z q2 _
            simp only [and_false, ite_false]
        rw [hl, hr]
        exact sumSplit_swap l (fun z w r => if y = z ∧ x = w then pairSumK k' r else 0)
    | trans _ _ ih1 ih2 =>
      exact ih1.trans ih2

theorem sumListTuples_sumSplit {d n : Nat} (g : Fin d → List (Fin d) → Int) :
    sumListTuples d (n + 1) (fun l => sumSplit l (fun pre y post => g y (pre ++ post))) =
    ((n + 1 : Nat) : Int) * sumFin (fun y : Fin d => sumListTuples d n (fun r => g y r)) := by
  induction n generalizing g with
  | zero =>
    unfold sumListTuples
    rw [sumFin_congr (g := fun y => g y [])]
    · simp
    · intro y
      simp [sumListTuples, sumSplit]
  | succ n ih =>
    unfold sumListTuples
    have hsplit : ∀ b : Fin d,
        sumListTuples d (n + 1) (fun l => sumSplit (b :: l) (fun pre y post => g y (pre ++ post))) =
        sumListTuples d (n + 1) (fun l => g b l) +
        sumListTuples d (n + 1) (fun l => sumSplit l (fun pre y post => g y (b :: (pre ++ post)))) := by
      intro b
      rw [← sumListTuples_add]
      apply sumListTuples_congr
      intro l _
      rfl
    rw [sumFin_congr hsplit, sumFin_add]
    have hsecond :
        sumFin (fun b : Fin d =>
          sumListTuples d (n + 1) (fun l => sumSplit l (fun pre y post => g y (b :: (pre ++ post))))) =
        ((n + 1 : Nat) : Int) *
          sumFin (fun y : Fin d => sumFin (fun b : Fin d => sumListTuples d n (fun r => g y (b :: r)))) := by
      rw [sumFin_congr (fun b => ih (fun y r => g y (b :: r))), sumFin_mul_left, sumFin_comm]
    rw [hsecond]
    have hfirst :
        sumFin (fun b : Fin d => sumListTuples d (n + 1) (fun l => g b l)) =
        sumFin (fun y : Fin d => sumFin (fun b : Fin d => sumListTuples d n (fun r => g y (b :: r)))) := by
      rfl
    rw [hfirst]
    have hnat : ((n + 2 : Nat) : Int) = 1 + ((n + 1 : Nat) : Int) := by omega
    rw [hnat, Int.add_mul, Int.one_mul]

/-! ### Part 3: Double factorials, even Pochhammer products, and Sidelnikov-Venkov SOS -/

def doubleFact : Nat → Int
  | 0 => 1
  | k + 1 => ((2 * k + 1 : Nat) : Int) * doubleFact k

def pochhammerEven (d : Nat) : Nat → Int
  | 0 => 1
  | k + 1 => ((d + 2 * k : Nat) : Int) * pochhammerEven d k

theorem pochhammerEven_pos {d : Nat} (hd : d > 0) (k : Nat) : 0 < pochhammerEven d k := by
  induction k with
  | zero => exact Int.zero_lt_one
  | succ k ih =>
    unfold pochhammerEven
    exact Int.mul_pos (by omega) ih

theorem sumListTuples_pairSumK_prodMap {d : Nat} (k : Nat) (x : Fin d → Int) :
    sumListTuples d (2 * k) (fun l => pairSumK k l * prodMap l x) =
    doubleFact k * (normSqI x) ^ k := by
  induction k with
  | zero =>
    simp [sumListTuples, pairSumK, prodMap, doubleFact]
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    unfold sumListTuples
    have hinner : ∀ a : Fin d,
        sumListTuples d (2 * k + 1) (fun l => pairSumK (k + 1) (a :: l) * prodMap (a :: l) x) =
        ((2 * k + 1 : Nat) : Int) * ((x a * x a) * (doubleFact k * (normSqI x) ^ k)) := by
      intro a
      rw [sumListTuples_congr (g := fun l =>
        sumSplit l (fun pre y post =>
          (if a = y then pairSumK k (pre ++ post) else 0) * (x a * (x y * prodMap (pre ++ post) x))))]
      · have hsimp := sumListTuples_sumSplit (d := d) (n := 2 * k)
          (fun y r => (if a = y then pairSumK k r else 0) * (x a * (x y * prodMap r x)))
        rw [hsimp]
        congr 1
        rw [sumFin_congr (g := fun y =>
          if a = y then (x a * x y) * sumListTuples d (2 * k) (fun r => pairSumK k r * prodMap r x) else 0)]
        · rw [sumFin_ite_eq, ih]
        · intro y
          by_cases hay : a = y
          · simp only [hay, ite_true]
            rw [sumListTuples_congr (g := fun r => (x y * x y) * (pairSumK k r * prodMap r x))]
            · rw [sumListTuples_mul_left]
            · intro r _
              calc pairSumK k r * (x y * (x y * prodMap r x))
                  = pairSumK k r * ((x y * x y) * prodMap r x) := by rw [Int.mul_assoc]
                _ = (x y * x y) * (pairSumK k r * prodMap r x) := by rw [Int.mul_left_comm]
          · simp only [hay, ite_false]
            rw [sumListTuples_congr (g := fun _ => 0)]
            · exact sumListTuples_zero
            · intro r _
              exact Int.zero_mul _
      · intro l _
        change sumSplit l (fun pre y post => if a = y then pairSumK k (pre ++ post) else 0) * (x a * prodMap l x) = _
        rw [← sumSplit_mul_right]
        apply sumSplit_congr
        intro pre y post heq
        rw [← heq, prodMap_append]
        change (if a = y then pairSumK k (pre ++ post) else 0) * (x a * (prodMap pre x * (x y * prodMap post x))) = _
        have hp : prodMap pre x * (x y * prodMap post x) = x y * (prodMap pre x * prodMap post x) :=
          Int.mul_left_comm _ _ _
        rw [hp, ← prodMap_append]
    rw [sumFin_congr hinner, sumFin_mul_left, sumFin_mul_right]
    change ((2 * k + 1 : Nat) : Int) * (normSqI x * (doubleFact k * (normSqI x) ^ k)) =
      (((2 * k + 1 : Nat) : Int) * doubleFact k) * (normSqI x) ^ (k + 1)
    rw [Int.pow_succ]
    calc ((2 * k + 1 : Nat) : Int) * (normSqI x * (doubleFact k * (normSqI x) ^ k))
        = ((2 * k + 1 : Nat) : Int) * (doubleFact k * ((normSqI x) ^ k * normSqI x)) := by
            rw [Int.mul_left_comm (normSqI x), Int.mul_comm (normSqI x)]
      _ = (((2 * k + 1 : Nat) : Int) * doubleFact k) * ((normSqI x) ^ k * normSqI x) :=
            (Int.mul_assoc _ _ _).symm

theorem sumFin_pairSumK_dup {d k : Nat} (r : List (Fin d)) (hr : r.length = 2 * k) :
    sumFin (fun a : Fin d => pairSumK (k + 1) (a :: a :: r)) =
    ((d + 2 * k : Nat) : Int) * pairSumK k r := by
  have hexp : ∀ a : Fin d,
      pairSumK (k + 1) (a :: a :: r) =
      pairSumK k r + sumSplit r (fun pre y post => if a = y then pairSumK k (a :: (pre ++ post)) else 0) := by
    intro a
    change (if a = a then pairSumK k r else 0) +
        sumSplit r (fun pre y post => if a = y then pairSumK k (a :: (pre ++ post)) else 0) = _
    simp only [ite_true]
  rw [sumFin_congr hexp, sumFin_add, sumFin_const, ← sumSplit_sumFin_comm]
  have hsplit :
      sumSplit r (fun pre y post =>
        sumFin (fun a : Fin d => if a = y then pairSumK k (a :: (pre ++ post)) else 0)) =
      ((2 * k : Nat) : Int) * pairSumK k r := by
    rw [sumSplit_congr (g := fun _ _ _ => pairSumK k r)]
    · rw [sumSplit_const, hr]
    · intro pre y post heq
      rw [sumFin_ite_eq_right y (fun a => pairSumK k (a :: (pre ++ post)))]
      have hperm : List.Perm (y :: (pre ++ post)) r := by
        rw [← heq]
        exact List.perm_middle.symm
      exact pairSumK_perm k hperm
  rw [hsplit]
  have hnat : ((d + 2 * k : Nat) : Int) = (d : Int) + ((2 * k : Nat) : Int) := by omega
  rw [hnat, Int.add_mul]

theorem sumListTuples_pairSumK_sq {d : Nat} (k : Nat) :
    sumListTuples d (2 * k) (fun l => pairSumK k l * pairSumK k l) =
    doubleFact k * pochhammerEven d k := by
  induction k with
  | zero =>
    simp [sumListTuples, pairSumK, doubleFact, pochhammerEven]
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    unfold sumListTuples
    have hstep : ∀ a : Fin d,
        sumListTuples d (2 * k + 1) (fun l => pairSumK (k + 1) (a :: l) * pairSumK (k + 1) (a :: l)) =
        ((2 * k + 1 : Nat) : Int) *
          sumListTuples d (2 * k) (fun r => pairSumK k r * pairSumK (k + 1) (a :: a :: r)) := by
      intro a
      rw [sumListTuples_congr (g := fun l =>
        sumSplit l (fun pre y post =>
          (if a = y then pairSumK k (pre ++ post) else 0) * pairSumK (k + 1) (a :: y :: (pre ++ post))))]
      · have hss := sumListTuples_sumSplit (d := d) (n := 2 * k)
          (fun y r => (if a = y then pairSumK k r else 0) * pairSumK (k + 1) (a :: y :: r))
        rw [hss]
        congr 1
        rw [sumFin_congr (g := fun y =>
          if a = y then sumListTuples d (2 * k) (fun r => pairSumK k r * pairSumK (k + 1) (a :: y :: r)) else 0)]
        · rw [sumFin_ite_eq]
        · intro y
          by_cases hay : a = y
          · simp only [hay, ite_true]
          · simp only [hay, ite_false]
            rw [sumListTuples_congr (g := fun _ => 0)]
            · exact sumListTuples_zero
            · intro r _
              exact Int.zero_mul _
      · intro l _
        calc pairSumK (k + 1) (a :: l) * pairSumK (k + 1) (a :: l)
            = sumSplit l (fun pre y post => if a = y then pairSumK k (pre ++ post) else 0) *
                pairSumK (k + 1) (a :: l) := rfl
          _ = sumSplit l (fun pre y post =>
                (if a = y then pairSumK k (pre ++ post) else 0) * pairSumK (k + 1) (a :: l)) :=
                (sumSplit_mul_right _ _ _).symm
          _ = sumSplit l (fun pre y post =>
                (if a = y then pairSumK k (pre ++ post) else 0) * pairSumK (k + 1) (a :: y :: (pre ++ post))) := by
                apply sumSplit_congr
                intro pre y post heq
                by_cases hay : a = y
                · simp only [hay, ite_true]
                  congr 1
                  have hperm : List.Perm (y :: l) (y :: y :: (pre ++ post)) := by
                    rw [← heq]
                    exact List.Perm.cons y List.perm_middle
                  exact pairSumK_perm (k + 1) hperm
                · simp only [hay, ite_false, Int.zero_mul]
    rw [sumFin_congr hstep, sumFin_mul_left, ← sumListTuples_sumFin_comm]
    rw [sumListTuples_congr (g := fun r =>
        pairSumK k r * (((d + 2 * k : Nat) : Int) * pairSumK k r))]
    · rw [sumListTuples_congr (g := fun r =>
          ((d + 2 * k : Nat) : Int) * (pairSumK k r * pairSumK k r))
          (fun r _ => by rw [Int.mul_left_comm])]
      rw [sumListTuples_mul_left, ih]
      change ((2 * k + 1 : Nat) : Int) * (((d + 2 * k : Nat) : Int) * (doubleFact k * pochhammerEven d k)) =
        (((2 * k + 1 : Nat) : Int) * doubleFact k) * (((d + 2 * k : Nat) : Int) * pochhammerEven d k)
      calc ((2 * k + 1 : Nat) : Int) * (((d + 2 * k : Nat) : Int) * (doubleFact k * pochhammerEven d k))
          = ((2 * k + 1 : Nat) : Int) * (doubleFact k * (((d + 2 * k : Nat) : Int) * pochhammerEven d k)) := by
              rw [Int.mul_left_comm ((d + 2 * k : Nat) : Int)]
        _ = (((2 * k + 1 : Nat) : Int) * doubleFact k) * (((d + 2 * k : Nat) : Int) * pochhammerEven d k) :=
              (Int.mul_assoc _ _ _).symm
    · intro r hr
      rw [sumFin_mul_left, sumFin_pairSumK_dup r hr]

/-- General Sidelnikov-Venkov tensor SOS identity for any finite set `X ⊂ S^{d-1}(sqrt R)`:
    the L^2 norm of the integer residual tensor `D(l)` equals a nonnegative multiple
    of the scalar Sidelnikov defect. -/
theorem sidelnikov_tensor_sos {d k : Nat} {R : Int} {X : List (Fin d → Int)}
    (hnorm : ∀ v ∈ X, normSqI v = R) :
    let P := pochhammerEven d k
    let N : Int := (X.length : Int)
    let D : List (Fin d) → Int := fun l => P * sumList X (fun v => prodMap l v) - N * R ^ k * pairSumK k l
    sumListTuples d (2 * k) (fun l => D l * D l) =
      P * (P * sumList X (fun u => sumList X (fun v => (dotI u v) ^ (2 * k))) -
           doubleFact k * (N * N) * R ^ (2 * k)) := by
  intro P N D
  have hexp : ∀ l, D l * D l =
      P * P * (sumList X (fun v => prodMap l v) * sumList X (fun v => prodMap l v)) -
      2 * (P * (N * R ^ k)) * (pairSumK k l * sumList X (fun v => prodMap l v)) +
      (N * R ^ k) * (N * R ^ k) * (pairSumK k l * pairSumK k l) := by
    intro l
    dsimp only [D]
    generalize sumList X (fun v => prodMap l v) = A
    generalize pairSumK k l = B
    generalize N * R ^ k = C
    have h1 : (P * A - C * B) * (P * A - C * B) =
        P * A * (P * A) - P * A * (C * B) - C * B * (P * A) + C * B * (C * B) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    have h2 : P * A * (P * A) = P * P * (A * A) := by
      calc P * A * (P * A) = P * (A * (P * A)) := Int.mul_assoc _ _ _
        _ = P * (P * (A * A)) := by rw [Int.mul_left_comm A P A]
        _ = P * P * (A * A) := (Int.mul_assoc _ _ _).symm
    have h3 : P * A * (C * B) = P * C * (B * A) := by
      calc P * A * (C * B) = P * (A * (C * B)) := Int.mul_assoc _ _ _
        _ = P * (C * (A * B)) := by rw [Int.mul_left_comm A C B]
        _ = P * C * (B * A) := by rw [← Int.mul_assoc, Int.mul_comm A B]
    have h4 : C * B * (P * A) = P * C * (B * A) := by
      rw [Int.mul_comm (C * B) (P * A), h3]
    have h5 : C * B * (C * B) = C * C * (B * B) := by
      calc C * B * (C * B) = C * (B * (C * B)) := Int.mul_assoc _ _ _
        _ = C * (C * (B * B)) := by rw [Int.mul_left_comm B C B]
        _ = C * C * (B * B) := (Int.mul_assoc _ _ _).symm
    rw [h1, h2, h3, h4, h5]
    have h2x : ∀ z : Int, 2 * z = z + z := fun z => by omega
    rw [h2x (P * C), Int.add_mul]
    omega
  rw [sumListTuples_congr (fun l _ => hexp l)]
  rw [sumListTuples_add, sumListTuples_sub]
  rw [sumListTuples_mul_left, sumListTuples_mul_left, sumListTuples_mul_left]
  -- Term 1: sum_l (sum_u prod u) * (sum_v prod v) = sum_u sum_v <u,v>^(2k)
  have ht1 :
      sumListTuples d (2 * k) (fun l => sumList X (fun v => prodMap l v) * sumList X (fun v => prodMap l v)) =
      sumList X (fun u => sumList X (fun v => (dotI u v) ^ (2 * k))) := by
    rw [sumListTuples_congr (g := fun l =>
        sumList X (fun u => sumList X (fun v => prodMap l u * prodMap l v)))]
    · rw [sumListTuples_sumList_comm]
      apply sumList_congr
      intro u _
      rw [sumListTuples_sumList_comm]
      apply sumList_congr
      intro v _
      exact sumListTuples_prodMap_mul u v
    · intro l _
      rw [← sumList_mul_right]
      apply sumList_congr
      intro u _
      rw [sumList_mul_left]
  -- Term 2: sum_l pairSumK k l * sum_v prod v = doubleFact k * N * R^k
  have ht2 :
      sumListTuples d (2 * k) (fun l => pairSumK k l * sumList X (fun v => prodMap l v)) =
      N * (doubleFact k * R ^ k) := by
    rw [sumListTuples_congr (g := fun l => sumList X (fun v => pairSumK k l * prodMap l v))
        (fun l _ => (sumList_mul_left _ _ _).symm)]
    rw [sumListTuples_sumList_comm]
    rw [sumList_congr (g := fun _ => doubleFact k * R ^ k)]
    · exact sumList_const X _
    · intro v hv
      rw [sumListTuples_pairSumK_prodMap k v, hnorm v hv]
  -- Term 3: sum_l (pairSumK k l)^2 = doubleFact k * P
  have ht3 :
      sumListTuples d (2 * k) (fun l => pairSumK k l * pairSumK k l) =
      doubleFact k * P := sumListTuples_pairSumK_sq k
  rw [ht1, ht2, ht3]
  have hR2k : R ^ k * R ^ k = R ^ (2 * k) := by
    rw [← Int.pow_add]
    congr 1
    omega
  have hmid :
      2 * (P * (N * R ^ k)) * (N * (doubleFact k * R ^ k)) =
      2 * (P * (doubleFact k * (N * N) * R ^ (2 * k))) := by
    calc 2 * (P * (N * R ^ k)) * (N * (doubleFact k * R ^ k))
        = 2 * (P * ((N * R ^ k) * (N * (doubleFact k * R ^ k)))) := by
            simp only [Int.mul_assoc]
      _ = 2 * (P * (doubleFact k * (N * N) * (R ^ k * R ^ k))) := by
            congr 2
            calc (N * R ^ k) * (N * (doubleFact k * R ^ k))
                = N * (R ^ k * (N * (doubleFact k * R ^ k))) := Int.mul_assoc _ _ _
              _ = N * (N * (R ^ k * (doubleFact k * R ^ k))) := by rw [Int.mul_left_comm (R ^ k) N]
              _ = (N * N) * (doubleFact k * (R ^ k * R ^ k)) := by
                    rw [← Int.mul_assoc, Int.mul_left_comm (R ^ k) (doubleFact k)]
              _ = doubleFact k * (N * N) * (R ^ k * R ^ k) := by
                    rw [Int.mul_left_comm (N * N) (doubleFact k), ← Int.mul_assoc (doubleFact k)]
      _ = 2 * (P * (doubleFact k * (N * N) * R ^ (2 * k))) := by rw [hR2k]
  have hlast :
      (N * R ^ k) * (N * R ^ k) * (doubleFact k * P) =
      P * (doubleFact k * (N * N) * R ^ (2 * k)) := by
    calc (N * R ^ k) * (N * R ^ k) * (doubleFact k * P)
        = (N * N * (R ^ k * R ^ k)) * (doubleFact k * P) := by
            congr 1
            calc (N * R ^ k) * (N * R ^ k)
                = N * (R ^ k * (N * R ^ k)) := Int.mul_assoc _ _ _
              _ = N * (N * (R ^ k * R ^ k)) := by rw [Int.mul_left_comm (R ^ k) N]
              _ = N * N * (R ^ k * R ^ k) := (Int.mul_assoc _ _ _).symm
      _ = (N * N * R ^ (2 * k)) * (doubleFact k * P) := by rw [hR2k]
      _ = P * (doubleFact k * (N * N) * R ^ (2 * k)) := by
            calc (N * N * R ^ (2 * k)) * (doubleFact k * P)
                = P * (doubleFact k * (N * N * R ^ (2 * k))) := by
                    rw [Int.mul_comm (doubleFact k) P, Int.mul_comm (N * N * R ^ (2 * k)), Int.mul_assoc]
              _ = P * (doubleFact k * (N * N) * R ^ (2 * k)) := by rw [Int.mul_assoc (doubleFact k)]
  rw [hmid, hlast, Int.mul_sub, Int.mul_assoc P P]
  omega

/-- Consequence of the Sidelnikov-Venkov SOS identity: a single scalar pairwise
    moment match forces exact tensor identity for EVERY index tuple `l` of length `2k`. -/
theorem sidelnikov_tensor_eq_of_pairwise {d k : Nat} {R : Int} {X : List (Fin d → Int)}
    (hnorm : ∀ v ∈ X, normSqI v = R)
    (hpair : pochhammerEven d k * sumList X (fun u => sumList X (fun v => (dotI u v) ^ (2 * k))) =
             doubleFact k * ((X.length : Int) * (X.length : Int)) * R ^ (2 * k)) :
    ∀ l : List (Fin d), l.length = 2 * k →
      pochhammerEven d k * sumList X (fun v => prodMap l v) =
      (X.length : Int) * R ^ k * pairSumK k l := by
  have hsos := sidelnikov_tensor_sos (d := d) (k := k) hnorm
  dsimp only at hsos
  rw [hpair, Int.sub_self, Int.mul_zero] at hsos
  have hsq_nn : ∀ z : Int, 0 ≤ z * z := fun z => by
    rcases Int.le_total 0 z with hz | hz
    · exact Int.mul_nonneg hz hz
    · have hnz : 0 ≤ -z := by omega
      have hsq : (-z) * (-z) = z * z := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [← hsq]
      exact Int.mul_nonneg hnz hnz
  have hsq0 := sumListTuples_eq_zero_of_nonneg
    (f := fun l =>
      (pochhammerEven d k * sumList X (fun v => prodMap l v) -
        (X.length : Int) * R ^ k * pairSumK k l) *
      (pochhammerEven d k * sumList X (fun v => prodMap l v) -
        (X.length : Int) * R ^ k * pairSumK k l))
    (fun l _ => hsq_nn _) hsos
  intro l hl
  have h0 := hsq0 l hl
  rcases Int.mul_eq_zero.mp h0 with h | h <;> omega

/-! ### Part 4: Polymorphic contraction onto `Int`, `RatQ`, and `CReal` -/

/-- Lightweight commutative-ring view avoiding typeclass diamonds in pure Init. -/
structure RingView (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  ofInt : Int → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  ofInt_zero : ofInt 0 = zero
  ofInt_one : ofInt 1 = one
  ofInt_add : ∀ m n, ofInt (m + n) = add (ofInt m) (ofInt n)
  ofInt_neg : ∀ m, ofInt (-m) = neg (ofInt m)
  ofInt_mul : ∀ m n, ofInt (m * n) = mul (ofInt m) (ofInt n)

namespace RingView

variable {α : Type} (rv : RingView α)

def sub (a b : α) : α := rv.add a (rv.neg b)

def pow (a : α) : Nat → α
  | 0 => rv.one
  | n + 1 => rv.mul (pow a n) a

theorem add_zero (a : α) : rv.add a rv.zero = a := by
  rw [rv.add_comm, rv.zero_add]

theorem mul_one (a : α) : rv.mul a rv.one = a := by
  rw [rv.mul_comm, rv.one_mul]

theorem mul_zero (a : α) : rv.mul a rv.zero = rv.zero := by
  rw [rv.mul_comm, rv.zero_mul]

theorem add_mul (a b c : α) :
    rv.mul (rv.add a b) c = rv.add (rv.mul a c) (rv.mul b c) := by
  rw [rv.mul_comm, rv.mul_add, rv.mul_comm c a, rv.mul_comm c b]

theorem add_left_comm (a b c : α) :
    rv.add a (rv.add b c) = rv.add b (rv.add a c) := by
  rw [← rv.add_assoc, rv.add_comm a b, rv.add_assoc]

theorem mul_left_comm (a b c : α) :
    rv.mul a (rv.mul b c) = rv.mul b (rv.mul a c) := by
  rw [← rv.mul_assoc, rv.mul_comm a b, rv.mul_assoc]

theorem neg_add_cancel (a : α) : rv.add (rv.neg a) a = rv.zero := by
  rw [rv.add_comm, rv.add_neg_cancel]

theorem add_right_cancel {a b c : α} (h : rv.add a c = rv.add b c) : a = b := by
  have h1 : rv.add (rv.add a c) (rv.neg c) = rv.add (rv.add b c) (rv.neg c) :=
    congrArg (fun z => rv.add z (rv.neg c)) h
  rw [rv.add_assoc, rv.add_assoc, rv.add_neg_cancel, rv.add_zero, rv.add_zero] at h1
  exact h1

theorem neg_unique {a b : α} (h : rv.add a b = rv.zero) : b = rv.neg a := by
  apply rv.add_right_cancel (c := a)
  rw [rv.add_comm b a, h, rv.neg_add_cancel]

theorem neg_zero : rv.neg rv.zero = rv.zero :=
  (rv.neg_unique (rv.zero_add rv.zero)).symm

theorem neg_neg (a : α) : rv.neg (rv.neg a) = a :=
  (rv.neg_unique (rv.neg_add_cancel a)).symm

theorem neg_add (a b : α) : rv.neg (rv.add a b) = rv.add (rv.neg a) (rv.neg b) := by
  symm
  apply rv.neg_unique
  calc rv.add (rv.add a b) (rv.add (rv.neg a) (rv.neg b))
      = rv.add a (rv.add b (rv.add (rv.neg a) (rv.neg b))) := rv.add_assoc _ _ _
    _ = rv.add a (rv.add (rv.neg a) (rv.add b (rv.neg b))) := by rw [rv.add_left_comm b]
    _ = rv.add (rv.add a (rv.neg a)) (rv.add b (rv.neg b)) := (rv.add_assoc _ _ _).symm
    _ = rv.add rv.zero rv.zero := by rw [rv.add_neg_cancel, rv.add_neg_cancel]
    _ = rv.zero := rv.zero_add _

theorem mul_neg (a b : α) : rv.mul a (rv.neg b) = rv.neg (rv.mul a b) := by
  apply rv.neg_unique
  rw [← rv.mul_add, rv.add_neg_cancel, rv.mul_zero]

theorem neg_mul (a b : α) : rv.mul (rv.neg a) b = rv.neg (rv.mul a b) := by
  rw [rv.mul_comm, rv.mul_neg, rv.mul_comm]

theorem neg_mul_neg (a b : α) : rv.mul (rv.neg a) (rv.neg b) = rv.mul a b := by
  rw [rv.neg_mul, rv.mul_neg, rv.neg_neg]

theorem mul_sub (a b c : α) : rv.mul a (rv.sub b c) = rv.sub (rv.mul a b) (rv.mul a c) := by
  unfold sub
  rw [rv.mul_add, rv.mul_neg]

theorem sub_mul (a b c : α) : rv.mul (rv.sub a b) c = rv.sub (rv.mul a c) (rv.mul b c) := by
  unfold sub
  rw [rv.add_mul, rv.neg_mul]

theorem pow_neg_odd (a : α) (m : Nat) :
    rv.pow (rv.neg a) (2 * m + 1) = rv.neg (rv.pow a (2 * m + 1)) := by
  induction m with
  | zero =>
    change rv.mul rv.one (rv.neg a) = rv.neg (rv.mul rv.one a)
    rw [rv.one_mul, rv.one_mul]
  | succ m ih =>
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h2]
    change rv.mul (rv.mul (rv.pow (rv.neg a) (2 * m + 1)) (rv.neg a)) (rv.neg a) =
      rv.neg (rv.mul (rv.mul (rv.pow a (2 * m + 1)) a) a)
    rw [ih, rv.neg_mul_neg, rv.mul_neg]

theorem ofInt_pow (n : Int) (k : Nat) : rv.ofInt (n ^ k) = rv.pow (rv.ofInt n) k := by
  induction k with
  | zero =>
    rw [Int.pow_zero]
    exact rv.ofInt_one
  | succ k ih =>
    rw [Int.pow_succ, rv.ofInt_mul, ih]
    rfl

def sumFinR : {n : Nat} → (Fin n → α) → α
  | 0, _ => rv.zero
  | n + 1, f => rv.add (sumFinR (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

def sumListR {β : Type} : List β → (β → α) → α
  | [], _ => rv.zero
  | a :: as, f => rv.add (f a) (sumListR as f)

def dotR {d : Nat} (u v : Fin d → α) : α :=
  rv.sumFinR (fun i => rv.mul (u i) (v i))

def normSqR {d : Nat} (v : Fin d → α) : α :=
  rv.dotR v v

def sumListTuplesR (d : Nat) : Nat → (List (Fin d) → α) → α
  | 0, f => f []
  | n + 1, f => rv.sumFinR (fun a : Fin d => sumListTuplesR d n (fun l => f (a :: l)))

def prodMapR {d : Nat} (l : List (Fin d)) (x : Fin d → α) : α :=
  match l with
  | [] => rv.one
  | a :: ls => rv.mul (x a) (prodMapR ls x)

def sumSplitR {β : Type} : List β → (List β → β → List β → α) → α
  | [], _ => rv.zero
  | y :: post, f => rv.add (f [] y post) (sumSplitR post (fun pre z rest => f (y :: pre) z rest))

theorem sumFinR_zero {n : Nat} : rv.sumFinR (n := n) (fun _ => rv.zero) = rv.zero := by
  induction n with
  | zero => rfl
  | succ n ih => unfold sumFinR; rw [ih, rv.zero_add]

theorem sumFinR_congr {n : Nat} {f g : Fin n → α} (h : ∀ i, f i = g i) :
    rv.sumFinR f = rv.sumFinR g := by
  induction n with
  | zero => rfl
  | succ n ih => unfold sumFinR; rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem sumFinR_add {n : Nat} (f g : Fin n → α) :
    rv.sumFinR (fun i => rv.add (f i) (g i)) = rv.add (rv.sumFinR f) (rv.sumFinR g) := by
  induction n with
  | zero => exact (rv.zero_add rv.zero).symm
  | succ n ih =>
    unfold sumFinR
    rw [ih]
    calc rv.add (rv.add (rv.sumFinR (fun i : Fin n => f i.castSucc))
            (rv.sumFinR (fun i : Fin n => g i.castSucc)))
          (rv.add (f (Fin.last n)) (g (Fin.last n)))
        = rv.add (rv.sumFinR (fun i : Fin n => f i.castSucc))
            (rv.add (rv.sumFinR (fun i : Fin n => g i.castSucc))
              (rv.add (f (Fin.last n)) (g (Fin.last n)))) := rv.add_assoc _ _ _
      _ = rv.add (rv.sumFinR (fun i : Fin n => f i.castSucc))
            (rv.add (f (Fin.last n))
              (rv.add (rv.sumFinR (fun i : Fin n => g i.castSucc)) (g (Fin.last n)))) := by
            rw [rv.add_left_comm (rv.sumFinR (fun i : Fin n => g i.castSucc))]
      _ = rv.add (rv.add (rv.sumFinR (fun i : Fin n => f i.castSucc)) (f (Fin.last n)))
            (rv.add (rv.sumFinR (fun i : Fin n => g i.castSucc)) (g (Fin.last n))) :=
            (rv.add_assoc _ _ _).symm

theorem sumFinR_mul_left {n : Nat} (c : α) (f : Fin n → α) :
    rv.sumFinR (fun i => rv.mul c (f i)) = rv.mul c (rv.sumFinR f) := by
  induction n with
  | zero => exact (rv.mul_zero c).symm
  | succ n ih => unfold sumFinR; rw [ih, rv.mul_add]

theorem sumFinR_mul_right {n : Nat} (f : Fin n → α) (c : α) :
    rv.sumFinR (fun i => rv.mul (f i) c) = rv.mul (rv.sumFinR f) c := by
  induction n with
  | zero => exact (rv.zero_mul c).symm
  | succ n ih => unfold sumFinR; rw [ih, rv.add_mul]

theorem sumFinR_comm {m n : Nat} (f : Fin m → Fin n → α) :
    rv.sumFinR (fun i => rv.sumFinR (fun j => f i j)) =
    rv.sumFinR (fun j => rv.sumFinR (fun i => f i j)) := by
  induction m with
  | zero =>
    change rv.zero = rv.sumFinR (fun _ : Fin n => rv.zero)
    exact rv.sumFinR_zero.symm
  | succ m ih =>
    change rv.add (rv.sumFinR (fun i : Fin m => rv.sumFinR (fun j : Fin n => f i.castSucc j)))
        (rv.sumFinR (fun j : Fin n => f (Fin.last m) j)) =
      rv.sumFinR (fun j : Fin n =>
        rv.add (rv.sumFinR (fun i : Fin m => f i.castSucc j)) (f (Fin.last m) j))
    rw [ih, ← rv.sumFinR_add]

theorem sumFinR_ite_eq {n : Nat} (a : Fin n) (f : Fin n → α) :
    rv.sumFinR (fun y => if a = y then f y else rv.zero) = f a := by
  induction n with
  | zero => exact nomatch a
  | succ n ih =>
    unfold sumFinR
    refine Fin.lastCases ?_ ?_ a
    · have hzero : rv.sumFinR (fun i : Fin n => if Fin.last n = i.castSucc then f i.castSucc else rv.zero) = rv.zero := by
        rw [rv.sumFinR_congr (g := fun _ => rv.zero)]
        · exact rv.sumFinR_zero
        · intro i
          have hne : Fin.last n ≠ i.castSucc := by
            intro h
            have hval := congrArg Fin.val h
            simp only [Fin.val_last, Fin.val_castSucc] at hval
            omega
          simp [hne]
      rw [hzero, rv.zero_add]; simp
    · intro j
      have hne : j.castSucc ≠ Fin.last n := by
        intro h
        have hval := congrArg Fin.val h
        simp only [Fin.val_last, Fin.val_castSucc] at hval
        omega
      have h1 : (if j.castSucc = Fin.last n then f (Fin.last n) else rv.zero) = rv.zero := by simp [hne]
      dsimp only
      rw [h1, rv.add_zero]
      have hcongr : rv.sumFinR (fun i : Fin n => if j.castSucc = i.castSucc then f i.castSucc else rv.zero) =
          rv.sumFinR (fun i : Fin n => if j = i then f i.castSucc else rv.zero) := by
        apply rv.sumFinR_congr
        intro i
        by_cases hji : j = i
        · subst hji; simp
        · have hne' : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_inj.mp h)
          simp [hji, hne']
      rw [hcongr, ih j (fun i => f i.castSucc)]

theorem sumFinR_neg {n : Nat} (f : Fin n → α) :
    rv.sumFinR (fun i => rv.neg (f i)) = rv.neg (rv.sumFinR f) := by
  induction n with
  | zero => exact rv.neg_zero.symm
  | succ n ih => unfold sumFinR; rw [ih, ← rv.neg_add]

theorem sumListR_congr {β : Type} {l : List β} {f g : β → α} (h : ∀ a ∈ l, f a = g a) :
    rv.sumListR l f = rv.sumListR l g := by
  induction l with
  | nil => rfl
  | cons a xs ih => unfold sumListR; rw [h a (List.Mem.head _), ih (fun b hb => h b (List.Mem.tail _ hb))]

theorem sumListR_add {β : Type} (l : List β) (f g : β → α) :
    rv.sumListR l (fun a => rv.add (f a) (g a)) = rv.add (rv.sumListR l f) (rv.sumListR l g) := by
  induction l with
  | nil => exact (rv.zero_add rv.zero).symm
  | cons a xs ih =>
    unfold sumListR
    rw [ih]
    calc rv.add (rv.add (f a) (g a)) (rv.add (rv.sumListR xs f) (rv.sumListR xs g))
        = rv.add (f a) (rv.add (g a) (rv.add (rv.sumListR xs f) (rv.sumListR xs g))) := rv.add_assoc _ _ _
      _ = rv.add (f a) (rv.add (rv.sumListR xs f) (rv.add (g a) (rv.sumListR xs g))) := by
            rw [rv.add_left_comm (g a)]
      _ = rv.add (rv.add (f a) (rv.sumListR xs f)) (rv.add (g a) (rv.sumListR xs g)) :=
            (rv.add_assoc _ _ _).symm

theorem sumListR_neg {β : Type} (l : List β) (f : β → α) :
    rv.sumListR l (fun a => rv.neg (f a)) = rv.neg (rv.sumListR l f) := by
  induction l with
  | nil => exact rv.neg_zero.symm
  | cons a xs ih => unfold sumListR; rw [ih, ← rv.neg_add]

theorem sumListR_mul_left {β : Type} (c : α) (l : List β) (f : β → α) :
    rv.sumListR l (fun a => rv.mul c (f a)) = rv.mul c (rv.sumListR l f) := by
  induction l with
  | nil => exact (rv.mul_zero c).symm
  | cons a xs ih => unfold sumListR; rw [ih, rv.mul_add]

theorem sumListR_mul_right {β : Type} (l : List β) (f : β → α) (c : α) :
    rv.sumListR l (fun a => rv.mul (f a) c) = rv.mul (rv.sumListR l f) c := by
  induction l with
  | nil => exact (rv.zero_mul c).symm
  | cons a xs ih => unfold sumListR; rw [ih, rv.add_mul]

theorem sumListR_ofInt {β : Type} (l : List β) (f : β → Int) :
    rv.sumListR l (fun a => rv.ofInt (f a)) = rv.ofInt (sumList l f) := by
  induction l with
  | nil => exact rv.ofInt_zero.symm
  | cons a xs ih => unfold sumListR sumList; rw [ih, rv.ofInt_add]

theorem sumListR_sumFinR_comm {β : Type} {n : Nat} (l : List β) (f : β → Fin n → α) :
    rv.sumListR l (fun a => rv.sumFinR (fun i => f a i)) =
    rv.sumFinR (fun i => rv.sumListR l (fun a => f a i)) := by
  induction l with
  | nil =>
    unfold sumListR
    rw [rv.sumFinR_congr (g := fun _ => rv.zero) (fun _ => rfl), rv.sumFinR_zero]
  | cons a xs ih =>
    unfold sumListR
    rw [ih, ← rv.sumFinR_add]

theorem sumListTuplesR_congr {d n : Nat} {f g : List (Fin d) → α}
    (h : ∀ l, l.length = n → f l = g l) :
    rv.sumListTuplesR d n f = rv.sumListTuplesR d n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    unfold sumListTuplesR
    apply rv.sumFinR_congr
    intro a
    exact ih (fun l hl => h (a :: l) (by simp [hl]))

theorem sumListTuplesR_zero {d n : Nat} :
    rv.sumListTuplesR d n (fun _ => rv.zero) = rv.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sumListTuplesR
    rw [rv.sumFinR_congr (fun _ => ih), rv.sumFinR_zero]

theorem sumListTuplesR_add {d n : Nat} (f g : List (Fin d) → α) :
    rv.sumListTuplesR d n (fun l => rv.add (f l) (g l)) =
    rv.add (rv.sumListTuplesR d n f) (rv.sumListTuplesR d n g) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    unfold sumListTuplesR
    rw [rv.sumFinR_congr (fun a => ih (fun l => f (a :: l)) (fun l => g (a :: l))), rv.sumFinR_add]

theorem sumListTuplesR_mul_left {d n : Nat} (c : α) (f : List (Fin d) → α) :
    rv.sumListTuplesR d n (fun l => rv.mul c (f l)) = rv.mul c (rv.sumListTuplesR d n f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    unfold sumListTuplesR
    rw [rv.sumFinR_congr (fun a => ih (fun l => f (a :: l))), rv.sumFinR_mul_left]

theorem sumListTuplesR_mul_right {d n : Nat} (f : List (Fin d) → α) (c : α) :
    rv.sumListTuplesR d n (fun l => rv.mul (f l) c) = rv.mul (rv.sumListTuplesR d n f) c := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    unfold sumListTuplesR
    rw [rv.sumFinR_congr (fun a => ih (fun l => f (a :: l))), rv.sumFinR_mul_right]

theorem sumListTuplesR_sumListR_comm {β : Type} {d n : Nat} (xs : List β)
    (f : β → List (Fin d) → α) :
    rv.sumListTuplesR d n (fun l => rv.sumListR xs (fun a => f a l)) =
    rv.sumListR xs (fun a => rv.sumListTuplesR d n (fun l => f a l)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    unfold sumListTuplesR
    rw [rv.sumFinR_congr (fun c => ih (fun a l => f a (c :: l))), ← rv.sumListR_sumFinR_comm]

theorem prodMapR_append {d : Nat} (l1 l2 : List (Fin d)) (x : Fin d → α) :
    rv.prodMapR (l1 ++ l2) x = rv.mul (rv.prodMapR l1 x) (rv.prodMapR l2 x) := by
  induction l1 with
  | nil => simp [prodMapR, rv.one_mul]
  | cons a ls ih =>
    simp only [List.cons_append, prodMapR, ih, rv.mul_assoc]

theorem prodMapR_ofInt {d : Nat} (l : List (Fin d)) (v : Fin d → Int) :
    rv.prodMapR l (fun i => rv.ofInt (v i)) = rv.ofInt (prodMap l v) := by
  induction l with
  | nil => exact rv.ofInt_one.symm
  | cons a ls ih =>
    simp only [prodMapR, prodMap]
    rw [ih, rv.ofInt_mul]

theorem sumListTuplesR_prodMapR_mul {d m : Nat} (u v : Fin d → α) :
    rv.sumListTuplesR d m (fun l => rv.mul (rv.prodMapR l u) (rv.prodMapR l v)) =
    rv.pow (rv.dotR u v) m := by
  induction m with
  | zero => exact rv.one_mul rv.one
  | succ m ih =>
    unfold sumListTuplesR
    have hstep : ∀ a : Fin d,
        rv.sumListTuplesR d m (fun l => rv.mul (rv.prodMapR (a :: l) u) (rv.prodMapR (a :: l) v)) =
        rv.mul (rv.mul (u a) (v a)) (rv.pow (rv.dotR u v) m) := by
      intro a
      rw [rv.sumListTuplesR_congr (g := fun l =>
          rv.mul (rv.mul (u a) (v a)) (rv.mul (rv.prodMapR l u) (rv.prodMapR l v)))]
      · rw [rv.sumListTuplesR_mul_left, ih]
      · intro l _
        simp only [prodMapR]
        calc rv.mul (rv.mul (u a) (rv.prodMapR l u)) (rv.mul (v a) (rv.prodMapR l v))
            = rv.mul (u a) (rv.mul (rv.prodMapR l u) (rv.mul (v a) (rv.prodMapR l v))) :=
                rv.mul_assoc _ _ _
          _ = rv.mul (u a) (rv.mul (v a) (rv.mul (rv.prodMapR l u) (rv.prodMapR l v))) := by
                rw [rv.mul_left_comm (rv.prodMapR l u)]
          _ = rv.mul (rv.mul (u a) (v a)) (rv.mul (rv.prodMapR l u) (rv.prodMapR l v)) :=
                (rv.mul_assoc _ _ _).symm
    rw [rv.sumFinR_congr hstep, rv.sumFinR_mul_right]
    change rv.mul (rv.dotR u v) (rv.pow (rv.dotR u v) m) = rv.mul (rv.pow (rv.dotR u v) m) (rv.dotR u v)
    rw [rv.mul_comm]

theorem sumSplitR_congr {β : Type} {l : List β} {f g : List β → β → List β → α}
    (h : ∀ pre y post, pre ++ y :: post = l → f pre y post = g pre y post) :
    rv.sumSplitR l f = rv.sumSplitR l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons y post ih =>
    unfold sumSplitR
    rw [h [] y post rfl]
    congr 1
    exact ih (fun pre z rest heq => h (y :: pre) z rest (by simp [heq]))

theorem sumSplitR_mul_right {β : Type} (l : List β) (f : List β → β → List β → α) (c : α) :
    rv.sumSplitR l (fun pre y post => rv.mul (f pre y post) c) = rv.mul (rv.sumSplitR l f) c := by
  induction l generalizing f with
  | nil => exact (rv.zero_mul c).symm
  | cons y post ih => unfold sumSplitR; rw [ih, rv.add_mul]

theorem sumSplitR_ofInt {β : Type} (l : List β) (f : List β → β → List β → Int) :
    rv.sumSplitR l (fun pre y post => rv.ofInt (f pre y post)) = rv.ofInt (sumSplit l f) := by
  induction l generalizing f with
  | nil => exact rv.ofInt_zero.symm
  | cons y post ih => unfold sumSplitR sumSplit; rw [ih, rv.ofInt_add]

theorem sumListTuplesR_sumSplitR {d n : Nat} (g : Fin d → List (Fin d) → α) :
    rv.sumListTuplesR d (n + 1) (fun l => rv.sumSplitR l (fun pre y post => g y (pre ++ post))) =
    rv.mul (rv.ofInt ((n + 1 : Nat) : Int))
      (rv.sumFinR (fun y : Fin d => rv.sumListTuplesR d n (fun r => g y r))) := by
  induction n generalizing g with
  | zero =>
    unfold sumListTuplesR
    rw [rv.sumFinR_congr (g := fun y => g y [])]
    · change rv.sumFinR (fun y => g y []) = rv.mul (rv.ofInt 1) (rv.sumFinR (fun y => g y []))
      rw [rv.ofInt_one, rv.one_mul]
    · intro y
      simp only [sumListTuplesR, sumSplitR, List.nil_append]
      exact rv.add_zero _
  | succ n ih =>
    unfold sumListTuplesR
    have hsplit : ∀ b : Fin d,
        rv.sumListTuplesR d (n + 1) (fun l => rv.sumSplitR (b :: l) (fun pre y post => g y (pre ++ post))) =
        rv.add (rv.sumListTuplesR d (n + 1) (fun l => g b l))
          (rv.sumListTuplesR d (n + 1) (fun l => rv.sumSplitR l (fun pre y post => g y (b :: (pre ++ post))))) := by
      intro b
      rw [← rv.sumListTuplesR_add]
      apply rv.sumListTuplesR_congr
      intro l _
      rfl
    rw [rv.sumFinR_congr hsplit, rv.sumFinR_add]
    have hsecond :
        rv.sumFinR (fun b : Fin d =>
          rv.sumListTuplesR d (n + 1) (fun l => rv.sumSplitR l (fun pre y post => g y (b :: (pre ++ post))))) =
        rv.mul (rv.ofInt ((n + 1 : Nat) : Int))
          (rv.sumFinR (fun y : Fin d => rv.sumFinR (fun b : Fin d => rv.sumListTuplesR d n (fun r => g y (b :: r))))) := by
      rw [rv.sumFinR_congr (fun b => ih (fun y r => g y (b :: r))), rv.sumFinR_mul_left, rv.sumFinR_comm]
    rw [hsecond]
    have hfirst :
        rv.sumFinR (fun b : Fin d => rv.sumListTuplesR d (n + 1) (fun l => g b l)) =
        rv.sumFinR (fun y : Fin d => rv.sumFinR (fun b : Fin d => rv.sumListTuplesR d n (fun r => g y (b :: r)))) :=
      rfl
    rw [hfirst]
    have hnat : ((n + 2 : Nat) : Int) = 1 + ((n + 1 : Nat) : Int) := by omega
    rw [hnat, rv.ofInt_add, rv.ofInt_one, rv.add_mul, rv.one_mul]

theorem sumListTuplesR_pairSumK_prodMapR {d : Nat} (k : Nat) (x : Fin d → α) :
    rv.sumListTuplesR d (2 * k) (fun l => rv.mul (rv.ofInt (pairSumK k l)) (rv.prodMapR l x)) =
    rv.mul (rv.ofInt (doubleFact k)) (rv.pow (rv.normSqR x) k) := by
  induction k with
  | zero =>
    change rv.mul (rv.ofInt 1) rv.one = rv.mul (rv.ofInt 1) rv.one
    rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    unfold sumListTuplesR
    have hinner : ∀ a : Fin d,
        rv.sumListTuplesR d (2 * k + 1)
          (fun l => rv.mul (rv.ofInt (pairSumK (k + 1) (a :: l))) (rv.prodMapR (a :: l) x)) =
        rv.mul (rv.ofInt ((2 * k + 1 : Nat) : Int))
          (rv.mul (rv.mul (x a) (x a)) (rv.mul (rv.ofInt (doubleFact k)) (rv.pow (rv.normSqR x) k))) := by
      intro a
      rw [rv.sumListTuplesR_congr (g := fun l =>
        rv.sumSplitR l (fun pre y post =>
          rv.mul (if a = y then rv.ofInt (pairSumK k (pre ++ post)) else rv.zero)
            (rv.mul (x a) (rv.mul (x y) (rv.prodMapR (pre ++ post) x)))))]
      · have hsimp := rv.sumListTuplesR_sumSplitR (d := d) (n := 2 * k)
          (fun y r => rv.mul (if a = y then rv.ofInt (pairSumK k r) else rv.zero)
            (rv.mul (x a) (rv.mul (x y) (rv.prodMapR r x))))
        rw [hsimp]
        congr 1
        rw [rv.sumFinR_congr (g := fun y =>
          if a = y then rv.mul (rv.mul (x a) (x y))
            (rv.sumListTuplesR d (2 * k) (fun r => rv.mul (rv.ofInt (pairSumK k r)) (rv.prodMapR r x)))
          else rv.zero)]
        · rw [rv.sumFinR_ite_eq, ih]
        · intro y
          by_cases hay : a = y
          · simp only [hay, ite_true]
            rw [rv.sumListTuplesR_congr (g := fun r =>
              rv.mul (rv.mul (x y) (x y)) (rv.mul (rv.ofInt (pairSumK k r)) (rv.prodMapR r x)))]
            · rw [rv.sumListTuplesR_mul_left]
            · intro r _
              calc rv.mul (rv.ofInt (pairSumK k r)) (rv.mul (x y) (rv.mul (x y) (rv.prodMapR r x)))
                  = rv.mul (rv.ofInt (pairSumK k r)) (rv.mul (rv.mul (x y) (x y)) (rv.prodMapR r x)) := by
                      rw [rv.mul_assoc]
                _ = rv.mul (rv.mul (x y) (x y)) (rv.mul (rv.ofInt (pairSumK k r)) (rv.prodMapR r x)) := by
                      rw [rv.mul_left_comm]
          · simp only [hay, ite_false]
            rw [rv.sumListTuplesR_congr (g := fun _ => rv.zero)]
            · exact rv.sumListTuplesR_zero
            · intro r _
              exact rv.zero_mul _
      · intro l _
        change rv.mul (rv.ofInt (sumSplit l (fun pre y post => if a = y then pairSumK k (pre ++ post) else 0)))
            (rv.mul (x a) (rv.prodMapR l x)) = _
        rw [← rv.sumSplitR_ofInt, ← rv.sumSplitR_mul_right]
        apply rv.sumSplitR_congr
        intro pre y post heq
        rw [← heq, rv.prodMapR_append]
        change rv.mul (rv.ofInt (if a = y then pairSumK k (pre ++ post) else 0))
            (rv.mul (x a) (rv.mul (rv.prodMapR pre x) (rv.mul (x y) (rv.prodMapR post x)))) = _
        have hp : rv.mul (rv.prodMapR pre x) (rv.mul (x y) (rv.prodMapR post x)) =
            rv.mul (x y) (rv.mul (rv.prodMapR pre x) (rv.prodMapR post x)) :=
          rv.mul_left_comm _ _ _
        rw [hp, ← rv.prodMapR_append]
        by_cases hay : a = y
        · simp only [hay, ite_true]
        · simp only [hay, ite_false, rv.ofInt_zero]
    rw [rv.sumFinR_congr hinner, rv.sumFinR_mul_left, rv.sumFinR_mul_right]
    change rv.mul (rv.ofInt ((2 * k + 1 : Nat) : Int))
        (rv.mul (rv.normSqR x) (rv.mul (rv.ofInt (doubleFact k)) (rv.pow (rv.normSqR x) k))) =
      rv.mul (rv.ofInt (((2 * k + 1 : Nat) : Int) * doubleFact k)) (rv.mul (rv.pow (rv.normSqR x) k) (rv.normSqR x))
    rw [rv.ofInt_mul]
    calc rv.mul (rv.ofInt ((2 * k + 1 : Nat) : Int))
          (rv.mul (rv.normSqR x) (rv.mul (rv.ofInt (doubleFact k)) (rv.pow (rv.normSqR x) k)))
        = rv.mul (rv.ofInt ((2 * k + 1 : Nat) : Int))
            (rv.mul (rv.ofInt (doubleFact k)) (rv.mul (rv.pow (rv.normSqR x) k) (rv.normSqR x))) := by
            rw [rv.mul_left_comm (rv.normSqR x), rv.mul_comm (rv.normSqR x)]
      _ = rv.mul (rv.mul (rv.ofInt ((2 * k + 1 : Nat) : Int)) (rv.ofInt (doubleFact k)))
            (rv.mul (rv.pow (rv.normSqR x) k) (rv.normSqR x)) :=
            (rv.mul_assoc _ _ _).symm

/-- Universal contraction theorem: if `X ⊂ S^{d-1}(sqrt R)` satisfies the pairwise
    Sidelnikov equality at degree `2k`, then for EVERY vector `x : Fin d → α` in ANY
    commutative ring `α`, the spherical `2k`-design moment identity holds identically. -/
theorem sidelnikov_moment_eq_ring {d k : Nat} {R : Int} {X : List (Fin d → Int)}
    (hnorm : ∀ v ∈ X, normSqI v = R)
    (hpair : pochhammerEven d k * sumList X (fun u => sumList X (fun v => (dotI u v) ^ (2 * k))) =
             doubleFact k * ((X.length : Int) * (X.length : Int)) * R ^ (2 * k))
    (x : Fin d → α) :
    rv.mul (rv.ofInt (pochhammerEven d k))
      (rv.sumListR X (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (v i))) (2 * k))) =
    rv.mul (rv.ofInt (doubleFact k * (X.length : Int) * R ^ k))
      (rv.pow (rv.normSqR x) k) := by
  have hten := sidelnikov_tensor_eq_of_pairwise hnorm hpair
  have hlhs :
      rv.mul (rv.ofInt (pochhammerEven d k))
        (rv.sumListR X (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (v i))) (2 * k))) =
      rv.sumListTuplesR d (2 * k) (fun l =>
        rv.mul (rv.ofInt (pochhammerEven d k * sumList X (fun v => prodMap l v))) (rv.prodMapR l x)) := by
    have h1 :
        rv.sumListR X (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (v i))) (2 * k)) =
        rv.sumListTuplesR d (2 * k) (fun l =>
          rv.mul (rv.ofInt (sumList X (fun v => prodMap l v))) (rv.prodMapR l x)) := by
      rw [rv.sumListR_congr (g := fun v =>
          rv.sumListTuplesR d (2 * k) (fun l =>
            rv.mul (rv.prodMapR l (fun i => rv.ofInt (v i))) (rv.prodMapR l x)))]
      · rw [← rv.sumListTuplesR_sumListR_comm]
        apply rv.sumListTuplesR_congr
        intro l _
        rw [rv.sumListR_mul_right, ← rv.sumListR_ofInt]
        congr 1
        apply rv.sumListR_congr
        intro v _
        exact rv.prodMapR_ofInt l v
      · intro v _
        rw [rv.sumListTuplesR_prodMapR_mul]
        congr 1
        unfold dotR
        apply rv.sumFinR_congr
        intro i
        exact rv.mul_comm _ _
    rw [h1, ← rv.sumListTuplesR_mul_left]
    apply rv.sumListTuplesR_congr
    intro l _
    rw [rv.ofInt_mul, rv.mul_assoc]
  rw [hlhs]
  rw [rv.sumListTuplesR_congr (fun l hl => by rw [hten l hl])]
  rw [rv.sumListTuplesR_congr (g := fun l =>
      rv.mul (rv.ofInt ((X.length : Int) * R ^ k))
        (rv.mul (rv.ofInt (pairSumK k l)) (rv.prodMapR l x)))
      (fun l _ => by rw [rv.ofInt_mul, rv.mul_assoc])]
  rw [rv.sumListTuplesR_mul_left, rv.sumListTuplesR_pairSumK_prodMapR]
  rw [← rv.mul_assoc, ← rv.ofInt_mul]
  have hcoef : ((X.length : Int) * R ^ k) * doubleFact k = doubleFact k * (X.length : Int) * R ^ k := by
    rw [Int.mul_comm, Int.mul_assoc]
  rw [hcoef]

/-- Odd-moment vanishing for any antipodal set `X`: if negating vectors preserves `sumListR X`,
    then all odd moments vanish identically (for any ring element `x`). -/
theorem sumListR_odd_pow_eq_zero_of_antipodal {d : Nat} {X : List (Fin d → Int)}
    (hanti : ∀ f : (Fin d → Int) → α,
      rv.sumListR X (fun v => f (fun i => -v i)) = rv.sumListR X f)
    (h2nz : ∀ z : α, rv.add z z = rv.zero → z = rv.zero)
    (m : Nat) (x : Fin d → α) :
    rv.sumListR X (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (v i))) (2 * m + 1)) = rv.zero := by
  let S := rv.sumListR X (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (v i))) (2 * m + 1))
  have hSneg : S = rv.neg S := by
    calc S = rv.sumListR X (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (-v i))) (2 * m + 1)) :=
              (hanti (fun v => rv.pow (rv.dotR x (fun i => rv.ofInt (v i))) (2 * m + 1))).symm
      _ = rv.sumListR X (fun v => rv.neg (rv.pow (rv.dotR x (fun i => rv.ofInt (v i))) (2 * m + 1))) := by
            apply rv.sumListR_congr
            intro v _
            have hdot : rv.dotR x (fun i => rv.ofInt (-v i)) = rv.neg (rv.dotR x (fun i => rv.ofInt (v i))) := by
              unfold dotR
              rw [← rv.sumFinR_neg]
              apply rv.sumFinR_congr
              intro i
              dsimp only
              rw [rv.ofInt_neg, rv.mul_neg]
            rw [hdot, rv.pow_neg_odd]
      _ = rv.neg S := rv.sumListR_neg _ _
  apply h2nz S
  calc rv.add S S = rv.add S (rv.neg S) := congrArg (rv.add S) hSneg
    _ = rv.zero := rv.add_neg_cancel S

/-- Exact algebraic ring identity for the even-power degree-4 SOS certificate
    `G(a, B) = 560 a^4 - 232 a^3 B + 27 a^2 B^2 - a B^3`:
    `G(a, B) = -(a^2 (B - 4a)^2 + a (B - 4a) (12a - B)^2)`. -/
def certEvenG (a B : α) : α :=
  let a2 := rv.mul a a
  let a3 := rv.mul a2 a
  let a4 := rv.mul a3 a
  let B2 := rv.mul B B
  let B3 := rv.mul B2 B
  rv.sub
    (rv.add
      (rv.sub (rv.mul (rv.ofInt 560) a4) (rv.mul (rv.ofInt 232) (rv.mul a3 B)))
      (rv.mul (rv.ofInt 27) (rv.mul a2 B2)))
    (rv.mul a B3)

def certEvenGFactored (a B : α) : α :=
  let a2 := rv.mul a a
  let d1 := rv.sub B (rv.mul (rv.ofInt 4) a)
  let d2 := rv.sub (rv.mul (rv.ofInt 12) a) B
  rv.neg (rv.add
    (rv.mul a2 (rv.mul d1 d1))
    (rv.mul a (rv.mul d1 (rv.mul d2 d2))))

/-- Exact polynomial ring identity in ANY `RingView α`:
    `560 a^4 - 232 a^3 B + 27 a^2 B^2 - a B^3 = -(a^2 (B - 4a)^2 + a (B - 4a) (12a - B)^2)`. -/
theorem certEvenG_eq_factored (a B : α) :
    rv.certEvenG a B = rv.certEvenGFactored a B := by
  let a2 := rv.mul a a
  let a3 := rv.mul a2 a
  let a4 := rv.mul a3 a
  let B2 := rv.mul B B
  let B3 := rv.mul B2 B
  let m4 := a4
  let m3 := rv.mul a3 B
  let m2 := rv.mul a2 B2
  let m1 := rv.mul a B3
  let comb := fun (c4 c3 c2 c1 : Int) =>
    rv.add (rv.add (rv.add (rv.mul (rv.ofInt c4) m4) (rv.mul (rv.ofInt c3) m3))
      (rv.mul (rv.ofInt c2) m2)) (rv.mul (rv.ofInt c1) m1)
  have hcomb_add : ∀ x4 x3 x2 x1 y4 y3 y2 y1,
      rv.add (comb x4 x3 x2 x1) (comb y4 y3 y2 y1) =
      comb (x4 + y4) (x3 + y3) (x2 + y2) (x1 + y1) := by
    intro x4 x3 x2 x1 y4 y3 y2 y1
    dsimp only [comb]
    have h4 : ∀ A B C D : α, rv.add (rv.add A B) (rv.add C D) = rv.add (rv.add A C) (rv.add B D) := by
      intro A B C D
      calc rv.add (rv.add A B) (rv.add C D)
          = rv.add A (rv.add B (rv.add C D)) := rv.add_assoc _ _ _
        _ = rv.add A (rv.add C (rv.add B D)) := by rw [rv.add_left_comm B]
        _ = rv.add (rv.add A C) (rv.add B D) := (rv.add_assoc _ _ _).symm
    have h3 : ∀ A B C D E F : α,
        rv.add (rv.add (rv.add A B) C) (rv.add (rv.add D E) F) =
        rv.add (rv.add (rv.add A D) (rv.add B E)) (rv.add C F) := by
      intro A B C D E F
      rw [h4 (rv.add A B) C (rv.add D E) F, h4 A B D E]
    rw [h4, h3]
    rw [← rv.add_mul, ← rv.add_mul, ← rv.add_mul, ← rv.add_mul]
    rw [← rv.ofInt_add, ← rv.ofInt_add, ← rv.ofInt_add, ← rv.ofInt_add]
  have hcomb_neg : ∀ x4 x3 x2 x1,
      rv.neg (comb x4 x3 x2 x1) = comb (-x4) (-x3) (-x2) (-x1) := by
    intro x4 x3 x2 x1
    dsimp only [comb]
    rw [rv.neg_add, rv.neg_add, rv.neg_add]
    rw [← rv.neg_mul, ← rv.neg_mul, ← rv.neg_mul, ← rv.neg_mul]
    rw [← rv.ofInt_neg, ← rv.ofInt_neg, ← rv.ofInt_neg, ← rv.ofInt_neg]
  have hsub_sq : ∀ (x y : α),
      rv.mul (rv.sub x y) (rv.sub x y) =
      rv.add (rv.sub (rv.mul x x) (rv.mul (rv.ofInt 2) (rv.mul x y))) (rv.mul y y) := by
    intro x y
    unfold sub
    rw [rv.add_mul, rv.mul_add, rv.mul_add, rv.mul_neg, rv.neg_mul, rv.neg_mul_neg, rv.mul_comm y x]
    have h2 : rv.ofInt 2 = rv.add rv.one rv.one := by
      change rv.ofInt (1 + 1) = _; rw [rv.ofInt_add, rv.ofInt_one]
    rw [h2, rv.add_mul, rv.one_mul, rv.neg_add]
    rw [rv.add_assoc, rv.add_assoc, rv.add_assoc]
  have hscal_mul : ∀ (c : Int) (x y : α), rv.mul (rv.mul (rv.ofInt c) x) y = rv.mul (rv.ofInt c) (rv.mul x y) :=
    fun _ _ _ => rv.mul_assoc _ _ _
  have hmul_scal : ∀ (c : Int) (x y : α), rv.mul x (rv.mul (rv.ofInt c) y) = rv.mul (rv.ofInt c) (rv.mul x y) := by
    intro c x y; rw [rv.mul_left_comm]
  have hscal_scal : ∀ (c d : Int) (x : α), rv.mul (rv.ofInt c) (rv.mul (rv.ofInt d) x) = rv.mul (rv.ofInt (c * d)) x := by
    intro c d x; rw [← rv.mul_assoc, ← rv.ofInt_mul]
  have hpiece1 : rv.mul a2 (rv.mul (rv.sub B (rv.mul (rv.ofInt 4) a)) (rv.sub B (rv.mul (rv.ofInt 4) a))) =
      comb 16 (-8) 1 0 := by
    rw [hsub_sq]
    have ht1 : rv.mul (rv.ofInt 2) (rv.mul B (rv.mul (rv.ofInt 4) a)) =
        rv.mul (rv.ofInt 8) (rv.mul a B) := by
      rw [hmul_scal, hscal_scal, rv.mul_comm B a]; rfl
    have ht2 : rv.mul (rv.mul (rv.ofInt 4) a) (rv.mul (rv.ofInt 4) a) =
        rv.mul (rv.ofInt 16) a2 := by
      rw [hscal_mul, hmul_scal, hscal_scal]; rfl
    rw [ht1, ht2]
    unfold sub
    rw [rv.mul_add, rv.mul_add, rv.mul_neg, hmul_scal, hmul_scal]
    have ha2B : rv.mul a2 (rv.mul a B) = m3 := (rv.mul_assoc a2 a B).symm
    have ha2a2 : rv.mul a2 a2 = m4 := (rv.mul_assoc a2 a a).symm
    rw [ha2B, ha2a2]
    change rv.add (rv.add m2 (rv.neg (rv.mul (rv.ofInt 8) m3))) (rv.mul (rv.ofInt 16) m4) =
      comb 16 (-8) 1 0
    dsimp only [comb]
    rw [rv.ofInt_zero, rv.zero_mul, rv.add_zero, rv.ofInt_one, rv.one_mul, rv.ofInt_neg, rv.neg_mul]
    calc rv.add (rv.add m2 (rv.neg (rv.mul (rv.ofInt 8) m3))) (rv.mul (rv.ofInt 16) m4)
        = rv.add (rv.mul (rv.ofInt 16) m4) (rv.add m2 (rv.neg (rv.mul (rv.ofInt 8) m3))) := rv.add_comm _ _
      _ = rv.add (rv.mul (rv.ofInt 16) m4) (rv.add (rv.neg (rv.mul (rv.ofInt 8) m3)) m2) := by
            rw [rv.add_comm m2]
      _ = rv.add (rv.add (rv.mul (rv.ofInt 16) m4) (rv.neg (rv.mul (rv.ofInt 8) m3))) m2 :=
            (rv.add_assoc _ _ _).symm
  have hpiece2 : rv.mul a (rv.mul (rv.sub B (rv.mul (rv.ofInt 4) a))
      (rv.mul (rv.sub (rv.mul (rv.ofInt 12) a) B) (rv.sub (rv.mul (rv.ofInt 12) a) B))) =
      comb (-576) 240 (-28) 1 := by
    rw [hsub_sq]
    have h144 : rv.mul (rv.mul (rv.ofInt 12) a) (rv.mul (rv.ofInt 12) a) = rv.mul (rv.ofInt 144) a2 := by
      rw [hscal_mul, hmul_scal, hscal_scal]; rfl
    have h24 : rv.mul (rv.ofInt 2) (rv.mul (rv.mul (rv.ofInt 12) a) B) = rv.mul (rv.ofInt 24) (rv.mul a B) := by
      rw [hscal_mul, hscal_scal]; rfl
    rw [h144, h24]
    have hab : rv.mul a (rv.mul (rv.sub B (rv.mul (rv.ofInt 4) a))
        (rv.add (rv.sub (rv.mul (rv.ofInt 144) a2) (rv.mul (rv.ofInt 24) (rv.mul a B))) B2)) =
        rv.add
          (rv.mul (rv.mul a B) (rv.add (rv.sub (rv.mul (rv.ofInt 144) a2) (rv.mul (rv.ofInt 24) (rv.mul a B))) B2))
          (rv.mul (rv.mul (rv.ofInt (-4)) a2)
            (rv.add (rv.sub (rv.mul (rv.ofInt 144) a2) (rv.mul (rv.ofInt 24) (rv.mul a B))) B2)) := by
      rw [← rv.mul_assoc, rv.mul_sub, hmul_scal, rv.sub_mul]
      unfold sub
      rw [rv.ofInt_neg, rv.neg_mul, rv.neg_mul]
    rw [hab]
    have hpartA :
        rv.mul (rv.mul a B) (rv.add (rv.sub (rv.mul (rv.ofInt 144) a2) (rv.mul (rv.ofInt 24) (rv.mul a B))) B2) =
        comb 0 144 (-24) 1 := by
      unfold sub
      rw [rv.mul_add, rv.mul_add, rv.mul_neg, hmul_scal, hmul_scal]
      have hx3 : rv.mul (rv.mul a B) a2 = m3 := by
        dsimp only [m3, a3, a2]
        calc rv.mul (rv.mul a B) (rv.mul a a)
            = rv.mul (rv.mul a a) (rv.mul a B) := rv.mul_comm _ _
          _ = rv.mul (rv.mul (rv.mul a a) a) B := (rv.mul_assoc _ _ _).symm
      have hx2 : rv.mul (rv.mul a B) (rv.mul a B) = m2 := by
        dsimp only [m2, a2, B2]
        calc rv.mul (rv.mul a B) (rv.mul a B)
            = rv.mul a (rv.mul B (rv.mul a B)) := rv.mul_assoc _ _ _
          _ = rv.mul a (rv.mul a (rv.mul B B)) := by rw [rv.mul_left_comm B a B]
          _ = rv.mul (rv.mul a a) (rv.mul B B) := (rv.mul_assoc _ _ _).symm
      have hx1 : rv.mul (rv.mul a B) B2 = m1 := by
        dsimp only [m1, B3, B2]; rw [rv.mul_assoc, rv.mul_comm B (rv.mul B B)]
      rw [hx3, hx2, hx1]
      dsimp only [comb]
      rw [rv.ofInt_zero, rv.zero_mul, rv.zero_add, rv.ofInt_one, rv.one_mul, rv.ofInt_neg, rv.neg_mul]
    have hpartB :
        rv.mul (rv.mul (rv.ofInt (-4)) a2)
          (rv.add (rv.sub (rv.mul (rv.ofInt 144) a2) (rv.mul (rv.ofInt 24) (rv.mul a B))) B2) =
        comb (-576) 96 (-4) 0 := by
      unfold sub
      rw [rv.mul_add, rv.mul_add, rv.mul_neg]
      rw [hscal_mul, hmul_scal, hscal_scal]
      rw [hscal_mul, hmul_scal, hscal_scal]
      rw [hscal_mul]
      have ha2a2 : rv.mul a2 a2 = m4 := (rv.mul_assoc a2 a a).symm
      have ha2aB : rv.mul a2 (rv.mul a B) = m3 := (rv.mul_assoc a2 a B).symm
      rw [ha2a2, ha2aB]
      have hn1 : (-4 : Int) * 144 = -576 := rfl
      have hn2 : (-4 : Int) * 24 = -96 := rfl
      rw [hn1, hn2]
      have hneg96 : rv.neg (rv.mul (rv.ofInt (-96)) m3) = rv.mul (rv.ofInt 96) m3 := by
        rw [← rv.neg_mul, ← rv.ofInt_neg]; rfl
      rw [hneg96]
      dsimp only [comb]
      rw [rv.ofInt_zero, rv.zero_mul, rv.add_zero]
    rw [hpartA, hpartB, hcomb_add]
    rfl
  have hRHS : rv.certEvenGFactored a B = comb 560 (-232) 27 (-1) := by
    dsimp only [certEvenGFactored]
    rw [hpiece1, hpiece2, hcomb_add, hcomb_neg]
    rfl
  have hLHS : rv.certEvenG a B = comb 560 (-232) 27 (-1) := by
    dsimp only [certEvenG, comb, sub]
    rw [rv.ofInt_neg, rv.ofInt_neg, rv.ofInt_one, rv.neg_mul, rv.neg_mul, rv.one_mul]
  rw [hLHS, hRHS]

end RingView

/-! ### Part 5: Concrete `RingView` instances for `Int`, `RatQ`, and `CReal` -/

def intRingView : RingView Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  ofInt := id
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := fun a => by change a + -a = 0; omega
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  zero_mul := Int.zero_mul
  mul_add := Int.mul_add
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun _ _ => rfl
  ofInt_neg := fun _ => rfl
  ofInt_mul := fun _ _ => rfl

def ratQRingView : RingView RatQ where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  ofInt := RatQ.ofInt
  add_assoc := RatQ.add_assoc
  add_comm := RatQ.add_comm
  zero_add := RatQ.zero_add
  add_neg_cancel := RatQ.add_neg_cancel
  mul_assoc := RatQ.mul_assoc
  mul_comm := RatQ.mul_comm
  one_mul := RatQ.one_mul
  zero_mul := RatQ.zero_mul
  mul_add := RatQ.mul_add
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := RatQ.ofInt_add
  ofInt_neg := RatQ.ofInt_neg
  ofInt_mul := RatQ.ofInt_mul

def crealRingView : RingView CReal where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  ofInt := fun n => CReal.ofRat (RatQ.ofInt n)
  add_assoc := CReal.add_assoc
  add_comm := CReal.add_comm
  zero_add := CReal.zero_add
  add_neg_cancel := CReal.add_neg_cancel
  mul_assoc := CReal.mul_assoc
  mul_comm := CReal.mul_comm
  one_mul := CReal.one_mul
  zero_mul := CReal.zero_mul
  mul_add := CReal.mul_add
  ofInt_zero := rfl
  ofInt_one := rfl
  ofInt_add := fun m n => by rw [RatQ.ofInt_add, CReal.ofRat_add]
  ofInt_neg := fun m => by rw [RatQ.ofInt_neg, CReal.ofRat_neg]
  ofInt_mul := fun m n => by rw [RatQ.ofInt_mul, CReal.ofRat_mul]

/-- Named operations over `RatQ` and `CReal`. -/
def sumFinQ {n : Nat} (f : Fin n → RatQ) : RatQ := ratQRingView.sumFinR f
def sumListQ {β : Type} (l : List β) (f : β → RatQ) : RatQ := ratQRingView.sumListR l f
def dotQ {d : Nat} (u v : Fin d → RatQ) : RatQ := ratQRingView.dotR u v
def normSqQ {d : Nat} (v : Fin d → RatQ) : RatQ := ratQRingView.normSqR v
def dotQI {d : Nat} (q : Fin d → RatQ) (v : Fin d → Int) : RatQ :=
  dotQ q (fun i => RatQ.ofInt (v i))

def sumFinC {n : Nat} (f : Fin n → CReal) : CReal := crealRingView.sumFinR f
def sumListC {β : Type} (l : List β) (f : β → CReal) : CReal := crealRingView.sumListR l f
def dotC {d : Nat} (u v : Fin d → CReal) : CReal := crealRingView.dotR u v
def normSqC {d : Nat} (v : Fin d → CReal) : CReal := crealRingView.normSqR v
def dotCI {d : Nat} (q : Fin d → CReal) (v : Fin d → Int) : CReal :=
  dotC q (fun i => CReal.ofRat (RatQ.ofInt (v i)))

/-! ### Part 6: Exact `S^23` Degree-8 SOS Certificate over `RingView`, `RatQ`, and `CReal` -/

/-- Exact `S^23` degree-8 moment expectation of `G(⟨x,v⟩^2, 32 ‖x‖^2)`:
    if `X ⊂ S^23(sqrt 32)` satisfies the `k = 1, 2, 3, 4` Sidelnikov moment equations,
    then `524160 * ∑_{v ∈ X} G(⟨x,v⟩^2, 32 ‖x‖^2) = 600 * |X| * (32 ‖x‖^2)^4` in ANY `RingView α`.
    (Note `600 / 524160 = 5 / 4368 = 1280 / 1118208`.) -/
theorem design8_S23_certEvenG_sum_ring {α : Type} (rv : RingView α)
    {X : List (Fin 24 → Int)}
    (hnorm : ∀ v ∈ X, normSqI v = 32)
    (hpair1 : pochhammerEven 24 1 * sumList X (fun u => sumList X (fun v => (dotI u v) ^ 2)) =
              doubleFact 1 * ((X.length : Int) * (X.length : Int)) * (32 : Int) ^ 2)
    (hpair2 : pochhammerEven 24 2 * sumList X (fun u => sumList X (fun v => (dotI u v) ^ 4)) =
              doubleFact 2 * ((X.length : Int) * (X.length : Int)) * (32 : Int) ^ 4)
    (hpair3 : pochhammerEven 24 3 * sumList X (fun u => sumList X (fun v => (dotI u v) ^ 6)) =
              doubleFact 3 * ((X.length : Int) * (X.length : Int)) * (32 : Int) ^ 6)
    (hpair4 : pochhammerEven 24 4 * sumList X (fun u => sumList X (fun v => (dotI u v) ^ 8)) =
              doubleFact 4 * ((X.length : Int) * (X.length : Int)) * (32 : Int) ^ 8)
    (x : Fin 24 → α) :
    let B := rv.mul (rv.ofInt 32) (rv.normSqR x)
    let B2 := rv.mul B B
    let B4 := rv.mul B2 B2
    rv.mul (rv.ofInt 524160)
      (rv.sumListR X (fun v =>
        let t := rv.dotR x (fun i => rv.ofInt (v i))
        rv.certEvenG (rv.mul t t) B)) =
    rv.mul (rv.ofInt (600 * (X.length : Int))) B4 := by
  intro B B2 B4
  have hm1 := rv.sidelnikov_moment_eq_ring (d := 24) (k := 1) (R := 32) hnorm hpair1 x
  have hm2 := rv.sidelnikov_moment_eq_ring (d := 24) (k := 2) (R := 32) hnorm hpair2 x
  have hm3 := rv.sidelnikov_moment_eq_ring (d := 24) (k := 3) (R := 32) hnorm hpair3 x
  have hm4 := rv.sidelnikov_moment_eq_ring (d := 24) (k := 4) (R := 32) hnorm hpair4 x
  let S1 := rv.sumListR X (fun v => let t := rv.dotR x (fun i => rv.ofInt (v i)); rv.mul t t)
  let S2 := rv.sumListR X (fun v => let t := rv.dotR x (fun i => rv.ofInt (v i)); let a := rv.mul t t; rv.mul a a)
  let S3 := rv.sumListR X (fun v => let t := rv.dotR x (fun i => rv.ofInt (v i)); let a := rv.mul t t; rv.mul (rv.mul a a) a)
  let S4 := rv.sumListR X (fun v => let t := rv.dotR x (fun i => rv.ofInt (v i)); let a := rv.mul t t; rv.mul (rv.mul (rv.mul a a) a) a)
  let B3 := rv.mul B2 B
  have hpow2 : ∀ t : α, rv.pow t 2 = rv.mul t t := fun t => by
    change rv.mul (rv.mul rv.one t) t = rv.mul t t; rw [rv.one_mul]
  have hpow4 : ∀ t : α, rv.pow t 4 = let a := rv.mul t t; rv.mul a a := fun t => by
    change rv.mul (rv.mul (rv.mul (rv.mul rv.one t) t) t) t = rv.mul (rv.mul t t) (rv.mul t t)
    rw [rv.one_mul, rv.mul_assoc]
  have hpow6 : ∀ t : α, rv.pow t 6 = let a := rv.mul t t; rv.mul (rv.mul a a) a := fun t => by
    change rv.mul (rv.mul (rv.mul (rv.mul (rv.mul (rv.mul rv.one t) t) t) t) t) t =
      rv.mul (rv.mul (rv.mul t t) (rv.mul t t)) (rv.mul t t)
    rw [rv.one_mul]; simp only [rv.mul_assoc]
  have hpow8 : ∀ t : α, rv.pow t 8 = let a := rv.mul t t; rv.mul (rv.mul (rv.mul a a) a) a := fun t => by
    change rv.mul (rv.mul (rv.mul (rv.mul (rv.mul (rv.mul (rv.mul (rv.mul rv.one t) t) t) t) t) t) t) t =
      rv.mul (rv.mul (rv.mul (rv.mul t t) (rv.mul t t)) (rv.mul t t)) (rv.mul t t)
    rw [rv.one_mul]; simp only [rv.mul_assoc]
  have hBB : rv.mul (rv.mul (rv.ofInt 32) (rv.ofInt 32)) (rv.mul (rv.normSqR x) (rv.normSqR x)) = B2 := by
    dsimp only [B2, B]
    calc rv.mul (rv.mul (rv.ofInt 32) (rv.ofInt 32)) (rv.mul (rv.normSqR x) (rv.normSqR x))
        = rv.mul (rv.ofInt 32) (rv.mul (rv.ofInt 32) (rv.mul (rv.normSqR x) (rv.normSqR x))) :=
            rv.mul_assoc _ _ _
      _ = rv.mul (rv.ofInt 32) (rv.mul (rv.normSqR x) (rv.mul (rv.ofInt 32) (rv.normSqR x))) := by
            congr 1; exact rv.mul_left_comm (rv.ofInt 32) (rv.normSqR x) (rv.normSqR x)
      _ = rv.mul (rv.mul (rv.ofInt 32) (rv.normSqR x)) (rv.mul (rv.ofInt 32) (rv.normSqR x)) :=
            (rv.mul_assoc _ _ _).symm
  have hrhs1 : rv.mul (rv.ofInt (doubleFact 1 * (X.length : Int) * (32 : Int) ^ 1)) (rv.pow (rv.normSqR x) 1) =
      rv.mul (rv.ofInt (X.length : Int)) B := by
    have hdf : doubleFact 1 * (X.length : Int) * (32 : Int) ^ 1 = (X.length : Int) * 32 := by
      change 1 * (X.length : Int) * 32 = _; omega
    rw [hdf, rv.ofInt_mul]
    change rv.mul (rv.mul (rv.ofInt (X.length : Int)) (rv.ofInt 32)) (rv.mul rv.one (rv.normSqR x)) =
      rv.mul (rv.ofInt (X.length : Int)) (rv.mul (rv.ofInt 32) (rv.normSqR x))
    rw [rv.one_mul, rv.mul_assoc]
  have hrhs2 : rv.mul (rv.ofInt (doubleFact 2 * (X.length : Int) * (32 : Int) ^ 2)) (rv.pow (rv.normSqR x) 2) =
      rv.mul (rv.ofInt (3 * (X.length : Int))) B2 := by
    have hdf : doubleFact 2 * (X.length : Int) * (32 : Int) ^ 2 = (3 * (X.length : Int)) * (32 * 32) := by
      change 3 * (X.length : Int) * 1024 = _; omega
    rw [hdf, rv.ofInt_mul (3 * (X.length : Int)) (32 * 32), rv.ofInt_mul 32 32, hpow2, rv.mul_assoc, hBB]
  have hrhs3 : rv.mul (rv.ofInt (doubleFact 3 * (X.length : Int) * (32 : Int) ^ 3)) (rv.pow (rv.normSqR x) 3) =
      rv.mul (rv.ofInt (15 * (X.length : Int))) B3 := by
    have hdf : doubleFact 3 * (X.length : Int) * (32 : Int) ^ 3 = (15 * (X.length : Int)) * ((32 * 32) * 32) := by
      change 15 * (X.length : Int) * 32768 = _; omega
    rw [hdf, rv.ofInt_mul (15 * (X.length : Int)) ((32 * 32) * 32),
        rv.ofInt_mul (32 * 32) 32, rv.ofInt_mul 32 32]
    have hpow3 : rv.pow (rv.normSqR x) 3 = rv.mul (rv.mul (rv.normSqR x) (rv.normSqR x)) (rv.normSqR x) := by
      change rv.mul (rv.mul (rv.mul rv.one (rv.normSqR x)) (rv.normSqR x)) (rv.normSqR x) = _
      rw [rv.one_mul]
    rw [hpow3, rv.mul_assoc (rv.ofInt (15 * (X.length : Int)))]
    congr 1
    calc rv.mul (rv.mul (rv.mul (rv.ofInt 32) (rv.ofInt 32)) (rv.ofInt 32))
          (rv.mul (rv.mul (rv.normSqR x) (rv.normSqR x)) (rv.normSqR x))
        = rv.mul (rv.mul (rv.ofInt 32) (rv.ofInt 32))
            (rv.mul (rv.ofInt 32) (rv.mul (rv.mul (rv.normSqR x) (rv.normSqR x)) (rv.normSqR x))) :=
            rv.mul_assoc _ _ _
      _ = rv.mul (rv.mul (rv.ofInt 32) (rv.ofInt 32))
            (rv.mul (rv.mul (rv.normSqR x) (rv.normSqR x)) B) := by
            congr 1; exact rv.mul_left_comm (rv.ofInt 32) _ _
      _ = rv.mul B2 B := by rw [← rv.mul_assoc, hBB]
  have hrhs4 : rv.mul (rv.ofInt (doubleFact 4 * (X.length : Int) * (32 : Int) ^ 4)) (rv.pow (rv.normSqR x) 4) =
      rv.mul (rv.ofInt (105 * (X.length : Int))) B4 := by
    have hdf : doubleFact 4 * (X.length : Int) * (32 : Int) ^ 4 = (105 * (X.length : Int)) * ((32 * 32) * (32 * 32)) := by
      change 105 * (X.length : Int) * 1048576 = _; omega
    rw [hdf, rv.ofInt_mul (105 * (X.length : Int)) ((32 * 32) * (32 * 32)),
        rv.ofInt_mul (32 * 32) (32 * 32), rv.ofInt_mul 32 32, hpow4,
        rv.mul_assoc (rv.ofInt (105 * (X.length : Int)))]
    congr 1
    dsimp only
    calc rv.mul (rv.mul (rv.mul (rv.ofInt 32) (rv.ofInt 32)) (rv.mul (rv.ofInt 32) (rv.ofInt 32)))
          (rv.mul (rv.mul (rv.normSqR x) (rv.normSqR x)) (rv.mul (rv.normSqR x) (rv.normSqR x)))
        = rv.mul (rv.mul (rv.ofInt 32) (rv.ofInt 32))
            (rv.mul (rv.mul (rv.ofInt 32) (rv.ofInt 32))
              (rv.mul (rv.mul (rv.normSqR x) (rv.normSqR x)) (rv.mul (rv.normSqR x) (rv.normSqR x)))) :=
            rv.mul_assoc _ _ _
      _ = rv.mul (rv.mul (rv.ofInt 32) (rv.ofInt 32))
            (rv.mul (rv.mul (rv.normSqR x) (rv.normSqR x)) B2) := by
            congr 1
            rw [rv.mul_left_comm (rv.mul (rv.ofInt 32) (rv.ofInt 32)), hBB]
      _ = rv.mul B2 B2 := by rw [← rv.mul_assoc, hBB]
  have heq1 : rv.mul (rv.ofInt 24) S1 = rv.mul (rv.ofInt (X.length : Int)) B := by
    rw [← hrhs1, ← hm1]; congr 1; exact rv.sumListR_congr (fun v _ => (hpow2 _).symm)
  have heq2 : rv.mul (rv.ofInt 624) S2 = rv.mul (rv.ofInt (3 * (X.length : Int))) B2 := by
    rw [← hrhs2, ← hm2]; congr 1; exact rv.sumListR_congr (fun v _ => (hpow4 _).symm)
  have heq3 : rv.mul (rv.ofInt 17472) S3 = rv.mul (rv.ofInt (15 * (X.length : Int))) B3 := by
    rw [← hrhs3, ← hm3]; congr 1; exact rv.sumListR_congr (fun v _ => (hpow6 _).symm)
  have heq4 : rv.mul (rv.ofInt 524160) S4 = rv.mul (rv.ofInt (105 * (X.length : Int))) B4 := by
    rw [← hrhs4, ← hm4]; congr 1; exact rv.sumListR_congr (fun v _ => (hpow8 _).symm)
  have hsumG :
      rv.sumListR X (fun v =>
        let t := rv.dotR x (fun i => rv.ofInt (v i))
        rv.certEvenG (rv.mul t t) B) =
      rv.sub
        (rv.add
          (rv.sub (rv.mul (rv.ofInt 560) S4) (rv.mul (rv.ofInt 232) (rv.mul S3 B)))
          (rv.mul (rv.ofInt 27) (rv.mul S2 B2)))
        (rv.mul S1 B3) := by
    unfold RingView.certEvenG RingView.sub
    rw [rv.sumListR_add, rv.sumListR_add, rv.sumListR_add]
    rw [rv.sumListR_neg, rv.sumListR_neg]
    rw [rv.sumListR_mul_left, rv.sumListR_mul_left, rv.sumListR_mul_left]
    rw [rv.sumListR_mul_right, rv.sumListR_mul_right, rv.sumListR_mul_right]
  rw [hsumG]
  unfold RingView.sub
  rw [rv.mul_add, rv.mul_add, rv.mul_add, rv.mul_neg, rv.mul_neg]
  have hB3B : rv.mul B3 B = B4 := by
    dsimp only [B4, B3, B2]; rw [rv.mul_assoc]
  have hBB3 : rv.mul B B3 = B4 := by
    rw [rv.mul_comm, hB3B]
  -- Simplify each of the 4 terms multiplied by 524160
  have ht4 : rv.mul (rv.ofInt 524160) (rv.mul (rv.ofInt 560) S4) =
      rv.mul (rv.ofInt (58800 * (X.length : Int))) B4 := by
    rw [rv.mul_left_comm, heq4, ← rv.mul_assoc, ← rv.ofInt_mul]
    have hc : 560 * (105 * (X.length : Int)) = 58800 * (X.length : Int) := by omega
    rw [hc]
  have ht3 : rv.mul (rv.ofInt 524160) (rv.mul (rv.ofInt 232) (rv.mul S3 B)) =
      rv.mul (rv.ofInt (104400 * (X.length : Int))) B4 := by
    have hfac : (524160 : Int) = 30 * 17472 := rfl
    rw [hfac, rv.ofInt_mul]
    calc rv.mul (rv.mul (rv.ofInt 30) (rv.ofInt 17472)) (rv.mul (rv.ofInt 232) (rv.mul S3 B))
        = rv.mul (rv.mul (rv.ofInt 30) (rv.ofInt 232)) (rv.mul (rv.mul (rv.ofInt 17472) S3) B) := by
            simp only [rv.mul_assoc]
            congr 1
            rw [rv.mul_left_comm (rv.ofInt 17472) (rv.ofInt 232)]
      _ = rv.mul (rv.mul (rv.ofInt 30) (rv.ofInt 232)) (rv.mul (rv.mul (rv.ofInt (15 * (X.length : Int))) B3) B) := by
            rw [heq3]
      _ = rv.mul (rv.ofInt (104400 * (X.length : Int))) B4 := by
            rw [rv.mul_assoc (rv.ofInt (15 * (X.length : Int))), hB3B, ← rv.mul_assoc,
                ← rv.ofInt_mul, ← rv.ofInt_mul]
            have hc : 30 * 232 * (15 * (X.length : Int)) = 104400 * (X.length : Int) := by omega
            rw [hc]
  have ht2 : rv.mul (rv.ofInt 524160) (rv.mul (rv.ofInt 27) (rv.mul S2 B2)) =
      rv.mul (rv.ofInt (68040 * (X.length : Int))) B4 := by
    have hfac : (524160 : Int) = 840 * 624 := rfl
    rw [hfac, rv.ofInt_mul]
    calc rv.mul (rv.mul (rv.ofInt 840) (rv.ofInt 624)) (rv.mul (rv.ofInt 27) (rv.mul S2 B2))
        = rv.mul (rv.mul (rv.ofInt 840) (rv.ofInt 27)) (rv.mul (rv.mul (rv.ofInt 624) S2) B2) := by
            simp only [rv.mul_assoc]
            congr 1
            rw [rv.mul_left_comm (rv.ofInt 624) (rv.ofInt 27)]
      _ = rv.mul (rv.mul (rv.ofInt 840) (rv.ofInt 27)) (rv.mul (rv.mul (rv.ofInt (3 * (X.length : Int))) B2) B2) := by
            rw [heq2]
      _ = rv.mul (rv.ofInt (68040 * (X.length : Int))) B4 := by
            rw [rv.mul_assoc (rv.ofInt (3 * (X.length : Int)))]
            change rv.mul (rv.mul (rv.ofInt 840) (rv.ofInt 27)) (rv.mul (rv.ofInt (3 * (X.length : Int))) B4) = _
            rw [← rv.mul_assoc, ← rv.ofInt_mul, ← rv.ofInt_mul]
            have hc : 840 * 27 * (3 * (X.length : Int)) = 68040 * (X.length : Int) := by omega
            rw [hc]
  have ht1 : rv.mul (rv.ofInt 524160) (rv.mul S1 B3) =
      rv.mul (rv.ofInt (21840 * (X.length : Int))) B4 := by
    have hfac : (524160 : Int) = 21840 * 24 := rfl
    rw [hfac, rv.ofInt_mul]
    calc rv.mul (rv.mul (rv.ofInt 21840) (rv.ofInt 24)) (rv.mul S1 B3)
        = rv.mul (rv.ofInt 21840) (rv.mul (rv.mul (rv.ofInt 24) S1) B3) := by
            simp only [rv.mul_assoc]
      _ = rv.mul (rv.ofInt 21840) (rv.mul (rv.mul (rv.ofInt (X.length : Int)) B) B3) := by
            rw [heq1]
      _ = rv.mul (rv.ofInt (21840 * (X.length : Int))) B4 := by
            rw [rv.mul_assoc (rv.ofInt (X.length : Int)), hBB3, ← rv.mul_assoc, ← rv.ofInt_mul]
  rw [ht4, ht3, ht2, ht1]
  rw [← rv.neg_mul, ← rv.ofInt_neg, ← rv.neg_mul, ← rv.ofInt_neg]
  rw [← rv.add_mul, ← rv.add_mul, ← rv.add_mul]
  rw [← rv.ofInt_add, ← rv.ofInt_add, ← rv.ofInt_add]
  have hsumc :
      58800 * (X.length : Int) + -(104400 * (X.length : Int)) +
        68040 * (X.length : Int) + -(21840 * (X.length : Int)) =
      600 * (X.length : Int) := by omega
  rw [hsumc]

theorem ratQ_lt_of_not_le {a b : RatQ} (h : ¬ b ≤ a) : a < b := by
  rcases RatQ.le_total a b with hab | hba
  · exact (RatQ.lt_iff_le_not_le a b).mpr ⟨hab, h⟩
  · exact absurd hba h

theorem ratQ_le_of_not_lt {a b : RatQ} (h : ¬ b < a) : a ≤ b := by
  rcases RatQ.le_total a b with hab | hba
  · exact hab
  · by_cases h' : a ≤ b
    · exact h'
    · exact absurd ((RatQ.lt_iff_le_not_le b a).mpr ⟨hba, h'⟩) h

theorem ratQ_not_lt_of_le {a b : RatQ} (h : a ≤ b) : ¬ b < a :=
  fun hlt => ((RatQ.lt_iff_le_not_le b a).mp hlt).2 h

theorem sumListQ_nonpos {β : Type} {l : List β} {f : β → RatQ} (h : ∀ a ∈ l, f a ≤ 0) :
    sumListQ l f ≤ 0 := by
  induction l with
  | nil => exact RatQ.le_refl 0
  | cons a xs ih =>
    unfold sumListQ RingView.sumListR
    change f a + sumListQ xs f ≤ 0
    have h1 := h a (List.Mem.head _)
    have h2 := ih (fun b hb => h b (List.Mem.tail _ hb))
    have hsum := RatQ.add_le_add h1 h2
    rwa [RatQ.add_zero] at hsum

theorem ratQ_sq_nonneg (x : RatQ) : (0 : RatQ) ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact RatQ.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by
      have hlt : x < 0 := ratQ_lt_of_not_le hx
      have hle : x ≤ 0 := RatQ.le_of_lt hlt
      have := RatQ.neg_le_neg hle
      rwa [RatQ.neg_zero] at this
    have hsq : (-x) * (-x) = x * x := by
      rw [RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg]
    rw [← hsq]
    exact RatQ.mul_nonneg hnx hnx

theorem ratQ_sq_le_one_of_bounds {x : RatQ} (hlo : -(1 : RatQ) ≤ x) (hhi : x ≤ 1) :
    x * x ≤ 1 := by
  by_cases hx : 0 ≤ x
  · have h := RatQ.mul_le_mul_of_nonneg hx hhi hx hhi
    rwa [RatQ.one_mul] at h
  · have hnx0 : 0 ≤ -x := by
      have := RatQ.neg_le_neg (RatQ.le_of_lt (ratQ_lt_of_not_le hx))
      rwa [RatQ.neg_zero] at this
    have hnx1 : -x ≤ 1 := by
      have := RatQ.neg_le_neg hlo
      rwa [RatQ.neg_neg] at this
    have h := RatQ.mul_le_mul_of_nonneg hnx0 hnx1 hnx0 hnx1
    rw [RatQ.one_mul, RatQ.neg_mul, RatQ.mul_neg, RatQ.neg_neg] at h
    exact h

theorem certEvenG_nonpos_rat {a B : RatQ} (ha : 0 ≤ a) (h4a : RatQ.ofInt 4 * a ≤ B) :
    ratQRingView.certEvenG a B ≤ 0 := by
  rw [ratQRingView.certEvenG_eq_factored]
  dsimp only [RingView.certEvenGFactored, RingView.sub, ratQRingView]
  have hd1 : 0 ≤ B + -(RatQ.ofInt 4 * a) := by
    rw [← RatQ.sub_eq_add_neg]
    exact RatQ.sub_nonneg_iff.mpr h4a
  have ht1 : 0 ≤ (a * a) * ((B + -(RatQ.ofInt 4 * a)) * (B + -(RatQ.ofInt 4 * a))) :=
    RatQ.mul_nonneg (ratQ_sq_nonneg a) (ratQ_sq_nonneg _)
  have ht2 : 0 ≤ a * ((B + -(RatQ.ofInt 4 * a)) *
      ((RatQ.ofInt 12 * a + -B) * (RatQ.ofInt 12 * a + -B))) :=
    RatQ.mul_nonneg ha (RatQ.mul_nonneg hd1 (ratQ_sq_nonneg _))
  have hsum : 0 ≤ (a * a) * ((B + -(RatQ.ofInt 4 * a)) * (B + -(RatQ.ofInt 4 * a))) +
      a * ((B + -(RatQ.ofInt 4 * a)) * ((RatQ.ofInt 12 * a + -B) * (RatQ.ofInt 12 * a + -B))) := by
    have := RatQ.add_le_add ht1 ht2
    rwa [RatQ.add_zero] at this
  have hneg := RatQ.neg_le_neg hsum
  rwa [RatQ.neg_zero] at hneg

/-- Unconditional degree-8 spherical-design lower bound on the polar polytope in `RatQ^24`:
    if `X ⊂ S^23(sqrt 32)` is nonempty and satisfies the `k = 1..4` Sidelnikov moment equations,
    then EVERY rational vector `q : Fin 24 → RatQ` with `|⟨q, v⟩| ≤ 1` for all `v ∈ X`
    satisfies `8 * ‖q‖^2 < 1` (equivalently `t^2 = 1 / (8 ‖q‖^2) > 1`). -/
theorem design8_S23_polar_normSq_lt_one_eighth_rat
    {X : List (Fin 24 → Int)} (hne : X.length > 0)
    (hnorm : ∀ v ∈ X, normSqI v = 32)
    (hpair1 : pochhammerEven 24 1 * sumList X (fun u => sumList X (fun v => (dotI u v) ^ 2)) =
              doubleFact 1 * ((X.length : Int) * (X.length : Int)) * (32 : Int) ^ 2)
    (hpair2 : pochhammerEven 24 2 * sumList X (fun u => sumList X (fun v => (dotI u v) ^ 4)) =
              doubleFact 2 * ((X.length : Int) * (X.length : Int)) * (32 : Int) ^ 4)
    (hpair3 : pochhammerEven 24 3 * sumList X (fun u => sumList X (fun v => (dotI u v) ^ 6)) =
              doubleFact 3 * ((X.length : Int) * (X.length : Int)) * (32 : Int) ^ 6)
    (hpair4 : pochhammerEven 24 4 * sumList X (fun u => sumList X (fun v => (dotI u v) ^ 8)) =
              doubleFact 4 * ((X.length : Int) * (X.length : Int)) * (32 : Int) ^ 8)
    (q : Fin 24 → RatQ)
    (hpol : ∀ v ∈ X, -(1 : RatQ) ≤ dotQI q v ∧ dotQI q v ≤ 1) :
    RatQ.ofInt 8 * normSqQ q < 1 := by
  by_cases hlt : RatQ.ofInt 8 * normSqQ q < 1
  · exact hlt
  · exfalso
    have hge : (1 : RatQ) ≤ RatQ.ofInt 8 * normSqQ q := ratQ_le_of_not_lt hlt
    let B : RatQ := RatQ.ofInt 32 * normSqQ q
    have hBge4 : (4 : RatQ) ≤ B := by
      have h4pos : (0 : RatQ) ≤ 4 := by decide
      have hm := RatQ.mul_le_mul_of_nonneg_left hge h4pos
      rw [RatQ.mul_one, ← RatQ.mul_assoc] at hm
      have h48 : (4 : RatQ) * RatQ.ofInt 8 = RatQ.ofInt 32 := by decide
      rwa [h48] at hm
    have hBpos : (0 : RatQ) < B := RatQ.lt_of_lt_of_le (by decide : (0 : RatQ) < 4) hBge4
    have hsum_le : sumListQ X (fun v => ratQRingView.certEvenG (dotQI q v * dotQI q v) B) ≤ 0 := by
      apply sumListQ_nonpos
      intro v hv
      have hbv := hpol v hv
      have ha_nn : 0 ≤ dotQI q v * dotQI q v := ratQ_sq_nonneg _
      have ha_le1 : dotQI q v * dotQI q v ≤ 1 := ratQ_sq_le_one_of_bounds hbv.1 hbv.2
      have h4a_le4 : RatQ.ofInt 4 * (dotQI q v * dotQI q v) ≤ 4 := by
        have hm := RatQ.mul_le_mul_of_nonneg_left ha_le1 (by decide : (0 : RatQ) ≤ RatQ.ofInt 4)
        rw [RatQ.mul_one] at hm
        exact hm
      exact certEvenG_nonpos_rat ha_nn (RatQ.le_trans h4a_le4 hBge4)
    have hmom := design8_S23_certEvenG_sum_ring ratQRingView hnorm hpair1 hpair2 hpair3 hpair4 q
    dsimp only [ratQRingView] at hmom
    have hlhs_le : RatQ.ofInt 524160 *
        sumListQ X (fun v => ratQRingView.certEvenG (dotQI q v * dotQI q v) B) ≤ 0 := by
      have h := RatQ.mul_le_mul_of_nonneg_left hsum_le (by decide : (0 : RatQ) ≤ RatQ.ofInt 524160)
      rwa [RatQ.mul_zero] at h
    have h600pos : (0 : RatQ) < RatQ.ofInt (600 * (X.length : Int)) := by
      have hnat : (0 : Int) < 600 * (X.length : Int) := by omega
      change PreRat.lt (PreRat.ofInt 0) (PreRat.ofInt (600 * (X.length : Int)))
      unfold PreRat.lt PreRat.ofInt; dsimp only; omega
    have hB2pos : (0 : RatQ) < B * B := RatQ.mul_pos hBpos hBpos
    have hB4pos : (0 : RatQ) < (B * B) * (B * B) := RatQ.mul_pos hB2pos hB2pos
    have hrhs_pos : (0 : RatQ) < RatQ.ofInt (600 * (X.length : Int)) * ((B * B) * (B * B)) :=
      RatQ.mul_pos h600pos hB4pos
    change RatQ.ofInt 524160 *
        sumListQ X (fun v => ratQRingView.certEvenG (dotQI q v * dotQI q v) B) =
        RatQ.ofInt (600 * (X.length : Int)) * ((B * B) * (B * B)) at hmom
    rw [hmom] at hlhs_le
    exact ratQ_not_lt_of_le hlhs_le hrhs_pos

end LeechUnconditionalPiDefect

